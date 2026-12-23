/-
The standard handlebody onto a side, with prescribed meridians.
-/
import Canon.Bridge.Proofs.Skein.GenusTwo.CrossTransverse
import Canon.Bridge.Proofs.Skein.GenusTwo.TwistStable
import Canon.Bridge.Proofs.WRT.SO3Form.SplittingCollar
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Exchange
import Canon.Surface.SmoothLoop

/-!
# The first side with prescribed meridians

A system of disjoint loops on the Heegaard surface with connected complement, each of which
bounds a disc in the closed first handlebody, is the image of the curves beside the holes under
the map of a diffeomorphism of the standard handlebody onto the side which respects the collars.

## Main result

* `WRT.HeegaardSplitting.exists_sideDiffeomorph_meridians`: the diffeomorphism.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Canon

/-- A disc whose rim is an embedded circle can be reparametrised so that its rim runs along a
given periodic parametrisation of the circle. -/
theorem exists_disc_rim_eq {X : Type*} [TopologicalSpace X] [T2Space X] {D : ℂ → X} {f : ℝ → X}
    (hD : ContinuousOn D (closedBall 0 1)) (hi : InjOn D (sphere 0 1)) (hf : Continuous f)
    (hp : Periodic f 1) (hr : D '' sphere 0 1 = range f) :
    ∃ D' : ℂ → X, ContinuousOn D' (closedBall 0 1) ∧
      D' '' closedBall 0 1 ⊆ D '' closedBall 0 1 ∧
      ∀ t : ℝ, D' (Complex.exp (2 * Real.pi * Complex.I * t)) = f t := by
  classical
  -- the parametrisation on the circle, and its lift through the rim
  let h := AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))
  let q : Circle → X := hp.lift ∘ h.symm
  have hc : Continuous (hp.lift : AddCircle (1 : ℝ) → X) := continuous_coinduced_dom.2 hf
  have hq : Continuous q := hc.comp h.symm.continuous
  have hqe : ∀ t : ℝ, q (Circle.exp (2 * Real.pi * t)) = f t := fun t => by
    have e : h (t : AddCircle (1 : ℝ)) = Circle.exp (2 * Real.pi * t) := by
      simp [h, AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk]
    rw [← e]
    simp [q]
  have hmem : ∀ z : Circle, ∃ w : sphere (0 : ℂ) 1, D w = q z := fun z => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    obtain ⟨w, hw, e⟩ := hr.superset (mem_range_self (s / (2 * Real.pi)))
    refine ⟨⟨w, hw⟩, e.trans ((hqe _).symm.trans ?_)⟩
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
  choose r hr' using hmem
  have hrc : Continuous r := by
    have he : Topology.IsEmbedding fun w : sphere (0 : ℂ) 1 => D w :=
      ((hD.mono sphere_subset_closedBall).domRestrict.isClosedEmbedding
        fun a b e => Subtype.ext (hi a.2 b.2 e)).isEmbedding
    exact he.continuous_iff.2 (hq.congr fun z => (hr' z).symm)
  -- the direction of a point, and the cone over the lift
  let dir : ℂ → Circle := fun w =>
    if hw : w = 0 then 1 else ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hw)⟩
  let G : ℂ → ℂ := fun w => max 0 (2 * ‖w‖ - 1) • (r (dir w) : ℂ)
  have hdir : ∀ w : ℂ, w ≠ 0 → ContinuousAt dir w := fun w hw => by
    refine Topology.IsEmbedding.subtypeVal.isInducing.continuousAt_iff.2 ?_
    refine ContinuousAt.congr
      ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hw)).smul continuousAt_id) ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds (show w ∈ ({0}ᶜ : Set ℂ) from hw)] with y hy
    show ‖y‖⁻¹ • y = ((dir y : Circle) : ℂ)
    rw [show dir y = _ from dif_neg (show y ≠ 0 from hy)]
  have hG : Continuous G := continuous_iff_continuousAt.2 fun w => by
    by_cases hw : w = 0
    · subst hw
      refine ContinuousAt.congr (continuousAt_const (y := (0 : ℂ))) ?_
      filter_upwards [ball_mem_nhds (0 : ℂ) (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
      rw [mem_ball_zero_iff] at hy
      simp [G, max_eq_left (show 2 * ‖y‖ - 1 ≤ 0 by linarith)]
    · exact (by fun_prop : Continuous fun w : ℂ => max 0 (2 * ‖w‖ - 1)).continuousAt.smul
        (continuous_subtype_val.continuousAt.comp (hrc.continuousAt.comp (hdir w hw)))
  have hball : MapsTo G (closedBall 0 1) (closedBall 0 1) := fun w hw => by
    rw [mem_closedBall_zero_iff] at hw ⊢
    simp only [G, norm_smul, Real.norm_eq_abs, abs_of_nonneg (le_max_left 0 (2 * ‖w‖ - 1)),
      mem_sphere_zero_iff_norm.1 (r (dir w)).2, mul_one]
    exact max_le zero_le_one (by linarith)
  refine ⟨D ∘ G, hD.comp hG.continuousOn hball, ?_, fun t => ?_⟩
  · rw [image_comp]
    exact image_mono hball.image_subset
  · set z := Complex.exp (2 * Real.pi * Complex.I * t) with hz
    have hz' : z = (Circle.exp (2 * Real.pi * t) : ℂ) := by
      rw [hz, Circle.coe_exp]
      push_cast
      ring_nf
    have hn : ‖z‖ = 1 := by rw [hz', Circle.norm_coe]
    have hd : dir z = Circle.exp (2 * Real.pi * t) := by
      rw [show dir z = _ from dif_neg (norm_pos_iff.1 (hn.symm ▸ one_pos : (0 : ℝ) < ‖z‖))]
      refine Subtype.ext ?_
      show ‖z‖⁻¹ • z = _
      rw [hn, inv_one, one_smul, hz']
    show D (max 0 (2 * ‖z‖ - 1) • (r (dir z) : ℂ)) = f t
    rw [hn, hd, show max 0 (2 * (1 : ℝ) - 1) = 1 by norm_num, one_smul, hr', hqe]

end Canon

namespace WRT.HeegaardSplitting

open Canon Canon.HandlebodyProfile Canon.RegularFunction Canon.StandardSurface
  Canon.StandardCollar

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {oF : Manifold.Orientation (𝓡 2) F} {g : ℕ}
  (s : HeegaardSplitting oF g)

/-- **The side with prescribed meridians.**  Disjoint loops on the Heegaard surface with connected
complement, each bounding a disc in the closed first handlebody, are the images of the curves
beside the holes under the surface map of a diffeomorphism of the standard handlebody onto the
side that carries the standard collar to the two-sided collar, all keeping the orientations. -/
theorem exists_sideDiffeomorph_meridians (γ : Fin g → Set F)
    (hloop : ∀ i, _root_.Surface.IsSmoothLoop (𝓡 2) (γ i))
    (hdisj : Pairwise fun i j => Disjoint (γ i) (γ j)) (hconn : IsConnected (⋃ i, γ i)ᶜ)
    (hdisc : ∀ i, ∃ D : ℂ → SphereThree, ContinuousOn D (closedBall 0 1) ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, D w ∉ s.upper) ∧ InjOn D (sphere 0 1) ∧
      D '' sphere 0 1 = (fun x => s.bicollar (x, 0)) '' γ i) :
    ∃ (e : standardHandlebodyUnion [g] ≃ₘ⟮𝓡 3, 𝓡 3⟯ s.lower)
      (φ : HandlebodyProfile.Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ F) (a₀ : openUnitInterval),
      IsOrientationPreserving (standardHandlebodyOrientation [g]) s.lowerOrientation.toOther e ∧
      IsOrientationPreserving (StandardCollar.orientation g) oF.toOther φ ∧
      (∀ q : HandlebodyProfile.Surface g × openUnitInterval, a₀ < q.2 →
        (e (StandardCollar.collar g q) : SphereThree) =
          s.bicollar (φ q.1, -2 * (1 - (q.2 : ℝ)))) ∧
      ∀ i, φ '' (arcCurve g true i.isLt).range = γ i := by
  have : ConnectedSpace (HandlebodyProfile.Surface g) :=
    (StandardSurface.isSurfaceOfType g).connectedSpace
  obtain ⟨-, φ₁, -, -, hφ₁, -⟩ := s.exists_sideDiffeomorph_collar
  choose c hc using fun i => (hloop i).exists_simpleClosedCurve
  have hcut : IsCutSystem c := ⟨fun i j hij => by simpa only [hc] using hdisj hij, by
    simpa only [hc] using hconn⟩
  obtain ⟨x, hxarc, hx⟩ := exists_arcVertex g
  obtain ⟨T, hT, hTim⟩ := exists_isTwistGenerated_image_eq (StandardCollar.orientation g)
    (hcut.mapDiffeomorph φ₁.symm) x.isCutSystem
  obtain ⟨T', hT', hl, hr⟩ := hT.exists_inverse
  let φ := (⟨⟨T, T', hl, hr⟩, hT.contMDiff, hT'.contMDiff⟩ :
    HandlebodyProfile.Surface g ≃ₘ⟮𝓡 2, 𝓡 2⟯ HandlebodyProfile.Surface g).trans φ₁
  have hφ : IsOrientationPreserving (StandardCollar.orientation g) oF.toOther φ :=
    hφ₁.comp (hT.preservesOrientation _) (φ₁.mdifferentiable (by simp))
      (hT.contMDiff.mdifferentiable (by simp))
  have himg : ∀ i, φ '' (x.curve i).range = γ i := fun i => by
    show (φ₁ ∘ T) '' (x.curve i).range = γ i
    rw [image_comp, hTim i, SimpleClosedCurve.range_mapDiffeomorph, hc, image_image]
    simp
  have hdiscs : ∀ i, ∃ D : ℂ → SphereThree, ContinuousOn D (closedBall 0 1) ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, D w ∈ closure (s.lower : Set SphereThree)) ∧
      ∀ t : ℝ, D (Complex.exp (2 * Real.pi * Complex.I * t)) =
        s.bicollar (φ (x.curve i t), 0) := fun i => by
    obtain ⟨D, hD, hin, hinj, hrim⟩ := hdisc i
    obtain ⟨D', hD', hsub, heq⟩ := exists_disc_rim_eq hD hinj
      (f := fun t => s.bicollar (φ (x.curve i t), 0))
      (s.isLocalDiffeomorph.contMDiff.continuous.comp
        ((φ.contMDiff.continuous.comp (x.curve i).contMDiff_toFun.continuous).prodMk
          continuous_const))
      (fun t => congrArg (fun p => s.bicollar (φ p, 0)) ((x.curve i).periodic t)) (by
        rw [hrim, ← himg i, SimpleClosedCurve.range, ← range_comp, ← range_comp]
        rfl)
    refine ⟨D', hD', fun w hw => ?_, heq⟩
    obtain ⟨v, hv, e⟩ := hsub (mem_image_of_mem D' hw)
    rw [s.closure_lower, ← e]
    exact hin v hv
  obtain ⟨e, a₀, hval⟩ := s.exists_extension_collar φ x hx hdiscs
  exact ⟨e, φ, a₀, (s.isOrientationPreserving_iff_of_collar hval).2 hφ, hφ, hval,
    fun i => hxarc i ▸ himg i⟩

end WRT.HeegaardSplitting

end
