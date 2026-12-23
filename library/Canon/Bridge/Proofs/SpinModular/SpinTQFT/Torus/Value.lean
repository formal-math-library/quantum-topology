/-
The two spin values of the three torus at the periods of its coordinate frames.
-/
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Torus.Loops
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Parities
import Canon.Bridge.Proofs.SpinModular.SpinTQFT.Value.Unique
import Canon.Other.Proofs.Lemmas.Skein.WritheForm.Basic
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PresentationUnique

/-!
# The spin values of the three torus

Let a manifold be parametrised by three circles and let the class `s` vanish on the closed curves
of frames with constant coordinates.  Then the spin value at `s` minus the one at the class
changed by the third circle is minus the value of the empty link divided by `r - 1`: the four
straight loops across the torus of the first two circles, in the fermion, have the sum of the
signed spin values, and only these two classes survive the mean.

## Main definitions

* `Canon.ThreeTorus.VanishesOnConstantFrames`: the class vanishes on constant frames.

## Main results

* `Canon.ThreeTorus.sub_one_mul_spinValue_sub`
-/

noncomputable section

open Set Function Real Polynomial Canon.Skein.Torus
open scoped Manifold ContDiff

namespace Canon.ThreeTorus

open SectorTrace (Coords productModel cover)
open _root_.Canon.SpinModular
open _root_.SpinModular (HasTurnValue existsUnique_hom_spatial existsUnique_linkingValues
  HasLinkingValues)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : ClosedOrientedManifold 3}
  (e : (Torus × Circle) ≃ₘ⟮productModel, 𝓡 3⟯ M.carrier)

/-- The class vanishes on closed curves of frames whose first two vectors have constant coordinates
in the parametrisation. -/
def VanishesOnConstantFrames {X : Set M.carrier} (s : OffClass M.orientation X) : Prop :=
  ∀ (γ : C(Circle, ↥(framesOver M.orientation Xᶜ))) (ξ₀ ξ₁ : Coords),
    (∀ z, ∃ q, (γ z).1.1 0 = SectorTrace.framedPoint (𝓡 3) e q ξ₀ ∧
      (γ z).1.1 1 = SectorTrace.framedPoint (𝓡 3) e q ξ₁) → s (closedCurveClass γ) = 0

/-- Adding a class of the manifold to a class on frames keeps the value on turns. -/
theorem hasTurnValue_of_add_foot {X : Set M.carrier} {s s' : OffClass M.orientation X}
    {α : singularHomology 1 M.carrier →+ ZMod 2} (hs : HasTurnValue (1 : ZMod 2) s)
    (hs' : ∀ γ : C(Circle, ↥(framesOver M.orientation Xᶜ)), s' (closedCurveClass γ) =
      s (closedCurveClass γ) + α (closedCurveClass ((PositiveFrames.foot M.orientation 3).comp
        ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥(framesOver M.orientation Xᶜ), PositiveFrames M.orientation 3)).comp γ)))) :
    HasTurnValue (1 : ZMod 2) s' := fun γ hγ => by
  obtain ⟨x, hx⟩ := hγ.foot_const
  rw [hs' γ, hs γ hγ, hx, closedCurveClass_const, map_zero, add_zero]

open Classical in
/-- The sum of the signs over the four loops. -/
theorem sum_paritySign_turns (x y w : ZMod 2) :
    ∑ c : Bool × Bool, paritySign (1 + ((if c.1 then x else 0) + (if c.2 then y else 0) + w)) =
      if x = 0 ∧ y = 0 then 4 * paritySign (1 + w) else 0 := by
  have h2 : ∀ q : ZMod 2, q = 0 ∨ q = 1 := by decide
  rcases h2 x with rfl | rfl <;> rcases h2 y with rfl | rfl <;> rcases h2 w with rfl | rfl <;>
    simp [Fintype.sum_prod_type, paritySign_one, CharTwo.add_self_eq_zero]

/-- **The two spin values of the three torus.** -/
theorem sub_one_mul_spinValue_sub {r : ℕ} {a : ℂˣ} (ha : IsSpinRoot r a) [ConnectedSpace M.carrier]
    (Φ : SkeinModule M.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) M.carrier) v, M.IsPairValue (2 * r) a K v →
      v = Φ (SkeinModule.mk M.orientation ℂ a K))
    (L : FramedLink (𝓡 3) M.carrier) (hL : L.numComponents = 0)
    (P : Fin L.numComponents → ℂ[X]) (d : Fin L.numComponents → ZMod 2)
    {s s' : OffClass M.orientation L.image} (hs : HasTurnValue (1 : ZMod 2) s)
    (hs0 : VanishesOnConstantFrames e s)
    (α : singularHomology 1 M.carrier →+ ZMod 2)
    (hα : ∀ i, α (closedCurveClass ((e.toHomeomorph : C(Circles, M.carrier)).comp (axis i))) =
      if i = 2 then 1 else 0)
    (hs' : ∀ γ : C(Circle, ↥(framesOver M.orientation L.imageᶜ)), s' (closedCurveClass γ) =
      s (closedCurveClass γ) + α (closedCurveClass ((PositiveFrames.foot M.orientation 3).comp
        ((⟨Subtype.val, continuous_subtype_val⟩ :
          C(↥(framesOver M.orientation L.imageᶜ), PositiveFrames M.orientation 3)).comp γ))))
    {z z' : ℂ} (hz : IsSpinPairValue r a M.orientation L P d s z)
    (hz' : IsSpinPairValue r a M.orientation L P d s' z') :
    ((r - 1 : ℕ) : ℂ) * (z - z') =
      -Φ (SkeinModule.mk M.orientation ℂ a (FramedLink.emptyLink _ _)) := by
  classical
  have hp : 3 ≤ 2 * r := by have := Nat.le_of_dvd ha.pos ha.four_dvd; omega
  have hA : IsPrimitiveRoot (a : ℂ) (2 * (2 * r)) := by
    rw [← mul_assoc]; exact ha.primitive
  have hd1 : d = fun _ => 1 := funext fun c => absurd c.isLt (by omega)
  subst hd1
  have hP : ∀ c, HasParity ((fun _ => 1 : Fin L.numComponents → ZMod 2) c) (P c) :=
    fun c => absurd c.isLt (by omega)
  obtain ⟨F, R, hRF, τ, ψ, σ, ι, v, hτ, g, hR, hpar, hv, rfl⟩ := hz
  have hempty : ∀ x, x ∉ L.image := fun x hx => by
    obtain ⟨i, -⟩ := FramedLink.mem_image.1 hx
    exact absurd i.isLt (by omega)
  have hR0 : R.numComponents = 0 := (Fin.equiv_iff_eq.1 ⟨ι⟩).symm.trans hL
  obtain ⟨v', hpar', hv'⟩ := exists_parities_of_isTwistedClass (s := s') hτ g hRF hR
    (hasTurnValue_of_add_foot hs hs') fun x hx => absurd hx (hempty x)
  obtain rfl := hz'.unique ha hP ⟨F, R, hRF, τ, ψ, σ, ι, v', hτ, g, hR, hpar', hv', rfl⟩
  -- the functional of the presentation
  obtain ⟨Φ₀, hΦ₀⟩ := g.exists_presentationFunctional hp hA hτ
  have hΦ₀p : ∀ (K : FramedLink (𝓡 3) M.carrier) v, M.IsPairValue (2 * r) a K v →
      v = Φ₀ (SkeinModule.mk M.orientation ℂ a K) := fun K v hv => hv.eq_apply hp hA hτ g hΦ₀
  have hΦe : Φ (SkeinModule.mk M.orientation ℂ a (FramedLink.emptyLink _ _)) =
      Φ₀ (SkeinModule.mk M.orientation ℂ a (FramedLink.emptyLink _ _)) := by
    obtain ⟨D₀, S₀, h₀⟩ := M.exists_isLinkPresentedBy (FramedLink.emptyLink (𝓡 3) M.carrier)
    exact (hΦ _ _ ⟨⟨hp, hA⟩, D₀, S₀, h₀, rfl⟩).symm.trans (hΦ₀p _ _ ⟨⟨hp, hA⟩, D₀, S₀, h₀, rfl⟩)
  let X : (Fin F.numComponents → ZMod 2) → ℂ := fun u => surgeryNorm a (2 * r) F *
    Skein.SpaceBracket.threadValue a (R.join F hRF).toFramedLink
      (Fin.append (P ∘ ι.symm) fun i => spinKirbyColour a r (u i) :
        Fin (R.numComponents + F.numComponents) → ℂ[X])
  -- the homomorphism that carries the parities `v` to admissible parities `u`
  have hadd : ∀ u, IsAdmissibleBeside hRF u ((fun _ => 1) ∘ ι.symm) →
      ∀ i, ∑ j, F.linkingMatrix i j • (u - v) j = 0 := fun u hu i => by
    simp only [zsmul_eq_mul, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    linear_combination hu i - hv i
  choose! φ hφ using fun u hu => (existsUnique_hom_spatial hτ g (hadd u hu)).exists
  -- each straight loop
  let ē : C(Circles, M.carrier) := e.toHomeomorph
  have loop : ∀ c : Bool × Bool, ∃ S : (Fin F.numComponents → ZMod 2) → ZMod 2,
      Φ (SkeinModule.mk M.orientation ℂ a (FramedLink.emptyLink _ _)) =
          ((r - 1 : ℕ) : ℂ) * ∑ u, paritySign (S u) * X u ∧
        S v' = 1 + 1 ∧ ∀ u, IsAdmissibleBeside hRF u ((fun _ => 1) ∘ ι.symm) →
          ∃ p, S u = 1 + φ u (closedCurveClass (ē.comp (lineLoop c.1 c.2 true p))) := by
    rintro ⟨a₁, a₂⟩
    let k : Fin F.numComponents ⊕ Unit → ℝ → M.carrier :=
      Sum.elim (fun j t => σ j (t, 0)) fun _ _ => ψ SphereThree.northPole
    have hk : ∀ j, ContMDiff 𝓘(ℝ) (𝓡 3) ∞ (k j) := by
      rintro (j | -)
      · exact (g.isSurgeryExchange.target_tubes.isLocalDiffeomorph j).contMDiff.comp
          (contMDiff_id.prodMk_space contMDiff_const)
      · exact contMDiff_const
    obtain ⟨p, hpk⟩ := exists_translation e a₁ a₂ hk
    obtain ⟨Lc, hLc, hband⟩ := exists_straightLink e a₁ a₂ p
    obtain ⟨inv, -, hinv⟩ := g.exists_exteriorInverse
    obtain ⟨K₀, ι₀, hd, hK₀⟩ := g.exists_reading Lc fun i t => by
      obtain rfl : i = Fin.cast hLc.symm 0 := Fin.ext (by
        have := i.isLt; simp only [Fin.val_cast]; omega)
      have hy : (Lc.band (Fin.cast hLc.symm 0) t).proj ∉ tubeCores σ := fun hm => by
        obtain ⟨j, s, hs⟩ := mem_iUnion.1 hm
        exact hpk (.inl j) s t (hs.trans (congrArg Bundle.TotalSpace.proj (hband t)))
      obtain ⟨hy1, hy2, -⟩ := hinv _ hy
      have hne : inv (Lc.band (Fin.cast hLc.symm 0) t).proj ≠ SphereThree.northPole := fun h =>
        hpk (.inr ()) 0 t ((congrArg ψ h.symm).trans
          (hy2.trans (congrArg Bundle.TotalSpace.proj (hband t))))
      refine ⟨ofSphereThree (inv (Lc.band (Fin.cast hLc.symm 0) t).proj), fun hm => hy1
        ⟨_, hm, toSphereThree_ofSphereThree hne⟩, ?_⟩
      rw [toSphereThree_ofSphereThree hne]
      exact hy2
    let K : SpatialFramedLink := Skein.WritheForm.toSpatial K₀
    have hKF : K.IsApart F := fun i j x y h => disjoint_left.1 hd
      (FramedLink.mem_image.2 ⟨i, x, rfl⟩) (mem_iUnion.2 ⟨j, y, h.symm⟩)
    have hRK : R.IsApart K := fun i => absurd i.isLt (by omega)
    have hK1 : K.numComponents = 1 := (Fin.equiv_iff_eq.1 ⟨ι₀⟩).symm.trans hLc
    let c : Fin K.numComponents := ι₀ (Fin.cast hLc.symm 0)
    refine ⟨fun u => loopParity hKF hRK u ((fun _ => 1) ∘ ι.symm) c, ?_, ?_⟩
    · rw [hΦe]
      refine (sub_one_mul_apply_straightLink e ha Φ₀ hΦ₀p a₁ a₂ p Lc hLc hband).symm.trans
        (congrArg _ ?_)
      let hJF : (R.join K hRK).IsApart F := isApart_join hRK hRF hKF
      have hdJ := disjoint_image_of_isApart hJF
      let ι₁ : Fin Lc.numComponents ≃ Fin (R.numComponents + K.numComponents) :=
        ι₀.trans (finCongr (by
          show K.numComponents = R.numComponents + K.numComponents
          omega))
      have hι₁ : ∀ j, ι₁ j = Fin.natAdd R.numComponents (ι₀ j) := fun j => Fin.ext (by
        show ((ι₀ j : Fin K₀.numComponents) : ℕ) =
          R.numComponents + ((ι₀ j : Fin K₀.numComponents) : ℕ)
        omega)
      let Q : Fin (R.numComponents + K.numComponents) → ℂ[X] :=
        Fin.append (P ∘ ι.symm) fun c => if c ∈ Finset.univ then fermionColour r else 1
      have h1 := hΦ₀.apply_threadEach_of_band_eq g (R.join K hRK).toFramedLink hdJ Lc ι₁
        (fun j t => by
          refine Eq.trans ?_ (congrArg (fun i => tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)
            ((R.join K hRK).toFramedLink.band i t)) (hι₁ j).symm)
          refine (hK₀ j t).trans (congrArg (tangentMap (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree)) ?_)
          exact (congrArg₂ (fun x w => (⟨x, w⟩ : TangentBundle (𝓡 3) E3))
            (congrFun (SpatialFramedLink.join_curve_right hRK (ι₀ j)) t)
            (congrFun (SpatialFramedLink.join_framing_right hRK (ι₀ j)) t)).symm) Q
      refine (congrArg (fun f => Φ₀ (SkeinModule.threadEach M.orientation a Lc f))
        (funext fun j => ?_)).trans (h1.trans ?_)
      · exact ((congrArg Q (hι₁ j)).trans
          ((Fin.append_right (P ∘ ι.symm) _ _).trans (if_pos (Finset.mem_univ _)))).symm
      erw [← threadEach_join_eq_union hJF hdJ, Skein.SpaceBracket.spaceBracket_threadEach,
        ha.threadValue_fermionLoops hRF hRK hKF hJF (P := P ∘ ι.symm)
          (e := (fun _ => 1) ∘ ι.symm) (fun c => hP _) Finset.univ]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.prod_eq_single c (fun c' _ hc' => absurd (Fin.ext (by
        have := c'.isLt; have := c.isLt; omega)) hc') fun h => absurd (Finset.mem_univ _) h]
      exact mul_left_comm _ _ _
    · obtain ⟨γ₀, hγ₀⟩ := SpatialFramedLink.exists_isFrameCurve g K c fun t hm => by
        obtain ⟨j, s, hs⟩ := mem_iUnion.1 hm
        exact hKF c j t s hs.symm
      obtain ⟨γ, rfl⟩ := exists_offLift (X := L.image) hγ₀ fun t => hempty _
      have hKc : ∀ t, ψ (toSphereThree (K.curve c t)) =
          ē (lineLoop a₁ a₂ true (p, 1) (Circle.exp (2 * π * t))) := fun t =>
        (congrArg Bundle.TotalSpace.proj ((hK₀ _ t).symm.trans (hband t))).trans
          (proj_straightBand e a₁ a₂ p t)
      have hfoot : (PositiveFrames.foot M.orientation 3).comp
          ((⟨Subtype.val, continuous_subtype_val⟩ :
            C(↥(framesOver M.orientation L.imageᶜ), PositiveFrames M.orientation 3)).comp γ) =
          ē.comp (lineLoop a₁ a₂ true (p, 1)) := ContinuousMap.ext fun w => by
        obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq w
        exact (congrArg Bundle.TotalSpace.proj (hγ₀ t).1).trans (hKc t)
      -- the frames of the loop have constant coordinates
      have hsγ : s (closedCurveClass γ) = 0 := by
        obtain ⟨t₁, ht₁⟩ := Circle.exp_surjective p.1
        obtain ⟨t₂, ht₂⟩ := Circle.exp_surjective p.2
        refine hs0 γ (shearCLM a₁ a₂ ((2 * π, 0), 0)) (shearCLM a₁ a₂ ((0, 0), 1)) fun w => ?_
        obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq w
        refine ⟨((t₁, t₂), 0) + shearCLM a₁ a₂ ((2 * π * t, 0), 0), ?_, ?_⟩
        · refine (hγ₀ t).1.trans ?_
          rw [← framedPoint_shear e a₁ a₂ (p := p) (Prod.ext ht₁.symm ht₂.symm)]
          set g' := (shear a₁ a₂ p).trans e
          let q : ℝ →L[ℝ] Coords := ContinuousLinearMap.toSpanSingleton ℝ ((2 * π, 0), 0)
          have hq : ∀ u : ℝ, q u = (((2 * π * u, 0), 0) : Coords) := fun u => by
            simp [q, mul_comm u]
          have hcurve : (ψ ∘ toSphereThree) ∘ K.curve c =
              ((g' : Torus × Circle → M.carrier) ∘ cover) ∘ q := funext fun u => by
            refine (congrArg Bundle.TotalSpace.proj ((hK₀ _ u).symm.trans (hband u))).trans ?_
            show _ = g' (cover (q u))
            rw [hq]
            rfl
          have hf : MDifferentiableAt (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (K.curve c t) :=
            ((g.exterior_localDiffeomorph _ fun m => (by
              obtain ⟨j, s, hs⟩ := mem_iUnion.1 (toSphereThree_injective.mem_set_image.1 m)
              exact hKF c j t s hs.symm)).mdifferentiableAt (by simp)).comp _
                ((CircleSurgery.isLocalDiffeomorphAt_toSphereThree _).mdifferentiableAt (by simp))
          have hK : MDifferentiableAt 𝓘(ℝ) (𝓡 3) (K.curve c) t :=
            ((K.smooth c).differentiable (by simp) t).mdifferentiableAt
          rw [show (⟨K.curve c t, deriv (K.curve c) t⟩ : TangentBundle (𝓡 3) E3) =
            tangentMap 𝓘(ℝ) (𝓡 3) (K.curve c) ⟨t, (1 : ℝ)⟩ from Bundle.TotalSpace.ext rfl
              (heq_of_eq (by
                show deriv (K.curve c) t = mfderiv 𝓘(ℝ) 𝓘(ℝ, E3) (K.curve c) t (1 : ℝ)
                rw [mfderiv_eq_fderiv]
                rfl)),
            ← tangentMap_comp_at _ hf hK, hcurve, tangentMap_comp_at _
              ((g'.contMDiff.comp SectorTrace.contMDiff_cover).mdifferentiableAt (by simp))
              q.differentiableAt.mdifferentiableAt]
          refine congrArg (tangentMap 𝓘(ℝ, Coords) (𝓡 3) ((g' : Torus × Circle → M.carrier) ∘ cover))
            (Bundle.TotalSpace.ext (hq t) (heq_of_eq ?_))
          show mfderiv 𝓘(ℝ) 𝓘(ℝ, Coords) q t (1 : ℝ) = _
          rw [mfderiv_eq_fderiv, q.fderiv]
          exact (hq 1).trans (by simp)
        · refine (hγ₀ t).2.trans ?_
          rw [← framedPoint_shear e a₁ a₂ (p := p) (Prod.ext ht₁.symm ht₂.symm)]
          exact (hK₀ _ t).symm.trans (hband t)
      have hlp := hpar.loopParity_eq hKF hRK c γ hγ₀
      rw [hsγ, add_zero] at hlp
      refine ⟨?_, fun u hu => ⟨(p, 1), ?_⟩⟩
      · refine (hpar'.loopParity_eq hKF hRK c γ hγ₀).trans ?_
        rw [hs' γ, hsγ, zero_add, hfoot, apply_lineLoop, hα, hα, hα]
        simp
      · rw [exists_loop_linkingValue g hKF (hφ u hu) c (ē.comp (lineLoop a₁ a₂ true (p, 1)))
          fun t => (hKc t).symm]
        refine Eq.trans ?_ (congrArg (fun q : ZMod 2 => q +
          ∑ j, (SpinModular.loopLinking hKF c j : ZMod 2) * (u - v) j) hlp)
        simp only [loopParity, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
        ring
  choose S hSum hSv' hS using loop
  -- the parities whose classes vanish on the first two axes
  have hax : ∀ u, IsAdmissibleBeside hRF u ((fun _ => 1) ∘ ι.symm) → ∀ c : Bool × Bool,
      S c u = 1 + ((if c.1 then φ u (closedCurveClass (ē.comp (axis 0))) else 0) +
        (if c.2 then φ u (closedCurveClass (ē.comp (axis 1))) else 0) +
          φ u (closedCurveClass (ē.comp (axis 2)))) := fun u hu c => by
    obtain ⟨q, hq⟩ := hS c u hu
    rw [hq, apply_lineLoop]
    simp
  have hφv : φ v = 0 := (existsUnique_hom_spatial hτ g (hadd v hv)).unique (hφ v hv)
    fun d' γ' h₁ h₂ => by simp
  have hφv' : ∀ i, φ v' (closedCurveClass (ē.comp (axis i))) = if i = 2 then 1 else 0 := by
    have h00 := (hax v' hv' (false, false)).symm.trans (hSv' _)
    have h10 := (hax v' hv' (true, false)).symm.trans (hSv' _)
    have h01 := (hax v' hv' (false, true)).symm.trans (hSv' _)
    simp only [Bool.false_eq_true, if_true, if_false, zero_add, add_zero] at h00 h10 h01
    have e2 := add_left_cancel h00
    have e0 := add_left_cancel h10
    have e1 := add_left_cancel h01
    rw [e2] at e0 e1
    intro i
    fin_cases i
    · simpa using e0
    · simpa using e1
    · simpa using e2
  have hinj : ∀ u u', IsAdmissibleBeside hRF u ((fun _ => 1) ∘ ι.symm) →
      IsAdmissibleBeside hRF u' ((fun _ => 1) ∘ ι.symm) →
      (∀ i, φ u (closedCurveClass (ē.comp (axis i))) =
        φ u' (closedCurveClass (ē.comp (axis i)))) → u = u' := fun u u' hu hu' h => by
    obtain ⟨k, -, huniq⟩ := existsUnique_linkingValues g.tubes
      ((φ u).comp (singularHomologyMap 1 g.spatial))
    have he : φ u = φ u' := addMonoidHom_ext_axes e.toHomeomorph h
    exact sub_left_inj.1 ((huniq _ (hφ u hu)).trans (huniq _ (he ▸ hφ u' hu')).symm)
  have hX0 : ∀ u, ¬ IsAdmissibleBeside hRF u ((fun _ => 1) ∘ ι.symm) → X u = 0 := fun u hu =>
    mul_eq_zero_of_right _
      (ha.threadValue_eq_zero_of_not_isAdmissibleBeside hRF (fun c => hP _) hu)
  have hne : v ≠ v' := fun h => by
    have h2 := hφv' 2
    rw [← h, hφv] at h2
    simp at h2
  have hterm : ∀ u, (∑ c : Bool × Bool, paritySign (S c u) * X u) =
      if u = v then -4 * X u else if u = v' then 4 * X u else 0 := fun u => by
    by_cases hu : IsAdmissibleBeside hRF u ((fun _ => 1) ∘ ι.symm)
    · rw [← Finset.sum_mul]
      simp only [hax u hu, sum_paritySign_turns]
      by_cases h1 : u = v
      · subst h1
        simp [hφv, paritySign_one]
      by_cases h2 : u = v'
      · subst h2
        simp [hφv', hne.symm, CharTwo.add_self_eq_zero]
      rw [if_neg h1, if_neg h2, if_neg, zero_mul]
      rintro ⟨hx, hy⟩
      have hw : ∀ q : ZMod 2, q = 0 ∨ q = 1 := by decide
      rcases hw (φ u (closedCurveClass (ē.comp (axis 2)))) with hz | hz
      · exact h1 (hinj u v hu hv fun i => by
          fin_cases i <;> simp [hφv, hx, hy, hz])
      · exact h2 (hinj u v' hu hv' fun i => by
          fin_cases i <;> simp [hφv', hx, hy, hz])
    · simp [hX0 u hu]
  have key : (4 : ℂ) * Φ (SkeinModule.mk M.orientation ℂ a (FramedLink.emptyLink _ _)) =
      ((r - 1 : ℕ) : ℂ) * (-4 * X v + 4 * X v') := by
    rw [show (4 : ℂ) * Φ (SkeinModule.mk M.orientation ℂ a (FramedLink.emptyLink _ _)) =
      ∑ c : Bool × Bool, ((r - 1 : ℕ) : ℂ) * ∑ u, paritySign (S c u) * X u from by
        rw [← Finset.sum_congr rfl fun c _ => hSum c]
        simp, ← Finset.mul_sum, Finset.sum_comm]
    refine congrArg _ ?_
    rw [Finset.sum_congr rfl fun u _ => hterm u, Finset.sum_eq_add v v' hne
      (fun u _ hu => by rw [if_neg hu.1, if_neg hu.2]) (by simp) (by simp), if_pos rfl,
      if_neg hne.symm, if_pos rfl]
  show ((r - 1 : ℕ) : ℂ) * (X v - X v') = _
  linear_combination (1 / 4 : ℂ) * key

end Canon.ThreeTorus

end
