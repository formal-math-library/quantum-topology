/-
Smooth marks of tame circles on a surface.
-/
import Canon.DefectTQFT.Proofs.RTDefect.AnnulusSmoothing
import Canon.DefectTQFT.Proofs.RTDefect.Value.Pattern
import Canon.DefectTQFT.RTDefect.Proofs.Marks.Bicollar
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Surface.TorusOrientation

/-!
# Tame circles have marks

Tame circles on a surface are carried by a motion of the surface to the middles of disjoint
positive smooth annuli, so they have a smooth model.

## Main results

* `FieldTheoryResults.RTDefect.motionOfIsotopy`: an isotopy from the identity as a motion.
* `FieldTheoryResults.RTDefect.nonempty_circleMarks`: tame circles have a smooth model.
-/

open Set Filter Function Topology CategoryTheory MonoidalCategory BordismB DefectTQFT.RTDefect
open scoped Manifold ContDiff unitInterval

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

section Isotopy

variable {X : Type*} [TopologicalSpace X]

/-- The stages of an isotopy from the identity form a motion. -/
def motionOfIsotopy (F : I × X ≃ₜ I × X) (hF : ∀ p, (F p).1 = p.1)
    (h0 : ∀ x, F (0, x) = (0, x)) : Motion X where
  toHomeomorph s :=
    { toFun := fun x => (F (s, x)).2
      invFun := fun y => (F.symm (s, y)).2
      left_inv := fun x => by
        show (F.symm (s, (F (s, x)).2)).2 = x
        rw [show (s, (F (s, x)).2) = F (s, x) from Prod.ext (hF (s, x)).symm rfl,
          F.symm_apply_apply]
      right_inv := fun y => by
        have h1 : (F.symm (s, y)).1 = s := by
          have := hF (F.symm (s, y))
          rw [F.apply_symm_apply] at this
          exact this.symm
        show (F (s, (F.symm (s, y)).2)).2 = y
        rw [show (s, (F.symm (s, y)).2) = F.symm (s, y) from Prod.ext h1.symm rfl,
          F.apply_symm_apply] }
  continuous_uncurry := continuous_snd.comp F.continuous
  zero_apply x := by
    show (F (0, x)).2 = x
    rw [h0]

/-- An isotopy to `d` from the identity gives a motion ending in `d`. -/
theorem exists_motion_last {d : X ≃ₜ X} (h : Canon.AreIsotopic (Homeomorph.refl X) d) :
    ∃ m : Motion X, m.last = d := by
  obtain ⟨F, hF, h0, h1⟩ := h
  refine ⟨motionOfIsotopy F hF fun x => h0 x, Homeomorph.ext fun x => ?_⟩
  show (F (1, x)).2 = d x
  rw [h1]

end Isotopy

section Band

variable {S : BordismB.ClosedOrientedManifold 2}

/-- A smooth band, run backwards where necessary, is positive. -/
theorem exists_preserves_band {g : Circle × ℝ → S.carrier}
    (hg : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ g) :
    ∃ f : Circle ≃ₜ Circle, f 1 = 1 ∧
      IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ (g ∘ Prod.map f id) ∧
      (Surface.circleOrientation.prod DefectTQFT.FRS.realLine).Preserves S.orientation
        (g ∘ Prod.map f id) := by
  set o := Surface.circleOrientation.prod DefectTQFT.FRS.realLine
  have hn : (1 : WithTop ℕ∞) ≤ ∞ := by simp
  rcases Manifold.Orientation.preservesAt_or_neg o S.orientation
      ((hg (1, 0)).mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
  · exact ⟨Homeomorph.refl _, rfl, hg, fun p => h.of_isPreconnected_of_isLocalDiffeomorphAt hn
      isPreconnected_univ (fun y _ => hg y) (mem_univ _) (mem_univ p)⟩
  · let R : Diffeomorph ((𝓡 1).prod 𝓘(ℝ)) ((𝓡 1).prod 𝓘(ℝ)) (Circle × ℝ) (Circle × ℝ) ∞ :=
      { toEquiv := (Equiv.inv Circle).prodCongr (Equiv.refl ℝ)
        contMDiff_toFun := (contMDiff_inv (𝓡 1) ∞).prodMap contMDiff_id
        contMDiff_invFun := (contMDiff_inv (𝓡 1) ∞).prodMap contMDiff_id }
    have hR : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞
        (g ∘ Prod.map (fun z : Circle => z⁻¹) id) := fun p =>
      (R.isLocalDiffeomorph p).comp (𝓡 2) S.carrier (hg _)
    refine ⟨Homeomorph.inv Circle, inv_one, hR, fun p => ?_⟩
    refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt hn
      isPreconnected_univ (fun y _ => hR y) (mem_univ ((1 : Circle), (0 : ℝ))) ?_ (mem_univ p)
    have h1 : o.PreservesAt (-o) (Prod.map (fun z : Circle => z⁻¹) id) ((1 : Circle), (0 : ℝ)) := by
      have := Manifold.Orientation.PreservesAt.prodMap (o₂ := DefectTQFT.FRS.realLine) (g := id)
        (p := ((1 : Circle), (0 : ℝ))) (Surface.reverses_circleOrientation_inv (1 : Circle))
        (Manifold.Orientation.preservesAt_id _ _)
        ((contMDiff_inv (𝓡 1) 1).mdifferentiableAt one_ne_zero) mdifferentiableAt_id
      rwa [Manifold.Orientation.neg_prod] at this
    have h2 : (-o).PreservesAt S.orientation g ((1 : Circle)⁻¹, (0 : ℝ)) := by
      rw [inv_one]
      exact h.of_neg_right
    exact Manifold.Orientation.PreservesAt.comp (g := g)
      (f := Prod.map (fun z : Circle => z⁻¹) id) (x := ((1 : Circle), (0 : ℝ))) h2 h1
      (((hg ((1 : Circle)⁻¹, (0 : ℝ))).contMDiffAt).mdifferentiableAt (by simp))
      ((((contMDiff_inv (𝓡 1) ∞).prodMap contMDiff_id) _).mdifferentiableAt (by simp))

end Band

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A pattern whose colours are locally constant has one colour along a connected set. -/
theorem colour_eq_of_isPreconnected {X : Type*} [TopologicalSpace X]
    {W : WallPattern θ X} (hW : ∀ x : W.support, ∀ᶠ y in 𝓝 x, W.colour y = W.colour x)
    {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] {γ : T → W.support}
    (hγ : Continuous γ) (s t : T) : W.colour (γ s) = W.colour (γ t) := by
  have h : IsLocallyConstant fun s => W.colour (γ s) := IsLocallyConstant.iff_eventually_eq _ |>.2
    fun s => (hγ.tendsto s).eventually (hW (γ s))
  exact h.apply_eq_of_preconnectedSpace s t

omit [Preadditive C] [MonoidalPreadditive C] in
/-- **Tame circles have marks.** -/
theorem nonempty_circleMarks {S : BordismB.ExtendedSurface}
    (W : WallPattern θ S.surface.carrier) (hW : W.IsTameOn 2 univ) :
    Nonempty (CircleMarks W) := by
  have : SecondCountableTopology S.surface.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) _
  have hX : Canon.manifoldInterior 2 S.surface.carrier = univ := eq_univ_of_forall fun x =>
    ⟨chartAt (EuclideanSpace ℝ (Fin 2)) x, mem_chart_source _ x⟩
  obtain ⟨n, c, hc, hcS, hcF⟩ := exists_annuli hX hW.isClosed (F := W.front)
    fun x hx => (hW.exists_chart x ⟨hx, mem_univ _⟩).imp fun φ hφ => ⟨hφ.1, hφ.2⟩
  obtain ⟨d, hd, hdband⟩ := exists_smoothing_annuli c hc
  obtain ⟨m, rfl⟩ := exists_motion_last hd
  let sq : ℝ → ℝ := OpenPartialHomeomorph.univBall (0 : ℝ) 1
  let squash : PartialDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ℝ ℝ ∞ :=
    { toPartialEquiv := (OpenPartialHomeomorph.univBall (0 : ℝ) 1).toPartialEquiv
      open_source := (OpenPartialHomeomorph.univBall (0 : ℝ) 1).open_source
      open_target := (OpenPartialHomeomorph.univBall (0 : ℝ) 1).open_target
      contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
      contMDiffOn_invFun := by
        refine ContDiffOn.contMDiffOn ?_
        show ContDiffOn ℝ ∞ _ (OpenPartialHomeomorph.univBall (0 : ℝ) 1).target
        rw [OpenPartialHomeomorph.univBall_target _ one_pos]
        exact OpenPartialHomeomorph.contDiffOn_univBall_symm }
  have hsd : IsLocalDiffeomorph 𝓘(ℝ) 𝓘(ℝ) ∞ sq := fun r =>
    squash.isLocalDiffeomorphAt _ _ _ (show r ∈ (OpenPartialHomeomorph.univBall (0 : ℝ) 1).source by
      simp)
  have hs0 : sq 0 = 0 := OpenPartialHomeomorph.univBall_apply_zero 0 1
  have hsI : ∀ r, sq r ∈ Icc (-1 : ℝ) 1 := fun r => by
    have h := (OpenPartialHomeomorph.univBall (0 : ℝ) 1).map_source (x := r) (by simp)
    rw [OpenPartialHomeomorph.univBall_target _ one_pos, Real.ball_eq_Ioo, zero_sub, zero_add] at h
    exact Ioo_subset_Icc_self h
  have hsi : Function.Injective sq := fun a b hab =>
    (OpenPartialHomeomorph.univBall (0 : ℝ) 1).injOn (by simp) (by simp) hab
  have hssign : ∀ r, (0 < r → 0 < sq r) ∧ (r < 0 → sq r < 0) := fun r => by
    have hr : sq r = (√(1 + ‖r‖ ^ 2))⁻¹ * r := by
      simp [sq, OpenPartialHomeomorph.univBall, OpenPartialHomeomorph.univUnitBall,
        OpenPartialHomeomorph.unitBallBall]
    have : 0 < (√(1 + ‖r‖ ^ 2))⁻¹ := by positivity
    rw [hr]
    exact ⟨mul_pos this, mul_neg_of_pos_of_neg this⟩
  let g : Fin n → Circle × ℝ → S.surface.carrier := fun a q => m.last (c ((a, q.1), sq q.2))
  have hg : ∀ a, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) (𝓡 2) ∞ (g a) := fun a q =>
    (((Diffeomorph.refl (𝓡 1) Circle ∞).isLocalDiffeomorph q.1).prodMap (hsd q.2)).comp (𝓡 2)
      S.surface.carrier (hdband a q.1 (sq q.2) (hsI _))
  choose f hf1 hfd hfo using fun a => exists_preserves_band (hg a)
  have hmid : ∀ a z, c ((a, z), 0) ∈ W.support := fun a z => hcS ▸ mem_range_self (a, z)
  refine ⟨⟨m, ⟨n, fun a => g a ∘ Prod.map (f a) id, hfd, hfo, ?_,
    fun a => W.colour ⟨_, hmid a 1⟩⟩, ?_, fun a z => ⟨?_, ?_⟩, fun a z h => ?_⟩⟩
  · rintro ⟨a, z, r⟩ ⟨b, w, s⟩ h
    have := hc.injective (m.last.injective h)
    simp only [Prod.map_fst, Prod.map_snd, id_eq, Prod.mk.injEq] at this
    obtain ⟨⟨rfl, hzw⟩, hrs⟩ := this
    rw [(f a).injective hzw, hsi hrs]
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨⟨a, z⟩, rfl⟩ := hcS.symm ▸ hx
      exact ⟨(a, (f a).symm z), by simp [g, hs0]⟩
    · rintro ⟨⟨a, z⟩, rfl⟩
      exact ⟨c ((a, f a z), 0), hmid _ _, by simp [g, hs0]⟩
  · filter_upwards [self_mem_nhdsWithin] with r hr
    simpa [g] using (hcF (a, f a z) (sq r)).1 ((hssign r).1 hr)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    simpa [g] using (hcF (a, f a z) (sq r)).2 ((hssign r).2 hr)
  · have hpt : m.last.symm ((g a ∘ Prod.map (f a) id) (z, 0)) = c ((a, f a z), 0) := by
      simp [g, hs0]
    refine (congrArg W.colour (Subtype.ext (a2 := ⟨c ((a, f a z), 0), hmid a (f a z)⟩) hpt)).trans ?_
    exact colour_eq_of_isPreconnected hW.eventually_colour_eq
      (γ := fun w : Circle => (⟨c ((a, w), 0), hmid a w⟩ : W.support))
      ((hc.continuous.comp (by fun_prop)).subtype_mk _) (f a z) 1

end FieldTheoryResults.RTDefect

end
