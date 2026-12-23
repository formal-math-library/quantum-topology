/-
The cyclic order of a Farey set is counterclockwise for one of the two orientations.
-/
import Canon.Lemmas.FareySet.SymmetryLifts
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Topology.PlanarSign
import Canon.Lemmas.Topology.PlanarSignConstant
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

/-!
# The orientation given by the cyclic order of the cusps

The drawing of the universal cover in the disc reads the positive parametrisations of the cover
either all with local degree one or all with local degree minus one, since the cover is connected
and both conditions are open.  So either the cyclic order of the cusps or its reverse is
counterclockwise for a given orientation of the surface.

## Main results

* `FareySet.exists_positive_parametrisation`: positive parametrisations of the cover.
* `FareySet.IdealTriangulation.inducesOrientation_or_dual`: the dichotomy.
-/

open scoped Manifold Topology ComplexConjugate
open Filter Set

namespace FareySet

/-- The strict cyclic order of angles is reversed by negation. -/
theorem sbtw_neg_angle {a b c : Real.Angle} : sbtw (-a) (-b) (-c) ↔ sbtw c b a := by
  have hb : ∀ u v : Real.Angle, |u.toReal - v.toReal| < 2 * Real.pi := fun u v =>
    abs_sub_lt_iff.2 ⟨by linarith [u.toReal_le_pi, v.neg_pi_lt_toReal],
      by linarith [v.toReal_le_pi, u.neg_pi_lt_toReal]⟩
  have hb' : ∀ u v : Real.Angle, |-u.toReal - -v.toReal| < 2 * Real.pi := fun u v => by
    rw [neg_sub_neg]; exact hb v u
  conv_lhs => rw [← a.coe_toReal, ← b.coe_toReal, ← c.coe_toReal]
  conv_rhs => rw [← a.coe_toReal, ← b.coe_toReal, ← c.coe_toReal]
  rw [← Real.Angle.coe_neg, ← Real.Angle.coe_neg, ← Real.Angle.coe_neg,
    sbtw_coe_angle_iff_of_abs_sub_lt (hb' a b) (hb' b c) (hb' a c),
    sbtw_coe_angle_iff_of_abs_sub_lt (hb c b) (hb b a) (hb c a)]
  simp only [neg_lt_neg_iff]
  tauto

variable {S E : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) 1 S]
  [TopologicalSpace E] {o : Manifold.Orientation 𝓘(ℝ, ℂ) S}

/-- Conjugation of the plane reverses the standard orientation. -/
theorem preservesAt_conj_neg_plane (a : ℂ) :
    DiscModel.plane.PreservesAt (-DiscModel.plane) (fun z : ℂ => conj z) a := by
  have hd : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => conj z) a
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
    hasMFDerivAt_iff_hasFDerivAt.2 Complex.conjCLE.hasFDerivAt
  refine ⟨Complex.conjLIE.toLinearEquiv, fun v => by rw [hd.mfderiv]; rfl, ?_⟩
  refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
  exact (_root_.Orientation.map_eq_neg_iff_det_neg (M := ℂ) _ Complex.conjLIE.toLinearEquiv
    (by simp)).2 (by rw [DiscModel.det_conj_equiv]; norm_num)

variable (o) in
/-- Every point of a cover of an oriented surface lies in a parametrised disc on which the
parametrisation is positive. -/
theorem exists_positive_parametrisation {p : E → S} (hp : IsLocalHomeomorph p) (e : E) :
    ∃ (Q : OpenPartialHomeomorph ℂ E) (a : ℂ), a ∈ Q.source ∧ Q a = e ∧
      ∀ᶠ z in 𝓝 a, DiscModel.plane.PreservesAt o (p ∘ Q) z := by
  obtain ⟨P, hP, hPp⟩ := hp e
  set φ := chartAt ℂ (p e) with hφ
  have hxs : p e ∈ φ.source := mem_chart_source ℂ (p e)
  have hat : φ (p e) ∈ φ.target := φ.map_source hxs
  set Q₀ : OpenPartialHomeomorph ℂ E := φ.symm.trans P.symm with hQ₀
  have hQe : Q₀ (φ (p e)) = e := by
    simp only [hQ₀, OpenPartialHomeomorph.coe_trans, Function.comp_apply, φ.left_inv hxs]
    rw [congrFun hPp e, P.left_inv hP]
  have ha₀ : φ (p e) ∈ Q₀.source := by
    simp only [hQ₀, OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      Set.mem_inter_iff, Set.mem_preimage, φ.left_inv hxs]
    exact ⟨hat, congrFun hPp e ▸ P.map_source hP⟩
  have heq : ∀ z ∈ Q₀.source, p (Q₀ z) = φ.symm z := fun z hz => by
    simp only [hQ₀, OpenPartialHomeomorph.coe_trans, Function.comp_apply]
    rw [congrFun hPp]
    exact P.right_inv hz.2
  have hsm : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φ.symm (φ (p e)) :=
    contMDiffOn_chart_symm.contMDiffAt (φ.open_target.mem_nhds hat)
  have hbij : Function.Bijective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ.symm (φ (p e))) :=
    (mdifferentiable_chart (p e)).symm.mfderiv_bijective hat
  rcases Manifold.Orientation.preservesAt_or_neg DiscModel.plane o hbij with h | h
  · refine ⟨Q₀, φ (p e), ha₀, hQe, ?_⟩
    filter_upwards [h.eventually hsm,
      (Q₀.open_source.eventually_mem ha₀).eventually_nhds] with z hz hzs
    exact hz.congr_of_eventuallyEq (hzs.mono fun w hw => (heq w hw).symm)
  · set Q : OpenPartialHomeomorph ℂ E :=
      Complex.conjLIE.toHomeomorph.toOpenPartialHomeomorph.trans Q₀ with hQ
    set a := conj (φ (p e)) with ha
    have hQa : conj a = φ (p e) := by rw [ha, Complex.conj_conj]
    have hmem : a ∈ Q.source := by
      refine ⟨Set.mem_univ _, ?_⟩
      show conj a ∈ Q₀.source
      rw [hQa]; exact ha₀
    have hQe' : Q a = e := by
      show Q₀ (conj a) = e
      rw [hQa, hQe]
    have hc : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 (fun z : ℂ => conj z) a :=
      Complex.conjCLE.contDiff.contDiffAt.contMDiffAt
    have hsm' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 φ.symm (conj a) := by rwa [hQa]
    have hcomp : DiscModel.plane.PreservesAt o (φ.symm ∘ fun z : ℂ => conj z) a :=
      Manifold.Orientation.PreservesAt.comp
        (show (-DiscModel.plane).PreservesAt o φ.symm (conj a) by
          rw [hQa]; exact h.of_neg_right)
        (preservesAt_conj_neg_plane a) (hsm'.mdifferentiableAt one_ne_zero)
        (hc.mdifferentiableAt one_ne_zero)
    refine ⟨Q, a, hmem, hQe', ?_⟩
    filter_upwards [hcomp.eventually (ContMDiffAt.comp a hsm' hc),
      (Q.open_source.eventually_mem hmem).eventually_nhds] with z hz hzs
    exact hz.congr_of_eventuallyEq (hzs.mono fun w hw => (heq (conj w) hw.2).symm)

/-- The points at which a drawing reads some positive parametrisation with local degree one form
an open set. -/
theorem isOpen_setOf_drawing {p : E → S} (hp : IsLocalHomeomorph p) {k : E → ℂ}
    (hc : Continuous k) (hi : Function.Injective k) :
    IsOpen {e : E | ∃ (σ : ℂ → E) (a : ℂ), σ a = e ∧ (∀ᶠ z in 𝓝 a, ContinuousAt σ z) ∧
      DiscModel.plane.PreservesAt o (p ∘ σ) a ∧ IsOrientationPreservingAt (k ∘ σ) a} := by
  rw [isOpen_iff_mem_nhds]
  intro e he
  obtain ⟨Q, a, ha, rfl, hpos⟩ := exists_positive_parametrisation o hp e
  have hQc : ∀ᶠ z in 𝓝 a, ContinuousAt Q z :=
    (Q.open_source.eventually_mem ha).mono fun z hz => Q.continuousAt hz
  have hop := isOrientationPreservingAt_drawing hp hc hi he hQc hpos.self_of_nhds
  have hev := Complex.eventually_isOrientationPreservingAt Q.open_source
    (hc.comp_continuousOn Q.continuousOn) (fun u hu v hv huv => Q.injOn hu hv (hi huv)) ha hop
  rw [← Q.map_nhds_eq ha, mem_map]
  filter_upwards [hev, hpos, hQc.eventually_nhds] with z h1 h2 h3
  exact ⟨Q, z, rfl, h3, h2, h1⟩

namespace IdealTriangulation

variable {G C ι : Type*} [Group G] [CircularOrder C] [MulAction G C] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → S} {cusp : C → Filter E}

variable (o) in
/-- **One of the two cyclic orders of the cusps is counterclockwise for a given orientation.** -/
theorem inducesOrientation_or_dual (T : IdealTriangulation G p cusp ι) :
    InducesOrientation o p cusp ∨
      InducesOrientation o p fun c : Cᵒᵈ => cusp (OrderDual.ofDual c) := by
  have hp : IsLocalHomeomorph p := T.isQuotientCoveringMap.isCoveringMap.isLocalHomeomorph
  obtain ⟨h, θ, hc, hi, hlt, hlim, hθ⟩ := T.exists_disc
  set h' : E → ℂ := fun e => conj (h e) with hh'
  have hc' : Continuous h' := Complex.continuous_conj.comp hc
  have hi' : Function.Injective h' := fun a b hab => hi ((starRingEnd ℂ).injective hab)
  set A : Set E := {e : E | ∃ (σ : ℂ → E) (a : ℂ), σ a = e ∧ (∀ᶠ z in 𝓝 a, ContinuousAt σ z) ∧
    DiscModel.plane.PreservesAt o (p ∘ σ) a ∧ IsOrientationPreservingAt (h ∘ σ) a} with hA
  set B : Set E := {e : E | ∃ (σ : ℂ → E) (a : ℂ), σ a = e ∧ (∀ᶠ z in 𝓝 a, ContinuousAt σ z) ∧
    DiscModel.plane.PreservesAt o (p ∘ σ) a ∧ IsOrientationPreservingAt (h' ∘ σ) a} with hB
  have hcov : ∀ e, e ∈ A ∨ e ∈ B := fun e => by
    obtain ⟨Q, a, ha, hQa, hpos⟩ := exists_positive_parametrisation o hp e
    have hQc : ∀ᶠ z in 𝓝 a, ContinuousAt Q z :=
      (Q.open_source.eventually_mem ha).mono fun z hz => Q.continuousAt hz
    exact (Complex.isOrientationPreservingAt_or_conj Q.open_source
      (hc.comp_continuousOn Q.continuousOn) (fun u hu v hv huv => Q.injOn hu hv (hi huv)) ha).imp
        (fun h1 => ⟨Q, a, hQa, hQc, hpos.self_of_nhds, h1⟩)
        fun h1 => ⟨Q, a, hQa, hQc, hpos.self_of_nhds, h1⟩
  have hdis : ∀ e, e ∈ A → e ∉ B := fun e he he' => by
    obtain ⟨σ, a, rfl, hσ, hσo, hop⟩ := he
    exact Complex.not_isOrientationPreservingAt_conj hop
      (isOrientationPreservingAt_drawing hp hc' hi' he' hσ hσo)
  have hcl : IsClopen A := by
    refine ⟨?_, isOpen_setOf_drawing hp hc hi⟩
    rw [← isOpen_compl_iff, show Aᶜ = B from Set.ext fun e =>
      ⟨fun he => (hcov e).resolve_left he, fun he he' => hdis e he' he⟩]
    exact isOpen_setOf_drawing hp hc' hi'
  rcases isClopen_iff.1 hcl with h0 | h1
  · refine Or.inr ⟨h', fun c => -θ (OrderDual.ofDual c), hc', hi',
      fun e => (RCLike.norm_conj _).trans_lt (hlt e), fun c => ?_, fun a b c => ?_,
      fun e => (hcov e).resolve_left (by rw [h0]; exact Set.notMem_empty e)⟩
    · rw [Real.Angle.toCircle_neg, Circle.coe_inv_eq_conj]
      exact (Complex.continuous_conj.tendsto _).comp (hlim _)
    · rw [sbtw_neg_angle]
      exact hθ _ _ _
  · exact Or.inl ⟨h, θ, hc, hi, hlt, hlim, hθ, fun e => h1.ge (Set.mem_univ e)⟩

end IdealTriangulation

end FareySet
