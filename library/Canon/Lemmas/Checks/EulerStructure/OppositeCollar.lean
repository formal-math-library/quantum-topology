/-
Turaev's opposite of a smooth Euler structure, made in a collar of the boundary tori.
-/
import Canon.EulerStructure.Opposite

/-!
# The opposite of a relative vector field in a collar

Turaev turns the negative of a relative vector field `u` in a collar of the boundary tori: with the
collar coordinate `s`, zero on the boundary, the opposite field is `cos (π s) u + sin (π s) w`,
where `w` is a canonical field of the tori, and `-u` outside the collar.  The library turns the
field by a homotopy over the whole of `M`.  Every relative vector field has Turaev's collar, as
close to the boundary as one likes, and the class of his field is that of the library.
-/

open scoped Manifold Topology
open Set

noncomputable section

namespace Checks.EulerStructure

open SmoothEulerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace.MetrizableSpace M]

omit [FiniteDimensional ℝ E] [TopologicalSpace.MetrizableSpace M] in
/-- The points where two continuous vector fields are independent form an open set. -/
theorem isOpen_setOf_linearIndependent_pair {u w : ∀ x : M, TangentSpace I x}
    (hu : Continuous fun x => (⟨x, u x⟩ : TangentBundle I M))
    (hw : Continuous fun x => (⟨x, w x⟩ : TangentBundle I M)) :
    IsOpen {x | LinearIndependent ℝ ![u x, w x]} := by
  have key : ∀ x, LinearIndependent ℝ ![u x, w x] ↔
      ∀ z ∈ Metric.sphere (0 : ℂ) 1, z.re • u x + z.im • w x ≠ 0 := by
    intro x
    rw [LinearIndependent.pair_iff]
    refine ⟨fun h z hz h0 => ?_, fun h a b hab => ?_⟩
    · obtain ⟨h1, h2⟩ := h _ _ h0
      have : z = 0 := Complex.ext h1 h2
      simp [this] at hz
    · by_contra hne
      have hz : (⟨a, b⟩ : ℂ) ≠ 0 := fun h => hne ⟨congrArg Complex.re h, congrArg Complex.im h⟩
      refine h ((‖(⟨a, b⟩ : ℂ)‖⁻¹ : ℝ) • ⟨a, b⟩) (by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hz)]) ?_
      rw [Complex.smul_re, Complex.smul_im, smul_assoc, smul_assoc, ← smul_add]
      exact (congrArg _ hab).trans (smul_zero _)
  simp_rw [key]
  refine isOpen_iff_eventually.2 fun y hy => ?_
  refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun z hz => ?_
  have h1 : IsOpen {q : ℂ × M | q.1.re • u q.2 + q.1.im • w q.2 ≠ 0} :=
    Manifold.isOpen_setOf_tangent_ne_zero (p := fun q : ℂ × M => q.2)
      (Manifold.continuous_tangent_smul_add_smul (p := fun q : ℂ × M => q.2)
        (hu.comp continuous_snd) (hw.comp continuous_snd) (by fun_prop) (by fun_prop))
  exact (continuous_swap.tendsto (y, z)).eventually (h1.mem_nhds (hy z hz))

/-- **Turaev's construction of `e⁻¹`.**  Let `u` be a relative vector field on a manifold bounded
by tori and `U` an open set which contains the boundary.  There are a canonical field `w` of the
tori, continued to `M`, and a function `s` with values in `[0, 1]`, zero on the boundary and `1`
outside `U`, such that `u` and `w` are independent where `s < 1`; and the opposite of the class of
`u` is represented by the field `cos (π s) u + sin (π s) w`, which is `-u` outside `U`. -/
theorem exists_conj_mk_eq_collar [HasTorusBoundary I M] {u : ∀ x : M, TangentSpace I x}
    (hu : IsRelativeVectorField I u) {U : Set M} (hU : IsOpen U) (hbU : I.boundary M ⊆ U) :
    ∃ (w : ∀ x : M, TangentSpace I x) (s : M → ℝ),
      IsCanonicalField I w ∧ Continuous (fun x => (⟨x, w x⟩ : TangentBundle I M)) ∧
      Continuous s ∧ (∀ x, s x ∈ Icc (0 : ℝ) 1) ∧ (∀ x ∈ I.boundary M, s x = 0) ∧
      (∀ x ∉ U, s x = 1) ∧ (∀ x, s x < 1 → LinearIndependent ℝ ![u x, w x]) ∧
      ∃ hv : IsRelativeVectorField I
          fun x => Real.cos (Real.pi * s x) • u x + Real.sin (Real.pi * s x) • w x,
        (mk u hu).conj =
          mk (fun x => Real.cos (Real.pi * s x) • u x + Real.sin (Real.pi * s x) • w x) hv := by
  let : MetricSpace M := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨w, hwc, hw⟩ := exists_circleField (I := I) (M := M) (P := IsTorusParametrisation I)
    (fun _ h => h) HasTorusBoundary.exists_parametrisation
  have hV := isOpen_setOf_linearIndependent_pair hu.1 hwc
  have hbV : ∀ x ∈ I.boundary M, LinearIndependent ℝ ![u x, w x] := by
    intro x hx
    obtain ⟨c, hc, ⟨p, rfl⟩, hwp⟩ := hw x hx
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    by_contra h
    rw [hwp p] at hab
    exact smul_outward_add_smul_mfderiv_ne_zero ((hc.contMDiff p).mdifferentiableAt one_ne_zero)
      hc.mem_boundary (hc.injective_mfderiv p) (hu.2.2 _ hx) (by simp) (by tauto) hab
  obtain ⟨s, hs0, hs1, hsI⟩ := exists_continuous_zero_one_of_isClosed
    (ModelWithCorners.isClosed_boundary (I := I) (M := M) (n := 1) one_ne_zero)
    (hU.inter hV).isClosed_compl (disjoint_left.2 fun x hx h => h ⟨hbU hx, hbV x hx⟩)
  have hind : ∀ x, s x < 1 → LinearIndependent ℝ ![u x, w x] := fun x hx => by
    by_contra h
    exact hx.ne (hs1 fun h' => h h'.2)
  -- the library's homotopy from `-u` to the field of the collar
  let G : ℝ → ∀ x : M, TangentSpace I x := fun t x =>
    -Real.cos (Real.pi * (t * (1 - s x))) • u x + Real.sin (Real.pi * (t * (1 - s x))) • w x
  have hG : Continuous fun z : ℝ × M => (⟨z.2, G z.1 z.2⟩ : TangentBundle I M) :=
    Manifold.continuous_tangent_smul_add_smul (p := fun z : ℝ × M => z.2)
      (hu.1.comp continuous_snd) (hwc.comp continuous_snd) (by fun_prop) (by fun_prop)
  have hopp : IsOppositeField I u
      fun x => Real.cos (Real.pi * s x) • u x + Real.sin (Real.pi * s x) • w x := by
    refine ⟨w, G, hw, hG.continuousOn, fun t _ x h => ?_, fun x => ⟨by simp [G], ?_⟩,
      fun t _ x hx => by simp [G, show s x = 0 from hs0 hx]⟩
    · rcases (hsI x).2.lt_or_eq with hx | hx
      · obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 (hind x hx) _ _ h
        have h3 := Real.sin_sq_add_cos_sq (Real.pi * (t * (1 - s x)))
        rw [h2, neg_eq_zero.1 h1] at h3
        norm_num at h3
      · simp [G, hx, hu.2.1 x] at h
    · simp [G, mul_sub, Real.cos_pi_sub, Real.sin_pi_sub]
  refine ⟨w, s, hw, hwc, s.continuous, hsI, fun x hx => hs0 hx, fun x hx => hs1 fun h => hx h.1,
    hind, hopp.isRelativeVectorField hu, Quotient.sound ?_⟩
  exact (Classical.choose_spec (exists_isOppositeField hu)).homologous hopp
    (.of_isRelativeVectorField hu)

end Checks.EulerStructure
