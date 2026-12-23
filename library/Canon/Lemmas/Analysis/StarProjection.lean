import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Complex.Circle
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Orthogonal projections of a finite-dimensional real inner product space

Lemmas on star projections (self-adjoint idempotent operators, that is, orthogonal projections) of
a finite-dimensional real inner product space `E`, stated for Mathlib's `IsStarProjection` on
`E →L[ℝ] E`.  They are the linear algebra and the point-set topology behind the real Grassmannian
of `E` in its model as a space of projections.

## Main results

* `StarProjection.trace_eq_finrank_range`: the trace of a star projection is its rank.
* `StarProjection.isCompact_setOf_finrank_range_eq`: the star projections of a given rank form a
  compact set of operators.
* `StarProjection.exists_unitary_conj_eq`: two star projections of the same rank are conjugate by
  an orthogonal transformation.
* `StarProjection.compactSpace_unitary`: the orthogonal group of `E` is compact.
* `StarProjection.lineProj`: the orthogonal projections of rank one of the complex plane, as a
  family parametrised by the unit circle (`eq_lineProj`, `finrank_range_lineProj`).
* `StarProjection.isStarProjection_map`, `StarProjection.range_map`: a star projection `P` is
  transported along a linear isometric embedding `φ` to the star projection `φ P φ*` onto the
  image of the range of `P`.
-/

open Module ComplexConjugate

namespace StarProjection

section General

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The trace of a star projection is the dimension of its range. -/
theorem trace_eq_finrank_range {P : E →L[ℝ] E} (hP : IsStarProjection P) :
    LinearMap.trace ℝ E (P : E →ₗ[ℝ] E) = finrank ℝ P.range := by
  have h : LinearMap.IsProj P.range (P : E →ₗ[ℝ] E) := by
    refine ⟨fun x => ⟨x, rfl⟩, ?_⟩
    rintro _ ⟨y, rfl⟩
    have := congrArg (fun f : E →L[ℝ] E => f y) hP.isIdempotentElem.eq
    simpa using this
  exact h.trace

/-- The rank of a star projection and the rank of the complementary projection add up to the
dimension of the space. -/
theorem finrank_range_one_sub {P : E →L[ℝ] E} (hP : IsStarProjection P) :
    finrank ℝ (1 - P).range + finrank ℝ P.range = finrank ℝ E := by
  have h1 := trace_eq_finrank_range hP
  have h2 := trace_eq_finrank_range hP.one_sub
  have h3 : LinearMap.trace ℝ E ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      finrank ℝ E - LinearMap.trace ℝ E (P : E →ₗ[ℝ] E) := by
    have : ((1 - P : E →L[ℝ] E) : E →ₗ[ℝ] E) = LinearMap.id - (P : E →ₗ[ℝ] E) := rfl
    rw [this, map_sub, LinearMap.trace_id]
  have h4 : ((finrank ℝ (1 - P).range + finrank ℝ P.range : ℕ) : ℝ) = finrank ℝ E := by
    rw [Nat.cast_add, ← h1, ← h2, h3]; ring
  exact_mod_cast h4

/-- The range of the complementary projection `1 - P` is the orthogonal complement of the range
of the star projection `P`. -/
theorem range_one_sub {P : E →L[ℝ] E} (hP : IsStarProjection P) :
    (1 - P).range = P.rangeᗮ := by
  obtain ⟨_, h⟩ := isStarProjection_iff_eq_starProjection_range.mp hP
  have h1 : 1 - P = P.rangeᗮ.starProjection := by
    rw [Submodule.starProjection_orthogonal', ← h]
  rw [h1, Submodule.range_starProjection]

/-- The trace, as a function of a continuous linear operator, is continuous. -/
theorem continuous_trace :
    Continuous fun P : E →L[ℝ] E => LinearMap.trace ℝ E (P : E →ₗ[ℝ] E) :=
  ((LinearMap.trace ℝ E).comp (ContinuousLinearMap.coeLM ℝ)).continuous_of_finiteDimensional

/-- The star projections form a closed set of operators. -/
theorem isClosed_setOf_isStarProjection : IsClosed {P : E →L[ℝ] E | IsStarProjection P} := by
  have h1 : IsClosed {P : E →L[ℝ] E | P * P = P} :=
    isClosed_eq (continuous_id.mul continuous_id) continuous_id
  have h2 : IsClosed {P : E →L[ℝ] E | star P = P} :=
    isClosed_eq continuous_star continuous_id
  have : {P : E →L[ℝ] E | IsStarProjection P} = {P | P * P = P} ∩ {P | star P = P} := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, isStarProjection_iff, IsIdempotentElem,
      IsSelfAdjoint]
  rw [this]
  exact h1.inter h2

/-- The star projections of rank `d` form a closed set of operators. -/
theorem isClosed_setOf_finrank_range_eq (d : ℕ) :
    IsClosed {P : E →L[ℝ] E | IsStarProjection P ∧ finrank ℝ P.range = d} := by
  have h : {P : E →L[ℝ] E | IsStarProjection P ∧ finrank ℝ P.range = d} =
      {P : E →L[ℝ] E | IsStarProjection P} ∩
        {P : E →L[ℝ] E | LinearMap.trace ℝ E (P : E →ₗ[ℝ] E) = d} := by
    ext P
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · rintro ⟨hP, hd⟩
      exact ⟨hP, by rw [trace_eq_finrank_range hP, hd]⟩
    · rintro ⟨hP, hd⟩
      refine ⟨hP, ?_⟩
      rw [trace_eq_finrank_range hP] at hd
      exact_mod_cast hd
  rw [h]
  exact isClosed_setOf_isStarProjection.inter (isClosed_eq continuous_trace continuous_const)

/-- The star projections of rank `d` form a compact set of operators. -/
theorem isCompact_setOf_finrank_range_eq (d : ℕ) :
    IsCompact {P : E →L[ℝ] E | IsStarProjection P ∧ finrank ℝ P.range = d} := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_setOf_finrank_range_eq d) ?_
  refine (Metric.isBounded_closedBall (x := (0 : E →L[ℝ] E)) (r := 1)).subset ?_
  intro P hP
  rw [mem_closedBall_zero_iff]
  exact IsStarProjection.norm_le P hP.1

/-- A finite-dimensional space has a subspace of every dimension up to its own. -/
theorem exists_submodule_finrank_eq {d : ℕ} (h : d ≤ finrank ℝ E) :
    ∃ K : Submodule ℝ E, finrank ℝ K = d := by
  let b := finBasis ℝ E
  refine ⟨Submodule.span ℝ (Set.range (b ∘ Fin.castLE h)), ?_⟩
  rw [finrank_span_eq_card (b.linearIndependent.comp _ (Fin.castLE_injective h))]
  simp

/-- Conjugating a star projection by a unitary operator gives a star projection. -/
theorem isStarProjection_conj (u : unitary (E →L[ℝ] E)) {P : E →L[ℝ] E}
    (hP : IsStarProjection P) :
    IsStarProjection ((u : E →L[ℝ] E) * P * star (u : E →L[ℝ] E)) := by
  have hu : star (u : E →L[ℝ] E) * u = 1 := Unitary.star_mul_self_of_mem u.2
  refine ⟨?_, ?_⟩
  · show _ * _ = _
    calc (u : E →L[ℝ] E) * P * star (u : E →L[ℝ] E) * (u * P * star (u : E →L[ℝ] E))
        = u * P * (star (u : E →L[ℝ] E) * u) * P * star (u : E →L[ℝ] E) := by
          simp only [mul_assoc]
      _ = u * (P * P) * star (u : E →L[ℝ] E) := by rw [hu]; simp only [mul_assoc, one_mul]
      _ = u * P * star (u : E →L[ℝ] E) := by rw [hP.isIdempotentElem.eq]
  · show star _ = _
    rw [star_mul, star_mul, star_star, hP.isSelfAdjoint.star_eq, mul_assoc]

/-- The range of the conjugate `u P u⁻¹` is the image of the range of `P` under `u`. -/
theorem range_conj (u : unitary (E →L[ℝ] E)) (P : E →L[ℝ] E) :
    ((u : E →L[ℝ] E) * P * star (u : E →L[ℝ] E)).range =
      P.range.map ((u : E →L[ℝ] E) : E →ₗ[ℝ] E) := by
  ext x
  simp only [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨P (star (u : E →L[ℝ] E) y), ⟨_, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    refine ⟨(u : E →L[ℝ] E) z, ?_⟩
    have : star (u : E →L[ℝ] E) ((u : E →L[ℝ] E) z) = z :=
      congrArg (fun f : E →L[ℝ] E => f z) (Unitary.star_mul_self_of_mem u.2)
    show (u : E →L[ℝ] E) (P (star (u : E →L[ℝ] E) ((u : E →L[ℝ] E) z))) = _
    rw [this]
    rfl

/-- Conjugation by a unitary operator does not change the rank of an operator. -/
theorem finrank_range_conj (u : unitary (E →L[ℝ] E)) (P : E →L[ℝ] E) :
    finrank ℝ ((u : E →L[ℝ] E) * P * star (u : E →L[ℝ] E)).range = finrank ℝ P.range := by
  rw [range_conj]
  exact LinearEquiv.finrank_map_eq (Unitary.linearIsometryEquiv u).toLinearEquiv P.range

/-- Two star projections of the same rank are conjugate by an orthogonal transformation: the
orthogonal group acts transitively on the planes of a given dimension. -/
theorem exists_unitary_conj_eq {P Q : E →L[ℝ] E} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (h : finrank ℝ P.range = finrank ℝ Q.range) :
    ∃ u : unitary (E →L[ℝ] E), (u : E →L[ℝ] E) * P * star (u : E →L[ℝ] E) = Q := by
  let e : P.range ≃ₗᵢ[ℝ] Q.range :=
    (stdOrthonormalBasis ℝ P.range).repr.trans
      (((stdOrthonormalBasis ℝ Q.range).reindex (finCongr h.symm)).repr.symm)
  let L : P.range →ₗᵢ[ℝ] E := Q.range.subtypeₗᵢ.comp e.toLinearIsometry
  let w : E ≃ₗᵢ[ℝ] E := L.extend.toLinearIsometryEquiv rfl
  let u : unitary (E →L[ℝ] E) := Unitary.linearIsometryEquiv.symm w
  have hu : ∀ x, (u : E →L[ℝ] E) x = L.extend x := fun x => rfl
  refine ⟨u, (ContinuousLinearMap.IsStarProjection.ext_iff (isStarProjection_conj u hP) hQ).mpr ?_⟩
  rw [range_conj]
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    show (u : E →L[ℝ] E) x ∈ _
    rw [hu, show x = ((⟨x, hx⟩ : P.range) : E) from rfl, L.extend_apply]
    exact (e ⟨x, hx⟩).2
  · exact (LinearEquiv.finrank_map_eq w.toLinearEquiv P.range).trans h

/-- The orthogonal group of a finite-dimensional real inner product space is compact. -/
theorem compactSpace_unitary : CompactSpace (unitary (E →L[ℝ] E)) := by
  refine isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded ?_ ?_)
  · have h1 : IsClosed {u : E →L[ℝ] E | star u * u = 1} :=
      isClosed_eq (continuous_star.mul continuous_id) continuous_const
    have h2 : IsClosed {u : E →L[ℝ] E | u * star u = 1} :=
      isClosed_eq (continuous_id.mul continuous_star) continuous_const
    have : ((unitary (E →L[ℝ] E) : Submonoid (E →L[ℝ] E)) : Set (E →L[ℝ] E)) =
        {u | star u * u = 1} ∩ {u | u * star u = 1} := by
      ext u
      simp [Unitary.mem_iff]
    rw [this]
    exact h1.inter h2
  · refine (Metric.isBounded_closedBall (x := (0 : E →L[ℝ] E)) (r := 1)).subset ?_
    intro u hu
    rw [mem_closedBall_zero_iff]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    rw [one_mul]
    exact (Unitary.norm_map ⟨u, hu⟩ x).le

end General

section ComplexPlane

/-- The real-linear operator `z ↦ (z + c * conj z) / 2` of the complex plane.  For `c` on the
unit circle it is the orthogonal projection onto the real line spanned by a square root of
`c`. -/
noncomputable def lineProj (c : ℂ) : ℂ →L[ℝ] ℂ :=
  (2⁻¹ : ℝ) • (ContinuousLinearMap.id ℝ ℂ +
    (ContinuousLinearMap.mul ℝ ℂ c).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ))

/-- The formula for `lineProj`. -/
theorem lineProj_apply (c z : ℂ) : lineProj c z = 2⁻¹ * (z + c * conj z) := by
  simp [lineProj, mul_add]

/-- A real-linear operator of the complex plane is determined by its values at `1` and `I`. -/
theorem ext_one_I {P Q : ℂ →L[ℝ] ℂ} (h1 : P 1 = Q 1) (hI : P Complex.I = Q Complex.I) :
    P = Q := by
  ext z
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    simp only [Complex.real_smul, mul_one]
    exact (Complex.re_add_im z).symm
  rw [hz, map_add, map_add, map_smul, map_smul, map_smul, map_smul, h1, hI]

/-- The trace of a real-linear operator of the complex plane in the basis `1`, `I`. -/
theorem trace_complex (P : ℂ →L[ℝ] ℂ) :
    LinearMap.trace ℝ ℂ (P : ℂ →ₗ[ℝ] ℂ) = (P 1).re + (P Complex.I).im := by
  rw [LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI, Matrix.trace_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr, Complex.coe_basisOneI]

/-- For `c` on the unit circle, `lineProj c` is a star projection. -/
theorem isStarProjection_lineProj {c : ℂ} (hc : ‖c‖ = 1) : IsStarProjection (lineProj c) := by
  have hcc : c * conj c = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]; simp
  refine ⟨?_, ?_⟩
  · show lineProj c * lineProj c = lineProj c
    ext z
    show lineProj c (lineProj c z) = lineProj c z
    simp only [lineProj_apply, map_mul, map_add, Complex.conj_conj]
    have h2 : conj (2⁻¹ : ℂ) = 2⁻¹ := by
      rw [map_inv₀]; congr 1; exact Complex.conj_ofNat 2
    rw [h2]
    linear_combination (1 / 4 : ℂ) * z * hcc
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro z w
    simp only [ContinuousLinearMap.coe_coe, lineProj_apply, Complex.inner]
    have h1 := congrArg Complex.re hcc
    have h2 := congrArg Complex.im hcc
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
      Complex.one_im] at h1 h2
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.inv_re, Complex.inv_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.normSq_ofNat]
    ring

/-- For `c` on the unit circle, `lineProj c` has rank one. -/
theorem finrank_range_lineProj {c : ℂ} (hc : ‖c‖ = 1) : finrank ℝ (lineProj c).range = 1 := by
  have h := trace_eq_finrank_range (isStarProjection_lineProj hc)
  rw [trace_complex, lineProj_apply, lineProj_apply] at h
  have h' : ((finrank ℝ (lineProj c).range : ℕ) : ℝ) = 1 := by
    rw [← h]
    simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
      Complex.add_im, Complex.inv_re, Complex.inv_im, Complex.re_ofNat, Complex.im_ofNat,
      Complex.normSq_ofNat, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, map_one]
    ring
  exact_mod_cast h'

/-- For a star projection `P` of the complex plane, `2 P(1) - 1` lies on the unit circle. -/
theorem norm_two_mul_sub_one {P : ℂ →L[ℝ] ℂ} (hP : IsStarProjection P) :
    ‖2 * P 1 - 1‖ = 1 := by
  have hu := hP.two_mul_sub_one_mem_unitary
  have h := Unitary.norm_map ⟨2 * P - 1, hu⟩ (1 : ℂ)
  have e : (2 * P - 1 : ℂ →L[ℝ] ℂ) 1 = 2 * P 1 - 1 := by
    rw [show (2 * P : ℂ →L[ℝ] ℂ) = P + P from two_mul P, two_mul]
    simp
  rw [← e]
  simpa using h

/-- A star projection of rank one of the complex plane is `lineProj c` for `c = 2 P(1) - 1`. -/
theorem eq_lineProj {P : ℂ →L[ℝ] ℂ} (hP : IsStarProjection P)
    (h1 : finrank ℝ P.range = 1) : P = lineProj (2 * P 1 - 1) := by
  have ht := trace_eq_finrank_range hP
  rw [h1, trace_complex] at ht
  have hs := (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hP.isSelfAdjoint) 1 Complex.I
  simp only [ContinuousLinearMap.coe_coe, Complex.inner] at hs
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im] at hs
  refine ext_one_I ?_ ?_
  · rw [lineProj_apply]; simp
  · rw [lineProj_apply]
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
        Complex.add_im, Complex.inv_re, Complex.inv_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.normSq_ofNat, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        Complex.sub_re, Complex.sub_im]
      push_cast at ht
      linarith
    · simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.add_re,
        Complex.add_im, Complex.inv_re, Complex.inv_im, Complex.re_ofNat, Complex.im_ofNat,
        Complex.normSq_ofNat, Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im,
        Complex.sub_re, Complex.sub_im]
      push_cast at ht
      linarith

/-- The projection `lineProj c` depends continuously on `c`. -/
theorem continuous_lineProj : Continuous lineProj := by
  have h : Continuous fun c : ℂ => ContinuousLinearMap.mul ℝ ℂ c :=
    (ContinuousLinearMap.mul ℝ ℂ).continuous
  have h2 : Continuous fun c : ℂ =>
      (ContinuousLinearMap.mul ℝ ℂ c).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ) :=
    h.clm_comp continuous_const
  exact (continuous_const.add h2).const_smul (2⁻¹ : ℝ)

end ComplexPlane

section Isometry

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

open ContinuousLinearMap

/-- The adjoint of a linear isometric embedding is a left inverse. -/
theorem adjoint_comp_linearIsometry (φ : E →ₗᵢ[ℝ] F) :
    adjoint φ.toContinuousLinearMap ∘L φ.toContinuousLinearMap = ContinuousLinearMap.id ℝ E :=
  (norm_map_iff_adjoint_comp_self φ.toContinuousLinearMap).1 φ.norm_map

/-- The adjoint of a linear isometric embedding `φ` sends `φ x` back to `x`. -/
theorem adjoint_linearIsometry_apply (φ : E →ₗᵢ[ℝ] F) (x : E) :
    adjoint φ.toContinuousLinearMap (φ x) = x :=
  congrArg (fun f : E →L[ℝ] E => f x) (adjoint_comp_linearIsometry φ)

/-- Transporting a star projection `P` along a linear isometric embedding `φ`, to the operator
`φ P φ*`, gives a star projection. -/
theorem isStarProjection_map (φ : E →ₗᵢ[ℝ] F) {P : E →L[ℝ] E} (hP : IsStarProjection P) :
    IsStarProjection (φ.toContinuousLinearMap ∘L P ∘L adjoint φ.toContinuousLinearMap) := by
  refine ⟨?_, ?_⟩
  · ext y
    change φ (P (adjoint φ.toContinuousLinearMap (φ (P (adjoint φ.toContinuousLinearMap y))))) =
      φ (P (adjoint φ.toContinuousLinearMap y))
    rw [adjoint_linearIsometry_apply]
    exact congrArg φ (congrArg (fun f : E →L[ℝ] E => f (adjoint φ.toContinuousLinearMap y))
      hP.isIdempotentElem.eq)
  · change star _ = _
    rw [star_eq_adjoint, adjoint_comp, adjoint_comp, adjoint_adjoint, ← star_eq_adjoint P,
      hP.isSelfAdjoint.star_eq, comp_assoc]

/-- The range of `φ P φ*` is the image under `φ` of the range of `P`. -/
theorem range_map (φ : E →ₗᵢ[ℝ] F) (P : E →L[ℝ] E) :
    (φ.toContinuousLinearMap ∘L P ∘L adjoint φ.toContinuousLinearMap).range =
      P.range.map φ.toLinearMap := by
  ext x
  simp only [Submodule.mem_map, LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨P (adjoint φ.toContinuousLinearMap y), ⟨_, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    refine ⟨φ z, ?_⟩
    change φ (P (adjoint φ.toContinuousLinearMap (φ z))) = _
    rw [adjoint_linearIsometry_apply]
    rfl

/-- Transport along a linear isometric embedding does not change the rank. -/
theorem finrank_range_map (φ : E →ₗᵢ[ℝ] F) (P : E →L[ℝ] E) :
    finrank ℝ (φ.toContinuousLinearMap ∘L P ∘L adjoint φ.toContinuousLinearMap).range =
      finrank ℝ P.range := by
  rw [range_map]
  exact (Submodule.equivMapOfInjective φ.toLinearMap φ.injective P.range).finrank_eq.symm

/-- Transport of operators along a linear isometric embedding is continuous. -/
theorem continuous_map (φ : E →ₗᵢ[ℝ] F) :
    Continuous fun P : E →L[ℝ] E =>
      φ.toContinuousLinearMap ∘L P ∘L adjoint φ.toContinuousLinearMap :=
  continuous_const.clm_comp (continuous_id.clm_comp continuous_const)

end Isometry

end StarProjection
