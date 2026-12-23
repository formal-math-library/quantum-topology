import Canon.Algebra.Central.PositiveInvolution.Cone
import Mathlib.Algebra.Central.Matrix
import Mathlib.Analysis.Complex.Order
import Mathlib.RingTheory.Complex

open Complex NumberField
open scoped ComplexOrder

namespace PositiveInvolutionConeSanity

universe u

lemma trace_mulLeft_complex (z : ℂ) :
    LinearMap.trace ℝ ℂ (LinearMap.mulLeft ℝ z) = 2 * z.re := by
  rw [← Algebra.trace_complex_apply, Algebra.trace_apply]
  rfl

lemma re_mul_mul_star (x b : ℂ) : (x * b * star x).re = Complex.normSq x * b.re := by
  rw [mul_comm x b, mul_assoc, Complex.star_def, Complex.mul_conj]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  ring

lemma trace_form_complex (b x : ℂ) :
    LinearMap.trace ℝ ℂ (LinearMap.mulLeft ℝ (x * b * star x)) =
      2 * (Complex.normSq x * b.re) := by
  rw [trace_mulLeft_complex, re_mul_mul_star]

/-- For `ℂ` with complex conjugation over `ℝ`, `B₊` is the set of positive reals: `b ∈ B₊` iff
`0 < b` in Mathlib's (scoped) order on `ℂ`. -/
theorem mem_positiveSelfAdjoint_complex_iff (b : ℂ) :
    b ∈ positiveSelfAdjoint ℝ ℂ ↔ 0 < b := by
  have hsa : b ∈ selfAdjoint ℂ ↔ b.im = 0 := by
    rw [selfAdjoint.mem_iff, Complex.star_def, Complex.conj_eq_iff_im]
  simp only [positiveSelfAdjoint, Set.mem_ofPred_eq, trace_form_complex, hsa, Complex.pos_iff]
  constructor
  · rintro ⟨him, h⟩
    have h1 := h 1 one_ne_zero
    rw [Complex.normSq_one, one_mul] at h1
    exact ⟨by linarith, him.symm⟩
  · rintro ⟨hre, him⟩
    exact ⟨him.symm, fun x hx => mul_pos two_pos (mul_pos (Complex.normSq_pos.mpr hx) hre)⟩

/-- `1 + i ∈ ℂ` has a positive definite form `Tr(x (1 + i) x̄) = 2|x|²`, but it is not
symmetric, so it is not in `B₊`. -/
theorem one_add_I_not_mem_positiveSelfAdjoint :
    (∀ x : ℂ, x ≠ 0 →
        0 < LinearMap.trace ℝ ℂ (LinearMap.mulLeft ℝ (x * (1 + I) * star x))) ∧
      (1 + I : ℂ) ∉ positiveSelfAdjoint ℝ ℂ := by
  refine ⟨fun x hx => ?_, fun h => ?_⟩
  · rw [trace_form_complex]
    have : (1 + I : ℂ).re = 1 := by simp
    rw [this, mul_one]
    exact mul_pos two_pos (Complex.normSq_pos.mpr hx)
  · have h2 := h.1
    rw [selfAdjoint.mem_iff, Complex.star_def] at h2
    have := congrArg Complex.im h2
    norm_num at this

/-- If the involution is positive, then `1 ∈ B₊`. -/
theorem one_mem_positiveSelfAdjoint {k B : Type*} [CommRing k] [PartialOrder k] [Ring B]
    [Algebra k B] [StarRing B] (h : IsPositiveInvolution k B) :
    (1 : B) ∈ positiveSelfAdjoint k B := by
  refine ⟨selfAdjoint.mem_iff.mpr (star_one B), fun x hx => ?_⟩
  have := h.2 (star x) (star_ne_zero.mpr hx)
  rw [star_star] at this
  rwa [mul_one]

/-- The zero algebra, for any involution: `B₊ = {0} = B` (every condition is vacuous). -/
theorem positiveSelfAdjoint_punit [StarRing PUnit.{u + 1}] :
    positiveSelfAdjoint ℝ PUnit.{u + 1} = Set.univ := by
  ext b
  simp only [positiveSelfAdjoint, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  exact ⟨selfAdjoint.mem_iff.mpr (Subsingleton.elim _ _),
    fun x hx => absurd (Subsingleton.elim x 0) hx⟩

lemma I_mem_center : I ∈ Subalgebra.center ℝ ℂ :=
  Subalgebra.mem_center_iff.mpr fun w => mul_comm w I

/-- Complex conjugation on `ℂ` over `ℝ` (the CM case `F = ℂ`, `F₀ = ℝ`) is of the second kind. -/
theorem complex_isInvolutionOfSecondKind : IsInvolutionOfSecondKind ℝ ℂ := by
  refine ⟨fun c => ?_, I, I_mem_center, fun h => ?_⟩
  · rw [Complex.star_def, Complex.coe_algebraMap, Complex.conj_ofReal]
  · rw [Complex.star_def, Complex.conj_I] at h
    have := congrArg Complex.im h
    norm_num at this

/-- Complex conjugation on `ℂ` over `ℝ` is not of the first kind. -/
theorem complex_not_isInvolutionOfFirstKind : ¬ IsInvolutionOfFirstKind ℝ ℂ := fun h => by
  have h2 := h I I_mem_center
  rw [Complex.star_def, Complex.conj_I] at h2
  have := congrArg Complex.im h2
  norm_num at this

/-- Complex conjugation is not `ℂ`-linear, so it is not of the second kind for the `ℂ`-algebra
`ℂ`. -/
theorem complex_over_complex_not_isInvolutionOfSecondKind : ¬ IsInvolutionOfSecondKind ℂ ℂ :=
  fun h => by
    have h2 := h.1 I
    rw [Algebra.algebraMap_self, RingHom.id_apply, Complex.star_def, Complex.conj_I] at h2
    have := congrArg Complex.im h2
    norm_num at this

/-- The transpose on `M₂(ℝ)` (a nontrivial involution) is of the first kind: the centre is `ℝ`. -/
theorem matrix_isInvolutionOfFirstKind :
    IsInvolutionOfFirstKind ℝ (Matrix (Fin 2) (Fin 2) ℝ) := by
  intro z hz
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.mp (Algebra.IsCentral.out hz)
  rw [← algebraMap_star_comm, star_trivial]

/-- The zero algebra, for any involution, is of the first kind (its centre is `{0}`). -/
theorem isInvolutionOfFirstKind_punit [StarRing PUnit.{u + 1}] :
    IsInvolutionOfFirstKind ℝ PUnit.{u + 1} :=
  fun _ _ => Subsingleton.elim _ _

/-- The zero algebra, for any involution, is not of the second kind. -/
theorem not_isInvolutionOfSecondKind_punit [StarRing PUnit.{u + 1}] :
    ¬ IsInvolutionOfSecondKind ℝ PUnit.{u + 1} :=
  fun ⟨_, _, _, h⟩ => h (Subsingleton.elim _ _)

/-- A CM field is a CM-algebra. -/
theorem isCMAlgebra_of_isCMField (K : Type u) [Field K] [NumberField K] [IsCMField K] :
    IsCMAlgebra K :=
  ⟨Unit, inferInstance, fun _ => K, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => inferInstance, ⟨(RingEquiv.piUnique fun _ : Unit => K).symm⟩⟩

/-- The product `K × L` of two CM fields (for instance two non-isomorphic ones) is a CM-algebra
that is not a field. -/
theorem isCMAlgebra_prod (K L : Type u) [Field K] [NumberField K] [IsCMField K] [Field L]
    [NumberField L] [IsCMField L] : IsCMAlgebra (K × L) ∧ ¬ IsField (K × L) := by
  let K' : Bool → Type u := fun b => cond b K L
  let fK : ∀ b, Field (K' b) := fun b =>
    Bool.rec (motive := fun b => Field (K' b)) ‹Field L› ‹Field K› b
  let nK : ∀ b, NumberField (K' b) := fun b =>
    Bool.rec (motive := fun b => NumberField (K' b)) ‹NumberField L› ‹NumberField K› b
  let cK : ∀ b, IsCMField (K' b) := fun b =>
    Bool.rec (motive := fun b => IsCMField (K' b)) ‹IsCMField L› ‹IsCMField K› b
  refine ⟨⟨Bool, inferInstance, K', fK, nK, cK, ⟨?_⟩⟩, fun h => ?_⟩
  · exact
      { toFun := fun p b => Bool.rec (motive := fun b => K' b) p.2 p.1 b
        invFun := fun f => (f true, f false)
        left_inv := fun p => rfl
        right_inv := fun f => funext fun b => by cases b <;> rfl
        map_mul' := fun p q => funext fun b => by cases b <;> rfl
        map_add' := fun p q => funext fun b => by cases b <;> rfl }
  · obtain ⟨y, hy⟩ := h.mul_inv_cancel (a := ((1 : K), (0 : L))) (by simp)
    have := congrArg Prod.snd hy
    simp at this

/-- `ℚ` (a totally real field) is not a CM-algebra. -/
theorem not_isCMAlgebra_rat : ¬ IsCMAlgebra ℚ := by
  rintro ⟨ι, _, K, _, _, hK, ⟨e⟩⟩
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i⟩⟩
  · have h01 : e 0 = e 1 := funext fun i => isEmptyElim i
    exact zero_ne_one (e.injective h01)
  · classical
    apply IsCMField.complexConj_ne_one (K i)
    refine AlgEquiv.ext fun x => ?_
    let ψ : ℚ →+* K i := (Pi.evalRingHom K i).comp e.toRingHom
    have h1 : IsCMField.complexConj (K i) (e (e.symm (Pi.single i x)) i) =
        e (e.symm (Pi.single i x)) i :=
      congrArg (fun f : ℚ →+* K i => f (e.symm (Pi.single i x)))
        (RingHom.ext_rat ((IsCMField.complexConj (K i)).toRingHom.comp ψ) ψ)
    have h2 : e (e.symm (Pi.single i x)) i = x := by
      rw [RingEquiv.apply_symm_apply, Pi.single_eq_same]
    rw [h2] at h1
    exact h1

/-- The zero ring, the empty product, is a CM-algebra. -/
theorem isCMAlgebra_punit : IsCMAlgebra PUnit.{u + 1} := by
  let K' : Empty → Type u := fun i => i.elim
  let fK : ∀ i, Field (K' i) := fun i => i.elim
  let nK : ∀ i, NumberField (K' i) := fun i => i.elim
  exact ⟨Empty, inferInstance, K', fK, nK, fun i => i.elim,
    ⟨{ toFun := fun _ i => i.elim
       invFun := fun _ => PUnit.unit
       left_inv := fun _ => rfl
       right_inv := fun _ => funext fun i => i.elim
       map_mul' := fun _ _ => funext fun i => i.elim
       map_add' := fun _ _ => funext fun i => i.elim }⟩⟩

/-- Complex conjugation of a CM field as an involution of the field. -/
noncomputable abbrev cmStar (K : Type*) [Field K] [NumberField K] [IsCMField K] : StarRing K where
  star x := IsCMField.complexConj K x
  star_involutive := IsCMField.complexConj_apply_apply K
  star_mul x y := by
    show IsCMField.complexConj K (x * y) = IsCMField.complexConj K y * IsCMField.complexConj K x
    rw [map_mul, mul_comm]
  star_add x y := map_add (IsCMField.complexConj K) x y

/-- On a CM field, complex conjugation `IsCMField.complexConj` is the canonical involution. -/
theorem isCMInvolution_complexConj (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    @IsCMInvolution K _ (cmStar K) :=
  fun φ x => IsCMField.complexEmbedding_complexConj K φ x

/-- On a CM field, an involution inducing complex conjugation on every complex embedding is the
nontrivial element `IsCMField.complexConj` of `Gal(K/K⁺)`. -/
theorem star_eq_complexConj_of_isCMInvolution (K : Type*) [Field K] [NumberField K]
    [IsCMField K] [StarRing K] (h : IsCMInvolution K) (x : K) :
    star x = IsCMField.complexConj K x := by
  obtain ⟨φ⟩ : Nonempty (K →+* ℂ) := inferInstance
  apply φ.injective
  rw [h φ x, IsCMField.complexEmbedding_complexConj, Complex.star_def]

/-- The trivial involution of a CM field is not its canonical involution. -/
theorem not_isCMInvolution_trivial (K : Type*) [Field K] [NumberField K] [IsCMField K] :
    ¬ @IsCMInvolution K _ starRingOfComm := fun h => by
  apply IsCMField.complexConj_ne_one K
  refine AlgEquiv.ext fun x => ?_
  exact (@star_eq_complexConj_of_isCMInvolution K _ _ _ starRingOfComm h x).symm

/-- On the zero ring, for any involution, the condition is vacuous: there is no ring
homomorphism `PUnit → ℂ`. -/
theorem isCMInvolution_punit [StarRing PUnit.{u + 1}] : IsCMInvolution PUnit.{u + 1} :=
  fun φ _ => absurd (by rw [← map_one φ, ← map_zero φ]) (one_ne_zero (α := ℂ))

end PositiveInvolutionConeSanity
