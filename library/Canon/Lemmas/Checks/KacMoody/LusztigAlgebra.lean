/-
Lusztig's algebra `f` with its comultiplication, form and bar involution, from the data on the free
algebra that determine it.
-/
import Canon.QuantumGroup.LusztigIntegralForm
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.LusztigAlgebra
import Canon.Lemmas.QuantumGroup.LusztigFormLaws
import Canon.Lemmas.QuantumGroup.LusztigTwisted

/-!
# Lusztig's algebra `f` is the quotient of the free algebra by the radical

Khovanov and Lauda recall the algebra `f` over `ℚ(q)` from four data on the free algebra `'f` on
the `θ_i`, each of them fixed by its values on generators: the product of `'f ⊗ 'f` twisted by the
weights, the comultiplication `r`, the bilinear form for which `r` is adjoint to the product, and
the bar involution.  The library gives the last three by recursions on monomials.

## Main results

* `Checks.LusztigAlgebra.FreeData C`: the four data, with the laws that the source gives them.
* `Checks.LusztigAlgebra.nonempty_freeData`: they exist.
* `Checks.LusztigAlgebra.FreeData.comul_eq`, `Checks.LusztigAlgebra.FreeData.form_eq`,
  `Checks.LusztigAlgebra.FreeData.bar_eq`: they are the library's.
* `Checks.LusztigAlgebra.existsUnique_algEquiv`: every quotient of `'f` by the radical of the form
  is `LusztigAlgebraB C`, by exactly one isomorphism that respects the generators.
* `Checks.LusztigAlgebra.form_comul_bar`, `mem_weightSpace_iff`, `mem_integralForm_iff`: this
  isomorphism carries the induced form, comultiplication, bar involution, weight spaces and integral
  form to those of the library.
-/

open FreeAlgebra QuantumGroup TensorProduct

namespace Checks.LusztigAlgebra

variable {I : Type*}

/-- Two ring homomorphisms from `ℚ(q)` with the same value at `q` are equal. -/
theorem ringHom_ext_X {S : Type*} [Ring S] {φ ψ : RatFunc ℚ →+* S}
    (h : φ RatFunc.X = ψ RatFunc.X) : φ = ψ := by
  have hp : ∀ p : Polynomial ℚ, φ (algebraMap _ _ p) = ψ (algebraMap _ _ p) := by
    refine RingHom.congr_fun (f := φ.comp (algebraMap _ _)) (g := ψ.comp (algebraMap _ _))
      (Polynomial.ringHom_ext' (Subsingleton.elim _ _) ?_)
    simpa using h
  refine RingHom.ext fun x => ?_
  induction x using RatFunc.induction_on with
  | f p r hr =>
    have hr' : algebraMap (Polynomial ℚ) (RatFunc ℚ) r ≠ 0 := RatFunc.algebraMap_ne_zero hr
    have hi : φ (algebraMap _ _ r)⁻¹ = ψ (algebraMap _ _ r)⁻¹ := by
      refine left_inv_eq_right_inv (a := φ (algebraMap _ _ r)) ?_ ?_
      · rw [← map_mul, inv_mul_cancel₀ hr', map_one]
      · rw [hp, ← map_mul, mul_inv_cancel₀ hr', map_one]
    rw [div_eq_mul_inv, map_mul, map_mul, hp, hi]

/-- The part of weight `ν` of the free algebra `'f`, whose generator `θ_i` has degree `i`: the span
of the monomials of weight `ν`. -/
noncomputable def homogeneous (ν : I →₀ ℕ) : Submodule (RatFunc ℚ) (FreeAlgebra (RatFunc ℚ) I) :=
  Submodule.span (RatFunc ℚ) {x | ∃ w : List I, LusztigFree.weight w = ν ∧ x = LusztigFree.word w}

/-- The pairing `μ · ν` of `ℕ[I]` that extends the pairing `i · j` of the Cartan datum. -/
def dot (C : CartanDatum I) (μ ν : I →₀ ℕ) : ℤ :=
  μ.sum fun i m => ν.sum fun j n => (m : ℤ) * n * C.pairing i j

open Classical in
/-- The data on the free algebra `'f` from which Khovanov and Lauda recall Lusztig's algebra `f`:
the twisted product of the tensor square, the comultiplication `r`, the bilinear form and the bar
involution, each with the laws that fix it. -/
structure FreeData (C : CartanDatum I) where
  /-- The product of `'f ⊗ 'f`. -/
  mul : FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
    FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
      FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I
  mul_tmul : ∀ {μ ν : I →₀ ℕ} (x₁ x₂ y₁ y₂ : FreeAlgebra (RatFunc ℚ) I), x₂ ∈ homogeneous μ →
    y₁ ∈ homogeneous ν → mul (x₁ ⊗ₜ x₂) (y₁ ⊗ₜ y₂) =
      (RatFunc.X : RatFunc ℚ) ^ (-dot C μ ν) • ((x₁ * y₁) ⊗ₜ (x₂ * y₂))
  /-- The comultiplication `r`. -/
  comul : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ]
    FreeAlgebra (RatFunc ℚ) I ⊗[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I
  comul_one : comul 1 = 1 ⊗ₜ 1
  comul_mul : ∀ x y, comul (x * y) = mul (comul x) (comul y)
  comul_ι : ∀ i, comul (ι (RatFunc ℚ) i) = ι (RatFunc ℚ) i ⊗ₜ 1 + 1 ⊗ₜ ι (RatFunc ℚ) i
  /-- The bilinear form. -/
  form : FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] FreeAlgebra (RatFunc ℚ) I →ₗ[RatFunc ℚ] RatFunc ℚ
  form_one_one : form 1 1 = 1
  form_ι_ι : ∀ i j, form (ι (RatFunc ℚ) i) (ι (RatFunc ℚ) j) =
    if i = j then (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ else 0
  form_apply_mul : ∀ x y y', form x (y * y') =
    LinearMap.BilinForm.tmul form form (comul x) (y ⊗ₜ[RatFunc ℚ] y')
  form_mul_apply : ∀ x x' y, form (x * x') y =
    LinearMap.BilinForm.tmul form form (x ⊗ₜ[RatFunc ℚ] x') (comul y)
  /-- The bar involution. -/
  bar : FreeAlgebra (RatFunc ℚ) I →+* FreeAlgebra (RatFunc ℚ) I
  bar_X : bar (algebraMap (RatFunc ℚ) _ RatFunc.X) = algebraMap (RatFunc ℚ) _ RatFunc.X⁻¹
  bar_ι : ∀ i, bar (ι (RatFunc ℚ) i) = ι (RatFunc ℚ) i

variable (C : CartanDatum I)

/-- The form of the Cartan datum on the weights of two words is the sum of its values on their
letters. -/
theorem dot_weight (u v : List I) :
    dot C (LusztigFree.weight u) (LusztigFree.weight v) = LusztigFree.pairingWord C u v :=
  (LusztigFree.pairingWord_eq_sum_weight C u v).symm

/-- The twisted product of the library has the rule of the source on all homogeneous elements. -/
theorem twistedMul_tmul {μ ν : I →₀ ℕ} (x₁ x₂ y₁ y₂ : FreeAlgebra (RatFunc ℚ) I)
    (hx : x₂ ∈ homogeneous μ) (hy : y₁ ∈ homogeneous ν) :
    LusztigFree.twistedMul C (x₁ ⊗ₜ x₂) (y₁ ⊗ₜ y₂) =
      (RatFunc.X : RatFunc ℚ) ^ (-dot C μ ν) • ((x₁ * y₁) ⊗ₜ (x₂ * y₂)) := by
  induction hx using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb =>
    rw [tmul_add, map_add, LinearMap.add_apply, ha, hb, add_mul, tmul_add, smul_add]
  | smul c a _ ha =>
    rw [tmul_smul, map_smul, LinearMap.smul_apply, ha, smul_mul_assoc, tmul_smul, smul_comm]
  | mem x₂ hx =>
    obtain ⟨u, rfl, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [add_tmul, map_add, ha, hb, mul_add, add_tmul, smul_add]
    | smul c a _ ha => rw [← smul_tmul', map_smul, ha, mul_smul_comm, ← smul_tmul', smul_comm]
    | mem y₁ hy =>
      obtain ⟨v, rfl, rfl⟩ := hy
      rw [dot_weight]
      induction x₁ using LusztigFree.induction_word with
      | hadd a b ha hb =>
        simp only [add_tmul, map_add, LinearMap.add_apply, ha, hb, add_mul, smul_add]
      | hsmul c a ha =>
        rw [← smul_tmul', map_smul, LinearMap.smul_apply, ha, smul_mul_assoc, ← smul_tmul',
          smul_comm]
      | hw w =>
        induction y₂ using LusztigFree.induction_word with
        | hadd a b ha hb => simp only [tmul_add, map_add, ha, hb, mul_add, smul_add]
        | hsmul c a ha => rw [tmul_smul, map_smul, ha, mul_smul_comm, tmul_smul, smul_comm]
        | hw w' => exact LusztigFree.twistedMul_word C w u v w'

/-- Lusztig's form of the library satisfies the laws of the source. -/
theorem formOf_eq_form :
    LusztigFree.formOf C (fun i => (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹) =
      LusztigFree.form C := by
  refine LinearMap.ext₂ fun x y => ?_
  have h : LusztigFree.rescale (I := I) (fun i => (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹ *
      (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)) = AlgHom.id _ _ := by
    ext i
    simp [inv_mul_cancel₀ (LusztigFree.one_sub_sq_ne_zero C i)]
  rw [LusztigFree.formOf_apply, h, AlgHom.id_apply]

open Classical in
/-- The data of the source exist: the library's comultiplication, form and bar involution, with the
twisted product of the tensor square, satisfy their laws. -/
theorem nonempty_freeData : Nonempty (FreeData C) := by
  have h := LusztigFree.formOf_laws C fun i => (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹
  rw [formOf_eq_form] at h
  exact ⟨{
    mul := LusztigFree.twistedMul C
    mul_tmul := twistedMul_tmul C
    comul := LusztigFree.comul C
    comul_one := LusztigFree.comul_one C
    comul_mul := LusztigFree.comul_mul C
    comul_ι := LusztigFree.comul_ι C
    form := LusztigFree.form C
    form_one_one := h.1
    form_ι_ι := h.2.1
    form_apply_mul := h.2.2.1
    form_mul_apply := h.2.2.2
    bar := LusztigFree.bar
    bar_X := by rw [LusztigFree.bar_algebraMap, ratFuncBar_X]
    bar_ι := LusztigFree.bar_ι }⟩

variable {C}

namespace FreeData

variable (D : FreeData C)

/-- The laws of the source fix the product of the tensor square. -/
theorem mul_eq : D.mul = LusztigFree.twistedMul C := by
  refine LinearMap.ext₂ fun s t => ?_
  induction s using LusztigFree.tensor_induction_word with
  | hadd a b ha hb => rw [map_add, LinearMap.add_apply, ha, hb, map_add, LinearMap.add_apply]
  | hsmul c a ha => rw [map_smul, LinearMap.smul_apply, ha, map_smul, LinearMap.smul_apply]
  | hw u₁ u₂ =>
    induction t using LusztigFree.tensor_induction_word with
    | hadd a b ha hb => rw [map_add, ha, hb, map_add]
    | hsmul c a ha => rw [map_smul, ha, map_smul]
    | hw v₁ v₂ =>
      rw [D.mul_tmul _ _ _ _ (Submodule.subset_span ⟨u₂, rfl, rfl⟩)
        (Submodule.subset_span ⟨v₁, rfl, rfl⟩), dot_weight, LusztigFree.twistedMul_word]

/-- The comultiplication of the source is the library's. -/
theorem comul_eq : D.comul = LusztigFree.comul C := by
  refine LusztigFree.linearMap_ext_word fun w => ?_
  induction w with
  | nil => rw [LusztigFree.word_nil, D.comul_one, LusztigFree.comul_one]
  | cons i w ih =>
    rw [LusztigFree.word_cons, D.comul_mul, D.comul_ι, ih, D.mul_eq,
      LusztigFree.comul_ι_mul_eq_twistedMul]

/-- The bilinear form of the source is the library's. -/
theorem form_eq : D.form = LusztigFree.form C := by
  classical
  obtain ⟨h1, h2, h3, h4⟩ :=
    LusztigFree.formOf_laws C fun i => (1 - ((RatFunc.X : RatFunc ℚ) ^ C.d i) ^ 2)⁻¹
  rw [← formOf_eq_form]
  refine LusztigFree.eq_of_form_laws C _ _ _ D.form_one_one (fun i j => ?_) (fun x y y' => ?_)
    (fun x x' y => ?_) h1 h2 h3 h4
  · rw [D.form_ι_ι]
  · rw [D.form_apply_mul, D.comul_eq]
  · rw [D.form_mul_apply, D.comul_eq]

/-- The bar involution of the source is the library's. -/
theorem bar_eq : D.bar = LusztigFree.bar := by
  have h : D.bar.comp (algebraMap (RatFunc ℚ) _) =
      LusztigFree.bar.comp (algebraMap (RatFunc ℚ) _) := ringHom_ext_X (by
    rw [RingHom.comp_apply, RingHom.comp_apply, D.bar_X, LusztigFree.bar_algebraMap, ratFuncBar_X])
  refine RingHom.ext fun x => ?_
  induction x using FreeAlgebra.induction with
  | grade0 a => exact RingHom.congr_fun h a
  | grade1 i => rw [D.bar_ι, LusztigFree.bar_ι]
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, ha, hb]

end FreeData

section Quotient

variable (D : FreeData C) {A : Type*} [Ring A] [Algebra (RatFunc ℚ) A]
  {π : FreeAlgebra (RatFunc ℚ) I →ₐ[RatFunc ℚ] A}

/-- **Lusztig's algebra `f` is the quotient of `'f` by the radical of the form.**  If `A` is a
quotient of the free algebra by the radical of the form of the source, exactly one isomorphism from
`A` to the library's algebra respects the generators. -/
theorem existsUnique_algEquiv (hπ : Function.Surjective π)
    (hker : ∀ x, π x = 0 ↔ ∀ y, D.form x y = 0) :
    ∃! e : A ≃ₐ[RatFunc ℚ] LusztigAlgebraB C,
      ∀ i, e (π (ι (RatFunc ℚ) i)) = LusztigAlgebraB.theta C i := by
  have hk : RingHom.ker π = RingHom.ker (LusztigAlgebraB.mk C) := by
    ext x
    rw [RingHom.mem_ker, RingHom.mem_ker, hker, D.form_eq, LusztigAlgebraB.mk_eq_zero_iff]
  let e : A ≃ₐ[RatFunc ℚ] LusztigAlgebraB C :=
    (Ideal.quotientKerAlgEquivOfSurjective hπ).symm.trans
      ((Ideal.quotientEquivAlgOfEq _ hk).trans
        (Ideal.quotientKerAlgEquivOfSurjective (LusztigAlgebraB.mk_surjective C)))
  have he : ∀ x, e (π x) = LusztigAlgebraB.mk C x := fun x => by
    have : (Ideal.quotientKerAlgEquivOfSurjective hπ).symm (π x) = Ideal.Quotient.mk _ x := by
      rw [AlgEquiv.symm_apply_eq]
      rfl
    simp only [e, AlgEquiv.trans_apply, this]
    rfl
  refine ⟨e, fun i => he _, fun e' he' => AlgEquiv.ext fun a => ?_⟩
  obtain ⟨x, rfl⟩ := hπ a
  have : (e' : A →ₐ[RatFunc ℚ] LusztigAlgebraB C).comp π = LusztigAlgebraB.mk C :=
    FreeAlgebra.hom_ext (funext he')
  exact (AlgHom.congr_fun this x).trans (he x).symm

variable {e : A ≃ₐ[RatFunc ℚ] LusztigAlgebraB C}

/-- An isomorphism that respects the generators sends the class of `x` in `A` to its class in
`f`. -/
theorem apply_eq_mk (he : ∀ i, e (π (ι (RatFunc ℚ) i)) = LusztigAlgebraB.theta C i)
    (x : FreeAlgebra (RatFunc ℚ) I) : e (π x) = LusztigAlgebraB.mk C x :=
  AlgHom.congr_fun (FreeAlgebra.hom_ext (f := (e : A →ₐ[RatFunc ℚ] LusztigAlgebraB C).comp π)
    (funext he)) x

/-- The isomorphism carries the form, the comultiplication and the bar involution that descend from
the free algebra to those of the library. -/
theorem form_comul_bar (he : ∀ i, e (π (ι (RatFunc ℚ) i)) = LusztigAlgebraB.theta C i) :
    (∀ x y, LusztigAlgebraB.form C (e (π x)) (e (π y)) = D.form x y) ∧
      (∀ x, LusztigAlgebraB.comul C (e (π x)) =
        map e.toLinearMap e.toLinearMap (map π.toLinearMap π.toLinearMap (D.comul x))) ∧
      ∀ x, LusztigAlgebraB.bar C (e (π x)) = e (π (D.bar x)) := by
  refine ⟨fun x y => ?_, fun x => ?_, fun x => ?_⟩
  · rw [apply_eq_mk he, apply_eq_mk he, LusztigAlgebraB.form_mk, D.form_eq]
  · have h : e.toLinearMap ∘ₗ π.toLinearMap = (LusztigAlgebraB.mk C).toLinearMap :=
      LinearMap.ext (apply_eq_mk he)
    rw [apply_eq_mk he, LusztigAlgebraB.comul_mk, D.comul_eq, ← h, map_comp, LinearMap.comp_apply]
  · rw [apply_eq_mk he, apply_eq_mk he, LusztigAlgebraB.bar_mk, D.bar_eq]

/-- The isomorphism carries the image of the part of weight `ν` of the free algebra to the weight
space `f_ν`. -/
theorem mem_weightSpace_iff (he : ∀ i, e (π (ι (RatFunc ℚ) i)) = LusztigAlgebraB.theta C i)
    (ν : I →₀ ℕ) (a : A) :
    e a ∈ LusztigAlgebraB.weightSpace C ν ↔ ∃ x ∈ homogeneous ν, π x = a := by
  have h : LusztigAlgebraB.weightSpace C ν =
      (homogeneous ν).map (LusztigAlgebraB.mk C).toLinearMap := by
    rw [homogeneous, Submodule.map_span]
    refine congrArg _ (Set.ext fun a => ⟨?_, ?_⟩)
    · rintro ⟨w, hw, rfl⟩
      exact ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨w, hw, rfl⟩
  rw [h, Submodule.mem_map]
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [AlgHom.toLinearMap_apply, ← apply_eq_mk he, EmbeddingLike.apply_eq_iff_eq]

/-- The isomorphism carries the subring generated by `q`, `q⁻¹` and the divided powers of the
generators to the integral form: the `n`-th divided power of `θ_i` is the element `x` with
`[n]! x = θ_i ^ n`, for the quantum factorial at `q_i = q ^ d i`. -/
theorem mem_integralForm_iff (he : ∀ i, e (π (ι (RatFunc ℚ) i)) = LusztigAlgebraB.theta C i)
    (a : A) :
    e a ∈ LusztigAlgebraB.integralForm C ↔
      a ∈ Subring.closure
        ({algebraMap (RatFunc ℚ) A RatFunc.X, algebraMap (RatFunc ℚ) A RatFunc.X⁻¹} ∪
          {x | ∃ (i : I) (n : ℕ),
            qFactorial (genericParameter ℚ ^ C.d i) n • x = π (ι (RatFunc ℚ) i) ^ n}) := by
  have hd : ∀ i n (x : A),
      qFactorial (genericParameter ℚ ^ C.d i) n • x = π (ι (RatFunc ℚ) i) ^ n ↔
        e x = dividedPowerB (genericParameter ℚ ^ C.d i) (LusztigAlgebraB.theta C i) n := by
    intro i n x
    have h0 : qFactorial (genericParameter ℚ ^ C.d i) n ≠ 0 := qFactorial_ne_zero _
      (pow_zpow_eq_one (genericParameter ℚ) ratFuncX_zpow_eq_one (C.d_pos i).ne') n
    rw [dividedPower_eq_inv_smul, ← he, ← map_pow e, ← map_smul e, e.injective.eq_iff,
      eq_inv_smul_iff₀ h0]
  have hq : ∀ (S : Subring A), algebraMap (RatFunc ℚ) A RatFunc.X ∈ S →
      algebraMap (RatFunc ℚ) A RatFunc.X⁻¹ ∈ S → ∀ c ∈ laurentSubalgebra ℤ ℚ,
        algebraMap (RatFunc ℚ) A c ∈ S := fun S h1 h2 c hc => by
    induction hc using Algebra.adjoin_induction with
    | mem c hc =>
      obtain rfl | rfl := hc
      · exact h1
      · simpa using h2
    | algebraMap n => simp
    | add c c' _ _ h h' => rw [map_add]; exact add_mem h h'
    | mul c c' _ _ h h' => rw [map_mul]; exact mul_mem h h'
  constructor
  · intro ha
    suffices h : ∀ b ∈ LusztigAlgebraB.integralForm C, e.symm b ∈ Subring.closure
        ({algebraMap (RatFunc ℚ) A RatFunc.X, algebraMap (RatFunc ℚ) A RatFunc.X⁻¹} ∪
          {x | ∃ (i : I) (n : ℕ),
            qFactorial (genericParameter ℚ ^ C.d i) n • x = π (ι (RatFunc ℚ) i) ^ n}) by
      simpa using h _ ha
    intro b hb
    induction hb using Algebra.adjoin_induction with
    | mem b hb =>
      obtain ⟨i, n, rfl⟩ := hb
      exact Subring.subset_closure (Or.inr ⟨i, n, (hd i n _).2 (e.apply_symm_apply _)⟩)
    | algebraMap c =>
      have h : e.symm (algebraMap _ _ c) = algebraMap (RatFunc ℚ) A c := e.symm.commutes _
      rw [h]
      exact hq _ (Subring.subset_closure (Or.inl (Or.inl rfl)))
        (Subring.subset_closure (Or.inl (Or.inr rfl))) c c.2
    | add c c' _ _ h h' => rw [map_add]; exact add_mem h h'
    | mul c c' _ _ h h' => rw [map_mul]; exact mul_mem h h'
  · intro ha
    induction ha using Subring.closure_induction with
    | mem x hx =>
      obtain (rfl | rfl) | ⟨i, n, hx⟩ := hx
      · rw [AlgEquiv.commutes]
        exact Subalgebra.algebraMap_mem _ (⟨RatFunc.X, Algebra.subset_adjoin (Or.inl rfl)⟩ :
          laurentSubalgebra ℤ ℚ)
      · rw [AlgEquiv.commutes]
        exact Subalgebra.algebraMap_mem _ (⟨RatFunc.X⁻¹, Algebra.subset_adjoin (Or.inr rfl)⟩ :
          laurentSubalgebra ℤ ℚ)
      · exact Algebra.subset_adjoin ⟨i, n, (hd i n x).1 hx⟩
    | zero => rw [map_zero]; exact zero_mem _
    | one => rw [map_one]; exact one_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | neg x _ hx => rw [map_neg]; exact neg_mem hx
    | mul x y _ _ hx hy => rw [map_mul]; exact mul_mem hx hy

end Quotient

end Checks.LusztigAlgebra
