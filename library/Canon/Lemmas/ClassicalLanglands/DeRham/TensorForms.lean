import Canon.ClassicalLanglands.RelativeDeRham
import Canon.Lemmas.ClassicalLanglands.Fourier.FormsFrame
import Canon.Lemmas.ClassicalLanglands.TopForm.Frame
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Forms on a scheme with coordinates

Let `X` be an affine scheme with coordinates `x₁, …, xₙ` over a field of characteristic zero,
`p : Z ⟶ X`, and `N` an `O_Z`-module. Then the forms of degree `i` along `X` with values in `N` are
the sections of `N ⊗ Ωⁱ`, and the differential of a connection `∇` sends `s ⊗ ω`, for `ω` an
exterior product of differentials of coordinates, to `∑ⱼ ∇ⱼ s ⊗ dxⱼ ∧ ω`.

## Main results

* `ClassicalLanglands.TensorForms.tensorEquiv`, `ClassicalLanglands.TensorForms.eval_tensorEquiv`.
* `ClassicalLanglands.TensorForms.formDiff_tensorEquiv`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry TensorProduct
open KaehlerDifferential (D)

namespace ClassicalLanglands.TensorForms

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Z S : Over (Spec (CommRingCat.of k))}
  (hX : IsAffineOpen (⊤ : X.left.Opens)) {n : ℕ} (c : CoordinateSystem k Γ(X.left, ⊤) (Fin n))

/-- The coordinate vector fields are a basis on every open. -/
theorem bijective_coordinateField (U : X.left.Opens) :
    Function.Bijective fun a : Fin n → Γ(X.left, U) =>
      ∑ j, a j • restrictVectorField (le_top : U ≤ ⊤) (coordinateField hX c le_rfl j) := by
  convert (coordinateFieldBasis hX c (le_top : U ≤ ⊤)).equivFun.symm.bijective using 1
  funext a
  simp only [Module.Basis.equivFun_symm_apply, coe_coordinateFieldBasis,
    restrictVectorField_coordinateField]

variable {p : Z ⟶ X} {q : Z ⟶ S} {N : Z.left.Modules} {V : Z.left.Opens} {i : ℕ}

/-- The sections of `N ⊗ Ωⁱ`. -/
abbrev TensorSections (p : Z ⟶ X) (N : Z.left.Modules) (V : Z.left.Opens) (i : ℕ) : Type u :=
  PullSections p N (fullDomain p V).le_preimage ⊗[Γ(X.left, ⊤)]
    ⋀[Γ(X.left, ⊤)]^i Ω[Γ(X.left, ⊤)⁄k]

/-- The section `s ⊗ da₁ ∧ … ∧ daᵢ` of `N ⊗ Ωⁱ`. -/
abbrev tensorForm (s : PullSections p N (fullDomain p V).le_preimage)
    (a : Fin i → Γ(X.left, ⊤)) : TensorSections p N V i :=
  s ⊗ₜ exteriorPower.ιMulti _ i fun l => D k _ (a l)

/-- The forms with values in `N` are the sections of `N ⊗ Ωⁱ`. -/
def tensorEquiv : TensorSections p N V i ≃+ RelativeForm p N i V :=
  ((TensorProduct.equivFinsuppOfBasisRight (c.basis.exteriorPower i)).trans
    (Finsupp.linearEquivFunOnFinite Γ(X.left, ⊤) _ _)).toAddEquiv.trans
    (RelativeForm.frameEquiv (coordinateField hX c le_rfl) (bijective_coordinateField hX c)).symm

/-- The value of a form on a tuple of coordinate vector fields. -/
theorem eval_tensorEquiv_field (x : TensorSections p N V i) (t : Set.powersetCard (Fin n) i) :
    (tensorEquiv hX c x).eval (fullDomain p V) (frameTuple (coordinateField hX c le_rfl) ⊤ t) =
      TensorProduct.equivFinsuppOfBasisRight (c.basis.exteriorPower i) x t :=
  congrFun ((RelativeForm.frameEquiv (coordinateField hX c le_rfl)
    (bijective_coordinateField hX c)).apply_symm_apply _) t

/-- The value of a function under a vector field, linear in the vector field. -/
def applyTo (a : Γ(X.left, ⊤)) : vectorFields X ⊤ →ₗ[Γ(X.left, ⊤)] Γ(X.left, ⊤) where
  toFun v := vectorFieldApply v a
  map_add' _ _ := rfl
  map_smul' b v := vectorFieldApply_smul b v a

/-- The alternating map `(v₁, …, vᵢ) ↦ det (vⱼ aₗ) s`. -/
def detForm (s : PullSections p N (fullDomain p V).le_preimage) (a : Fin i → Γ(X.left, ⊤)) :
    vectorFields X ⊤ [⋀^Fin i]→ₗ[Γ(X.left, ⊤)] PullSections p N (fullDomain p V).le_preimage :=
  (LinearMap.toSpanSingleton Γ(X.left, ⊤) _ s).compAlternatingMap
    (Matrix.detRowAlternating.compLinearMap (LinearMap.pi fun l => applyTo (a l)))

omit [CharZero k] in
/-- The values of the alternating map. -/
theorem detForm_apply (s : PullSections p N (fullDomain p V).le_preimage)
    (a : Fin i → Γ(X.left, ⊤)) (v : Fin i → vectorFields X ⊤) :
    detForm s a v = (Matrix.of fun j l => vectorFieldApply (v j) (a l)).det • s :=
  rfl

/-- A coordinate vector field on a function. -/
theorem apply_field (j : Fin n) (a : Γ(X.left, ⊤)) :
    vectorFieldApply (restrictVectorField le_top (coordinateField hX c le_rfl j)) a =
      c.basis.repr (D k _ a) j := by
  have h := vectorFieldApply_coordinateField hX c le_rfl j a
  rw [restrictSections_self, restrictSections_self, CoordinateSystem.deriv_apply] at h
  rw [restrictVectorField_coordinateField]
  exact h

/-- The value on a tuple of coordinate vector fields. -/
theorem eval_tmul_field (s : PullSections p N (fullDomain p V).le_preimage)
    (a : Fin i → Γ(X.left, ⊤)) (t : Set.powersetCard (Fin n) i) :
    (tensorEquiv hX c (tensorForm s a)).eval (fullDomain p V)
        (frameTuple (coordinateField hX c le_rfl) ⊤ t) =
      detForm s a (frameTuple (coordinateField hX c le_rfl) ⊤ t) := by
  refine ((eval_tensorEquiv_field hX c _ t).trans
    (TensorProduct.equivFinsuppOfBasisRight_apply_tmul_apply ..)).trans
      (congrArg (fun r : Γ(X.left, ⊤) => r • s) ?_)
  refine (exteriorPower.basis_repr_apply _ _ c.basis _ t).trans
    ((exteriorPower.ιMultiDual_apply_ιMulti ..).trans ((Matrix.det_transpose _).symm.trans
      (congrArg Matrix.det (Matrix.ext fun j l => ?_))))
  exact (apply_field hX c _ _).symm

/-- The form `s ⊗ da₁ ∧ … ∧ daᵢ` has the value `det (vⱼ aₗ) s` on `(v₁, …, vᵢ)`. -/
theorem eval_tensorEquiv (s : PullSections p N (fullDomain p V).le_preimage)
    (a : Fin i → Γ(X.left, ⊤)) :
    (tensorEquiv hX c (tensorForm s a)).eval (fullDomain p V) = detForm s a := by
  let b := frameBasis (coordinateField hX c le_rfl) (bijective_coordinateField hX c) ⊤
  refine (DeRhamForm.formCoords b i).injective (funext fun t => ?_)
  have e : b ∘ Set.powersetCard.ofFinEmbEquiv.symm t =
      frameTuple (coordinateField hX c le_rfl) ⊤ t :=
    funext fun j => frameBasis_apply _ _ _ _
  exact (DeRhamForm.formCoords_apply b i _ t).trans
    ((congrArg ((tensorEquiv hX c (tensorForm s a)).eval (fullDomain p V)) e).trans
      ((eval_tmul_field hX c s a t).trans
        ((congrArg (detForm s a) e).symm.trans (DeRhamForm.formCoords_apply b i _ t).symm)))

/-- The determinant of the matrix whose entries say which members of two tuples agree. -/
def matchDet (r t : Fin i → Fin n) : ℤ :=
  (Matrix.of fun m l => if r m = t l then (1 : ℤ) else 0).det

omit [CharZero k] in
/-- Its expansion along the first member. -/
theorem matchDet_cons (r : Fin (i + 1) → Fin n) (j : Fin n) (t : Fin i → Fin n) :
    matchDet r (Fin.cons j t) =
      ∑ m : Fin (i + 1), if r m = j then (-1) ^ (m : ℕ) * matchDet (r ∘ m.succAbove) t else 0 := by
  rw [matchDet, Matrix.det_succ_column_zero]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Matrix.of_apply, Fin.cons_zero]
  split_ifs
  · rw [mul_one]
    rfl
  · rw [mul_zero, zero_mul]

/-- The value of `s ⊗ dx_t` on coordinate vector fields. -/
theorem eval_tensorEquiv_coord (s : PullSections p N (fullDomain p V).le_preimage)
    (t r : Fin i → Fin n) :
    (tensorEquiv hX c (tensorForm s fun l => c.coord (t l))).eval (fullDomain p V)
      (coordinateField hX c le_rfl ∘ r) = matchDet r t • s := by
  rw [eval_tensorEquiv, detForm_apply, ← Int.cast_smul_eq_zsmul Γ(X.left, ⊤)]
  refine congrArg (fun r : Γ(X.left, ⊤) => r • s) ?_
  rw [matchDet, Int.cast_det]
  refine congrArg Matrix.det (Matrix.ext fun m l => ?_)
  have h := vectorFieldApply_coordinateField_coordinateOn hX c le_rfl (r m) (t l)
  rw [coordinateOn, restrictSections_self] at h
  exact h.trans (by simp)

/-- The covariant derivative along a coordinate vector field. -/
def along (C : ConnectionAlong p q N) (j : Fin n) :
    PullSections p N (fullDomain p V).le_preimage →+
      PullSections p N (fullDomain p V).le_preimage :=
  C.act (fullDomain p V).le_preimage (coordinateField hX c le_rfl j)

/-- The differential on coordinate vector fields. -/
theorem formDiffAt_coord (C : ConnectionAlong p q N)
    (θ : vectorFields X ⊤ [⋀^Fin i]→ₗ[Γ(X.left, ⊤)] PullSections p N (fullDomain p V).le_preimage)
    (r : Fin (i + 1) → Fin n) :
    C.formDiffAt i (fullDomain p V) θ (coordinateField hX c le_rfl ∘ r) =
      ∑ m : Fin (i + 1), (-1 : ℤ) ^ (m : ℕ) •
        along hX c C (r m) (θ (coordinateField hX c le_rfl ∘ r ∘ m.succAbove)) :=
  letI : LieRingModule (vectorFields X ⊤) (PullSections p N (fullDomain p V).le_preimage) :=
    C.lieRingModule (fullDomain p V).le_preimage
  haveI : IsFlatConnection Γ(X.left, ⊤) (vectorFields X ⊤)
      (PullSections p N (fullDomain p V).le_preimage) :=
    C.isFlatConnection (fullDomain p V).le_preimage
  DeRhamForm.diff_apply_comp (coordinateField hX c le_rfl)
    (vectorFieldBracket_coordinateField hX c le_rfl) i θ r

/-- The section `s ⊗ dx_t` of `N ⊗ Ωⁱ`. -/
abbrev tensorCoord (s : PullSections p N (fullDomain p V).le_preimage) (t : Fin i → Fin n) :
    TensorSections p N V i :=
  tensorForm s fun l => c.coord (t l)

/-- The differential of `s ⊗ dx_t` on coordinate vector fields. -/
theorem formDiff_apply_coord (C : ConnectionAlong p q N)
    (s : PullSections p N (fullDomain p V).le_preimage) (t : Fin i → Fin n)
    (r : Fin (i + 1) → Fin n) :
    (C.formDiff i V (tensorEquiv hX c (tensorCoord c s t))).eval (fullDomain p V)
        (coordinateField hX c le_rfl ∘ r) =
      ∑ m : Fin (i + 1),
        ((-1) ^ (m : ℕ) * matchDet (r ∘ m.succAbove) t) • along hX c C (r m) s := by
  refine (formDiffAt_coord hX c C _ r).trans (Finset.sum_congr rfl fun m _ => ?_)
  rw [mul_smul]
  exact congrArg ((-1 : ℤ) ^ (m : ℕ) • ·) ((congrArg (along hX c C (r m))
    (eval_tensorEquiv_coord hX c s t (r ∘ m.succAbove))).trans
      ((along hX c C (r m)).map_zsmul _ _))

/-- The value of `∇ⱼ s ⊗ dxⱼ ∧ dx_t` on coordinate vector fields. -/
theorem eval_cons_coord (C : ConnectionAlong p q N)
    (s : PullSections p N (fullDomain p V).le_preimage) (t : Fin i → Fin n) (j : Fin n)
    (r : Fin (i + 1) → Fin n) :
    (tensorEquiv hX c (tensorCoord c (along hX c C j s) (Fin.cons j t : Fin (i + 1) → Fin n))).eval
        (fullDomain p V) (coordinateField hX c le_rfl ∘ r) =
      ∑ m : Fin (i + 1), if r m = j then
        ((-1) ^ (m : ℕ) * matchDet (r ∘ m.succAbove) t) • along hX c C (r m) s else 0 := by
  refine (eval_tensorEquiv_coord hX c _ _ r).trans ?_
  rw [matchDet_cons, Finset.sum_smul]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs with h
  · rw [h]
  · rw [zero_smul]

omit [CharZero k] in
/-- A sum sorted by the values of a map. -/
theorem sum_eq_sum_ite {G : Type*} [AddCommMonoid G] {m : ℕ} (r : Fin m → Fin n) (g : Fin m → G) :
    ∑ l, g l = ∑ j, ∑ l, if r l = j then g l else 0 := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ => by rw [Finset.sum_ite_eq, if_pos (Finset.mem_univ _)]

/-- The differential of a connection `∇` sends `s ⊗ dx_t` to `∑ⱼ ∇ⱼ s ⊗ dxⱼ ∧ dx_t`. -/
theorem formDiff_tensorEquiv (C : ConnectionAlong p q N)
    (s : PullSections p N (fullDomain p V).le_preimage) (t : Fin i → Fin n) :
    C.formDiff i V (tensorEquiv hX c (tensorCoord c s t)) =
      tensorEquiv hX c
        (∑ j, tensorCoord c (along hX c C j s) (Fin.cons j t : Fin (i + 1) → Fin n)) := by
  let e := RelativeForm.frameEquiv (p := p) (N := N) (i := i + 1) (V := V)
    (coordinateField hX c le_rfl) (bijective_coordinateField hX c)
  refine e.injective (funext fun r => ?_)
  let ρ : Fin (i + 1) → Fin n := Set.powersetCard.ofFinEmbEquiv.symm r
  have he : ∀ η, e η r = η.eval (fullDomain p V) (coordinateField hX c le_rfl ∘ ρ) := fun η =>
    congrArg (η.eval (fullDomain p V))
      (funext fun j => restrictVectorField_coordinateField hX c le_rfl le_top _)
  rw [map_sum, map_sum, Finset.sum_apply]
  refine (((he _).trans (formDiff_apply_coord hX c C s t ρ))).trans
    (Eq.trans ?_ (Finset.sum_congr rfl fun j _ =>
      (he _).trans (eval_cons_coord hX c C s t j ρ)).symm)
  exact sum_eq_sum_ite ρ _

end ClassicalLanglands.TensorForms
