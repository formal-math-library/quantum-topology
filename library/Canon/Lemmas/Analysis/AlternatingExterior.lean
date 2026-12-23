/-
Exterior algebra elements as alternating forms of all degrees.
-/
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.CliffordAlgebra.Fold
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
import Mathlib.LinearAlgebra.ExteriorPower.Pairing
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Module.Alternating.Basic

/-!
# The exterior algebra of the dual as the space of alternating forms

Let `E` be a finite-dimensional real normed space, `W` a real vector space and `e` a linear
equivalence of `W` with the dual of `E`.  The exterior algebra of `W` is the space of families,
one for each degree, of continuous alternating forms on `E`.

## Main definitions

* `ExteriorAlgebra.toForms e`: the linear map sending an element of the exterior algebra to
  its forms in all degrees.
* `ExteriorAlgebra.formsEquiv e b`: the same as a linear equivalence, for a basis `b` of `E`.

## Main results

* `ExteriorAlgebra.toForms_ι_mul_apply`: multiplication by a generator on the left is the
  wedge product with the one-form that it stands for.
* `ExteriorAlgebra.toForms_one_zero`, `ExteriorAlgebra.toForms_one_succ`: the unit is the
  constant `1` in degree zero.
-/

open Set.powersetCard exteriorPower

noncomputable section

/-- On a finite-dimensional space a multilinear form is continuous. -/
theorem MultilinearMap.continuous_of_finiteDimensional_real {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {κ : Type*} [Fintype κ]
    (f : MultilinearMap ℝ (fun _ : κ => E) ℝ) : Continuous f := by
  classical
  set b := Module.finBasis ℝ E
  have hf : ⇑f = fun v => ∑ r : κ → Fin (Module.finrank ℝ E),
      (∏ k, b.repr (v k) (r k)) • f (fun k => b (r k)) := by
    funext v
    conv_lhs => rw [show v = fun k => ∑ i, b.repr (v k) i • b i from
      funext fun k => (b.sum_repr (v k)).symm]
    rw [f.map_sum]
    exact Finset.sum_congr rfl fun r _ => f.map_smul_univ _ _
  rw [hf]
  refine continuous_finsetSum _ fun r _ => ?_
  simp only [smul_eq_mul]
  exact (continuous_finsetProd _ fun k _ => (b.coord (r k)).continuous_of_finiteDimensional.comp
    (continuous_apply (A := fun _ : κ => E) k)).mul continuous_const

namespace ExteriorAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {W : Type*} [AddCommGroup W] [Module ℝ W] (e : W ≃ₗ[ℝ] Module.Dual ℝ E)

section Coefficient

variable {q : ℕ}

/-- The alternating form in `a₁, …, a_q : W` which pairs their product with an element of the
`q`-th exterior power of `E`. -/
def pairingForm (x : ⋀[ℝ]^q E) : W [⋀^Fin q]→ₗ[ℝ] ℝ :=
  ((LinearMap.applyₗ x).compAlternatingMap (alternatingMapToDual ℝ E q)).compLinearMap
    e.toLinearMap

/-- The value of `ExteriorAlgebra.pairingForm` on a product of vectors is a determinant. -/
theorem pairingForm_ιMulti (v : Fin q → E) (a : Fin q → W) :
    pairingForm e (exteriorPower.ιMulti ℝ q v) a =
      Matrix.det (Matrix.of fun i j => e (a j) (v i)) := by
  simp [pairingForm, AlternatingMap.compLinearMap_apply]

/-- The coefficient in degree `q` of an element of the exterior algebra of `W`, paired with an
element of the `q`-th exterior power of `E`. -/
def formCoeff : ⋀[ℝ]^q E →ₗ[ℝ] ExteriorAlgebra ℝ W →ₗ[ℝ] ℝ where
  toFun x := liftAlternating (Pi.single q (pairingForm e x))
  map_add' x y := by
    have h : pairingForm e (x + y) = pairingForm e x + pairingForm e y := by
      ext a
      simp [pairingForm]
    rw [h, Pi.single_add, map_add]
  map_smul' c x := by
    have h : pairingForm e (c • x) = c • pairingForm e x := by
      ext a
      simp [pairingForm]
    rw [h, Pi.single_smul, map_smul, RingHom.id_apply]

/-- On the product of `n` generators the coefficient in degree `q` is a determinant for `n = q`,
and zero otherwise. -/
theorem formCoeff_ιMulti (v : Fin q → E) (a : Fin q → W) :
    formCoeff e (exteriorPower.ιMulti ℝ q v) (ExteriorAlgebra.ιMulti ℝ q a) =
      Matrix.det (Matrix.of fun i j => e (a j) (v i)) := by
  simp [formCoeff, liftAlternating_apply_ιMulti, pairingForm_ιMulti]

/-- The coefficient in degree `q` of a product of `n ≠ q` generators vanishes. -/
theorem formCoeff_ιMulti_of_ne {n : ℕ} (h : n ≠ q) (x : ⋀[ℝ]^q E) (a : Fin n → W) :
    formCoeff e x (ExteriorAlgebra.ιMulti ℝ n a) = 0 := by
  simp [formCoeff, liftAlternating_apply_ιMulti, Pi.single_eq_of_ne h]

end Coefficient

variable [FiniteDimensional ℝ E]

/-- The element `w` of the exterior algebra as a form in degree `q`. -/
def toForm (q : ℕ) (w : ExteriorAlgebra ℝ W) : E [⋀^Fin q]→L[ℝ] ℝ :=
  { (LinearMap.applyₗ w ∘ₗ formCoeff e).compAlternatingMap (exteriorPower.ιMulti ℝ q) with
    cont := MultilinearMap.continuous_of_finiteDimensional_real
      ((LinearMap.applyₗ w ∘ₗ formCoeff e).compAlternatingMap
        (exteriorPower.ιMulti ℝ q)).toMultilinearMap }

/-- The value of an element of the exterior algebra on vectors. -/
theorem toForm_apply {q : ℕ} (w : ExteriorAlgebra ℝ W) (v : Fin q → E) :
    toForm e q w v = formCoeff e (exteriorPower.ιMulti ℝ q v) w := rfl

/-- The element of the exterior algebra as a family of forms, one in each degree. -/
def toForms : ExteriorAlgebra ℝ W →ₗ[ℝ] (q : ℕ) → E [⋀^Fin q]→L[ℝ] ℝ where
  toFun w q := toForm e q w
  map_add' w w' := by
    funext q
    ext v
    simp [toForm_apply]
  map_smul' c w := by
    funext q
    ext v
    simp [toForm_apply]

/-- The value of `ExteriorAlgebra.toForms` on vectors. -/
theorem toForms_apply {q : ℕ} (w : ExteriorAlgebra ℝ W) (v : Fin q → E) :
    toForms e w q v = formCoeff e (exteriorPower.ιMulti ℝ q v) w := rfl

/-- **Left multiplication by a generator is the wedge product with a one-form**, without
factorial factors. -/
theorem toForms_ι_mul_apply {q : ℕ} (a : W) (w : ExteriorAlgebra ℝ W) (v : Fin (q + 1) → E) :
    toForms e (ι ℝ a * w) (q + 1) v =
      ∑ i : Fin (q + 1), (-1 : ℝ) ^ (i : ℕ) * e a (v i) * toForms e w q (i.removeNth v) := by
  have h : (fun n : ℕ => (Pi.single (M := fun n => W [⋀^Fin n]→ₗ[ℝ] ℝ) (q + 1)
        (pairingForm e (exteriorPower.ιMulti ℝ (q + 1) v)) n.succ).curryLeft a) =
      ∑ i : Fin (q + 1), ((-1 : ℝ) ^ (i : ℕ) * e a (v i)) •
        Pi.single (M := fun n => W [⋀^Fin n]→ₗ[ℝ] ℝ) q
          (pairingForm e (exteriorPower.ιMulti ℝ q (i.removeNth v))) := by
    funext n
    ext a'
    rw [Finset.sum_apply]
    refine Eq.trans ?_ (map_sum ({ toFun := fun g => g a', map_zero' := rfl
                                   map_add' := fun _ _ => rfl } : W [⋀^Fin n]→ₗ[ℝ] ℝ →+ ℝ)
      _ _).symm
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    by_cases hn : n = q
    · subst hn
      simp only [Pi.single_eq_same, Pi.smul_apply, AlternatingMap.smul_apply, smul_eq_mul,
        pairingForm_ιMulti, AlternatingMap.curryLeft_apply_apply, Nat.succ_eq_add_one]
      rw [Matrix.det_succ_column_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.submatrix, Fin.removeNth, Matrix.vecCons]
    · simp [Pi.single_eq_of_ne hn, Nat.succ_eq_add_one, Pi.single_eq_of_ne
        (show n + 1 ≠ q + 1 by omega)]
  simp only [toForms_apply, formCoeff, LinearMap.coe_mk, AddHom.coe_mk, liftAlternating_ι_mul]
  rw [h, map_sum, LinearMap.sum_apply]
  simp [map_smul]

/-- The product with a generator has no component in degree zero. -/
theorem toForms_ι_mul_zero (a : W) (w : ExteriorAlgebra ℝ W) : toForms e (ι ℝ a * w) 0 = 0 := by
  ext v
  simp only [toForms_apply, formCoeff, LinearMap.coe_mk, AddHom.coe_mk, liftAlternating_ι_mul]
  have h : (fun n : ℕ => (Pi.single (M := fun n => W [⋀^Fin n]→ₗ[ℝ] ℝ) 0
      (pairingForm e (exteriorPower.ιMulti ℝ 0 v)) n.succ).curryLeft a) = 0 := by
    funext n
    ext a'
    simp
  rw [h]
  simp

/-- The unit is the constant `1` in degree zero. -/
theorem toForms_one_zero :
    toForms e (1 : ExteriorAlgebra ℝ W) 0 =
      ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1 := by
  ext v
  have h := formCoeff_ιMulti e v (fun i : Fin 0 => i.elim0)
  rw [ExteriorAlgebra.ιMulti_zero_apply] at h
  simp [toForms_apply, h]

/-- The unit vanishes in positive degree. -/
theorem toForms_one_succ (q : ℕ) : toForms e (1 : ExteriorAlgebra ℝ W) (q + 1) = 0 := by
  ext v
  have h := formCoeff_ιMulti_of_ne e (Nat.succ_ne_zero q).symm
    (exteriorPower.ιMulti ℝ (q + 1) v) (fun i : Fin 0 => i.elim0)
  rw [ExteriorAlgebra.ιMulti_zero_apply] at h
  simpa [toForms_apply] using h

/-- The forms of an element of the exterior algebra of the dual are natural in linear maps. -/
theorem toForms_map_dualMap {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] (T : E →L[ℝ] E') (w : ExteriorAlgebra ℝ (Module.Dual ℝ E')) :
    ∀ (q : ℕ) (v : Fin q → E),
      toForms (LinearEquiv.refl ℝ (Module.Dual ℝ E)) (map T.toLinearMap.dualMap w) q v =
        toForms (LinearEquiv.refl ℝ (Module.Dual ℝ E')) w q (T ∘ v) := by
  induction w using CliffordAlgebra.left_induction with
  | algebraMap r =>
    intro q v
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul,
      map_smul]
    cases q with
    | zero => simp [toForms_one_zero]
    | succ q => simp [toForms_one_succ]
  | add a a' ha ha' =>
    intro q v
    simp [ha q v, ha' q v]
  | ι_mul a m ha =>
    intro q v
    rw [map_mul, map_apply_ι]
    cases q with
    | zero => simp [toForms_ι_mul_zero]
    | succ q =>
      rw [toForms_ι_mul_apply, toForms_ι_mul_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ha q]
      rfl

section Basis

variable {I : Type*} [LinearOrder I] [Fintype I] (b : Module.Basis I ℝ E)

/-- The basis of `W` dual to the basis `b` of `E`. -/
def dualWBasis : Module.Basis I ℝ W := b.dualBasis.map e.symm

omit [FiniteDimensional ℝ E] in
/-- The basis of `W` corresponds to the coordinates of `b`. -/
theorem apply_dualWBasis (i j : I) : e (dualWBasis e b i) (b j) = if i = j then 1 else 0 := by
  simp [dualWBasis, Finsupp.single_apply, eq_comm]

/-- The forms of the basis elements of the exterior algebra on the increasing tuples of `b`. -/
theorem toForms_basis_apply {q : ℕ} (s : Finset I) (t : Set.powersetCard I q) :
    toForms e ((dualWBasis e b).ExteriorAlgebra s) q (b ∘ ofFinEmbEquiv.symm t) =
      if s = (t : Finset I) then 1 else 0 := by
  rw [toForms_apply]
  by_cases hq : s.card = q
  · rw [ExteriorAlgebra.basis_apply_ofCard (dualWBasis e b) hq, ExteriorAlgebra.ιMulti_family,
      formCoeff_ιMulti]
    set s' : Set.powersetCard I q := ofCard hq
    have hdet : Matrix.det (Matrix.of fun i j =>
        e (dualWBasis e b (ofFinEmbEquiv.symm s' j)) (b (ofFinEmbEquiv.symm t i))) =
        pairingDual ℝ E q (exteriorPower.ιMulti ℝ q
          ((fun i => e (dualWBasis e b i)) ∘ ofFinEmbEquiv.symm s'))
          (exteriorPower.ιMulti ℝ q (b ∘ ofFinEmbEquiv.symm t)) := by
      rw [pairingDual_ιMulti_ιMulti]
      rfl
    simp only [Function.comp_apply]
    rw [hdet]
    split_ifs with h
    · have hst : s' = t := Subtype.ext (by simpa [s'] using h)
      rw [hst]
      exact pairingDual_apply_apply_eq_one (R := ℝ) b (fun i => e (dualWBasis e b i))
        (fun i => by rw [apply_dualWBasis, if_pos rfl])
        (fun i j hij => by rw [apply_dualWBasis, if_neg hij]) q _
    · refine pairingDual_apply_apply_eq_one_zero (R := ℝ) b (fun i => e (dualWBasis e b i))
        (fun i j hij => by rw [apply_dualWBasis, if_neg hij]) q _ _ fun h' => h ?_
      have hst : s' = t := ofFinEmbEquiv.symm.injective h'
      simpa [s'] using congrArg (fun x : Set.powersetCard I q => (x : Finset I)) hst
  · rw [ExteriorAlgebra.basis_apply]
    simp only [ExteriorAlgebra.ιMulti_family]
    rw [formCoeff_ιMulti_of_ne e hq, if_neg]
    rintro rfl
    exact hq (Set.powersetCard.card_eq t)

/-- The element of the exterior algebra with the given forms. -/
def ofForms (η : (q : ℕ) → E [⋀^Fin q]→L[ℝ] ℝ) : ExteriorAlgebra ℝ W :=
  ∑ s : Finset I, η s.card (b ∘ ofFinEmbEquiv.symm (ofCard (n := s.card) rfl)) •
    (dualWBasis e b).ExteriorAlgebra s

omit [FiniteDimensional ℝ E] [Fintype I] in
/-- Two alternating forms agreeing on the increasing tuples of a basis are equal. -/
theorem ext_increasing {q : ℕ} {f g : E [⋀^Fin q]→L[ℝ] ℝ}
    (h : ∀ t : Set.powersetCard I q,
      f (b ∘ ofFinEmbEquiv.symm t) = g (b ∘ ofFinEmbEquiv.symm t)) : f = g := by
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    (exteriorPower.alternatingMapLinearEquiv.injective ((b.exteriorPower q).ext fun t => ?_))
  rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  exact h t

/-- The forms of `ExteriorAlgebra.ofForms` are the given ones. -/
theorem toForms_ofForms (η : (q : ℕ) → E [⋀^Fin q]→L[ℝ] ℝ) : toForms e (ofForms e b η) = η := by
  funext q
  refine ext_increasing b fun t => ?_
  simp only [ofForms, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply,
    toForms_basis_apply e b, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true]
  obtain ⟨t, ht⟩ := t
  have key : ∀ (n : ℕ) (hn : t.card = n),
      η t.card (b ∘ ofFinEmbEquiv.symm (ofCard (n := t.card) rfl)) =
        η n (b ∘ ofFinEmbEquiv.symm ⟨t, hn⟩) := by
    rintro n rfl
    rfl
  exact key q ht

/-- **The exterior algebra of the dual is the space of forms of all degrees.** -/
def formsEquiv : ExteriorAlgebra ℝ W ≃ₗ[ℝ] (q : ℕ) → E [⋀^Fin q]→L[ℝ] ℝ where
  toLinearMap := toForms e
  invFun := ofForms e b
  left_inv w := by
    have h : (LinearMap.id : ExteriorAlgebra ℝ W →ₗ[ℝ] _) =
        { toFun := fun x => ofForms e b (toForms e x)
          map_add' := fun x y => by simp [ofForms, add_smul, Finset.sum_add_distrib]
          map_smul' := fun c x => by simp [ofForms, Finset.smul_sum, smul_smul] } := by
      refine (dualWBasis e b).ExteriorAlgebra.ext fun s => ?_
      simp only [LinearMap.id_apply, LinearMap.coe_mk, AddHom.coe_mk, ofForms,
        toForms_basis_apply e b]
      rw [Finset.sum_eq_single s (fun x _ hx => by
          rw [if_neg (by simpa using Ne.symm hx), zero_smul])
          (fun h => absurd (Finset.mem_univ s) h),
        if_pos (by simp), one_smul]
    exact (LinearMap.congr_fun h w).symm
  right_inv := toForms_ofForms e b

end Basis

end ExteriorAlgebra
