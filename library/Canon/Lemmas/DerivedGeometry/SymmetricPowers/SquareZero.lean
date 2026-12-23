import Canon.Lemmas.DerivedGeometry.SymmetricPowers.Shapes
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.LinearAlgebra.Multilinear.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Basis

/-!
# The tensor powers of the square-zero extension by the variables

The square-zero extension `k ⊕ kι` has the basis `1` and the letters of `ι`, so its tensor powers
have the partial words as bases.  Sending the letters to the variables is a linear map to the
polynomials that keeps the unit, and the products of the images are the cocone of the words.

## Main definitions and results

* `DerivedGeometry.SymmetricPowers.squareZero`, `DerivedGeometry.SymmetricPowers.squareZeroLift`
* `DerivedGeometry.SymmetricPowers.wordCoords`: the coordinates of a tensor of square-zero elements.
-/

universe u

open CategoryTheory

noncomputable section

namespace DerivedGeometry.SymmetricPowers

variable (k : Type u) [CommRing k] (ι : Type u)

/-- The square-zero extension of the ground ring by the variables. -/
abbrev squareZero : CommAlgCat.{u} k := CommAlgCat.of k (TrivSqZeroExt k (ι → k))

/-- The coordinates of the square-zero extension at the unit and the letters. -/
def squareZeroCoords : squareZero k ι ≃ₗ[k] (Option ι → k) where
  toFun x o := o.elim x.fst x.snd
  invFun f := (f none, fun i => f (some i))
  map_add' x y := funext fun o => by cases o <;> rfl
  map_smul' c x := funext fun o => by cases o <;> rfl
  left_inv _ := rfl
  right_inv f := funext fun o => by cases o <;> rfl

variable [Fintype ι]

/-- The unit and the letters form a basis of the square-zero extension. -/
def squareZeroBasis : Module.Basis (Option ι) k (squareZero k ι) :=
  Module.Basis.ofEquivFun (squareZeroCoords k ι)

theorem squareZeroBasis_repr (x : squareZero k ι) (o : Option ι) :
    (squareZeroBasis k ι).repr x o = o.elim x.fst x.snd :=
  rfl

theorem squareZeroBasis_none : squareZeroBasis k ι none = 1 := by
  classical
  refine (squareZeroBasis k ι).repr.injective (Finsupp.ext fun o => ?_)
  rw [Module.Basis.repr_self, squareZeroBasis_repr]
  cases o with
  | none => exact Finsupp.single_eq_same
  | some i => exact Finsupp.single_eq_of_ne (by simp)

/-- The linear map to the polynomials that keeps the unit and names the letters. -/
def squareZeroLift : squareZero k ι →ₗ[k] MvPolynomial ι k :=
  (squareZeroBasis k ι).constr k fun o => o.elim 1 MvPolynomial.X

theorem squareZeroLift_basis (o : Option ι) :
    squareZeroLift k ι (squareZeroBasis k ι o) = o.elim 1 MvPolynomial.X :=
  Module.Basis.constr_basis _ _ _ _

theorem squareZeroLift_one : squareZeroLift k ι 1 = 1 := by
  rw [← squareZeroBasis_none, squareZeroLift_basis]
  rfl

variable {n : ℕ}

/-- The coordinates at the partial words of a tensor of elements at the positions of `S`, with the
unit at every other position. -/
def wordCoords (S : Finset (Fin n)) :
    MultilinearMap k (fun _ : S => squareZero k ι) ((Fin n → Option ι) →₀ k) :=
  (Finsupp.linearEquivFunOnFinite k k (Fin n → Option ι)).symm.toLinearMap.compMultilinearMap
    (MultilinearMap.pi fun w => (∏ a ∈ Sᶜ, (squareZeroBasis k ι).repr 1 (w a)) •
      (MultilinearMap.mkPiAlgebra k S k).compLinearMap fun a => (squareZeroBasis k ι).coord (w a))

theorem wordCoords_apply (S : Finset (Fin n)) (v : S → squareZero k ι) (w : Fin n → Option ι) :
    wordCoords k ι S v w = (∏ a ∈ Sᶜ, (squareZeroBasis k ι).repr 1 (w a)) *
      ∏ a : S, (squareZeroBasis k ι).repr (v a) (w a) :=
  rfl

/-- The coordinates are those of the elements with the unit put in at the other positions. -/
theorem wordCoords_eq_prod (S : Finset (Fin n)) (v : S → squareZero k ι) (w : Fin n → Option ι) :
    wordCoords k ι S v w =
      ∏ a, (squareZeroBasis k ι).repr (if h : a ∈ S then v ⟨a, h⟩ else 1) (w a) := by
  rw [wordCoords_apply, ← Finset.prod_compl_mul_prod S]
  congr 1
  · exact Finset.prod_congr rfl fun a ha => by rw [dif_neg (Finset.mem_compl.1 ha)]
  · rw [← Finset.prod_coe_sort S]
    exact Finset.prod_congr rfl fun a _ => by rw [dif_pos a.2]

/-- A word with a letter outside the positions has the coordinate zero. -/
theorem wordCoords_eq_zero (S : Finset (Fin n)) (v : S → squareZero k ι) {w : Fin n → Option ι}
    {a : Fin n} (ha : a ∉ S) (hw : w a ≠ none) : wordCoords k ι S v w = 0 := by
  classical
  rw [wordCoords_apply, Finset.prod_eq_zero (Finset.mem_compl.2 ha), zero_mul]
  rw [← squareZeroBasis_none, Module.Basis.repr_self, Finsupp.single_eq_of_ne hw]

variable {k ι} {S : Finset (Fin n)} (hS : ∀ a, a ∈ S)

include hS in
/-- With an element at every position, the coordinates are the products of the coordinates. -/
theorem wordCoords_apply_of_forall_mem (v : S → squareZero k ι) (w : Fin n → Option ι) :
    wordCoords k ι S v w = ∏ a : S, (squareZeroBasis k ι).repr (v a) (w a) := by
  rw [wordCoords_apply, (Finset.compl_eq_empty_iff S).2 (Finset.eq_univ_of_forall hS),
    Finset.prod_empty, one_mul]

include hS in
theorem wordCoords_basis (i : S → Option ι) :
    wordCoords k ι S (fun a => squareZeroBasis k ι (i a)) =
      Finsupp.single (fun a => i ⟨a, hS a⟩) 1 := by
  classical
  refine Finsupp.ext fun w => ?_
  rw [wordCoords_apply_of_forall_mem hS, Finsupp.single_apply]
  simp only [Module.Basis.repr_self, Finsupp.single_apply]
  by_cases h : (fun a => i ⟨a, hS a⟩) = w
  · subst h
    rw [if_pos rfl]
    exact Finset.prod_eq_one fun a _ => if_pos rfl
  · rw [if_neg h]
    obtain ⟨a, ha⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨a, hS a⟩) (if_neg ha)

include hS in
/-- The coordinates at the words are the tensor power. -/
theorem bijective_lift_wordCoords :
    Function.Bijective (PiTensorProduct.lift (wordCoords k ι S)) := by
  classical
  let e : (S → Option ι) ≃ (Fin n → Option ι) :=
    { toFun := fun i a => i ⟨a, hS a⟩
      invFun := fun w a => w a
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let B := Basis.piTensorProduct fun _ : S => squareZeroBasis k ι
  have h : PiTensorProduct.lift (wordCoords k ι S) =
      (B.equiv Finsupp.basisSingleOne e).toLinearMap := B.ext fun i => by
    refine Eq.trans ?_ (B.equiv_apply i Finsupp.basisSingleOne e).symm
    rw [show B i = _ from Basis.piTensorProduct_apply _ i, PiTensorProduct.lift.tprod,
      wordCoords_basis hS, Finsupp.coe_basisSingleOne]
    rfl
  rw [h]
  exact (B.equiv Finsupp.basisSingleOne e).bijective

include hS in
/-- The cocone of the words takes the products of the images. -/
theorem linearCombination_wordCoords (v : S → squareZero k ι) :
    Finsupp.linearCombination k (fun w : Fin n → Option ι =>
        MvPolynomial.monomial (content w) (1 : k)) (wordCoords k ι S v) =
      ∏ a : S, squareZeroLift k ι (v a) := by
  classical
  refine MultilinearMap.congr_fun (f := (Finsupp.linearCombination k fun w : Fin n → Option ι =>
      MvPolynomial.monomial (content w) (1 : k)).compMultilinearMap (wordCoords k ι S))
    (g := (MultilinearMap.mkPiAlgebra k S (MvPolynomial ι k)).compLinearMap fun _ =>
      squareZeroLift k ι)
    (Module.Basis.ext_multilinear (fun _ => squareZeroBasis k ι) fun i => ?_) v
  simp only [LinearMap.compMultilinearMap_apply, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, wordCoords_basis hS, Finsupp.linearCombination_single,
    one_smul]
  let w : Fin n → ι →₀ ℕ := fun a => (i ⟨a, hS a⟩).elim 0 fun x => Finsupp.single x 1
  refine (MvPolynomial.monomial_sum_one Finset.univ w).trans ?_
  refine Fintype.prod_equiv ((Equiv.subtypeUnivEquiv hS).symm) _ _ fun a => ?_
  refine Eq.trans ?_ (squareZeroLift_basis k ι _).symm
  change MvPolynomial.monomial ((i ⟨a, hS a⟩).elim 0 fun x => Finsupp.single x 1) (1 : k) =
    (i ⟨a, hS a⟩).elim 1 MvPolynomial.X
  cases i ⟨a, hS a⟩ <;> rfl

/-- Moving along an injection, with the unit off its image, moves the words. -/
theorem wordCoords_push {m : ℕ} (e : Fin n ↪ Fin m) {T : Finset (Fin m)} (hS : ∀ a, a ∈ S)
    (hT : ∀ b, b ∈ T) (F : Fin m → Finset (Fin n)) (hF : ∀ a b, a ∈ F b ↔ e a = b)
    (v : Fin n → squareZero k ι) :
    wordCoords k ι T (fun b => ∏ a ∈ F b, v a) =
      Finsupp.lmapDomain k k (push e) (wordCoords k ι S fun a => v a) := by
  classical
  have hF₁ : ∀ a, ∏ a' ∈ F (e a), v a' = v a := fun a => by
    rw [show F (e a) = {a} from Finset.ext fun a' => by
      rw [hF, Finset.mem_singleton, e.apply_eq_iff_eq], Finset.prod_singleton]
  have hF₀ : ∀ b, b ∉ Set.range e → ∏ a ∈ F b, v a = 1 := fun b hb => by
    rw [show F b = ∅ from Finset.eq_empty_of_forall_notMem fun a ha => hb ⟨a, (hF a b).1 ha⟩,
      Finset.prod_empty]
  refine Finsupp.ext fun w => ?_
  have hval : ∀ (p : ℕ) (U : Finset (Fin p)) (hU : ∀ b, b ∈ U) (u : Fin p → squareZero k ι)
      (z : Fin p → Option ι), wordCoords k ι U (fun b => u b) z =
        ∏ b : Fin p, (squareZeroBasis k ι).repr (u b) (z b) := fun p U hU u z => by
    rw [wordCoords_apply_of_forall_mem hU]
    exact Fintype.prod_equiv (Equiv.subtypeUnivEquiv hU) _ _ fun _ => rfl
  refine (hval m T hT (fun b => ∏ a ∈ F b, v a) w).trans ?_
  have hinj : Function.Injective (push (ι := ι) e) := fun z z' h => funext fun a => by
    rw [← push_apply e z a, h, push_apply]
  rw [Finsupp.lmapDomain_apply]
  by_cases hw : ∀ b, b ∉ Set.range e → w b = none
  · have hpush : push e (w ∘ e) = w := funext fun b => by
      by_cases hb : b ∈ Set.range e
      · obtain ⟨a, rfl⟩ := hb; exact push_apply _ _ _
      · rw [push_eq_none _ _ hb, hw b hb]
    conv_rhs => rw [← hpush, Finsupp.mapDomain_apply hinj, hval n S hS v]
    refine (Fintype.prod_of_injective e e.injective _ _ (fun b hb => ?_) fun a => ?_).symm
    · rw [hF₀ b hb, hw b hb, ← squareZeroBasis_none, Module.Basis.repr_self,
        Finsupp.single_eq_same]
    · rw [hF₁]; rfl
  · push Not at hw
    obtain ⟨b, hb, hwb⟩ := hw
    rw [Finsupp.mapDomain_of_notMem_range]
    · refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
      rw [hF₀ b hb, ← squareZeroBasis_none, Module.Basis.repr_self,
        Finsupp.single_eq_of_ne hwb]
    · rintro ⟨z, rfl⟩
      exact hwb (push_eq_none _ _ hb)

end DerivedGeometry.SymmetricPowers
