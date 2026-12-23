import Canon.Lemmas.ComplementaryLemmas.ArithmeticTheory.GradedSpace
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.CategoryTheory.Pi.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Tensor products of graded vector spaces over a finite set of points

For a finite set `S` of points and a graded vector space at each of them, the part of degree zero of
their tensor product is a functor of the family, linear in the object at each point.  A basis of it
is given by the families of basis vectors whose degrees have sum zero.

## Main definitions and results

* `ComplementaryLemmas.ArithmeticTheory.value S E A`: this functor.
* `ComplementaryLemmas.ArithmeticTheory.valueMap`: it is multilinear in the morphisms at the points.
-/

universe u w w'

open CategoryTheory

namespace ComplementaryLemmas.ArithmeticTheory

variable {P : Type w} [DecidableEq P] (S : Finset P)

/-- The extension by zero of a function on a finite set. -/
def extend (j : S → ℕ) (p : P) : ℕ :=
  if h : p ∈ S then j ⟨p, h⟩ else 0

variable {S}

/-- The extension agrees with the function on the set. -/
theorem extend_coe (j : S → ℕ) (v : S) : extend S j v = j v :=
  dif_pos v.2

/-- The extension vanishes outside the set. -/
theorem extend_of_notMem (j : S → ℕ) {p : P} (h : p ∉ S) : extend S j p = 0 :=
  dif_neg h

/-- The extension determines the function. -/
theorem extend_injective : Function.Injective (extend S) := fun j j' h =>
  funext fun v => by rw [← extend_coe j, h, extend_coe]

variable (S) in
/-- The functions on `P` that vanish outside `S` and are bounded by `d` on `S`. -/
def box (d : S → ℕ) : Finset (P → ℕ) :=
  (Fintype.piFinset fun v => Finset.range (d v)).map ⟨extend S, extend_injective⟩

/-- The members of a box. -/
theorem mem_box {d : S → ℕ} {t : P → ℕ} :
    t ∈ box S d ↔ (∀ p ∉ S, t p = 0) ∧ ∀ v : S, t v < d v := by
  simp only [box, Finset.mem_map, Fintype.mem_piFinset, Finset.mem_range,
    Function.Embedding.coeFn_mk]
  refine ⟨?_, fun h => ⟨fun v => t v, h.2, funext fun p => ?_⟩⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨fun p hp => extend_of_notMem j hp, fun v => by rw [extend_coe]; exact hj v⟩
  · by_cases hp : p ∈ S
    · exact dif_pos hp
    · rw [extend_of_notMem _ hp, h.1 p hp]

variable {E : Type u} [Field E] {A : Type w'} [AddCommMonoid A]

/-- The entry of a tensor product of matrices. -/
def entry {x y : ∀ _ : S, GradedSpace E A} (f : ∀ v, x v ⟶ y v) (s t : P → ℕ) : E :=
  ∏ v : S, (f v).1 (s v) (t v)

variable (S) in
/-- The families of basis vectors, one at each point of `S`, whose degrees have sum zero. -/
def classes (x : ∀ _ : S, GradedSpace E A) : Set (P → ℕ) :=
  {s | s ∈ box S (fun v => (x v).dim) ∧ ∑ v : S, (x v).deg (s v) = 0}

/-- The image of a basis vector under a tensor product of matrices. -/
noncomputable def column {x y : ∀ _ : S, GradedSpace E A} (f : ∀ v, x v ⟶ y v) (s : P → ℕ) :
    (P → ℕ) →₀ E :=
  ∑ t ∈ box S (fun v => (y v).dim), Finsupp.single t (entry f s t)

/-- A tensor product of matrices preserves the sum of the degrees. -/
theorem column_mem {x y : ∀ _ : S, GradedSpace E A} (f : ∀ v, x v ⟶ y v) {s : P → ℕ}
    (hs : s ∈ classes S x) : column f s ∈ Finsupp.supported E E (classes S y) := by
  refine Submodule.sum_mem _ fun t ht => ?_
  by_cases h : entry f s t = 0
  · rw [h, Finsupp.single_zero]
    exact Submodule.zero_mem _
  · refine Finsupp.single_mem_supported E _ ⟨ht, ?_⟩
    rw [← hs.2]
    refine Finset.sum_congr rfl fun v _ => ((f v).2 _ _ ?_).2.2.symm
    exact Finset.prod_ne_zero_iff.1 h v (Finset.mem_univ v)

/-- The tensor product of matrices as a linear map. -/
noncomputable def tensor {x y : ∀ _ : S, GradedSpace E A} (f : ∀ v, x v ⟶ y v) :
    ((P → ℕ) →₀ E) →ₗ[E] (P → ℕ) →₀ E :=
  Finsupp.linearCombination E (column f)

/-- A tensor product of matrices acts on the parts of degree zero. -/
theorem tensor_mem {x y : ∀ _ : S, GradedSpace E A} (f : ∀ v, x v ⟶ y v) {ξ : (P → ℕ) →₀ E}
    (hξ : ξ ∈ Finsupp.supported E E (classes S x)) :
    tensor f ξ ∈ Finsupp.supported E E (classes S y) := by
  rw [tensor, Finsupp.linearCombination_apply]
  exact Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (column_mem f (hξ hs))

/-- The tensor product of identities is the identity. -/
theorem column_id (x : ∀ _ : S, GradedSpace E A) {s : P → ℕ} (hs : s ∈ classes S x) :
    column (fun v => 𝟙 (x v)) s = Finsupp.single s 1 := by
  have hs' := mem_box.1 hs.1
  rw [column, Finset.sum_eq_single s]
  · congr 1
    exact Finset.prod_eq_one fun v _ => (GradedSpace.id_apply _ _ _).trans (if_pos ⟨rfl, hs'.2 v⟩)
  · intro t ht hts
    have ht' := mem_box.1 ht
    obtain ⟨v, hv⟩ : ∃ v : S, s v ≠ t v := by
      by_contra! h
      refine hts (funext fun p => ?_)
      by_cases hp : p ∈ S
      · exact (h ⟨p, hp⟩).symm
      · rw [ht'.1 p hp, hs'.1 p hp]
    rw [entry, Finset.prod_eq_zero (Finset.mem_univ v), Finsupp.single_zero]
    exact (GradedSpace.id_apply _ _ _).trans (if_neg fun h => hv h.1)
  · exact fun h => (h hs.1).elim

omit [AddCommMonoid A] in
/-- The entries of a composite. -/
theorem entry_comp {x y z : ∀ _ : S, GradedSpace E A} (f : ∀ v, x v ⟶ y v) (g : ∀ v, y v ⟶ z v)
    (s r : P → ℕ) :
    entry (fun v => f v ≫ g v) s r =
      ∑ t ∈ box S (fun v => (y v).dim), entry f s t * entry g t r := by
  simp only [entry, GradedSpace.comp_apply, Finset.prod_univ_sum, box, Finset.sum_map,
    Function.Embedding.coeFn_mk, extend_coe, Finset.prod_mul_distrib]

omit [AddCommMonoid A] in
/-- The tensor product of matrices respects composition. -/
theorem tensor_column {x y z : ∀ _ : S, GradedSpace E A} (f : ∀ v, x v ⟶ y v)
    (g : ∀ v, y v ⟶ z v) (s : P → ℕ) :
    tensor g (column f s) = column (fun v => f v ≫ g v) s := by
  simp only [column, map_sum, tensor, Finsupp.linearCombination_single, entry_comp,
    Finset.smul_sum, Finsupp.smul_single, smul_eq_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => (map_sum (Finsupp.singleAddHom r) _ _).symm

variable (S E A) in
/-- The value of the complement of `S`: the part of degree zero of the tensor product of the graded
spaces at the points of `S`. -/
noncomputable def value : (∀ _ : S, GradedSpace E A) ⥤ ModuleCat.{max w u} E where
  obj x := ModuleCat.of E (Finsupp.supported E E (classes S x))
  map f := ModuleCat.ofHom ((tensor f).restrict fun _ hξ => tensor_mem f hξ)
  map_id x := ModuleCat.hom_ext <| LinearMap.ext fun ξ => Subtype.ext <| by
    change tensor (fun v => 𝟙 (x v)) ξ.1 = ξ.1
    rw [tensor, Finsupp.linearCombination_apply]
    refine (Finsupp.sum_congr fun s hs => ?_).trans (Finsupp.sum_single ξ.1)
    rw [column_id x (ξ.2 hs), Finsupp.smul_single, smul_eq_mul, mul_one]
  map_comp {x y z} f g := ModuleCat.hom_ext <| LinearMap.ext fun ξ => Subtype.ext <| by
    change tensor (fun v => f v ≫ g v) ξ.1 = tensor g (tensor f ξ.1)
    rw [tensor, Finsupp.linearCombination_apply,
      show tensor f ξ.1 = _ from Finsupp.linearCombination_apply E ξ.1, Finsupp.sum, Finsupp.sum,
      map_sum]
    exact Finset.sum_congr rfl fun s _ => by rw [map_smul, tensor_column]

omit [AddCommMonoid A] in
/-- The entries of a tensor product depend on the matrix at one point as on a factor. -/
theorem entry_update {x y : ∀ _ : S, GradedSpace E A} (f : ∀ v, x v ⟶ y v) (v : S) (φ : x v ⟶ y v)
    (s t : P → ℕ) :
    entry (Function.update f v φ) s t =
      φ.1 (s v) (t v) * ∏ u ∈ Finset.univ.erase v, (f u).1 (s u) (t u) := by
  rw [entry, ← Finset.mul_prod_erase _ _ (Finset.mem_univ v), Function.update_self]
  exact congrArg _ (Finset.prod_congr rfl fun u hu => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)])

/-- The value is additive in the morphism at each point. -/
theorem value_map_add {x y : ∀ _ : S, GradedSpace E A} (f : x ⟶ y) (v : S) (φ ψ : x v ⟶ y v) :
    (value S E A).map (X := x) (Y := y) (Function.update f v (φ + ψ)) =
      (value S E A).map (X := x) (Y := y) (Function.update f v φ) +
        (value S E A).map (X := x) (Y := y) (Function.update f v ψ) := by
  have h (s : P → ℕ) : column (Function.update f v (φ + ψ)) s =
      column (Function.update f v φ) s + column (Function.update f v ψ) s := by
    simp only [column, ← Finset.sum_add_distrib, ← Finsupp.single_add, entry_update, ← add_mul]
    rfl
  refine ModuleCat.hom_ext <| LinearMap.ext fun ξ => Subtype.ext ?_
  change tensor (Function.update f v (φ + ψ)) ξ.1 =
    tensor (Function.update f v φ) ξ.1 + tensor (Function.update f v ψ) ξ.1
  simp only [tensor, Finsupp.linearCombination_apply, h, smul_add, Finsupp.sum_add]

/-- The value is linear in the morphism at each point. -/
theorem value_map_smul {x y : ∀ _ : S, GradedSpace E A} (f : x ⟶ y) (v : S) (c : E)
    (φ : x v ⟶ y v) :
    (value S E A).map (X := x) (Y := y) (Function.update f v (c • φ)) =
      c • (value S E A).map (X := x) (Y := y) (Function.update f v φ) := by
  have h (s : P → ℕ) : column (Function.update f v (c • φ)) s =
      c • column (Function.update f v φ) s := by
    simp only [column, Finset.smul_sum, Finsupp.smul_single, entry_update, smul_eq_mul, ← mul_assoc]
    rfl
  refine ModuleCat.hom_ext <| LinearMap.ext fun ξ => Subtype.ext ?_
  change tensor (Function.update f v (c • φ)) ξ.1 = c • tensor (Function.update f v φ) ξ.1
  simp only [tensor, Finsupp.linearCombination_apply, h, Finsupp.smul_sum, smul_comm c]

variable (S E A) in
/-- The value of a morphism is multilinear in the morphisms at the points. -/
noncomputable def valueMap (x y : ∀ _ : S, GradedSpace E A) :
    MultilinearMap E (fun v : S => x v ⟶ y v)
      ((value S E A).obj x ⟶ (value S E A).obj y) where
  toFun f := (value S E A).map f
  map_update_add' f v φ ψ := by
    convert value_map_add (x := x) (y := y) f v φ ψ
  map_update_smul' f v c φ := by
    convert value_map_smul (x := x) (y := y) f v c φ

end ComplementaryLemmas.ArithmeticTheory
