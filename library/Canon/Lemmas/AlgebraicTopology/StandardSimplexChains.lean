/-
The chains of a standard simplex with coefficients are exact.
-/
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.Algebra.Category.Grp.Preadditive
import Mathlib.Data.Finsupp.SMul

/-!
# Chains of a standard simplex with coefficients

For an object `k` of the simplex category and an abelian group `A` let a chain of degree `j` be a
finitely supported function on the maps `[j] ⟶ k` with values in `A`. With the alternating sum
of the faces and the sum of the values as augmentation this is a complex which is exact and
surjective at the end: putting the vertex `0` in front contracts it. So the free cosimplicial
objects on the simplices resolve a constant one.

## Main results

* `AlgebraicTopology.StandardSimplexChains.bd_bd`: it is a complex.
* `AlgebraicTopology.StandardSimplexChains.exists_bd_eq`: exactness in positive degrees.
* `AlgebraicTopology.StandardSimplexChains.exists_bd_eq_of_aug_eq_zero`: exactness in degree
  zero.
* `AlgebraicTopology.StandardSimplexChains.aug_surjective`: surjectivity.
-/

universe u

open CategoryTheory Simplicial Finsupp Opposite

noncomputable section

namespace AlgebraicTopology.StandardSimplexChains

variable {k : SimplexCategory} {A : Type u} [AddCommGroup A]

/-- The face `i` on chains. -/
def face (j : ℕ) (i : Fin (j + 2)) : ((⦋j + 1⦌ ⟶ k) →₀ A) →+ ((⦋j⦌ ⟶ k) →₀ A) :=
  mapDomain.addMonoidHom fun θ => SimplexCategory.δ i ≫ θ

/-- The boundary of chains. -/
def bd (j : ℕ) : ((⦋j + 1⦌ ⟶ k) →₀ A) →+ ((⦋j⦌ ⟶ k) →₀ A) :=
  ∑ i : Fin (j + 2), ((-1 : ℤ) ^ (i : ℕ)) • face j i

/-- The sum of the values of a chain of degree zero. -/
def aug : ((⦋0⦌ ⟶ k) →₀ A) →+ A := liftAddHom fun _ => AddMonoidHom.id A

/-- The vertex `0` put in front. -/
def cone (j : ℕ) : ((⦋j⦌ ⟶ k) →₀ A) →+ ((⦋j + 1⦌ ⟶ k) →₀ A) :=
  mapDomain.addMonoidHom SSet.Augmented.StandardSimplex.shift

/-- The boundary of a generator. -/
theorem bd_single (j : ℕ) (θ : ⦋j + 1⦌ ⟶ k) (a : A) :
    bd j (single θ a) =
      ∑ i : Fin (j + 2), ((-1 : ℤ) ^ (i : ℕ)) • single (SimplexCategory.δ i ≫ θ) a := by
  simp [bd, face, mapDomain_single]

/-- The simplicial abelian group of chains. -/
def chains (k : SimplexCategory) (A : Type u) [AddCommGroup A] :
    SimplicialObject AddCommGrpCat.{u} where
  obj n := AddCommGrpCat.of ((n.unop ⟶ k) →₀ A)
  map f := AddCommGrpCat.ofHom (mapDomain.addMonoidHom fun θ => f.unop ≫ θ)
  map_id n := AddCommGrpCat.hom_ext (Finsupp.addHom_ext fun θ a => by simp [mapDomain_single])
  map_comp f g := AddCommGrpCat.hom_ext (Finsupp.addHom_ext fun θ a => by simp [mapDomain_single])

/-- The boundary squares to zero. -/
theorem bd_bd (j : ℕ) (c : (⦋j + 2⦌ ⟶ k) →₀ A) : bd j (bd (j + 1) c) = 0 := by
  have h : ∀ j (c : (⦋j + 1⦌ ⟶ k) →₀ A),
      bd j c = AlternatingFaceMapComplex.objD (chains k A) j c := fun j c => by
    have hsum : ∀ (s : Finset (Fin (j + 2)))
        (f : Fin (j + 2) → ((chains k A).obj (op ⦋j + 1⦌) ⟶ (chains k A).obj (op ⦋j⦌))),
        (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom :=
      fun s f => map_sum AddCommGrpCat.homAddEquiv f s
    simp only [bd, AlternatingFaceMapComplex.objD, hsum, AddCommGrpCat.hom_zsmul]
    rfl
  rw [h, h]
  exact ConcreteCategory.congr_hom (AlternatingFaceMapComplex.d_squared (chains k A) j) c

/-- The first face of a cone is the simplex. -/
theorem δ_zero_comp_shift {j : ℕ} (θ : ⦋j⦌ ⟶ k) :
    SimplexCategory.δ 0 ≫ SSet.Augmented.StandardSimplex.shift θ = θ := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_))
  change SSet.Augmented.StandardSimplex.shiftFun _ (Fin.succAbove 0 l) = _
  rw [Fin.succAbove_zero, SSet.Augmented.StandardSimplex.shiftFun_succ]
  rfl

/-- The other faces of a cone are the cones of the faces. -/
theorem δ_succ_comp_shift {j : ℕ} (i : Fin (j + 2)) (θ : ⦋j + 1⦌ ⟶ k) :
    SimplexCategory.δ i.succ ≫ SSet.Augmented.StandardSimplex.shift θ =
      SSet.Augmented.StandardSimplex.shift (SimplexCategory.δ i ≫ θ) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_))
  refine Fin.cases ?_ (fun m => ?_) l
  · change SSet.Augmented.StandardSimplex.shiftFun θ.toOrderHom (Fin.succAbove i.succ 0) =
      SSet.Augmented.StandardSimplex.shiftFun (SimplexCategory.δ i ≫ θ).toOrderHom 0
    rw [Fin.succ_succAbove_zero, SSet.Augmented.StandardSimplex.shiftFun_zero,
      SSet.Augmented.StandardSimplex.shiftFun_zero]
  · change SSet.Augmented.StandardSimplex.shiftFun θ.toOrderHom (Fin.succAbove i.succ m.succ) =
      SSet.Augmented.StandardSimplex.shiftFun (SimplexCategory.δ i ≫ θ).toOrderHom m.succ
    rw [Fin.succ_succAbove_succ, SSet.Augmented.StandardSimplex.shiftFun_succ,
      SSet.Augmented.StandardSimplex.shiftFun_succ]
    rfl

/-- The cone contracts the chains in positive degrees. -/
theorem bd_cone (j : ℕ) (c : (⦋j + 1⦌ ⟶ k) →₀ A) :
    bd (j + 1) (cone (j + 1) c) + cone j (bd j c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' => rw [map_add, map_add, map_add, map_add, add_add_add_comm, h, h']
  | single θ a =>
    simp only [cone, mapDomain.addMonoidHom_apply, mapDomain_single, bd_single]
    rw [Fin.sum_univ_succ, mapDomain_finsetSum]
    simp only [Fin.val_zero, pow_zero, one_smul, δ_zero_comp_shift, δ_succ_comp_shift, Fin.val_succ,
      pow_succ, mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib, mapDomain_smul,
      mapDomain_single]
    abel

/-- Exactness in positive degrees: a cycle is a boundary. -/
theorem exists_bd_eq (j : ℕ) (c : (⦋j + 1⦌ ⟶ k) →₀ A) (h : bd j c = 0) :
    ∃ c', bd (j + 1) c' = c := by
  refine ⟨cone (j + 1) c, ?_⟩
  have := bd_cone j c
  rwa [h, map_zero, add_zero] at this

/-- The boundary of a cone in degree zero. -/
theorem bd_cone_zero (c : (⦋0⦌ ⟶ k) →₀ A) :
    bd 0 (cone 0 c) = c - single (SimplexCategory.const ⦋0⦌ k 0) (aug c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' => rw [map_add, map_add, h, h', map_add, single_add]; abel
  | single θ a =>
    simp only [cone, mapDomain.addMonoidHom_apply, mapDomain_single, bd_single, aug,
      liftAddHom_apply_single, AddMonoidHom.id_apply]
    have h1 : SimplexCategory.δ (1 : Fin 2) ≫ SSet.Augmented.StandardSimplex.shift θ =
        SimplexCategory.const ⦋0⦌ k 0 := by
      refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_))
      obtain rfl : l = 0 := Subsingleton.elim (α := Fin 1) l 0
      rfl
    rw [Fin.sum_univ_two, δ_zero_comp_shift, h1]
    simp [sub_eq_add_neg]

/-- Exactness in degree zero: a chain with sum zero is a boundary. -/
theorem exists_bd_eq_of_aug_eq_zero (c : (⦋0⦌ ⟶ k) →₀ A) (h : aug c = 0) :
    ∃ c', bd 0 c' = c := ⟨cone 0 c, by rw [bd_cone_zero, h, single_zero, sub_zero]⟩

/-- The augmentation is surjective. -/
theorem aug_surjective : Function.Surjective (aug (k := k) (A := A)) :=
  fun a => ⟨single (SimplexCategory.const ⦋0⦌ k 0) a, by simp [aug]⟩

end AlgebraicTopology.StandardSimplexChains
