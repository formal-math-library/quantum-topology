/-
Differential graded categories from the morphisms of each degree.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.DGOperations
import Canon.Lemmas.ChainFactorization.Rectification.Operators

/-!
# Differential graded categories from the morphisms of each degree

Let the morphisms of each degree be given as submodules of larger modules, with a differential and
an associative product that satisfy the Leibniz rule.  Their finite sums are the morphisms of a
differential graded category.

* `ChainFactorization.Pieces`: such data.
* `ChainFactorization.Pieces.category`: the category.
-/

universe w u

open CategoryTheory GradedLinearQuiver Quiver ComplementaryLemmas.DGOperations

namespace ChainFactorization

noncomputable section

theorem isInternal_comap_iSup {K E : Type*} [CommRing K] [AddCommGroup E] [Module K E]
    {C : ℤ → Submodule K E} (hC : iSupIndep C) :
    DirectSum.IsInternal fun n => (C n).comap (⨆ n, C n).subtype := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨fun n => ?_, ?_⟩
  · refine Submodule.disjoint_def.2 fun x hx hx' => Subtype.ext ?_
    refine Submodule.disjoint_def.1 (hC n) x hx ?_
    exact (iSup₂_le fun j hj => Submodule.comap_mono (le_iSup₂ (f := fun j _ => C j) j hj) :
      _ ≤ (⨆ (j) (_ : j ≠ n), C j).comap (⨆ n, C n).subtype) hx'
  · refine Submodule.map_injective_of_injective (⨆ n, C n).subtype_injective ?_
    rw [Submodule.map_iSup, Submodule.map_top, Submodule.range_subtype]
    exact iSup_congr fun n => by rw [Submodule.map_comap_subtype, inf_of_le_right (le_iSup C n)]

/-- The morphisms of each degree of a differential graded category, as submodules of larger modules,
with the differential and the product. -/
structure Pieces (K : Type w) [CommRing K] where
  /-- The objects. -/
  Obj : Type u
  /-- The modules that contain the morphisms of each degree. -/
  E : Obj → Obj → Type u
  [addCommGroup : ∀ X Y, AddCommGroup (E X Y)]
  [module : ∀ X Y, Module K (E X Y)]
  /-- The morphisms of each degree. -/
  C : ∀ X Y, ℤ → Submodule K (E X Y)
  indep : ∀ X Y, iSupIndep (C X Y)
  /-- The differential. -/
  d : ∀ {X Y n}, C X Y n →ₗ[K] C X Y (n + 1)
  /-- The product. -/
  prod : ∀ {X Y Z n m}, C X Y n →ₗ[K] C Y Z m →ₗ[K] C X Z (n + m)
  d_d : ∀ {X Y n} (x : C X Y n), (d (d x) : E X Y) = 0
  d_prod : ∀ {X Y Z n m} (x : C X Y n) (y : C Y Z m),
    (d (prod x y) : E X Z) = prod x (d y) + (m.negOnePow : ℤ) • (prod (d x) y : E X Z)
  prod_prod : ∀ {X Y Z W n m l} (x : C X Y n) (y : C Y Z m) (z : C Z W l),
    (prod (prod x y) z : E X W) = prod x (prod y z)

namespace Pieces

variable {K : Type w} [CommRing K] (D : Pieces.{w, u} K) {X Y Z W : D.Obj} {n m l : ℤ}

instance : AddCommGroup (D.E X Y) := D.addCommGroup X Y

instance : Module K (D.E X Y) := D.module X Y

/-- The morphisms are the finite sums of homogeneous ones. -/
abbrev quiver : GradedLinearQuiver.{w, u} K where
  Obj := D.Obj
  Hom X Y := ↥(⨆ n, D.C X Y n)
  homDeg X Y n := (D.C X Y n).comap (⨆ n, D.C X Y n).subtype
  isInternal X Y := isInternal_comap_iSup (D.indep X Y)

/-- A homogeneous morphism. -/
def of (n : ℤ) : D.C X Y n →ₗ[K] D.quiver.Hom X Y := Submodule.inclusion (le_iSup (D.C X Y) n)

theorem of_mem (x : D.C X Y n) : D.of n x ∈ D.quiver.homDeg X Y n := x.2

theorem exists_of {f : D.quiver.Hom X Y} (hf : f ∈ D.quiver.homDeg X Y n) : ∃ x, D.of n x = f :=
  ⟨⟨f.1, hf⟩, rfl⟩

/-- The element that a homogeneous morphism is. -/
def piece (n : ℤ) : D.quiver.homDeg X Y n →ₗ[K] D.C X Y n :=
  LinearMap.restrict (⨆ n, D.C X Y n).subtype fun _ h => h

/-- The differential, up to sign. -/
def delta (X Y : D.Obj) : D.quiver.Hom X Y →ₗ[K] D.quiver.Hom X Y :=
  homLift fun n => -(D.of (n + 1) ∘ₗ D.d ∘ₗ D.piece n)

theorem delta_of (x : D.C X Y n) : D.delta X Y (D.of n x) = -D.of (n + 1) (D.d x) :=
  homLift_apply _ (⟨_, D.of_mem x⟩ : D.quiver.homDeg X Y n)

/-- The product with a homogeneous morphism, up to signs. -/
def mulLeft (n : ℤ) : D.C X Y n →ₗ[K] D.quiver.Hom Y Z →ₗ[K] D.quiver.Hom X Z :=
  (homLift fun m => (((n + n * m).negOnePow : ℤ) •
    (D.prod.compl₂ (D.piece m)).compr₂ (D.of (n + m))).flip).flip

/-- The product, up to signs. -/
def mul (X Y Z : D.Obj) : D.quiver.Hom X Y →ₗ[K] D.quiver.Hom Y Z →ₗ[K] D.quiver.Hom X Z :=
  homLift fun n => D.mulLeft n ∘ₗ D.piece n

theorem mul_of (x : D.C X Y n) (y : D.C Y Z m) : D.mul X Y Z (D.of n x) (D.of m y) =
    ((n + n * m).negOnePow : ℤ) • D.of (n + m) (D.prod x y) :=
  (LinearMap.congr_fun (homLift_apply (fun n => D.mulLeft n ∘ₗ D.piece n)
    (⟨_, D.of_mem x⟩ : D.quiver.homDeg X Y n)) (D.of m y)).trans
      (LinearMap.congr_fun (homLift_apply _ (⟨_, D.of_mem y⟩ : D.quiver.homDeg Y Z m)) x)

theorem isDG : IsDG (Q := D.quiver) D.delta D.mul := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro X Y n f hf
    obtain ⟨x, rfl⟩ := D.exists_of hf
    rw [delta_of]
    exact neg_mem (D.of_mem _)
  · intro X Y Z n m f g hf hg
    obtain ⟨x, rfl⟩ := D.exists_of hf
    obtain ⟨y, rfl⟩ := D.exists_of hg
    rw [mul_of]
    exact zsmul_mem (D.of_mem _) _
  · intro X Y n f hf
    obtain ⟨x, rfl⟩ := D.exists_of hf
    rw [delta_of, map_neg, delta_of, neg_neg]
    exact Subtype.ext (D.d_d x)
  · intro X Y Z n m f g hf hg
    obtain ⟨x, rfl⟩ := D.exists_of hf
    obtain ⟨y, rfl⟩ := D.exists_of hg
    rw [mul_of, delta_of, delta_of, map_zsmul, delta_of, map_neg, map_neg, LinearMap.neg_apply,
      mul_of, mul_of]
    refine Subtype.ext ?_
    change ((n + n * m).negOnePow : ℤ) • -(D.d (D.prod x y) : D.E X Z) +
      -((((n + 1) + (n + 1) * m).negOnePow : ℤ) • (D.prod (D.d x) y : D.E X Z)) =
        (n.negOnePow : ℤ) • -(((n + n * (m + 1)).negOnePow : ℤ) • (D.prod x (D.d y) : D.E X Z))
    rw [D.d_prod, smul_neg, smul_neg, smul_add, negOnePow_smul_smul, negOnePow_smul_smul,
      show n + 1 + (n + 1) * m = n + n * m + m + 1 by ring, negOnePow_succ,
      negOnePow_eq_of_even (i := n + (n + n * (m + 1))) (j := n + n * m) ⟨n, by ring⟩, neg_smul]
    abel
  · intro X Y Z W n m l f g h hf hg hh
    obtain ⟨x, rfl⟩ := D.exists_of hf
    obtain ⟨y, rfl⟩ := D.exists_of hg
    obtain ⟨z, rfl⟩ := D.exists_of hh
    rw [mul_of, mul_of, map_zsmul, map_zsmul, LinearMap.smul_apply, mul_of, mul_of]
    refine Subtype.ext ?_
    change ((n + n * m).negOnePow : ℤ) • ((n + m + (n + m) * l).negOnePow : ℤ) •
      (D.prod (D.prod x y) z : D.E X W) = (n.negOnePow : ℤ) • ((m + m * l).negOnePow : ℤ) •
        ((n + n * (m + l)).negOnePow : ℤ) • (D.prod x (D.prod y z) : D.E X W)
    rw [D.prod_prod, negOnePow_smul_smul, negOnePow_smul_smul, negOnePow_smul_smul]
    exact congrArg (· • _) (negOnePow_eq_of_even ⟨0, by ring⟩)

/-- **The differential graded category.** -/
def category : AInfinityCategory D.quiver := D.isDG.toAInfinityCategory

theorem category_isDG : D.category.IsDG := operation_of_three_le

end Pieces

end

end ChainFactorization
