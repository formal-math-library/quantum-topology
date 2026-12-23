/-
The grading of the bimodules over an algebra of degree one of a graded monoidal category.
-/
import Canon.Lemmas.Bimod.Basic
import Canon.Lemmas.Bimod.MonoidalLinear
import Mathlib.CategoryTheory.Idempotents.Basic
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.GradingEpi

/-!
# The grading of bimodules over an algebra of degree one

Let `γ` be a grading of a monoidal preadditive category `C` by a group `G` and `B` an algebra
of `C` whose underlying object is homogeneous of degree `1`. The projections of `C` onto the
parts of degree `a` commute with the actions of `B`, so they are maps of bimodules, and the
`B`-`B`-bimodules are graded by `G`: a bimodule is homogeneous of degree `g` when its
underlying object is.

* `TensorCat.Grading.proj_tensor_of_mem_one_left`, `…_right`: tensoring with an object of
  degree `1` commutes with the projections;
* `TensorCat.Grading.bimodProj`: the projection of a bimodule onto its part of degree `a`;
* `TensorCat.Grading.exists_decomposition_bimod`: a bimodule is the direct sum of the images of
  these projections, when the idempotents of bimodules split;
* `TensorCat.BimodCatB.grading`: the grading of the bimodules;
* `TensorCat.BimodCatB.exists_grading`: its existence, with its components.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

attribute [local instance] Bimod.homZero Bimod.homAdd Bimod.homNeg Bimod.homSub Bimod.homNSMul
  Bimod.homZSMul Bimod.bimodAddCommGroup Bimod.bimodPreadditive Bimod.homSMul Bimod.bimodLinear

namespace TensorCat

namespace Grading

variable {G : Type w} [Group G] [DecidableEq G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] [MonoidalPreadditive C] (γ : Grading G C)

/-- Tensoring on the left with an object of degree `1` commutes with the projections onto the
parts of degree `g`. -/
theorem proj_tensor_of_mem_one_left {A : C} (hA : γ.component 1 A) (g : G) (X : C) :
    γ.proj g (A ⊗ X) = A ◁ γ.proj g X := by
  have key : ∀ b : G, A ◁ γ.proj b X ≫ γ.proj g (A ⊗ X) =
      if b = g then A ◁ γ.proj b X else 0 := by
    intro b
    have h := tensorHom_proj_comp_proj γ 1 b g A X
    rwa [proj_of_mem γ hA, if_pos rfl, one_mul, id_tensorHom] at h
  calc γ.proj g (A ⊗ X) = (A ◁ ∑ b ∈ γ.degrees X, γ.proj b X) ≫ γ.proj g (A ⊗ X) := by
        rw [sum_degrees_proj, MonoidalCategory.whiskerLeft_id, Category.id_comp]
    _ = ∑ b ∈ γ.degrees X, if b = g then A ◁ γ.proj b X else 0 := by
        rw [whiskerLeft_sum, Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun b _ => key b
    _ = A ◁ γ.proj g X := by
        rw [Finset.sum_ite_eq' (γ.degrees X) g fun b => A ◁ γ.proj b X]
        split_ifs with hg
        · rfl
        · rw [proj_eq_zero_of_notMem_degrees γ hg, MonoidalPreadditive.whiskerLeft_zero]

/-- Tensoring on the right with an object of degree `1` commutes with the projections onto the
parts of degree `g`. -/
theorem proj_tensor_of_mem_one_right {A : C} (hA : γ.component 1 A) (g : G) (X : C) :
    γ.proj g (X ⊗ A) = γ.proj g X ▷ A := by
  have key : ∀ b : G, γ.proj b X ▷ A ≫ γ.proj g (X ⊗ A) =
      if b = g then γ.proj b X ▷ A else 0 := by
    intro b
    have h := tensorHom_proj_comp_proj γ b 1 g X A
    rwa [proj_of_mem γ hA, if_pos rfl, mul_one, tensorHom_id] at h
  calc γ.proj g (X ⊗ A) = ((∑ b ∈ γ.degrees X, γ.proj b X) ▷ A) ≫ γ.proj g (X ⊗ A) := by
        rw [sum_degrees_proj, MonoidalCategory.id_whiskerRight, Category.id_comp]
    _ = ∑ b ∈ γ.degrees X, if b = g then γ.proj b X ▷ A else 0 := by
        rw [sum_whiskerRight, Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun b _ => key b
    _ = γ.proj g X ▷ A := by
        rw [Finset.sum_ite_eq' (γ.degrees X) g fun b => γ.proj b X ▷ A]
        split_ifs with hg
        · rfl
        · rw [proj_eq_zero_of_notMem_degrees γ hg, MonoidalPreadditive.zero_whiskerRight]

variable {A B : Mon C}

/-- The projection of a bimodule over algebras of degree `1` onto its part of degree `a`: the
projection of the underlying object, which commutes with the two actions. -/
noncomputable def bimodProj (hA : γ.component 1 A.X) (hB : γ.component 1 B.X) (a : G)
    (M : Bimod A B) : M ⟶ M where
  hom := γ.proj a M.X
  left_act_hom := by rw [← proj_naturality, proj_tensor_of_mem_one_left γ hA]
  right_act_hom := by rw [← proj_naturality, proj_tensor_of_mem_one_right γ hB]

@[simp]
theorem bimodProj_hom (hA : γ.component 1 A.X) (hB : γ.component 1 B.X) (a : G)
    (M : Bimod A B) : (γ.bimodProj hA hB a M).hom = γ.proj a M.X := rfl

/-- The projections of a bimodule onto its parts of different degrees are orthogonal
idempotents. -/
theorem bimodProj_comp_bimodProj (hA : γ.component 1 A.X) (hB : γ.component 1 B.X) (a b : G)
    (M : Bimod A B) : γ.bimodProj hA hB a M ≫ γ.bimodProj hA hB b M =
      if a = b then γ.bimodProj hA hB a M else 0 := by
  refine Bimod.hom_ext _ _ ?_
  rw [Bimod.comp_hom', bimodProj_hom, bimodProj_hom, proj_comp_proj]
  split_ifs <;> rfl

/-- The projections of a bimodule onto its parts in the degrees of its underlying object add
up to the identity. -/
theorem sum_degrees_bimodProj (hA : γ.component 1 A.X) (hB : γ.component 1 B.X)
    (M : Bimod A B) : ∑ a ∈ γ.degrees M.X, γ.bimodProj hA hB a M = 𝟙 M := by
  refine Bimod.hom_ext _ _ ?_
  have h := (Bimod.forget (A := A) (B := B)).map_sum (fun a => γ.bimodProj hA hB a M)
    (γ.degrees M.X)
  exact h.trans (sum_degrees_proj γ M.X)

end Grading

section BimodCatB

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [MonoidalPreadditive C] {G : Type w} [Group G]

/-- Every bimodule over an algebra of degree `1` of a graded category, in which the idempotents
of bimodules split, is a direct sum of finitely many bimodules whose underlying objects are
homogeneous: the images of its projections onto the parts of the degrees of its underlying
object. -/
theorem Grading.exists_decomposition_bimod (γ : Grading G C) (B : Mon C) (hB : γ.component 1 B.X)
    [IsIdempotentComplete (Bimod B B)] (M : Bimod B B) :
    ∃ (n : ℕ) (g : Fin n → G) (Y : Fin n → Bimod B B) (b : Bicone Y),
      (∀ i, γ.component (g i) (Y i).X) ∧ Nonempty b.IsBilimit ∧ Nonempty (M ≅ b.pt) := by
  classical
  have hsplit : ∀ a : G, ∃ (Z : Bimod B B) (i : Z ⟶ M) (p : M ⟶ Z),
      i ≫ p = 𝟙 Z ∧ p ≫ i = γ.bimodProj hB hB a M := fun a =>
    IsIdempotentComplete.idempotents_split M (γ.bimodProj hB hB a M)
      (by rw [Grading.bimodProj_comp_bimodProj, if_pos rfl])
  choose Z i p hip hpi using hsplit
  have hi : ∀ a, i a ≫ γ.bimodProj hB hB a M = i a := fun a => by
    rw [← hpi, ← Category.assoc, hip, Category.id_comp]
  have hp : ∀ a, γ.bimodProj hB hB a M ≫ p a = p a := fun a => by
    rw [← hpi, Category.assoc, hip, Category.comp_id]
  let σ : Fin (γ.degrees M.X).card ≃ γ.degrees M.X := (γ.degrees M.X).equivFin.symm
  refine ⟨_, fun j => (σ j : G), fun j => Z (σ j),
    { pt := M, π := fun j => p (σ j), ι := fun j => i (σ j), ι_π := ?_ }, fun j => ?_,
    ⟨isBilimitOfTotal _ ?_⟩, ⟨Iso.refl M⟩⟩
  · intro j j'
    split_ifs with h
    · subst h
      rw [eqToHom_refl]
      exact hip _
    · have hne : (σ j : G) ≠ σ j' := fun h' => h (σ.injective (Subtype.ext h'))
      rw [← hi (σ j), ← hp (σ j'), Category.assoc,
        ← Category.assoc (γ.bimodProj hB hB (σ j) M), Grading.bimodProj_comp_bimodProj,
        if_neg hne, zero_comp, comp_zero]
  · exact γ.of_splitting_proj (i (σ j)).hom (p (σ j)).hom
      (by rw [← Bimod.comp_hom', hip, Bimod.id_hom']) (by rw [← Bimod.comp_hom', hpi]; rfl)
  · show ∑ j, p (σ j) ≫ i (σ j) = 𝟙 M
    simp only [hpi]
    rw [Equiv.sum_comp σ fun s : γ.degrees M.X => γ.bimodProj hB hB (s : G) M,
      Finset.sum_coe_sort (γ.degrees M.X) fun a => γ.bimodProj hB hB a M]
    exact Grading.sum_degrees_bimodProj γ hB hB M

/-- The underlying object of the point of a bilimit bicone of bimodules whose underlying
objects are homogeneous of degree `g` is homogeneous of degree `g`: the forgetful functor is
additive. -/
theorem Grading.biproduct_mem_bimod (γ : Grading G C) {A B : Mon C} (g : G) {n : ℕ}
    {Y : Fin n → Bimod A B} (b : Bicone Y) (hb : b.IsBilimit)
    (hY : ∀ i, γ.component g (Y i).X) : γ.component g b.pt.X := by
  let F : Bimod A B ⥤ C := _root_.Bimod.forget (A := A) (B := B)
  have hb' : (F.mapBicone b).IsBilimit := isBilimitOfTotal _ (by
    have h := congrArg F.map (IsBilimit.total hb)
    rwa [F.map_sum, F.map_id] at h)
  exact γ.biproduct_mem g _ hb' hY

variable [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]

/-- The grading of the bimodules over an algebra of degree `1` of a graded category, when the
idempotents of bimodules split: a bimodule is homogeneous of degree `g` when its underlying
object is. The tensor product over the algebra of two homogeneous bimodules is a quotient of
the tensor product of their underlying objects, the unit bimodule is the algebra, and a
bimodule is the direct sum of the images of its projections onto the parts of the degrees of
its underlying object. -/
noncomputable def BimodCatB.grading (γ : Grading G C) (B : Mon C) (hB : γ.component 1 B.X)
    [IsIdempotentComplete (BimodCatB B)] : Grading G (BimodCatB B) :=
  haveI : MonoidalPreadditive (BimodCatB B) := BimodCatB.monoidalPreadditiveB B
  Grading.ofTensorAdditive
    (component := fun g => fun M => γ.component g M.X)
    (tensor_mem := fun {g h M N} hM hN => by
      show γ.component (g * h)
        (coequalizer (M.actRight ▷ N.X) ((α_ M.X B.X N.X).hom ≫ M.X ◁ N.actLeft))
      exact γ.of_epi (coequalizer.π _ _) (γ.tensor_mem hM hN))
    (eq_zero_of_ne := fun {g h} hgh {M N} hM hN f =>
      _root_.Bimod.hom_ext _ _ (γ.eq_zero_of_ne hgh hM hN f.hom))
    (exists_decomposition := fun M => by
      have : IsIdempotentComplete (Bimod B B) := ‹IsIdempotentComplete (BimodCatB B)›
      exact γ.exists_decomposition_bimod B hB M)
    (biproduct_mem := fun g {n Y} b hb hY => γ.biproduct_mem_bimod g b hb hY)

/-- A bimodule is homogeneous of degree `g` for the grading of the bimodules exactly when its
underlying object is homogeneous of degree `g`. -/
theorem BimodCatB.grading_component (γ : Grading G C) (B : Mon C) (hB : γ.component 1 B.X)
    [IsIdempotentComplete (BimodCatB B)] (g : G) (M : BimodCatB B) :
    (BimodCatB.grading γ B hB).component g M ↔ γ.component g M.X :=
  Iff.rfl

/-- Let `γ` be a grading of a monoidal preadditive category `C` by a group `G` and `B` an
algebra of `C` of degree `1` whose bimodules have split idempotents. The `B`-`B`-bimodules are
graded by `G`: a bimodule is homogeneous of degree `g` when its underlying object is. -/
theorem BimodCatB.exists_grading (γ : Grading G C) (B : Mon C) (hB : γ.component 1 B.X)
    [IsIdempotentComplete (BimodCatB B)] :
    ∃ γ' : Grading G (BimodCatB B), ∀ (g : G) (M : BimodCatB B),
      γ'.component g M ↔ γ.component g M.X :=
  ⟨BimodCatB.grading γ B hB, BimodCatB.grading_component γ B hB⟩

end BimodCatB

end TensorCat
