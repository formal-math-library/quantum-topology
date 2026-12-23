/-
The additive completion of a graded bicategory is graded.
-/
import Canon.Bicategory.Graded
import Canon.CategoryTheory.Bicategory.Linear.Completion
import Canon.Lemmas.Bicategory.Graded
import Canon.Lemmas.Bicategory.Translation
import Canon.Lemmas.GradedModule.InternalPi

/-!
# The grading of the additive completion of a graded bicategory

Let `B` be a locally preadditive bicategory.  Whiskering in `B` is additive, so that `B` has
the additive completion `LocalMatObj B`: the bicategory with the objects of `B`, with the
finite formal direct sums of 1-morphisms of `B` as 1-morphisms and the matrices of 2-morphisms
of `B` as 2-morphisms.  It is locally preadditive.

A grading of `B` gives a grading of the additive completion (`LocalMat.grading`): a matrix of
2-morphisms has degree `n` when each of its entries has degree `n` in `B`.

The translation closure `Translated B` is locally preadditive as well, so that it has an additive
completion: the formal direct sums of the shifted 1-morphisms `f{t}`.
-/

namespace CategoryTheory.Bicategory

universe w v u

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- In a locally preadditive bicategory whiskering on either side is additive. -/
instance LocallyPreadditive.whiskeringAdditive [LocallyPreadditive B] : WhiskeringAdditive B where
  whiskerLeft_add := LocallyPreadditive.whiskerLeft_add
  add_whiskerRight := LocallyPreadditive.add_whiskerRight

/-- The translation closure of a locally preadditive bicategory is locally preadditive. -/
instance Translated.locallyPreadditive [LocallyPreadditive B] :
    LocallyPreadditive (Translated B) where
  whiskerLeft_add f g h η θ :=
    LocallyPreadditive.whiskerLeft_add f.1 (g := g.1) (h := h.1) η θ
  add_whiskerRight {_ _ _ f g} η θ h :=
    LocallyPreadditive.add_whiskerRight (f := f.1) (g := g.1) η θ h.1

namespace LocalMat

section Additive

variable [WhiskeringAdditive B] {a b c : B}

/-- Horizontal composition of 2-morphisms is additive in the second variable. -/
theorem hcomp₂_add {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f') (θ θ' : g ⟶ g') :
    hcomp₂ η (θ + θ') = hcomp₂ η θ + hcomp₂ η θ' := by
  simp only [hcomp₂, WhiskeringAdditive.whiskerLeft_add, Preadditive.comp_add]

/-- Horizontal composition of 2-morphisms is additive in the first variable. -/
theorem add_hcomp₂ {f f' : a ⟶ b} {g g' : b ⟶ c} (η η' : f ⟶ f') (θ : g ⟶ g') :
    hcomp₂ (η + η') θ = hcomp₂ η θ + hcomp₂ η' θ := by
  simp only [hcomp₂, WhiskeringAdditive.add_whiskerRight, Preadditive.add_comp]

/-- The additive completion of a bicategory with additive whiskering is locally preadditive:
whiskering a sum of matrices of 2-morphisms is done entry by entry. -/
instance locallyPreadditive : LocallyPreadditive (LocalMatObj B) where
  whiskerLeft_add F _ _ ψ ψ' := by
    show whiskerLeftMat F (ψ + ψ') = whiskerLeftMat F ψ + whiskerLeftMat F ψ'
    funext x y
    exact hcomp₂_add _ (ψ x.2 y.2) (ψ' x.2 y.2)
  add_whiskerRight φ φ' K := by
    show whiskerRightMat (φ + φ') K = whiskerRightMat φ K + whiskerRightMat φ' K
    funext x y
    exact add_hcomp₂ (φ x.1 y.1) (φ' x.1 y.1) _

end Additive

section Graded

variable [G : Grading B] {a b c : B}

/-- The horizontal composite of 2-morphisms of degrees `m` and `n` has degree `m + n`. -/
theorem hcomp₂_mem {f f' : a ⟶ b} {g g' : b ⟶ c} {m n : ℤ} {η : f ⟶ f'} {θ : g ⟶ g'}
    (hη : η ∈ G.deg f f' m) (hθ : θ ∈ G.deg g g' n) :
    hcomp₂ η θ ∈ G.deg (f ≫ g) (f' ≫ g') (m + n) :=
  Grading.comp_mem (Grading.whiskerRight_mem g hη) (Grading.whiskerLeft_mem f' hθ)

/-- The entries of the identity matrix of a formal direct sum have degree zero. -/
theorem id_apply_mem (M : Mat_ (a ⟶ b)) (i j : M.ι) :
    (𝟙 M : Mat_.Hom M M) i j ∈ G.deg (M.X i) (M.X j) 0 := by
  classical
  by_cases h : i = j
  · subst h
    rw [Mat_.id_apply_self]
    exact Grading.id_mem _
  · rw [Mat_.id_apply_of_ne _ _ _ h]
    exact zero_mem _

/-- The matrices of 2-morphisms between two formal direct sums of 1-morphisms all of whose
entries are homogeneous of degree `n`. -/
def degMat (M N : Mat_ (a ⟶ b)) (n : ℤ) : AddSubgroup (M ⟶ N) where
  carrier := {f | ∀ i j, f i j ∈ G.deg (M.X i) (N.X j) n}
  zero_mem' _ _ := zero_mem _
  add_mem' hf hg i j := add_mem (hf i j) (hg i j)
  neg_mem' hf i j := neg_mem (hf i j)

/-- The group of matrices of 2-morphisms between two formal direct sums is the direct sum of
the subgroups of the matrices with entries of degree `n`. -/
theorem isInternal_degMat (M N : Mat_ (a ⟶ b)) : DirectSum.IsInternal (degMat M N) := by
  have h := GradedModule.isInternal_pi (κ := M.ι) (G := fun i => ∀ j, M.X i ⟶ N.X j)
    (ℳ := fun i n => AddSubgroup.pi Set.univ fun j => G.deg (M.X i) (N.X j) n)
    fun i => GradedModule.isInternal_pi fun j => G.isInternal (M.X i) (N.X j)
  refine GradedModule.isInternal_of_coe_eq (fun n => Set.ext fun f => ?_) h
  exact ⟨fun hf i j => hf i (Set.mem_univ i) j (Set.mem_univ j), fun hf i _ j _ => hf i j⟩

/-- The grading of the additive completion of a graded bicategory: a matrix of 2-morphisms
between two formal direct sums of 1-morphisms has degree `n` when each of its entries has
degree `n`. -/
@[instance_reducible]
def grading : Grading (LocalMatObj B) where
  deg M N n := degMat M N n
  isInternal M N := isInternal_degMat M N
  id_mem M := fun i j => id_apply_mem M i j
  comp_mem hf hg := fun i k => by
    rw [Mat_.comp_apply]
    exact sum_mem fun j _ => Grading.comp_mem (hf i j) (hg j k)
  whiskerLeft_mem F _ _ n _ hψ := fun x y =>
    Grading.mem_of_eq (zero_add n) (hcomp₂_mem (id_apply_mem F x.1 y.1) (hψ x.2 y.2))
  whiskerRight_mem {_ _ _ _ _ n _} K hφ := fun x y =>
    Grading.mem_of_eq (add_zero n) (hcomp₂_mem (hφ x.1 y.1) (id_apply_mem K x.2 y.2))
  associator_hom_mem F K H := fun x y =>
    Grading.mem_of_eq (show (0 : ℤ) + 0 + 0 + 0 = 0 by norm_num)
      (Grading.comp_mem (hcomp₂_mem (hcomp₂_mem (id_apply_mem F x.1.1 y.1)
        (id_apply_mem K x.1.2 y.2.1)) (id_apply_mem H x.2 y.2.2))
        (Grading.associator_hom_mem _ _ _))
  leftUnitor_hom_mem K := fun x y =>
    Grading.mem_of_eq (zero_add 0)
      (Grading.comp_mem (Grading.leftUnitor_hom_mem _) (id_apply_mem K x.2 y))
  rightUnitor_hom_mem F := fun x y =>
    Grading.mem_of_eq (zero_add 0)
      (Grading.comp_mem (Grading.rightUnitor_hom_mem _) (id_apply_mem F x.1 y))

/-- A matrix of 2-morphisms has degree `n` in the additive completion exactly when each of its
entries has degree `n`. -/
theorem mem_grading_deg_iff {a b : LocalMatObj B} {M N : a ⟶ b} {n : ℤ} (f : M ⟶ N) :
    f ∈ (grading (B := B)).deg M N n ↔ ∀ i j, f i j ∈ G.deg (M.X i) (N.X j) n :=
  Iff.rfl

end Graded

end LocalMat

end CategoryTheory.Bicategory
