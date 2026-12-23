/-
The gradings of a bicategory that negate or forget the degrees of a given one.
-/
import Canon.Bicategory.Graded
import Canon.Lemmas.Bicategory.Graded
import Canon.Lemmas.Bicategory.Hcomp

/-!
# The negated and the forgotten grading of a graded bicategory

A grading `G` of a bicategory gives a second grading `G.neg` of the same bicategory, in which
the 2-morphisms of degree `n` are the 2-morphisms of degree `-n` for `G`; and a grading `G.forget` in which every 2-morphism has degree zero.
-/

namespace CategoryTheory.Bicategory.Grading

universe w v u

open Bicategory

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

/-- The grading with all degrees negated: a 2-morphism has degree `n` for `G.neg` when it has
degree `-n` for `G`. -/
@[instance_reducible]
def neg (G : Grading B) : Grading B where
  toLocallyPreadditive := G.toLocallyPreadditive
  deg f g n := G.deg f g (-n)
  isInternal f g := GradedModule.isInternal_comp_equiv (Equiv.neg ℤ) (G.isInternal f g)
  id_mem f := mem_of_eq neg_zero.symm (G.id_mem f)
  comp_mem hη hθ := mem_of_eq (by ring) (G.comp_mem hη hθ)
  whiskerLeft_mem f _ _ _ _ hη := G.whiskerLeft_mem f hη
  whiskerRight_mem h hη := G.whiskerRight_mem h hη
  associator_hom_mem f g h := mem_of_eq neg_zero.symm (G.associator_hom_mem f g h)
  leftUnitor_hom_mem f := mem_of_eq neg_zero.symm (G.leftUnitor_hom_mem f)
  rightUnitor_hom_mem f := mem_of_eq neg_zero.symm (G.rightUnitor_hom_mem f)

/-- The homogeneous parts of the trivial grading: everything in degree zero, nothing elsewhere. -/
def trivialDeg {a b : B} (f g : a ⟶ b) (n : ℤ) : AddSubgroup (f ⟶ g) :=
  if n = 0 then ⊤ else ⊥

/-- In the trivial grading every 2-morphism has degree zero. -/
theorem mem_trivialDeg_zero {a b : B} {f g : a ⟶ b} (η : f ⟶ g) : η ∈ trivialDeg f g 0 := by
  simp [trivialDeg]

/-- In the trivial grading only zero has a non-zero degree. -/
theorem eq_zero_of_mem_trivialDeg {a b : B} {f g : a ⟶ b} {n : ℤ} {η : f ⟶ g} (hn : n ≠ 0)
    (h : η ∈ trivialDeg f g n) : η = 0 := by
  simpa [trivialDeg, hn] using h

/-- The group of 2-morphisms is the direct sum of the parts of the trivial grading. -/
theorem isInternal_trivialDeg {a b : B} (f g : a ⟶ b) :
    DirectSum.IsInternal (trivialDeg f g) := by
  classical
  have key : ∀ x : DirectSum ℤ fun n => trivialDeg f g n,
      x = DirectSum.of (fun n => trivialDeg f g n) 0 (x 0) := fun x => by
    refine DFinsupp.ext fun n => ?_
    by_cases hn : n = 0
    · subst hn
      exact (DirectSum.of_eq_same (β := fun n => trivialDeg f g n) 0 (x 0)).symm
    · rw [DirectSum.of_eq_of_ne _ _ _ hn]
      exact Subtype.ext (eq_zero_of_mem_trivialDeg hn (x n).2)
  refine ⟨fun x y hxy => ?_, fun η => ⟨DirectSum.of _ 0 ⟨η, mem_trivialDeg_zero η⟩, ?_⟩⟩
  · rw [key x, key y, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of] at hxy
    rw [key x, key y, Subtype.ext hxy]
  · exact DirectSum.coeAddMonoidHom_of _ _ _

/-- The grading of a locally preadditive bicategory in which every 2-morphism has degree zero:
it takes the place of a grading `G` whose degrees are forgotten. -/
@[instance_reducible]
def forget (G : Grading B) : Grading B where
  toLocallyPreadditive := G.toLocallyPreadditive
  deg f g n := trivialDeg f g n
  isInternal f g := isInternal_trivialDeg f g
  id_mem f := mem_trivialDeg_zero _
  comp_mem {a b f g h m n η θ} hη hθ := by
    by_cases hm : m = 0
    · subst hm
      by_cases hn : n = 0
      · subst hn
        rw [add_zero]
        exact mem_trivialDeg_zero _
      · rw [eq_zero_of_mem_trivialDeg hn hθ, Limits.comp_zero]
        exact zero_mem _
    · rw [eq_zero_of_mem_trivialDeg hm hη, Limits.zero_comp]
      exact zero_mem _
  whiskerLeft_mem {a b c} f {g h n η} hη := by
    by_cases hn : n = 0
    · subst hn
      exact mem_trivialDeg_zero _
    · let _ := G.toLocallyPreadditive
      rw [eq_zero_of_mem_trivialDeg hn hη, CategoryTheory.Bicategory.whiskerLeft_zero]
      exact zero_mem _
  whiskerRight_mem {a b c f g n η} h hη := by
    by_cases hn : n = 0
    · subst hn
      exact mem_trivialDeg_zero _
    · let _ := G.toLocallyPreadditive
      rw [eq_zero_of_mem_trivialDeg hn hη, CategoryTheory.Bicategory.zero_whiskerRight]
      exact zero_mem _
  associator_hom_mem f g h := mem_trivialDeg_zero _
  leftUnitor_hom_mem f := mem_trivialDeg_zero _
  rightUnitor_hom_mem f := mem_trivialDeg_zero _

/-- The parts of the trivial grading are closed under scalars. -/
theorem smul_mem_forget {k : Type*} [Semiring k] [∀ a b : B, Linear k (a ⟶ b)] (G : Grading B)
    {a b : B} {f g : a ⟶ b} {n : ℤ} (r : k) {η : f ⟶ g} (hη : η ∈ G.forget.deg f g n) :
    r • η ∈ G.forget.deg f g n := by
  by_cases hn : n = 0
  · subst hn
    exact mem_trivialDeg_zero _
  · rw [eq_zero_of_mem_trivialDeg hn hη, smul_zero]
    exact zero_mem _

end CategoryTheory.Bicategory.Grading
