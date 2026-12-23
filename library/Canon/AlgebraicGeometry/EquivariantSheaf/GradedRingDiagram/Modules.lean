/-
Modules on diagrams of graded rings.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.GradedRingDiagram
import Canon.CategoryTheory.Linear.FreeCocompletion

/-!
# Modules on diagrams of graded rings

For a diagram of graded rings of stable affine opens, a module assigns to each open and each
weight a complex vector space, with the action of the homogeneous functions, restrictions
included.  The families of sections of equivariant sheaves are among them.

The opens with weights are the objects of a linear category, in which the homogeneous functions are
the morphisms.  The modules are the linear functors from it to the complex vector spaces.

## Main definitions

* `GradedRingDiagram.Modules`: the category of modules.
* `GradedRingDiagram.sectionFunctor`: the sections of modules and the action of functions.
-/

open CategoryTheory

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P : Type} [Preorder P] {X : GradedRingDiagram P}

namespace Site

/-- The morphisms from `(U, a)` to `(V, b)`: the functions of weight `b - a` on `V` if `V` lies
in `U`, and zero otherwise. -/
def homSubmodule (A B : X.Site) : Submodule ℂ (X.ring B.pos) where
  carrier := {f | f ∈ X.piece B.pos (B.wt - A.wt) ∧ (¬A.pos ≤ B.pos → f = 0)}
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun hn => by rw [h.2 hn, h'.2 hn, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun _ => rfl⟩
  smul_mem' c _ h := ⟨Submodule.smul_mem _ c h.1, fun hn => by rw [h.2 hn, smul_zero]⟩

open scoped Classical in
/-- Restrict the first function and multiply. -/
def compVal (A : X.Site) {B D : X.Site} (f : X.ring B.pos) (g : X.ring D.pos) : X.ring D.pos :=
  if _ : A.pos ≤ D.pos then (if h : B.pos ≤ D.pos then X.res h f else 0) * g else 0

theorem compVal_mem {A B D : X.Site} (f : homSubmodule A B) (g : homSubmodule B D) :
    compVal A f.1 g.1 ∈ homSubmodule A D := by
  unfold compVal
  split_ifs with h h'
  · refine ⟨?_, fun hn => absurd h hn⟩
    rw [show D.wt - A.wt = (B.wt - A.wt) + (D.wt - B.wt) by ring]
    exact mul_mem_piece (res_mem_piece h' f.2.1) g.2.1
  · rw [zero_mul]; exact zero_mem _
  · exact zero_mem _

/-- Composites of morphisms are the restricted products. -/
theorem compVal_eq {A B D : X.Site} {f : X.ring B.pos} (hf : ¬A.pos ≤ B.pos → f = 0)
    (g : X.ring D.pos) (hBD : B.pos ≤ D.pos) : compVal A f g = X.res hBD f * g := by
  unfold compVal
  by_cases hAD : A.pos ≤ D.pos
  · rw [dif_pos hAD, dif_pos hBD]
  · rw [dif_neg hAD, hf fun h => hAD (h.trans hBD), map_zero, zero_mul]

theorem compVal_of_not_le {A B D : X.Site} (f : X.ring B.pos) (g : homSubmodule B D)
    (hBD : ¬B.pos ≤ D.pos) : compVal A f g.1 = 0 := by
  rw [compVal, g.2.2 hBD]
  simp

open scoped Classical in
/-- The category of opens and weights. -/
instance : Category X.Site where
  Hom A B := homSubmodule A B
  id A := ⟨1, by rw [show A.wt - A.wt = (0 : ℤ) from sub_self _]; exact one_mem_piece _,
    fun h => absurd le_rfl h⟩
  comp {A B D} f g := ⟨compVal A f.1 g.1, compVal_mem f g⟩
  id_comp {A B} f := Subtype.ext <| by
    show compVal A (1 : X.ring A.pos) f.1 = f.1
    unfold compVal
    by_cases h : A.pos ≤ B.pos
    · rw [dif_pos h, dif_pos h, map_one, one_mul]
    · rw [dif_neg h, f.2.2 h]
  comp_id {A B} f := Subtype.ext <| by
    show compVal A f.1 (1 : X.ring B.pos) = f.1
    rw [compVal_eq f.2.2 _ le_rfl, X.res_self, mul_one]
  assoc {A B D E} f g h := Subtype.ext <| by
    show compVal A (compVal A f.1 g.1) h.1 = compVal A f.1 (compVal B g.1 h.1)
    by_cases hDE : D.pos ≤ E.pos
    · rw [compVal_eq (compVal_mem f g).2 _ hDE, compVal_eq g.2.2 _ hDE]
      by_cases hBD : B.pos ≤ D.pos
      · rw [compVal_eq f.2.2 _ hBD, compVal_eq f.2.2 _ (hBD.trans hDE), map_mul, X.res_trans,
          mul_assoc]
      · rw [compVal_of_not_le _ g hBD, map_zero, zero_mul, g.2.2 hBD, map_zero, zero_mul]
        simp [compVal]
    · rw [compVal_of_not_le _ h hDE, compVal_of_not_le _ h hDE]
      simp [compVal]

theorem comp_coe {A B D : X.Site} (f : A ⟶ B) (g : B ⟶ D) :
    (f ≫ g).1 = compVal A f.1 g.1 := rfl

instance : Preadditive X.Site where
  homGroup A B := inferInstanceAs (AddCommGroup (homSubmodule A B))
  add_comp A B D f f' g := Subtype.ext <| by
    show compVal A (f.1 + f'.1) g.1 = compVal A f.1 g.1 + compVal A f'.1 g.1
    unfold compVal
    split_ifs <;> simp [add_mul]
  comp_add A B D f g g' := Subtype.ext <| by
    show compVal A f.1 (g.1 + g'.1) = compVal A f.1 g.1 + compVal A f.1 g'.1
    unfold compVal
    split_ifs <;> simp [mul_add]

instance : Linear ℂ X.Site where
  homModule A B := inferInstanceAs (Module ℂ (homSubmodule A B))
  smul_comp A B D r f g := Subtype.ext <| by
    show compVal A (r • f.1) g.1 = r • compVal A f.1 g.1
    unfold compVal
    split_ifs <;> simp
  comp_smul A B D f r g := Subtype.ext <| by
    show compVal A f.1 (r • g.1) = r • compVal A f.1 g.1
    unfold compVal
    split_ifs <;> simp

end Site

variable (X)

/-- The modules on a diagram of graded rings: to each open and each weight a complex vector
space, with the action of the homogeneous functions, restrictions included.

See more: standard textbooks
Convention: all families of graded modules of sections on the opens of a stable cover, with restrictions and no further condition: neither gluing nor quasi-coherence is asked. The coherent ones are IsCoherent; D(X) is the full subcategory isBoundedCoherent of the derived category. -/
abbrev Modules : Type 1 := Linear.RightModule ℂ X.Site

instance : Category.{0} X.Modules :=
  inferInstanceAs (Category (Linear.RightModule ℂ X.Site))

/-- The sections of a module: the vector space of an open and a weight, and the action of a
homogeneous function. -/
def sectionFunctor : X.Site ⥤ X.Modules ⥤ ModuleCat.{0} ℂ := (ObjectProperty.ι _).flip

end AlgebraicGeometry.GradedRingDiagram

end
