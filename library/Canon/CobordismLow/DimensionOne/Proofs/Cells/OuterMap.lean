import Canon.CobordismLow.DimensionOne.Proofs.Cells.Components
import Canon.CobordismLow.DimensionOne.Proofs.Cells.IndexHom
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.OuterShape

/-!
# Maps of outer cells to the lists

An outer cell maps to the families by a family `P` over `n + 2` levels, for the elements meeting
the apex, and one with a strand and a child over `n + 1` levels, whose fold is the face of `P`
opposite to the apex.

## Main definitions

* `CobordismLow.DimensionOne.Cells.outerFamily`: the value at an element of the outer cell.
* `CobordismLow.DimensionOne.Cells.outerMap`: the map of diagrams.
-/

open CategoryTheory Simplicial Opposite HigherCat

namespace CobordismLow.DimensionOne.Cells

open Lists

variable {n : ℕ} {d d' : Index}

/-- The labels of the fold of two labels. -/
abbrev foldLabels : Fin 2 → Option (Fin 1) :=
  fun _ ↦ some 0

/-- An element of the outer cell, as a map of indices: at the apex its two labels agree. -/
def IsOuterHom (u : Index.mk 2 (n + 1) ⟶ d) : Prop :=
  ∀ x, homLevels u x = Fin.last (n + 1) → homLabels u 0 = homLabels u 1

/-- The elements of the outer cell form a functor. -/
theorem IsOuterHom.comp {u : Index.mk 2 (n + 1) ⟶ d} (h : IsOuterHom u) (a : d ⟶ d') :
    IsOuterHom (u ≫ a) := fun x hx ↦ by
  simp only [homLabels_comp, h _ hx]

/-- The elements of the outer cell. -/
def outerElements (n : ℕ) : Index ⥤ Type where
  obj d := {u : Index.mk 2 (n + 1) ⟶ d // IsOuterHom u}
  map a := ↾fun u ↦ ⟨u.1 ≫ a, u.2.comp a⟩
  map_id _ := ConcreteCategory.hom_ext _ _ fun u ↦ Subtype.ext (Category.comp_id u.1)
  map_comp a b := ConcreteCategory.hom_ext _ _ fun u ↦
    Subtype.ext (Category.assoc u.1 a b).symm

open scoped Classical in
/-- The value of a map of the outer cell at an element. -/
noncomputable def outerFamily (P : Family 1 (n + 1)) (U : Family 2 n)
    (u : Index.mk 2 (n + 1) ⟶ d) : Family d.1 ((d.2.unop 0).len) :=
  if h : ∃ x, homLevels u x = Fin.last (n + 1) then P.pull (fun _ ↦ homLabels u 0) (homLevels u)
  else U.pull (homLabels u) (exists_comp_faceMap (homLevels u) fun x hx ↦ h ⟨x, hx⟩).choose

variable {P : Family 1 (n + 1)} {U : Family 2 n} {u : Index.mk 2 (n + 1) ⟶ d}

/-- At the apex the value is the image of the first family. -/
theorem outerFamily_of_meets (h : ∃ x, homLevels u x = Fin.last (n + 1)) :
    outerFamily P U u = P.pull (fun _ ↦ homLabels u 0) (homLevels u) :=
  dif_pos h

/-- Away from the apex the value is the image of the second family. -/
theorem outerFamily_of_eq {θ : Fin ((d.2.unop 0).len + 1) →o Fin (n + 1)}
    (h : homLevels u = (Lists.faceMap (Fin.last (n + 1))).comp θ) :
    outerFamily P U u = U.pull (homLabels u) θ := by
  have hne : ∀ x, homLevels u x ≠ Fin.last (n + 1) := fun x hx ↦
    Fin.succAbove_ne (Fin.last (n + 1)) (θ x) (by rw [h] at hx; exact hx)
  rw [outerFamily, dif_neg fun ⟨x, hx⟩ ↦ hne x hx]
  congr 1
  refine OrderHom.ext _ _ (funext fun x ↦ Fin.succAbove_right_injective
    (p := Fin.last (n + 1)) ?_)
  have hc := (exists_comp_faceMap (homLevels u) hne).choose_spec
  exact congrArg (fun t : _ →o _ ↦ t x) (hc.symm.trans h)

/-- The values are natural. -/
theorem outerFamily_comp
    (hPU : P.pull some (Lists.faceMap (Fin.last (n + 1))) = U.pull foldLabels OrderHom.id)
    (hu : IsOuterHom u) (a : d ⟶ d') :
    outerFamily P U (u ≫ a) =
      (outerFamily P U u).pull (Lists.labelMap a.1) (a.2.unop 0).toOrderHom := by
  by_cases h : ∃ x, homLevels u x = Fin.last (n + 1)
  · rw [outerFamily_of_meets h, Family.pull_pull]
    by_cases h' : ∃ x, homLevels (u ≫ a) x = Fin.last (n + 1)
    · rw [outerFamily_of_meets h']
      exact congrArg (fun φ ↦ P.pull φ (homLevels (u ≫ a)))
        (funext fun _ ↦ congrFun (homLabels_comp u a) 0)
    · obtain ⟨θ, hθ⟩ := exists_comp_faceMap (homLevels (u ≫ a)) fun x hx ↦ h' ⟨x, hx⟩
      obtain ⟨x, hx⟩ := h
      rw [outerFamily_of_eq hθ]
      change _ = P.pull _ (homLevels (u ≫ a))
      have e := congrArg (fun F : Family 1 n ↦
        F.pull (fun _ ↦ (homLabels u 0).bind (Lists.labelMap a.1)) θ) hPU
      simp only [Family.pull_pull] at e
      rw [hθ]
      refine Eq.trans ?_ e.symm
      refine congrArg (fun φ ↦ U.pull φ θ) (funext fun β ↦
          (congrFun (homLabels_comp u a) β).trans ?_)
      fin_cases β
      · rfl
      · exact congrArg (·.bind (Lists.labelMap a.1)) (hu x hx).symm
  · obtain ⟨θ, hθ⟩ := exists_comp_faceMap (homLevels u) fun x hx ↦ h ⟨x, hx⟩
    rw [outerFamily_of_eq hθ, Family.pull_pull,
      outerFamily_of_eq (θ := θ.comp (a.2.unop 0).toOrderHom) (by
        rw [← OrderHom.comp_assoc, ← hθ]
        rfl)]
    exact congrArg (fun φ ↦ U.pull φ _) (homLabels_comp u a)

variable (P U) in
/-- The discrete cell of a map of the outer cell. -/
noncomputable def outerElementMap
    (hPU : P.pull some (Lists.faceMap (Fin.last (n + 1))) = U.pull foldLabels OrderHom.id) :
    outerElements n ⟶ listsCat ⋙ Cat.objects where
  app _ := ↾fun u ↦ outerFamily P U u.1
  naturality _ _ a := ConcreteCategory.hom_ext _ _ fun u ↦ outerFamily_comp hPU u.2 a

/-- The value of a map of the outer cell lies in every class with both families. -/
theorem mem_outerFamily {V : FamilyClass} (hP : V.Mem P) (hU : V.Mem U) :
    V.Mem (outerFamily P U u) := by
  unfold outerFamily
  split_ifs
  · exact V.mem_pull _ _ hP
  · exact V.mem_pull _ _ hU

/-- An element of the outer cell in the sense of shapes is one in the sense of indices. -/
theorem isOuter_iff {l : SimplexCategoryᵒᵖ} {u : Index.mk 2 (n + 1) ⟶ d} :
    IsOuter (d := d) (l := l) u ↔ IsOuterHom u :=
  forall₂_congr fun _ _ ↦ (finSuccEquiv d.1).injective.eq_iff.symm

/-- The outer cell is the discrete diagram of its elements. -/
noncomputable def outerCellIso (n : ℕ) :
    (outerCell n).toDiagram ≅ outerElements n ⋙ discrete :=
  NatIso.ofComponents (fun _ ↦ NatIso.ofComponents (fun _ ↦
    Equiv.toIso
      { toFun := fun z ↦ ⟨z.1, isOuter_iff.1 (mem_outerPart.1 z.2).1⟩
        invFun := fun u ↦ ⟨u.1, mem_outerPart.2 ⟨isOuter_iff.2 u.2,
          Or.inr (Or.inr (LowerSet.mem_Iic_iff.2 (Finset.subset_univ _)))⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }) fun _ ↦ rfl) fun _ ↦ rfl

variable (P U) in
/-- The map of the outer cell given by two families. -/
noncomputable def outerMap
    (hPU : P.pull some (Lists.faceMap (Fin.last (n + 1))) = U.pull foldLabels OrderHom.id) :
    (outerCell n).toDiagram ⟶ listsDiagram :=
  (outerCellIso n).hom ≫ elementMap (outerElementMap P U hPU)

end CobordismLow.DimensionOne.Cells
