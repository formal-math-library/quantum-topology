import Canon.CobordismSingularities.Proofs.Assembly.Model

/-!
# Cells of a local subdiagram and strict models

A vertex with trivial boundary lying in a subdiagram is one of the subdiagram, and when the
inclusion is seen as an equivalence the map out of the pointed cell given by it is one exactly
when that into the whole diagram is.  When the images of a family of arrows out of the unit and
of their targets are the generators of a model themselves, no edges are needed to compute the
functors out of the diagram as pairs.

## Main definitions

* `CobordismSingularities.UnitPart.subVertex`: a cell in a subdiagram as a vertex of it.

## Main results

* `CobordismSingularities.UnitPart.isEquivFor_cellHom_subVertex_iff`
* `CobordismSingularities.UnitPart.isEquivFor_cellHom_subVertex_of_cellNat`
* `CobordismSingularities.isWeakEquivalence_lift_evalCells_of_image_eq`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HigherCat CobordismLow.Local
open CobordismProgram.Retract (IsEquivFor)

noncomputable section

namespace CobordismSingularities

variable {n : ℕ} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

namespace UnitPart

variable {c : Fin n → SimplexCategory} {B : UnitPart c} {F : Diagram n}

/-- A cell with trivial boundary lying in a subdiagram has trivial boundary there. -/
theorem mem_trivialCells_toDiagram (S : Sub F) {L : SimplexCategoryᵒᵖ}
    (x : (S.toDiagram.obj (topIndex c)).obj L) (hx : x.1 ∈ (B.trivialCells F).obj L) :
    x ∈ (B.trivialCells S.toDiagram).obj L :=
  fun _ φ hφ => Subtype.ext (hx φ hφ)

/-- A cell with trivial boundary lying in a subdiagram, as a vertex of it. -/
abbrev subVertex (S : Sub F) (p : (B.trivialCells F : SSet.{0}) _⦋0⦌) (h : S.Mem p.1) :
    (B.trivialCells S.toDiagram : SSet.{0}) _⦋0⦌ :=
  ⟨⟨p.1, h⟩, mem_trivialCells_toDiagram S _ p.2⟩

/-- The map of a cell in a subdiagram, followed by the inclusion, is the map of the cell. -/
theorem cellHom_subVertex_ι (S : Sub F) (p : (B.trivialCells F : SSet.{0}) _⦋0⦌) (h : S.Mem p.1) :
    B.cellHom (subVertex S p h).1 (subVertex S p h).2 ≫ S.ι = B.cellHom p.1 p.2 :=
  cellHom_comp _ _ S.ι p.2 rfl

/-- **Cells in a subdiagram seen as the whole.** -/
theorem isEquivFor_cellHom_subVertex_iff {S : Sub F} (hS : IsEquivFor C S.ι)
    (p : (B.trivialCells F : SSet.{0}) _⦋0⦌) (h : S.Mem p.1) :
    IsEquivFor C (B.cellHom (subVertex S p h).1 (subVertex S p h).2) ↔
      IsEquivFor C (B.cellHom p.1 p.2) := by
  rw [← cellHom_subVertex_ι S p h]
  exact ⟨fun hp => hp.comp hS, IsEquivFor.of_comp_right hS⟩

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{0} n}

/-- The map of a cell of a `Γ`-object in a subdiagram, followed by the inclusion, is its
evaluation. -/
theorem cellHom_subVertex_trivialVertex_ι (S : Sub (Functor.uncurry.obj A))
    {p : ((A.obj (1 : ℕ)).obj (op c)) _⦋0⦌} (hp : B.IsTrivialOn p)
    (h : S.Mem (d := topIndex c) (l := op ⦋0⦌) p) :
    B.cellHom (subVertex S (trivialVertex hp) h).1 (subVertex S (trivialVertex hp) h).2 ≫ S.ι =
      B.cellNat p hp :=
  (cellHom_subVertex_ι S (trivialVertex hp) h).trans
    (cellNat_eq_cellHom p hp (mem_trivialCells_of_isTrivialOn hp)).symm

/-- **Cells of a `Γ`-object in a subdiagram seen as the whole.** -/
theorem isEquivFor_cellHom_subVertex_of_cellNat {S : Sub (Functor.uncurry.obj A)}
    (hS : IsEquivFor C S.ι) {p : ((A.obj (1 : ℕ)).obj (op c)) _⦋0⦌} {hp : B.IsTrivialOn p}
    (h : S.Mem (d := topIndex c) (l := op ⦋0⦌) p) (he : IsEquivFor C (B.cellNat p hp)) :
    IsEquivFor C
      (B.cellHom (subVertex S (trivialVertex hp) h).1 (subVertex S (trivialVertex hp) h).2) :=
  (isEquivFor_cellHom_subVertex_iff hS _ h).2
    (cellNat_eq_cellHom p hp (mem_trivialCells_of_isTrivialOn hp) ▸ he)

end UnitPart

section Pairs

variable {J : Type} {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} {ι : B ⟶ A} {i : Fin n}
  {p : J → ((A.obj (1 : ℕ)).obj (op (morphismIndex n (i.val + 1)))) _⦋0⦌}
  {hp : ∀ j, (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).IsTrivialOn (p j)}
  {q : J → ((B.obj (1 : ℕ)).obj (op (morphismIndex n i.val))) _⦋0⦌}
  {hq : ∀ j, (UnitPart.looped i.val (morphismIndex n i.val)).IsTrivialOn (q j)}
  (h : ∀ j, cellImage ι (q j) = ((A.obj (1 : ℕ)).map (targetHom i).op).app _ (p j))
  {P Q : J → Diagram n} {l' : ∀ j, P j ⟶ Q j} {U D : Diagram n} {ι' : U ⟶ D}
  {φ : ∀ j, P j ⟶ U} {ψ : ∀ j, Q j ⟶ D}
  {c : ∀ j, pointedCellDiagram.{0} (UnitPart.looped i.val (morphismIndex n i.val)) ⟶ P j}
  {b : ∀ j,
    pointedCellDiagram.{0} (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))) ⟶ Q j}

/-- **Pairs from a map of `A` to a model with the cells as generators.** -/
theorem isWeakEquivalence_lift_evalCells_of_image_eq (hC : IsTarget C)
    (wD : ∀ j, φ j ≫ ι' = l' j ≫ ψ j)
    (hD : IsCocartesianFor C (sigmaDesc φ) (sigmaMap l') ι' (sigmaDesc ψ))
    (hc : ∀ j, IsEquivFor C (c j)) (hb : ∀ j, IsEquivFor C (b j))
    (wl : ∀ j, targetCells i ≫ b j = c j ≫ l' j)
    {g : Functor.uncurry.obj B ⟶ U} {f : Functor.uncurry.obj A ⟶ D}
    (hg : IsEquivFor C g) (hf : IsEquivFor C f) (wι : Functor.uncurry.map ι ≫ f = g ≫ ι')
    (hpf : ∀ j, (UnitPart.outOfUnit i (morphismIndex n (i.val + 1))).cellNat (p j) (hp j) ≫ f =
      b j ≫ ψ j)
    (hqg : ∀ j, (UnitPart.looped i.val (morphismIndex n i.val)).cellNat (q j) (hq j) ≫ g =
      c j ≫ φ j) :
    IsWeakEquivalence
      (hoPullback.lift (coreRestrict_evalCells (C := C) (hp := hp) (hq := hq) h)) := by
  refine isWeakEquivalence_lift_evalCells_of_isCocartesianFor_image h hC hg hf wι ?_
  have hid : ∀ X : Diagram n, IsEquivFor C (𝟙 X) := fun X =>
    .of_isLocal (isLocal_of_isIso _) hC
  have h₂ := isCocartesianFor_compose hC wD hD hc hb wl (hid U) (hid D)
    (show 𝟙 U ≫ ι' = ι' ≫ 𝟙 D by rw [Category.id_comp, Category.comp_id])
  simp only [Category.comp_id] at h₂
  rwa [← funext hpf, ← funext hqg] at h₂

end Pairs

end CobordismSingularities

end
