/-
The rows of lines of cells of a truncation as closed cells.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.HubClasses
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LineCells

/-!
# Rows of cells as closed cells

The row of a line of a cell of a truncation, at a rectangle, is the closed cell of the cell of the
target with the lower side in the second direction, degenerate in the last.

## Main results

* `FusionFieldTheory.CosliceTwo.gammaLines_app_lineCell`: images of lines of cells.
* `FusionFieldTheory.CosliceTwo.rectCell_hubRows_lineCell`: **rows of cells are closed cells.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open FusionFieldTheory.Codiagonal (pairIndex IsBelow)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- A map of lines carries lines of cells to lines of their images. -/
theorem gammaLines_app_lineCell {A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} (φ : A ⟶ B)
    {a : SimplexCategory} (q : (lengthCells A a) _⦋0⦌)
    (h : closedCells.HasUnitFaces 1 (n := 1) A (lineLevel a) q) :
    ((gammaLines φ).app (op a)).app (op ⦋0⦌) (lineCell A q h) =
      lineCell B (((φ.app (1 : ℕ)).app _).app (op ⦋0⦌) q)
        (closedCells.HasUnitFaces.app (k := 1) (n := 1) φ h) := by
  refine hoPullbackFunctor.map_app_app_vertex ((curryMap (φ.app (1 : ℕ))).app (op ⦋1⦌))
    ((curryMap (φ.app (0 : ℕ))).app (op ⦋0⦌) ⊗ₘ (curryMap (φ.app (0 : ℕ))).app (op ⦋0⦌))
    ((curryMap (φ.app (1 : ℕ))).app (op ⦋0⦌) ⊗ₘ (curryMap (φ.app (1 : ℕ))).app (op ⦋0⦌))
    (ends_comp_tensorHom _)
    (by
      rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, ← NatTrans.comp_app,
        ← NatTrans.comp_app, ← curryMap_comp, ← curryMap_comp,
        φ.naturality (SegalGamma.unitHom (1 : ℕ))])
    (op (lineLevel a)) q _ (h.ends_app_eq_tensorHom _) rfl ?_
    ((closedCells.HasUnitFaces.app (k := 1) (n := 1) φ h).ends_app_eq_tensorHom _)
  rw [closedCells.unitCell_app]
  exact congrArg (fun t ↦ (t.app (op (lineLevel a))).app (op ⦋0⦌)
    (closedCells.unitCell A (loopIndex 1 (n := 1) (lineLevel a)) q))
    (ends_comp_tensorHom (φ.app ((0 : ℕ) : SegalGamma)))

/-- The cell of the hub of a line with constant paths has constant paths. -/
theorem exists_hubRow_vertex {U X : NUpleSimplicialSpace.{0} 3} (u : U ⟶ X)
    (K : Fin 2 → SimplexCategory) {n : SimplexCategory} (g : K 1 ⟶ n)
    (q : (((truncated X).curry _⦋1⦌).obj (op (lineLevel n))) _⦋0⦌)
    (y : (((truncated U).curry _⦋0⦌ ⊗ (truncated U).curry _⦋0⦌).obj (op (lineLevel n))) _⦋0⦌)
    (h : ((truncated X).ends.app (op (lineLevel n))).app (op ⦋0⦌) q =
      (((curryMap (truncatedMap u)).app (op ⦋0⦌) ⊗ₘ (curryMap (truncatedMap u)).app
        (op ⦋0⦌)).app (op (lineLevel n))).app (op ⦋0⦌) y) :
    ∃ h' : (X.ends.app (op (hubPlace.obj K))).app (op ⦋0⦌)
        ((rowCell X ⦋1⦌ K g).app (op ⦋0⦌) q) =
      (((curryMap u).app (op ⦋0⦌) ⊗ₘ (curryMap u).app (op ⦋0⦌)).app
        (op (hubPlace.obj K))).app (op ⦋0⦌)
          ((rowCell U ⦋0⦌ K g ⊗ₘ rowCell U ⦋0⦌ K g).app (op ⦋0⦌) y),
      (hubRow u K g).app (op ⦋0⦌) (hoPullback.vertex q y h) =
        hoPullback.vertex ((rowCell X ⦋1⦌ K g).app (op ⦋0⦌) q)
          ((rowCell U ⦋0⦌ K g ⊗ₘ rowCell U ⦋0⦌ K g).app (op ⦋0⦌) y) h' := by
  have h' := ((ConcreteCategory.congr_hom (NatTrans.congr_app (rowCell_ends X K g) (op ⦋0⦌))
    q).symm.trans (congrArg ((rowCell X ⦋0⦌ K g ⊗ₘ rowCell X ⦋0⦌ K g).app (op ⦋0⦌)) h)).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (rowCell_units u K g) (op ⦋0⦌)) y)
  exact ⟨h', hoPullback.map_app_vertex (rowCell X ⦋1⦌ K g)
    (rowCell U ⦋0⦌ K g ⊗ₘ rowCell U ⦋0⦌ K g) (rowCell X ⦋0⦌ K g ⊗ₘ rowCell X ⦋0⦌ K g)
    (rowCell_ends X K g) (rowCell_units u K g) q y h rfl rfl h'⟩

/-- The index of the cell of a line at a rectangle. -/
def rowEndIndex (m a : SimplexCategory) {n : SimplexCategory} (g : m ⟶ n) :
    loopIndex 1 (n := 2) ((cellIndexFunctor 1 2).obj (m, a)) ⟶
      (appendZeroFunctor 2 1).obj (loopIndex 1 (n := 1) (lineLevel n)) :=
  (consFunctor 2).map ((𝟙 ⦋1⦌, (hubShift m a).hom) :
      (⦋1⦌, (cellIndexFunctor 1 2).obj (m, a)) ⟶ (⦋1⦌, hubPlace.obj (pairIndex a m))) ≫
    hubRowIndex ⦋1⦌ (pairIndex a m) g

variable (F : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 2))

/-- The cell of a line at a rectangle has unit faces. -/
theorem hasUnitFaces_rowEnd {n m a : SimplexCategory} (g : m ⟶ n)
    (q : (lengthCells (F ⋙ truncation 2 1) n) _⦋0⦌)
    (h : closedCells.HasUnitFaces 1 (n := 1) (F ⋙ truncation 2 1) (lineLevel n) q) :
    closedCells.HasUnitFaces 1 (n := 2) F ((cellIndexFunctor 1 2).obj (m, a))
      (((F.obj (1 : ℕ)).map (rowEndIndex m a g).op).app (op ⦋0⦌) q) := by
  refine closedCells.hasUnitFaces_of_haveSameFaces 1 F _ _ (((F.obj (0 : ℕ)).map
    (rowEndIndex m a g).op).app (op ⦋0⦌)
      (closedCells.unitCell (F ⋙ truncation 2 1) (loopIndex 1 (n := 1) (lineLevel n)) q)) ?_
  refine (haveSameFaces_succ_iff (k := 0)).2 ⟨?_, fun L φ i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
  have k : ∀ t, ((F.map (SegalGamma.unitHom (1 : ℕ))).app _).app (op ⦋0⦌)
      (((F.obj (0 : ℕ)).map (rowEndIndex m a g).op).app (op ⦋0⦌) t) =
      ((F.obj (1 : ℕ)).map (rowEndIndex m a g).op).app (op ⦋0⦌)
        (((F.map (SegalGamma.unitHom (1 : ℕ))).app _).app (op ⦋0⦌) t) := fun t ↦
    congrArg (fun s ↦ s.app (op ⦋0⦌) t)
      ((F.map (SegalGamma.unitHom (1 : ℕ))).naturality (rowEndIndex m a g).op)
  refine Eq.trans ?_ (congrArg
    (((F.obj (1 : ℕ)).ends.app _).app (op ⦋0⦌)) (k _)).symm
  have hend := fun v : Fin 2 ↦ h _ ((consFunctor 1).map
    ((SimplexCategory.const ⦋0⦌ ⦋1⦌ v, 𝟙 (lineLevel n)) :
      (⦋0⦌, lineLevel n) ⟶ (⦋1⦌, lineLevel n))) 0 Nat.zero_lt_one
    fun t t' ↦ congrArg _ (Subsingleton.elim (α := Fin 1) t t')
  have hfac : ∀ (v : Fin 2) (t : ((F.obj (1 : ℕ)).obj
      (op ((appendZeroFunctor 2 1).obj (loopIndex 1 (n := 1) (lineLevel n))))) _⦋0⦌),
      (((F.obj (1 : ℕ)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app
          (op ((cellIndexFunctor 1 2).obj (m, a)))).app (op ⦋0⦌)
        (((F.obj (1 : ℕ)).map (rowEndIndex m a g).op).app (op ⦋0⦌) t) =
      ((F.obj (1 : ℕ)).map
          ((consFunctor 2).map ((𝟙 ⦋0⦌, (hubShift m a).hom) :
              (⦋0⦌, (cellIndexFunctor 1 2).obj (m, a)) ⟶
                (⦋0⦌, hubPlace.obj (pairIndex a m))) ≫
            hubRowIndex ⦋0⦌ (pairIndex a m) g).op).app (op ⦋0⦌)
        (((F.obj (1 : ℕ)).map ((appendZeroFunctor 2 1).map ((consFunctor 1).map
          ((SimplexCategory.const ⦋0⦌ ⦋1⦌ v, 𝟙 (lineLevel n)) :
            (⦋0⦌, lineLevel n) ⟶ (⦋1⦌, lineLevel n)))).op).app (op ⦋0⦌) t) := by
    intro v t
    have e : (F.obj (1 : ℕ)).map (rowEndIndex m a g).op ≫
        ((F.obj (1 : ℕ)).curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ v).op).app
          (op ((cellIndexFunctor 1 2).obj (m, a))) =
        (F.obj (1 : ℕ)).map ((appendZeroFunctor 2 1).map ((consFunctor 1).map
          ((SimplexCategory.const ⦋0⦌ ⦋1⦌ v, 𝟙 (lineLevel n)) :
            (⦋0⦌, lineLevel n) ⟶ (⦋1⦌, lineLevel n)))).op ≫
          (F.obj (1 : ℕ)).map ((consFunctor 2).map ((𝟙 ⦋0⦌, (hubShift m a).hom) :
              (⦋0⦌, (cellIndexFunctor 1 2).obj (m, a)) ⟶
                (⦋0⦌, hubPlace.obj (pairIndex a m))) ≫
            hubRowIndex ⦋0⦌ (pairIndex a m) g).op := by
      refine ((F.obj (1 : ℕ)).map_comp _ _).symm.trans
        ((congrArg (F.obj (1 : ℕ)).map ?_).trans ((F.obj (1 : ℕ)).map_comp _ _))
      refine Quiver.Hom.unop_inj (funext fun i ↦ ?_)
      fin_cases i <;> exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ rfl)
    exact congrArg (fun s : _ ⟶ (F.obj (1 : ℕ)).obj
      (op (loopIndex 0 ((consFunctor 2).obj (⦋0⦌, (cellIndexFunctor 1 2).obj (m, a))))) ↦
        s.app (op ⦋0⦌) t) e
  refine Prod.ext ((hfac 0 _).trans ((congrArg _ (hend 0)).trans (hfac 0 _).symm))
    ((hfac 1 _).trans ((congrArg _ (hend 1)).trans (hfac 1 _).symm))

/-- **The row of a line of a cell at a rectangle is a closed cell.** -/
theorem rectCell_hubRows_lineCell {n m a : SimplexCategory} (f : a ⟶ n) (g : m ⟶ n)
    (hfg : IsBelow f g) (q : (lengthCells (F ⋙ truncation 2 1) n) _⦋0⦌)
    (h : closedCells.HasUnitFaces 1 (n := 1) (F ⋙ truncation 2 1) (lineLevel n) q) :
    ((hubRows (F.map (SegalGamma.unitHom (1 : ℕ)))).app (op n) ≫
        rectCell (F.map (SegalGamma.unitHom (1 : ℕ))) f g hfg).app (op ⦋0⦌)
      (lineCell (F ⋙ truncation 2 1) q h) =
      closedCells.ofCell 1 (n := 2) F ((cellIndexFunctor 1 2).obj (m, a))
        (((F.obj (1 : ℕ)).map (rowEndIndex m a g).op).app (op ⦋0⦌) q)
        (hasUnitFaces_rowEnd F g q h) := by
  let u := F.map (SegalGamma.unitHom (1 : ℕ))
  let U := F.obj ((0 : ℕ) : SegalGamma)
  let X := F.obj ((1 : ℕ) : SegalGamma)
  let K := pairIndex a m
  have e : (hubRows u).app (op n) ≫ rectCell u f g hfg =
      hubRow u K g ≫ (relHom u).map (hubShift m a).hom.op := by
    refine (Category.assoc _ _ _).symm.trans (congrArg₂ (· ≫ ·) ?_ ?_)
    · refine (congrArg (· ≫ valueRect (hubPairs u) f g hfg) (Category.id_comp _).symm).trans ?_
      rw [comp_valueRect]
      exact (rectangleValues_hubRows u (𝟙 _) f g hfg).trans (Category.id_comp _)
    · exact Category.id_comp _
  rw [e]
  obtain ⟨hxy, hv⟩ := exists_hubRow_vertex u K g q _ (h.ends_app_eq_tensorHom _)
  refine Eq.trans (congrArg (((relHom u).map (hubShift m a).hom.op).app (op ⦋0⦌)) hv) ?_
  refine hoPullbackFunctor.map_app_vertex (hubShift m a).hom.op _ _ hxy ?_ ?_
    ((hasUnitFaces_rowEnd F g q h).ends_app_eq_tensorHom _)
  · have hX : rowCell X ⦋1⦌ K g ≫ (X.curry.obj (op ⦋1⦌)).map (hubShift m a).hom.op =
        X.map (rowEndIndex m a g).op :=
      (X.map_comp _ _).symm.trans (congrArg X.map (Quiver.Hom.unop_inj rfl))
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hX (op ⦋0⦌)) q
  · have hU : rowCell U ⦋1⦌ K g ≫ (U.curry.obj (op ⦋1⦌)).map (hubShift m a).hom.op =
        U.map (rowEndIndex m a g).op :=
      (U.map_comp _ _).symm.trans (congrArg U.map (Quiver.Hom.unop_inj rfl))
    refine Eq.trans ?_ (congrArg ((U.ends.app (op ((cellIndexFunctor 1 2).obj (m, a)))).app
      (op ⦋0⦌)) ((ConcreteCategory.congr_hom (NatTrans.congr_app hU (op ⦋0⦌)) _).trans
        (closedCells.unitCell_map F (rowEndIndex m a g) q).symm))
    refine (congrArg (((U.curry _⦋0⦌ ⊗ U.curry _⦋0⦌).map (hubShift m a).hom.op).app (op ⦋0⦌))
      (ConcreteCategory.congr_hom (NatTrans.congr_app (rowCell_ends U K g) (op ⦋0⦌)) _)).trans ?_
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (U.ends.naturality (hubShift m a).hom.op) (op ⦋0⦌)) _).symm

end FusionFieldTheory.CosliceTwo
