/-
Cells with unit faces in one direction as lines with ends at units.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.NaturalSurfaces
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Looped.ClosedThree
import Canon.Lemmas.HigherCat.ClosedCellsUnit

/-!
# Cells as lines

A cell with unit faces in the first direction, of any length in the second, is a line with ends at
units.  This is natural in the length, takes the cell of a unit to the unit, and takes a cell with
unit faces in both directions to the line of its closed cell, with strict ends.  So natural
surfaces send a cell cut at several values to a surface whose long face is exactly the surface of
its closed cell and whose other faces are those of the restricted cells.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.lineCell`: the line of a cell.
* `FusionFieldTheory.CosliceTwo.map_app_lineCell`: **faces of surfaces of cells.**
* `FusionFieldTheory.CosliceTwo.app_ofCell_eq`: **the surface of a closed cell is that of its
  line.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory.CosliceTwo

open CartesianMonoidalCategory (lift)

/-- A composite of maps that fix the points fixes them. -/
theorem comp_app_heq {A B D : SSet.{0}} (f : A ⟶ B) (g : B ⟶ D) (x : A _⦋0⦌)
    (hf : f.app (op ⦋0⦌) x ≍ x) (hg : ∀ y, g.app (op ⦋0⦌) y ≍ y) : (f ≫ g).app (op ⦋0⦌) x ≍ x :=
  (hg _).trans hf

/-- A composite of maps equal to identities is an identity. -/
theorem comp_heq_id {C : Type*} [Category C] {A B D : C} (f : A ⟶ B) (g : B ⟶ D) (h : A = B)
    (h' : B = D) (hf : f ≍ 𝟙 A) (hg : g ≍ 𝟙 B) : f ≫ g ≍ 𝟙 A := by
  subst h h'
  rw [eq_of_heq hf, eq_of_heq hg, Category.id_comp]

/-- A map equal to an identity fixes the points. -/
theorem app_app_heq_of_heq_id {n : ℕ} {A B : NUpleSimplicialSpace.{0} n} (f : A ⟶ B) (h : A = B)
    (hf : f ≍ 𝟙 A) (K : (Fin n → SimplexCategory)ᵒᵖ) (x : (A.obj K) _⦋0⦌) :
    (f.app K).app (op ⦋0⦌) x ≍ x := by
  subst h
  cases eq_of_heq hf
  rfl

/-- A step of closed cells as lines is an identity, the dimension being a variable. -/
theorem loopingSucc_heq_id (k : ℕ) {n : ℕ} {U X : NUpleSimplicialSpace.{0} (n + (k + 1))}
    (u : U ⟶ X) : loopingSucc k u ≍ 𝟙 (relLooping (k + 1) (n := n) u) :=
  HEq.rfl

/-- The closed cells of dimension zero are the cells by an identity. -/
theorem loopingZero_heq_id {n : ℕ} {U X : NUpleSimplicialSpace.{0} (n + 0)} (u : U ⟶ X) :
    loopingZero u ≍ 𝟙 (relLooping 0 (n := n) u) :=
  HEq.rfl

/-- The closed cells of dimension zero are the cells. -/
theorem relLooping_zero_eq {n : ℕ} {U X : NUpleSimplicialSpace.{0} (n + 0)} (u : U ⟶ X) :
    relLooping 0 (n := n) u = X :=
  rfl

/-- Closed cells of dimension two are lines of lines of units. -/
theorem loopingTwo_app_heq {U X : NUpleSimplicialSpace.{0} 2} (u : U ⟶ X)
    (x : ((relLooping 2 (n := 0) u).obj (op (zeroIndex 0))) _⦋0⦌) :
    ((loopingTwo u).app (op (zeroIndex 0))).app (op ⦋0⦌) x ≍ x :=
  app_app_heq_of_heq_id _
    (((ClosedThree.relLooping_succ 1 (n := 0) u).trans
      (ClosedThree.relLooping_succ 0 (n := 0) (relUnit u))).trans
        (relLooping_zero_eq (n := 0) (relUnit (relUnit u))))
    (comp_heq_id _ _ (ClosedThree.relLooping_succ 1 (n := 0) u)
      ((ClosedThree.relLooping_succ 0 (n := 0) (relUnit u)).trans
        (relLooping_zero_eq (n := 0) (relUnit (relUnit u))))
      (loopingSucc_heq_id 1 (n := 0) u)
      (comp_heq_id _ _ (ClosedThree.relLooping_succ 0 (n := 0) (relUnit u))
        (relLooping_zero_eq (n := 0) (relUnit (relUnit u)))
        (loopingSucc_heq_id 0 (n := 0) (relUnit u))
        (loopingZero_heq_id (n := 0) (relUnit (relUnit u))))) _ x

/-- A line with ends among the units is the point of a homotopy fibre product. -/
theorem toLineEnds_app_heq {W V : NUpleSimplicialSpace.{0} 1} (v : W ⟶ V)
    (x : ((relHom v).obj (op (zeroIndex 0))) _⦋0⦌) :
    (toLineEnds v).app (op ⦋0⦌) x ≍ x :=
  HEq.rfl

/-- The closed cell of a cell with the faces of a cell of the source, as a line of lines. -/
theorem toRelTwo_ofParallel {U X : NUpleSimplicialSpace.{0} 2} (u : U ⟶ X)
    (p : (X.obj (op (loopIndex 2 (n := 0) (zeroIndex 0)))) _⦋0⦌)
    (e : (U.obj (op (loopIndex 2 (n := 0) (zeroIndex 0)))) _⦋0⦌)
    (h : HaveSameFaces 2 (n := 0) X (zeroIndex 0) p
      ((u.app (op (loopIndex 2 (n := 0) (zeroIndex 0)))).app (op ⦋0⦌) e)) :
    (toRelTwo u).app (op ⦋0⦌) (relLooping.ofParallel 2 (n := 0) u (zeroIndex 0) p e h) =
      (toLineEnds (relUnit u)).app (op ⦋0⦌)
        (relVertex (relUnit u) (loopIndex 0 (n := 0) (zeroIndex 0))
          (relVertex u (loopIndex 1 (n := 0) (zeroIndex 0)) p e
            (HaveSameFaces.ends_app_eq_tensorHom (k := 1) (n := 0) u h))
          e (HaveSameFaces.ends_app_eq_tensorHom (k := 0) (n := 0) (relUnit u)
            (HaveSameFaces.relHom (k := 1) (n := 0) u h))) := by
  refine eq_of_heq (HEq.trans ?_
    ((ClosedThree.heq_ofParallel_two (n := 0) u (zeroIndex 0) p e h).trans
      (toLineEnds_app_heq _ _).symm))
  unfold toRelTwo
  exact comp_app_heq _ _ _ (loopingTwo_app_heq u _) fun y => toLineEnds_app_heq _ y

/-- A line between units of a cell and a cell of the source, as a constant family. -/
theorem const_toLineEnds {W V : NUpleSimplicialSpace.{0} 1} (v : W ⟶ V)
    (p : (V.obj (op (lineLevel ⦋1⦌))) _⦋0⦌) (e : (W.obj (op (lineLevel ⦋1⦌))) _⦋0⦌)
    (h : (V.ends.app (op (loopIndex 0 (n := 0) (zeroIndex 0)))).app (op ⦋0⦌) p =
      (((curryMap v).app (op ⦋0⦌) ⊗ₘ (curryMap v).app (op ⦋0⦌)).app
        (op (loopIndex 0 (n := 0) (zeroIndex 0)))).app (op ⦋0⦌)
          ((W.ends.app (op (loopIndex 0 (n := 0) (zeroIndex 0)))).app (op ⦋0⦌) e))
    (he : (SSet.const p : Δ[0] ⟶ _) ≫ lift (V.map (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0)).op)
        (V.map (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).op) =
      SSet.const ((W.ends.app (op (loopIndex 0 (n := 0) (zeroIndex 0)))).app (op ⦋0⦌) e :
          (W.obj (op (lineLevel ⦋0⦌)) ⊗ W.obj (op (lineLevel ⦋0⦌))) _⦋0⦌) ≫
        (v.app (op (lineLevel ⦋0⦌)) ⊗ₘ v.app (op (lineLevel ⦋0⦌)))) :
    (SSet.const ((toLineEnds v).app (op ⦋0⦌)
        (relVertex v (loopIndex 0 (n := 0) (zeroIndex 0)) p e h)) : Δ[0] ⟶ _) =
      hoPullback.lift he := by
  refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_const _).trans ?_)
  exact (hoPullback.lift_app_eq_vertex he _ (const_app_vertex _ _) (const_app_vertex _ _) h).symm

variable (A : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)) {a b : SimplexCategory}

/-- The cells of a length in the second direction. -/
abbrev lengthCells (a : SimplexCategory) : SSet.{0} :=
  (A.obj (1 : ℕ)).obj (op (loopIndex 1 (n := 1) (lineLevel a)))

/-- **A cell with unit faces in the first direction as a line with ends at units.** -/
def lineCell (q : (lengthCells A a) _⦋0⦌)
    (h : closedCells.HasUnitFaces 1 (n := 1) A (lineLevel a) q) :
    ((lineDiagram (gammaUnit A)).obj (op a)) _⦋0⦌ :=
  relVertex (gammaUnit A) (lineLevel a) q
    (closedCells.unitCell A (loopIndex 1 (n := 1) (lineLevel a)) q) (h.ends_app_eq_tensorHom _)

variable {A}

/-- Lines of cells restrict to lines of the restricted cells. -/
theorem map_lineCell (c : b ⟶ a) (q : (lengthCells A a) _⦋0⦌)
    (h : closedCells.HasUnitFaces 1 (n := 1) A (lineLevel a) q)
    (h' : closedCells.HasUnitFaces 1 (n := 1) A (lineLevel b)
      (((A.obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom c)).op).app (op ⦋0⦌) q)) :
    ((lineDiagram (gammaUnit A)).map c.op).app (op ⦋0⦌) (lineCell A q h) =
      lineCell A (((A.obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom c)).op).app (op ⦋0⦌) q)
        h' := by
  unfold lineCell relVertex
  exact hoPullbackFunctor.map_app_vertex (lineHom c).op _ _ (h.ends_app_eq_tensorHom _) rfl
    ((congrArg (fun t ↦ t.app (op ⦋0⦌)
        (closedCells.unitCell A (loopIndex 1 (n := 1) (lineLevel a)) q))
      ((A.obj ((0 : ℕ) : SegalGamma)).ends.naturality (lineHom c).op)).symm.trans
      (congrArg (((A.obj (0 : ℕ)).ends.app (op (lineLevel b))).app (op ⦋0⦌))
        (closedCells.unitCell_map A (loopIndexMap 1 (n := 1) (lineHom c)) q).symm))
    (h'.ends_app_eq_tensorHom _)

/-- The line of a cell of the unit part is its unit. -/
theorem lineCell_unit (e : ((A.obj (0 : ℕ)).obj (op (loopIndex 1 (n := 1) (lineLevel a)))) _⦋0⦌)
    (h : closedCells.HasUnitFaces 1 (n := 1) A (lineLevel a)
      (((A.map (SegalGamma.unitHom (1 : ℕ))).app (op (loopIndex 1 (n := 1) (lineLevel a)))).app
        (op ⦋0⦌) e)) :
    lineCell A _ h = ((unitLines (gammaUnit A)).app (op a)).app (op ⦋0⦌) e :=
  (hoPullback.vertex_congr (h.ends_app_eq_tensorHom _) rfl (congrArg
      (((A.obj (0 : ℕ)).ends.app (op (lineLevel a))).app (op ⦋0⦌))
      (closedCells.unitCell_unit A _ e))).trans
    (relUnit_app_app (k := 0) (n := 1) (gammaUnit A) (lineLevel a) e).symm

/-- Faces of natural surfaces of cells are surfaces of the restricted cells. -/
theorem map_app_lineCell {S : SimplexCategoryᵒᵖ ⥤ SSet.{0}} (g : lineDiagram (gammaUnit A) ⟶ S)
    (c : b ⟶ a) (q : (lengthCells A a) _⦋0⦌)
    (h : closedCells.HasUnitFaces 1 (n := 1) A (lineLevel a) q)
    (h' : closedCells.HasUnitFaces 1 (n := 1) A (lineLevel b)
      (((A.obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom c)).op).app (op ⦋0⦌) q)) :
    (S.map c.op).app (op ⦋0⦌) ((g.app (op a)).app (op ⦋0⦌) (lineCell A q h)) =
      (g.app (op b)).app (op ⦋0⦌) (lineCell A
        (((A.obj (1 : ℕ)).map (loopIndexMap 1 (n := 1) (lineHom c)).op).app (op ⦋0⦌) q) h') :=
  (congrArg (fun t ↦ t.app (op ⦋0⦌) (lineCell A q h)) (g.naturality c.op)).symm.trans
    (congrArg ((g.app (op b)).app (op ⦋0⦌)) (map_lineCell c q h h'))

/-- **A closed cell with unit faces is a strict line of lines**, that of its line. -/
theorem exists_strict_ofCell
    (q : ((A.obj (1 : ℕ)).obj (op (loopIndex 2 (n := 0) (zeroIndex 0)))) _⦋0⦌)
    (h : closedCells.HasUnitFaces 2 (n := 0) A (zeroIndex 0) q)
    (h₁ : closedCells.HasUnitFaces 1 (n := 1) A (lineLevel ⦋1⦌) q) :
    ∃ (e : Δ[0] ⟶ ((A.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
        ((A.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)))
      (he : (SSet.const (lineCell A q h₁) : Δ[0] ⟶ _) ≫ lineEnds (gammaUnit A) =
        e ≫ ((relUnit (gammaUnit A)).app (op (lineLevel ⦋0⦌)) ⊗ₘ
          (relUnit (gammaUnit A)).app (op (lineLevel ⦋0⦌)))),
      (SSet.const (closedCells.ofCell 2 (n := 0) A (zeroIndex 0) q h) : Δ[0] ⟶ _) ≫
        toRelTwo (gammaUnit A) = hoPullback.lift he := by
  have hh : HaveSameFaces 2 (n := 0) (A.obj ((1 : ℕ) : SegalGamma)) (zeroIndex 0) q
      (((gammaUnit A).app (op (loopIndex 2 (n := 0) (zeroIndex 0)))).app (op ⦋0⦌)
        (closedCells.unitCell A (loopIndex 2 (n := 0) (zeroIndex 0)) q)) := h
  have hv := HaveSameFaces.ends_app_eq_tensorHom (k := 0) (n := 0) (relUnit (gammaUnit A))
    (HaveSameFaces.relHom (k := 1) (n := 0) (gammaUnit A) hh)
  let e := ((((A.obj ((0 : ℕ) : SegalGamma)).curry _⦋1⦌).ends.app
    (op (loopIndex 0 (n := 0) (zeroIndex 0)))).app (op ⦋0⦌)
      (closedCells.unitCell A (loopIndex 2 (n := 0) (zeroIndex 0)) q))
  have he : (SSet.const (lineCell A q h₁) : Δ[0] ⟶ _) ≫ lineEnds (gammaUnit A) =
      SSet.const e ≫ ((relUnit (gammaUnit A)).app (op (lineLevel ⦋0⦌)) ⊗ₘ
        (relUnit (gammaUnit A)).app (op (lineLevel ⦋0⦌))) :=
    (SSet.const_comp _ _).trans ((congrArg SSet.const hv).trans (SSet.const_comp _ _).symm)
  refine ⟨SSet.const e, he, ?_⟩
  refine (SSet.const_comp _ _).trans ((congrArg SSet.const ((congrArg
      ((toRelTwo (gammaUnit A)).app (op ⦋0⦌))
        (closedCells.ofCell_eq_ofParallel 2 (n := 0) A (zeroIndex 0) q h)).trans
      (toRelTwo_ofParallel (gammaUnit A) q _ hh))).trans ?_)
  exact const_toLineEnds (relUnit (gammaUnit A)) (lineCell A q h₁) _ hv he


/-- **The surface of a closed cell is that of its line**, for surfaces of lines exact on closed
cells with strict ends. -/
theorem app_ofCell_eq {S : SimplexCategoryᵒᵖ ⥤ SSet.{0}} (g : lineDiagram (gammaUnit A) ⟶ S)
    (j : (closedCells 2 (n := 0) A).obj (op (zeroIndex 0)) ⟶ S.obj (op ⦋1⦌))
    (hj : ∀ {W : SSet.{0}} (c : W ⟶ (closedCells 2 (n := 0) A).obj (op (zeroIndex 0)))
      (x : W ⟶ (relHom (gammaUnit A)).obj (op (lineLevel ⦋1⦌)))
      (e : W ⟶ ((A.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)) ⊗
        ((A.obj (0 : ℕ)).curry _⦋1⦌).obj (op (lineLevel ⦋0⦌)))
      (he : x ≫ lineEnds (gammaUnit A) = e ≫ ((relUnit (gammaUnit A)).app
        (op (lineLevel ⦋0⦌)) ⊗ₘ (relUnit (gammaUnit A)).app (op (lineLevel ⦋0⦌)))),
      c ≫ toRelTwo (gammaUnit A) = hoPullback.lift he → c ≫ j = x ≫ g.app (op ⦋1⦌))
    (q : ((A.obj (1 : ℕ)).obj (op (loopIndex 2 (n := 0) (zeroIndex 0)))) _⦋0⦌)
    (h : closedCells.HasUnitFaces 2 (n := 0) A (zeroIndex 0) q)
    (h₁ : closedCells.HasUnitFaces 1 (n := 1) A (lineLevel ⦋1⦌) q) :
    j.app (op ⦋0⦌) (closedCells.ofCell 2 (n := 0) A (zeroIndex 0) q h) =
      (g.app (op ⦋1⦌)).app (op ⦋0⦌) (lineCell A q h₁) := by
  obtain ⟨e, he, hc'⟩ := exists_strict_ofCell q h h₁
  have hc := hj (SSet.const (closedCells.ofCell 2 (n := 0) A (zeroIndex 0) q h))
    (SSet.const (lineCell A q h₁)) e he hc'
  have := congrArg SSet.yonedaEquiv hc
  rwa [SSet.const_comp, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at this

end FusionFieldTheory.CosliceTwo
