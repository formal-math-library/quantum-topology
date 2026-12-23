/-
Surfaces of any length above lines of a theory, with the surfaces of closed cells as long sides.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.Complete
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.CutLines
import Canon.Bridge.Proofs.HigherCat.Tower.Interleaved
import Canon.Bridge.Proofs.HigherCat.Tower.PathHomotopy
import Canon.Lemmas.FusionFieldTheory.ClosedCells.StrictModels

/-!
# Surfaces above lines of a theory

A theory gives the closed cells of a target, up to homotopy below its resolution, and these give
surfaces of length one.  Lines of a longer length whose long edge is, up to homotopy, the line of
a family of closed cells then give one family of surfaces of that length whose long face is exactly
the surface of the closed cells and whose lines are, below the resolution, those of the theory.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.lineMapOf`: the map of lines under a map of diagrams.
* `FusionFieldTheory.CosliceTwo.exists_surfaces_of_lines`: **surfaces over cut cells.**
-/

open CategoryTheory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- The map of lines with ends at units under a map of diagrams. -/
def lineMapOf {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} (f : A ⟶ A')
    (K : Fin 1 → SimplexCategory) :
    (relHom (A.map (SegalGamma.unitHom (1 : ℕ)))).obj (op K) ⟶
      (relHom (A'.map (SegalGamma.unitHom (1 : ℕ)))).obj (op K) :=
  (relHomMap (f.app (0 : ℕ)) (f.app (1 : ℕ)) (f.naturality _)).app (op K)

/-- It is natural in the length. -/
theorem map_lineMapOf {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} (f : A ⟶ A')
    {K K' : Fin 1 → SimplexCategory} (φ : K ⟶ K') :
    (relHom (A.map (SegalGamma.unitHom (1 : ℕ)))).map φ.op ≫ lineMapOf f K =
      lineMapOf f K' ≫ (relHom (A'.map (SegalGamma.unitHom (1 : ℕ)))).map φ.op :=
  (relHomMap _ _ _).naturality φ.op

/-- The line of the image of a closed cell is the image of its line. -/
theorem relLoopingMap_toRelTwo_fst {U X U' X' : NUpleSimplicialSpace.{0} 2} {u : U ⟶ X}
    {u' : U' ⟶ X'} (a : U ⟶ U') (b : X ⟶ X') (h : u ≫ b = a ≫ u') :
    (relLoopingMap 2 (n := 0) a b h).app (op (zeroIndex 0)) ≫ toRelTwo u' ≫ hoPullback.fst _ _ =
      toRelTwo u ≫ hoPullback.fst _ _ ≫ (relHomMap a b h).app (op (lineLevel ⦋1⦌)) := by
  have hn := fun e : Fin 2 ↦
    (relHomMap a b h).naturality (lineHom (SimplexCategory.const ⦋0⦌ ⦋1⦌ e)).op
  have hf := (CartesianMonoidalCategory.lift_map _ _ _ _).trans
    ((congrArg₂ CartesianMonoidalCategory.lift (hn 0) (hn 1)).trans
      (CartesianMonoidalCategory.comp_lift _ _ _).symm)
  have hg := (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).trans
    ((congrArg₂ MonoidalCategory.tensorHom (relUnit_app_map a b h (op (lineLevel ⦋0⦌)))
      (relUnit_app_map a b h (op (lineLevel ⦋0⦌)))).trans
      (MonoidalCategory.tensorHom_comp_tensorHom _ _ _ _).symm)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ hoPullback.fst _ _)
    (toRelTwo_map a b h hf hg)).trans ((Category.assoc _ _ _).trans
      (congrArg (toRelTwo _ ≫ ·) (hoPullback.map_fst _ _ _ _ _))))

/-- The line of the image of a closed cell of a diagram is the image of its line. -/
theorem closedCellsMap_toRelTwo_fst {A A' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
    (f : A ⟶ A') :
    (closedCellsMap 2 (n := 0) f).app (op (zeroIndex 0)) ≫ toRelTwo _ ≫ hoPullback.fst _ _ =
      toRelTwo _ ≫ hoPullback.fst _ _ ≫ lineMapOf f (lineLevel ⦋1⦌) :=
  relLoopingMap_toRelTwo_fst (f.app ((0 : ℕ) : SegalGamma)) (f.app ((1 : ℕ) : SegalGamma))
    (f.naturality _)

variable {P L R : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}

/-- Lines of a length whose restriction is that of closed cells come, below a weak equivalence,
from lines with that restriction. -/
theorem exists_lines_below (kL : ∀ (r : SegalGamma) M, SSet.KanComplex ((L.obj r).obj M))
    (kR : ∀ (r : SegalGamma) M, SSet.KanComplex ((R.obj r).obj M)) (f : P ⟶ R) (g : L ⟶ R)
    (hg : ∀ r M, HigherCat.IsWeakEquivalence ((g.app r).app M))
    (m : (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⟶
      (closedCells 2 (n := 0) L).obj (op (zeroIndex 0)))
    (hm : HomotopyClass.mk (m ≫ (closedCellsMap 2 (n := 0) g).app (op (zeroIndex 0))) =
      HomotopyClass.mk ((closedCellsMap 2 (n := 0) f).app (op (zeroIndex 0))))
    (l : (closedCells 2 (n := 0) L).obj (op (zeroIndex 0)) ⟶
      (relHom (L.map (SegalGamma.unitHom (1 : ℕ)))).obj (op (lineLevel ⦋1⦌)))
    (hl : HomotopyClass.mk l = HomotopyClass.mk (toRelTwo _ ≫ hoPullback.fst _ _))
    {W : SSet.{0}} {a : SimplexCategory} (c : ⦋1⦌ ⟶ a)
    (y : W ⟶ (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)))
    (x : W ⟶ (relHom (P.map (SegalGamma.unitHom (1 : ℕ)))).obj (op (lineLevel a)))
    (hx : HomotopyClass.mk (x ≫ (relHom (P.map (SegalGamma.unitHom (1 : ℕ)))).map
        (lineHom c).op) =
      HomotopyClass.mk (y ≫ toRelTwo _ ≫ hoPullback.fst _ _)) :
    ∃ x' : W ⟶ (relHom (L.map (SegalGamma.unitHom (1 : ℕ)))).obj (op (lineLevel a)),
      HomotopyClass.mk (x' ≫ lineMapOf g (lineLevel a)) =
          HomotopyClass.mk (x ≫ lineMapOf f (lineLevel a)) ∧
        HomotopyClass.mk (y ≫ m ≫ l) =
          HomotopyClass.mk (x' ≫ (relHom (L.map (SegalGamma.unitHom (1 : ℕ)))).map
            (lineHom c).op) := by
  have kl := fun K ↦ kanComplex_relHom_obj (L.map (SegalGamma.unitHom (1 : ℕ))) (kL _) (kL _) K
  have kr := fun K ↦ kanComplex_relHom_obj (R.map (SegalGamma.unitHom (1 : ℕ))) (kR _) (kR _) K
  have hw : ∀ b : SimplexCategory,
      HigherCat.IsWeakEquivalence (lineMapOf g (lineLevel b)) := fun b ↦
    isWeakEquivalence_relHomMap_app _ _ _ (kL _) (kL _) (kR _) (kR _) (hg _) (hg _) _
  have := kl (op (lineLevel a))
  have := kl (op (lineLevel ⦋1⦌))
  have := kr (op (lineLevel a))
  have := kr (op (lineLevel ⦋1⦌))
  obtain ⟨q, -, hq⟩ := (hw a).exists_homotopyInverse
  have hx' : HomotopyClass.mk ((x ≫ lineMapOf f (lineLevel a) ≫ q) ≫ lineMapOf g (lineLevel a)) =
      HomotopyClass.mk (x ≫ lineMapOf f (lineLevel a)) := by
    have e := HomotopyClass.mk_comp_congr_right (x ≫ lineMapOf f (lineLevel a)) hq
    simp only [Category.assoc, Category.comp_id] at e ⊢
    exact e
  refine ⟨_, hx', eq_of_comp_isWeakEquivalence (hw ⦋1⦌) ?_⟩
  have e₁ := HomotopyClass.mk_comp_congr_right (y ≫ m)
    (HomotopyClass.mk_comp_congr_left hl (lineMapOf g (lineLevel ⦋1⦌)))
  have e₂ := HomotopyClass.mk_comp_congr_right y
    (HomotopyClass.mk_comp_congr_left hm (toRelTwo _ ≫ hoPullback.fst _ _))
  have e₃ := HomotopyClass.mk_comp_congr_left hx (lineMapOf f (lineLevel ⦋1⦌))
  have e₄ := HomotopyClass.mk_comp_congr_left hx'
    ((relHom (R.map (SegalGamma.unitHom (1 : ℕ)))).map (lineHom c).op)
  simp only [Category.assoc, closedCellsMap_toRelTwo_fst, map_lineMapOf] at e₁ e₂ e₃ e₄ ⊢
  exact e₁.trans ((congrArg (fun t ↦ HomotopyClass.mk (y ≫ m ≫ t)) (Category.assoc _ _ _)).trans
    (e₂.trans ((congrArg (fun t ↦ HomotopyClass.mk (y ≫ t)) (Category.assoc _ _ _).symm).trans
      (e₃.symm.trans e₄.symm))))

variable {Z : Canon.GammaSpace.{0} 3} (z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌)

/-- **Surfaces over cut cells**: lines of a length with a map from that of the closed cells, whose
restriction is up to homotopy the line of a family of closed cells, give a family of surfaces with
the surfaces of the closed cells as that face and, below a weak equivalence, the lines of the
theory. -/
theorem exists_surfaces_of_lines (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z) (ru : familyObj (levels Z) ⟶ R) (f : P ⟶ R)
    (kR : ∀ (r : SegalGamma) M, SSet.KanComplex ((R.obj r).obj M))
    (hr : ∀ r M, HigherCat.IsWeakEquivalence ((ru.app r).app M))
    (m : (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)) ⟶
      (closedCells 2 (n := 0) (familyObj (levels Z))).obj (op (zeroIndex 0)))
    (hm : HomotopyClass.mk (m ≫ (closedCellsMap 2 (n := 0) ru).app (op (zeroIndex 0))) =
      HomotopyClass.mk ((closedCellsMap 2 (n := 0) f).app (op (zeroIndex 0))))
    (j : (closedCells 2 (n := 0) (familyObj (levels Z))).obj (op (zeroIndex 0)) ⟶
      (surfaces Z 1 (totalUnitPoint z₀)).obj (op ⦋1⦌))
    (hj : HomotopyClass.mk (j ≫ lineOfSurface z₀ ⦋1⦌) =
      HomotopyClass.mk (toRelTwo (familyObjUnit (levels Z)) ≫ hoPullback.fst _ _))
    {W : SSet.{0}} {a : SimplexCategory} (c : ⦋1⦌ ⟶ a) [IsSplitMono c]
    (y : W ⟶ (closedCells 2 (n := 0) P).obj (op (zeroIndex 0)))
    (x : W ⟶ (relHom (P.map (SegalGamma.unitHom (1 : ℕ)))).obj (op (lineLevel a)))
    (hx : HomotopyClass.mk (x ≫ (relHom (P.map (SegalGamma.unitHom (1 : ℕ)))).map
        (lineHom c).op) =
      HomotopyClass.mk (y ≫ toRelTwo _ ≫ hoPullback.fst _ _)) :
    ∃ D : W ⟶ (surfaces Z 1 (totalUnitPoint z₀)).obj (op a),
      D ≫ (surfaces Z 1 (totalUnitPoint z₀)).map c.op = y ≫ m ≫ j ∧
        HomotopyClass.mk ((D ≫ lineOfSurface z₀ a) ≫ lineMapOf ru (lineLevel a)) =
          HomotopyClass.mk (x ≫ lineMapOf f (lineLevel a)) := by
  have kF : ∀ (r : SegalGamma) M, SSet.KanComplex (((familyObj (levels Z)).obj r).obj M) :=
    fun r M ↦ Codiagonal.kanComplex_obj (isTarget_levels hZ hZ' _) _
  have := kanComplex_lines (T := levels Z) (fun n ↦ isTarget_levels hZ hZ' n) a
  have := kanComplex_lines (T := levels Z) (fun n ↦ isTarget_levels hZ hZ' n) ⦋1⦌
  obtain ⟨x', hx', key⟩ := exists_lines_below kF kR f ru hr m hm _ hj c y x hx
  obtain ⟨γ, h₀, h₁⟩ := Bridge.exists_pathSpace_of_mk_eq key
  obtain ⟨D, δ, hD, d₀, d₁, -⟩ := exists_cutSurface c z₀ hZ hZ' (y ≫ m ≫ j) x' γ
    (h₀.trans ((congrArg (y ≫ ·) (Category.assoc _ _ _).symm).trans
      (Category.assoc _ _ _).symm)) h₁
  refine ⟨D, hD, ?_⟩
  have hδ := HomotopyClass.mk_comp_congr_left (HomotopyClass.mk_comp_congr_right δ
    (Bridge.mk_pathSpace_ev _)) (lineMapOf ru (lineLevel a))
  rw [d₀, d₁] at hδ
  exact hδ.trans hx'

end FusionFieldTheory.CosliceTwo
