import Canon.DGGPR.StateSpace.Proofs.Bichrome.Levels
import Canon.DGGPR.StateSpace.Proofs.Bichrome.Steps
import Canon.Lemmas.DGGPR.CubeFamily
import Canon.Lemmas.FurtherTheory.DGGPR.Bichrome.Recolour
import Canon.Lemmas.RibbonDiagram.Colours

/-!
# Words with other colours

A word with other colours, even in another category, is drawn by the same ribbons and coupons with
other colours.

## Main results

* `DGGPR.recolour_linkedWord`: the figure of a word with other colours.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB FieldTheoryResults.DGGPR DGGPR.StateSpace
open LatticeConjectures.Skein.LabelledLanes (labelRow)
open DefectTQFT.HandlebodyModel (footColour linkRow)
open RibbonDiagramB (boundary endColours endColours_of endColours_tensor endColours_unit obj rowIso
  strandColours)

universe v' u' v u

noncomputable section

namespace DGGPR

/-! ### The figures -/

section

variable {C' : Type u'} {C : Type u} (φ : C' → C) (l : ℕ → C')

theorem wordRow_mapRow : ∀ (n : ℕ) (P : FreeMonoidalCategory (C' × Bool)),
    wordRow (fun j => φ (l j)) n (mapRow φ P) = mapRow φ (wordRow l n P)
  | 0, _ => rfl
  | n + 1, P => wordRow_mapRow n (P.tensor (cyclePair (l n)))

theorem linkRow_mapRow : ∀ n : ℕ,
    labelRow (footColour (fun j => φ (l j)) fun j => φ (l j)) (linkRow n) =
      mapRow φ (labelRow (footColour l l) (linkRow n))
  | 0 => rfl
  | n + 1 => congrArg (FreeMonoidalCategory.tensor _) (linkRow_mapRow n)

end

variable {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C'] [RigidCategory C']
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C]
  {φ : C' → C} {ψ : Arrow C' → Arrow C} {F' : C'} {i' : ∀ X : C', X ⊗ (ᘁX : C') ⟶ F'}
  {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ φ F'}

theorem recolour_turnWord (B : FreeMonoidalCategory (C' × Bool)) {V : C'}
    (h : cycleArrow i (φ V) = ψ (cycleArrow i' V)) :
    (turnWord i (mapRow φ B) (φ V)).figure = recolour φ ψ (turnWord i' B V).figure :=
  recolour_comp (recolour_tensor (recolour_id φ ψ B) (recolour_comp (recolour_comp
    (recolour_tensor (recolour_id φ ψ (.of (V, false))) (recolour_comp
      (recolour_struct φ ψ (X := .of (V, true)) (Y := .tensor .unit (.of (V, true))) _ _)
      (recolour_tensor (recolour_cup φ ψ V) (recolour_id φ ψ (.of (V, true))))))
    (recolour_struct φ ψ (X := .tensor (.of (V, false))
        (.tensor (.tensor (.of (V, true)) (.of (V, false))) (.of (V, true))))
      (Y := .tensor (cyclePair V) (cyclePair V)) _ _))
    (recolour_tensor (recolour_coupon φ ψ (X := cyclePair V) (Y := .of (F', true)) h)
      (recolour_id φ ψ (cyclePair V)))))
    (recolour_comp (recolour_struct φ ψ (X := .tensor B (.tensor (.of (F', true)) (cyclePair V)))
      (Y := .tensor (.tensor B (.of (F', true))) (cyclePair V)) _ _)
    (recolour_crossing φ ψ (.tensor B (.of (F', true))) (cyclePair V)))

variable {L R : FreeMonoidalCategory (C' × Bool)}

theorem recolour_littleArc (V : C') :
    (littleArc (mapRow φ L) (φ V)).figure = recolour φ ψ (littleArc L V).figure :=
  recolour_tensor (recolour_nestedCup φ ψ V) (recolour_id φ ψ L)

theorem recolour_levelWord (P B : FreeMonoidalCategory (C' × Bool)) {V : C'}
    (h : cycleArrow i (φ V) = ψ (cycleArrow i' V))
    {b : RibbonDiagramB C (FreeMonoidalCategory.unit.tensor (mapRow φ L))
      ((cyclePair (φ V)).tensor (mapRow φ L))}
    {b' : RibbonDiagramB C' (FreeMonoidalCategory.unit.tensor L) ((cyclePair V).tensor L)}
    (hb : b.figure = recolour φ ψ b'.figure) :
    (levelWord i (mapRow φ L) (mapRow φ R) (mapRow φ P) (mapRow φ B) (φ V) b).figure =
      recolour φ ψ (levelWord i' L R P B V b').figure :=
  recolour_comp (recolour_tensor (recolour_id φ ψ (.tensor P B)) (recolour_tensor
    (recolour_comp (recolour_comp (recolour_id φ ψ (.tensor .unit L)) hb)
      (recolour_id φ ψ (.tensor (cyclePair V) L))) (recolour_id φ ψ R)))
    (recolour_comp (recolour_struct φ ψ
      (X := .tensor (.tensor P B) (.tensor (.tensor (cyclePair V) L) R))
      (Y := .tensor (.tensor P (.tensor B (cyclePair V))) (guideRow L R)) _ _)
    (recolour_comp (recolour_tensor (recolour_tensor (recolour_id φ ψ P) (recolour_turnWord B h))
      (recolour_id φ ψ (guideRow L R))) (recolour_struct φ ψ
        (X := .tensor (.tensor P (.tensor (cyclePair V) (.tensor B (.of (F', true)))))
          (guideRow L R))
        (Y := .tensor (.tensor (.tensor P (cyclePair V)) (.tensor B (.of (F', true))))
          (guideRow L R)) _ _)))

variable {l : ℕ → C'} {cap : RibbonDiagramB C (guideRow (mapRow φ L) (mapRow φ R)) .unit}
  {cap' : RibbonDiagramB C' (guideRow L R) .unit}
  {b : ∀ j, RibbonDiagramB C (FreeMonoidalCategory.unit.tensor (mapRow φ L))
    ((cyclePair (φ (l j))).tensor (mapRow φ L))}
  {b' : ∀ j, RibbonDiagramB C' (FreeMonoidalCategory.unit.tensor L) ((cyclePair (l j)).tensor L)}

theorem recolour_cycleWord (hcap : cap.figure = recolour φ ψ cap'.figure)
    (h : ∀ j, cycleArrow i (φ (l j)) = ψ (cycleArrow i' (l j)))
    (hb : ∀ j, (b j).figure = recolour φ ψ (b' j).figure) :
    ∀ (n : ℕ) (P B : FreeMonoidalCategory (C' × Bool))
      (x : obj (blueRow (φ F') n (mapRow φ B)) ⟶ 𝟙_ C) (x' : obj (blueRow F' n B) ⟶ 𝟙_ C'),
      Arrow.mk ((rowIso (blueRow (φ F') n (mapRow φ B))).hom ≫ x ≫ (rowIso .unit).inv) =
        ψ (Arrow.mk ((rowIso (blueRow F' n B)).hom ≫ x' ≫ (rowIso .unit).inv)) →
      (cycleWord i cap (c := fun j => φ (l j)) b n (mapRow φ P) (mapRow φ B) x).figure =
        recolour φ ψ (cycleWord i' cap' b' n P B x').figure
  | 0, P, B, _, _, hx => recolour_comp (recolour_tensor (recolour_tensor (recolour_id φ ψ P)
      (recolour_coupon φ ψ (X := B) (Y := .unit) hx)) hcap)
      (recolour_struct φ ψ (X := .tensor (.tensor P .unit) .unit) (Y := P) _ _)
  | n + 1, P, B, x, x', hx => recolour_comp (recolour_levelWord P B (h n) (hb n))
      (recolour_cycleWord hcap h hb n (P.tensor (cyclePair (l n))) (B.tensor (.of (F', true)))
        x x' hx)

/-- **The figure of a word with other colours.** -/
theorem recolour_linkedWord (hcap : cap.figure = recolour φ ψ cap'.figure)
    (h : ∀ j, cycleArrow i (φ (l j)) = ψ (cycleArrow i' (l j)))
    (hb : ∀ j, (b j).figure = recolour φ ψ (b' j).figure) (n : ℕ)
    (x : obj (blueRow (φ F') n .unit) ⟶ 𝟙_ C) (x' : obj (blueRow F' n .unit) ⟶ 𝟙_ C')
    (hx : Arrow.mk ((rowIso (blueRow (φ F') n .unit)).hom ≫ x ≫ (rowIso .unit).inv) =
      ψ (Arrow.mk ((rowIso (blueRow F' n .unit)).hom ≫ x' ≫ (rowIso .unit).inv))) :
    (linkedWord i cap (c := fun j => φ (l j)) b n x).figure =
      recolour φ ψ (linkedWord i' cap' b' n x').figure :=
  recolour_comp (recolour_cycleWord hcap h hb n .unit .unit x x' hx)
    (recolour_struct_of_eq (wordRow_mapRow φ l n .unit) (linkRow_mapRow φ l n) _ _)

/-! ### Columns and closings -/

omit [MonoidalCategory C'] [RigidCategory C'] [MonoidalCategory C] [RigidCategory C] in
/-- Part of a figure with other colours. -/
theorem recolour_sep (P : ℝ × ℝ × ℝ → Prop) (T : Figure C') :
    (({z ∈ (recolour φ ψ T).1 | P z.1}, (recolour φ ψ T).2) : Figure C) =
      recolour φ ψ ({z ∈ T.1 | P z.1}, T.2) :=
  Prod.ext (image_inter_preimage (fun z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C' =>
    (z.1, z.2.1, z.2.2.1, φ z.2.2.2)) T.1 {z | P z.1}).symm rfl

variable {X Y : FreeMonoidalCategory (C' × Bool)}

/-- The figure of a column with other colours. -/
theorem recolour_columnFigure {E : RibbonDiagramB C (mapRow φ X) (mapRow φ Y)}
    {E' : RibbonDiagramB C' X Y} (h : E.figure = recolour φ ψ E'.figure) :
    Spanning.columnFigure E = recolour φ ψ (Spanning.columnFigure E') := by
  have hX : (boundary (mapRow φ X)).cylinder = recolour φ ψ (boundary X).cylinder :=
    recolour_id φ ψ X
  have hY : (boundary (mapRow φ Y)).cylinder = recolour φ ψ (boundary Y).cylinder :=
    recolour_id φ ψ Y
  refine Prod.ext ?_ (congrArg (fun F : Figure C => F.2) h :)
  have e := congrArg Prod.fst (recolour_sep (φ := φ) (ψ := ψ) (· ∈ Spanning.columnSlab)
    ((boundary X).cylinder.map (Spanning.shift (-1)) ⊔ E'.figure ⊔
      (boundary Y).cylinder.map (Spanning.shift 1)))
  rw [recolour_sup, recolour_sup, recolour_map, recolour_map, ← hX, ← hY, ← h] at e
  exact e

/-- The figure of a word on straight ribbons with other colours. -/
theorem recolour_footedFigure {Y' : FreeMonoidalCategory (C × Bool)}
    {E : RibbonDiagramB C (mapRow φ X) Y'} {E' : RibbonDiagramB C' X Y}
    (h : E.figure = recolour φ ψ E'.figure) :
    footedFigure E = recolour φ ψ (footedFigure E') := by
  have hX : (boundary (mapRow φ X)).cylinder = recolour φ ψ (boundary X).cylinder :=
    recolour_id φ ψ X
  refine Prod.ext ?_ (congrArg (fun F : Figure C => F.2) h :)
  have e := congrArg Prod.fst (recolour_sep (φ := φ) (ψ := ψ) (fun p => -18 < p.2.2)
    ((boundary X).cylinder.map (fun p => (p.1, p.2.1, 18 * p.2.2 - 18)) ⊔ E'.figure))
  rw [recolour_sup, recolour_map, ← hX, ← h] at e
  exact e

end DGGPR

end
