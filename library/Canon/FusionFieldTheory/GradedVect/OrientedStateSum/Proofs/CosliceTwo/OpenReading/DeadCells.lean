/-
Cells of surfaces which factor through a zero object.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ValuesMap
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Handles.NullHoms
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.Normalisation.SphereCut

/-!
# Dead cells of surfaces

A family is dead at two vertices when its cell there is null in the category of 1-morphisms.
Restricted families are dead at two vertices when the family is at their images; the long cell of
three vertices is dead when one of the short ones is; at one vertex the cell is invertible, so it
is dead only when the circle is zero; and the image of a family is dead when the image of its cell
is null.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.SquareValues.IsDead`: **dead cells.**
* `FusionFieldTheory.CosliceTwo.SquareValues.isDead_comap_iff`: restricted families.
* `FusionFieldTheory.CosliceTwo.SquareValues.IsDead.triangle`: **three vertices.**
* `FusionFieldTheory.CosliceTwo.SquareValues.isDead_self_iff`: one vertex.
* `FusionFieldTheory.CosliceTwo.SquareValues.isDead_map_iff`: **image families.**
-/

open CategoryTheory CategoryTheory.Limits Bicategory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.Bridge CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.Codiagonal (pairIndex pairHom IsBelow)
open scoped CategoryTheory.Bicategory

noncomputable section

namespace FusionFieldTheory.CosliceTwo

open FusionFieldTheory.Handles (IsNullHom)

/-- Whiskering before a null 2-morphism gives a null 2-morphism. -/
def WhiskersNull (B : Type*) [Bicategory B] : Prop :=
  ∀ {a b o : B} (p : a ⟶ b) {g g' : b ⟶ o} {θ : g ⟶ g'}, IsNullHom θ → IsNullHom (p ◁ θ)

/-- An isomorphism after a 2-morphism does not matter for being null. -/
theorem isNullHom_comp_isIso_iff {C : Type*} [Category C] {X Y W : C} {f : X ⟶ Y} (g : Y ⟶ W)
    [IsIso g] : IsNullHom (f ≫ g) ↔ IsNullHom f :=
  ⟨fun h ↦ by simpa using h.comp (inv g), fun h ↦ h.comp g⟩

/-- Cells between edges with the same underlying edges are null together. -/
theorem isNullHom_iff_of_cell {W : SimplicialObject (SimplicialObject SSet.{0})} {S : Type}
    {σ : W _⦋0⦌ ⟶ discreteSpace S} {h : IsMarked σ} {a b o a' b' o' : MarkedBicat h} (ha : a = a')
    (hb : b = b') (ho : o = o') {fi : a ⟶ o} {t : a ⟶ b} {fj : b ⟶ o} {fi' : a' ⟶ o'}
    {t' : a' ⟶ b'} {fj' : b' ⟶ o'} (hi : fi.edge = fi'.edge) (ht : t.edge = t'.edge)
    (hj : fj.edge = fj'.edge) (α : fi ⟶ t ≫ fj) (β : fi' ⟶ t' ≫ fj')
    (e : (show fi.point ⟶ (compArr t fj).point from α) ≫
        eqToHom (point_compArr_congr ha hb ho ht hj) =
      eqToHom (congrArg HoPoint.mk hi) ≫ (show fi'.point ⟶ (compArr t' fj').point from β)) :
    IsNullHom α ↔ IsNullHom β := by
  subst ha hb ho
  obtain rfl := MarkedArr.ext' hi
  obtain rfl := MarkedArr.ext' ht
  obtain rfl := MarkedArr.ext' hj
  have e' : α = β := (Category.comp_id _).symm.trans (e.trans (Category.id_comp _))
  rw [e']

namespace SquareValues

variable {F Y : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} (V : SquareValues F Y) {N : ℕ}
  (hW : IsMarked (pinnedMark (stepSpace Y))) (D : RectangleData F ⦋N⦌)

/-- **Dead cells.** A family is dead at two vertices when the cell there is null. -/
def IsDead (i j : Fin (N + 1)) (hij : i ≤ j) : Prop :=
  IsNullHom (V.surfaceHom D hW i j hij)

variable {hW} {D}

/-- The cell between given objects and circles is null when the family is dead. -/
theorem isNullHom_surfaceHomAt_iff {a b o : MarkedBicat hW} {fi : a ⟶ o} {fj : b ⟶ o}
    {i j : Fin (N + 1)} (hij : i ≤ j) (ha : V.circleObj D i = a) (hb : V.circleObj D j = b)
    (ho : V.lastObj D = o) (hi : fi.edge = (V.circleArr (hW := hW) D i i le_rfl).edge)
    (hj : fj.edge = (V.circleArr (hW := hW) D j j le_rfl).edge) :
    IsNullHom (V.surfaceHomAt D i j hij ha hb ho hi hj) ↔ V.IsDead hW D i j hij := by
  subst ha hb ho
  obtain rfl := MarkedArr.ext' hi
  obtain rfl := MarkedArr.ext' hj
  have h : V.surfaceHomAt D i j hij rfl rfl rfl (fi := V.circleHom D hW i)
      (fj := V.circleHom D hW j) rfl rfl = V.surfaceHom D hW i j hij :=
    (Category.id_comp _).trans (Category.comp_id _)
  exact Iff.of_eq (congrArg IsNullHom h)

/-- **A restricted family is dead where the family is at the images.** -/
theorem isDead_comap_iff {M : ℕ} (φ : ⦋M⦌ ⟶ ⦋N⦌) (p q : Fin (M + 1)) (hpq : p ≤ q) :
    V.IsDead hW (D.comap φ) p q hpq ↔
      V.IsDead hW D (φ.toOrderHom p) (φ.toOrderHom q) (φ.toOrderHom.monotone hpq) := by
  obtain ⟨h, e⟩ := V.exists_surfaceHomAt_comap D φ p q hpq
    (fi := V.circleHom D hW (φ.toOrderHom p)) (fj := V.circleHom D hW (φ.toOrderHom q))
    (V.circleObj_comap D φ p) (V.circleObj_comap D φ q) (V.lastObj_comap D φ)
    (V.edge_circleArr_comap (hW := hW) D φ p p le_rfl).symm
    (V.edge_circleArr_comap (hW := hW) D φ q q le_rfl).symm rfl rfl rfl rfl rfl
  rw [← V.isNullHom_surfaceHomAt_iff (D := D.comap φ) hpq (V.circleObj_comap D φ p)
      (V.circleObj_comap D φ q) (V.lastObj_comap D φ)
      (V.edge_circleArr_comap (hW := hW) D φ p p le_rfl).symm
      (V.edge_circleArr_comap (hW := hW) D φ q q le_rfl).symm,
    ← V.isNullHom_surfaceHomAt_iff (D := D) (fi := V.circleHom D hW (φ.toOrderHom p))
      (fj := V.circleHom D hW (φ.toOrderHom q)) (φ.toOrderHom.monotone hpq) rfl rfl rfl rfl rfl,
    ← e]
  exact (@isNullHom_comp_isIso_iff _ _ _ _ _ _ _
    (eqToIso (congrArg (· ≫ V.circleHom D hW (φ.toOrderHom q)) h)).isIso_hom).symm

/-- **The long cell of three vertices is dead when one of the short ones is.** -/
theorem IsDead.triangle (hp : WhiskersNull (MarkedBicat hW)) {i j l : Fin (N + 1)} {hij : i ≤ j}
    {hjl : j ≤ l} [IsIso (V.moveSide (hW := hW) D j l i j hjl hij le_rfl)]
    (h : V.IsDead hW D i j hij ∨ V.IsDead hW D j l hjl) :
    V.IsDead hW D i l (hij.trans hjl) := by
  have e : IsNullHom (V.surfaceHom D hW i l (hij.trans hjl) ≫
      (V.triangleMove D i j l hij hjl).hom) := by
    rw [V.surfaceHom_triangleMove D i j l hij hjl]
    obtain h | h := h
    exacts [IsNullHom.comp h _, IsNullHom.comp_left (hp _ h) _]
  exact (isNullHom_comp_isIso_iff _).1 e

variable (hW D) in
/-- The move of a circle to its own vertex is invertible. -/
theorem isIso_moveCircle_self (i : Fin (N + 1)) :
    IsIso (V.moveCircle (hW := hW) D i i i le_rfl le_rfl) := by
  have hf : SimplexCategory.mkOfLe i i le_rfl =
      SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋N⦌ i :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ by fin_cases x <;> rfl))
  have h₀ : IsBelow (SimplexCategory.const ⦋0⦌ ⦋N⦌ i) (SimplexCategory.const ⦋1⦌ ⦋N⦌ i) :=
    isBelow_vertexLe fun _ ↦ le_rfl
  have hd := (V.rowPoint_congr D rfl hf rfl (fun _ y ↦ by fin_cases y <;> exact le_rfl) _).trans
    (V.rowMap_rowPoint D (SimplexCategory.σ (0 : Fin 1)) (𝟙 ⦋1⦌) _ _ h₀).symm
  unfold moveCircle rowCell
  obtain ⟨e, he⟩ := Extension.edgeHom_idle (hZ := hW.isPinned.segal 1) hd (p := ⟨_⟩) (q := ⟨_⟩)
    (V.rowEdge_end D (𝟙 ⦋1⦌) (SimplexCategory.mkOfLe i i le_rfl) _
      (fun _ y ↦ by fin_cases y <;> exact le_rfl) 0 (SimplexCategory.const_comp _ _ _) h₀)
    (V.rowEdge_end D (𝟙 ⦋1⦌) (SimplexCategory.mkOfLe i i le_rfl) _
      (fun _ y ↦ by fin_cases y <;> exact le_rfl) 1 (SimplexCategory.const_comp _ _ _) h₀)
  exact (congrArg IsIso he).mpr inferInstance

variable (hW D) in
/-- The cell of a vertex with itself is invertible. -/
theorem isIso_surfaceHom_self (i : Fin (N + 1)) : IsIso (V.surfaceHom D hW i i le_rfl) := by
  have := V.isIso_moveCircle_self hW D i
  have : IsIso (V.surfaceCell (hW := hW) D i i le_rfl) := by
    unfold surfaceCell
    refine @IsIso.comp_isIso _ _ _ _ _ _ _ (V.isIso_moveCircle_self hW D i) ?_
    unfold columnSquare SimplexFamily.squareCell
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (Iso.isIso_inv _) (Iso.isIso_hom _)
  exact (isoOfCell (f := V.circleHom D hW i)
    (g := V.sideHom D hW i i i le_rfl le_rfl ≫ V.circleHom D hW i)
    (@asIso _ _ _ _ (V.surfaceCell (hW := hW) D i i le_rfl) this)).isIso_hom

/-- **A family is dead at one vertex exactly when its circle there is zero.** -/
theorem isDead_self_iff (i : Fin (N + 1)) :
    V.IsDead hW D i i le_rfl ↔ IsZero (V.circleHom D hW i) :=
  have := V.isIso_surfaceHom_self hW D i
  ⟨fun h ↦ h.isZero_of_isIso, fun h ↦ ⟨_, h, 𝟙 _, _, Category.id_comp _⟩⟩

section Image

variable {F' Y' : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ SSet.{0}} {V' : SquareValues F' Y'} {φ : F ⟶ F'}
  {ψ : Y ⟶ Y'} {hr : ∀ a, IsSegalSpace ((stepSpace Y).obj a)}
  {hc : ∀ b, IsSegalSpace (stepSpace Y ⋙ (evaluation _ _).obj b)}
  {hr' : ∀ a, IsSegalSpace ((stepSpace Y').obj a)}
  {hc' : ∀ b, IsSegalSpace (stepSpace Y' ⋙ (evaluation _ _).obj b)}

/-- **The image of a family is dead exactly when the image of its cell is null.** -/
theorem isDead_map_iff (hV : IsCarried V V' φ ψ) (D : RectangleData F ⦋N⦌) (i j : Fin (N + 1))
    (hij : i ≤ j) :
    V'.IsDead (isMarked_pinned hr' hc') (D.map φ) i j hij ↔
      IsNullHom ((pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc').pseudofunctor.map₂
        (V.surfaceHom D (isMarked_pinned hr hc) i j hij)) := by
  let G := pinnedMarkMap (stepSpaceMap ψ) hr hc hr' hc'
  let t := V.sideHom D (isMarked_pinned hr hc) j i j hij le_rfl
  let fj := V.circleHom D (isMarked_pinned hr hc) j
  rw [← isNullHom_comp_isIso_iff (G.pseudofunctor.mapComp t fj).hom]
  exact (isNullHom_iff_of_cell (circleObj_map hV D i) (circleObj_map hV D j) (lastObj_map hV D)
    (edge_circleArr_map hV D i i le_rfl) (edge_sideArr_map hV D j i j hij le_rfl)
    (edge_circleArr_map hV D j j le_rfl) _ _
    ((Category.assoc _ _ _).trans (surfaceCell_map hV D i j hij))).symm

end Image

end SquareValues

end FusionFieldTheory.CosliceTwo
