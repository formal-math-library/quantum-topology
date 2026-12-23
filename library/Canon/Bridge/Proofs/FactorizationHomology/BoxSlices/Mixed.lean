import Canon.Bridge.Proofs.FactorizationHomology.BoxSlices.Cocones
import Canon.Bridge.Proofs.FactorizationHomology.BoxesIn.OpensDiagram
import Canon.Bridge.Proofs.InfinityCat.CommaSlice.Prisms

/-!
# Disjoint boxes and opens in one ordered set

Finite families of disjoint boxes of a set `L` and open subsets of `ℝⁿ` form one preordered set over
families of opens, a family being below an open that contains it. A map out of families of opens
gives one diagram on it, whose cone on the boxes inside an open is the cocone of the map there.

## Main definitions and results

* `FactorizationHomology.Mixed L`, `FactorizationHomology.Mixed.toOpenFam`
* `FactorizationHomology.mixedDiagram`
* `FactorizationHomology.boxesInCocone_eq_coneCylinder`
-/

universe u

open CategoryTheory MonoidalCategory Opposite TopologicalSpace Set
open InfinityCat InfinityCat.Rectification

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {L : Set (RnBox n)}

/-- Families of disjoint boxes of `L` and opens. -/
inductive Mixed (L : Set (RnBox n)) : Type
  /-- A family of disjoint boxes. -/
  | ofBoxes (s : BoxesIn L)
  /-- An open subset. -/
  | ofOpen (U : Opens (Fin n → ℝ))

namespace Mixed

/-- A family lies below the families it refines and the opens containing it; an open only below
larger opens. -/
protected def LE' : Mixed L → Mixed L → Prop
  | .ofBoxes s, .ofBoxes t => s ≤ t
  | .ofBoxes s, .ofOpen U => BoxesIn.span s ≤ U
  | .ofOpen _, .ofBoxes _ => False
  | .ofOpen U, .ofOpen V => U ≤ V

instance : Preorder (Mixed L) where
  le := Mixed.LE'
  le_refl
    | .ofBoxes s => le_refl s
    | .ofOpen U => le_refl U
  le_trans
    | .ofBoxes _, .ofBoxes _, .ofBoxes _ => fun h h' => le_trans (α := BoxesIn L) h h'
    | .ofBoxes _, .ofBoxes _, .ofOpen _ => fun h h' => le_trans (BoxesIn.span_mono h) h'
    | .ofBoxes _, .ofOpen _, .ofOpen _ => fun h h' => le_trans (α := Opens (Fin n → ℝ)) h h'
    | .ofOpen _, .ofOpen _, .ofOpen _ => fun h h' => le_trans (α := Opens (Fin n → ℝ)) h h'
    | _, .ofOpen _, .ofBoxes _ => fun _ (h' : False) => h'.elim
    | .ofOpen _, .ofBoxes _, _ => fun (h : False) => h.elim

/-- A family as boxes inside the whole space. -/
def wholeChoice (s : BoxesIn L) :
    ActiveBoxes L (OpenFam.single.obj (⊤ : Opens (ULift.{u} (Fin n → ℝ)))) :=
  fun _ => (BoxesIn.map (L' := boxesInside L (boundSet (⊤ : Opens (ULift.{u} (Fin n → ℝ)))))
    fun _ hb => ⟨hb, fun _ _ => trivial⟩).obj s

/-- The family of opens of a family of boxes or of an open. -/
def family : Mixed L → OpenFam (ULift.{u} (Fin n → ℝ))
  | .ofBoxes s => (BoxTuple.toOpenFam.{u} n).obj (ActiveBoxes.tuple
      (wholeChoice.{u} s))
  | .ofOpen U => (BoxesIn.singleOpen.{u} n).obj U

/-- All members of the family go to an open containing it. -/
def toOpen : ∀ (x : Mixed L) (U : Opens (Fin n → ℝ)), x ≤ .ofOpen U →
    (family.{u} x ⟶ family (L := L) (.ofOpen U))
  | .ofBoxes s, U, h => ⟨fun _ => some (0 : Fin 1), fun a _ _ => by
      obtain ⟨z, rfl⟩ := (ActiveBoxes.place
        (wholeChoice.{u} s)).surjective a
      show _ ≤ BoxesIn.liftOpens n U
      intro y hy
      have hy' : y.down ∈ (BoxesIn.span s : Set (Fin n → ℝ)) := by
        change y ∈ ((ActiveBoxes.tuple (wholeChoice.{u} s)).box
          (ActiveBoxes.place (wholeChoice.{u} s) z)).openSet at hy
        rw [ActiveBoxes.box_place] at hy
        exact mem_iUnion.2 ⟨z.2, hy⟩
      exact h hy',
    fun a a' _ _ _ hne => (ActiveBoxes.disjoint_tuple
      (wholeChoice.{u} s)
      (Subsingleton.elim (α := Fin 1) _ _) hne).preimage ULift.down⟩
  | .ofOpen V, U, h => (BoxesIn.singleOpen.{u} n).map (homOfLE h)

/-- The morphism of an inequality. -/
def hom : ∀ (x y : Mixed L), x ≤ y → (family.{u} x ⟶ family y)
  | .ofBoxes s, .ofBoxes t, h => (BoxTuple.toOpenFam.{u} n).map (ActiveBoxes.refine'
      (s := (wholeChoice.{u} s)) (t := (wholeChoice.{u} t)) (ActiveBoxes.le_def.2 fun _ => h))
  | x, .ofOpen U, h => toOpen x U h
  | .ofOpen _, .ofBoxes _, h => h.elim

variable (L)

/-- Families of boxes and opens as families of opens. -/
def toOpenFam : Mixed L ⥤ OpenFam (ULift.{u} (Fin n → ℝ)) where
  obj := family
  map {x y} f := hom x y (leOfHom f)
  map_id
    | .ofBoxes s => by
      show (BoxTuple.toOpenFam.{u} n).map _ = 𝟙 _
      exact (congrArg (fun φ => (BoxTuple.toOpens.{u} L).map (CommaMorphism.left φ))
        ((ActiveBoxes.toComma L (OpenFam.single.obj ⊤)).map_id (wholeChoice.{u} s))).trans
          ((BoxTuple.toOpenFam.{u} n).map_id _)
    | .ofOpen U => (BoxesIn.singleOpen.{u} n).map_id U
  map_comp {x y z} f g := by
      rcases x with s | U <;> rcases y with t | V <;> rcases z with r | W
      · show (BoxTuple.toOpenFam.{u} n).map _ = (BoxTuple.toOpenFam.{u} n).map _ ≫
          (BoxTuple.toOpenFam.{u} n).map _
        rw [← Functor.map_comp]
        exact congrArg (fun φ => (BoxTuple.toOpens.{u} L).map (CommaMorphism.left φ))
          ((ActiveBoxes.toComma L (OpenFam.single.obj
            (⊤ : Opens (ULift.{u} (Fin n → ℝ))))).map_comp
              (homOfLE (ActiveBoxes.le_def.2 fun _ => (leOfHom f :)) :
                (wholeChoice.{u} s) ⟶ (wholeChoice.{u} t))
              (homOfLE (ActiveBoxes.le_def.2 fun _ => (leOfHom g :)) :
                (wholeChoice.{u} t) ⟶ (wholeChoice.{u} r)))
      · exact Subtype.ext (funext fun _ => rfl)
      · exact (leOfHom g).elim
      · exact Subtype.ext (funext fun _ => rfl)
      · exact (leOfHom f).elim
      · exact (leOfHom f).elim
      · exact (leOfHom g).elim
      · exact Subtype.ext (funext fun _ => rfl)

/-- All members go to the whole space. -/
def toWhole : toOpenFam.{u} L ⟶ (Functor.const _).obj (family (L := L) (.ofOpen ⊤)) where
  app
    | .ofBoxes s => toOpen (.ofBoxes s) ⊤ (show BoxesIn.span s ≤ ⊤ from le_top)
    | .ofOpen U => toOpen (L := L) (.ofOpen U) ⊤ (show U ≤ ⊤ from le_top)
  naturality x y f := by
    rcases x with s | U <;> rcases y with t | V
    · exact Subtype.ext (funext fun _ => rfl)
    · exact Subtype.ext (funext fun _ => rfl)
    · exact (leOfHom f).elim
    · exact Subtype.ext (funext fun _ => rfl)

/-- The arrows to the index of one point. -/
def leg : toOpenFam.{u} L ⋙ openFamIndex _ ⟶
    (Functor.const _).obj ((openFamIndex _).obj (family (L := L) (.ofOpen ⊤))) :=
  Functor.whiskerRight (toWhole L) (openFamIndex _) ≫ (Functor.constComp _ _ _).hom

/-- The families inside an open. -/
def boxes (U : Set (Fin n → ℝ)) : BoxesIn (boxesInside L U) ⥤ Mixed L :=
  BoxesIn.map (fun _ hb => hb.1) ⋙ Monotone.functor (f := Mixed.ofBoxes) fun _ _ h => h

/-- The opens. -/
def opens : Opens (Fin n → ℝ) →o Mixed L :=
  ⟨Mixed.ofOpen, fun _ _ h => h⟩

variable {L}

/-- A family inside an open lies below it. -/
theorem boxes_le {U : Opens (Fin n → ℝ)} (s : BoxesIn (boxesInside L (U : Set (Fin n → ℝ)))) :
    (boxes L (U : Set (Fin n → ℝ))).obj s ≤ opens L U :=
  BoxesIn.span_le U s

end Mixed

open Canon.RelativeExtension
open scoped Simplicial

variable {V : SSet.{u}} {q : V ⟶ NFin.{u}}
  (b : nerve (OpenFam (ULift.{u} (Fin n → ℝ))) ⟶ elements q)
  (hb : (b ≫ elementsToRelativeNerve q) ≫ relativeNerveBase (straighten q) = OpenFam.proj _)

variable (n q) in
/-- The straightened value at one point. -/
abbrev oneValue : SSet.{u} :=
  (FinPtd.ofSegal.{u} ⋙ straighten q).obj
    ((openFamIndex _).obj ((BoxesIn.singleOpen.{u} n).obj ⊤))

variable (L)

/-- The diagram of a map on families of boxes and opens. -/
def mixedDiagram : SSet.uliftFunctor.{u, 0}.obj (nerve (Mixed L)) ⟶ oneValue n q :=
  sectionDiagram (openFamIndex _) (openSection b hb) (Mixed.toOpenFam L) (Mixed.leg L)

/-- The diagram of a map on single opens. -/
def valueDiagram : SSet.uliftFunctor.{u, 0}.obj (nerve (Opens (Fin n → ℝ))) ⟶ oneValue n q :=
  SSet.uliftFunctor.{u, 0}.map (nerveMap (Mixed.opens L).monotone.functor) ≫ mixedDiagram L b hb

/-- The cocone of a map on the disjoint boxes inside an open is the cone of its diagram. -/
theorem boxesInCocone_eq_coneCylinder (U : Opens (Fin n → ℝ)) :
    boxesInCocone L b hb (BoxesIn.liftOpens.{u} n U) =
      Canon.coneCylinder (mixedDiagram L b hb) (Mixed.boxes L (U : Set (Fin n → ℝ)))
        (d := Mixed.opens L U) Mixed.boxes_le := by
  show Canon.nerveCylinder.{u} _ ≫ sectionDiagram _ _ _ _ = Canon.nerveCylinder.{u} _ ≫
    sectionDiagram (openFamIndex _) (openSection b hb)
      (Canon.coneFunctor _ _ ⋙ Mixed.toOpenFam L) (Functor.whiskerLeft _ (Mixed.leg L))
  refine congrArg (Canon.nerveCylinder.{u} _ ≫ ·) (sectionDiagram_congr _ _ ?_ ?_)
  · refine CategoryTheory.Functor.hext (fun ⟨i, s⟩ => by fin_cases i <;> rfl) ?_
    rintro ⟨i, s⟩ ⟨j, t⟩ ⟨h, f⟩
    match i, j with
    | 0, 0 => exact heq_of_eq (Subtype.ext (funext fun _ => rfl))
    | 0, 1 => exact heq_of_eq (Subtype.ext (funext fun _ => congrArg some
        (Subsingleton.elim (α := Fin 1) _ _)))
    | 1, 0 => exact absurd (leOfHom h : (1 : Fin 2) ≤ 0) (by decide)
    | 1, 1 => exact heq_of_eq (Subtype.ext (funext fun _ => congrArg some
        (Subsingleton.elim (α := Fin 1) _ _)))
  · rintro ⟨i, s⟩
    fin_cases i
    · refine heq_of_eq ((Category.comp_id _).trans (Eq.trans ?_ (Category.comp_id _).symm))
      exact congrArg FinPtd.toSegal.map
        (funext fun _ => congrArg some (Subsingleton.elim (α := Fin 1) _ _))
    · refine heq_of_eq ((Category.comp_id _).trans (Eq.trans ?_ (Category.comp_id _).symm))
      exact congrArg FinPtd.toSegal.map
        (funext fun _ => congrArg some (Subsingleton.elim (α := Fin 1) _ _))

end FactorizationHomology

end
