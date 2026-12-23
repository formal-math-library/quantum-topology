import Canon.CobordismGeneral.Values.Proofs.StepPath.SaddleModel
import Canon.CobordismProgram.Host.Proofs.LevelLabels

/-!
# Maps of parts given by saddles of the plane of times, in a host

A planar function on intervals over an index in `j + 3` directions gives a map of a part of that
index with parameters into the bordisms of index at most `c + 1`, when on the labelled faces of the
part it is a planar model whose critical points are saddles, positive on a vector killed by the
covector of the label. So moving such data gives paths of maps of the part. This is shown here in
the classes of a host, for models level in the last coordinate.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix Canon Canon.Bordism HigherCat

open CobordismLow CobordismGeneral.Generation

open CobordismLow.Local (insertParam)

noncomputable section

open CobordismGeneral CobordismGeneral.Values

namespace CobordismProgram

namespace Host

variable [Host]

variable {j c : ℕ} {P : Type} [TopologicalSpace P] {k : Fin (j + 3) → SimplexCategory}
  (s : LowerSet (Local.Face 1 k)) (E : MovingGrid P fun r ↦ (k r).len) (q : Coord 2 × P → ℝ)
  (w : C(P, Coord 2)) (B : C(P, FramingSpace (c + 2) (j + 3)))

variable {s E q w B}

namespace IsSaddleModel

variable (h : IsSaddleModel s E q w B)

variable [T2Space P] (tag : C(Coord (j + 3) × P, Fin (j + 3) → Coord (j + 3)))
  (htag : ∀ x (l : Fin (c + 1)) (hl : (l : ℕ) < j + 3), tag x ⟨l, hl⟩ =
    Fin.append (fun i : Fin c ↦ (B x.2).1 (Fin.castAdd 2 i))
      (fun _ : Fin 1 ↦ planeVector (B x.2).1 (w x.2)) l)
  (hB : ∀ p i l, (B p).1 i ⬝ᵥ (B p).1 l = if i = l then 1 else 0)
  (hBl : IsLevelFraming B) (htagl : IsLevelLabel tag)

variable {S : SSet.{0}} (Rd : DimensionOne.SimplexReading S P)

/-- **The map of the part with parameters.** -/
def map : (Local.part s).toDiagram ⋙ tensorRight S ⟶ (filtration (j + 2) (c + 2)).toDiagram :=
  Local.Sub.lift
    (profileMap tag (Local.part s).ι (fun x ↦ h.isProfileModel x.1 x.2) Rd)
    (filtration (j + 2) (c + 2))
    fun y ↦ Host.profile _ hBl htagl (Rd.read y.2)
      (h.hasCriticalPointsIn tag htag hB y.1.1 y.1.2 (Rd.read y.2))

/-- A simplex of the map is the family of the model. -/
theorem map_app {d : Local.Index (j + 3)} {l : SimplexCategoryᵒᵖ}
    (y : (((Local.part s).toDiagram ⋙ tensorRight S).obj d).obj l) :
    ((((IsSaddleModel.map h tag htag hB hBl htagl Rd).app d).app l y).1 :
      StructuredFamily (fieldStructure (labelType (j + 3))) _ _ _) =
      (h.isProfileModel y.1.1 y.1.2).family tag.continuous.continuousOn (Rd.read y.2)
        (a := l.unop) :=
  rfl

variable {P' : Type} [TopologicalSpace P'] [T2Space P'] {E' : MovingGrid P' fun r ↦ (k r).len}
  {q' : Coord 2 × P' → ℝ} {w' : C(P', Coord 2)} {B' : C(P', FramingSpace (c + 2) (j + 3))}

/-- **Equal data at two parameters give one map.** -/
theorem map_congr (h' : IsSaddleModel s E' q' w' B')
    (tag' : C(Coord (j + 3) × P', Fin (j + 3) → Coord (j + 3)))
    (htagw : ∀ x (l : Fin (c + 1)) (hl : (l : ℕ) < j + 3), tag' x ⟨l, hl⟩ =
      Fin.append (fun i : Fin c ↦ (B' x.2).1 (Fin.castAdd 2 i))
        (fun _ : Fin 1 ↦ planeVector (B' x.2).1 (w' x.2)) l)
    (hB' : ∀ p i l, (B' p).1 i ⬝ᵥ (B' p).1 l = if i = l then 1 else 0)
    {hBl' : IsLevelFraming B'} {htagl' : IsLevelLabel tag'} {S' : SSet.{0}}
    (Rd' : DimensionOne.SimplexReading S' P') {t : S _⦋0⦌} {t' : S' _⦋0⦌} {p : P} {p' : P'}
    (ht : ∀ x, Rd.read t x = p) (ht' : ∀ x, Rd'.read t' x = p')
    (hE : ∀ r x, E.lo r x p = E'.lo r x p' ∧ E.hi r x p = E'.hi r x p')
    (hq : ∀ z, q (z, p) = q' (z, p')) (hBp : B p = B' p')
    (htag' : ∀ u, tag (u, p) = tag' (u, p')) :
    insertParam _ t ≫ IsSaddleModel.map h tag htag hB hBl htagl Rd = insertParam _ t' ≫
        IsSaddleModel.map h' tag' htagw hB' hBl' htagl' Rd' := by
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  refine Subtype.ext (h.family_congr tag h' tag' hE hq hBp htag' z.1 z.2 _ _ (fun x ↦ ?_)
    fun x ↦ ?_)
  · exact (congrArg (fun f : C(_, P) ↦ f x)
      (Rd.read_map (SimplexCategory.const l.unop ⦋0⦌ 0).op t)).trans (ht _)
  · exact (congrArg (fun f : C(_, P') ↦ f x)
      (Rd'.read_map (SimplexCategory.const l.unop ⦋0⦌ 0).op t')).trans (ht' _)

/-- **The map with the label of the saddle.** -/
def saddleMap : (Local.part s).toDiagram ⋙ tensorRight S ⟶ (filtration (j + 2) (c + 2)).toDiagram :=
  IsSaddleModel.map h (Generation.saddleLabel B w) (Generation.saddleLabel_apply B w) hB hBl
    (hBl.isLevelLabel_saddleLabel w) Rd

/-- With the labels of the saddles only the covectors at the two parameters matter. -/
theorem saddleMap_congr (h' : IsSaddleModel s E' q' w' B')
    (hB' : ∀ p i l, (B' p).1 i ⬝ᵥ (B' p).1 l = if i = l then 1 else 0)
    {hBl' : IsLevelFraming B'} {S' : SSet.{0}}
    (Rd' : DimensionOne.SimplexReading S' P') {t : S _⦋0⦌} {t' : S' _⦋0⦌} {p : P} {p' : P'}
    (ht : ∀ x, Rd.read t x = p) (ht' : ∀ x, Rd'.read t' x = p')
    (hE : ∀ r x, E.lo r x p = E'.lo r x p' ∧ E.hi r x p = E'.hi r x p')
    (hq : ∀ z, q (z, p) = q' (z, p')) (hBp : B p = B' p') (hwp : w p = w' p') :
    insertParam _ t ≫ IsSaddleModel.saddleMap h hB hBl Rd = insertParam _ t' ≫
        IsSaddleModel.saddleMap h' hB' hBl' Rd' :=
  IsSaddleModel.map_congr h _ _ hB hBl (hBl.isLevelLabel_saddleLabel w) Rd h' _ _ hB' (hBl' := hBl')
      (htagl' := hBl'.isLevelLabel_saddleLabel w') Rd' ht ht' hE hq hBp fun u ↦ funext fun i ↦ by
    simp [Generation.saddleLabel, hBp, hwp]

end IsSaddleModel

end Host

end CobordismProgram
