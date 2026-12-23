import Canon.DGGPR.StateSpace.Proofs.Forms.KindTurn
import Canon.Lemmas.DGGPR.Bichrome.BlueLift

/-!
# The last word is blue

When all red cycles of a word have turned blue, the word is a graph with colours in the category.

## Main results

* `DGGPR.figure_read_kindGraph`: the last word, read at any label, is a blue graph.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB FieldTheoryResults.DGGPR DGGPR.StateSpace
  Canon.SpinTQFT
open LatticeConjectures.Skein (figure_mapDiagram mapDiagram mapFigure mapFigure_image
  mapSpaceFigure)
open RibbonDiagramB (obj)

universe v u

noncomputable section

namespace DGGPR

open LabelColour

attribute [local instance] TensorCat.evaluationBraided

variable {C : Type u} [Category.{v} C]

/-- Families read at one index for all labels are blue. -/
theorem mapFigure_relabel_const {K : Type u} (a : K) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (T : BordismFigure (Discrete K ⥤ C) X) :
    mapFigure (relabel fun _ : C => a) T =
      BordismFigure.blue (mapFigure ((evaluation (Discrete K) C).obj ⟨a⟩) T) := by
  refine Prod.ext ((image_congr fun z _ => ?_).trans (image_image _ _ _).symm)
    ((image_congr fun w _ => ?_).trans (image_image _ _ _).symm)
  · have e : (relabel fun _ : C => a).obj z.2.2.2 =
        BichromeColour.blue (((evaluation (Discrete K) C).obj ⟨a⟩).obj z.2.2.2) :=
      Discrete.functor_ext fun _ => rfl
    rw [e]
  · exact Prod.ext rfl (discreteArrow_ext fun _ => rfl)

variable [Preadditive C] [MonoidalCategory C] [BraidedCategory C]
  [RigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {F : C} (i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F) {A G : C} {g : ℕ}

/-- **The last word is blue.** -/
theorem figure_read_kindGraph {δ : ℝ}
    {cap : RibbonDiagramB (LabelColour (Fin (g + 1)) C)
      (guideRow (.of (blue A, true)) (.of (blue A, false))) .unit}
    (f : 𝟙_ C ⊗ A ⟶ ((Gᘁ : C) ⊗ G) ⊗ A) (x : obj (blueRow F (g + 1) .unit) ⟶ 𝟙_ C)
    {T : CobordismGraph (S := ((rowSitePair g).site false A).surface.labelled (Fin (g + 1) → C))
      (S' := DecoratedSurface.empty.labelled (Fin (g + 1) → C)) (Complement.bordism g)}
    (hT : T.figure = kindFigure i cap f x (g + 1) (Shrink.half true) δ)
    {P : CobordismGraph (S := ((rowSitePair g).site false A).surface)
      (S' := DecoratedSurface.empty) (Complement.bordism g)}
    (hP : P.figure = wordFigure i (L := .of (A, true)) (R := .of (A, false))
      (mapDiagram (isRecolouring_evaluation (θ := θ) ⟨fun _ : Fin (g + 1) => G⟩) cap) g
      (Shrink.half true) δ (linkLoops g) x fun _ => ⟨G, .coupon (FreeMonoidalCategory.unit.tensor
        (.of (A, true))) ((cyclePair G).tensor (.of (A, true))) f⟩) :
    ((⟨_, T, 0⟩ : DecoratedCobordism
      (((rowSitePair g).site false A).surface.labelled (Fin (g + 1) → C))
        (DecoratedSurface.empty.labelled (Fin (g + 1) → C))).read
          fun X => turnedLabel G (g + 1) fun _ => X).graph.figure = P.blue.figure := by
  let K := Fin (g + 1) → C
  let E := (evaluation (Discrete K) C).obj ⟨fun _ => G⟩
  rw [show (fun X => turnedLabel G (g + 1) fun _ => X : C → K) = fun _ _ => G from
    funext fun X => funext fun j => if_pos j.2]
  refine (DecoratedCobordism.figure_read (⟨_, T, 0⟩ : DecoratedCobordism
    (((rowSitePair g).site false A).surface.labelled K) (DecoratedSurface.empty.labelled K))
      fun _ _ => G).trans ((mapFigure_relabel_const (fun _ : Fin (g + 1) => G) T.figure).trans ?_)
  rw [P.figure_blue, hT, hP]
  refine congrArg BordismFigure.blue ?_
  refine (mapFigure_image E _ _).trans (congrArg (Figure.image _ _) ?_)
  let b' : ∀ j, RibbonDiagramB (LabelColour (Fin (g + 1)) C)
      (FreeMonoidalCategory.unit.tensor (.of (blue A, true)))
      ((cyclePair (red C (Fin.ofNat (g + 1) j))).tensor (.of (blue A, true))) := fun j =>
    .coupon _ _ (turnCoupon (Fin.ofNat (g + 1) j) f)
  have hword : footedFigure (linkedWord i (L := .of (A, true)) (R := .of (A, false))
      (mapDiagram (isRecolouring_evaluation (θ := θ) ⟨fun _ : Fin (g + 1) => G⟩) cap)
      (c := fun _ => G) (fun _ => .coupon (FreeMonoidalCategory.unit.tensor (.of (A, true)))
        ((cyclePair G).tensor (.of (A, true))) f) (g + 1) x) =
      mapSpaceFigure E (footedFigure (linkedWord (leg i) cap b' (g + 1) (blueCoupon x))) := by
    refine recolour_footedFigure (φ := E.obj) (ψ := E.mapArrow.obj)
      (X := (FreeMonoidalCategory.unit.tensor .unit).tensor
        (guideRow (.of (blue A, true)) (.of (blue A, false))))
      (recolour_linkedWord (φ := E.obj) (ψ := E.mapArrow.obj) (i' := leg i)
        (L := .of (blue A, true)) (R := .of (blue A, false))
        (l := fun j => red C (Fin.ofNat (g + 1) j))
        (figure_mapDiagram _ cap) (fun j => ?_) (fun j => ?_) (g + 1) x (blueCoupon x) ?_)
    · rfl
    · exact recolour_coupon E.obj E.mapArrow.obj
        (X := FreeMonoidalCategory.unit.tensor (.of (blue A, true)))
        (Y := (cyclePair (red C (Fin.ofNat (g + 1) j))).tensor (.of (blue A, true)))
        (arrow_turnCoupon (Fin.ofNat (g + 1) j) f rfl).symm
    · exact (arrow_blueCoupon x ⟨fun _ => G⟩).symm
  have hb : linkedWord (leg i) cap (turnedPieces f (g + 1)) (g + 1) (blueCoupon x) =
      linkedWord (leg i) cap b' (g + 1) (blueCoupon x) :=
    congrArg (RibbonDiagramB.comp · _) (cycleWord_congr (leg i) cap (g + 1)
      (fun j hj => if_pos hj) .unit .unit (blueCoupon x))
  refine (recolour_sup E.obj E.mapArrow.obj _ _).trans (congrArg₂ (· ⊔ ·)
    ((recolour_map E.obj E.mapArrow.obj _ _).trans (congrArg (Figure.map (wordPlace g δ)) ?_))
      (Prod.ext (Set.ext fun z => ?_) (image_empty _)))
  · exact (congrArg (fun W => mapSpaceFigure E (footedFigure W)) hb).trans hword.symm
  · constructor
    · rintro ⟨z, ⟨j, hj, hz, e⟩, rfl⟩
      exact ⟨j, hj, hz, congrArg E.obj e⟩
    · rintro ⟨j, hj, hz, e⟩
      exact ⟨(z.1, z.2.1, z.2.2.1, red C (Fin.ofNat (g + 1) j)), ⟨j, hj, hz, rfl⟩,
        Prod.ext rfl (Prod.ext rfl (Prod.ext rfl e.symm))⟩

end DGGPR

end
