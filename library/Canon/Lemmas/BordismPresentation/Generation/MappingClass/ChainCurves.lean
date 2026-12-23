/-
The curves of the handles of a standard closed component of a built input.
-/
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.AxisCurves
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.HandleTower
import Canon.Lemmas.BordismPresentation.Generation.MappingClass.Realised
import Canon.Lemmas.BordismPresentation.Generation.NormalForm.ClosedStandard
import Canon.Lemmas.BordismPresentation.Model.Build
import Canon.Lemmas.BordismPresentation.Presentation.ModelOfData

/-!
# The curves on the standard closed components

The value of `e ∘ T^g ∘ u` is a tower of `g` handles, each the reversed pants followed by the
pants, closed by the two discs.  The meridian and the longitude of one handle, and a curve in the
junction of two neighbouring handles, give the curves of all the handles.

## Main definitions

* `BordismPresentation.Generation.handlesPiece I g i`: the `i`-th handle of the value of `T^g`.
* `BordismPresentation.Generation.componentHandle I g i`: the `i`-th handle of the component.
* `BordismPresentation.Generation.componentMeridian`, `componentLongitude`: its axis curves.

## Main results

* `BordismPresentation.Generation.exists_isHandleCurves_component`: the curves.
* `BordismPresentation.Generation.exists_isHandleCurves_axis`: with the axis curves of the pants.
-/

open Set Topology Surface
open scoped Manifold ContDiff
open CategoryTheory Bicategory BordismB
open BordismPresentation.Model

noncomputable section

namespace BordismPresentation.Generation

variable (I : BuildInput)

/-- The bordism of one handle: the reversed pants followed by the pants. -/
abbrev handleBordism : BordismB circle circle :=
  glue (BordismB.reverse I.mul) I.mul

/-- The value of `T^g`. -/
abbrev handlesValue (g : ℕ) : BordismB circle circle :=
  valueBordism (fun _ => I.data.obj) (dataHom I.data) (handles.{0} g)

/-- The `i`-th handle of the value of `T^g`, counted from the incoming end. -/
def handlesPiece : ∀ g, Fin g → (handleBordism I).carrier →
    (handlesValue I g).carrier
  | 0 => fun i => i.elim0
  | g + 1 => Fin.cases
      (glueL (handleBordism I) (handlesValue I g))
      fun i => glueR (handleBordism I)
        (handlesValue I g) ∘ handlesPiece g i

/-- The `i`-th handle of the standard closed component with `g` handles. -/
def componentHandle (g : ℕ) (i : Fin g) : (handleBordism I).carrier →
    (valueBordism (fun _ => I.data.obj) (dataHom I.data) (closedComponentSentence.{0} g)).carrier :=
  glueR I.unit _ ∘ glueL (handlesValue I g)
    (BordismB.reverse I.unit) ∘ handlesPiece I g i

/-- The value of `T^g` is the tower of `g` handles. -/
theorem valueBordism_handles : ∀ g,
    handlesValue I g = handleTower (handleBordism I) (handlesValue I 0) g ∧
      HEq (handlesPiece I g)
        (towerPiece (handleBordism I) (handlesValue I 0) g)
  | 0 => ⟨rfl, HEq.rfl⟩
  | g + 1 => by
    have step : ∀ (X : BordismB circle circle) (F : Fin g → (handleBordism I).carrier → X.carrier),
        X = handleTower (handleBordism I)
          (handlesValue I 0) g →
        HEq F (towerPiece (handleBordism I)
          (handlesValue I 0) g) →
        glue (handleBordism I) X = handleTower (handleBordism I)
            (handlesValue I 0) (g + 1) ∧
          HEq (Fin.cases (motive := fun _ => (handleBordism I).carrier →
              (glue (handleBordism I) X).carrier) (glueL (handleBordism I) X)
              fun i => glueR (handleBordism I) X ∘ F i)
            (towerPiece (handleBordism I)
              (handlesValue I 0) (g + 1)) := by
      rintro _ _ rfl h
      obtain rfl := eq_of_heq h
      exact ⟨rfl, HEq.rfl⟩
    exact step _ _ (valueBordism_handles g).1 (valueBordism_handles g).2

variable {I}

/-- **The curves of the handles of a standard closed component.**  A meridian and a longitude of
one handle and a curve in the junction which crosses both halves of the longitude once and misses
those of the meridian give the curves of all the handles. -/
theorem exists_isHandleCurves_component {g : ℕ} {c d : Set (handleBordism I).carrier}
    {v : Set (glue I.mul (BordismB.reverse I.mul)).carrier} (hc : IsSimpleClosedCurve c)
    (hd : IsSimpleClosedCurve d) (hv : IsSimpleClosedCurve v)
    (hci : ∀ w ∈ c, (𝓡∂ 2).IsInteriorPoint w) (hdi : ∀ w ∈ d, (𝓡∂ 2).IsInteriorPoint w)
    (hvi : ∀ w ∈ v, (𝓡∂ 2).IsInteriorPoint w) (hcd : CrossOnce c d)
    (hvP : CrossOnce (glueL I.mul (BordismB.reverse I.mul) ''
      (glueR (BordismB.reverse I.mul) I.mul ⁻¹' d)) v)
    (hvQ : CrossOnce v (glueR I.mul (BordismB.reverse I.mul) ''
      (glueL (BordismB.reverse I.mul) I.mul ⁻¹' d)))
    (hcP : Disjoint v (glueL I.mul (BordismB.reverse I.mul) ''
      (glueR (BordismB.reverse I.mul) I.mul ⁻¹' c)))
    (hcQ : Disjoint v (glueR I.mul (BordismB.reverse I.mul) ''
      (glueL (BordismB.reverse I.mul) I.mul ⁻¹' c))) :
    ∃ v' : ℕ → Set (valueBordism (fun _ => I.data.obj) (dataHom I.data)
        (closedComponentSentence.{0} g)).carrier,
      (∀ i j : Fin g, (i : ℕ) + 1 = j → ∃ f,
        IsInteriorPiece (glue I.mul (BordismB.reverse I.mul))
          (valueBordism (fun _ => I.data.obj) (dataHom I.data) (closedComponentSentence g)) f ∧
        (∀ p, f (glueL I.mul (BordismB.reverse I.mul) p) =
          componentHandle I g i (glueR (BordismB.reverse I.mul) I.mul p)) ∧
        (∀ q, f (glueR I.mul (BordismB.reverse I.mul) q) =
          componentHandle I g j (glueL (BordismB.reverse I.mul) I.mul q)) ∧
        v' i = f '' v) ∧
      IsHandleCurves g (fun i => ⋃ hi : i < g, componentHandle I g ⟨i, hi⟩ '' c)
        (fun i => ⋃ hi : i < g, componentHandle I g ⟨i, hi⟩ '' d) v' := by
  have step : ∀ (X : BordismB circle circle) (F : Fin g → (handleBordism I).carrier → X.carrier),
      X = handleTower (handleBordism I)
        (handlesValue I 0) g →
      HEq F (towerPiece (handleBordism I)
        (handlesValue I 0) g) →
      ∃ v' : ℕ → Set (glue I.unit (glue X (BordismB.reverse I.unit))).carrier,
        (∀ i j : Fin g, (i : ℕ) + 1 = j → ∃ f,
          IsInteriorPiece (glue I.mul (BordismB.reverse I.mul)) _ f ∧
          (∀ p, f (glueL I.mul (BordismB.reverse I.mul) p) =
            glueR I.unit _ (glueL X (BordismB.reverse I.unit)
              (F i (glueR (BordismB.reverse I.mul) I.mul p)))) ∧
          (∀ q, f (glueR I.mul (BordismB.reverse I.mul) q) =
            glueR I.unit _ (glueL X (BordismB.reverse I.unit)
              (F j (glueL (BordismB.reverse I.mul) I.mul q)))) ∧
          v' i = f '' v) ∧
        IsHandleCurves g
          (fun i => ⋃ hi : i < g,
            (glueR I.unit _ ∘ glueL X (BordismB.reverse I.unit) ∘ F ⟨i, hi⟩) '' c)
          (fun i => ⋃ hi : i < g,
            (glueR I.unit _ ∘ glueL X (BordismB.reverse I.unit) ∘ F ⟨i, hi⟩) '' d) v' := by
    rintro _ _ rfl h
    obtain rfl := eq_of_heq h
    exact exists_isHandleCurves (C := handlesValue I 0) (Q := BordismB.reverse I.mul)
      (P := I.mul) I.unit
      (BordismB.reverse I.unit) hc hd hv hci hdi hvi hcd hvP hvQ hcP hcQ
  exact step _ _ (valueBordism_handles I g).1 (valueBordism_handles I g).2

/-- The meridians of the handles of the component, at height `t`. -/
def componentMeridian (t : ℝ) (g i : ℕ) :
    Set (valueBordism (fun _ => I.data.obj) (dataHom I.data)
      (closedComponentSentence.{0} g)).carrier :=
  ⋃ hi : i < g, componentHandle I g ⟨i, hi⟩ '' handleMeridian (W := I.mul) t

/-- The longitudes of the handles of the component, for a planar model `ι` of the pants. -/
def componentLongitude (ι : I.mul.carrier → ℂ) (g i : ℕ) :
    Set (valueBordism (fun _ => I.data.obj) (dataHom I.data)
      (closedComponentSentence.{0} g)).carrier :=
  ⋃ hi : i < g, componentHandle I g ⟨i, hi⟩ '' handleLongitude (W := I.mul) ι

/-- **The chain on a standard closed component**: the meridians, the longitudes and the images of
a curve `v` in the junction of two handles. -/
theorem exists_isHandleCurves_axis {ι : I.mul.carrier → ℂ}
    (hW : IsStandardPants (I.mul : BordismB (circle.sum circle) circle) ι) {t : ℝ} (ht : 0 < t)
    {g : ℕ} {v : Set (glue I.mul (BordismB.reverse I.mul)).carrier} (hv : IsSimpleClosedCurve v)
    (hvi : ∀ w ∈ v, (𝓡∂ 2).IsInteriorPoint w)
    (hvP : CrossOnce (glueL I.mul (BordismB.reverse I.mul) '' legArc ι) v)
    (hvQ : CrossOnce v (glueR I.mul (BordismB.reverse I.mul) '' legArc ι))
    (hvt : Disjoint v (glueR I.mul (BordismB.reverse I.mul) '' legLevel (W := I.mul) t)) :
    ∃ v' : ℕ → Set (valueBordism (fun _ => I.data.obj) (dataHom I.data)
        (closedComponentSentence.{0} g)).carrier,
      (∀ i j : Fin g, (i : ℕ) + 1 = j → ∃ f,
        IsInteriorPiece (glue I.mul (BordismB.reverse I.mul))
          (valueBordism (fun _ => I.data.obj) (dataHom I.data) (closedComponentSentence g)) f ∧
        (∀ p, f (glueL I.mul (BordismB.reverse I.mul) p) =
          componentHandle I g i (glueR (BordismB.reverse I.mul) I.mul p)) ∧
        (∀ q, f (glueR I.mul (BordismB.reverse I.mul) q) =
          componentHandle I g j (glueL (BordismB.reverse I.mul) I.mul q)) ∧
        v' i = f '' v) ∧
      IsHandleCurves g (componentMeridian t g) (componentLongitude ι g) v' := by
  refine exists_isHandleCurves_component isSimpleClosedCurve_handleMeridian
    (isSimpleClosedCurve_handleLongitude hW) hv (isInteriorPoint_handleMeridian ht)
    (isInteriorPoint_handleLongitude hW) hvi (crossOnce_handle hW ht) ?_ ?_ ?_ ?_
  · exact (congrArg (fun s => CrossOnce (glueL I.mul (BordismB.reverse I.mul) '' s) v)
      preimage_glueR_handleLongitude).mpr hvP
  · exact (congrArg (fun s => CrossOnce v (glueR I.mul (BordismB.reverse I.mul) '' s))
      preimage_glueL_handleLongitude).mpr hvQ
  · exact (congrArg (fun s => Disjoint v (glueL I.mul (BordismB.reverse I.mul) '' s))
      (preimage_glueR_handleMeridian ht)).mpr (by simp)
  · exact (congrArg (fun s => Disjoint v (glueR I.mul (BordismB.reverse I.mul) '' s))
      (preimage_glueL_handleMeridian t)).mpr hvt

end BordismPresentation.Generation
