import Canon.CobordismGeneral.Generation.Proofs.Legs.LineData
import Canon.CobordismGeneral.Generation.Proofs.Legs.StarChain

/-!
# Deformations of the star part by line data

Line data over each simplex times the interval, which agree on faces, deform the simplices into the
bordisms.  From the star part the deformation keeps the classes of the star part when the folds
have no critical point where the given one has none and descend where it does.

## Main definitions

* `CobordismGeneral.Generation.lineSweep`: the deformation.

## Main results

* `CobordismGeneral.Generation.IsLineData.family_comp_map`: naturality of the families.
* `CobordismGeneral.Generation.keepsStarClasses_lineSweep`: it keeps the classes.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat CobordismLow
open CobordismLow.Opens (fieldBord)
open CobordismLow.Sites (Sweep spanFold)

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral.Generation

/-- The families of line data are natural in the simplices of parameters. -/
theorem IsLineData.family_comp_map {P : Type} [TopologicalSpace P] [T2Space P] {j m : ℕ}
    {k : Fin (j + 2) → ℕ} {p : Fin (j + 2)} {X : LineData P k m p} (h : IsLineData X)
    {a b : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P)) (f : b ⟶ a) :
    h.family (g.comp (Canon.TopologicalSimplex.map f)) =
      (h.family g).reindex some (fun _ ↦ OrderHom.id) f :=
  Sites.labelled_comp_map _ _ g f

variable {j : ℕ} {p : Fin (j + 2)} {d : Local.Index (j + 2)} {K : SSet.{0}}
  {X : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, K.obj L → LineData
    (Canon.TopologicalSimplex L.unop.len × unitInterval) (fun r ↦ (d.2.unop r).len)
    (Bridge.toCanonGamma.obj d.1).card p}

/-- **The deformation by line data which agree on faces.** -/
def lineSweep (hX : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : K.obj L), IsLineData (X x))
    (hface : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L') (x : K.obj L),
      X (K.map f x) = (X x).comap ((Canon.TopologicalSimplex.map f.unop).prodMap
        (ContinuousMap.id unitInterval))) :
    Sweep K ((fieldBord (labelType (j + 2))).obj d) where
  value _ x b w := (hX x).family (a := ⦋b⦌) w
  map_value _ x b c α w := ((hX x).family_comp_map (a := ⦋b⦌) (b := ⦋c⦌) w α).symm
  value_map _ _ f x b w :=
    (((hX x).comap _).family_congr (hX (K.map f x)) (hface f x) (a := ⦋b⦌) w).trans
      ((hX x).family_comap _ w)

/-- **It keeps the classes of the star part** when the folds keep the sign of the slope. -/
theorem keepsStarClasses_lineSweep
    {X : ∀ ⦃L : SimplexCategoryᵒᵖ⦄, (starPart p (fun J : CriticalData (j + 1 + 1) ↦
        J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) d : SSet.{0}).obj L → LineData
      (Canon.TopologicalSimplex L.unop.len × unitInterval) (fun r ↦ (d.2.unop r).len)
      (Bridge.toCanonGamma.obj d.1).card p}
    (hX : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p (fun J : CriticalData (j + 1 + 1) ↦
        J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) d : SSet.{0}).obj L), IsLineData (X x))
    (hface : ∀ ⦃L L' : SimplexCategoryᵒᵖ⦄ (f : L ⟶ L')
      (x : (starPart p (fun J : CriticalData (j + 1 + 1) ↦
        J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) d : SSet.{0}).obj L),
      X ((starPart p _ d : SSet.{0}).map f x) = (X x).comap
        ((Canon.TopologicalSimplex.map f.unop).prodMap (ContinuousMap.id unitInterval)))
    (hrise : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p (fun J : CriticalData (j + 1 + 1) ↦
        J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) d : SSet.{0}).obj L) (q),
      (∀ Y ∈ (starChart x).foldSet q.1, deriv (fun y ↦ (starChart x).profile (y, q.1)) Y ≠ 0) →
        ∀ Y ∈ spanFold (lastTwoGrid (X x).grid) (X x).profile q,
          deriv (fun y ↦ (X x).profile (y, q)) Y ≠ 0)
    (hfall : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (x : (starPart p (fun J : CriticalData (j + 1 + 1) ↦
        J.IsAllowed ((p : ℕ) + 1) ∧ J.IsAxisSlope (p : ℕ)) d : SSet.{0}).obj L) (q),
      (∃ Y ∈ (starChart x).foldSet q.1, deriv (fun y ↦ (starChart x).profile (y, q.1)) Y < 0) →
        ∃ Y ∈ spanFold (lastTwoGrid (X x).grid) (X x).profile q,
          deriv (fun y ↦ (X x).profile (y, q)) Y < 0) :
    KeepsStarClasses (lineSweep hX hface) :=
  keepsStarClasses_of_charts (fun _ hJ ↦ hJ.1) fun L x C b w ↦ by
    obtain ⟨C', hf, hμ, -⟩ := (hX x).line.exists_birthChart (X x).label.continuous (X x).colour
      (a := ⦋b⦌) w (hX x).data
    refine ⟨(hX x).line.hasCriticalPointsIn_birthStep (X x).label.continuous (X x).colour w
      (hX x).data (hX x).birth, C',
      fun s ↦ ?_⟩
    have e : (fun Y ↦ C'.profile (Y, s)) = fun Y ↦ (X x).profile (Y, w s) :=
      funext fun Y ↦ hμ (Y, s)
    refine ⟨fun hno Y₀ hY₀ ↦ ((congrArg (fun f ↦ deriv f Y₀) e).trans_ne
      (hrise x (w s) (fun Y hY ↦
        ((C.deriv_profile_eq (starChart x) ((starChart x).fold_congr C hY).1).trans_ne
          (hno Y ((starChart x).fold_congr C hY).1) :)) Y₀ ((hf s).le hY₀)) :),
      fun ⟨Y, hY, hd⟩ ↦ ?_⟩
    obtain ⟨Y₀, hY₀, hd'⟩ := hfall x (w s) ⟨Y, (C.fold_congr (starChart x) hY).1,
      (C.deriv_profile_eq (starChart x) hY).trans_lt hd⟩
    exact ⟨Y₀, (hf s).ge hY₀, (congrArg (fun f ↦ deriv f Y₀) e).trans_lt hd'⟩

end CobordismGeneral.Generation
