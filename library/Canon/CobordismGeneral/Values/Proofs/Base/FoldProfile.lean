import Canon.CobordismGeneral.Generation.Proofs.Models.ProfileMap

/-!
# Models of folds as profile models

In two dimensions a profile model and a model of a fold whose intervals, times and frames agree
along simplices of parameters give, with their labels forgotten, the same framed bordisms.

## Main results

* `CobordismGeneral.Values.mapValue_fst_family_eq`: the two families agree without labels.
-/

open CategoryTheory Set Canon Canon.Bordism CobordismLow
open CobordismLow.Opens (mapValue)
open CobordismGeneral.Generation (Rows Forms Coord IsProfileModel profileTimes)

noncomputable section

namespace CobordismGeneral.Values

variable {P Q : Type} [TopologicalSpace P] [T2Space P] [TopologicalSpace Q] [T2Space Q] {m : ℕ}
  {k : Fin 2 → ℕ} {D : MovingGrid P k} {D' : MovingGrid Q k} {o : Option (Fin m)}
  {a : SimplexCategory} {L : Rows P 1} {μ : (Fin 1 → ℝ) × P → ℝ} {B : Forms P 1} {μ' : ℝ × Q → ℝ}
  {ε : ℝ} {F : (Fin 2 → ℝ) × P → Fin 2 → Fin 2 → ℝ}
  {F' : (Fin 2 → ℝ) × Q → Fin 2 → Fin 2 → ℝ}

/-- **Without labels a profile model with the intervals, times and frames of a fold is that
fold.** -/
theorem mapValue_fst_family_eq (h : IsProfileModel D L μ B F o)
    (h' : CobordismLow.Sites.IsFoldModel D' μ' ε F' o) {tag : (Fin 2 → ℝ) × P → Fin 2 → Coord 2}
    (ha : ContinuousOn tag {q | profileTimes L μ B q ∈ D.span q.2})
    {tag' : (Fin 2 → ℝ) × Q → ℝ × ℝ}
    (ha' : ContinuousOn tag' {q | CobordismLow.Sites.foldTimes ε μ' q ∈ D'.span q.2})
    (g : C(Canon.TopologicalSimplex a.len, P)) (g' : C(Canon.TopologicalSimplex a.len, Q))
    (hI : D.grid g = D'.grid g')
    (ht : ∀ u s, CobordismLow.Sites.foldTimes ε μ' (u, g' s) = profileTimes L μ B (u, g s))
    (hF : ∀ u s, F' (u, g' s) = F (u, g s)) (hv hv') :
    mapValue (D := CobordismGeneral.labelType 2) (E := frameType 2 2)
        ⟨Prod.fst, continuous_fst⟩ (h.family ha g) hv =
      mapValue (D := DimensionTwo.Framed.labelType) (E := frameType 2 2)
        ⟨Prod.fst, continuous_fst⟩ (h'.labelled ha' g') hv' := by
  have hspan : ∀ s, D'.span (g' s) = D.span (g s) := fun s ↦ Set.ext fun t ↦ by
    rw [← D'.mem_box_grid (q := (t, s)) g', ← D.mem_box_grid (q := (t, s)) g, hI]
  have e := Sites.labelled_congr_point h.isPlaced
    (tag := fun _ ↦ fun _ ↦ (0 : Fin 2 → Coord 2))
    (fun _ ↦ continuousOn_const) g h'.isPlaced (tag' := fun _ ↦ fun _ ↦ (0 : Fin 2 → Coord 2))
    (fun _ ↦ continuousOn_const) g' (Equiv.refl _) (fun _ ↦ rfl)
    (fun _ u s ↦ by
      change CobordismLow.Sites.foldTimes ε μ' (u, g' s) ∈ D'.span (g' s) ↔
        profileTimes L μ B (u, g s) ∈ D.span (g s)
      rw [hspan, ht])
    hI (fun i u s _ ↦ by
      change inclLinear 2 (1 + 1 + 1) (_, CobordismLow.Sites.foldTimes ε μ' (u, g' s)) =
        inclLinear 2 (1 + 1 + 1) (_, profileTimes L μ B (u, g s))
      rw [ht])
    (fun _ u s _ ↦ hF u s) fun _ _ _ _ ↦ rfl
  let forget (σ : StructuredFamily (fieldStructure (CobordismGeneral.labelType 2)) m k a) :=
    mapValue (D := CobordismGeneral.labelType 2) (E := frameType 2 2)
      ⟨Prod.fst, continuous_fst⟩ σ fun p ↦
        ((σ.str : TangentField (CobordismGeneral.labelType 2) σ.family.total).isAdmissible p :)
  exact (rfl : _ = forget _).trans ((congrArg forget e).trans rfl)

end CobordismGeneral.Values
