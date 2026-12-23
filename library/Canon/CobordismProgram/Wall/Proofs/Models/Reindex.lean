import Canon.CobordismGeneral.Sites.Proofs.Patches.Labelled
import Canon.CobordismLow.DimensionTwo.Proofs.Sites.Birth.Model

/-!
# Reindexed labelled patches

The labelled family of patches, read along maps of the vertices and of the colours, is that of the
patches over the reindexed intervals, as soon as these are the old patches whose colour is kept,
cut down to the times over the new box.

## Main results

* `CobordismProgram.Collar.reindex_labelled`: the family read along the maps.
-/

open CategoryTheory Simplicial Opposite Set Canon Canon.Bordism HigherCat CobordismLow
open CobordismGeneral (labelType)
open CobordismGeneral.Sites (labelled value_labelled eq_labelled)
open CobordismGeneral.Generation (Coord)

noncomputable section

namespace CobordismProgram.Collar

variable {n m m' : ℕ} {P : Type*} [TopologicalSpace P] [T2Space P] {k k' : Fin n → ℕ}
  {A : Patches P n m} {A' : Patches P n m'} {D : MovingGrid P k} (hA : A.IsPlaced D)
  {tag : Fin A.num → Coord n × P → Fin n → Coord n} (ha : ∀ i, ContinuousOn (tag i) (A.dom i))
  {tag' : Fin A'.num → Coord n × P → Fin n → Coord n} (ha' : ∀ i, ContinuousOn (tag' i) (A'.dom i))
  {a : SimplexCategory} (g : C(Canon.TopologicalSimplex a.len, P)) (φ : Fin m → Option (Fin m'))
  (θ : ∀ r, Fin (k' r + 1) →o Fin (k r + 1)) (hA' : A'.IsPlaced (D.reindex θ))

omit [T2Space P] in
/-- The intervals of a reindexed grid over parameters. -/
theorem reindex_grid : (D.reindex θ).grid g = (D.grid g).reindex θ (𝟙 a) :=
  funext fun r ↦ IntervalFamily.ext
    (funext fun j ↦ funext fun s ↦ by
      simp [IntervalGrid.reindex, IntervalFamily.reindex, MovingGrid.reindex,
        Canon.TopologicalSimplex.map_id])
    (funext fun j ↦ funext fun s ↦ by
      simp [IntervalGrid.reindex, IntervalFamily.reindex, MovingGrid.reindex,
        Canon.TopologicalSimplex.map_id])

/-- **Labelled patches read along maps of vertices and colours**: the patches over the new
intervals come from old ones with the same points, frames and labels and the colour kept, and
every old point with its colour kept over the new box is one of theirs. -/
theorem reindex_labelled
    (hsub : ∀ i' u p, (u, p) ∈ A'.dom i' → ∃ i, φ (A.label i) = some (A'.label i') ∧
      (u, p) ∈ A.dom i ∧ A.point i (u, p) = A'.point i' (u, p) ∧
      (fun j ↦ inclLinear n A.coords (A.deriv i (u, p) (A.frame i (u, p) j))) =
        (fun j ↦ inclLinear n A'.coords (A'.deriv i' (u, p) (A'.frame i' (u, p) j))) ∧
      tag i (u, p) = tag' i' (u, p))
    (hsup : ∀ i β u p, φ (A.label i) = some β → (u, p) ∈ A.dom i →
      A.time i (u, p) ∈ (D.reindex θ).span p →
        ∃ i', A'.label i' = β ∧ (u, p) ∈ A'.dom i' ∧ A'.point i' (u, p) = A.point i (u, p)) :
    (labelled hA ha g).reindex φ θ (𝟙 a) = labelled hA' ha' g := by
  have hid : ∀ s, Canon.TopologicalSimplex.map (𝟙 a) s = s := fun s ↦ by
    simp [Canon.TopologicalSimplex.map_id]
  refine eq_labelled hA' ha' g (reindex_grid g θ).symm (fun β ↦ Set.ext fun q ↦ ?_)
    fun i' u q hu he ↦ ?_
  · refine Iff.trans ?_ (A'.mem_piece_iff g _ q).symm
    change (timeParam q ∈ ((D.grid g).reindex θ (𝟙 a)).box ∧ ∃ β', φ β' = some β ∧
      (q.1, Canon.TopologicalSimplex.map (𝟙 a) q.2) ∈ A.piece g fun i ↦ A.label i = β') ↔ _
    rw [← reindex_grid g θ, hid]
    constructor
    · rintro ⟨hbox, β', hβ, hq⟩
      obtain ⟨i, u, rfl, hu, he⟩ := (A.mem_piece_iff g _ _).1 hq
      have ht : A.time i (u, g q.2) ∈ (D.reindex θ).span (g q.2) := by
        have h := ((D.reindex θ).mem_box_grid g).1 hbox
        rw [timeParam, ← he] at h
        exact h
      obtain ⟨i', hl, hu', he'⟩ := hsup i β u _ hβ hu ht
      exact ⟨i', u, hl, hu', he'.trans he⟩
    · rintro ⟨i', u, rfl, hu', he'⟩
      obtain ⟨i, hl, hu, he, -, -⟩ := hsub i' u _ hu'
      refine ⟨((D.reindex θ).mem_box_grid g).2 ?_, _, hl,
        (A.mem_piece_iff g _ _).2 ⟨i, u, rfl, hu, he.trans he'⟩⟩
      rw [timeParam, ← he']
      exact hA'.mem_span hu'
  · obtain ⟨i, -, hu', he', hf, ht⟩ := hsub i' u _ hu
    have hb : (Opens.basePoint (labelled hA ha g) φ θ (𝟙 a) q).1 = q.1 := Prod.ext rfl (hid _)
    refine (value_labelled hA ha g (Opens.basePoint (labelled hA ha g) φ θ (𝟙 a) q)
      (i := i) (u := u) ?_ ?_).trans ?_
    · rw [hb]; exact hu'
    · rw [hb]; exact he'.trans he
    · rw [hb]
      exact Prod.ext hf ht

end CobordismProgram.Collar
