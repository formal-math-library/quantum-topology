/-
The turns along the sides of a region and its gleam.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.RegionSurface
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.Gleam.SheetSum
import Canon.Bridge.Proofs.ShadowStateSum.Rows.Blocks

/-!
# The gleam by the turns along the sides

In an oriented shadow the pairs of points of the fibres of the triangles of a region turn, along
the sides of the triangles, altogether twice as often as the gleam counts, whatever isotopies of
the fibres of the edges and whatever line field of the region are taken.

Route: `exists_regionSurface`, `sum_edgeTurns_eq_sum_exponents`.

## Main results

* `Canon.ShadowRow.IsSetting.sum_sideTurns_eq_gleam`: the turns are twice the gleam.
-/

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends Canon.GluingSpines
open HandleCalculus HandleCalculus.LineField

noncomputable section

namespace Canon.ShadowRow

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  [FiniteDimensional ℝ E] {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {X : Set E}
  {T K : SimplicialComplex ℝ E} {g : E → (Fin 4 → ℝ) → E}

open Classical in
/-- **The turns along the sides of a region are twice its gleam.**  Each triangle has a positive
listing with a frame at its first corner, and the angle on its fibre is the direction of the
normal coordinate there. -/
theorem IsSetting.sum_sideTurns_eq_gleam [Fintype (Triangle (restrict K X))]
    (h : IsSetting oW X T K g) (hX : IsClosedPLSimplePolyhedron X)
    (hS : IsSpineComplex (restrict K X)) {ε : (restrict K X).RegionOrientation}
    {p : Triangle (restrict K X) → Fin 3 → E} (hp : ∀ Δ, Finset.univ.image (p Δ) = Δ.1)
    (hεp : ∀ Δ, ε.toFun (p Δ) = 1) {κ : Triangle (restrict K X) → Fin 3}
    {A : Triangle (restrict K X) → (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ}
    (hA : ∀ Δ, IsCornerFrame X (g (p Δ 0)) (κ Δ) (A Δ) (p Δ))
    {ν : Triangle (restrict K X) → E → Circle}
    (hν : ∀ Δ, ∀ z ∈ levelFibre K X Δ.1, (ν Δ z : ℂ) =
      cornerNormal (A Δ) (g (p Δ 0)) z / (‖cornerNormal (A Δ) (g (p Δ 0)) z‖ : ℝ))
    {Ψ : E → E → ℝ → E → E}
    (hΨ : ∀ v w, ({v, w} : Finset E) ∈ (restrict K X).faces → v ≠ w → WellOrderingRel v w →
      IsEdgeIsotopy K X (chartHalf g) v w (Ψ v w))
    (Y : Regions X) (L : RegionLineField oW X Y.1) :
    ∑ Δ : Triangle (restrict K X) with openFace Δ.1 ⊆ Y.1,
        (edgeTurns K X (chartHalf g) (ν Δ) Ψ (p Δ 0) (p Δ 1) Δ.1 +
          edgeTurns K X (chartHalf g) (ν Δ) Ψ (p Δ 1) (p Δ 2) Δ.1 +
          edgeTurns K X (chartHalf g) (ν Δ) Ψ (p Δ 2) (p Δ 0) Δ.1) = 2 * L.gleam := by
  obtain ⟨t₀, x₀, P, S, c, -, -, -, hsheet, hC, hSsub, hP, hexp, hgleam⟩ :=
    h.exists_regionSurface hX hS Y L
  have hord : ∀ Δ, (restrict K X).IsOrderedFace (p Δ) := fun Δ => by
    by_contra hn
    simpa [ε.toFun_eq_zero _ hn] using hεp Δ
  let q : Finset E → Fin 3 → E := fun t =>
    if ht : t ∈ (restrict K X).faces ∧ t.card = 3 then p ⟨t, ht⟩ else fun _ => 0
  let κ' : Finset E → Fin 3 := fun t =>
    if ht : t ∈ (restrict K X).faces ∧ t.card = 3 then κ ⟨t, ht⟩ else 0
  let A' : Finset E → (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ := fun t =>
    if ht : t ∈ (restrict K X).faces ∧ t.card = 3 then A ⟨t, ht⟩ else 0
  let ν' : Finset E → E → Circle := fun t =>
    if ht : t ∈ (restrict K X).faces ∧ t.card = 3 then ν ⟨t, ht⟩ else fun _ => 1
  have hval : ∀ Δ : Triangle (restrict K X),
      q Δ.1 = p Δ ∧ κ' Δ.1 = κ Δ ∧ A' Δ.1 = A Δ ∧ ν' Δ.1 = ν Δ :=
    fun Δ => ⟨dif_pos Δ.2, dif_pos Δ.2, dif_pos Δ.2, dif_pos Δ.2⟩
  have hΔ : ∀ {t}, t ∈ LineField.sheet hS t₀ →
      ∃ Δ : Triangle (restrict K X), Δ.1 = t := fun ht => ⟨⟨_, (mem_sheet.1 ht).1⟩, rfl⟩
  have key := h.sum_edgeTurns_eq_sum_exponents hC hSsub hP hexp (q := q) (κ := κ') (A := A')
    (ν := ν') (ε := ε)
    (fun t ht ht3 => ⟨p ⟨t, ht, ht3⟩, hord _, hp _, hεp _⟩)
    (fun t ht => by
      obtain ⟨Δ, rfl⟩ := hΔ ht
      rw [(hval Δ).1]
      exact ⟨hord Δ, hp Δ, hεp Δ⟩)
    (fun t ht => by
      obtain ⟨Δ, rfl⟩ := hΔ ht
      obtain ⟨e1, e2, e3, -⟩ := hval Δ
      rw [e1, e2, e3]
      exact hA Δ)
    (fun t ht => by
      obtain ⟨Δ, rfl⟩ := hΔ ht
      obtain ⟨e1, -, e3, e4⟩ := hval Δ
      rw [e1, e3, e4]
      exact hν Δ)
    hΨ
  rw [← hgleam, ← key]
  refine Finset.sum_bij (fun Δ _ => Δ.1) (fun Δ hΔ' => ?_) (fun Δ _ Δ' _ e => Subtype.ext e)
    (fun t ht => ?_) fun Δ _ => ?_
  · exact (hsheet Δ.1 Δ.2.1 Δ.2.2).1 (Finset.mem_filter.1 hΔ').2
  · obtain ⟨Δ, rfl⟩ := hΔ ht
    exact ⟨Δ, Finset.mem_filter.2 ⟨Finset.mem_univ _, (hsheet Δ.1 Δ.2.1 Δ.2.2).2 ht⟩, rfl⟩
  · obtain ⟨e1, -, -, e4⟩ := hval Δ
    rw [e1, e4, Fin.sum_univ_three, show (1 : Fin 3) + 1 = 2 by decide,
      show (2 : Fin 3) + 1 = 0 by decide, zero_add]

end Canon.ShadowRow

end
