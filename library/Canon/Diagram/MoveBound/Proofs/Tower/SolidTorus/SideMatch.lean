/-
The sides of two cut solid tori match when the rims do.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.SolidTorus.Extend

/-!
# Matching the sides

When two solid tori are each two balls that meet in two discs and the sides of the balls on the
frontier are connected off the discs, a map of the frontiers that takes rims to rims takes sides
to sides.  So after renaming the balls of the target it extends over the solid tori, also when it
takes the rim of the first disc to that of the second.

## Main results

* `LowDimensionalTopology.Tower.exists_bijective_sides`: **the sides match**.
* `LowDimensionalTopology.Tower.exists_piecesOn_of_swapped_rims`: **the extension**.

This file contains auxiliary lemmas only.
-/

open Set Function

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **The sides match.**  A bijection of two frontiers that carries the common part of two closed
sets onto that of two others carries the sides onto the sides, up to order. -/
theorem exists_bijective_sides {V W : Type*} [TopologicalSpace V] [TopologicalSpace W]
    {F R : Set V} {F' R' : Set W} {A : Fin 2 → Set V} {A' : Fin 2 → Set W} {g : V → W}
    (hF : F ⊆ A 0 ∪ A 1) (hF' : F' ⊆ A' 0 ∪ A' 1) (hR : A 0 ∩ A 1 = R) (hR' : A' 0 ∩ A' 1 = R')
    (hA' : ∀ i, IsClosed (A' i)) (hne' : ∀ i, ((F' ∩ A' i) \ R').Nonempty)
    (hconn : ∀ i, IsPreconnected ((F ∩ A i) \ R)) (hg : ContinuousOn g F) (hgb : BijOn g F F')
    (hgR : g '' (F ∩ R) = F' ∩ R') :
    ∃ σ : Fin 2 → Fin 2, Bijective σ ∧ ∀ i, g '' (F ∩ A i) = F' ∩ A' (σ i) := by
  have hRA : ∀ i, R ⊆ A i := fun i => by
    rw [← hR]
    fin_cases i
    exacts [inter_subset_left, inter_subset_right]
  have hRA' : ∀ i, R' ⊆ A' i := fun i => by
    rw [← hR']
    fin_cases i
    exacts [inter_subset_left, inter_subset_right]
  have hrim : ∀ {x}, x ∈ F → (x ∈ R ↔ g x ∈ R') := fun {x} hx => by
    refine ⟨fun h => (hgR.subset (mem_image_of_mem g ⟨hx, h⟩)).2, fun h => ?_⟩
    obtain ⟨y, hy, hyx⟩ := hgR.superset ⟨hgb.mapsTo hx, h⟩
    exact hgb.injOn hy.1 hx hyx ▸ hy.2
  have huniq : ∀ {y : W}, y ∉ R' → ∀ {i j}, y ∈ A' i → y ∈ A' j → i = j :=
    fun {y} hy i j hi hj => by
    fin_cases i <;> fin_cases j <;> first | rfl | skip
    exacts [absurd (hR'.subset ⟨hi, hj⟩) hy, absurd (hR'.subset ⟨hj, hi⟩) hy]
  have hside : ∀ i, ∃ j, g '' ((F ∩ A i) \ R) ⊆ A' j := fun i => by
    have hsub : g '' ((F ∩ A i) \ R) ⊆ A' 0 ∪ A' 1 := by
      rintro _ ⟨x, hx, rfl⟩
      exact hF' (hgb.mapsTo hx.1.1)
    rcases isPreconnected_iff_subset_of_disjoint_closed.1
      ((hconn i).image g (hg.mono fun x hx => hx.1.1)) _ _ (hA' 0) (hA' 1) hsub
      (eq_empty_of_forall_notMem fun _ ⟨⟨x, hx, hxy⟩, h⟩ =>
        hx.2 ((hrim hx.1.1).2 (hxy ▸ hR'.subset h))) with h | h
    exacts [⟨0, h⟩, ⟨1, h⟩]
  choose σ hσ using hside
  have hpre : ∀ {y}, y ∈ F' → y ∉ R' → ∃ i x, x ∈ (F ∩ A i) \ R ∧ g x = y := fun {y} hy hy' => by
    obtain ⟨x, hx, rfl⟩ := hgb.surjOn hy
    have hx' : x ∉ R := fun h => hy' ((hrim hx).1 h)
    rcases hF hx with h | h
    exacts [⟨0, x, ⟨⟨hx, h⟩, hx'⟩, rfl⟩, ⟨1, x, ⟨⟨hx, h⟩, hx'⟩, rfl⟩]
  have hsurj : Surjective σ := fun j => by
    obtain ⟨y, hy, hy'⟩ := hne' j
    obtain ⟨i, x, hx, rfl⟩ := hpre hy.1 hy'
    exact ⟨i, huniq hy' (hσ i (mem_image_of_mem g hx)) hy.2⟩
  have hbij : Bijective σ := ⟨Finite.injective_iff_surjective.2 hsurj, hsurj⟩
  refine ⟨σ, hbij, fun i => subset_antisymm ?_ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨hgb.mapsTo hx.1, ?_⟩
    by_cases h : x ∈ R
    · exact hRA' _ ((hrim hx.1).1 h)
    · exact hσ i (mem_image_of_mem g ⟨hx, h⟩)
  · rintro y ⟨hy, hyA⟩
    by_cases hy' : y ∈ R'
    · obtain ⟨x, hx, rfl⟩ := hgR.superset ⟨hy, hy'⟩
      exact mem_image_of_mem g ⟨hx.1, hRA i hx.2⟩
    · obtain ⟨j, x, hx, rfl⟩ := hpre hy hy'
      obtain rfl : j = i := hbij.1 (huniq hy' (hσ j (mem_image_of_mem g hx)) hyA)
      exact mem_image_of_mem g hx.1

variable {K N : ℕ} {X X' : Set (EuclideanSpace ℝ (Fin 3))}
  {A A' : Fin 2 → Set (EuclideanSpace ℝ (Fin 3))} {D S D' S' : Set (EuclideanSpace ℝ (Fin 3))}
  {c c' : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))}
  {b b' : AffineBasis (Fin 3) ℝ (Fin 2 → ℝ)}
  {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- **The extension.**  Two solid tori are each two straightened balls meeting in two straightened
discs `D`, `S`, with connected sides.  A bounded map of the frontiers that takes the rim of each
disc to that of the other disc of the target extends with boundedly many pieces. -/
theorem exists_piecesOn_of_swapped_rims (hXA : X = A 0 ∪ A 1) (hmeet : A 0 ∩ A 1 = D ∪ S)
    (hdisj : Disjoint D S) (hfr : ∀ i, frontier (A i) = frontier X ∩ A i ∪ (D ∪ S))
    (hball : ∀ i, IsStraightened K c (A i) (frontier (A i)))
    (hD : IsStraightened K b D (frontier X ∩ D)) (hS : IsStraightened K b S (frontier X ∩ S))
    (hside : ∀ i, IsPreconnected ((frontier X ∩ A i) \ (D ∪ S)))
    (hXA' : X' = A' 0 ∪ A' 1) (hmeet' : A' 0 ∩ A' 1 = D' ∪ S') (hdisj' : Disjoint D' S')
    (hfr' : ∀ i, frontier (A' i) = frontier X' ∩ A' i ∪ (D' ∪ S'))
    (hball' : ∀ i, IsStraightened K c' (A' i) (frontier (A' i)))
    (hD' : IsStraightened K b' D' (frontier X' ∩ D'))
    (hS' : IsStraightened K b' S' (frontier X' ∩ S'))
    (hside' : ∀ i, ((frontier X' ∩ A' i) \ (D' ∪ S')).Nonempty)
    (hg : HasPiecesOn N g (frontier X)) (hgc : ContinuousOn g (frontier X))
    (hgb : BijOn g (frontier X) (frontier X'))
    (hgD : g '' (frontier X ∩ D) = frontier X' ∩ S')
    (hgS : g '' (frontier X ∩ S) = frontier X' ∩ D') :
    ∃ f, HasPiecesOn (8 * K ^ 4 * (N + 6 * K ^ 4 * N)) f X ∧ ContinuousOn f X ∧ BijOn f X X' ∧
      EqOn f g (frontier X) := by
  have hA : ∀ i, IsClosed (A i) := fun i => (hball i).isCompact.isClosed
  have hA' : ∀ i, IsClosed (A' i) := fun i => (hball' i).isCompact.isClosed
  have hgR : g '' (frontier X ∩ (D ∪ S)) = frontier X' ∩ (D' ∪ S') := by
    rw [inter_union_distrib_left, image_union, hgD, hgS, inter_union_distrib_left, union_comm]
  obtain ⟨σ, hσ, hgA⟩ := exists_bijective_sides
    ((hXA ▸ (hA 0).union (hA 1) : IsClosed X).frontier_subset.trans hXA.subset)
    ((hXA' ▸ (hA' 0).union (hA' 1) : IsClosed X').frontier_subset.trans hXA'.subset)
    hmeet hmeet' hA' hside' hside hgc hgb hgR
  have hpair : A' (σ 0) ∪ A' (σ 1) = A' 0 ∪ A' 1 ∧ A' (σ 0) ∩ A' (σ 1) = A' 0 ∩ A' 1 := by
    rcases (show ∀ a b : Fin 2, a ≠ b → a = 0 ∧ b = 1 ∨ a = 1 ∧ b = 0 by decide) _ _
      (hσ.1.ne zero_ne_one) with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1]
    exacts [⟨rfl, rfl⟩, ⟨union_comm _ _, inter_comm _ _⟩]
  refine exists_piecesOn_solidTorus (D := ![D, S]) (D' := ![S', D']) (A' := A' ∘ σ) hXA
    (hXA'.trans hpair.1.symm) hmeet (hpair.2.trans (hmeet'.trans (union_comm _ _))) hdisj
    hdisj'.symm hfr (fun i => (hfr' (σ i)).trans ?_) hball (fun i => hball' (σ i))
    (Fin.forall_fin_two.2 ⟨hD, hS⟩) (Fin.forall_fin_two.2 ⟨hS', hD'⟩) hg hgc hgb
    (Fin.forall_fin_two.2 ⟨hgD, hgS⟩) hgA
  exact congrArg _ (union_comm _ _)

end LowDimensionalTopology.Tower
