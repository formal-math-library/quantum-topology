/-
Extending a bounded map of the frontiers of two solid tori.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Straightened
import Canon.Diagram.MoveBound.Proofs.Tower.SeifertPieces.Ball
import Canon.Diagram.MoveBound.Proofs.Tower.Pieces

/-!
# Solid tori

A solid torus of space is the union of two balls, for instance the product between two parallel
meridian discs and the rest, which meet in two disjoint discs with rims on the frontier.  If a
bounded map of the frontiers carries rims to rims and sides to sides and all six cells are
straightened with `K` pieces, it extends to the solid tori with boundedly many pieces: first over
the discs, then over the balls.  A ball of space is straightened by any bounded homeomorphism of
space that takes its sphere to the boundary of a simplex.

## Main results

* `LowDimensionalTopology.Tower.exists_piecesOn_solidTorus`: **the extension**.
* `LowDimensionalTopology.Tower.isStraightened_of_homeomorph`: balls from straightened spheres.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

/-- **The solid torus case.**  `X` and `X'` are each two balls `A i` that meet in two discs `D j`
with rims `frontier X ∩ D j`, all straightened with `K` pieces, and `g` has `N` pieces and carries
rims to rims and sides to sides.  Then `g` extends with `8 K ^ 4 (N + 6 K ^ 4 N)` pieces. -/
theorem exists_piecesOn_solidTorus {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] [FiniteDimensional ℝ E] {K N : ℕ}
    {X X' : Set (EuclideanSpace ℝ (Fin 3))} {A A' D D' : Fin 2 → Set (EuclideanSpace ℝ (Fin 3))}
    {b b' : AffineBasis (Fin 3) ℝ E}
    {c c' : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hXA : X = A 0 ∪ A 1) (hXA' : X' = A' 0 ∪ A' 1)
    (hmeet : A 0 ∩ A 1 = D 0 ∪ D 1) (hmeet' : A' 0 ∩ A' 1 = D' 0 ∪ D' 1)
    (hdisj : Disjoint (D 0) (D 1)) (hdisj' : Disjoint (D' 0) (D' 1))
    (hfr : ∀ i, frontier (A i) = frontier X ∩ A i ∪ (D 0 ∪ D 1))
    (hfr' : ∀ i, frontier (A' i) = frontier X' ∩ A' i ∪ (D' 0 ∪ D' 1))
    (hball : ∀ i, IsStraightened K c (A i) (frontier (A i)))
    (hball' : ∀ i, IsStraightened K c' (A' i) (frontier (A' i)))
    (hdisc : ∀ j, IsStraightened K b (D j) (frontier X ∩ D j))
    (hdisc' : ∀ j, IsStraightened K b' (D' j) (frontier X' ∩ D' j))
    (hg : HasPiecesOn N g (frontier X)) (hgc : ContinuousOn g (frontier X))
    (hgb : BijOn g (frontier X) (frontier X'))
    (hgD : ∀ j, g '' (frontier X ∩ D j) = frontier X' ∩ D' j)
    (hgA : ∀ i, g '' (frontier X ∩ A i) = frontier X' ∩ A' i) :
    ∃ f, HasPiecesOn (8 * K ^ 4 * (N + 6 * K ^ 4 * N)) f X ∧ ContinuousOn f X ∧ BijOn f X X' ∧
      EqOn f g (frontier X) := by
  have hsub : ∀ (S : Set (EuclideanSpace ℝ (Fin 3))), frontier X ∩ S ⊆ frontier X :=
    fun S => inter_subset_left
  have hrim : ∀ j, BijOn g (frontier X ∩ D j) (frontier X' ∩ D' j) :=
    fun j => hgD j ▸ (hgb.injOn.mono (hsub _)).bijOn_image
  have hext : ∀ j, ∃ f, HasPiecesOn (Fintype.card (Fin 3) * K ^ 4 * N) f (D j) ∧
      ContinuousOn f (D j) ∧ BijOn f (D j) (D' j) ∧ EqOn f g (frontier X ∩ D j) := fun j =>
    (hdisc j).exists_extension (hdisc' j) (hg.mono_set (hsub _)) (hgc.mono (hsub _)) (hrim j)
  choose d hdK hdc hdb hdg using hext
  simp only [Fintype.card_fin] at hdK
  -- over the two discs
  have hD : ∀ j, IsClosed (D j) := fun j => (hdisc j).isCompact.isClosed
  obtain ⟨e, heK, hec, heb, he₀, he₁⟩ := exists_glue_pair (hD 0) (hD 1) (hdK 0) (hdK 1) (hdc 0)
    (hdc 1) (hdb 0) (hdb 1) (fun x hx => absurd hx.2 (disjoint_left.1 hdisj hx.1))
    (by rw [hdisj.inter_eq, hdisj'.inter_eq, image_empty])
  have heg : EqOn e g (frontier X ∩ (D 0 ∪ D 1)) := by
    rintro x ⟨hx, h | h⟩
    · rw [he₀ h, hdg 0 ⟨hx, h⟩]
    · rw [he₁ h, hdg 1 ⟨hx, h⟩]
  have hDA : ∀ i, D 0 ∪ D 1 ⊆ A i := fun i => by
    rw [← hmeet]
    fin_cases i
    exacts [inter_subset_left, inter_subset_right]
  have hDA' : ∀ i, D' 0 ∪ D' 1 ⊆ A' i := fun i => by
    rw [← hmeet']
    fin_cases i
    exacts [inter_subset_left, inter_subset_right]
  -- over the frontiers of the balls, and then over the balls
  have hball_ext : ∀ i, ∃ f, HasPiecesOn (4 * K ^ 4 * (N + 6 * K ^ 4 * N)) f (A i) ∧
      ContinuousOn f (A i) ∧ BijOn f (A i) (A' i) ∧ EqOn f g (frontier X ∩ A i) ∧
      EqOn f e (D 0 ∪ D 1) := fun i => by
    have hside : BijOn g (frontier X ∩ A i) (frontier X' ∩ A' i) :=
      hgA i ▸ (hgb.injOn.mono (hsub _)).bijOn_image
    have hint : frontier X ∩ A i ∩ (D 0 ∪ D 1) = frontier X ∩ (D 0 ∪ D 1) := by
      rw [inter_assoc, inter_eq_right.2 (hDA i)]
    have hint' : frontier X' ∩ A' i ∩ (D' 0 ∪ D' 1) = frontier X' ∩ (D' 0 ∪ D' 1) := by
      rw [inter_assoc, inter_eq_right.2 (hDA' i)]
    obtain ⟨G, hGK, hGc, hGb, hGg, hGe⟩ := exists_glue_pair
      (isClosed_frontier.inter (hball i).isCompact.isClosed) ((hD 0).union (hD 1))
      (hg.mono_set (hsub _)) heK (hgc.mono (hsub _)) hec hside heb
      (by rw [hint]; exact heg.symm) (by
        rw [hint, hint', inter_union_distrib_left, image_union, hgD, hgD,
          ← inter_union_distrib_left])
    rw [← hfr i] at hGK hGc
    rw [← hfr i, ← hfr' i] at hGb
    obtain ⟨f, hfK, hfc, hfb, hfG⟩ := (hball i).exists_extension (hball' i) hGK hGc hGb
    refine ⟨f, hfK.mono (le_of_eq ?_), hfc, hfb, fun x hx => ?_, fun x hx => ?_⟩
    · simp only [Fintype.card_fin]
      ring
    · rw [hfG (hfr i ▸ Or.inl hx), hGg hx]
    · rw [hfG (hfr i ▸ Or.inr hx), hGe hx]
  choose f hfK hfc hfb hfg hfe using hball_ext
  obtain ⟨F, hFK, hFc, hFb, hF₀, hF₁⟩ := exists_glue_pair (hball 0).isCompact.isClosed
    (hball 1).isCompact.isClosed (hfK 0) (hfK 1) (hfc 0) (hfc 1) (hfb 0) (hfb 1)
    (fun x hx => by rw [hfe 0 (hmeet ▸ hx), hfe 1 (hmeet ▸ hx)])
    (by rw [hmeet, hmeet', (hfe 0).image_eq, heb.image_eq])
  refine ⟨F, hXA ▸ hFK.mono (le_of_eq (by ring)), hXA ▸ hFc, hXA ▸ hXA' ▸ hFb, fun x hx => ?_⟩
  have hclosed : IsClosed X :=
    hXA ▸ (hball 0).isCompact.isClosed.union (hball 1).isCompact.isClosed
  rcases (hXA ▸ hclosed.frontier_subset hx : x ∈ A 0 ∪ A 1) with h | h
  · rw [hF₀ h, hfg 0 ⟨hx, h⟩]
  · rw [hF₁ h, hfg 1 ⟨hx, h⟩]

/-- **Balls from straightened spheres.**  A homeomorphism of space with `K` pieces that carries
the frontier of a compact set with interior to the boundary of a simplex straightens the set. -/
theorem isStraightened_of_homeomorph {K : ℕ} {X : Set (EuclideanSpace ℝ (Fin 3))}
    (h : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (hh : HasPieces K h)
    (c : AffineBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 3))) (hX : IsCompact X)
    (hne : (interior X).Nonempty) (hfr : h '' frontier X = frontier (convexHull ℝ (range c))) :
    IsStraightened K c X (frontier X) := by
  have himg : h '' X = convexHull ℝ (range c) :=
    eq_convexHull_of_frontier_eq c.ind (hX.image h.continuous)
      (h.image_interior X ▸ hne.image h) (by rw [← h.image_frontier, hfr])
  refine ⟨hX.isClosed.frontier_subset, h, h.symm, ⟨fun x _ => h.symm_apply_apply x,
    fun y _ => h.apply_symm_apply y⟩, himg ▸ h.injective.injOn.bijOn_image, hfr,
    h.continuous.continuousOn, h.symm.continuous.continuousOn, hh.mono_set (subset_univ _),
    hh.symm.mono_set (subset_univ _)⟩

end LowDimensionalTopology.Tower
