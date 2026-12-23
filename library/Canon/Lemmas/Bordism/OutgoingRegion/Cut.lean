/-
A closed manifold cut along a bicollared hypersurface is the gluing of its two sides.
-/
import Canon.Bordism.Gluing
import Canon.Lemmas.Bordism.BicollarRegion
import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.Bordism.OutgoingRegion.Transport
import Canon.Lemmas.Manifold.LevelBicollar.LevelManifold

/-!
# Cutting a closed manifold into two regions

Let `Z` be a closed bordism, `β : ℝ × L → Z` a bicollar and `P`, `Q` closed sets covering `Z`,
with `β (s, y)` in `P` for `s ≤ 0` and in `Q` for `0 ≤ s`, meeting in the level `s = 0`.  Then `P`
and, with the opposite orientation, `Q` are bordisms from the empty manifold to `L`, and `Z` is
the gluing of the first with the reverse of the second:
`BordismB.exists_outgoingRegions_isGluing`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter

noncomputable section

namespace BordismB

variable {m : ℕ}

/-- **A closed manifold cut along a bicollar is a gluing of two regions with outgoing ends.** -/
theorem exists_outgoingRegions_isGluing
    (Z : BordismB (ClosedOrientedManifold.empty m) (ClosedOrientedManifold.empty m))
    (L : ClosedOrientedManifold m) (β : ℝ × L.carrier → Z.carrier) {δ : ℝ} (hδ : 0 < δ)
    (hβ : ∀ p : ℝ × L.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ β p)
    (hinj : Set.InjOn β {p | |p.1| < δ})
    (ho : ∀ p : ℝ × L.carrier, |p.1| < δ →
      (Manifold.lineOrientation.prod L.orientation).PreservesAt Z.orientation β p)
    {P Q : Set Z.carrier} (hP : IsClosed P) (hQ : IsClosed Q) (hPQ : P ∪ Q = univ)
    (hβP : ∀ p : ℝ × L.carrier, |p.1| < δ → (β p ∈ P ↔ p.1 ≤ 0))
    (hβQ : ∀ p : ℝ × L.carrier, |p.1| < δ → (β p ∈ Q ↔ 0 ≤ p.1))
    (hmeet : P ∩ Q ⊆ β '' {p | p.1 = 0}) :
    ∃ (W₁ W₂ : BordismB (ClosedOrientedManifold.empty m) L) (j₁ : W₁.carrier → Z.carrier)
      (j₂ : W₂.carrier → Z.carrier),
      IsOutgoingRegion Z.orientation P W₁ j₁ ∧ IsOutgoingRegion (-Z.orientation) Q W₂ j₂ ∧
      IsGluing W₁ W₂.reverse Z j₁ j₂ := by
  let β₀ : ℝ × (ClosedOrientedManifold.empty m).carrier → Z.carrier := fun p => isEmptyElim p.2
  let βn : ℝ × L.carrier → Z.carrier := fun p => β (-p.1, p.2)
  have hneg : ∀ p : ℝ × L.carrier, |p.1| < δ → |((-p.1, p.2) : ℝ × L.carrier).1| < δ :=
    fun p hp => by simpa using hp
  have hn : ∀ p : ℝ × L.carrier, |p.1| < δ →
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ βn p := fun p hp => by
    have h1 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓘(ℝ, ℝ).prod (𝓡 m)) ∞
        (fun q : ℝ × L.carrier => (-q.1, q.2)) p :=
      ((ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).toDiffeomorph.prodCongr
        (Diffeomorph.refl (𝓡 m) L.carrier ∞)).isLocalDiffeomorph p
    exact IsLocalDiffeomorphAt.comp (𝓡∂ (m + 1)) Z.carrier h1 (hβ _ (hneg p hp))
  have hninj : Set.InjOn βn {p | |p.1| < δ} := fun p hp q hq h => by
    have h1 := hinj (hneg p hp) (hneg q hq) h
    exact Prod.ext (neg_injective (Prod.mk.inj h1).1) (Prod.mk.inj h1).2
  have hdisj : ∀ γ : ℝ × L.carrier → Z.carrier,
      Disjoint (β₀ '' {p | |p.1| < δ}) (γ '' {p | |p.1| < δ}) := fun γ => by
    rw [Set.image_eq_empty.2 (Set.eq_empty_of_isEmpty _)]
    exact Set.empty_disjoint _
  have hint : ∀ (S : Set Z.carrier), ∀ x ∈ S, (𝓡∂ (m + 1)).IsInteriorPoint x :=
    fun _ x _ => BoundarylessManifold.isInteriorPoint
  have hfr : ∀ {A B : Set Z.carrier}, IsClosed A → IsClosed B → A ∪ B = univ →
      frontier A ⊆ A ∩ B := by
    intro A B hA hB hAB x hx
    refine ⟨hA.frontier_subset hx, hB.closure_subset_iff.2 (fun z hz => ?_)
      (frontier_subset_closure (by rwa [frontier_compl]))⟩
    have h1 : z ∈ A ∪ B := hAB ▸ mem_univ z
    exact h1.resolve_left hz
  have hd : ∀ p : ℝ × L.carrier, |p.1| < δ →
      MDifferentiableAt (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡∂ (m + 1)) β p :=
    fun p hp => (hβ p hp).mdifferentiableAt (by simp)
  have habs : ∀ q : EuclideanHalfSpace 1 × L.carrier, q.1.1 0 < δ →
      |Manifold.halfLineCoord q.1| < δ := fun q hq => by
    rw [abs_of_nonneg (Manifold.halfLineCoord_nonneg q.1)]
    exact hq
  obtain ⟨W₁, j₁, a1, a2, a3, a4, -, ε₁, hε₁, -, a6⟩ := exists_of_bicollars Z.orientation
    (ClosedOrientedManifold.empty m) L β₀ βn P hδ hP.isCompact (hint P)
    (fun p => isEmptyElim p.2) hn (fun p => isEmptyElim p.2) hninj (hdisj βn)
    (fun p => isEmptyElim p.2)
    (fun p hp => Manifold.Orientation.PreservesAt.halfCollar_neg
      (ho _ (by simpa using habs p hp)) (hd _ (by simpa using habs p hp)))
    (fun p => isEmptyElim p.2)
    (fun p hp => (hβP _ (hneg p hp)).trans (by simp))
    (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := hmeet (hfr hP hQ hPQ hx)
      exact Or.inr ⟨(-p.1, p.2), by simpa using hp, by simp [βn]⟩)
  obtain ⟨W₂, j₂, b1, b2, b3, b4, -, ε₂, hε₂, -, b6⟩ := exists_of_bicollars (-Z.orientation)
    (ClosedOrientedManifold.empty m) L β₀ β Q hδ hQ.isCompact (hint Q)
    (fun p => isEmptyElim p.2) hβ (fun p => isEmptyElim p.2) hinj (hdisj β)
    (fun p => isEmptyElim p.2)
    (fun p hp => by
      rw [Manifold.Orientation.neg_neg]
      exact Manifold.Orientation.PreservesAt.halfCollar (ho _ (habs p hp)) (hd _ (habs p hp)))
    (fun p => isEmptyElim p.2) hβQ
    (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := hmeet (inter_comm Q P ▸ hfr hQ hP (by rwa [union_comm]) hx)
      exact Or.inr ⟨p, hp, rfl⟩)
  have hinner : ∀ (W : BordismB (ClosedOrientedManifold.empty m) L) (w : W.carrier),
      w ∉ W.outCollar '' {p | p.1.1 0 = 0} → w ∈ (𝓡∂ (m + 1)).interior W.carrier := by
    intro W w hw
    rw [IsOutgoingRegion.mem_outEnd_iff_isBoundaryPoint] at hw
    exact ((𝓡∂ (m + 1)).isInteriorPoint_or_isBoundaryPoint w).resolve_right hw
  have hlt : ∀ (y : L.carrier) {ε : ℝ}, 0 < ε →
      ∀ᶠ p in 𝓝 ((Manifold.halfLineMk 0, y) : EuclideanHalfSpace 1 × L.carrier), p.1.1 0 < ε :=
    fun y ε hε => setOf_coord_lt_mem_nhds hε y
  have hR₁ : IsOutgoingRegion Z.orientation P W₁ j₁ :=
    ⟨a1.continuous, a2, a3, fun w hw => (a4 w (hinner W₁ w hw)).1,
      fun w hw => (a4 w (hinner W₁ w hw)).2,
      fun y => ⟨βn, hn _ (by simpa using hδ), (hlt y hε₁).mono fun p hp => a6 p hp⟩⟩
  have hR₂ : IsOutgoingRegion (-Z.orientation) Q W₂ j₂ :=
    ⟨b1.continuous, b2, b3, fun w hw => (b4 w (hinner W₂ w hw)).1,
      fun w hw => (b4 w (hinner W₂ w hw)).2,
      fun y => ⟨β, hβ _ (by simpa using hδ), (hlt y hε₂).mono fun p hp => b6 p hp⟩⟩
  have hz : ∀ y : L.carrier,
      ((Manifold.halfLineMk 0, y) : EuclideanHalfSpace 1 × L.carrier).1.1 0 = 0 :=
    fun y => Manifold.halfLineCoord_mk_of_nonneg le_rfl
  have hj₁0 : ∀ y, j₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) = β (0, y) := fun y => by
    rw [a6 (Manifold.halfLineMk 0, y) (by rw [hz y]; exact hε₁), hz y]
    simp [βn]
  have hj₂0 : ∀ y, j₂ (W₂.outCollar (Manifold.halfLineMk 0, y)) = β (0, y) := fun y => by
    rw [b6 (Manifold.halfLineMk 0, y) (by rw [hz y]; exact hε₂), hz y]
  refine ⟨W₁, W₂, j₁, j₂, hR₁, hR₂, IsGluing.mk a1.continuous b1.continuous a2 b2 ?_
    (fun w₁ w₂ => ⟨fun h => ?_, ?_⟩) hR₁.isLocalDiffeomorphAt hR₁.preservesAt
    hR₂.isLocalDiffeomorphAt (fun w hw => ?_) (fun y => ?_)
    ⟨1, one_pos, fun p => isEmptyElim p.2⟩ ⟨1, one_pos, fun p => isEmptyElim p.2⟩⟩
  · exact (congrArg₂ (· ∪ ·) a3 b3).trans hPQ
  · have hmem : j₁ w₁ ∈ P ∩ Q := ⟨a3 ▸ mem_range_self w₁, h ▸ b3 ▸ mem_range_self w₂⟩
    obtain ⟨⟨s, y⟩, hs, he⟩ := hmeet hmem
    have hs0 : s = 0 := hs
    subst hs0
    exact ⟨y, a2 (he.symm.trans (hj₁0 y).symm), b2 ((h.symm.trans he.symm).trans (hj₂0 y).symm)⟩
  · rintro ⟨y, rfl, rfl⟩
    exact (hj₁0 y).trans (hj₂0 y).symm
  · have h1 := Manifold.Orientation.PreservesAt.neg (hR₂.preservesAt w hw)
    rw [Manifold.Orientation.neg_neg] at h1
    exact h1
  · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hβ (0, y) (by simpa using hδ)) ?_
    have hopen : IsOpen {p : ℝ × L.carrier | |p.1| < min ε₁ ε₂} :=
      isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
    filter_upwards [hopen.mem_nhds (show |((0 : ℝ), y).1| < min ε₁ ε₂ by
      simpa using lt_min hε₁ hε₂)] with p hp
    symm
    simp only [bicollar]
    split_ifs with hle
    · rw [a6 _ (by
        change Manifold.halfLineCoord (Manifold.halfLineMk (-p.1)) < ε₁
        rw [Manifold.halfLineCoord_mk_of_nonneg (by linarith)]
        exact lt_of_lt_of_le ((neg_le_abs _).trans_lt hp) (min_le_left _ _))]
      change β (-Manifold.halfLineCoord (Manifold.halfLineMk (-p.1)), p.2) = β p
      rw [Manifold.halfLineCoord_mk_of_nonneg (by linarith), neg_neg]
    · change j₂ (W₂.outCollar (Manifold.halfLineMk p.1, p.2)) = β p
      rw [b6 _ (by
        change Manifold.halfLineCoord (Manifold.halfLineMk p.1) < ε₂
        rw [Manifold.halfLineCoord_mk_of_nonneg (by linarith)]
        exact lt_of_lt_of_le ((le_abs_self _).trans_lt hp) (min_le_right _ _))]
      change β (Manifold.halfLineCoord (Manifold.halfLineMk p.1), p.2) = β p
      rw [Manifold.halfLineCoord_mk_of_nonneg (by linarith)]

end BordismB
