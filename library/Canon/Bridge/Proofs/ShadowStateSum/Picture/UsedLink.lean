import Canon.Bridge.Proofs.ShadowStateSum.Picture.Link

/-!
# The used part of the link of a row

When only some strands of the pairs are used, the arcs, legs and arches at them and the meridians
of the pairs with a used strand make a link of their own, run as in the link of the whole row.
Where that link is, it is on used pieces.

## Main definitions

* `Canon.ShadowRow.sideUsed`: the used strands at a side;
* `Canon.ShadowRow.RowArcs.IsUsedLink`: a link of the used pieces.

## Main results

* `Canon.ShadowRow.RowArcs.IsUsedLink.exists_eq_rowStrand_of_mid`,
  `Canon.ShadowRow.RowArcs.IsUsedLink.exists_eq_of_high`: where its points are.
-/

open Set Real Function
open scoped ContDiff

noncomputable section

namespace Canon.ShadowRow

open ChainMail CraneYetter Link

attribute [local instance high] instBEqOfDecidableEq

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {σ : Type} [DecidableEq σ]

/-- The used strands at a side, counted there, for the used strands of each pair counted on its
first side. -/
def sideUsed (used : σ → Finset (Fin 4)) (x : σ × Bool) : Finset (Fin 4) :=
  Finset.univ.filter fun m => (pairSlot x m).2 ∈ used x.1

omit [DecidableEq σ] in
theorem mem_sideUsed {used : σ → Finset (Fin 4)} {x : σ × Bool} {m : Fin 4} :
    m ∈ sideUsed used x ↔ (pairSlot x m).2 ∈ used x.1 := by
  simp [sideUsed]

omit [DecidableEq σ] in
@[simp] theorem sideUsed_true (used : σ → Finset (Fin 4)) (c : σ) :
    sideUsed used (c, true) = used c := by
  ext m; simp [sideUsed, pairSlot]

omit [DecidableEq σ] in
theorem mem_sideUsed_false {used : σ → Finset (Fin 4)} {c : σ} {m : Fin 4} :
    m ∈ sideUsed used (c, false) ↔ m.rev ∈ used c := by
  simp [sideUsed, pairSlot]

variable {L L' : List (σ × Bool)} {dir : σ → Fin 4 → Bool} {ι : Type*}

namespace RowArcs

variable (B : RowArcs L L' dir ι) (used : σ → Finset (Fin 4))

/-- A link of the used legs, arches and arcs and of the meridians of the pairs with a used strand,
run in their directions. -/
structure IsUsedLink (K : Link) : Prop where
  used_left_iff : ∀ a,
    (B.left a).2 ∈ sideUsed used (B.left a).1 ↔ (B.right a).2 ∈ sideUsed used (B.right a).1
  image_eq : K.image =
    (⋃ z : (σ × Bool) × Fin 4, ⋃ (_ : z.2 ∈ sideUsed used z.1),
        rowStrand L L' z.1 z.2 '' rowInterval L' z.1 z.2) ∪
      (⋃ z : σ × Fin 4, ⋃ (_ : z.2 ∈ used z.1),
        rowArch L' (z.1, true) z.2 '' Ioo (-(3 / 2)) (3 / 2)) ∪
      (⋃ c : σ, ⋃ (_ : (used c).Nonempty), range (pairMeridian L' (L'.idxOf (c, true)))) ∪
      ⋃ a, ⋃ (_ : (B.left a).2 ∈ sideUsed used (B.left a).1), B.arc a '' Ioo (-1) 2
  runsAlong_leg : ∀ x, ∀ m ∈ sideUsed used x,
    K.RunsAlong (rowStrand L L' x m) (rowInterval L' x m) (pairDir dir x m)
  runsAlong_arch : ∀ c, ∀ m ∈ used c,
    K.RunsAlong (rowArch L' (c, true) m) (Ioo (-(3 / 2)) (3 / 2)) (dir c m)
  runsAlong_meridian : ∀ c, (used c).Nonempty →
    K.RunsAlong (pairMeridian L' (L'.idxOf (c, true))) univ false
  runsAlong_arc : ∀ a, (B.left a).2 ∈ sideUsed used (B.left a).1 →
    K.RunsAlong (B.arc a) (Ioo (-1) 2) (B.forward a)

variable {B used} {K : Link}

/-- Every point of the link is on one of the used pieces. -/
theorem IsUsedLink.pieces (hK : B.IsUsedLink used K) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ K.image) :
    (∃ x, ∃ m ∈ sideUsed used x, ∃ u ∈ rowInterval L' x m, q = rowStrand L L' x m u) ∨
      (∃ c, ∃ m ∈ used c, ∃ t ∈ Ioo (-(3 / 2) : ℝ) (3 / 2), q = rowArch L' (c, true) m t) ∨
      (∃ c θ, (used c).Nonempty ∧ q = pairMeridian L' (L'.idxOf (c, true)) θ) ∨
      ∃ a, (B.left a).2 ∈ sideUsed used (B.left a).1 ∧
        ∃ t ∈ Ioo (-1 : ℝ) 2, q = B.arc a t := by
  rw [hK.image_eq] at hq
  simp only [mem_union, mem_iUnion, mem_image, mem_range] at hq
  rcases hq with ((⟨z, hz, u, hu, rfl⟩ | ⟨z, hz, t, ht, rfl⟩) | ⟨c, hc, θ, rfl⟩) |
    ⟨a, ha, t, ht, rfl⟩
  exacts [.inl ⟨_, _, hz, u, hu, rfl⟩, .inr (.inl ⟨_, _, hz, t, ht, rfl⟩),
    .inr (.inr (.inl ⟨c, θ, hc, rfl⟩)), .inr (.inr (.inr ⟨a, ha, t, ht, rfl⟩))]

theorem IsUsedLink.follows_leg (hK : B.IsUsedLink used K) {x : σ × Bool} {m : Fin 4}
    (hm : m ∈ sideUsed used x) :
    K.Follows (pairDir dir x m) (rowStrand L L' x m) (rowInterval L' x m) :=
  (hK.runsAlong_leg x m hm).follows ((contDiff_rowStrand x m).differentiable (by simp))
    fun u hu => by
      rw [hK.image_eq]
      exact .inl (.inl (.inl (mem_iUnion₂.2 ⟨(x, m), hm, mem_image_of_mem _ hu⟩)))

theorem IsUsedLink.follows_arch (hK : B.IsUsedLink used K) {c : σ} {m : Fin 4} (hm : m ∈ used c) :
    K.Follows (dir c m) (rowArch L' (c, true) m) (Ioo (-(3 / 2)) (3 / 2)) :=
  (hK.runsAlong_arch c m hm).follows ((contDiff_rowArch _ m).differentiable (by simp))
    fun u hu => by
      rw [hK.image_eq]
      exact .inl (.inl (.inr (mem_iUnion₂.2 ⟨(c, m), hm, mem_image_of_mem _ hu⟩)))

theorem IsUsedLink.follows_meridian (hK : B.IsUsedLink used K) {c : σ} (hc : (used c).Nonempty) :
    K.Follows false (pairMeridian L' (L'.idxOf (c, true))) univ :=
  (hK.runsAlong_meridian c hc).follows ((contDiff_pairMeridian _).differentiable (by simp))
    fun u _ => by
      rw [hK.image_eq]
      exact .inl (.inr (mem_iUnion₂.2 ⟨c, hc, u, rfl⟩))

theorem IsUsedLink.follows_arc (hK : B.IsUsedLink used K) {a : ι}
    (ha : (B.left a).2 ∈ sideUsed used (B.left a).1) :
    K.Follows (B.forward a) (B.arc a) (Ioo (-1) 2) :=
  (hK.runsAlong_arc a ha).follows ((B.contDiff a).differentiable (by simp)) fun u hu => by
    rw [hK.image_eq]
    exact .inr (mem_iUnion₂.2 ⟨a, ha, mem_image_of_mem _ hu⟩)

/-- Between the blocks and the last step a point of the link is on a used leg. -/
theorem IsUsedLink.exists_eq_rowStrand_of_mid (hK : B.IsUsedLink used K)
    {q : EuclideanSpace ℝ (Fin 3)}
    (hq : q ∈ K.image) (h₀ : 45 / 2 < q 1) (h₁ : q 1 ≤ stepStart L'.length) :
    ∃ x, ∃ m ∈ sideUsed used x, q = rowStrand L L' x m (q 1) := by
  have h25 := twentyFive_le_stepStart L'.length
  rcases hK.pieces hq with
    ⟨x, m, hm, u, -, rfl⟩ | ⟨c, m, -, t, ht, rfl⟩ | ⟨c, θ, -, rfl⟩ | ⟨a, ha, t, ht, rfl⟩
  · exact ⟨x, m, hm, by rw [rowStrand_apply_one]⟩
  · rw [rowArch_apply_one] at h₁
    obtain ⟨r0, r1⟩ := rowRadius_mem (L' := L') ((c, true) : σ × Bool) m
    have := neg_three_halves_le_archRise (t := t) (abs_le.2 ⟨ht.1.le, ht.2.le⟩)
    simp only [archHeight] at h₁
    nlinarith
  · simp [pairMeridian, joinHeight] at h₁
    linarith [neg_one_le_sin θ]
  · rcases lt_or_ge t 0 with h' | h'
    · refine ⟨(B.left a).1, (B.left a).2, ha, ?_⟩
      rw [B.eq_left a t ⟨ht.1, h'⟩, rowStrand_apply_one]
    rcases le_or_gt t 1 with h'' | h''
    · exact absurd (B.apply_one_le a t ⟨h', h''⟩) (not_le.2 h₀)
    · refine ⟨(B.right a).1, (B.right a).2, (hK.used_left_iff a).1 ha, ?_⟩
      rw [B.eq_right a t ⟨h'', ht.2⟩, rowStrand_apply_one]

/-- Above the last step a point of the link is on a used arch or on the meridian of a pair with a
used strand. -/
theorem IsUsedLink.exists_eq_of_high (hK : B.IsUsedLink used K) (h : IsPairedRow L L')
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ K.image) (h₁ : stepStart L'.length ≤ q 1) :
    (∃ c, ∃ m ∈ used c, ∃ t, q = rowArch L' (c, true) m t) ∨
      ∃ c θ, (used c).Nonempty ∧ q = pairMeridian L' (L'.idxOf (c, true)) θ := by
  have h25 := twentyFive_le_stepStart L'.length
  rcases hK.pieces hq with
    ⟨⟨c, b⟩, m, hm, u, hu, rfl⟩ | ⟨c, m, hm, t, -, rfl⟩ | ⟨c, θ, hc, rfl⟩ | ⟨a, -, t, ht, rfl⟩
  · rw [rowStrand_apply_one] at h₁
    cases b
    · rw [mem_sideUsed_false] at hm
      have hu' := hu.2
      rw [← Fin.rev_rev m, h.rowRadius_rev] at hu'
      rw [← Fin.rev_rev m]
      exact .inl ⟨c, _, hm, _, (h.rowStrand_eq_rowArch c m.rev h₁ hu'.le).2⟩
    · rw [sideUsed_true] at hm
      exact .inl ⟨c, m, hm, _, (h.rowStrand_eq_rowArch c m h₁ hu.2.le).1⟩
  · exact .inl ⟨c, m, hm, t, rfl⟩
  · exact .inr ⟨c, θ, hc, rfl⟩
  · exfalso
    rcases lt_or_ge t 0 with h' | h'
    · rw [B.eq_left a t ⟨ht.1, h'⟩, rowStrand_apply_one] at h₁
      linarith [ht.1]
    rcases le_or_gt t 1 with h'' | h''
    · linarith [B.apply_one_le a t ⟨h', h''⟩]
    · rw [B.eq_right a t ⟨h'', ht.2⟩, rowStrand_apply_one] at h₁
      linarith [ht.2]

end RowArcs

end Canon.ShadowRow

end
