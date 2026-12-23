/-
The pairs of a chord and its reversal solve the Maurer–Cartan equation.
-/
import Canon.BorderedFloer.BorderedAlgebra
import Canon.Lemmas.BorderedFloer.ChordAlgebra.SingleChords
import Canon.Lemmas.BorderedFloer.CountModule.Coefficients
import Canon.Lemmas.BorderedFloer.Twist.Basic

/-!
# The identity bimodule of a pointed matched circle

The elements `I(s) a(c) ⊗ I(sᶜ) a(-c)`, for the chords `c` and the sets `s` of pairs, form the
type DD identity bimodule of `A(Z)` and `A(-Z)`: a composable pair of chords is a term of the
differential on one side, and the other ordered pairs cancel in couples.

## Main definition

* `BorderedFloer.chordPairs Z`: the twist data of these pairs.
-/

open Finset

namespace BorderedFloer

open MatchedAlgebra Strand PointedMatchedCircle

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- The chord with the reversed orientation, in `-Z`. -/
def revChord {n : ℕ} (c : Fin n × Fin n) : Fin n × Fin n :=
  (c.2.rev, c.1.rev)

/-- Reversing the orientation keeps the pairs of points. -/
theorem reverse_matching_rev (Z : PointedMatchedCircle k) (p : Fin (4 * k)) :
    Z.reverse.matching p.rev = Z.matching p := by
  simp [PointedMatchedCircle.reverse]

/-- The set of pairs after a chord. -/
def afterChord (Z : PointedMatchedCircle k) (s : Finset (Fin (2 * k)))
    (c : Fin (4 * k) × Fin (4 * k)) : Finset (Fin (2 * k)) :=
  insert (Z.matching c.2) (s.erase (Z.matching c.1))

namespace MatchedAlgebra

/-- A chord that starts outside the initial pairs kills the element of a set of chords. -/
theorem idempotent_mul_chordElement_eq_zero {s : Finset (Fin (2 * k))}
    {ρ : Finset (Fin (4 * k) × Fin (4 * k))} {c : Fin (4 * k) × Fin (4 * k)} (hc : c ∈ ρ)
    (h : Z.matching c.1 ∉ s) : idempotent Z s * chordElement Z ρ = 0 := by
  classical
  apply toStrands_injective
  ext f
  rw [idempotent_mul_apply, chordElement_coeff]
  show _ = (0 : ZMod 2)
  split_ifs with h₁ h₂ <;> try rfl
  exact absurd (h₁ ▸ mem_image_of_mem _ (fst_mem_source (h₂.2.symm ▸ hc))) h

/-- A single chord ends in the pairs after it. -/
theorem idempotent_mul_chordElement_mul_idempotent (s : Finset (Fin (2 * k)))
    (c : Fin (4 * k) × Fin (4 * k)) :
    idempotent Z s * chordElement Z {c} * idempotent Z (afterChord Z s c) =
      idempotent Z s * chordElement Z {c} := by
  classical
  apply toStrands_injective
  ext f
  rw [mul_idempotent_apply]
  by_cases h : (idempotent Z s * chordElement Z {c}).toStrands f = 0
  · simp [h]
  rw [if_pos]
  rw [idempotent_mul_apply, chordElement_coeff] at h
  split_ifs at h with h₁ h₂ <;> try exact absurd rfl h
  rw [image_target h₂.1, h₁, h₂.2]
  ext i
  simp [afterChord]
  tauto

/-- Two abutting chords multiply to their union on initial pairs that miss the middle one. -/
theorem idempotent_mul_chordElement_mul_of_composable {s : Finset (Fin (2 * k))}
    {i m j : Fin (4 * k)} (him : i < m) (hmj : m < j) (hs : Z.matching m ∉ s) :
    idempotent Z s * (chordElement Z {(i, m)} * chordElement Z {(m, j)}) =
      idempotent Z s * chordElement Z {(i, j)} := by
  classical
  apply toStrands_injective
  ext h
  rw [idempotent_mul_apply, idempotent_mul_apply]
  split_ifs with hsrc
  swap
  · rfl
  change ((chordElement Z {(i, m)}).toStrands * (chordElement Z {(m, j)}).toStrands) h = _
  rw [StrandsAlgebra.mul_apply, ← Fintype.sum_prod_type', chordElement_coeff]
  have hm : m ∉ h.source := fun hm => hs (hsrc ▸ mem_image_of_mem _ hm)
  have key : ∀ p : Strand (4 * k) × Strand (4 * k),
      (if Composable p.1 p.2 ∧ p.1.comp p.2 = h then
        (chordElement Z {(i, m)}).toStrands p.1 * (chordElement Z {(m, j)}).toStrands p.2
        else 0) ≠ 0 →
      (Z.IsSection h ∧ h.moving = {(i, j)}) ∧ p.1.source = h.source ∧ p.1.moving = {(i, m)} ∧
        p.2.source = p.1.target ∧ p.2.moving = {(m, j)} := by
    intro p hp
    rw [ne_eq, ite_eq_right_iff, Classical.not_imp, chordElement_coeff, chordElement_coeff] at hp
    obtain ⟨⟨hc, rfl⟩, hp⟩ := hp
    have hf := left_ne_zero_of_mul hp
    have hg := right_ne_zero_of_mul hp
    simp only [ne_eq, ite_eq_right_iff, Classical.not_imp] at hf hg
    obtain ⟨⟨hf, hfm⟩, -⟩ := hf
    obtain ⟨⟨hg, hgm⟩, -⟩ := hg
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, (target_comp hc.1).2.symm, hfm, hc.1.symm, hgm⟩
    · rw [(target_comp hc.1).2]
      exact hf.1
    · rw [(target_comp hc.1).1]
      exact hg.2
    have ef : p.1.1 i = some m := (mem_moving.1 (hfm ▸ mem_singleton_self (i, m))).1
    have eg : p.2.1 m = some j := (mem_moving.1 (hgm ▸ mem_singleton_self (m, j))).1
    ext ⟨a, b⟩
    simp only [mem_moving, comp_apply, Option.bind_eq_some_iff, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨x, hx, hb⟩, hab⟩
      by_cases hax : a = x
      · subst hax
        have : (a, b) ∈ p.2.moving := mem_moving.2 ⟨hb, hab⟩
        rw [hgm, mem_singleton, Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        exact absurd (p.1.inj hx ef) him.ne'
      · have : (a, x) ∈ p.1.moving := mem_moving.2 ⟨hx, hax⟩
        rw [hfm, mem_singleton, Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        exact ⟨rfl, Option.some.inj (hb.symm.trans eg)⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨⟨m, ef, eg⟩, (him.trans hmj).ne⟩
  by_cases hh : Z.IsSection h ∧ h.moving = {(i, j)}
  · rw [if_pos hh]
    obtain ⟨eij, -⟩ := mem_moving.1 (hh.2 ▸ mem_singleton_self (i, j))
    obtain ⟨f1, f2, f3⟩ := moveOne_spec (σ := (i, m)) him (mem_source.2 ⟨j, eij⟩) hm
    set f := moveOne h.source (i, m) him hm
    have hj : j ∉ h.source := fun hj => by
      have := apply_eq_self hj fun l hl => by
        rw [hh.2, mem_singleton, Prod.mk.injEq] at hl
        exact (him.trans hmj).ne' hl.1
      exact (him.trans hmj).ne' (h.inj this eij)
    have hjt : j ∉ f.target := by
      rw [f3]
      simp [hmj.ne', hj]
    obtain ⟨g1, g2, g3⟩ := moveOne_spec (σ := (m, j)) hmj (f3 ▸ mem_insert_self _ _) hjt
    set g := moveOne f.target (m, j) hmj hjt
    have hmovc : (f.comp g).moving = {(i, j)} := by
      ext ⟨a, b⟩
      simp only [mem_moving, comp_apply, Option.bind_eq_some_iff, mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨x, hx, hb⟩, hab⟩
        by_cases hax : a = x
        · subst hax
          have : (a, b) ∈ g.moving := mem_moving.2 ⟨hb, hab⟩
          rw [g2, mem_singleton, Prod.mk.injEq] at this
          exact absurd (mem_source.2 ⟨a, hx⟩) (this.1 ▸ f1.symm ▸ hm)
        · have : (a, x) ∈ f.moving := mem_moving.2 ⟨hx, hax⟩
          rw [f2, mem_singleton, Prod.mk.injEq] at this
          obtain ⟨rfl, rfl⟩ := this
          exact ⟨rfl, Option.some.inj
            (hb.symm.trans (mem_moving.1 (g2 ▸ mem_singleton_self (x, j))).1)⟩
      · rintro ⟨rfl, rfl⟩
        exact ⟨⟨m, (mem_moving.1 (f2 ▸ mem_singleton_self (a, m))).1,
          (mem_moving.1 (g2 ▸ mem_singleton_self (m, b))).1⟩, (him.trans hmj).ne⟩
    have hcomp : f.comp g = h :=
      ext_of_source_moving ((target_comp g1.symm).2.trans f1) (hmovc.trans hh.2.symm)
    have hinv : Composable f g := by
      refine ⟨g1.symm, ?_⟩
      rw [inv_of_moving_singleton f2, inv_of_moving_singleton g2, inv_of_moving_singleton hmovc,
        hcomp, f1, g1, f3, ← card_union_of_disjoint (disjoint_left.2 fun x h₁ h₂ => by
          simp only [between, mem_filter] at h₁ h₂; omega)]
      congr 1
      ext x
      simp only [between, mem_union, mem_filter, mem_insert, mem_erase]
      grind
    have hsect : Z.IsSection f ∧ Z.IsSection g := by
      obtain ⟨hs₁, hs₂⟩ := hh.1
      have hmid : Set.InjOn Z.matching f.target := by
        rw [f3]
        intro a ha b hb e
        simp only [coe_insert, coe_erase, Set.mem_insert_iff, Set.mem_sdiff, mem_coe,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | ⟨ha, -⟩ <;> rcases hb with rfl | ⟨hb, -⟩
        · rfl
        · exact absurd (e ▸ hsrc ▸ mem_image_of_mem _ hb) hs
        · exact absurd (e ▸ hsrc ▸ mem_image_of_mem _ ha) hs
        · exact hs₁ ha hb e
      refine ⟨⟨?_, hmid⟩, ?_, ?_⟩
      · rw [f1]
        exact hs₁
      · rw [g1]
        exact hmid
      · rw [← (target_comp g1.symm).1, hcomp]
        exact hs₂
    rw [Finset.sum_eq_single (f, g)]
    · rw [if_pos ⟨hinv, hcomp⟩, chordElement_coeff, chordElement_coeff, if_pos ⟨hsect.1, f2⟩,
        if_pos ⟨hsect.2, g2⟩, mul_one]
    · rintro ⟨f', g'⟩ - hne
      by_contra hval
      obtain ⟨-, e1, e2, e3, e4⟩ := key _ hval
      dsimp only at e1 e2 e3 e4
      have ef : f' = f := ext_of_source_moving (e1.trans f1.symm) (e2.trans f2.symm)
      exact hne (Prod.ext ef
        (ext_of_source_moving ((e3.trans (by rw [ef])).trans g1.symm) (e4.trans g2.symm)))
    · simp
  · rw [if_neg hh]
    exact Finset.sum_eq_zero fun p _ => by_contra fun hp => hh (key p hp).1

/-- The displacement of a strand diagram: the sum of the final minus that of the initial points. -/
def displacement {n : ℕ} (f : Strand n) : ℤ :=
  ∑ j ∈ f.target, (j : ℤ) - ∑ i ∈ f.source, (i : ℤ)

/-- Every coefficient off displacement `≥ N` vanishes. -/
def HasDisplacement (N : ℕ) (a : MatchedAlgebra Z) : Prop :=
  ∀ h, a.toStrands h ≠ 0 → (N : ℤ) ≤ displacement h

/-- A non-empty single chord moves a point up. -/
theorem hasDisplacement_idempotent_mul_chordElement (s : Finset (Fin (2 * k)))
    {c : Fin (4 * k) × Fin (4 * k)} (hc : c.1 < c.2) :
    HasDisplacement 1 (idempotent Z s * chordElement Z {c}) := by
  classical
  intro h hh
  rw [idempotent_mul_apply, chordElement_coeff] at hh
  split_ifs at hh with h₁ h₂ <;> try exact absurd rfl hh
  obtain ⟨e, -⟩ := mem_moving.1 (h₂.2 ▸ mem_singleton_self c)
  have hc2 : c.2 ∉ h.source := fun hs => by
    have := apply_eq_self hs fun l hl => by
      rw [h₂.2, mem_singleton] at hl
      exact hc.ne' (congrArg Prod.fst hl)
    exact hc.ne' (h.inj this e)
  have hc1 : c.1 ∈ h.source := mem_source.2 ⟨_, e⟩
  have ht : h.target = insert c.2 (h.source.erase c.1) := by
    rw [target_eq, h₂.2]
    ext x
    simp only [image_singleton, mem_union, mem_sdiff, mem_singleton, mem_insert, mem_erase]
    tauto
  rw [displacement, ht, Finset.sum_insert (by simp [hc2]),
    ← Finset.add_sum_erase _ _ hc1]
  have : (c.1 : ℤ) < c.2 := by exact_mod_cast hc
  push_cast
  omega

/-- Displacements add under the product. -/
theorem HasDisplacement.mul {M N : ℕ} {a b : MatchedAlgebra Z} (ha : HasDisplacement M a)
    (hb : HasDisplacement N b) : HasDisplacement (M + N) (a * b) := by
  intro h hh
  change (a.toStrands * b.toStrands) h ≠ 0 at hh
  rw [StrandsAlgebra.mul_apply] at hh
  obtain ⟨f, -, hf⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
  obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
  rw [ne_eq, ite_eq_right_iff, Classical.not_imp] at hg
  obtain ⟨⟨hc, rfl⟩, hne⟩ := hg
  have := ha f (left_ne_zero_of_mul hne)
  have := hb g (right_ne_zero_of_mul hne)
  simp only [displacement, (target_comp hc.1).1, (target_comp hc.1).2, hc.1, Nat.cast_add] at *
  omega

/-- A product of sufficiently many elements of positive displacement vanishes. -/
theorem eq_zero_of_hasDisplacement {N : ℕ} (hN : 4 * k * (4 * k) < N) {a : MatchedAlgebra Z}
    (ha : HasDisplacement N a) : a = 0 := by
  apply toStrands_injective
  ext h
  by_contra hne
  have h₁ := ha h hne
  have h₂ : ∑ j ∈ h.target, (j : ℤ) ≤ (4 * k * (4 * k) : ℕ) := by
    refine (Finset.sum_le_card_nsmul _ _ ((4 * k : ℕ) : ℤ) fun j _ => ?_).trans ?_
    · exact_mod_cast j.2.le
    · rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.cast_le]
      exact Nat.mul_le_mul_right _ ((card_le_univ _).trans (Fintype.card_fin _).le)
  have h₃ : 0 ≤ ∑ i ∈ h.source, (i : ℤ) := Finset.sum_nonneg fun i _ => Int.natCast_nonneg _
  simp only [displacement] at h₁
  omega

end MatchedAlgebra

variable (Z) in
/-- The chords, as pairs of their ends. -/
def chords : Finset (Fin (4 * k) × Fin (4 * k)) :=
  univ.filter fun c => c.1 < c.2

section Identity

variable {R : Type*} [AddCommGroup R] [Module (ZMod 2) R]
  (Φ : MatchedAlgebra Z →ₗ[ZMod 2] MatchedAlgebra Z.reverse →ₗ[ZMod 2] R)
  (s : Finset (Fin (2 * k)))

/-- A bilinear form between the summands of complementary initial pairs. -/
noncomputable def atPairs (α : MatchedAlgebra Z) (β : MatchedAlgebra Z.reverse) : R :=
  Φ (idempotent Z s * α) (idempotent Z.reverse sᶜ * β)

/-- A chord and a reversed chord that need a pair on both sides pair to zero. -/
theorem atPairs_eq_zero {ρ σ : Finset (Fin (4 * k) × Fin (4 * k))}
    {c d : Fin (4 * k) × Fin (4 * k)} (hc : c ∈ ρ) (hd : revChord d ∈ σ)
    (h : Z.matching c.1 = Z.matching d.2) :
    atPairs Φ s (chordElement Z ρ) (chordElement Z.reverse σ) = 0 := by
  by_cases hs : Z.matching c.1 ∈ s
  · rw [atPairs, idempotent_mul_chordElement_eq_zero hd, map_zero]
    simp only [revChord, reverse_matching_rev, Finset.mem_compl, not_not]
    exact h ▸ hs
  · rw [atPairs, idempotent_mul_chordElement_eq_zero hc hs, map_zero, LinearMap.zero_apply]

/-- The forward composable pair is a term of the differential of the second factor. -/
theorem atPairs_composable {i m j : Fin (4 * k)} (him : i < m) (hmj : m < j) :
    atPairs Φ s (chordElement Z {(i, m)} * chordElement Z {(m, j)})
        (chordElement Z.reverse {revChord (i, m)} * chordElement Z.reverse {revChord (m, j)}) =
      atPairs Φ s (chordElement Z {(i, j)})
        (chordElement Z.reverse {(j.rev, m.rev), (m.rev, i.rev)}) := by
  simp only [revChord]
  have hne : i.rev ≠ j.rev := fun e => (him.trans hmj).ne (Fin.rev_injective e)
  rw [chordElement_mul_chordElement (σ := (m.rev, i.rev)) (τ := (j.rev, m.rev)) hne]
  by_cases hM : Z.matching i = Z.matching j
  · rw [if_neg fun h => h.2.1 (by simp [reverse_matching_rev, hM]),
      atPairs_eq_zero Φ s (c := (i, j)) (d := (m, j)) (mem_singleton_self _) (by simp [revChord]) hM]
    simp [atPairs]
  rw [if_pos ⟨fun e => hmj.ne (Fin.rev_injective e), by simpa [reverse_matching_rev] using hM,
    fun h => absurd h.1 (not_lt.2 (Fin.rev_le_rev.2 hmj.le))⟩, Finset.pair_comm]
  by_cases hs : Z.matching m ∈ s
  · rw [atPairs, atPairs, idempotent_mul_chordElement_eq_zero (c := (m.rev, i.rev)) (by simp)
      (by simpa [reverse_matching_rev] using hs), map_zero, map_zero]
  · rw [atPairs, atPairs, idempotent_mul_chordElement_mul_of_composable him hmj hs]

/-- The backward composable pair is a term of the differential of the first factor. -/
theorem atPairs_composable_rev {i m j : Fin (4 * k)} (him : i < m) (hmj : m < j) :
    atPairs Φ s (chordElement Z {(m, j)} * chordElement Z {(i, m)})
        (chordElement Z.reverse {revChord (m, j)} * chordElement Z.reverse {revChord (i, m)}) =
      atPairs Φ s (chordElement Z {(i, m), (m, j)})
        (chordElement Z.reverse {revChord (i, j)}) := by
  simp only [revChord]
  rw [chordElement_mul_chordElement (σ := (m, j)) (τ := (i, m)) (him.trans hmj).ne']
  by_cases hM : Z.matching i = Z.matching j
  · rw [if_neg fun h => h.2.1 hM.symm,
      atPairs_eq_zero Φ s (c := (i, m)) (d := (i, j)) (by simp) (by simp [revChord]) hM]
    simp [atPairs]
  rw [if_pos ⟨him.ne', fun e => hM e.symm, fun h => absurd h.1 (not_lt.2 him.le)⟩,
    Finset.pair_comm]
  by_cases hs : Z.matching m ∈ s
  · rw [atPairs, atPairs, idempotent_mul_chordElement_mul_of_composable
      (Fin.rev_lt_rev.2 hmj) (Fin.rev_lt_rev.2 him) (by simp [reverse_matching_rev, hs])]
  · simp [atPairs, idempotent_mul_chordElement_eq_zero (Z := Z) (s := s) (c := (m, j))
      (ρ := {(i, m), (m, j)}) (by simp) hs]

open Classical in
/-- Chords that do not abut contribute symmetrically, and a chord with itself not at all. -/
theorem atPairs_other {c d : Fin (4 * k) × Fin (4 * k)} (h₁ : c.2 ≠ d.1) (h₂ : d.2 ≠ c.1) :
    atPairs Φ s (chordElement Z {c} * chordElement Z {d})
        (chordElement Z.reverse {revChord c} * chordElement Z.reverse {revChord d}) =
      if c.1 ≠ d.1 ∧ c.2 ≠ d.2 ∧ Z.matching c.2 ≠ Z.matching d.1 ∧
          Z.matching d.2 ≠ Z.matching c.1 ∧ ¬ DoubleCrosses c d ∧ ¬ DoubleCrosses d c then
        atPairs Φ s (chordElement Z {c, d}) (chordElement Z.reverse {revChord c, revChord d})
      else 0 := by
  have hD : DoubleCrosses (revChord c) (revChord d) ↔ DoubleCrosses d c := by
    simp only [DoubleCrosses, revChord, Fin.rev_lt_rev]
    tauto
  have hne : (revChord c).2 ≠ (revChord d).1 := fun e => h₂ (Fin.rev_injective e).symm
  rw [chordElement_mul_chordElement h₁, chordElement_mul_chordElement hne]
  simp only [hD]
  simp only [revChord, reverse_matching_rev, ne_eq, Fin.rev_inj]
  split_ifs <;> first | rfl | (simp [atPairs]; done) | (exfalso; tauto)

/-- The Maurer–Cartan equation of the chord pairs on complementary initial pairs. -/
theorem atPairs_maurerCartan (h2 : ∀ r : R, r + r = 0) :
    (∑ c ∈ chords (k := k), atPairs Φ s (differential (chordElement Z {c}))
        (chordElement Z.reverse {revChord c})) +
      ∑ q ∈ chords (k := k) ×ˢ chords,
        atPairs Φ s (chordElement Z {q.1} * chordElement Z {q.2})
          (chordElement Z.reverse {revChord q.1} * chordElement Z.reverse {revChord q.2}) =
      ∑ c ∈ chords (k := k), atPairs Φ s (chordElement Z {c})
        (differential (chordElement Z.reverse {revChord c})) := by
  classical
  set F := fun q : (Fin (4 * k) × Fin (4 * k)) × (Fin (4 * k) × Fin (4 * k)) =>
    atPairs Φ s (chordElement Z {q.1} * chordElement Z {q.2})
      (chordElement Z.reverse {revChord q.1} * chordElement Z.reverse {revChord q.2}) with hF
  set P := chords (k := k) ×ˢ chords (k := k)
  set T := ((chords (k := k)) ×ˢ (univ : Finset (Fin (4 * k)))).filter
    fun t => t.1.1 < t.2 ∧ t.2 < t.1.2
  have hfwd : ∑ q ∈ P.filter (fun q => q.1.2 = q.2.1), F q = ∑ c ∈ chords (k := k),
      atPairs Φ s (chordElement Z {c}) (differential (chordElement Z.reverse {revChord c})) := by
    refine Eq.trans (b := ∑ t ∈ T, atPairs Φ s (chordElement Z {t.1})
      (chordElement Z.reverse {(t.1.2.rev, t.2.rev), (t.2.rev, t.1.1.rev)})) ?_ ?_
    · refine Finset.sum_nbij' (fun q => ((q.1.1, q.2.2), q.1.2))
        (fun t => ((t.1.1, t.2), (t.2, t.1.2))) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨⟨i, m⟩, ⟨m', j⟩⟩ h
        simp only [P, T, chords, mem_filter, mem_product, mem_univ, true_and,
          and_true] at h ⊢
        obtain ⟨⟨h1, h2⟩, rfl⟩ := h
        exact ⟨h1.trans h2, h1, h2⟩
      · rintro ⟨⟨i, j⟩, m⟩ h
        simp only [P, T, chords, mem_filter, mem_product, mem_univ, true_and,
          and_true] at h ⊢
        exact h.2
      · rintro ⟨⟨i, m⟩, ⟨m', j⟩⟩ h
        simp only [mem_filter] at h
        obtain ⟨-, rfl⟩ := h
        rfl
      · rintro ⟨⟨i, j⟩, m⟩ -
        rfl
      · rintro ⟨⟨i, m⟩, ⟨m', j⟩⟩ h
        simp only [P, chords, mem_filter, mem_product, mem_univ, true_and] at h
        obtain ⟨⟨h1, h2⟩, rfl⟩ := h
        exact atPairs_composable Φ s h1 h2
    · rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun c hc => ?_
      simp only [chords, mem_filter, mem_univ, true_and] at hc
      rw [differential_chordElement (revChord c) (Fin.rev_lt_rev.2 hc)]
      simp only [atPairs, Finset.mul_sum, map_sum]
      rw [← Finset.sum_filter]
      refine Finset.sum_nbij' Fin.rev Fin.rev ?_ ?_ (fun p _ => Fin.rev_rev p)
        (fun p _ => Fin.rev_rev p) fun p _ => rfl
      · intro p hp
        obtain ⟨-, h₁, h₂⟩ := mem_filter.1 hp
        exact mem_filter.2 ⟨mem_univ _, Fin.rev_lt_rev.2 h₂, Fin.rev_lt_rev.2 h₁⟩
      · intro p hp
        obtain ⟨-, h₁, h₂⟩ := mem_filter.1 hp
        exact mem_filter.2 ⟨mem_univ _, Fin.lt_rev_iff.1 h₂, Fin.rev_lt_iff.1 h₁⟩
  have hbwd : ∑ q ∈ P.filter (fun q => q.2.2 = q.1.1), F q = ∑ c ∈ chords (k := k),
      atPairs Φ s (differential (chordElement Z {c})) (chordElement Z.reverse {revChord c}) := by
    refine Eq.trans (b := ∑ t ∈ T, atPairs Φ s (chordElement Z {(t.1.1, t.2), (t.2, t.1.2)})
      (chordElement Z.reverse {revChord t.1})) ?_ ?_
    · refine Finset.sum_nbij' (fun q => ((q.2.1, q.1.2), q.1.1))
        (fun t => ((t.2, t.1.2), (t.1.1, t.2))) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨⟨m, j⟩, ⟨i, m'⟩⟩ h
        simp only [P, T, chords, mem_filter, mem_product, mem_univ, true_and,
          and_true] at h ⊢
        obtain ⟨⟨h1, h2⟩, rfl⟩ := h
        exact ⟨h2.trans h1, h2, h1⟩
      · rintro ⟨⟨i, j⟩, m⟩ h
        simp only [P, T, chords, mem_filter, mem_product, mem_univ, true_and,
          and_true] at h ⊢
        exact ⟨h.2.2, h.2.1⟩
      · rintro ⟨⟨m, j⟩, ⟨i, m'⟩⟩ h
        simp only [mem_filter] at h
        obtain ⟨-, rfl⟩ := h
        rfl
      · rintro ⟨⟨i, j⟩, m⟩ -
        rfl
      · rintro ⟨⟨m, j⟩, ⟨i, m'⟩⟩ h
        simp only [P, chords, mem_filter, mem_product, mem_univ, true_and] at h
        obtain ⟨⟨h1, h2⟩, rfl⟩ := h
        exact atPairs_composable_rev Φ s h2 h1
    · rw [Finset.sum_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun c hc => ?_
      simp only [chords, mem_filter, mem_univ, true_and] at hc
      rw [differential_chordElement c hc, ← Finset.sum_filter]
      simp only [atPairs, Finset.mul_sum, map_sum, LinearMap.sum_apply]
  have hrest : ∑ q ∈ P.filter (fun q => q.1.2 ≠ q.2.1 ∧ q.2.2 ≠ q.1.1), F q = 0 := by
    refine Finset.sum_involution (fun q _ => (q.2, q.1)) ?_ ?_ ?_ ?_
    · rintro ⟨c, d⟩ h
      obtain ⟨-, h₁, h₂⟩ := mem_filter.1 h
      simp only [hF]
      rw [atPairs_other Φ s h₁ h₂, atPairs_other Φ s h₂ h₁, Finset.pair_comm d c,
        Finset.pair_comm (revChord d) (revChord c)]
      refine (congrArg (_ + ·) (if_congr ?_ rfl rfl)).trans (h2 _)
      exact ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a.symm, b.symm, d, c, f, e⟩,
        fun ⟨a, b, c, d, e, f⟩ => ⟨a.symm, b.symm, d, c, f, e⟩⟩
    · rintro ⟨c, d⟩ h hne e
      obtain ⟨-, h₁, h₂⟩ := mem_filter.1 h
      obtain rfl : d = c := congrArg Prod.fst e
      exact hne ((atPairs_other Φ s h₁ h₂).trans (if_neg fun hc => hc.1 rfl))
    · rintro ⟨c, d⟩ h
      obtain ⟨hP, h₁, h₂⟩ := mem_filter.1 h
      obtain ⟨hc, hd⟩ := mem_product.1 hP
      exact mem_filter.2 ⟨mem_product.2 ⟨hd, hc⟩, h₂, h₁⟩
    · exact fun _ _ => rfl
  have hsplit : ∑ q ∈ P, F q = ∑ q ∈ P.filter (fun q => q.1.2 = q.2.1), F q +
      (∑ q ∈ P.filter (fun q => q.2.2 = q.1.1), F q +
        ∑ q ∈ P.filter (fun q => q.1.2 ≠ q.2.1 ∧ q.2.2 ≠ q.1.1), F q) := by
    simp only [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp only [P, chords, mem_filter, mem_product, mem_univ, true_and] at hq
    by_cases h₁ : q.1.2 = q.2.1
    · have h₂ : q.2.2 ≠ q.1.1 := fun e => absurd hq.2 (not_lt.2 (e.le.trans (hq.1.le.trans h₁.le)))
      simp only [h₁, h₂, ne_eq, not_true, false_and, if_true, if_false, add_zero]
    · by_cases h₂ : q.2.2 = q.1.1 <;>
        simp only [h₁, h₂, ne_eq, not_true, not_false_eq_true, and_false, and_self, if_true,
          if_false, add_zero, zero_add]
  rw [hsplit, hfwd, hbwd, hrest, add_zero, add_left_comm, h2, add_zero]

end Identity

variable (Z) in
/-- The chords with the sets of pairs where their element and that of their reversal are not
zero. -/
abbrev ChordPair : Type :=
  {p : (Fin (4 * k) × Fin (4 * k)) × Finset (Fin (2 * k)) //
    p.1.1 < p.1.2 ∧ Z.matching p.1.1 ∈ p.2 ∧ Z.matching p.1.2 ∉ p.2}

/-- The complement of the pairs after a chord are those after the reversed chord. -/
theorem afterChord_compl (p : ChordPair Z) :
    (afterChord Z p.1.2 p.1.1)ᶜ = afterChord Z.reverse p.1.2ᶜ (revChord p.1.1) := by
  obtain ⟨⟨c, s⟩, -, h1, h2⟩ := p
  ext i
  simp only [afterChord, revChord, reverse_matching_rev, mem_compl, mem_insert, mem_erase]
  grind

/-- A bilinear sum over the chord pairs is a sum over all chords and sets of pairs. -/
theorem sum_chordPair {R : Type*} [AddCommGroup R]
    (F : (Fin (4 * k) × Fin (4 * k)) → Finset (Fin (2 * k)) → R)
    (hF : ∀ c s, Z.matching c.1 ∉ s ∨ Z.matching c.2 ∈ s → F c s = 0) :
    ∑ p : ChordPair Z, F p.1.1 p.1.2 = ∑ s, ∑ c ∈ chords (k := k), F c s := by
  classical
  rw [← Finset.sum_subtype (univ.filter fun p : (Fin (4 * k) × Fin (4 * k)) × Finset (Fin (2 * k)) =>
    p.1.1 < p.1.2 ∧ Z.matching p.1.1 ∈ p.2 ∧ Z.matching p.1.2 ∉ p.2) (by simp)
    (fun p => F p.1 p.2), Finset.sum_filter, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [chords, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c.1 < c.2 <;> by_cases hg : Z.matching c.1 ∈ s ∧ Z.matching c.2 ∉ s
  · simp [hc, hg]
  · rw [if_neg fun h => hg h.2, if_pos hc, hF c s (by tauto)]
  · simp [hc]
  · simp [hc]

variable (Z) in
/-- The twist data of the pairs of a chord and its reversal. -/
@[reducible]
noncomputable def chordPairs : TwistData (borderedDGA Z) (borderedDGA Z.reverse) where
  Index := ChordPair Z
  left p := idempotent Z p.1.2 * chordElement Z {p.1.1}
  right p := idempotent Z.reverse p.1.2ᶜ * chordElement Z.reverse {revChord p.1.1}
  tgt p := afterChord Z p.1.2 p.1.1
  σ s := sᶜ
  left_tgt _ := idempotent_mul_chordElement_mul_idempotent _ _
  right_tgt p := by
    simp only [borderedDGA, afterChord_compl]
    exact idempotent_mul_chordElement_mul_idempotent _ _
  bound := 4 * k * (4 * k) + 1
  prod_eq_zero l hl := by
    refine eq_zero_of_hasDisplacement (Nat.lt_of_succ_le hl) ?_
    clear hl
    induction l with
    | nil =>
      intro h hh
      simp only [List.map_nil, List.prod_nil, one_apply, ne_eq, ite_eq_right_iff,
        Classical.not_imp, moving_eq_empty] at hh
      obtain ⟨⟨-, hh⟩, -⟩ := hh
      rw [hh.eq_idStrand]
      simp [displacement, (target_idStrand _).1, (target_idStrand _).2.1]
    | cons p l ih =>
      rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
      exact (hasDisplacement_idempotent_mul_chordElement _ (Fin.rev_lt_rev.2 p.2.1)).mul ih
  maurerCartan Φ := by
    classical
    simp only [borderedDGA]
    have h2 : ∀ r : MatchedAlgebra Z.reverse, r + r = 0 := fun r => by
      rw [← two_smul (ZMod 2) r, show (2 : ZMod 2) = 0 from rfl, zero_smul]
    have hzero : ∀ (c : Fin (4 * k) × Fin (4 * k)) (s : Finset (Fin (2 * k))),
        Z.matching c.1 ∉ s ∨ Z.matching c.2 ∈ s →
        idempotent Z s * chordElement Z {c} = 0 ∨
          idempotent Z.reverse sᶜ * chordElement Z.reverse {revChord c} = 0 := fun c s h =>
      h.imp (idempotent_mul_chordElement_eq_zero (mem_singleton_self _)) fun h =>
        idempotent_mul_chordElement_eq_zero (mem_singleton_self _)
          (by simpa [revChord, reverse_matching_rev] using h)
    have hd : ∀ {Z' : PointedMatchedCircle k} (t : Finset (Fin (2 * k))) (a : MatchedAlgebra Z'),
        differential (idempotent Z' t * a) = idempotent Z' t * differential a := fun t a => by
      rw [differential_mul, differential_idempotent, zero_mul, zero_add]
    have hpair : ∀ p p' : ChordPair Z,
        Φ (idempotent Z p.1.2 * chordElement Z {p.1.1} *
            (idempotent Z p'.1.2 * chordElement Z {p'.1.1}))
          (idempotent Z.reverse p.1.2ᶜ * chordElement Z.reverse {revChord p.1.1} *
            (idempotent Z.reverse p'.1.2ᶜ * chordElement Z.reverse {revChord p'.1.1})) =
        if p'.1.2 = afterChord Z p.1.2 p.1.1 then
          atPairs Φ p.1.2 (chordElement Z {p.1.1} * chordElement Z {p'.1.1})
            (chordElement Z.reverse {revChord p.1.1} * chordElement Z.reverse {revChord p'.1.1})
        else 0 := by
      intro p p'
      rw [← mul_assoc (idempotent Z p.1.2 * chordElement Z {p.1.1}) (idempotent Z p'.1.2),
        ← idempotent_mul_chordElement_mul_idempotent p.1.2 p.1.1,
        mul_assoc (idempotent Z p.1.2 * chordElement Z {p.1.1}) (idempotent Z _),
        idempotent_mul_idempotent]
      by_cases h : p'.1.2 = afterChord Z p.1.2 p.1.1
      · rw [if_pos h.symm, if_pos h, idempotent_mul_chordElement_mul_idempotent, h,
          afterChord_compl, ← mul_assoc (idempotent Z.reverse _ * chordElement Z.reverse _),
          idempotent_mul_chordElement_mul_idempotent, atPairs, mul_assoc, mul_assoc]
      · rw [if_neg (Ne.symm h), if_neg h]
        simp
    simp only [hpair, hd]
    have hright : ∀ (p : ChordPair Z),
        ∑ p' : ChordPair Z, (if p'.1.2 = afterChord Z p.1.2 p.1.1 then
          atPairs Φ p.1.2 (chordElement Z {p.1.1} * chordElement Z {p'.1.1})
            (chordElement Z.reverse {revChord p.1.1} * chordElement Z.reverse {revChord p'.1.1})
          else 0) = ∑ d ∈ chords (k := k),
          atPairs Φ p.1.2 (chordElement Z {p.1.1} * chordElement Z {d})
            (chordElement Z.reverse {revChord p.1.1} * chordElement Z.reverse {revChord d}) := by
      intro p
      rw [sum_chordPair (fun d u => if u = afterChord Z p.1.2 p.1.1 then
          atPairs Φ p.1.2 (chordElement Z {p.1.1} * chordElement Z {d})
            (chordElement Z.reverse {revChord p.1.1} * chordElement Z.reverse {revChord d})
          else 0)]
      · rw [Finset.sum_eq_single (afterChord Z p.1.2 p.1.1)]
        · simp
        · intro u _ hu
          simp [hu]
        · simp
      · intro d u hdu
        split_ifs with hu
        swap
        · rfl
        subst hu
        rw [atPairs, ← mul_assoc, ← mul_assoc,
          ← idempotent_mul_chordElement_mul_idempotent p.1.2 p.1.1,
          ← idempotent_mul_chordElement_mul_idempotent (Z := Z.reverse) p.1.2ᶜ (revChord p.1.1),
          ← afterChord_compl, mul_assoc _ (idempotent Z _), mul_assoc _ (idempotent Z.reverse _)]
        rcases hzero d _ hdu with h | h <;> simp [h]
    simp only [hright]
    rw [sum_chordPair (fun c s => Φ (idempotent Z s * differential (chordElement Z {c}))
        (idempotent Z.reverse sᶜ * chordElement Z.reverse {revChord c})),
      sum_chordPair (fun c s => ∑ d ∈ chords (k := k),
        atPairs Φ s (chordElement Z {c} * chordElement Z {d})
          (chordElement Z.reverse {revChord c} * chordElement Z.reverse {revChord d})),
      sum_chordPair (fun c s => Φ (idempotent Z s * chordElement Z {c})
        (idempotent Z.reverse sᶜ * differential (chordElement Z.reverse {revChord c}))),
      ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [← Finset.sum_product' (chords (k := k)) (chords (k := k))]
      exact atPairs_maurerCartan Φ s h2
    all_goals intro c s hcs
    · rcases hzero c s hcs with h | h <;> simp [← hd, h]
    · refine Finset.sum_eq_zero fun d _ => ?_
      rw [atPairs, ← mul_assoc, ← mul_assoc]
      rcases hzero c s hcs with h | h <;> simp [h]
    · rcases hzero c s hcs with h | h <;> simp [← hd, h]

end BorderedFloer
