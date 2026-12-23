/-
The slabs about flat discs of sided numbers, and where two of them meet.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.CollapsedCells
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.FlatBase
import Canon.Lemmas.LowDimensionalTopology.Tower.EdgeLevels
import Canon.Lemmas.LowDimensionalTopology.Tower.SlabPerm
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.FoldedNumbers

/-!
# Slabs about sided discs

The side of a disc makes the offset from it a height on its tetrahedron.  If two slabs have a
common point and agree about nearness to discs and about sides on edges, their heights agree at
the common corners.  So they give the common points one level and one height, and a common middle
point continues to common points at every height.

## Main definitions

* `LowDimensionalTopology.Tower.BandSlot`, `slotHeight`, `IsSlotMatch`.

## Main results

* `LowDimensionalTopology.Tower.slotHeight_eq_of_meet`: heights at common corners.
* `LowDimensionalTopology.Tower.IsSlotMatch.level`, `IsSlotMatch.lift`: common levels and common points.
-/

open Set Function NormalSurface NormalSurfaces NormalSurfaces.Retriangulate
open NormalSurfaces.Haken.Hierarchy LowDimensionalTopology.Tower.LevelSlab

noncomputable section

namespace LowDimensionalTopology.Tower

variable {τ : Type} {N : ℕ} {x : τ × Fin 10 → ℕ}

/-- A flat disc: a tetrahedron, a type and a number. -/
abbrev BandSlot (x : τ × Fin 10 → ℕ) : Type :=
  Σ t : τ, Σ k : Fin 7, Fin (x (t, k.castLE (by norm_num)))

/-- The offset from a disc with the sign of its side, at the corners. -/
def slotHeight (ν : τ × Fin 7 × ℕ → Bool) (p : BandSlot x) (b : Fin 4) : ℝ :=
  (if ν (p.1, p.2.1, p.2.2) then -1 else 1) * (discWeight x p.1 p.2.1 b - ((p.2.2 : ℕ) + 1))

variable {ν : τ × Fin 7 × ℕ → Bool}

/-- The height of a point is its signed offset. -/
theorem height_slotHeight (p : BandSlot x) {v : Fin 4 → ℝ} (hv : ∑ b, v b = 1) :
    height (slotHeight ν p) v = (if ν (p.1, p.2.1, p.2.2) then -1 else 1) *
      (discLevel x p.1 p.2.1 v - ((p.2.2 : ℕ) + 1)) := by
  rw [height_apply, discLevel_eq_sum]
  simp only [slotHeight, mul_sub, mul_left_comm (v _), Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul, hv, one_mul]

/-- The size of a height is the size of the offset. -/
theorem abs_height_slotHeight (p : BandSlot x) {v : Fin 4 → ℝ} (hv : ∑ b, v b = 1) :
    |height (slotHeight ν p) v| = |discLevel x p.1 p.2.1 v - ((p.2.2 : ℕ) + 1)| := by
  rw [height_slotHeight p hv, abs_mul]
  split_ifs <;> simp

/-- The heights at corners are at least one. -/
theorem one_le_abs_slotHeight (hx : IsDiscNumbers x) (p : BandSlot x) (b : Fin 4) :
    1 ≤ |slotHeight ν p b| := by
  obtain ⟨t, k, j⟩ := p
  have hs := isLevelSplit_discWeight hx t k
  have hj : ((j : ℕ) : ℝ) + 1 ≤ x (t, k.castLE (by norm_num)) := by exact_mod_cast j.isLt
  have h0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  rw [slotHeight, abs_mul]
  rw [show |(if ν (t, k, (j : ℕ)) then (-1 : ℝ) else 1)| = 1 by split_ifs <;> simp, one_mul]
  by_cases hb : b ∈ separatedCorners k
  · have := hs.nonpos b hb
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have := hs.le b hb
    rw [abs_of_nonneg (by linarith)]
    linarith

/-- The heights at corners are off the slab. -/
theorem quarter_lt_abs_slotHeight (hx : IsDiscNumbers x) (p : BandSlot x) (b : Fin 4) :
    1 / 4 < |slotHeight ν p b| :=
  lt_of_lt_of_le (by norm_num) (one_le_abs_slotHeight hx p b)

/-- The sign of a height at a corner is read from the side of the disc. -/
theorem slotHeight_neg_iff (hx : IsDiscNumbers x) (p : BandSlot x) (b : Fin 4) :
    slotHeight ν p b < 0 ↔
      xor (decide (b ∈ separatedCorners p.2.1)) (ν (p.1, p.2.1, p.2.2)) = true := by
  obtain ⟨t, k, j⟩ := p
  have hs := isLevelSplit_discWeight hx t k
  have hj : ((j : ℕ) : ℝ) + 1 ≤ x (t, k.castLE (by norm_num)) := by exact_mod_cast j.isLt
  have h0 : (0 : ℝ) ≤ (j : ℕ) := Nat.cast_nonneg _
  by_cases hb : b ∈ separatedCorners k
  · have := hs.nonpos b hb
    cases hν : ν (t, k, (j : ℕ)) <;> simp [slotHeight, hb, hν] <;> linarith
  · have := hs.le b hb
    cases hν : ν (t, k, (j : ℕ)) <;> simp [slotHeight, hb, hν] <;> linarith

/-- Nearness to the discs in terms of the heights. -/
theorem mem_flatBand_iff_slot {t : τ} {v : stdSimplex ℝ (Fin 4)} {S : Set ℝ} :
    v ∈ flatBand x t {r | |r| ∈ S} ↔
      ∃ (k : Fin 7) (j : Fin (x (t, k.castLE (by norm_num)))),
        |height (slotHeight ν (⟨t, k, j⟩ : BandSlot x)) v| ∈ S := by
  constructor
  · rintro ⟨k, j, hj, hr⟩
    exact ⟨k, ⟨j, hj⟩, by rw [abs_height_slotHeight _ (coord_sum v)]; exact hr⟩
  · rintro ⟨k, j, hr⟩
    rw [abs_height_slotHeight _ (coord_sum v)] at hr
    exact ⟨k, j, j.isLt, hr⟩

/-- A point is near one disc of its tetrahedron at most. -/
theorem slot_eq_of_near (hx : IsDiscNumbers x) {t : τ} {k k' : Fin 7}
    {j : Fin (x (t, k.castLE (by norm_num)))} {j' : Fin (x (t, k'.castLE (by norm_num)))}
    {v : stdSimplex ℝ (Fin 4)} (h : |height (slotHeight ν (⟨t, k, j⟩ : BandSlot x)) v| < 1 / 2)
    (h' : |height (slotHeight ν (⟨t, k', j'⟩ : BandSlot x)) v| < 1 / 2) :
    (⟨t, k, j⟩ : BandSlot x) = ⟨t, k', j'⟩ := by
  rw [abs_height_slotHeight _ (coord_sum v)] at h h'
  obtain ⟨rfl, hj⟩ := hx.eq_of_near j.isLt j'.isLt h h'
  rw [Fin.ext hj]

/-- Convex parts of a simplex with vanishing coordinates. -/
theorem convex_supported (a : Fin 4 → ℝ) :
    Convex ℝ {v : Fin 4 → ℝ | v ∈ stdSimplex ℝ (Fin 4) ∧ ∀ c, a c = 0 → v c = 0} := by
  intro v hv w hw r s hr hs hrs
  exact ⟨convex_stdSimplex ℝ (Fin 4) hv.1 hw.1 hr hs hrs, fun c hc => by
    simp [hv.2 c hc, hw.2 c hc]⟩

/-- A moved point of the simplex. -/
theorem comp_symm_mem {v : Fin 4 → ℝ} (hv : v ∈ stdSimplex ℝ (Fin 4)) (f : Equiv.Perm (Fin 4)) :
    v ∘ f.symm ∈ stdSimplex ℝ (Fin 4) :=
  ⟨fun c => hv.1 _, by rw [← hv.2, ← Equiv.sum_comp f]; simp⟩

variable {τ' : Type} {x' : τ' × Fin 10 → ℕ} {ν' : τ' × Fin 7 × ℕ → Bool}

/-- **Heights agree at common corners.**  `a` is in the slab of `p` and, moved by `f`, in that of
`q`; on the face of `a` nearness to discs is the same and so are the sides on edges. -/
theorem slotHeight_eq_of_meet (hx : IsDiscNumbers x) (hx' : IsDiscNumbers x')
    {p : BandSlot x} {q : BandSlot x'} (f : Equiv.Perm (Fin 4)) {a : Fin 4 → ℝ}
    (ha : a ∈ slab (slotHeight ν p)) (ha' : a ∘ f.symm ∈ slab (slotHeight ν' q))
    (htrans : ∀ v v' : stdSimplex ℝ (Fin 4),
      (∀ c, a c = 0 → (v : Fin 4 → ℝ) c = 0) → (v' : Fin 4 → ℝ) = (v : Fin 4 → ℝ) ∘ f.symm →
      ∀ r : ℝ, |r| < 1 / 2 → v ∈ flatBand x p.1 {s | |s| ∈ ({|r|} : Set ℝ)} →
        v' ∈ flatBand x' q.1 {s | |s| ∈ ({|r|} : Set ℝ)})
    (hside : ∀ v : stdSimplex ℝ (Fin 4), (∀ c, a c = 0 → (v : Fin 4 → ℝ) c = 0) →
      (Finset.univ.filter fun c => (v : Fin 4 → ℝ) c ≠ 0).card ≤ 2 →
      height (slotHeight ν p) v = 0 → height (slotHeight ν' q) ((v : Fin 4 → ℝ) ∘ f.symm) = 0 →
      ∀ g, (v : Fin 4 → ℝ) g ≠ 0 → (slotHeight ν p g < 0 ↔ slotHeight ν' q (f g) < 0)) :
    ∀ c, a c ≠ 0 → slotHeight ν' q (f c) = slotHeight ν p c := by
  classical
  set h := slotHeight ν p
  set h' := slotHeight ν' q with hh'
  let F := {v : Fin 4 → ℝ | v ∈ stdSimplex ℝ (Fin 4) ∧ ∀ c, a c = 0 → v c = 0}
  let G := F ∩ height h ⁻¹' Icc (-(1 / 4)) (1 / 4)
  have hG : Convex ℝ G := (convex_supported a).inter ((convex_Icc _ _).linear_preimage _)
  have hsmall : ∀ {v}, v ∈ G → |height h v| < 1 / 2 := fun hv =>
    (abs_le.2 (mem_Icc.1 hv.2)).trans_lt (by norm_num)
  -- the slot of the moved point does not change along the face
  let S : (Σ k : Fin 7, Fin (x' (q.1, k.castLE (by norm_num)))) → Set (Fin 4 → ℝ) := fun m =>
    {v | |height (slotHeight ν' (⟨q.1, m⟩ : BandSlot x')) (v ∘ f.symm)| ≤ 1 / 4}
  have hS : ∀ m, IsClosed (S m) := fun m => by
    have : Continuous fun v : Fin 4 → ℝ =>
        |height (slotHeight ν' (⟨q.1, m⟩ : BandSlot x')) (v ∘ f.symm)| :=
      continuous_abs.comp ((height _).continuous_of_finiteDimensional.comp
        (continuous_pi fun c => continuous_apply _))
    exact isClosed_le this continuous_const
  have hfind : ∀ {v}, v ∈ G → ∃ m : Σ k : Fin 7, Fin (x' (q.1, k.castLE (by norm_num))),
      |height (slotHeight ν' (⟨q.1, m⟩ : BandSlot x')) (v ∘ f.symm)| = |height h v| := by
    intro v hv
    have h1 := htrans ⟨v, hv.1.1⟩ ⟨_, comp_symm_mem hv.1.1 f⟩ hv.1.2 rfl (height h v) (hsmall hv)
      ((mem_flatBand_iff_slot (ν := ν)).2 ⟨p.2.1, p.2.2, rfl⟩)
    obtain ⟨k, j, hkj⟩ := (mem_flatBand_iff_slot (ν := ν')).1 h1
    exact ⟨⟨k, j⟩, hkj⟩
  have hq : ∀ {v}, v ∈ G → |height h' (v ∘ f.symm)| = |height h v| := by
    intro v hv
    have haG : a ∈ G := ⟨⟨ha.1, fun c hc => hc⟩, abs_le.1 ha.2⟩
    have hcov : G ⊆ S q.2 ∪ ⋃ (m) (_ : m ≠ q.2), S m := fun w hw => by
      obtain ⟨m, hm⟩ := hfind hw
      have hwm : w ∈ S m := show _ ≤ _ from hm ▸ abs_le.2 (mem_Icc.1 hw.2)
      rcases eq_or_ne m q.2 with rfl | hne
      exacts [.inl hwm, .inr (mem_iUnion₂.2 ⟨m, hne, hwm⟩)]
    have hdisj : G ∩ (S q.2 ∩ ⋃ (m) (_ : m ≠ q.2), S m) = ∅ := by
      refine eq_empty_iff_forall_notMem.2 ?_
      rintro w ⟨hw, hwq, hwm⟩
      obtain ⟨m, hne, hwm⟩ := mem_iUnion₂.1 hwm
      have e := slot_eq_of_near hx' (t := q.1) (k := m.1) (j := m.2) (k' := q.2.1) (j' := q.2.2)
        (v := ⟨_, comp_symm_mem hw.1.1 f⟩) (lt_of_le_of_lt hwm (by norm_num))
        (lt_of_le_of_lt hwq (by norm_num))
      exact hne (eq_of_heq (Sigma.mk.inj_iff.1 e).2)
    have hGq : G ⊆ S q.2 := by
      by_contra hnot
      obtain ⟨w, hw, hwq⟩ := not_subset.1 hnot
      have := isPreconnected_closed_iff.1 hG.isPreconnected _ _ (hS q.2)
        (isClosed_iUnion_of_finite fun m => isClosed_iUnion_of_finite fun _ => hS m) hcov
        ⟨a, haG, ha'.2⟩ ⟨w, hw, (hcov hw).resolve_left hwq⟩
      rw [hdisj] at this
      exact not_nonempty_empty this
    obtain ⟨m, hm⟩ := hfind hv
    have hle : |height h v| < 1 / 2 := hsmall hv
    have e := slot_eq_of_near hx' (t := q.1) (k := m.1) (j := m.2) (k' := q.2.1) (j' := q.2.2)
      (v := ⟨_, comp_symm_mem hv.1.1 f⟩) (hm ▸ hle) (lt_of_le_of_lt (hGq hv) (by norm_num))
    have em : (⟨q.1, m⟩ : BandSlot x') = q := e
    rw [em] at hm
    exact hm
  -- a corner on each side
  have hone := one_le_abs_slotHeight (ν := ν) hx p
  have hneg : ∃ g, a g ≠ 0 ∧ h g < 0 := by
    by_contra! hcon
    have : 1 ≤ height h a := by
      rw [height_apply, ← ha.1.2]
      refine Finset.sum_le_sum fun c _ => ?_
      rcases eq_or_ne (a c) 0 with h0 | h0
      · simp [h0]
      · have h1 := hone c
        rw [abs_of_nonneg (hcon c h0)] at h1
        exact le_mul_of_one_le_right (ha.1.1 c) h1
    linarith [(abs_le.1 ha.2).2]
  have hpos : ∃ c, a c ≠ 0 ∧ 0 < h c := by
    by_contra! hcon
    have : height h a ≤ -1 := by
      rw [height_apply, ← ha.1.2, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun c _ => ?_
      rcases eq_or_ne (a c) 0 with h0 | h0
      · simp [h0]
      · have h1 := hone c
        rw [abs_of_nonpos (hcon c h0)] at h1
        nlinarith [ha.1.1 c]
    linarith [(abs_le.1 ha.2).1]
  have hpair : ∀ g c, a g ≠ 0 → a c ≠ 0 → h g < 0 → 0 < h c →
      h' (f g) = h g ∧ h' (f c) = h c := by
    intro g c hga hca hg hc
    have hgc : g ≠ c := by rintro rfl; linarith
    have hd : 0 < h c - h g := by linarith
    let s : ℝ → ℝ := fun r => (r - h g) / (h c - h g)
    have h1g : h g ≤ -1 := by linarith [hone g, abs_of_neg hg]
    have h1c : 1 ≤ h c := by linarith [hone c, abs_of_pos hc]
    have hlevel : ∀ r : ℝ, |r| ≤ 1 / 4 → edgePoint g c (s r) ∈ G ∧
        |(1 - s r) * h' (f g) + s r * h' (f c)| = |r| := by
      intro r hr
      obtain ⟨hr₁, hr₂⟩ := abs_le.1 hr
      have hs0 : 0 ≤ s r := div_nonneg (by linarith) hd.le
      have hs1 : s r ≤ 1 := (div_le_one hd).2 (by linarith)
      have hH : height h (edgePoint g c (s r)) = r := by
        rw [height_apply, sum_edgePoint_mul]
        simp only [s]
        field_simp
        ring
      have hmem : edgePoint g c (s r) ∈ G := by
        refine ⟨⟨edgePoint_mem hgc hs0 hs1, fun e he => (edgePoint_apply hgc _).2.2 e ?_ ?_⟩, ?_⟩
        · rintro rfl; exact hga he
        · rintro rfl; exact hca he
        · rw [mem_preimage, hH]; exact abs_le.1 hr
      refine ⟨hmem, ?_⟩
      have e := hq hmem
      rw [hH, height_apply, ← Equiv.sum_comp f] at e
      simpa only [comp_apply, Equiv.symm_apply_apply, sum_edgePoint_mul] using e
    obtain ⟨hz, h0⟩ := hlevel 0 (by norm_num)
    obtain ⟨-, h4⟩ := hlevel (1 / 4) (by norm_num)
    rw [abs_zero, abs_eq_zero] at h0
    have hs0 : s 0 = -h g / (h c - h g) := by simp [s]
    have hratio : h c * h' (f g) = h g * h' (f c) := by
      rw [hs0] at h0
      field_simp at h0
      linarith
    have hsign : (h' (f g) < 0) := by
      refine (hside ⟨_, hz.1.1⟩ hz.1.2 ?_ ?_ ?_ g ?_).1 hg
      · refine (Finset.card_le_card (t := {g, c}) fun e he => ?_).trans Finset.card_le_two
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra! hne
        exact he ((edgePoint_apply hgc _).2.2 e hne.1 hne.2)
      · show height h (edgePoint g c (s 0)) = 0
        rw [height_apply, sum_edgePoint_mul, hs0]
        field_simp
        ring
      · show height h' (edgePoint g c (s 0) ∘ f.symm) = 0
        rw [height_apply, ← Equiv.sum_comp f]
        simpa only [comp_apply, Equiv.symm_apply_apply, sum_edgePoint_mul] using h0
      · show edgePoint g c (s 0) g ≠ 0
        rw [(edgePoint_apply hgc _).1, hs0]
        exact ne_of_gt (by rw [sub_pos, div_lt_one hd]; linarith)
    -- the value at one quarter fixes the factor
    have hk : h' (f g) = (h' (f g) / h g) * h g := (div_mul_cancel₀ _ hg.ne).symm
    set k := h' (f g) / h g
    have hk0 : 0 < k := div_pos_of_neg_of_neg hsign hg
    have hkc : h' (f c) = k * h c := by
      rw [hk] at hratio
      exact mul_left_cancel₀ hg.ne (by linarith)
    have : (1 - s (1 / 4)) * h' (f g) + s (1 / 4) * h' (f c) = k * (1 / 4) := by
      rw [hk, hkc]
      simp only [s]
      field_simp
      ring
    rw [this, abs_of_pos (by positivity), abs_of_pos (by norm_num)] at h4
    have : k = 1 := by linarith
    rw [hk, hkc, this, one_mul, one_mul]
    exact ⟨rfl, rfl⟩
  intro c hca
  obtain ⟨g₀, hg₀, hg₀'⟩ := hneg
  obtain ⟨c₀, hc₀, hc₀'⟩ := hpos
  rcases lt_or_gt_of_ne (fun e : h c = 0 => by linarith [hone c, abs_eq_zero.2 e]) with hc | hc
  · exact (hpair c c₀ hca hc₀ hc hc₀').1
  · exact (hpair g₀ c hg₀ hca hg₀' hc).2

variable {N' : ℕ} {V : τ → Fin 4 → Fin N} {V' : τ' → Fin 4 → Fin N'}
  {π : (Fin N → ℝ) →ₗ[ℝ] (Fin N' → ℝ)}

/-- The point `a` of the slab of `p` is the point `b` of that of `q` under `π`, with equal heights
at the corners of their face. -/
def IsSlotMatch (ν : τ × Fin 7 × ℕ → Bool) (ν' : τ' × Fin 7 × ℕ → Bool)
    (V : τ → Fin 4 → Fin N) (V' : τ' → Fin 4 → Fin N') (π : (Fin N → ℝ) →ₗ[ℝ] (Fin N' → ℝ))
    (p : BandSlot x) (q : BandSlot x') (a b : Fin 4 → ℝ) : Prop :=
  ∃ f : Equiv.Perm (Fin 4), b = a ∘ f.symm ∧
    (∀ c, a c ≠ 0 → slotHeight ν' q (f c) = slotHeight ν p c) ∧
    ∀ w : Fin 4 → ℝ, (∀ c, a c = 0 → w c = 0) →
      π (placeMap V p.1 w) = placeMap V' q.1 (w ∘ f.symm)

/-- **Common points have one level and one height.** -/
theorem IsSlotMatch.level (hx : IsDiscNumbers x) (hx' : IsDiscNumbers x') {p : BandSlot x}
    {q : BandSlot x'} {a b : Fin 4 → ℝ} (hm : IsSlotMatch ν ν' V V' π p q a b)
    (ha : a ∈ slab (slotHeight ν p)) :
    π (placeMap V p.1 (slabMap (slotHeight ν p) a).1) =
        placeMap V' q.1 (slabMap (slotHeight ν' q) b).1 ∧
      (slabMap (slotHeight ν' q) b).2 = (slabMap (slotHeight ν p) a).2 := by
  obtain ⟨f, rfl, hh, hpl⟩ := hm
  obtain ⟨-, e⟩ := slabMap_perm (quarter_lt_abs_slotHeight hx p) (quarter_lt_abs_slotHeight hx' q)
    (f := f) (M := {c | a c = 0}) (fun c hc => hh c hc) ha fun c hc => hc
  rw [e]
  exact ⟨hpl _ fun c hc =>
    (slabMap_eq_zero_iff (quarter_lt_abs_slotHeight hx p) ha c).2 hc, rfl⟩

/-- **Common middle points go on to common points at every height.** -/
theorem IsSlotMatch.lift (hx : IsDiscNumbers x) (hx' : IsDiscNumbers x') {p : BandSlot x}
    {q : BandSlot x'} {a b v v' : Fin 4 → ℝ} (hm : IsSlotMatch ν ν' V V' π p q a b)
    (hv : v ∈ slab (slotHeight ν p)) (hv' : v' ∈ slab (slotHeight ν' q))
    (ha : (slabMap (slotHeight ν p) v).1 = a) (hb : (slabMap (slotHeight ν' q) v').1 = b)
    (hr : (slabMap (slotHeight ν p) v).2 = (slabMap (slotHeight ν' q) v').2) :
    π (placeMap V p.1 v) = placeMap V' q.1 v' := by
  obtain ⟨f, hba, hh, hpl⟩ := hm
  have hzero : ∀ c, a c = 0 → v c = 0 := fun c hc =>
    (slabMap_eq_zero_iff (quarter_lt_abs_slotHeight hx p) hv c).1 (ha ▸ hc)
  obtain ⟨hmem, e⟩ := slabMap_perm (quarter_lt_abs_slotHeight hx p)
    (quarter_lt_abs_slotHeight hx' q) (f := f) (M := {c | a c = 0}) (fun c hc => hh c hc) hv hzero
  rw [hpl v hzero, (bijOn_slabMap (quarter_lt_abs_slotHeight hx' q)).injOn hmem hv'
    (e.trans (Prod.ext (by rw [ha, ← hba, hb]) hr))]

/-- The relabelling of a placed point. -/
theorem pushLabels_placeMap (σ : Fin N → Fin N') (t : τ) (w : Fin 4 → ℝ) :
    Fintype.linearCombination ℝ (fun i => (Pi.single (σ i) 1 : Fin N' → ℝ)) (placeMap V t w) =
      ∑ b, w b • Pi.single (σ (V t b)) 1 := by
  simp [placeMap, LinearMap.sum_apply, map_sum, Fintype.linearCombination_apply_single]

/-- **A permutation carries a point to the relabelled point.** -/
theorem exists_perm_of_place (hV : ∀ t, Injective (V t)) (hV' : ∀ u, Injective (V' u))
    (σ : Fin N → Fin N') {t : τ} {u : τ'} {a b : Fin 4 → ℝ}
    (hσ : InjOn σ {i | placeMap V t a i ≠ 0})
    (he : Fintype.linearCombination ℝ (fun i => (Pi.single (σ i) 1 : Fin N' → ℝ))
      (placeMap V t a) = placeMap V' u b) :
    ∃ f : Equiv.Perm (Fin 4), b = a ∘ f.symm ∧ (∀ c, a c ≠ 0 → V' u (f c) = σ (V t c)) ∧
      ∀ w : Fin 4 → ℝ, (∀ c, a c = 0 → w c = 0) →
        Fintype.linearCombination ℝ (fun i => (Pi.single (σ i) 1 : Fin N' → ℝ)) (placeMap V t w) =
          placeMap V' u (w ∘ f.symm) := by
  classical
  have hne : ∀ c, a c ≠ 0 → V t c ∈ {i | placeMap V t a i ≠ 0} := fun c hc => by
    rwa [mem_ofPred_eq, placeMap_apply_label hV]
  have hex : ∀ c, a c ≠ 0 → ∃ c', V' u c' = σ (V t c) ∧ b c' = a c := by
    intro c hc
    have hval : placeMap V' u b (σ (V t c)) = a c := by
      rw [← he, pushLabels_placeMap, Finset.sum_apply]
      refine (Finset.sum_eq_single c (fun e _ hec => ?_) (by simp)).trans (by simp)
      rcases eq_or_ne (a e) 0 with h0 | h0
      · simp [h0]
      · simp [show σ (V t c) ≠ σ (V t e) from fun hs =>
          hec (hV t (hσ (hne c hc) (hne e h0) hs)).symm]
    by_cases hex : ∃ c', V' u c' = σ (V t c)
    · obtain ⟨c', hc'⟩ := hex
      exact ⟨c', hc', by rw [← hval, ← hc', placeMap_apply_label hV']⟩
    · push Not at hex
      rw [placeMap_apply_of_notMem u b hex] at hval
      exact absurd hval.symm hc
  choose g hg hgv using hex
  have hgi : Injective fun c : {c // a c ≠ 0} => g c.1 c.2 := fun c d e => Subtype.ext <|
    hV t <| hσ (hne _ c.2) (hne _ d.2) (by rw [← hg c.1 c.2, ← hg d.1 d.2]; exact congrArg _ e)
  let e : {c // a c ≠ 0} ≃ {c' // c' ∈ range fun c : {c // a c ≠ 0} => g c.1 c.2} :=
    Equiv.ofInjective _ hgi
  let f := e.extendSubtype
  have hf : ∀ c (hc : a c ≠ 0), f c = g c hc := fun c hc =>
    Equiv.extendSubtype_apply_of_mem e c hc
  have hpl : ∀ w : Fin 4 → ℝ, (∀ c, a c = 0 → w c = 0) →
      Fintype.linearCombination ℝ (fun i => (Pi.single (σ i) 1 : Fin N' → ℝ)) (placeMap V t w) =
        placeMap V' u (w ∘ f.symm) := fun w hw => by
    rw [pushLabels_placeMap]
    simp only [placeMap, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply,
      comp_apply]
    rw [← Equiv.sum_comp f fun c => w (f.symm c) • (Pi.single (V' u c) 1 : Fin N' → ℝ)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases eq_or_ne (a c) 0 with h0 | h0
    · simp [hw c h0]
    · rw [Equiv.symm_apply_apply, hf c h0, hg c h0]
  refine ⟨f, ?_, fun c hc => by rw [hf c hc, hg c hc], hpl⟩
  exact placeMap_injective hV' u (he.symm.trans (hpl a fun _ h => h))

/-- **Two slabs of one family match where they meet.** -/
theorem isSlotMatch_of_place {W : τ → Fin 4 → Fin N} (hy : IsLabelledNumbers W x)
    (hν : IsEdgeSideChoice W x ν) {p q : BandSlot x} {a b : Fin 4 → ℝ}
    (ha : a ∈ slab (slotHeight ν p)) (hb : b ∈ slab (slotHeight ν q))
    (he : placeMap W p.1 a = placeMap W q.1 b) :
    IsSlotMatch ν ν W W LinearMap.id p q a b := by
  have hid : Fintype.linearCombination ℝ (fun i => (Pi.single (id i) 1 : Fin N → ℝ)) =
      LinearMap.id := LinearMap.ext fun z => by
    simp [Fintype.linearCombination_apply, ← pi_eq_sum_univ']
  obtain ⟨f, rfl, hlab, hpl⟩ := exists_perm_of_place hy.label_injective hy.label_injective id
    (injOn_id _) (t := p.1) (u := q.1) (a := a) (b := b) (by rw [hid]; exact he)
  simp only [hid, LinearMap.id_apply] at hpl
  refine ⟨f, rfl, slotHeight_eq_of_meet hy.numbers hy.numbers f ha hb
    (fun v v' hv hv' r hr hband => ?_) (fun v hv hcard hp hq g hg => ?_), hpl⟩
  · refine (hy.mem_flatBand_iff (fun s hs => by simpa using hs) (fun s hs => ?_)
      (by rw [hpl _ hv, hv'])).2 hband
    rw [mem_ofPred_eq, mem_singleton_iff] at hs
    rwa [hs]
  · obtain ⟨t, k, j⟩ := p
    obtain ⟨u, k', j'⟩ := q
    have hpiece : ∀ (t : τ) (k : Fin 7) (j : Fin (x (t, k.castLE (by norm_num))))
        (w : stdSimplex ℝ (Fin 4)), height (slotHeight ν (⟨t, k, j⟩ : BandSlot x)) w = 0 →
        w ∈ flatPiece x t k j := fun t k j w hw => by
      have := abs_height_slotHeight (ν := ν) (⟨t, k, j⟩ : BandSlot x) (coord_sum w)
      rw [hw, abs_zero, eq_comm, abs_eq_zero, sub_eq_zero] at this
      exact mem_flatPiece_iff.2 this
    rw [slotHeight_neg_iff hy.numbers, slotHeight_neg_iff hy.numbers]
    rw [hν t u k k' j j' v ⟨_, comp_symm_mem v.2 f⟩ g (f g) j.isLt j'.isLt (hpiece t k j v hp)
      (hpiece u k' j' ⟨_, comp_symm_mem v.2 f⟩ hq) (hpl _ hv) hcard hg
      (hlab g fun h0 => hg (hv g h0)).symm]

end LowDimensionalTopology.Tower
