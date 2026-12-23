/-
The gaps between the points of a set on finitely many parallel lines.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.Thin

/-!
# Gaps

The points `p x` move in the direction of `u`, each to `p x + τ x • u`.  A gap is a segment that a
moving point passes, between two neighbouring points of the set of all ends.  If only finitely many
pairs of points lie behind each other, there are finitely many gaps, and a point that has met the
set of ends moves on through gaps only.

## Main definitions

* `KirbySiebenmann.gaps p τ u`: the gaps, each given by its first point and its length.

## Main results

* `KirbySiebenmann.finite_gaps`, `KirbySiebenmann.gaps_eq_of_mem`: there are finitely many, and they
  do not overlap.
* `KirbySiebenmann.mem_range_or_exists_gap`: the way of a point that has met the set of ends.
-/

open Set

namespace KirbySiebenmann

variable {X V : Type*} [AddCommGroup V] [Module ℝ V] {p : X → V} {τ : X → ℝ} {u : V}

/-- The pairs of points, the first of which moves, that lie behind each other. -/
def movingPairs (p : X → V) (τ : X → ℝ) (u : V) : Set (X × X) :=
  {z | z.1 ≠ z.2 ∧ 0 < τ z.1 ∧ ∃ r : ℝ, p z.2 = p z.1 + r • u}

/-- The **gaps** between neighbouring ends that a moving point passes.  A gap is given by its first
point and its length. -/
def gaps (p : X → V) (τ : X → ℝ) (u : V) : Set (V × ℝ) :=
  {c | 0 < c.2 ∧ (∃ x, c.1 = p x + τ x • u) ∧ (∃ x, c.1 + c.2 • u = p x + τ x • u) ∧
    (∀ r ∈ Ioo 0 c.2, ∀ x, c.1 + r • u ≠ p x + τ x • u) ∧
      ∃ x, ∃ s, 0 ≤ s ∧ s + c.2 ≤ τ x ∧ c.1 = p x + s • u}

/-- If finitely many pairs lie behind each other, there are finitely many gaps. -/
theorem finite_gaps (hu : u ≠ 0) (h : (movingPairs p τ u).Finite) : (gaps p τ u).Finite := by
  have hD := ((h.image Prod.fst).union (h.image Prod.snd))
  have hinj : InjOn (fun c : V × ℝ => (c.1, c.1 + c.2 • u)) univ := fun c _ c' _ h => by
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    rw [h1, add_right_inj] at h2
    exact Prod.ext h1 (smul_left_injective ℝ hu h2)
  refine (((hD.prod hD).image fun z => (p z.1 + τ z.1 • u, p z.2 + τ z.2 • u)).preimage
    (hinj.mono (subset_univ _))).subset ?_
  rintro ⟨a, l⟩ ⟨hl, ⟨y, hy⟩, ⟨y', hy'⟩, -, x, s, hs, hsl, hx⟩
  dsimp only at hl hy hy' hs hsl hx
  have hτ : 0 < τ x := by linarith
  have hpy : p y = p x + (s - τ y) • u := by
    rw [sub_smul, ← add_sub_assoc, ← hx, hy, add_sub_cancel_right]
  have hpy' : p y' = p x + (s + l - τ y') • u := by
    rw [sub_smul, add_smul, ← add_sub_assoc, ← add_assoc, ← hx, hy', add_sub_cancel_right]
  have hne : y ≠ y' := by
    rintro rfl
    rw [← hy, add_eq_left] at hy'
    exact (smul_ne_zero hl.ne' hu) hy'
  refine ⟨(y, y'), ⟨?_, ?_⟩, Prod.ext hy.symm hy'.symm⟩
  · by_cases hxy : x = y
    · exact .inl ⟨(x, y'), ⟨hxy ▸ hne, hτ, _, hpy'⟩, hxy⟩
    · exact .inr ⟨(x, y), ⟨hxy, hτ, _, hpy⟩, rfl⟩
  · by_cases hxy : x = y'
    · exact .inl ⟨(x, y), ⟨hxy ▸ hne.symm, hτ, _, hpy⟩, hxy⟩
    · exact .inr ⟨(x, y'), ⟨hxy, hτ, _, hpy'⟩, rfl⟩

/-- If no pairs lie behind each other, there are no gaps. -/
theorem gaps_eq_empty (hu : u ≠ 0) (h : movingPairs p τ u = ∅) : gaps p τ u = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  rintro ⟨a, l⟩ ⟨hl, ⟨y, hy⟩, ⟨y', hy'⟩, -, x, s, hs, hsl, hx⟩
  dsimp only at hl hy hy' hs hsl hx
  have key {z : X} {r : ℝ} (hz : p x + r • u = p z + τ z • u) : x = z := by
    by_contra hne
    have h' : (x, z) ∈ movingPairs p τ u := ⟨hne, by linarith, r - τ z, by
      rw [sub_smul, ← add_sub_assoc, hz, add_sub_cancel_right]⟩
    exact notMem_empty _ (h ▸ h')
  have h1 := key (hx ▸ hy)
  have h2 := key (r := s + l) (by rw [add_smul, ← add_assoc, ← hx, hy'])
  rw [← h2, h1, ← hy, add_eq_left] at hy'
  exact smul_ne_zero hl.ne' hu hy'

/-- Different gaps do not overlap. -/
theorem gaps_eq_of_mem {c c' : V × ℝ} (hc : c ∈ gaps p τ u) (hc' : c' ∈ gaps p τ u) {r r' : ℝ}
    (hr : r ∈ Ioo 0 c.2) (hr' : r' ∈ Icc 0 c'.2) (h : c.1 + r • u = c'.1 + r' • u) : c = c' := by
  obtain ⟨-, ⟨x, hx⟩, ⟨y, hy⟩, hgap, -⟩ := hc
  obtain ⟨-, ⟨x', hx'⟩, ⟨y', hy'⟩, hgap', -⟩ := hc'
  have h1 : c'.1 = c.1 + (r - r') • u := by rw [sub_smul, ← add_sub_assoc, h, add_sub_cancel_right]
  have h2 : c.1 = c'.1 + (r' - r) • u := by
    rw [sub_smul, ← add_sub_assoc, ← h, add_sub_cancel_right]
  rcases hr'.1.eq_or_lt with h0 | h0
  · rw [← h0, zero_smul, add_zero] at h
    exact (hgap r hr x' (h.trans hx')).elim
  rcases hr'.2.eq_or_lt with h3 | h3
  · exact (hgap r hr y' (h3 ▸ h |>.trans hy')).elim
  rcases lt_trichotomy r r' with h4 | rfl | h4
  · exact (hgap' (r' - r) ⟨by linarith, by linarith [hr.1]⟩ x (h2 ▸ hx)).elim
  · rw [sub_self, zero_smul, add_zero] at h1
    refine Prod.ext h1.symm ?_
    rcases lt_trichotomy c.2 c'.2 with h5 | h5 | h5
    · exact (hgap' c.2 ⟨by linarith [hr.1, hr.2], h5⟩ y (h1 ▸ hy)).elim
    · exact h5
    · exact (hgap c'.2 ⟨h0.trans h3, h5⟩ y' (h1 ▸ hy')).elim
  · exact (hgap (r - r') ⟨by linarith, by linarith [hr.2]⟩ x' (h1 ▸ hx')).elim

/-- A point that has met the set of ends moves on through gaps. -/
theorem mem_range_or_exists_gap (hu : u ≠ 0) (h : (movingPairs p τ u).Finite) {x : X} {t t' : ℝ}
    (ht : 0 ≤ t) (hx : ∃ y, p x + t • u = p y + τ y • u) (htt' : t ≤ t') (ht' : t' ≤ τ x) :
    (∃ y, p x + t' • u = p y + τ y • u) ∨
      ∃ c ∈ gaps p τ u, ∃ r ∈ Icc 0 c.2, p x + t' • u = c.1 + r • u := by
  by_cases hy : ∃ y, p x + t' • u = p y + τ y • u
  · exact .inl hy
  refine .inr ?_
  have htt : t < t' := htt'.lt_of_ne fun h => hy (h ▸ hx)
  have ht2 : t' < τ x := ht'.lt_of_ne fun h => hy ⟨x, h ▸ rfl⟩
  let Q : Set ℝ := {s | ∃ y, p x + s • u = p y + τ y • u}
  have hQ : Q.Finite := by
    have hinj : Function.Injective fun s : ℝ => p x + s • u :=
      (add_right_injective _).comp (smul_left_injective ℝ hu)
    refine ((((h.image Prod.snd).insert x).image fun y => p y + τ y • u).preimage
      hinj.injOn).subset ?_
    rintro s ⟨y, hy⟩
    refine ⟨y, ?_, hy.symm⟩
    by_cases hxy : y = x
    · exact .inl hxy
    · refine .inr ⟨(x, y), ⟨Ne.symm hxy, by linarith, s - τ y, ?_⟩, rfl⟩
      rw [sub_smul, ← add_sub_assoc, hy, add_sub_cancel_right]
  obtain ⟨a, ⟨haQ, hat⟩, ha⟩ := exists_max_image (Q ∩ Iio t') id (hQ.inter_of_left _) ⟨t, hx, htt⟩
  obtain ⟨b, ⟨hbQ, hbt⟩, hb⟩ := exists_min_image (Q ∩ Ioi t') id (hQ.inter_of_left _)
    ⟨τ x, ⟨x, rfl⟩, ht2⟩
  have hta : t ≤ a := ha t ⟨hx, htt⟩
  have hbτ : b ≤ τ x := hb (τ x) ⟨⟨x, rfl⟩, ht2⟩
  have hsm (r : ℝ) : p x + a • u + r • u = p x + (a + r) • u := by rw [add_smul, add_assoc]
  rw [mem_Iio] at hat
  rw [mem_Ioi] at hbt
  refine ⟨(p x + a • u, b - a), ⟨by simp only; linarith, haQ, ?_, fun r hr y hy' => ?_, x, a,
    ht.trans hta, by simp only; linarith, rfl⟩, t' - a, ⟨by linarith, by simp only; linarith⟩, ?_⟩
  · rw [hsm, add_sub_cancel]
    exact hbQ
  · rw [hsm] at hy'
    rcases lt_trichotomy (a + r) t' with h1 | h1 | h1
    · have := ha (a + r) ⟨⟨y, hy'⟩, h1⟩
      simp only [id] at this
      linarith [hr.1]
    · exact hy ⟨y, h1 ▸ hy'⟩
    · have := hb (a + r) ⟨⟨y, hy'⟩, h1⟩
      simp only [id] at this
      linarith [hr.2]
  · rw [hsm, add_sub_cancel]

end KirbySiebenmann
