/-
Rescaling the time of a movie's surface is an isotopy fixed on the boundary of the box.
-/
import Canon.Lemmas.Analysis.InterpolationInverse
import Canon.Lemmas.BarNatan.Reparam
import Canon.Topology.Knot.Khovanov.BarNatan.Movie

/-!
# Rescaling the time of a movie

A smooth increasing change of time that is the identity outside `(0, 1)` carries a surface in
`Y × [0, 1]` to a surface isotopic to it within `W × (0, 1)`, provided the surface is a cylinder
over the points at which a cutoff supported in `W` differs from `1`: the change of time is
switched off towards the walls of `W`, where it would move vertical segments along themselves.

Consequently the surface of the one-frame movie, in which the frame is played in the second half
of the time, is isotopic to the surface of the frame whenever the frame stands still near both
ends of its time.

## Main results

* `BarNatan.isotopicIn_image_reparam`: changes of time are isotopies.
* `BarNatan.isotopicIn_movieTrace_nil_cons`: the unit law of stacking frames.
-/

open Set
open scoped ContDiff

universe v

namespace BarNatan

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A change of time `L`, the identity outside `(0, 1)`, carries a set `S` within the times
`[0, 1]` to a set isotopic to it within `W × (0, 1)`, if a cutoff `χ` vanishing off `W` is `1`
except at points over which `S` is a cylinder. -/
theorem isotopicIn_image_reparam {L : ℝ → ℝ} (hL : ContDiff ℝ ∞ L) (hL' : ∀ t, 0 < deriv L t)
    (h0 : ∀ t, t ≤ 0 → L t = t) (h1 : ∀ t, 1 ≤ t → L t = t) {W : Set Y} {χ : Y → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hW : ∀ y ∉ W, χ y = 0) {S : Set (Y × ℝ)}
    (hS : ∀ y t, (y, t) ∈ S → t ∈ Icc (0 : ℝ) 1)
    (hwall : ∀ y, χ y ≠ 1 → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
      (y, t) ∈ S → (y, t') ∈ S) :
    IsotopicIn (W ×ˢ Ioo 0 1) S ((fun p => (p.1, L p.2)) '' S) := by
  obtain ⟨G, hG, hG₁, hG₂⟩ := Real.exists_contDiff_inverse_interpolation hL
    Real.smoothTransition.contDiff hL' Real.smoothTransition.nonneg Real.smoothTransition.le_one
    h0 h1
  -- the fibres of the isotopy at time `1` keep the unit interval
  have hkeep : ∀ c t, t ∈ Icc (0 : ℝ) 1 →
      t + Real.smoothTransition c * (L t - t) ∈ Icc (0 : ℝ) 1 := fun c t ht => by
    have hm := (Real.strictMono_interpolation hL hL' (Real.smoothTransition.nonneg c)
      (Real.smoothTransition.le_one c)).monotone
    have hlo := hm ht.1
    have hhi := hm ht.2
    simp only [h0 0 le_rfl, h1 1 le_rfl, sub_self, mul_zero, add_zero] at hlo hhi
    exact ⟨hlo, hhi⟩
  have hkeep' : ∀ c v, v ∈ Icc (0 : ℝ) 1 → G (c, v) ∈ Icc (0 : ℝ) 1 := fun c v hv => by
    have hm := Real.strictMono_interpolation hL hL' (Real.smoothTransition.nonneg c)
      (Real.smoothTransition.le_one c)
    constructor <;> by_contra hc
    · have h := hm (not_le.1 hc)
      simp only [hG₂ c v, h0 0 le_rfl, sub_self, mul_zero, add_zero] at h
      linarith [hv.1]
    · have h := hm (not_le.1 hc)
      simp only [hG₂ c v, h1 1 le_rfl, sub_self, mul_zero, add_zero] at h
      linarith [hv.2]
  refine ⟨fun x => (x.2.1, x.2.2 + Real.smoothTransition (x.1 * χ x.2.1) * (L x.2.2 - x.2.2)),
    fun x => (x.2.1, G (x.1 * χ x.2.1, x.2.2)),
    contDiff_snd.fst.prodMk (contDiff_snd.snd.add
      ((Real.smoothTransition.contDiff.comp (contDiff_fst.mul (hχ.comp contDiff_snd.fst))).mul
        ((hL.comp contDiff_snd.snd).sub contDiff_snd.snd))),
    contDiff_snd.fst.prodMk
      (hG.comp ((contDiff_fst.mul (hχ.comp contDiff_snd.fst)).prodMk contDiff_snd.snd)),
    fun s x => ⟨Prod.ext rfl (hG₁ _ _), Prod.ext rfl (hG₂ _ _)⟩, fun x => ?_,
    fun s x hx => ?_, ?_⟩
  · simp [Real.smoothTransition.zero]
  · obtain ⟨y, t⟩ := x
    rcases not_and_or.1 (mt mem_prod.2 hx) with h | h
    · simp [hW y h, Real.smoothTransition.zero]
    · have hLt : L t = t := by
        rcases not_and_or.1 h with h | h
        · exact h0 t (not_lt.1 h)
        · exact h1 t (not_lt.1 h)
      simp [hLt]
  · ext ⟨y, v⟩
    simp only [mem_image, Prod.exists, Prod.mk.injEq, one_mul]
    by_cases hy : χ y = 1
    · constructor <;> rintro ⟨y', t, ht, rfl, rfl⟩ <;> refine ⟨y', t, ht, rfl, ?_⟩ <;>
        simp [hy, Real.smoothTransition.one]
    · constructor <;> rintro ⟨y', t, ht, rfl, rfl⟩
      · have hv := hkeep (χ y') t (hS _ _ ht)
        obtain ⟨u, hu⟩ : ∃ u ∈ Icc (0 : ℝ) 1, L u =
            t + Real.smoothTransition (χ y') * (L t - t) := by
          have := intermediate_value_Icc zero_le_one hL.continuous.continuousOn
          rw [h0 0 le_rfl, h1 1 le_rfl] at this
          exact this hv
        exact ⟨y', u, hwall y' hy t (hS _ _ ht) u hu.1 ht, rfl, hu.2⟩
      · have hLt : L t ∈ Icc (0 : ℝ) 1 := by
          have hm := (strictMono_of_deriv_pos hL').monotone
          have hlo := hm (hS _ _ ht).1
          have hhi := hm (hS _ _ ht).2
          rw [h0 0 le_rfl] at hlo
          rw [h1 1 le_rfl] at hhi
          exact ⟨hlo, hhi⟩
        exact ⟨y', G (χ y', L t),
          hwall y' hy t (hS _ _ ht) _ (hkeep' _ _ hLt) ht, rfl, hG₂ _ _⟩

variable {V : Type*} [Quiver.{v} V] (A : V → Set Y) (S : ∀ {a b : V}, (a ⟶ b) → Set (Y × ℝ))

/-- **Unit law of stacking.**  If the frame `e` shows the picture `A a` during the times
`[0, δ]`, stands still during `[1 - δ, 1]` and, where the cutoff `χ` differs from `1`, is the
cylinder over `A a`, then the surface of the movie with the single frame `e` is isotopic within
`W × (0, 1)` to the surface of `e`. -/
theorem isotopicIn_movieTrace_nil_cons {a b : V} (e : a ⟶ b) {δ : ℝ} (hδ : 0 < δ)
    (hS : ∀ y t, (y, t) ∈ S e → t ∈ Icc (0 : ℝ) 1)
    (hbot : ∀ y, ∀ t ∈ Icc (0 : ℝ) δ, (y, t) ∈ S e ↔ y ∈ A a)
    (htop : ∀ y, ∀ t ∈ Icc (1 - δ) 1, (y, t) ∈ S e ↔ (y, (1 : ℝ)) ∈ S e)
    {W : Set Y} {χ : Y → ℝ} (hχ : ContDiff ℝ ∞ χ) (hW : ∀ y ∉ W, χ y = 0)
    (hwall : ∀ y, χ y ≠ 1 → ∀ t ∈ Icc (0 : ℝ) 1, (y, t) ∈ S e ↔ y ∈ A a) :
    IsotopicIn (W ×ˢ Ioo 0 1) (S e) (movieTrace A S (Quiver.Path.nil.cons e)) := by
  obtain ⟨ε, hε, hεδ, hε'⟩ : ∃ ε, 0 < ε ∧ ε ≤ δ ∧ ε < 1 / 2 :=
    ⟨min δ (1 / 3), lt_min hδ (by norm_num), min_le_left _ _,
      (min_le_right _ _).trans_lt (by norm_num)⟩
  obtain ⟨L, hL, hL', hlo, hmid, hhi⟩ := Reparam.exists_upper hε hε'
  have h0 : ∀ t, t ≤ 0 → L t = t := fun t ht => hlo t (by linarith)
  have h1 : ∀ t, 1 ≤ t → L t = t := fun t ht => hhi t (by linarith)
  have hm : StrictMono L := strictMono_of_deriv_pos hL'
  -- at every time the frame agrees with the movie at the new time
  have key : ∀ y, ∀ t ∈ Icc (0 : ℝ) 1,
      ((y, t) ∈ S e ↔ (y, L t) ∈ movieTrace A S (Quiver.Path.nil.cons e)) := by
    intro y t ht
    have hLlo : 0 ≤ L t := h0 0 le_rfl ▸ hm.monotone ht.1
    have hLhi : L t ≤ 1 := h1 1 le_rfl ▸ hm.monotone ht.2
    have hiff : (y, L t) ∈ movieTrace A S (Quiver.Path.nil.cons e) ↔
        (y ∈ A a ∧ L t ≤ 1 / 2) ∨ (y, 2 * L t - 1) ∈ S e := by
      simp only [movieTrace, mem_union, mem_image, mem_ofPred_eq, Prod.exists, Prod.mk.injEq]
      constructor
      · rintro (⟨y', u, ⟨hA, hu⟩, rfl, hu'⟩ | ⟨y', u, hu, rfl, hu'⟩)
        · exact Or.inl ⟨hA, by linarith [hu.2]⟩
        · exact Or.inr (by rwa [show 2 * L t - 1 = u by linarith])
      · rintro (⟨hA, hh⟩ | h)
        · exact Or.inl ⟨y, 2 * L t, ⟨hA, ⟨by linarith, by linarith⟩⟩, rfl, by ring⟩
        · exact Or.inr ⟨y, 2 * L t - 1, h, rfl, by ring⟩
    rw [hiff]
    rcases le_or_gt t ε with htl | htl
    · have hLε : L t ≤ (ε + 1) / 2 := hmid ε le_rfl (by linarith) ▸ hm.monotone htl
      rw [hbot y t ⟨ht.1, htl.trans hεδ⟩]
      refine ⟨fun h => ?_, ?_⟩
      · rcases le_or_gt (L t) (1 / 2) with hh | hh
        · exact Or.inl ⟨h, hh⟩
        · exact Or.inr ((hbot y _ ⟨by linarith, by linarith⟩).2 h)
      · rintro (h | h)
        · exact h.1
        · exact (hbot y _ ⟨(hS _ _ h).1, by linarith⟩).1 h
    · have hL2 : 1 / 2 < L t := by
        have h := hm htl
        rw [hmid ε le_rfl (by linarith)] at h
        linarith
      refine Iff.trans ?_ (or_iff_right fun h => hL2.not_ge h.2).symm
      rcases le_or_gt t (1 - ε) with htr | htr
      · rw [hmid t htl.le htr, show 2 * ((t + 1) / 2) - 1 = t by ring]
      · have hLr : (1 - ε + 1) / 2 ≤ L t :=
          hmid (1 - ε) (by linarith) le_rfl ▸ hm.monotone htr.le
        rw [htop y t ⟨by linarith, ht.2⟩, htop y (2 * L t - 1) ⟨by linarith, by linarith⟩]
  have himg : (fun p => (p.1, L p.2)) '' S e = movieTrace A S (Quiver.Path.nil.cons e) := by
    ext ⟨y, v⟩
    simp only [mem_image, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨y', t, ht, rfl, rfl⟩
      exact (key y' t (hS _ _ ht)).1 ht
    · intro h
      have hv : v ∈ Icc (0 : ℝ) 1 := by
        rcases h with ⟨⟨y', u⟩, ⟨-, hu⟩, he⟩ | ⟨⟨y', u⟩, hu, he⟩ <;>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        · exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
        · exact ⟨by linarith [(hS _ _ hu).1], by linarith [(hS _ _ hu).2]⟩
      have hu := intermediate_value_Icc zero_le_one hL.continuous.continuousOn
      rw [h0 0 le_rfl, h1 1 le_rfl] at hu
      obtain ⟨t, ht, rfl⟩ := hu hv
      exact ⟨y, t, (key y t ht).2 h, rfl, rfl⟩
  rw [← himg]
  exact isotopicIn_image_reparam hL hL' h0 h1 hχ hW hS fun y hy t ht t' ht' h =>
    (hwall y hy t' ht').2 ((hwall y hy t ht).1 h)

end BarNatan
