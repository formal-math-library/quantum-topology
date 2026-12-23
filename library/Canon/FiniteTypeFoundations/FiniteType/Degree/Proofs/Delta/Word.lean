/-
The word of a drawn braid word between vertical lines.
-/
import Canon.Other.Proofs.Lemmas.FiniteType.Layered.Strands
import Canon.Lemmas.Tangle.GraphBraid.Levels

/-!
# The word of a drawn braid word

The strands of a braid word, drawn in a window between vertical lines, are a braid of graphs.
Its diagram reads as the letters of the word from the last one, which is drawn lowest, to the
first one.

## Main definitions

* `FiniteTypeFoundations.braidSlabs`.

## Main results

* `FiniteTypeFoundations.isMorseWord_tangle_strands`.
-/

open Set TangleB
open Autonomous.WordCat (Slab)
open Canon (BraidWord BraidGroup.left BraidGroup.right)
open Canon.BraidWord (Layer)
open Real (smoothTransition)

noncomputable section

namespace FiniteTypeFoundations

variable {m : ℕ}

/-- The slabs of a braid word from the lowest letter upwards; `col` gives the signs at the top. -/
def braidSlabs (l r : List Bool) :
    BraidWord m → (Fin m → Bool) → List (Slab RibbonCat.sig)
  | [], _ => []
  | a :: w, col =>
    braidSlabs l r w (col ∘ Equiv.swap (BraidGroup.left a.1) (BraidGroup.right a.1)) ++
      [⟨l ++ ((List.finRange m).take a.1).map col,
        .box (a.2, col (BraidGroup.right a.1), col (BraidGroup.left a.1)),
        ((List.finRange m).drop (a.1 + 2)).map col ++ r⟩]

/-- The positions of the strands do not depend on the sides on which they pass. -/
theorem layer_x_flat (w : BraidWord m) (p : Fin m) (u : ℝ) :
    Layer.x (w.map fun l => some (l.1, (0 : ℝ))) p u = Layer.x (Layer.ofWord w) p u := by
  induction w generalizing p u with
  | nil => rfl
  | cons l w ih => simp only [List.map_cons, Layer.ofWord, Layer.x, Layer.perm] at ih ⊢; rw [ih]

/-- Strands without sides stay in the plane. -/
theorem layer_y_flat (w : BraidWord m) (p : Fin m) (u : ℝ) :
    Layer.y (w.map fun l => some (l.1, (0 : ℝ))) p u = 0 := by
  induction w generalizing p u with
  | nil => rfl
  | cons l w ih =>
    rw [List.map_cons, Layer.y, ih]
    simp [Layer.push]

/-- Where the layers of a word carry a position does not depend on the sides. -/
theorem layer_bottom_flat (w : BraidWord m) :
    Layer.bottom (w.map fun l => some (l.1, (0 : ℝ))) = Layer.bottom (Layer.ofWord w) := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    simp only [List.map_cons, Layer.ofWord, Layer.bottom, Layer.perm] at ih ⊢
    rw [ih]

/-- In the layer of a letter the strand in a position moves to the exchanged one. -/
theorem layer_x_letter (pre : BraidWord m) (a : Fin (m - 1) × Bool) (post : BraidWord m)
    (p : Fin m) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) :
    Layer.x (Layer.ofWord (pre ++ a :: post)) p (pre.length + v) =
      (Equiv.swap (BraidGroup.left a.1) (BraidGroup.right a.1)
          (Layer.bottom (Layer.ofWord pre) p) : ℝ) + 1 +
        ((Layer.bottom (Layer.ofWord pre) p : ℝ) -
          (Equiv.swap (BraidGroup.left a.1) (BraidGroup.right a.1)
            (Layer.bottom (Layer.ofWord pre) p) : ℝ)) * (1 - smoothTransition v) := by
  simp only [Layer.ofWord]
  rw [List.map_append, List.map_cons, Layer.x_append, List.length_map,
    add_sub_cancel_left, Layer.x_below _ _ (by rw [List.length_map]; linarith), Layer.x,
    Layer.x_above _ _ (by linarith : v - 1 ≤ 0)]
  simp only [Layer.perm]
  ring

/-- In the middle of the layer of a letter the exchanged strands are at half depth. -/
theorem layer_y_letter (pre : BraidWord m) (a : Fin (m - 1) × Bool) (post : BraidWord m)
    (p : Fin m) :
    Layer.y (Layer.ofWord (pre ++ a :: post)) p (pre.length + 1 / 2) =
      Layer.push (some (a.1, if a.2 then (1 : ℝ) else -1))
        (Layer.bottom (Layer.ofWord pre) p) / 2 := by
  have hb : Canon.BraidWord.layerBump (1 / 2) = 1 := by
    rw [Canon.BraidWord.layerBump, smoothTransition.one_of_one_le (by norm_num),
      smoothTransition.one_of_one_le (by norm_num), mul_one]
  simp only [Layer.ofWord]
  rw [List.map_append, List.map_cons, Layer.y_append, List.length_map,
    add_sub_cancel_left, Layer.y_below _ _ (by rw [List.length_map]; linarith), Layer.y,
    Layer.y_above _ _ (by norm_num : (1 / 2 : ℝ) - 1 ≤ 0), hb]
  ring

/-- Two strands of a word are over the same point only in the middle of a layer which exchanges
them. -/
theorem exists_letter_of_x_eq (w : BraidWord m) {p q : Fin m} (hne : p ≠ q) {u : ℝ}
    (hx : Layer.x (Layer.ofWord w) p u = Layer.x (Layer.ofWord w) q u) :
    ∃ pre a post, w = pre ++ a :: post ∧ u = pre.length + 1 / 2 ∧
      (Layer.bottom (Layer.ofWord pre) p = BraidGroup.left a.1 ∧
          Layer.bottom (Layer.ofWord pre) q = BraidGroup.right a.1 ∨
        Layer.bottom (Layer.ofWord pre) p = BraidGroup.right a.1 ∧
          Layer.bottom (Layer.ofWord pre) q = BraidGroup.left a.1) := by
  obtain ⟨pre₀, i, post₀, hw, hu, hpos⟩ := Layer.collision (w.map fun l => some (l.1, (0 : ℝ))) hne
    (u := u) (by rwa [layer_x_flat, layer_x_flat]) (by rw [layer_y_flat, layer_y_flat])
  obtain ⟨pre, rest, rfl, rfl, hrest⟩ := List.map_eq_append_iff.1 hw
  obtain ⟨a, post, rfl, ha, rfl⟩ := List.map_eq_cons_iff.1 hrest
  obtain rfl : a.1 = i := (Prod.ext_iff.1 (Option.some.inj ha)).1
  rw [layer_bottom_flat] at hpos
  exact ⟨pre, a, post, rfl, by simpa using hu, hpos⟩

/-- **The word of a drawn braid word.**  Between the vertical lines `l` and `r` the strands of a
word, scaled by `ε` and drawn over the heights from `c` to `c + δ`, read as its letters from
below. -/
theorem isMorseWord_tangle_strands (hm : 1 ≤ m) (w : BraidWord m) {n : ℕ} {W H : ℝ}
    {P : Fin n → ℝ → ℝ × ℝ} (h : IsGraphBraid W H P) (d : Fin n → Bool) (l r : List (Fin n))
    (e : Fin m → Fin n) {a ε c δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hc : 0 ≤ c) (hcH : c + δ ≤ H)
    (hP : ∀ p z, P (e p) z = (a + ε * Layer.x (Layer.ofWord w) p (w.length * (1 - (z - c) / δ)),
      ε * Layer.y (Layer.ofWord w) p (w.length * (1 - (z - c) / δ))))
    (hl : ∀ z ∈ Icc (0 : ℝ) H, l.Pairwise (fun i k => (P i z).1 < (P k z).1) ∧
      ∀ i ∈ l, (P i z).1 < a + ε)
    (hr : ∀ z ∈ Icc (0 : ℝ) H, r.Pairwise (fun i k => (P i z).1 < (P k z).1) ∧
      ∀ i ∈ r, a + ε * m < (P i z).1)
    (hall : ∀ i, i ∈ l ∨ i ∈ r ∨ ∃ p, e p = i) :
    (h.tangle d).IsMorseWord (braidSlabs (l.map d) (r.map d) w (d ∘ e)) := by
  let π : BraidWord m → Equiv.Perm (Fin m) := fun pre => Layer.bottom (Layer.ofWord pre)
  let ht : BraidWord m → ℝ := fun pre => c + δ * (1 - ((pre.length : ℝ) + 1 / 2) / w.length)
  let cr : BraidWord m → Fin (m - 1) → GraphCrossing n := fun pre i =>
    ⟨ht pre, e ((π pre).symm (BraidGroup.right i)), e ((π pre).symm (BraidGroup.left i)),
      l ++ ((List.finRange m).take i).map fun q => e ((π pre).symm q),
      ((List.finRange m).drop ((i : ℕ) + 2)).map (fun q => e ((π pre).symm q)) ++ r⟩
  let hu : ℝ → ℝ := fun z => w.length * (1 - (z - c) / δ)
  have huht : ∀ pre, w ≠ [] → hu (ht pre) = pre.length + 1 / 2 := fun pre hw => by
    have : (0 : ℝ) < w.length := by exact_mod_cast List.length_pos_of_ne_nil hw
    simp only [hu, ht]
    field_simp
    ring
  -- the list of the crossings
  obtain ⟨E, hsorted, hmem, hcov, hmap⟩ : ∃ E : List (GraphCrossing n),
      E.Pairwise (fun e e' => e.height < e'.height) ∧
      (∀ x ∈ E, ∃ pre s post, w = pre ++ s :: post ∧ x = cr pre s.1) ∧
      (∀ pre s post, w = pre ++ s :: post → ∃ x ∈ E, x.height = ht pre) ∧
      E.map (fun x => (⟨x.left.map d, .box (decide ((P x.over x.height).2 < (P x.under x.height).2),
        d x.over, d x.under), x.right.map d⟩ : Slab RibbonCat.sig)) =
        braidSlabs (l.map d) (r.map d) w (d ∘ e) := by
    suffices key : ∀ (suf pre : BraidWord m), w = pre ++ suf → ∃ E : List (GraphCrossing n),
        E.Pairwise (fun e e' => e.height < e'.height) ∧
        (∀ x ∈ E, ∃ pre' s post, w = pre' ++ s :: post ∧ pre.length ≤ pre'.length ∧
          x = cr pre' s.1) ∧
        (∀ pre' s post, w = pre' ++ s :: post → pre.length ≤ pre'.length →
          ∃ x ∈ E, x.height = ht pre') ∧
        E.map (fun x => (⟨x.left.map d,
          .box (decide ((P x.over x.height).2 < (P x.under x.height).2), d x.over, d x.under),
          x.right.map d⟩ : Slab RibbonCat.sig)) =
          braidSlabs (l.map d) (r.map d) suf fun q => d (e ((π pre).symm q)) by
      obtain ⟨E, h1, h2, h3, h4⟩ := key w [] rfl
      refine ⟨E, h1, fun x hx => ?_, fun pre s post he => h3 pre s post he (Nat.zero_le _), h4⟩
      obtain ⟨p', s, post, he, -, rfl⟩ := h2 x hx
      exact ⟨p', s, post, he, rfl⟩
    intro suf
    induction suf with
    | nil =>
      intro pre hw
      refine ⟨[], List.Pairwise.nil, fun x hx => absurd hx List.not_mem_nil,
        fun p' s post he hle => ?_, rfl⟩
      have := congrArg List.length (hw.symm.trans he)
      simp at this
      omega
    | cons s suf ih =>
      intro pre hw
      have hw' : w = (pre ++ [s]) ++ suf := by simp [hw]
      obtain ⟨E, h1, h2, h3, h4⟩ := ih _ hw'
      have hlen : (0 : ℝ) < w.length := by
        exact_mod_cast List.length_pos_of_ne_nil (by simp [hw])
      refine ⟨E ++ [cr pre s.1], ?_, ?_, ?_, ?_⟩
      · refine List.pairwise_append.2 ⟨h1, List.pairwise_singleton _ _, fun x hx y hy => ?_⟩
        obtain rfl := List.mem_singleton.1 hy
        obtain ⟨p', s', post, -, hle, rfl⟩ := h2 x hx
        simp only [List.length_append, List.length_singleton] at hle
        have hlt : (pre.length : ℝ) < p'.length := by exact_mod_cast hle
        show ht p' < ht pre
        simp only [ht]
        gcongr
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨p', s', post, he, hle, rfl⟩ := h2 x hx
          exact ⟨p', s', post, he, by simp at hle; omega, rfl⟩
        · exact ⟨pre, s, suf, hw, le_rfl, List.mem_singleton.1 hx⟩
      · intro p' s' post he hle
        rcases eq_or_lt_of_le hle with hq | hq
        · exact ⟨cr pre s.1, by simp, by simp [cr, ht, hq]⟩
        · obtain ⟨x, hx, hxe⟩ := h3 p' s' post he (by simp; omega)
          exact ⟨x, List.mem_append_left _ hx, hxe⟩
      · have hπ : π (pre ++ [s]) =
            Equiv.swap (BraidGroup.left s.1) (BraidGroup.right s.1) * π pre := by
          simp [π, Layer.ofWord, Layer.bottom_append, Layer.bottom, Layer.perm]
        have hy : ∀ q, (P (e ((π pre).symm q)) (ht pre)).2 =
            ε * (Layer.push (some (s.1, if s.2 then (1 : ℝ) else -1)) q / 2) := fun q => by
          rw [hP]
          show ε * _ = _
          rw [show (w.length : ℝ) * (1 - (ht pre - c) / δ) = pre.length + 1 / 2 from
            huht pre (by simp [hw])]
          conv_lhs => rw [hw, layer_y_letter]
          simp only [π, Equiv.apply_symm_apply]
        have hne : BraidGroup.right s.1 ≠ BraidGroup.left s.1 := fun he => by
          simp [BraidGroup.left, BraidGroup.right] at he
        rw [List.map_append, h4, braidSlabs]
        congr 1
        · congr 1
          funext q
          simp [hπ, Equiv.Perm.mul_def]
        · simp only [cr, List.map_cons, List.map_nil, List.map_append, List.map_map]
          refine congrArg (fun b => [(⟨_, b, _⟩ : Slab RibbonCat.sig)]) ?_
          refine congrArg Autonomous.WordCat.Gen.box (Prod.ext ?_ rfl)
          show decide _ = s.2
          rw [hy, hy]
          simp only [Layer.push, if_neg hne, if_true]
          rcases s.2 <;> norm_num [hε]
  have hwne : ∀ {pre : BraidWord m} {s post}, w = pre ++ s :: post → w ≠ [] := fun he => by
    simp [he]
  -- the middle of a layer
  have hmid : ∀ pre s post, w = pre ++ s :: post → ∀ q, (P (e ((π pre).symm q)) (ht pre)).1 =
      a + ε * ((q : ℝ) + 1 + ((Equiv.swap (BraidGroup.left s.1) (BraidGroup.right s.1) q : ℝ) -
        (q : ℝ)) / 2) := by
    intro pre s post he q
    rw [hP]
    show a + ε * _ = _
    rw [show (w.length : ℝ) * (1 - (ht pre - c) / δ) = pre.length + 1 / 2 from huht pre (hwne he)]
    conv_lhs => rw [he, layer_x_letter pre s post _ (by norm_num) (by norm_num)]
    rw [Equiv.apply_symm_apply, Canon.smoothTransition_half]
    ring
  have hlr : ∀ i : Fin (m - 1), (BraidGroup.left i : ℝ) = (i : ℝ) ∧
      (BraidGroup.right i : ℝ) = (i : ℝ) + 1 := fun i => by
    simp [BraidGroup.left, BraidGroup.right]
  have hxl : ∀ pre s post, w = pre ++ s :: post →
      (P (e ((π pre).symm (BraidGroup.left s.1))) (ht pre)).1 = a + ε * ((s.1 : ℝ) + 3 / 2) ∧
      (P (e ((π pre).symm (BraidGroup.right s.1))) (ht pre)).1 = a + ε * ((s.1 : ℝ) + 3 / 2) ∧
      ∀ q, q ≠ BraidGroup.left s.1 → q ≠ BraidGroup.right s.1 →
        (P (e ((π pre).symm q)) (ht pre)).1 = a + ε * ((q : ℝ) + 1) := by
    intro pre s post he
    refine ⟨?_, ?_, fun q h1 h2 => ?_⟩ <;> rw [hmid pre s post he]
    · rw [Equiv.swap_apply_left, (hlr s.1).1, (hlr s.1).2]
      ring
    · rw [Equiv.swap_apply_right, (hlr s.1).1, (hlr s.1).2]
      ring
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      ring
  have hbd : ∀ p z, a + ε ≤ (P (e p) z).1 ∧ (P (e p) z).1 ≤ a + ε * m := fun p z => by
    have := (Layer.bounds (Layer.ofWord w) (fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
      cases y.2 <;> simp [Layer.coeff]) p (w.length * (1 - (z - c) / δ))).1
    rw [hP]
    exact ⟨by simp only; nlinarith [this.1], by simp only; nlinarith [this.2]⟩
  have hhtI : ∀ pre s post, w = pre ++ s :: post → c < ht pre ∧ ht pre < c + δ := by
    intro pre s post he
    have hl' : (pre.length : ℝ) + 1 ≤ w.length := by
      exact_mod_cast (by simp [he] : pre.length + 1 ≤ w.length)
    have h0 : (0 : ℝ) ≤ pre.length := Nat.cast_nonneg _
    have q1 : ((pre.length : ℝ) + 1 / 2) / w.length < 1 :=
      (div_lt_one (by linarith)).2 (by linarith)
    have q2 : (0 : ℝ) < ((pre.length : ℝ) + 1 / 2) / w.length := div_pos (by linarith) (by linarith)
    exact ⟨by simp only [ht]; nlinarith, by simp only [ht]; nlinarith⟩
  rw [← hmap]
  refine h.isMorseWord_tangle d E hsorted (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    (fun x hx i hi => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    fun z hz hn i k hik => ?_
  all_goals try obtain ⟨pre, s, post, he, rfl⟩ := hmem x hx
  · obtain ⟨h1, h2⟩ := hhtI pre s post he
    exact ⟨lt_of_le_of_lt hc h1, lt_of_lt_of_le h2 hcH⟩
  · exact (hxl pre s post he).2.1.trans (hxl pre s post he).1.symm
  · simp only [cr]
    rw [hP, hP]
    show ε * _ ≠ ε * _
    rw [show (w.length : ℝ) * (1 - (ht pre - c) / δ) = pre.length + 1 / 2 from huht pre (hwne he)]
    conv_lhs => rw [he, layer_y_letter]
    conv_rhs => rw [he, layer_y_letter]
    simp only [π, Equiv.apply_symm_apply, Layer.push]
    have hne : BraidGroup.right s.1 ≠ BraidGroup.left s.1 := fun e' => by
      simp [BraidGroup.left, BraidGroup.right] at e'
    simp only [if_neg hne, if_true]
    refine (mul_right_injective₀ hε.ne').ne ?_
    rcases s.2 <;> norm_num
  · have hzI : ht pre ∈ Icc (0 : ℝ) H := by
      obtain ⟨h1, h2⟩ := hhtI pre s post he
      exact ⟨by linarith, by linarith⟩
    simp only [cr] at hi
    rw [(hxl pre s post he).2.1] at hi
    have hs : (s.1 : ℝ) + 2 ≤ m := by
      exact_mod_cast (by have := s.1.isLt; omega : (s.1 : ℕ) + 2 ≤ m)
    have hs0 : (0 : ℝ) ≤ (s.1 : ℝ) := Nat.cast_nonneg _
    rcases hall i with hil | hir | ⟨p, rfl⟩
    · have := (hl _ hzI).2 i hil
      nlinarith
    · have := (hr _ hzI).2 i hir
      nlinarith
    · obtain ⟨q, rfl⟩ := (π pre).symm.surjective p
      by_cases h1 : q = BraidGroup.left s.1
      · exact Or.inr (by rw [h1])
      by_cases h2 : q = BraidGroup.right s.1
      · exact Or.inl (by rw [h2])
      rw [(hxl pre s post he).2.2 q h1 h2] at hi
      have : (2 * ((q : ℕ) : ℝ) + 2 : ℝ) = 2 * (s.1 : ℕ) + 3 := by nlinarith
      norm_cast at this
      omega
  · -- slopes
    simp only [cr]
    have hd : ∀ q, HasDerivAt (fun z => (P (e ((π pre).symm q)) z).1)
        (ε * (((q : ℝ) - (Equiv.swap (BraidGroup.left s.1) (BraidGroup.right s.1) q : ℝ)) * -2 *
          ((w.length : ℝ) * -(1 / δ)))) (ht pre) := by
      intro q
      have hg : HasDerivAt (fun z => (w.length : ℝ) * (1 - (z - c) / δ) - pre.length)
          ((w.length : ℝ) * -(1 / δ)) (ht pre) := by
        simpa using ((((hasDerivAt_id (ht pre)).sub_const c).div_const δ).const_sub 1).const_mul
          (w.length : ℝ) |>.sub_const (pre.length : ℝ)
      have he' : (w.length : ℝ) * (1 - (ht pre - c) / δ) - pre.length = 1 / 2 := by
        rw [show (w.length : ℝ) * (1 - (ht pre - c) / δ) = pre.length + 1 / 2 from
          huht pre (hwne he)]
        ring
      have hv : HasDerivAt (fun v => (Equiv.swap (BraidGroup.left s.1) (BraidGroup.right s.1) q : ℝ)
            + 1 + ((q : ℝ) - (Equiv.swap (BraidGroup.left s.1) (BraidGroup.right s.1) q : ℝ)) *
              (1 - smoothTransition v))
          (((q : ℝ) - (Equiv.swap (BraidGroup.left s.1) (BraidGroup.right s.1) q : ℝ)) * -2)
          ((w.length : ℝ) * (1 - (ht pre - c) / δ) - pre.length) := by
        rw [he']
        exact ((Canon.smoothTransition_hasDerivAt_half.const_sub 1).const_mul _).const_add _
      refine (((hv.comp (ht pre) hg).const_mul ε).const_add a).congr_of_eventuallyEq ?_
      have hnear : ∀ᶠ z in nhds (ht pre),
          (w.length : ℝ) * (1 - (z - c) / δ) - pre.length ∈ Icc (0 : ℝ) 1 := by
        refine hg.continuousAt.eventually ?_
        beta_reduce
        rw [he']
        exact Icc_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [hnear] with z hz
      rw [hP]
      simp only [Function.comp]
      congr 2
      have := layer_x_letter pre s post ((π pre).symm q) hz.1 hz.2
      rw [← he, add_sub_cancel, Equiv.apply_symm_apply] at this
      exact this
    have hPd : ∀ i, Differentiable ℝ (P i) := fun i => (h.contDiff i).differentiable (by simp)
    have hf : ∀ q, (deriv (P (e ((π pre).symm q))) (ht pre)).1 =
        deriv (fun z => (P (e ((π pre).symm q)) z).1) (ht pre) := fun q =>
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt _
        (hPd _ _).hasDerivAt).deriv).symm
    rw [hf, hf, (hd _).deriv, (hd _).deriv, Equiv.swap_apply_left, Equiv.swap_apply_right,
      (hlr s.1).1, (hlr s.1).2]
    have hlen : (0 : ℝ) < w.length := by exact_mod_cast List.length_pos_of_ne_nil (hwne he)
    have : 0 < ε * ((w.length : ℝ) * (1 / δ)) := by positivity
    nlinarith
  · have hzI : ht pre ∈ Icc (0 : ℝ) H := by
      obtain ⟨h1, h2⟩ := hhtI pre s post he
      exact ⟨by linarith, by linarith⟩
    obtain ⟨hx1, hx2, hx3⟩ := hxl pre s post he
    have hq : ∀ q ∈ (List.finRange m).take s.1, (q : ℕ) < s.1 := fun q hq => by
      obtain ⟨j, hj, rfl⟩ := List.mem_take_iff_getElem.1 hq
      simp at hj ⊢
      omega
    have hxq : ∀ q : Fin m, (q : ℕ) < s.1 →
        (P (e ((π pre).symm q)) (ht pre)).1 = a + ε * ((q : ℝ) + 1) := fun q hq =>
      hx3 q (fun e' => by simp [e', BraidGroup.left] at hq)
        fun e' => by simp [e', BraidGroup.right] at hq
    simp only [cr, hx2]
    refine ⟨List.pairwise_append.2 ⟨(hl _ hzI).1, ?_, fun i hi k hk => ?_⟩,
      fun i => ⟨?_, fun hi => ?_⟩⟩
    · refine List.pairwise_map.2 (((List.pairwise_lt_finRange m).take).imp_of_mem ?_)
      intro p q hp hq' hlt
      rw [hxq p (hq p hp), hxq q (hq q hq')]
      gcongr
      exact_mod_cast hlt
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hk
      exact lt_of_lt_of_le ((hl _ hzI).2 i hi) (hbd _ _).1
    · intro hi
      rcases List.mem_append.1 hi with hi | hi
      · refine lt_of_lt_of_le ((hl _ hzI).2 i hi) ?_
        nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (s.1 : ℕ))]
      · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hi
        rw [hxq q (hq q hq')]
        have : ((q : ℕ) : ℝ) + 1 ≤ (s.1 : ℕ) := by exact_mod_cast hq q hq'
        nlinarith
    · rcases hall i with hil | hir | ⟨p, rfl⟩
      · exact List.mem_append_left _ hil
      · have := (hr _ hzI).2 i hir
        have hs : (s.1 : ℝ) + 2 ≤ m := by
          exact_mod_cast (by have := s.1.isLt; omega : (s.1 : ℕ) + 2 ≤ m)
        nlinarith
      · obtain ⟨q, rfl⟩ := (π pre).symm.surjective p
        refine List.mem_append_right _ (List.mem_map.2 ⟨q, ?_, rfl⟩)
        by_cases h1 : q = BraidGroup.left s.1
        · rw [h1, hx1] at hi; exact absurd hi (lt_irrefl _)
        by_cases h2 : q = BraidGroup.right s.1
        · rw [h2, hx2] at hi; exact absurd hi (lt_irrefl _)
        rw [hx3 q h1 h2] at hi
        have h' : (q : ℕ) < s.1 := by
          by_contra hge
          have h'' : (s.1 : ℕ) + 2 ≤ q := by
            have e1 : (q : ℕ) ≠ s.1 := fun e' => h1 (Fin.ext e')
            have e2 : (q : ℕ) ≠ s.1 + 1 := fun e' => h2 (Fin.ext e')
            omega
          have : ((s.1 : ℕ) : ℝ) + 2 ≤ (q : ℕ) := by exact_mod_cast h''
          nlinarith
        refine List.mem_take_iff_getElem.2 ⟨q, ?_, by simp⟩
        simp
        omega
  · have hzI : ht pre ∈ Icc (0 : ℝ) H := by
      obtain ⟨h1, h2⟩ := hhtI pre s post he
      exact ⟨by linarith, by linarith⟩
    obtain ⟨hx1, hx2, hx3⟩ := hxl pre s post he
    have hq : ∀ q ∈ (List.finRange m).drop ((s.1 : ℕ) + 2), (s.1 : ℕ) + 2 ≤ q := fun q hq => by
      obtain ⟨j, hj, rfl⟩ := List.mem_drop_iff_getElem.1 hq
      simp
    have hxq : ∀ q : Fin m, (s.1 : ℕ) + 2 ≤ q →
        (P (e ((π pre).symm q)) (ht pre)).1 = a + ε * ((q : ℝ) + 1) := fun q hq =>
      hx3 q (fun e' => by simp [e', BraidGroup.left] at hq)
        fun e' => by simp [e', BraidGroup.right] at hq
    simp only [cr, hx2]
    refine ⟨List.pairwise_append.2 ⟨?_, (hr _ hzI).1, fun i hi k hk => ?_⟩,
      fun i => ⟨?_, fun hi => ?_⟩⟩
    · refine List.pairwise_map.2 (((List.pairwise_lt_finRange m).drop).imp_of_mem ?_)
      intro p q hp hq' hlt
      rw [hxq p (hq p hp), hxq q (hq q hq')]
      gcongr
      exact_mod_cast hlt
    · obtain ⟨p, -, rfl⟩ := List.mem_map.1 hi
      exact lt_of_le_of_lt (hbd _ _).2 ((hr _ hzI).2 k hk)
    · intro hi
      rcases List.mem_append.1 hi with hi | hi
      · obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hi
        rw [hxq q (hq q hq')]
        have : ((s.1 : ℕ) : ℝ) + 2 ≤ (q : ℕ) := by exact_mod_cast hq q hq'
        nlinarith
      · refine lt_of_le_of_lt ?_ ((hr _ hzI).2 i hi)
        have hs : (s.1 : ℝ) + 2 ≤ m := by
          exact_mod_cast (by have := s.1.isLt; omega : (s.1 : ℕ) + 2 ≤ m)
        nlinarith
    · rcases hall i with hil | hir | ⟨p, rfl⟩
      · have := (hl _ hzI).2 i hil
        nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (s.1 : ℕ))]
      · exact List.mem_append_right _ hir
      · obtain ⟨q, rfl⟩ := (π pre).symm.surjective p
        refine List.mem_append_left _ (List.mem_map.2 ⟨q, ?_, rfl⟩)
        by_cases h1 : q = BraidGroup.left s.1
        · rw [h1, hx1] at hi; exact absurd hi (lt_irrefl _)
        by_cases h2 : q = BraidGroup.right s.1
        · rw [h2, hx2] at hi; exact absurd hi (lt_irrefl _)
        rw [hx3 q h1 h2] at hi
        have h' : (s.1 : ℕ) + 2 ≤ q := by
          by_contra hlt
          have h'' : (q : ℕ) + 1 ≤ s.1 := by
            have e1 : (q : ℕ) ≠ s.1 := fun e' => h1 (Fin.ext e')
            have e2 : (q : ℕ) ≠ s.1 + 1 := fun e' => h2 (Fin.ext e')
            omega
          have : ((q : ℕ) : ℝ) + 1 ≤ (s.1 : ℕ) := by exact_mod_cast h''
          nlinarith
        refine List.mem_drop_iff_getElem.2 ⟨(q : ℕ) - ((s.1 : ℕ) + 2), ?_, ?_⟩
        · simp
          omega
        · simp [Fin.ext_iff]
          omega
  · -- regular levels
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have heq : ∀ L : List (Fin n), L.Pairwise (fun i k => (P i z).1 < (P k z).1) → ∀ i ∈ L, ∀ k ∈ L,
        (P i z).1 = (P k z).1 → i = k := fun L hL i hi k hk hik => by
      by_contra hne
      have : Std.Symm fun i k => (P i z).1 ≠ (P k z).1 := ⟨fun _ _ => Ne.symm⟩
      have hp : L.Pairwise fun i k => (P i z).1 ≠ (P k z).1 := hL.imp fun h => ne_of_lt h
      exact hp.forall hi hk hne hik
    rcases hall i with hil | hir | ⟨p, rfl⟩ <;> rcases hall k with hkl | hkr | ⟨q, rfl⟩
    · exact heq l (hl z hz).1 i hil k hkl hik
    · have := (hl z hz).2 i hil
      have := (hr z hz).2 k hkr
      nlinarith
    · have := (hl z hz).2 i hil
      have := (hbd q z).1
      linarith
    · have := (hl z hz).2 k hkl
      have := (hr z hz).2 i hir
      nlinarith
    · exact heq r (hr z hz).1 i hir k hkr hik
    · have := (hr z hz).2 i hir
      have := (hbd q z).2
      linarith
    · have := (hl z hz).2 k hkl
      have := (hbd p z).1
      linarith
    · have := (hr z hz).2 k hkr
      have := (hbd p z).2
      linarith
    · by_contra hne
      rw [hP, hP] at hik
      obtain ⟨pre, s, post, he, hu', -⟩ := exists_letter_of_x_eq w (fun e' => hne (congrArg e e'))
        (mul_left_cancel₀ hε.ne' (add_left_cancel hik))
      obtain ⟨x, hx, hxe⟩ := hcov pre s post he
      refine hn x hx (hxe.trans ?_)
      have hlen : (0 : ℝ) < w.length := by exact_mod_cast List.length_pos_of_ne_nil (hwne he)
      simp only [ht]
      rw [← hu']
      field_simp
      ring

end FiniteTypeFoundations

end
