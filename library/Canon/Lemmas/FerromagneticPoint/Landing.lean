/-
A hidden gap between two told arcs on the rim of a planar window.
-/
import Canon.Lemmas.FerromagneticPoint.LongWalls

/-!
# Hidden gaps

Two sets `A` and `S` of spins on the rim of a planar window are told up to a sign each, and the
spins in the gap between them are hidden.  Two samples of the posterior that disagree about the
relative sign of `A` and `S` differ by a wall that ends somewhere in the gap, and both can be turned
over on one side of this wall.  So the error of the relative sign is at most twice a sum over the
places in the gap.  Each of them contributes the error that is left when the spins before it are
told together with `A`, and those behind it together with `S`.

## Main results

* `ComparisonTheorems.RandomBond.tells_of_turn`: the union bound for the places of a wall.
* `ComparisonTheorems.RandomBond.Tells.of_gaps`: a hidden gap in the rim of a planar window.
* `ComparisonTheorems.RandomBond.Tells.of_hook_gaps`: a hidden gap in the upper side of a box.
-/

open Finset
open scoped Classical
open ToricCode (edgeFaces)

namespace ComparisonTheorems.RandomBond

section Network

variable {V E ι : Type*} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E] [Fintype ι]
  {ends : E → V × V} {p : E → ℝ} {W A S : Set V}

/-- **The union bound for walls.**  Two samples differ by a configuration `τ`, which is `1` on `A`
and `0` on `S`.  If both can always be turned over on a set that contains `A`, avoids `S` and ends
at bonds where `τ` changes, in such a way that one of the rules `F i` notices it, then the relative
sign of `A` and `S` is known, but for twice the errors of these rules. -/
theorem tells_of_turn (h : ∀ e, 0 < p e ∧ p e < 1) (hAS : Disjoint A S)
    {F : ι → (E → ZMod 2) → ℝ} (hF : ∀ i c, 0 ≤ F i c) (hFW : ∀ i, DependsOn (F i) (inside ends W))
    (hτ : ∀ τ : V → ZMod 2, (∀ v ∈ A, τ v = 1) → (∀ v ∈ S, τ v = 0) → ∃ χ : V → ZMod 2,
      (∀ v ∈ A, χ v = 1) ∧ (∀ v ∈ S, χ v = 0) ∧
        (∀ e ∈ inside ends W, χ (ends e).1 = χ (ends e).2 ∨ τ (ends e).1 ≠ τ (ends e).2) ∧
          ∃ i, ∀ c, 1 ≤ F i c + F i (c + cut ends χ)) :
    Tells ends p W A S (2 * ∑ i, noiseMean p (F i)) := by
  refine (tells_posterior h).mono subset_rfl subset_rfl subset_rfl ?_
  have hP := seen_mem h (inside ends W)
  have hpP : ∀ i, noiseMean p (F i) = noiseMean (seen p (inside ends W)) (F i) := fun i =>
    noiseMean_congr (hFW i) fun e he => (if_pos he).symm
  have hPW : ∀ e, seen p (inside ends W) e ≠ 1 / 2 → e ∈ inside ends W := fun e he => by
    by_contra h'
    exact he (if_neg h')
  simp only [hpP]
  generalize seen p (inside ends W) = P at *
  set w := toldWeight ends P (A ∪ S) with hw
  have hw0 : ∀ c, 0 < w c := toldWeight_pos hP
  set N : (E → ZMod 2) → ℝ := fun c => w c + w (c + border ends A) with hN
  have hN0 : ∀ c, 0 < N c := fun c => add_pos (hw0 _) (hw0 _)
  -- the configurations in question
  obtain ⟨D, hD⟩ : ∃ D : Finset (V → ZMod 2), ∀ τ, τ ∈ D ↔
      (∀ v ∈ A, τ v = 1) ∧ ∀ v ∈ S, τ v = 0 :=
    ⟨({τ | (∀ v ∈ A, τ v = 1) ∧ ∀ v ∈ S, τ v = 0} : Finset _), fun τ => by simp⟩
  have hσ : ∀ τ : V → ZMod 2, τ ∈ D ↔ ∀ v ∈ A ∪ S, τ v + A.indicator 1 v = 0 := fun τ => by
    rw [hD]
    refine ⟨?_, fun h1 => ⟨fun v hv => ?_, fun v hv => ?_⟩⟩
    · rintro ⟨h1, h2⟩ v (hv | hv)
      · rw [h1 v hv, Set.indicator_of_mem hv]
        rfl
      · rw [h2 v hv, Set.indicator_of_notMem fun h3 => hAS.notMem_of_mem_left h3 hv, add_zero]
    · have h2 := h1 v (.inl hv)
      rw [Set.indicator_of_mem hv] at h2
      exact CharTwo.add_eq_zero.1 h2
    · have h2 := h1 v (.inr hv)
      rwa [Set.indicator_of_notMem fun h3 => hAS.notMem_of_mem_left h3 hv, add_zero] at h2
  have hcut : ∀ τ : V → ZMod 2, cut ends τ = border ends A + cut ends (τ + A.indicator 1) :=
    fun τ => by
      have h1 : A.indicator 1 + A.indicator 1 = (0 : V → ZMod 2) :=
        funext fun v => CharTwo.add_self_eq_zero _
      rw [border, ← map_add, add_left_comm, h1, add_zero]
  have hwD : ∀ c, w (c + border ends A) = ∑ τ ∈ D, noise P (c + cut ends τ) := fun c => by
    rw [hw, toldWeight_eq_sum]
    refine (sum_equiv (Equiv.addRight (A.indicator 1)) (fun τ => ?_) fun τ _ => ?_).symm
    · simp [hσ]
    · rw [Equiv.coe_addRight, add_assoc, ← hcut]
  have hN' : ∀ c, ∀ χ ∈ D, N (c + cut ends χ) = N c := fun c χ hχ => by
    have h1 : ∀ v ∈ A ∪ S, (χ + A.indicator 1 : V → ZMod 2) v = 0 := (hσ χ).1 hχ
    simp only [hN]
    rw [hcut, ← add_assoc, add_right_comm _ _ (border ends A), border_add_border, hw,
      toldWeight_add h1, toldWeight_add h1, add_comm]
  -- both samples are turned together
  have key : ∀ τ ∈ D, ∑ c, noise P c * (noise P (c + cut ends τ) / N c) ≤
      2 * ∑ c, (∑ i, F i c) * (noise P c * (noise P (c + cut ends τ) / N c)) := fun τ hτD => by
    obtain ⟨χ, h1, h2, h3, i, h4⟩ := hτ τ ((hD τ).1 hτD).1 ((hD τ).1 hτD).2
    set g : (E → ZMod 2) → ℝ := fun c => noise P c * (noise P (c + cut ends τ) / N c) with hg
    have hg0 : ∀ c, 0 ≤ g c := fun c =>
      mul_nonneg (noise_pos hP _).le (div_nonneg (noise_pos hP _).le (hN0 c).le)
    have hgχ : ∀ c, g (c + cut ends χ) = g c := fun c => by
      have h5 := noise_add_cut_mul ends P c 0 τ χ fun e he => by
        simpa using h3 e (hPW e he)
      rw [zero_add, map_zero, add_zero, add_comm τ, map_add, ← add_assoc] at h5
      simp only [hg, ← mul_div_assoc]
      rw [h5, hN' c χ ((hD χ).2 ⟨h1, h2⟩)]
    have h5 : ∑ c, F i (c + cut ends χ) * g c = ∑ c, F i c * g c := by
      refine Fintype.sum_equiv (Equiv.addRight (cut ends χ)) _ _ fun c => ?_
      rw [Equiv.coe_addRight, hgχ]
    calc ∑ c, g c ≤ ∑ c, (F i c + F i (c + cut ends χ)) * g c :=
          sum_le_sum fun c _ => le_mul_of_one_le_left (hg0 c) (h4 c)
      _ = 2 * ∑ c, F i c * g c := by simp only [add_mul, sum_add_distrib, h5, two_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => mul_le_mul_of_nonneg_right
          (single_le_sum (f := fun i => F i c) (fun i _ => hF i c) (mem_univ i)) (hg0 c)) two_pos.le
  calc noiseMean P (fun c => w (c + border ends A) / N c)
      = ∑ τ ∈ D, ∑ c, noise P c * (noise P (c + cut ends τ) / N c) := by
        rw [sum_comm, noiseMean]
        exact sum_congr rfl fun c _ => by rw [← mul_sum, ← sum_div, ← hwD]
    _ ≤ ∑ τ ∈ D, 2 * ∑ c, (∑ i, F i c) * (noise P c * (noise P (c + cut ends τ) / N c)) :=
        sum_le_sum key
    _ = 2 * ∑ c, (∑ i, F i c) * (noise P c * (w (c + border ends A) / N c)) := by
        rw [← mul_sum, sum_comm]
        refine congrArg _ (sum_congr rfl fun c _ => ?_)
        rw [← mul_sum, ← mul_sum, ← sum_div, hwD]
    _ ≤ 2 * ∑ c, (∑ i, F i c) * noise P c := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
          (mul_le_of_le_one_right (noise_pos hP c).le ?_) (sum_nonneg fun i _ => hF i c)) two_pos.le
        exact (div_le_one (hN0 c)).2 (le_add_of_nonneg_left (hw0 c).le)
    _ = 2 * ∑ i, noiseMean P (F i) := by
        simp only [noiseMean, sum_mul]
        rw [sum_comm]
        simp only [mul_comm]

/-- **A hidden gap.**  The sets `S`, `A` and `C` follow each other on the rim of a planar window,
and `A` is connected.  Suppose that for every place in `C` the spins of `A` and those in `C` up to
this place are known from the spins of `S` and the rest of `C`.  Then `A` is known from `S` alone,
but for twice the sum of the errors. -/
theorem Tells.of_gaps (h : ∀ e, 0 < p e ∧ p e < 1) {C : Set V} {r : V → ℤ} (hA : A.Nonempty)
    (hAA : ∀ u ∈ A, ∀ v ∈ A, Linked ends W (· ∈ A) u v) (hSA : ∀ u ∈ S, ∀ v ∈ A, r u < r v)
    (hAC : ∀ u ∈ A, ∀ v ∈ C, r u < r v) (hr : Set.InjOn r C)
    (hX : ∀ P Q : V → Prop, ∀ u₁ ∈ A ∪ S ∪ C, ∀ u₂ ∈ A ∪ S ∪ C, ∀ u₃ ∈ A ∪ S ∪ C,
      ∀ u₄ ∈ A ∪ S ∪ C, r u₁ < r u₂ → r u₂ < r u₃ → r u₃ < r u₄ → Linked ends W P u₁ u₃ →
        Linked ends W Q u₂ u₄ → ∃ v, P v ∧ Q v) {A' S' : ι → Set V} {ε : ι → ℝ}
    (hT : ∀ i, Tells ends p W (A' i) (S' i) (ε i))
    (hk : ∀ k : ℤ, ∃ i, (∀ v ∈ A' i, v ∈ A ∨ v ∈ C ∧ r v ≤ k) ∧
      ∀ v ∈ S' i, v ∈ S ∨ v ∈ C ∧ k < r v) :
    Tells ends p W A S (2 * ∑ i, ε i) := by
  choose F hF0 hFW hF hFε using hT
  refine (tells_of_turn h (Set.disjoint_left.2 fun v hv hv' => (hSA v hv' v hv).false) hF0 hFW
    fun τ hτA hτS => ?_).mono subset_rfl subset_rfl subset_rfl
      (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hFε i) two_pos.le)
  set P : E → ℝ := seen (fun _ => 0) (inside ends W) with hP
  have hPW : ∀ e, P e ≠ 1 / 2 ↔ e ∈ inside ends W := fun e => by
    by_cases he : e ∈ inside ends W <;> simp [hP, seen, he]
  -- the cluster of `A` and its last place in the gap
  obtain ⟨a, ha⟩ := hA
  have haA : ∀ v ∈ A, Joined ends P τ a v := fun v hv =>
    Relation.ReflTransGen.mono (fun u w h1 => ⟨(hτA u h1.1.1).trans (hτA w h1.1.2).symm,
      h1.2.imp fun e he => ⟨(hPW e).2 he.1, he.2⟩⟩) _ _ (hAA a ha v hv)
  obtain ⟨z, hz, hmax⟩ := ({v | v = a ∨ v ∈ C ∧ Joined ends P τ a v} : Finset V).exists_max_image r
    ⟨a, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hz hmax
  have hlink : ∀ u v, Joined ends P τ u v → Linked ends W (Joined ends P τ u) u v :=
    fun u v huv => by
      induction huv with
      | refl => exact .refl
      | tail hv hvw ih =>
        exact ih.tail ⟨⟨hv, hv.tail hvw⟩, hvw.2.imp fun e he => ⟨(hPW e).1 he.1, he.2⟩⟩
  have hout : ∀ v, v ∈ S ∨ v ∈ C ∧ r z < r v → ¬Joined ends P τ a v := fun v hv h1 => by
    rcases hv with hv | hv
    · exact one_ne_zero ((hτA a ha).symm.trans (h1.eq.trans (hτS v hv)))
    · exact (hmax v (.inr ⟨hv.1, h1⟩)).not_gt hv.2
  obtain ⟨i, hiA, hiS⟩ := hk (r z)
  -- the clusters on the side of `A`
  set B : Set V := {v | v ∈ A ∨ v ∈ C ∧ r v ≤ r z} with hB
  have h1 : ∀ v ∈ B, clusters ends P τ B v = 1 := fun v hv => if_pos ⟨v, hv, .refl⟩
  have h2 : ∀ v, v ∈ S ∨ v ∈ C ∧ r z < r v → clusters ends P τ B v = 0 := fun v hv => by
    refine if_neg ?_
    rintro ⟨u, hu | ⟨huC, hu⟩, huv⟩
    · exact hout v hv ((haA u hu).trans huv)
    · have hau : ¬Joined ends P τ a u := fun h3 => hout v hv (h3.trans huv)
      have h3 := hAC a ha u huC
      rcases hz with rfl | ⟨hzC, hz⟩
      · exact h3.not_ge hu
      · have h4 : r u < r z := hu.lt_of_ne fun h4 => hau (hr huC hzC h4 ▸ hz)
        rcases hv with hv | hv
        · obtain ⟨w, hw, hw'⟩ := hX _ _ v (.inl (.inr hv)) a (.inl (.inl ha)) u (.inr huC) z
            (.inr hzC) (hSA v hv a ha) h3 h4 (hlink v u huv.symm) (hlink a z hz)
          exact hau (hw'.trans (hw.symm.trans huv.symm))
        · obtain ⟨w, hw, hw'⟩ := hX _ _ a (.inl (.inl ha)) u (.inr huC) z (.inr hzC) v (.inr hv.1)
            h3 h4 hv.2 (hlink a z hz) (hlink u v huv)
          exact hau (hw.trans hw'.symm)
  refine ⟨clusters ends P τ B, fun v hv => h1 v (.inl hv), fun v hv => h2 v (.inl hv),
    fun e he => ?_, i, fun c => hF i c _ 1 0 one_ne_zero (fun v hv => h1 v (hiA v hv))
      fun v hv => h2 v (hiS v hv)⟩
  by_cases h3 : τ (ends e).1 = τ (ends e).2
  · exact .inl (clusters_eq τ _ _ _ (.single ⟨h3, e, (hPW e).2 he, .inl rfl⟩))
  · exact .inr h3

end Network

/-- **A hidden gap in the upper side of a box.**  If the two ends of the upper side are known from
each other across every single place in the gap, then they are known from each other across the gap,
with an error that grows with its length. -/
theorem Tells.of_hook_gaps {L h l a b : ℕ} [NeZero L] {q ε : ℝ} (hq : 0 < q ∧ q < 1) (hh : 0 < h)
    (hl : l + 2 ≤ L) (hhL : h + 2 ≤ L) (hab : a < b) (hb : b ≤ l)
    (hT : ∀ z, a ≤ z → z < b → Tells (edgeFaces L) (fun _ => q) (box L 0 l 0 h) (leftHook L h z)
      (rightHook L h l (z + 1)) ε) :
    Tells (edgeFaces L) (fun _ => q) (box L 0 l 0 h) (leftHook L h a) (rightHook L h l b)
      (2 * ((b - a : ℕ) * ε)) := by
  have h1 : ((l : ZMod L)).val = l := ZMod.val_natCast_of_lt (by omega)
  have h2 : ((h : ZMod L)).val = h := ZMod.val_natCast_of_lt (by omega)
  have hK : ∀ v ∈ rightHook L h l b ∪ leftHook L h a ∪ box L (a + 1) (b - 1) h h, v ∈ rim L l h :=
    fun v hv => by
      simp only [Set.mem_union, mem_leftHook, mem_rightHook, mem_box] at hv
      simp only [rim, Set.mem_ofPred_eq, mem_box]
      omega
  -- the order of the three arcs
  set c : ℤ := 2 * h + l + (l - a) with hc
  have hlt : ∀ u v : ZMod L × ZMod L, (u ∈ leftHook L h a ∧ v ∈ rightHook L h l b ∨
      u ∈ rightHook L h l b ∧ v ∈ box L (a + 1) (b - 1) h h) →
      rimPlace l h c u < rimPlace l h c v := fun u v huv => by
    simp only [mem_leftHook, mem_rightHook, mem_box] at huv
    obtain ⟨i, h5, hi⟩ := exists_rimPlace_eq (x := l) (y := h) c u
    obtain ⟨j, h6, hj⟩ := exists_rimPlace_eq (x := l) (y := h) c v
    rw [h5, h6]
    clear h5 h6
    split_ifs <;> omega
  have hgap : ∀ v ∈ box L (a + 1) (b - 1) h h, rimPlace l h c v = 4 * (h + l) - v.1.val :=
    fun v hv => by
      rw [mem_box] at hv
      obtain ⟨i, h5, hi⟩ := exists_rimPlace_eq (x := l) (y := h) c v
      rw [h5]
      clear h5
      split_ifs <;> omega
  refine (Tells.of_gaps (ι := Finset.Ico a b) (fun _ => hq) (r := rimPlace l h c)
    ⟨(l, h), by rw [mem_rightHook]; dsimp only; omega⟩
    (fun u hu v hv => linked_rightHook hb hl hhL hu hv) (fun u hu v hv => hlt u v (.inl ⟨hu, hv⟩))
    (fun u hu v hv => hlt u v (.inr ⟨hu, hv⟩)) ((injOn_rimPlace c).mono fun v hv => hK v (.inr hv))
    (fun P Q u₁ h₁ u₂ h₂ u₃ h₃ u₄ h₄ h₁₂ h₂₃ h₃₄ => exists_of_linked_of_rimPlace (by omega) hh hl
      hhL c (hK _ h₁) (hK _ h₂) (hK _ h₃) (hK _ h₄) h₁₂ h₂₃ h₃₄)
    (fun z => (hT z.1 (mem_Ico.1 z.2).1 (mem_Ico.1 z.2).2).symm) fun k => ?_).symm.mono
      subset_rfl subset_rfl subset_rfl (le_of_eq ?_)
  · obtain ⟨z, hz, hz', h3⟩ : ∃ z : ℕ, a ≤ z ∧ z < b ∧
        ∀ x : ℕ, a < x → x < b → (z < x ↔ 4 * (h + l) - x ≤ k) :=
      ⟨max a (min (b - 1) (4 * (h + l) - k - 1).toNat), by omega, by omega, fun x _ _ => by omega⟩
    refine ⟨⟨z, mem_Ico.2 ⟨hz, hz'⟩⟩, fun v hv => ?_, fun v hv => ?_⟩
    all_goals
      have h4 := h3 v.1.val
      have h5 := hgap v
      simp only [mem_leftHook, mem_rightHook, mem_box] at *
      omega
  · rw [sum_const, card_univ, Fintype.card_coe, Nat.card_Ico, nsmul_eq_mul]

end ComparisonTheorems.RandomBond
