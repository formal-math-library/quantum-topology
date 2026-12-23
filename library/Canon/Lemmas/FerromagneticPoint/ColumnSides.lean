/-
From a told column to the lower and the upper side of a box.
-/
import Canon.Lemmas.FerromagneticPoint.LongWalls
import Canon.Lemmas.FerromagneticPoint.RimOrder
import Canon.Lemmas.FerromagneticPoint.WindowErrors

/-!
# A gate in the side of a box

The left side of a box is told, but for a gap.  On an event near the gap the relative sign of its
two parts is often wrong.  We show that this remains so when the upper side is told together with
the upper part and the lower side together with the lower part, as long as the windows above and
below the event do not tell their lower sides from their upper sides.

## Main results

* `AdditionalLemmas.RandomBond.exists_le_noiseMean_mul_setError_of_not_tells`: gluing at a window that
  does not see the event.
* `AdditionalLemmas.RandomBond.exists_le_noiseMean_mul_setError_sides`: from the column to the sides.
-/

open Finset
open scoped Classical
open ToricCode (edgeFaces)
open ComparisonTheorems.RandomBond

namespace AdditionalLemmas.RandomBond

/-- **Gluing at a window** that does not see the event. -/
theorem exists_le_noiseMean_mul_setError_of_not_tells {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (hq : q < 1 / 2) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ c' > 0, ∀ (V E : Type*) [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
      (ends : E → V × V) (P Q : E → ℝ) (D : Set E) (A S T B A' T' W : Set V)
      (r : V → ℤ) (f : (E → ZMod 2) → ℝ), (∀ e, 0 < P e ∧ P e < 1) → (∀ e ∈ D, Q e = P e) →
      (∀ e ∉ D, P e = 1 / 2 ∧ Q e = 1 / 2 ∨ P e = p ∧ Q e = q) →
      A.Nonempty → S.Nonempty → (∀ u ∈ S, ∀ v ∈ A, r u < r v) → (∀ u ∈ A, ∀ v ∈ T, r u < r v) →
      IsRimOrder ends Q (A ∪ S ∪ T) r → B ⊆ S →
      (∀ C ∈ ({A, B} : Set (Set V)), ∀ σ : V → ZMod 2, (∀ u ∈ C, ∀ v ∈ C, σ u = σ v) →
        ∀ u ∈ C, ∀ v ∈ C, Joined ends Q σ u v) →
      (∀ c, 0 ≤ f c) → DependsOn f D →
      (∀ c σ, (∀ C ∈ ({A, B} : Set (Set V)), ∀ u ∈ C, ∀ v ∈ C, σ u = σ v) →
        f (c + cut ends σ) = f c) →
      A ⊆ A' → T ⊆ T' → Disjoint A' T' → B ⊆ A' →
      Disjoint D (inside ends W) → (∀ e ∈ inside ends W, Q e = q) →
      (∀ e ∉ inside ends W, Q e = 1 / 2 ∨ e ∈ inside ends A' ∨ e ∈ inside ends T') →
      ¬Tells ends (fun _ => q) W A' T' ε →
      c * noiseMean P f ≤ noiseMean P (fun a => f a * setError ends P A S a) →
      c' * noiseMean Q f ≤ noiseMean Q fun a => f a * setError ends Q A (S ∪ T) a := by
  obtain ⟨c', hc', h⟩ := exists_le_noiseMean_mul_setError_of_pieces hp hpq hq
    (lt_min hc (half_pos hε))
  refine ⟨c', hc', ?_⟩
  intro V E _ _ _ _ ends P Q D A S T B A' T' W r f hP hQP hPQ hA hS hSA hAT hr hB hJ hf hfD
    hfσ hAA' hTT' hAT' hBA' hDW hQW hW hWt hX
  have hQ : ∀ e, 0 < Q e ∧ Q e < 1 := fun e => by
    by_cases he : e ∈ D
    · rw [hQP e he]; exact hP e
    · rcases hPQ e he with h | h <;> rw [h.2] <;> constructor <;> linarith
  have hseen : ∀ e, 0 < seen (fun _ => q) (inside ends W) e ∧
      seen (fun _ => q) (inside ends W) e < 1 :=
    fun e => by unfold seen; split_ifs <;> constructor <;> linarith
  have h1 := setError_eq_of_inside (W := W) (P := Q) (Q := seen (fun _ => q) (inside ends W)) hQ
    hseen (fun e he => by rw [hQW e he, seen, if_pos he]) hAT' hAT' rfl rfl hW
    fun e he => .inl (if_neg he)
  have hYW := dependsOn_setError hQ hAT' hW
  have h2 := le_noiseMean_setError_of_not_tells ⟨hp.trans hpq, by linarith⟩ hWt
  rw [← h1, ← noiseMean_congr (p := Q) hYW fun e he => by rw [hQW e he, seen, if_pos he]] at h2
  have hAS : Disjoint A S := Set.disjoint_left.2 fun v hv hv' => (hSA v hv' v hv).false
  have hAB : ∀ {p : Set V → Prop}, (∀ C ∈ ({A, B} : Set (Set V)), p C) → p ∅ →
      ∀ C ∈ ({A, B, ∅} : Set (Set V)), p C := by
    rintro p hp hp' C (h | h | rfl)
    exacts [hp C (.inl h), hp C (.inr h), hp']
  have h3 := h V E ends P Q D ∅ A S T B ∅ A S A' T' r f (fun _ => 1) hP (Set.disjoint_empty D)
    (by simpa using hQP) (by simpa using hPQ) hA hS hSA hAT (hr.1.mono ?_) hB (Set.empty_subset _)
    (hAB hJ fun _ _ _ h => h.elim) hr.2 hf (fun _ => zero_le_one) hfD (fun _ _ _ => rfl)
    (fun c σ hσ => ⟨hfσ c σ fun C hC => hσ C (hC.imp_right .inl), rfl⟩) subset_rfl subset_rfl hAS
    hAA' hTT' hAT' (Set.empty_subset _) hBA' (fun _ _ h => ?_)
    (fun c d h => hYW fun e he => h e fun he' => Set.disjoint_left.1 hDW he' he) ?_ ?_
  · simpa only [mul_one] using h3
  · exact Set.union_subset_union_left _ Set.subset_union_right
  · exact congrArg _ (funext fun e => h e (by simp))
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (sum_nonneg fun c _ =>
      mul_nonneg (noise_pos hP c).le (hf c))).trans hX
  · simp only [noiseMean_const, one_mul, mul_one]
    exact (min_le_right _ _).trans h2

/-- The relative sign is symmetric. -/
theorem setError_comm {V E : Type*} [Fintype V] [Fintype E] [DecidableEq V] {ends : E → V × V}
    {p : E → ℝ} {A S : Set V} (hAS : Disjoint A S) : setError ends p A S = setError ends p S A := by
  have h1 : ∀ c, toldWeight ends p (A ∪ S) (c + border ends S) =
      toldWeight ends p (A ∪ S) (c + border ends A) := fun c => by
    have h2 : border ends S = border ends A + cut ends (A.indicator 1 + S.indicator 1 + 1) := by
      have h3 : cut ends (1 : V → ZMod 2) = 0 := funext fun e => CharTwo.add_self_eq_zero _
      have h4 : S.indicator 1 = A.indicator 1 + (A.indicator 1 + S.indicator (1 : V → ZMod 2)) :=
        funext fun v => by
          rw [Pi.add_apply, Pi.add_apply, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      rw [map_add, h3, add_zero, border, border, ← map_add, ← h4]
    rw [h2, ← add_assoc]
    refine toldWeight_add (fun v hv => ?_) _
    simp only [Pi.add_apply, Pi.one_apply]
    rcases hv with hv | hv
    · rw [Set.indicator_of_mem hv, Set.indicator_of_notMem (Set.disjoint_left.1 hAS hv), add_zero]
      exact CharTwo.add_self_eq_zero _
    · rw [Set.indicator_of_mem hv, Set.indicator_of_notMem (Set.disjoint_right.1 hAS hv), zero_add]
      exact CharTwo.add_self_eq_zero _
  funext c
  rw [setError, setError, Set.union_comm S A, h1]

/-- Told spins outside the window do not matter. -/
theorem tells_inter {V E : Type*} [Fintype E] [DecidableEq E] {ends : E → V × V} {p : E → ℝ}
    {W A B : Set V} {ε : ℝ} (h : Tells ends p W A B ε) (hAB : Disjoint A B) :
    Tells ends p W (A ∩ W) (B ∩ W) ε := by
  obtain ⟨F, hF₀, hFW, hF, hFε⟩ := h
  refine ⟨F, hF₀, hFW, fun c σ a b hab ha hb => ?_, hFε⟩
  have h1 := hF c (fun v => if v ∈ A then a else if v ∈ B then b else σ v) a b hab
    (fun v hv => if_pos hv) fun v hv =>
      (if_neg (Set.disjoint_right.1 hAB hv)).trans (if_pos hv)
  have h2 : ∀ v ∈ W, (if v ∈ A then a else if v ∈ B then b else σ v) = σ v := fun v hv => by
    split_ifs with h3 h4
    exacts [(ha v ⟨h3, hv⟩).symm, (hb v ⟨h4, hv⟩).symm, rfl]
  refine h1.trans_eq (congrArg _ (hFW fun e he => ?_))
  rw [Pi.add_apply, Pi.add_apply, cut_apply, cut_apply, h2 _ he.1, h2 _ he.2]

/-- **From the column to the sides.**  A told column with a gap is the left side of a box, and an
event near the gap does not see the relative sign of its two parts.  If this sign is often wrong on
the event, then with more noise so is the relative sign of the lower part with the lower side and of
the upper part with the upper side, as long as the windows below and above the event do not tell
their lower sides from their upper sides. -/
theorem exists_le_noiseMean_mul_setError_sides {p p₁ q : ℝ} (hp : 0 < p) (hpp₁ : p < p₁)
    (hp₁ : p₁ < q) (hq : q < 1 / 2) {c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ c' > 0, ∀ (L : ℕ) [NeZero L] (x₁ x₂ y₁ y₂ a j b : ℕ) (D : Set (ZMod L × ZMod L × Fin 2))
      (P Q : ZMod L × ZMod L × Fin 2 → ℝ) (f : (ZMod L × ZMod L × Fin 2 → ZMod 2) → ℝ),
      x₁ < x₂ → x₂ + 2 ≤ L → y₁ < a → a < j → j + 1 < b → b < y₂ → y₂ + 2 ≤ L →
      (∀ e, 0 < P e ∧ P e < 1) → (∀ e ∈ D, Q e = P e) →
      (∀ e ∈ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂), e ∉ D → P e = p ∧ Q e = q) →
      (∀ e ∉ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂), P e = 1 / 2 ∧ Q e = 1 / 2) →
      D ⊆ inside (edgeFaces L) (box L x₁ x₂ (a + 1) (b - 1)) →
      (∀ e ∈ D, e ∉ inside (edgeFaces L) (box L x₁ x₁ y₁ j) ∧
        e ∉ inside (edgeFaces L) (box L x₁ x₁ (j + 1) y₂)) →
      (∀ c, 0 ≤ f c) → DependsOn f D →
      (∀ c σ α β, (∀ v ∈ box L x₁ x₁ (j + 1) (b - 1), σ v = α) →
        (∀ v ∈ box L x₁ x₁ (a + 1) j, σ v = β) → f (c + cut (edgeFaces L) σ) = f c) →
      ¬Tells (edgeFaces L) (fun _ => p₁) (box L x₁ x₂ y₁ a) (box L x₁ x₂ a a)
        (box L x₁ x₂ y₁ y₁) ε →
      ¬Tells (edgeFaces L) (fun _ => p₁) (box L x₁ x₂ b y₂) (box L x₁ x₂ b b)
        (box L x₁ x₂ y₂ y₂) ε →
      c * noiseMean P f ≤ noiseMean P (fun t => f t * setError (edgeFaces L) P
        (box L x₁ x₁ (j + 1) y₂) (box L x₁ x₁ y₁ j) t) →
      c' * noiseMean Q f ≤ noiseMean Q fun t => f t * setError (edgeFaces L) Q
        (box L x₁ x₁ y₁ j ∪ box L x₁ x₂ y₁ y₁) (box L x₁ x₁ (j + 1) y₂ ∪ box L x₁ x₂ y₂ y₂) t := by
  obtain ⟨c₁, hc₁, h₁⟩ :=
    exists_le_noiseMean_mul_setError_of_not_tells.{0, 0} hp hpp₁ (hp₁.trans hq) hc hε
  obtain ⟨c₂, hc₂, h₂⟩ :=
    exists_le_noiseMean_mul_setError_of_not_tells.{0, 0} (hp.trans hpp₁) hp₁ hq hc₁ hε
  refine ⟨c₂, hc₂, ?_⟩
  intro L _ x₁ x₂ y₁ y₂ a j b D P Q f hx hx₂ hya haj hjb hby hy₂ hP hQP hPQ hout hD hDcol hf hfD hfσ
    hT₁ hT₂ hX
  set W := box L x₁ x₂ y₁ y₂ with hW
  have hDW : D ⊆ inside (edgeFaces L) W := hD.trans (inside_mono fun v hv => by
    rw [mem_box] at hv ⊢; omega)
  set P₁ : ZMod L × ZMod L × Fin 2 → ℝ := fun e =>
    if e ∈ D then P e else if e ∈ inside (edgeFaces L) W then p₁ else 1 / 2 with hP₁
  have hP₁D : ∀ e ∈ D, P₁ e = P e := fun e he => if_pos he
  have hP₁W : ∀ e ∈ inside (edgeFaces L) W, e ∉ D → P₁ e = p₁ := fun e he he' =>
    (if_neg he').trans (if_pos he)
  have hP₁W' : ∀ e ∉ inside (edgeFaces L) W, P₁ e = 1 / 2 := fun e he =>
    (if_neg fun h => he (hDW h)).trans (if_neg he)
  have hpt : ∀ x y, x < L → y < L → ∃ v : ZMod L × ZMod L, v.1.val = x ∧ v.2.val = y :=
    fun x y hx hy => ⟨(x, y), ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy⟩
  obtain ⟨u₀, hu₀, hu₀'⟩ := hpt x₁ j (by omega) (by omega)
  obtain ⟨u₁, hu₁, hu₁'⟩ := hpt x₁ (j + 1) (by omega) (by omega)
  have hBox : ∀ {k₁ k₂ l₁ l₂ l₁' l₂' : ℕ} {v : ZMod L × ZMod L}, v ∈ box L k₁ k₂ l₁ l₂ →
      l₁' ≤ l₁ → l₂ ≤ l₂' → x₁ ≤ k₁ → k₂ ≤ x₂ → v ∈ box L x₁ x₂ l₁' l₂' := fun hv _ _ _ _ => by
    rw [mem_box] at hv ⊢
    omega
  have hcon : ∀ {P' : ZMod L × ZMod L × Fin 2 → ℝ} {ρ : ℝ}, ρ < 1 / 2 →
      (∀ e ∈ inside (edgeFaces L) W, e ∉ D → P' e = ρ) → ∀ {k₁ k₂ l₁ l₂}, x₁ ≤ k₁ → k₂ ≤ x₂ →
        y₁ ≤ l₁ → l₂ ≤ y₂ → (∀ e ∈ D, e ∉ inside (edgeFaces L) (box L k₁ k₂ l₁ l₂)) →
        ∀ σ : ZMod L × ZMod L → ZMod 2,
          (∀ u ∈ box L k₁ k₂ l₁ l₂, ∀ v ∈ box L k₁ k₂ l₁ l₂, σ u = σ v) →
          ∀ u ∈ box L k₁ k₂ l₁ l₂, ∀ v ∈ box L k₁ k₂ l₁ l₂, Joined (edgeFaces L) P' σ u v :=
    fun {P' ρ} hρ hP' {k₁ k₂ l₁ l₂} h1 h2 h3 h4 h5 σ hσ u hu v hv =>
      joined_box (by omega) (fun e he => by
        rw [hP' e (inside_mono (fun v hv => hBox hv h3 h4 h1 h2) he) fun h => h5 e h he]
        exact hρ.ne) hσ hu hv
  -- bonds outside a window
  have hwin : ∀ {l₁ l₂ : ℕ}, l₁ = y₁ ∨ l₂ = y₂ → ∀ e ∈ inside (edgeFaces L) W,
      e ∉ inside (edgeFaces L) (box L x₁ x₂ l₁ l₂) →
        e ∈ inside (edgeFaces L) (if l₁ = y₁ then box L x₁ x₂ l₂ y₂ else box L x₁ x₂ y₁ l₁) :=
    fun {l₁ l₂} h e he he' => by
      have h1 := val_of_mem_inside hx₂ hy₂ he
      obtain ⟨h2, h3⟩ := he
      rw [hW, mem_box] at h2 h3
      simp only [inside, Set.mem_ofPred_eq, mem_box] at he' ⊢
      split_ifs <;> simp only [mem_box] <;> omega
  -- the first step
  have h1 := h₁ _ _ (edgeFaces L) P P₁ D (box L x₁ x₁ (j + 1) y₂) (box L x₁ x₁ y₁ j)
    (box L (x₁ + 1) x₂ y₁ y₁) (box L x₁ x₁ (a + 1) j) (box L x₁ x₂ a y₂)
    (box L x₁ x₂ y₁ y₁) (box L x₁ x₂ y₁ a)
    (fun v => -boxPlace x₁ x₂ y₁ y₂ (y₂ - y₁ + 1) v) f hP hP₁D (fun e he => ?_) ⟨u₁, ?_⟩ ⟨u₀, ?_⟩
    (fun u hu v hv => ?_) (fun u hu v hv => ?_) ?_ (fun v hv => ?_) ?_ hf hfD (fun c σ hσ => ?_)
    (fun v hv => hBox hv (by omega) le_rfl le_rfl hx.le) (fun v hv => ?_) ?_ (fun v hv => ?_) ?_
    (fun e he => ?_) (fun e he => ?_) ?_ hX
  rotate_left
  · by_cases h : e ∈ inside (edgeFaces L) W
    · exact .inr ⟨(hPQ e h he).1, hP₁W e h he⟩
    · exact .inl ⟨(hout e h).1, hP₁W' e h⟩
  · rw [mem_box]; omega
  · rw [mem_box]; omega
  · obtain ⟨i, h1, hi⟩ := exists_boxPlace_eq x₁ x₂ y₁ y₂ (y₂ - y₁ + 1) u
    obtain ⟨i', h1', hi'⟩ := exists_boxPlace_eq x₁ x₂ y₁ y₂ (y₂ - y₁ + 1) v
    rw [mem_box] at hu hv
    rw [h1, h1']
    split_ifs <;> omega
  · obtain ⟨i, h1, hi⟩ := exists_boxPlace_eq x₁ x₂ y₁ y₂ (y₂ - y₁ + 1) u
    obtain ⟨i', h1', hi'⟩ := exists_boxPlace_eq x₁ x₂ y₁ y₂ (y₂ - y₁ + 1) v
    rw [mem_box] at hu hv
    rw [h1, h1']
    split_ifs <;> omega
  · refine (isRimOrder_boxPlace hx (by omega) hx₂ hy₂ _ hP₁W').neg.mono fun v hv => ?_
    simp only [Set.mem_union, mem_box] at hv
    simp only [boxRim, Set.mem_ofPred_eq, mem_box]
    omega
  · rw [mem_box] at hv ⊢; omega
  · rintro C (rfl | rfl)
    · exact hcon (hp₁.trans hq) hP₁W le_rfl hx.le (by omega) le_rfl fun e he => (hDcol e he).2
    · exact hcon (hp₁.trans hq) hP₁W le_rfl hx.le (by omega) (by omega) fun e he h =>
        (hDcol e he).1 (inside_mono (fun v hv => by rw [mem_box] at hv ⊢; omega) h)
  · refine hfσ c σ (σ u₁) (σ u₀) (fun v hv => hσ _ (.inl rfl) v ?_ u₁ ?_)
      fun v hv => hσ _ (.inr rfl) v hv u₀ ?_ <;> rw [mem_box] at * <;> omega
  · rw [mem_box] at hv ⊢; omega
  · rw [Set.disjoint_left]
    intro v hv hv'
    rw [mem_box] at hv hv'
    omega
  · rw [mem_box] at hv ⊢; omega
  · rw [Set.disjoint_left]
    intro e he he'
    have h1 := (hD he).1
    have h2 := he'.1
    rw [mem_box] at h1 h2
    omega
  · exact hP₁W e (inside_mono (fun v hv => hBox hv le_rfl (by omega) le_rfl le_rfl) he) fun h => by
      have h1 := (hD h).1
      have h2 := he.1
      rw [mem_box] at h1 h2
      omega
  · by_cases h : e ∈ inside (edgeFaces L) W
    · have h1 := hwin (.inl rfl) e h he
      rw [if_pos rfl] at h1
      exact .inr (.inl h1)
    · exact .inl (hP₁W' e h)
  · refine fun h => hT₁ ((tells_inter h ?_).mono subset_rfl (fun v hv => ?_) Set.inter_subset_left
      le_rfl)
    · rw [Set.disjoint_left]
      intro v hv hv'
      rw [mem_box] at hv hv'
      omega
    · have h1 := hv.1
      have h2 := hv.2
      rw [mem_box] at h1 h2 ⊢
      omega
  -- the second step
  obtain ⟨u₂, hu₂, hu₂'⟩ := hpt x₁ y₁ (by omega) (by omega)
  have hlow : box L x₁ x₁ y₁ j ∪ box L (x₁ + 1) x₂ y₁ y₁ =
      box L x₁ x₁ y₁ j ∪ box L x₁ x₂ y₁ y₁ := by
    ext v
    simp only [Set.mem_union, mem_box]
    omega
  have hupp : box L x₁ x₁ (j + 1) y₂ ∪ box L (x₁ + 1) x₂ y₂ y₂ =
      box L x₁ x₁ (j + 1) y₂ ∪ box L x₁ x₂ y₂ y₂ := by
    ext v
    simp only [Set.mem_union, mem_box]
    omega
  have hQW : ∀ e ∈ inside (edgeFaces L) W, e ∉ D → Q e = q := fun e he he' => (hPQ e he he').2
  have hP₁01 : ∀ e, 0 < P₁ e ∧ P₁ e < 1 := fun e => by
    simp only [hP₁]
    split_ifs
    · exact hP e
    · constructor <;> linarith
    · norm_num
  rw [hlow, setError_comm] at h1
  have h2 := h₂ _ _ (edgeFaces L) P₁ Q D (box L x₁ x₁ y₁ j ∪ box L x₁ x₂ y₁ y₁)
    (box L x₁ x₁ (j + 1) y₂) (box L (x₁ + 1) x₂ y₂ y₂) (box L x₁ x₁ (j + 1) (b - 1))
    (box L x₁ x₂ y₁ b) (box L x₁ x₂ y₂ y₂) (box L x₁ x₂ b y₂)
    (boxPlace x₁ x₂ y₁ y₂ (2 * (y₂ - y₁) + 2 * (x₂ - x₁))) f hP₁01
    (fun e he => (hQP e he).trans (hP₁D e he).symm) (fun e he => ?_) ⟨u₀, ?_⟩ ⟨u₁, ?_⟩
    (fun u hu v hv => ?_) (fun u hu v hv => ?_) ?_ (fun v hv => ?_) ?_ hf hfD (fun c σ hσ => ?_)
    (fun v hv => ?_) (fun v hv => ?_) ?_ (fun v hv => ?_) ?_
    (fun e he => ?_) (fun e he => ?_) ?_ h1
  rotate_left
  · by_cases h : e ∈ inside (edgeFaces L) W
    · exact .inr ⟨hP₁W e h he, hQW e h he⟩
    · exact .inl ⟨hP₁W' e h, (hout e h).2⟩
  · rw [Set.mem_union, mem_box]; omega
  · rw [mem_box]; omega
  · obtain ⟨i, h1, hi⟩ := exists_boxPlace_eq x₁ x₂ y₁ y₂ (2 * (y₂ - y₁) + 2 * (x₂ - x₁)) u
    obtain ⟨i', h1', hi'⟩ := exists_boxPlace_eq x₁ x₂ y₁ y₂ (2 * (y₂ - y₁) + 2 * (x₂ - x₁)) v
    simp only [Set.mem_union, mem_box] at hu hv
    rw [h1, h1']
    split_ifs <;> omega
  · obtain ⟨i, h1, hi⟩ := exists_boxPlace_eq x₁ x₂ y₁ y₂ (2 * (y₂ - y₁) + 2 * (x₂ - x₁)) u
    obtain ⟨i', h1', hi'⟩ := exists_boxPlace_eq x₁ x₂ y₁ y₂ (2 * (y₂ - y₁) + 2 * (x₂ - x₁)) v
    simp only [Set.mem_union, mem_box] at hu hv
    rw [h1, h1']
    split_ifs <;> omega
  · refine (isRimOrder_boxPlace hx (by omega) hx₂ hy₂ _ fun e he => (hout e he).2).mono
      fun v hv => ?_
    simp only [Set.mem_union, mem_box] at hv
    simp only [boxRim, Set.mem_ofPred_eq, mem_box]
    omega
  · rw [mem_box] at hv ⊢; omega
  · rintro C (rfl | rfl)
    · intro σ hσ
      have h2 : ∀ v ∈ box L x₁ x₁ y₁ j ∪ box L x₁ x₂ y₁ y₁, Joined (edgeFaces L) Q σ u₂ v := by
        rintro v (hv | hv)
        · exact hcon hq hQW le_rfl hx.le le_rfl (by omega) (fun e he => (hDcol e he).1) σ
            (fun u hu v hv => hσ u (.inl hu) v (.inl hv)) u₂ (by rw [mem_box]; omega) v hv
        · exact hcon hq hQW le_rfl le_rfl le_rfl (by omega) (fun e he h => by
            have h1 := (hD he).1
            have h2 := h.1
            rw [mem_box] at h1 h2
            omega) σ (fun u hu v hv => hσ u (.inr hu) v (.inr hv)) u₂ (by rw [mem_box]; omega) v hv
      exact fun u hu v hv => (h2 u hu).symm.trans (h2 v hv)
    · exact hcon hq hQW le_rfl hx.le (by omega) (by omega) fun e he h =>
        (hDcol e he).2 (inside_mono (fun v hv => by rw [mem_box] at hv ⊢; omega) h)
  · refine hfσ c σ (σ u₁) (σ u₀) (fun v hv => hσ _ (.inr rfl) v hv u₁ ?_)
      fun v hv => hσ _ (.inl rfl) v (.inl ?_) u₀ (.inl ?_) <;> rw [mem_box] at * <;> omega
  · simp only [Set.mem_union, mem_box] at hv ⊢; omega
  · rw [mem_box] at hv ⊢; omega
  · rw [Set.disjoint_left]
    intro v hv hv'
    rw [mem_box] at hv hv'
    omega
  · rw [mem_box] at hv ⊢; omega
  · rw [Set.disjoint_left]
    intro e he he'
    have h1 := (hD he).1
    have h2 := he'.1
    rw [mem_box] at h1 h2
    omega
  · exact hQW e (inside_mono (fun v hv => hBox hv (by omega) le_rfl le_rfl le_rfl) he) fun h => by
      have h1 := (hD h).1
      have h2 := he.1
      rw [mem_box] at h1 h2
      omega
  · by_cases h : e ∈ inside (edgeFaces L) W
    · have h1 := hwin (.inr rfl) e h he
      rw [if_neg (by omega)] at h1
      exact .inr (.inl h1)
    · exact .inl (hout e h).2
  · refine fun h => hT₂ (((tells_inter h ?_).of_noise_le (q := fun _ => p₁) (fun _ => hp₁.le)
      fun _ => hq.le).mono subset_rfl (fun v hv => ?_) Set.inter_subset_left le_rfl)
    · rw [Set.disjoint_left]
      intro v hv hv'
      rw [mem_box] at hv hv'
      omega
    · have h1 := hv.1
      have h2 := hv.2
      rw [mem_box] at h1 h2 ⊢
      omega
  · rw [Set.disjoint_left]
    intro v hv hv'
    simp only [Set.mem_union, mem_box] at hv hv'
    omega
  · rwa [hupp] at h2

end AdditionalLemmas.RandomBond
