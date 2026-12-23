/-
Two gates at a corner of a box.
-/
import Canon.Lemmas.FerromagneticPoint.RimOrder
import Canon.Lemmas.FerromagneticPoint.WindowErrors

/-!
# Two gates at a corner

The left side and the upper side of a box are told, each with a gap.  On an event near the two gaps
we glue the relative sign of the two parts of the left side to that of the two parts of the upper
side.

## Main results

* `AdditionalLemmas.RandomBond.exists_le_noiseMean_mul_setError_corner`: the corner between the gaps is
  not known from the rest of the rim.
-/

open Finset
open scoped Classical
open ToricCode (edgeFaces)
open ComparisonTheorems.RandomBond

namespace AdditionalLemmas.RandomBond

/-- **Two gates at a corner.**  The left side and the upper side of a box are told, each with a gap,
and the events `f₁` and `f₂` are found near the gaps.  If on `f₁` the relative sign of the two parts
of the upper side is often wrong, although the left part of the box is told too, and if on `f₂` the
relative sign of the two parts of the left side is often wrong, although the upper part of the box
is told too, then with more noise on both events the corner between the gaps is not known from the
rest of the rim. -/
theorem exists_le_noiseMean_mul_setError_corner {p q : ℝ} (hp : 0 < p) (hpq : p < q)
    (hq : q < 1 / 2) {c : ℝ} (hc : 0 < c) :
    ∃ c' > 0, ∀ (L : ℕ) [NeZero L] (x₁ x₂ y₁ y₂ i j a b : ℕ)
      (D₁ D₂ : Set (ZMod L × ZMod L × Fin 2)) (P Q : ZMod L × ZMod L × Fin 2 → ℝ)
      (f₁ f₂ : (ZMod L × ZMod L × Fin 2 → ZMod 2) → ℝ),
      x₁ < a → a < i → i < x₂ → x₂ + 2 ≤ L → y₁ ≤ j → j + 1 < b → b < y₂ → y₂ + 2 ≤ L →
      (∀ e, 0 < P e ∧ P e < 1) → (∀ e ∈ D₁ ∪ D₂, Q e = P e) →
      (∀ e ∈ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂), e ∉ D₁ ∪ D₂ → P e = p ∧ Q e = q) →
      (∀ e ∉ inside (edgeFaces L) (box L x₁ x₂ y₁ y₂), P e = 1 / 2 ∧ Q e = 1 / 2) →
      D₁ ⊆ inside (edgeFaces L) (box L (a + 1) x₂ (b + 1) y₂) →
      D₂ ⊆ inside (edgeFaces L) (box L x₁ (a - 1) y₁ (b - 1)) →
      (∀ e ∈ D₁, e ∉ inside (edgeFaces L) (box L x₁ i y₂ y₂) ∧
        e ∉ inside (edgeFaces L) (box L (i + 1) x₂ y₂ y₂)) →
      (∀ e ∈ D₂, e ∉ inside (edgeFaces L) (box L x₁ x₁ (j + 1) y₂) ∧
        e ∉ inside (edgeFaces L) (box L x₁ x₁ y₁ j)) →
      (∀ c, 0 ≤ f₁ c) → (∀ c, 0 ≤ f₂ c) → DependsOn f₁ D₁ → DependsOn f₂ D₂ →
      (∀ c σ u v, (∀ w ∈ box L x₁ i y₂ y₂, σ w = u) → (∀ w ∈ box L (i + 1) x₂ y₂ y₂, σ w = v) →
        f₁ (c + cut (edgeFaces L) σ) = f₁ c) →
      (∀ c σ u v, (∀ w ∈ box L x₁ x₁ (j + 1) y₂, σ w = u) → (∀ w ∈ box L x₁ x₁ y₁ j, σ w = v) →
        f₂ (c + cut (edgeFaces L) σ) = f₂ c) →
      (∀ P', P' = seen P (inside (edgeFaces L) (box L a x₂ y₁ y₂)) →
        c * noiseMean P' f₁ ≤ noiseMean P' fun t => f₁ t * setError (edgeFaces L) P'
          (box L a i y₂ y₂ ∪ box L a a y₁ y₂) (box L (i + 1) x₂ y₂ y₂ ∪ box L x₂ x₂ y₁ y₂) t) →
      (∀ P', P' = seen Q (inside (edgeFaces L) (box L x₁ x₂ y₁ b)) →
        c * noiseMean P' f₂ ≤ noiseMean P' fun t => f₂ t * setError (edgeFaces L) P'
          (box L x₁ x₁ (j + 1) b ∪ box L x₁ x₂ b b) (box L x₁ x₁ y₁ j ∪ box L x₁ x₂ y₁ y₁) t) →
      c' * noiseMean Q (fun t => f₁ t * f₂ t) ≤
        noiseMean Q fun t => f₁ t * f₂ t * setError (edgeFaces L) Q
          (box L x₁ x₁ (j + 1) y₂ ∪ box L x₁ i y₂ y₂) (box L (i + 1) x₂ y₂ y₂ ∪ box L x₂ x₂ y₁ y₂ ∪
            (box L x₁ x₁ y₁ j ∪ box L x₁ x₂ y₁ y₁)) t := by
  obtain ⟨c', hc', h⟩ := exists_le_noiseMean_mul_setError_of_pieces.{0, 0} hp hpq hq hc
  refine ⟨c', hc', ?_⟩
  intro L _ x₁ x₂ y₁ y₂ i j a b D₁ D₂ P Q f₁ f₂ hxa hai hix hx₂ hyj hjb hby hy₂ hP hQP hPQ hout hD₁
    hD₂ hD₁' hD₂' hf₁ hf₂ hf₁D hf₂D hf₁σ hf₂σ hX hY
  set W := box L x₁ x₂ y₁ y₂ with hW
  have hDW : D₁ ∪ D₂ ⊆ inside (edgeFaces L) W := Set.union_subset
    (hD₁.trans (inside_mono fun v hv => by rw [mem_box] at hv ⊢; omega))
    (hD₂.trans (inside_mono fun v hv => by rw [mem_box] at hv ⊢; omega))
  have hQ : ∀ e, 0 < Q e ∧ Q e < 1 := fun e => by
    by_cases he : e ∈ inside (edgeFaces L) W
    · by_cases he' : e ∈ D₁ ∪ D₂
      · rw [hQP e he']; exact hP e
      · rw [(hPQ e he he').2]; constructor <;> linarith
    · rw [(hout e he).2]; norm_num
  have hseen : ∀ {P : ZMod L × ZMod L × Fin 2 → ℝ} (S : Set (ZMod L × ZMod L × Fin 2)),
      (∀ e, 0 < P e ∧ P e < 1) → ∀ e, 0 < seen P S e ∧ seen P S e < 1 := fun S hP e => by
    unfold seen
    split_ifs
    exacts [hP e, by norm_num]
  have hpt : ∀ x y, x < L → y < L → ∃ v : ZMod L × ZMod L, v.1.val = x ∧ v.2.val = y :=
    fun x y hx hy => ⟨(x, y), ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy⟩
  obtain ⟨u₀, hu₀, hu₀'⟩ := hpt x₁ y₂ (by omega) (by omega)
  obtain ⟨u₁, hu₁, hu₁'⟩ := hpt x₂ y₂ (by omega) (by omega)
  obtain ⟨u₂, hu₂, hu₂'⟩ := hpt x₁ y₁ (by omega) (by omega)
  -- bonds outside the two windows
  have hwin₁ : ∀ e ∈ inside (edgeFaces L) W, e ∉ inside (edgeFaces L) (box L a x₂ y₁ y₂) →
      e ∈ inside (edgeFaces L) (box L x₁ a y₁ y₂) := fun e he he' => by
    have h1 := val_of_mem_inside hx₂ hy₂ he
    obtain ⟨h2, h3⟩ := he
    rw [hW, mem_box] at h2 h3
    simp only [inside, Set.mem_ofPred_eq, mem_box] at he' ⊢
    omega
  have hwin₂ : ∀ e ∈ inside (edgeFaces L) W, e ∉ inside (edgeFaces L) (box L x₁ x₂ y₁ b) →
      e ∈ inside (edgeFaces L) (box L x₁ x₂ b y₂) := fun e he he' => by
    have h1 := val_of_mem_inside hx₂ hy₂ he
    obtain ⟨h2, h3⟩ := he
    rw [hW, mem_box] at h2 h3
    simp only [inside, Set.mem_ofPred_eq, mem_box] at he' ⊢
    omega
  set A := box L x₁ x₁ (j + 1) y₂ ∪ box L x₁ i y₂ y₂ with hA
  set A₁ := box L x₁ i y₂ y₂ ∪ box L x₁ a y₁ y₂ with hA₁
  set S₁ := box L (i + 1) x₂ y₂ y₂ ∪ box L x₂ x₂ y₁ y₂ with hS₁
  set A₂ := box L x₁ x₁ (j + 1) y₂ ∪ box L x₁ x₂ b y₂ with hA₂
  set T₂ := box L x₁ x₁ y₁ j ∪ box L x₁ x₂ y₁ y₁ with hT₂
  have hAS₁ : Disjoint A₁ S₁ := by
    rw [Set.disjoint_left]
    intro v hv hv'
    simp only [hA₁, hS₁, Set.mem_union, mem_box] at hv hv'
    omega
  have hAT₂ : Disjoint A₂ T₂ := by
    rw [Set.disjoint_left]
    intro v hv hv'
    simp only [hA₂, hT₂, Set.mem_union, mem_box] at hv hv'
    omega
  have hW₁ : ∀ e ∉ inside (edgeFaces L) (box L a x₂ y₁ y₂), P e = 1 / 2 ∨
      e ∈ inside (edgeFaces L) A₁ ∨ e ∈ inside (edgeFaces L) S₁ := fun e he => by
    by_cases he' : e ∈ inside (edgeFaces L) W
    · exact .inr (.inl (inside_mono Set.subset_union_right (hwin₁ e he' he)))
    · exact .inl (hout e he').1
  have hW₂ : ∀ e ∉ inside (edgeFaces L) (box L x₁ x₂ y₁ b), Q e = 1 / 2 ∨
      e ∈ inside (edgeFaces L) A₂ ∨ e ∈ inside (edgeFaces L) T₂ := fun e he => by
    by_cases he' : e ∈ inside (edgeFaces L) W
    · exact .inr (.inl (inside_mono Set.subset_union_right (hwin₂ e he' he)))
    · exact .inl (hout e he').2
  have hX₁ := dependsOn_setError hP hAS₁ hW₁
  have hY₁ := dependsOn_setError hQ hAT₂ hW₂
  have hD₁W : D₁ ⊆ inside (edgeFaces L) (box L a x₂ y₁ y₂) :=
    hD₁.trans (inside_mono fun v hv => by rw [mem_box] at hv ⊢; omega)
  have hD₂W : D₂ ⊆ inside (edgeFaces L) (box L x₁ x₂ y₁ b) :=
    hD₂.trans (inside_mono fun v hv => by rw [mem_box] at hv ⊢; omega)
  have hsame : ∀ {P : ZMod L × ZMod L × Fin 2 → ℝ} {S : Set (ZMod L × ZMod L × Fin 2)}, ∀ e ∈ S,
      P e = seen P S e := fun e he => (if_pos he).symm
  have h1 : setError (edgeFaces L) P A₁ S₁ =
      setError (edgeFaces L) (seen P (inside (edgeFaces L) (box L a x₂ y₁ y₂)))
        (box L a i y₂ y₂ ∪ box L a a y₁ y₂) S₁ := by
    refine setError_eq_of_inside hP (hseen _ hP) hsame hAS₁ (hAS₁.mono_left fun v hv => ?_) ?_ rfl
      hW₁ fun e he => .inl (if_neg he)
    · simp only [hA₁, Set.mem_union, mem_box] at hv ⊢
      omega
    · ext v
      simp only [hA₁, Set.mem_inter_iff, Set.mem_union, mem_box]
      omega
  have h2 : setError (edgeFaces L) Q A₂ T₂ =
      setError (edgeFaces L) (seen Q (inside (edgeFaces L) (box L x₁ x₂ y₁ b)))
        (box L x₁ x₁ (j + 1) b ∪ box L x₁ x₂ b b) T₂ := by
    refine setError_eq_of_inside hQ (hseen _ hQ) hsame hAT₂ (hAT₂.mono_left fun v hv => ?_) ?_ rfl
      hW₂ fun e he => .inl (if_neg he)
    · simp only [hA₂, Set.mem_union, mem_box] at hv ⊢
      omega
    · ext v
      simp only [hA₂, Set.mem_inter_iff, Set.mem_union, mem_box]
      omega
  have h3 : ∀ {P : ZMod L × ZMod L × Fin 2 → ℝ} {S D : Set (ZMod L × ZMod L × Fin 2)}
      {f g : (ZMod L × ZMod L × Fin 2 → ZMod 2) → ℝ}, DependsOn f D → D ⊆ S → DependsOn g S →
      c * noiseMean (seen P S) f ≤ noiseMean (seen P S) (fun t => f t * g t) →
      c * noiseMean P f ≤ noiseMean P fun t => f t * g t := fun hf hD hg h => by
    rwa [noiseMean_congr (hf.mono hD) fun e he => hsame e he, noiseMean_congr (F := fun t => _ * _)
      (fun c d hcd => congrArg₂ _ (hf.mono hD hcd) (hg hcd)) fun e he => hsame e he]
  have hcon : ∀ {k₁ k₂ l₁ l₂}, x₁ ≤ k₁ → k₂ ≤ x₂ → y₁ ≤ l₁ → l₂ ≤ y₂ →
      (∀ e ∈ D₁ ∪ D₂, e ∉ inside (edgeFaces L) (box L k₁ k₂ l₁ l₂)) →
        ∀ σ : ZMod L × ZMod L → ZMod 2,
          (∀ u ∈ box L k₁ k₂ l₁ l₂, ∀ v ∈ box L k₁ k₂ l₁ l₂, σ u = σ v) →
          ∀ u ∈ box L k₁ k₂ l₁ l₂, ∀ v ∈ box L k₁ k₂ l₁ l₂, Joined (edgeFaces L) Q σ u v :=
    fun {k₁ k₂ l₁ l₂} h1 h2 h3 h4 h5 σ hσ u hu v hv => joined_box (by omega) (fun e he => by
      rw [(hPQ e (inside_mono (fun v hv => by rw [hW, mem_box] at *; omega) he)
        fun h => h5 e h he).2]
      exact hq.ne) hσ hu hv
  have hcol : ∀ {l₁ l₂}, y₁ ≤ l₁ → l₂ ≤ y₂ → (∀ e ∈ D₂, e ∉ inside (edgeFaces L)
      (box L x₁ x₁ l₁ l₂)) → ∀ e ∈ D₁ ∪ D₂, e ∉ inside (edgeFaces L) (box L x₁ x₁ l₁ l₂) := by
    rintro l₁ l₂ h1 h2 h3 e (he | he)
    · intro h
      have h4 := (hD₁ he).1
      have h5 := h.1
      rw [mem_box] at h4 h5
      omega
    · exact h3 e he
  have hrow : ∀ {k₁ k₂}, x₁ ≤ k₁ → k₂ ≤ x₂ → (∀ e ∈ D₁, e ∉ inside (edgeFaces L)
      (box L k₁ k₂ y₂ y₂)) → ∀ e ∈ D₁ ∪ D₂, e ∉ inside (edgeFaces L) (box L k₁ k₂ y₂ y₂) := by
    rintro k₁ k₂ h1 h2 h3 e (he | he)
    · exact h3 e he
    · intro h
      have h4 := (hD₂ he).1
      have h5 := h.1
      rw [mem_box] at h4 h5
      omega
  have hrim := isRimOrder_boxPlace (L := L) (x₁ := x₁) (x₂ := x₂) (y₁ := y₁) (y₂ := y₂) (by omega)
    (by omega) hx₂ hy₂ (y₂ - y₁ + (x₂ - x₁) + 1) fun e he => (hout e he).2
  have hAR : A ∪ (box L (i + 1) x₂ y₂ y₂ ∪ box L x₂ x₂ (y₁ + 1) y₂) ∪ T₂ ⊆
      boxRim L x₁ x₂ y₁ y₂ := fun v hv => by
    simp only [hA, hT₂, Set.mem_union, mem_box] at hv
    simp only [boxRim, Set.mem_ofPred_eq, mem_box]
    omega
  have hST : box L (i + 1) x₂ y₂ y₂ ∪ box L x₂ x₂ (y₁ + 1) y₂ ∪ T₂ = S₁ ∪ T₂ := by
    ext v
    simp only [hS₁, hT₂, Set.mem_union, mem_box]
    omega
  have key := h _ _ (edgeFaces L) P Q D₁ D₂ A (box L (i + 1) x₂ y₂ y₂ ∪ box L x₂ x₂ (y₁ + 1) y₂)
    T₂ (box L (i + 1) x₂ y₂ y₂) (box L x₁ x₁ y₁ j) A₁ S₁ A₂ T₂
    (boxPlace x₁ x₂ y₁ y₂ (y₂ - y₁ + (x₂ - x₁) + 1)) f₁ f₂ hP ?_ hQP (fun e he => ?_) ⟨u₀, ?_⟩
    ⟨u₁, ?_⟩ (fun u hu v hv => ?_) (fun u hu v hv => ?_) ?_ Set.subset_union_left
    Set.subset_union_left ?_ ?_ hf₁ hf₂ hf₁D hf₂D (fun c σ hσ => ⟨?_, ?_⟩) (fun v hv => ?_)
    (fun v hv => ?_) hAS₁ (fun v hv => ?_) subset_rfl hAT₂ (fun v hv => ?_) (fun v hv => ?_)
    (hX₁.mono fun e he he' => ?_) (hY₁.mono fun e he he' => ?_) (h3 hf₁D hD₁W hX₁ ?_)
    (h3 hf₂D hD₂W hY₁ ?_)
  rotate_left
  · rw [Set.disjoint_left]
    intro e he he'
    have h4 := (hD₁ he).1
    have h5 := (hD₂ he').1
    rw [mem_box] at h4 h5
    omega
  · by_cases h : e ∈ inside (edgeFaces L) W
    · exact .inr (hPQ e h he)
    · exact .inl (hout e h)
  · rw [hA, Set.mem_union, mem_box, mem_box]; omega
  · rw [Set.mem_union, mem_box, mem_box]; omega
  · obtain ⟨k, h1, hk⟩ := exists_boxPlace_eq x₁ x₂ y₁ y₂ (y₂ - y₁ + (x₂ - x₁) + 1) u
    obtain ⟨k', h1', hk'⟩ := exists_boxPlace_eq x₁ x₂ y₁ y₂ (y₂ - y₁ + (x₂ - x₁) + 1) v
    simp only [hA, Set.mem_union, mem_box] at hu hv
    rw [h1, h1']
    split_ifs <;> omega
  · obtain ⟨k, h1, hk⟩ := exists_boxPlace_eq x₁ x₂ y₁ y₂ (y₂ - y₁ + (x₂ - x₁) + 1) u
    obtain ⟨k', h1', hk'⟩ := exists_boxPlace_eq x₁ x₂ y₁ y₂ (y₂ - y₁ + (x₂ - x₁) + 1) v
    simp only [hA, hT₂, Set.mem_union, mem_box] at hu hv
    rw [h1, h1']
    split_ifs <;> omega
  · exact (hrim.mono hAR).1.mono (Set.union_subset_union_left _ Set.subset_union_right)
  · rintro B (rfl | rfl | rfl)
    · intro σ hσ
      have h4 : ∀ v ∈ A, Joined (edgeFaces L) Q σ u₀ v := by
        rintro v (hv | hv)
        · exact hcon le_rfl (by omega) (by omega) le_rfl (hcol (by omega) le_rfl fun e he =>
            (hD₂' e he).1) σ (fun u hu v hv => hσ u (.inl hu) v (.inl hv)) u₀
              (by rw [mem_box]; omega) v hv
        · exact hcon le_rfl (by omega) (by omega) le_rfl (hrow le_rfl (by omega) fun e he =>
            (hD₁' e he).1) σ (fun u hu v hv => hσ u (.inr hu) v (.inr hv)) u₀
              (by rw [mem_box]; omega) v hv
      exact fun u hu v hv => (h4 u hu).symm.trans (h4 v hv)
    · exact hcon (by omega) le_rfl (by omega) le_rfl (hrow (by omega) le_rfl fun e he =>
        (hD₁' e he).2)
    · exact hcon le_rfl (by omega) le_rfl (by omega) (hcol le_rfl (by omega) fun e he =>
        (hD₂' e he).2)
  · exact (hrim.mono hAR).2
  · exact hf₁σ _ σ (σ u₀) (σ u₁) (fun v hv => hσ _ (.inl rfl) v (.inr hv) u₀
      (.inl (by rw [mem_box]; omega))) fun v hv => hσ _ (.inr (.inl rfl)) v hv u₁
        (by rw [mem_box]; omega)
  · exact hf₂σ _ σ (σ u₀) (σ u₂) (fun v hv => hσ _ (.inl rfl) v (.inl hv) u₀
      (.inl (by rw [mem_box]; omega))) fun v hv => hσ _ (.inr (.inr rfl)) v hv u₂
        (by rw [mem_box]; omega)
  · simp only [hA, hA₁, Set.mem_union, mem_box] at hv ⊢; omega
  · simp only [hS₁, Set.mem_union, mem_box] at hv ⊢; omega
  · simp only [hA, hA₂, Set.mem_union, mem_box] at hv ⊢; omega
  · simp only [hA₁, Set.mem_union, mem_box] at hv ⊢; omega
  · simp only [hA₂, Set.mem_union, mem_box] at hv ⊢; omega
  · have h4 := (hD₂ he').1
    have h5 := he.1
    rw [mem_box] at h4 h5
    omega
  · have h4 := (hD₁ he').1
    have h5 := he.1
    rw [mem_box] at h4 h5
    omega
  · rw [h1]
    exact hX _ rfl
  · rw [h2]
    exact hY _ rfl
  · rwa [hST] at key

end AdditionalLemmas.RandomBond
