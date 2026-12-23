/-
Triangle moves of a polygonal link as straight-line homotopies of its realisations.
-/
import Canon.Lemmas.Knot.Polygon.Move

/-!
# Sliding a vertex across a triangle

A triangle move of a realised polygonal link moves the paths along straight lines: they stay
embedded, and where they move they stay in the triangle.

## Main results

* `FieldTheoryResults.Orbifold.exists_slide`: the homotopy and the place where it moves.
-/

open scoped Manifold
open PolyLink Knot Knot.Realises

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ} {P : PolyLink n} {B : Fin n → Set ℝ} {γ : ℝ} {q : Fin n → ℝ → R3}

/-- **Sliding a vertex across a triangle.**  A triangle move of a realised embedded polygonal
link is a straight-line homotopy of realisations through paths that are injective and advance in
some direction on every short interval; a path moves only at parameters of the old edge, and
there it stays in the triangle. -/
theorem exists_slide (h : Realises P B γ q) (hP : P.Embedded) {i : Fin n} {A Bv C : R3}
    {l : List R3} (hrot : (P i).IsRotated (A :: Bv :: l)) (hC : ∀ t : ℝ, C ≠ A + t • (Bv - A))
    (hT : ∀ x ∈ triangle A Bv C, x ∈ P.carrier → x ∈ segment ℝ A Bv) :
    ∃ B' γ' q', Realises (Function.update P i (A :: C :: Bv :: l)) B' γ' q' ∧ ∃ δ', 0 < δ' ∧
      (∀ u ∈ Set.Icc (0 : ℝ) 1,
        (∀ j j' s s', (1 - u) • q j s + u • q' j s = (1 - u) • q j' s' + u • q' j' s' →
          j = j' ∧ ∃ k : ℤ, s - s' = k * (2 * Real.pi)) ∧
        ∀ j, LocDir (fun x => (1 - u) • q j x + u • q' j x) δ') ∧
      ∀ j x, q' j x = q j x ∨ q j x ∈ segment ℝ A Bv ∧
        ∀ u ∈ Set.Icc (0 : ℝ) 1, (1 - u) • q j x + u • q' j x ∈ triangle A Bv C := by
  have hAB : (A, Bv) ∈ edgeList (P i) :=
    (mem_edgeList_of_isRotated hrot).2 (by simp [edgeList_cons_cons])
  obtain ⟨a, b, hg, hqa, hqb⟩ := h.edge_mem i _ hAB
  have hba : 0 < b - a := sub_pos.2 hg.2.2.1
  have hat : a < (a + b) / 2 := by linarith
  have htb : (a + b) / 2 < b := by linarith
  obtain ⟨B₁, γ₁, hR, hg1, hg2⟩ := h.insert_time hP hrot hg hqa hqb hat htb
  generalize htdef : (a + b) / 2 = t at hat htb hR hg1 hg2
  have hMopen : q i t ∈ openSegment ℝ A Bv := by
    rw [mem_openSegment_iff]
    refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    rw [h.apply_of_gap hg hat.le htb.le, hqa, hqb]
    congr 2
    rw [← htdef]
    field_simp
    ring
  generalize hMdef : q i t = M at hR hMopen
  -- a piecewise linear function which is `1` at `t` and `0` at the other break points
  have hfper : Function.Periodic
      (Set.indicator {x : ℝ | ∃ m : ℤ, x = t + m * (2 * Real.pi)} fun _ => (1 : ℝ))
      (2 * Real.pi) := by
    intro x
    have hiff : x + 2 * Real.pi ∈ {x : ℝ | ∃ m : ℤ, x = t + m * (2 * Real.pi)} ↔
        x ∈ {x : ℝ | ∃ m : ℤ, x = t + m * (2 * Real.pi)} := by
      constructor
      · rintro ⟨m, hm⟩
        exact ⟨m - 1, by push_cast; linarith⟩
      · rintro ⟨m, hm⟩
        exact ⟨m + 1, by push_cast; linarith⟩
    by_cases hx : x ∈ {x : ℝ | ∃ m : ℤ, x = t + m * (2 * Real.pi)}
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.2 hx)]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h' => hx (hiff.1 h'))]
  obtain ⟨τ, hτper, hτB, hτpl⟩ := (hR.breaks i).exists_interpolation _ hfper
  have hτt : τ t = 1 := by
    rw [hτB t hg1.2.1]
    exact Set.indicator_of_mem (s := {x : ℝ | ∃ m : ℤ, x = t + m * (2 * Real.pi)})
      ⟨0, by simp⟩ _
  have hτ0 : ∀ x ∈ B₁ i, (∀ m : ℤ, x ≠ t + m * (2 * Real.pi)) → τ x = 0 := by
    intro x hx hxT
    rw [hτB x hx]
    exact Set.indicator_of_notMem (s := {x : ℝ | ∃ m : ℤ, x = t + m * (2 * Real.pi)})
      (fun ⟨m, hm⟩ => hxT m hm) _
  -- the polygonal links and the paths on the way
  have hnd₁ : (A :: M :: Bv :: l).Nodup := by
    have h1 := (hP.insert_of_mem_openSegment hrot hMopen).nodup i
    rwa [Function.update_self] at h1
  have hRu : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      Realises (Function.update P i (A :: AffineMap.lineMap M C u :: Bv :: l)) B₁ γ₁
        (Function.update q i fun x => q i x + τ x • (AffineMap.lineMap M C u - M)) ∧
      Embedded (Function.update P i (A :: AffineMap.lineMap M C u :: Bv :: l)) := by
    intro u hu
    have hE := hP.insert_lineMap hrot hC hT hMopen hu
    have hnd := hE.nodup i
    rw [Function.update_self] at hnd
    have hCu : AffineMap.lineMap M C u ∉ A :: Bv :: l := by
      intro hmem
      rcases List.mem_cons.1 hmem with h1 | h1
      · exact (List.nodup_cons.1 hnd).1 (h1 ▸ List.mem_cons_self)
      · exact (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1 h1
    have h1 := hR.replace_vertex (Function.update_self i _ P) hnd₁ hg1 hg2 hqa hMdef hqb hτper
      hτt hτ0 hτpl hCu
    rw [Function.update_idem] at h1
    exact ⟨h1, hE⟩
  have hfam : ∀ (u : ℝ) (j : Fin n) (x : ℝ),
      (1 - u) • q j x + u • (Function.update q i fun x => q i x + τ x • (C - M)) j x =
        (Function.update q i fun x => q i x + τ x • (AffineMap.lineMap M C u - M)) j x := by
    intro u j x
    by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, AffineMap.lineMap_apply_module']
      module
    · simp only [Function.update_of_ne hj]
      module
  have h1 := (hRu 1 ⟨zero_le_one, le_rfl⟩).1
  rw [AffineMap.lineMap_apply_one] at h1
  have hγ₁ := hR.pos i
  refine ⟨B₁, γ₁, _, h1, γ₁ / 2, half_pos hγ₁, fun u hu => ⟨fun j j' s s' hss' => ?_,
    fun j => ?_⟩, fun j x => ?_⟩
  · rw [hfam, hfam] at hss'
    exact (hRu u hu).1.injective (hRu u hu).2 j j' s s' hss'
  · rw [funext fun x => hfam u j x]
    exact ((hRu u hu).1.pl j).locDir hγ₁ (hRu u hu).1.lt_pi fun s s' hss' =>
      ((hRu u hu).1.injective (hRu u hu).2 j j s s' hss').2
  · by_cases hjx : j = i ∧ τ x ≠ 0
    swap
    · refine Or.inl ?_
      by_cases hj : j = i
      · subst hj
        have h0 : τ x = 0 := not_not.1 fun h0 => hjx ⟨rfl, h0⟩
        simp [Function.update_self, h0]
      · rw [Function.update_of_ne hj]
    obtain ⟨rfl, hτx⟩ := hjx
    -- the point lies on one of the two halves of the old edge
    obtain ⟨a', b', hg', hxa, hxb⟩ := (hR.breaks j).exists_gap x
    have hin : x ∈ Set.Icc a' b' := ⟨hxa, hxb.le⟩
    have hval : ∀ w : ℝ, (Function.update q j fun x => q j x + τ x • w • (C - M)) j x =
        q j a' + τ a' • w • (C - M) + ((x - a') / (b' - a')) •
          (q j b' + τ b' • w • (C - M) - (q j a' + τ a' • w • (C - M))) := fun w => by
      rw [Function.update_self]
      exact ((hR.pl j).add_smul hτpl (w • (C - M))).2 a' b' hg'.2.2.1 hg'.2.2.2 x hin
    have hcs : (x - a') / (b' - a') ∈ Set.Icc (0 : ℝ) 1 := by
      have := hg'.2.2.1
      exact ⟨div_nonneg (by linarith) (by linarith), by rw [div_le_one (by linarith)]; linarith⟩
    have hAt : A ∈ triangle A Bv C := ⟨1, 0, 0, by norm_num⟩
    have hBt : Bv ∈ triangle A Bv C := ⟨0, 1, 0, by norm_num⟩
    have hCt : C ∈ triangle A Bv C := ⟨0, 0, 1, by norm_num⟩
    have hconv : Convex ℝ (triangle A Bv C) := by
      rintro _ ⟨a₁, b₁, c₁, ha₁, hb₁, hc₁, hs₁, rfl⟩ _ ⟨a₂, b₂, c₂, ha₂, hb₂, hc₂, hs₂, rfl⟩
        e f he hf hef
      exact ⟨e * a₁ + f * a₂, e * b₁ + f * b₂, e * c₁ + f * c₂, by positivity, by positivity,
        by positivity, by linear_combination e * hs₁ + f * hs₂ + hef, by module⟩
    have hsub : segment ℝ A Bv ⊆ triangle A Bv C := hconv.segment_subset hAt hBt
    have hMs := openSegment_subset_segment ℝ A Bv hMopen
    -- the values at the two ends
    have hend : ∀ m : ℤ, (q j (a + m * (2 * Real.pi)) = A ∧ τ (a + m * (2 * Real.pi)) = 0) ∧
        (q j (t + m * (2 * Real.pi)) = M ∧ τ (t + m * (2 * Real.pi)) = 1) ∧
        q j (b + m * (2 * Real.pi)) = Bv ∧ τ (b + m * (2 * Real.pi)) = 0 := fun m => by
      have hper := hR.periodic j
      refine ⟨⟨by rw [hper.int_mul m, hqa], ?_⟩, ⟨by rw [hper.int_mul m, hMdef],
        by rw [hτper.int_mul m, hτt]⟩, by rw [hper.int_mul m, hqb], ?_⟩
      · rw [hτper.int_mul m]
        refine hτ0 a hg1.1 fun k hk => ?_
        have := hg1.2.2.1
        have : q j a = M := by rw [hk, hper.int_mul k, hMdef]
        exact (List.nodup_cons.1 hnd₁).1 ((hqa.symm.trans this) ▸ List.mem_cons_self)
      · rw [hτper.int_mul m]
        refine hτ0 b hg2.2.1 fun k hk => ?_
        have : q j b = M := by rw [hk, hper.int_mul k, hMdef]
        exact (List.nodup_cons.1 (List.nodup_cons.1 hnd₁).2).1
          ((hqb.symm.trans this) ▸ List.mem_cons_self)
    obtain ⟨P₁, P₂, hP₁, hP₂, hv₁, hv₂⟩ : ∃ P₁ P₂ : ℝ → R3,
        (∀ w ∈ Set.Icc (0 : ℝ) 1, P₁ w ∈ triangle A Bv C ∧ P₁ 0 ∈ segment ℝ A Bv) ∧
        (∀ w ∈ Set.Icc (0 : ℝ) 1, P₂ w ∈ triangle A Bv C ∧ P₂ 0 ∈ segment ℝ A Bv) ∧
        (∀ w, q j a' + τ a' • w • (C - M) = P₁ w) ∧
        ∀ w, q j b' + τ b' • w • (C - M) = P₂ w := by
      have hMC : ∀ w ∈ Set.Icc (0 : ℝ) 1, M + w • (C - M) ∈ triangle A Bv C := fun w hw =>
        hconv.add_smul_sub_mem (hsub hMs) hCt hw
      by_cases h1' : ∃ m : ℤ, a' = t + m * (2 * Real.pi)
      · obtain ⟨m, rfl⟩ := h1'
        obtain rfl := hg'.eq_of_left (hg2.shift (hR.breaks j) m)
        exact ⟨fun w => M + w • (C - M), fun _ => Bv,
          fun w hw => ⟨hMC w hw, by simpa using hMs⟩,
          fun w _ => ⟨hBt, right_mem_segment ℝ A Bv⟩,
          fun w => by rw [(hend m).2.1.1, (hend m).2.1.2, one_smul],
          fun w => by rw [(hend m).2.2.1, (hend m).2.2.2, zero_smul, add_zero]⟩
      by_cases h2' : ∃ m : ℤ, b' = t + m * (2 * Real.pi)
      · obtain ⟨m, rfl⟩ := h2'
        obtain rfl := hg'.eq_of_right (hg1.shift (hR.breaks j) m)
        exact ⟨fun _ => A, fun w => M + w • (C - M),
          fun w _ => ⟨hAt, left_mem_segment ℝ A Bv⟩,
          fun w hw => ⟨hMC w hw, by simpa using hMs⟩,
          fun w => by rw [(hend m).1.1, (hend m).1.2, zero_smul, add_zero],
          fun w => by rw [(hend m).2.1.1, (hend m).2.1.2, one_smul]⟩
      push Not at h1' h2'
      refine absurd ?_ hτx
      rw [hτpl.2 a' b' hg'.2.2.1 hg'.2.2.2 x hin, hτ0 a' hg'.1 h1', hτ0 b' hg'.2.1 h2']
      simp
    have hq : ∀ w, q j x + τ x • w • (C - M) =
        P₁ w + ((x - a') / (b' - a')) • (P₂ w - P₁ w) := fun w => by
      rw [← hv₁, ← hv₂]
      simpa using hval w
    refine Or.inr ⟨?_, fun u hu => ?_⟩
    · have := hq 0
      simp only [zero_smul, smul_zero, add_zero] at this
      rw [this]
      exact (convex_segment A Bv).add_smul_sub_mem (hP₁ 0 (by simp)).2 (hP₂ 0 (by simp)).2 hcs
    · rw [hfam u j x, Function.update_self, show AffineMap.lineMap M C u - M = u • (C - M) by
        rw [AffineMap.lineMap_apply_module']; module, hq u]
      exact hconv.add_smul_sub_mem (hP₁ u hu).1 (hP₂ u hu).1 hcs

end FieldTheoryResults.Orbifold

end
