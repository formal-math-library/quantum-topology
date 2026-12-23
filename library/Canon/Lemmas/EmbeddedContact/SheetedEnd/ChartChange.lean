/-
The windings of the ends of curves near a closed orbit in two charts.
-/
import Canon.Lemmas.EmbeddedContact.Ends.WindingFamilies
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartRotation
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartValues
import Canon.Lemmas.EmbeddedContact.SheetedEnd.NoBranching
import Canon.Lemmas.EmbeddedContact.SheetedEnd.SheetLimits

/-!
# The windings of an end in two charts

The values of a curve near a closed orbit turn round each other and round the orbit. In another
chart about the orbit each of them, and each pair, turns more often by as much as the rotation
number of the orbit grows.

## Main results

* `EmbeddedContact.Ends.IsTransition.exists_hasWinding`: the values after a change of coordinates.
* `EmbeddedContact.Ends.IsFibredChart.exists_hasWinding`: the windings of pairs of values.
* `EmbeddedContact.Ends.IsFibredChart.exists_hasWinding_prod`: the windings round the orbit.
-/

open Complex Filter Function Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact.Ends

variable {K K' : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {δ c : ℝ} {G : ℝ → ℂ}
  {τ : ℝ × ℂ → ℝ × ℝ × ℂ} {n : ℕ}

/-- **The windings of the values** after a change of coordinates. -/
theorem IsTransition.exists_hasWinding (h : IsTransition K K' δ c G τ) (hδ : 0 < δ) {m W : ℤ}
    (hm : HasWinding G 1 m) {f : Fin n → ℝ × ℝ → ℂ} {S r : ℝ} (hr : 0 < r)
    (hf : ∀ i, DifferentiableOn ℝ (f i) {x | S < x.1})
    (hf0 : ∀ i, Tendsto (f i) (comap Prod.fst atTop) (𝓝 0))
    (hf' : ∀ i, Tendsto (fderiv ℝ (f i)) (comap Prod.fst atTop) (𝓝 0))
    (hi : ∀ x : ℝ × ℝ, S < x.1 → Injective (f · x)) {π : Equiv.Perm (Fin n)}
    (hπ : ∀ x : ℝ × ℝ, S < x.1 → ∀ i, f i (x + (0, 1)) = f (π i) x)
    (hW : ∀ s, S < s → HasWinding (fun t => pairProduct (f · (s, t))) 1 W) :
    ∃ (η S' : ℝ) (z : Fin n → ℝ × ℝ → ℂ), 0 < η ∧ η < min δ r ∧ ∀ x : ℝ × ℝ, S' < x.1 →
      (∀ w, ‖w‖ ≤ η → S < (foot τ x w).1) ∧ Injective (z · x) ∧
      (∀ w i, ‖w‖ ≤ η ∧ (τ (x.2, w)).2.2 = f i (foot τ x w) ↔ w = z i x) ∧
      HasWinding (fun t => pairProduct (z · (x.1, t))) 1 (W - m * (n * (n - 1))) := by
  classical
  obtain ⟨η, S', z, hη, hηδ, hzc, hz⟩ := h.exists_values hδ hr hf hf0 hf'
  have hinj (x : ℝ × ℝ) (hx : S' < x.1) : Injective (z · x) := fun i j (hij : z i x = z j x) => by
    obtain ⟨h1, h2, -⟩ := hz x hx
    have h3 := (h2 _ i).2 rfl
    have h4 := (h2 _ j).2 rfl
    rw [← hij] at h4
    exact hi _ (h1 _ h3.1) (h3.2.symm.trans h4.2)
  refine ⟨η, S', z, hη, hηδ, fun x hx => ⟨(hz x hx).1, hinj x hx, (hz x hx).2.1, ?_⟩⟩
  generalize x.1 = s at hx ⊢
  replace hz (t : ℝ) := hz (s, t) hx
  have hzη (i : Fin n) (t : ℝ) : ‖z i (s, t)‖ ≤ η := (((hz t).2.1 _ i).2 rfl).1
  have hηδ' : η < δ := hηδ.trans_le (min_le_left _ _)
  have hs : S < s := by simpa [foot, h.map_zero] using (hz 0).1 0 (by simpa using hη.le)
  let p (j : Fin n) (t : ℝ) : ℝ × ℝ := foot τ (s, t) (z j (s, t))
  have hft (t : ℝ) (w : ℂ) (hw : ‖w‖ ≤ η) : τ (t + 1, w) = τ (t, w) + (0, 1, 0) := by
    simpa using h.map_add_one (t, w) (hw.trans_lt hηδ')
  have hz1 (i : Fin n) (t : ℝ) : z i (s, t + 1) = z (π i) (s, t) := by
    obtain ⟨h1, h2⟩ := ((hz (t + 1)).2.1 _ i).2 rfl
    refine ((hz t).2.1 _ _).1 ⟨h1, ?_⟩
    rw [← hπ _ ((hz t).1 _ h1)]
    simpa [foot, hft t _ h1, add_assoc] using h2
  have hp1 (j : Fin n) (t : ℝ) : p j (t + 1) = p (π j) t + (0, 1) := by
    simp [p, foot, hz1, hft t _ (hzη (π j) t)]
  have hpS (j : Fin n) (t : ℝ) : S < (p j t).1 := (hz t).1 _ (hzη j t)
  have hzc' (j : Fin n) : Continuous fun t => z j (s, t) :=
    (hzc j).comp_continuous (f := fun t : ℝ => (s, t)) (by fun_prop) fun t => hx
  have hpc (j : Fin n) : Continuous (p j) := by
    have h1 : Continuous fun t => τ (t, z j (s, t)) := continuous_iff_continuousAt.2 fun t =>
      (h.contDiffAt (t, z j (s, t)) ((hzη j t).trans_lt hηδ')).continuousAt.comp
        (f := fun t => (t, z j (s, t))) (continuous_id.prodMk (hzc' j)).continuousAt
    exact (continuous_const.add h1.fst).prodMk h1.snd.fst
  have hfc (i : Fin n) {q : ℝ × ℝ → ℝ × ℝ} (hq : Continuous q)
      (hqS : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ univ, S < (q x).1) :
      ContinuousOn (fun x => f i (q x)) (Icc 0 1 ×ˢ univ) :=
    (hf i).continuousOn.comp hq.continuousOn hqS
  have h1 : HasWinding (fun t => ∏ q : Fin n × Fin n with q.1 ≠ q.2,
      (f q.1 (p q.2 t) - f q.2 (p q.2 t))) 1 W := by
    have h2 (j : Fin n) : Continuous fun x : ℝ × ℝ => (1 - x.1) • (s, x.2) + x.1 • p j x.2 := by
      have h2 : Continuous fun x : ℝ × ℝ => p j x.2 := (hpc j).comp continuous_snd
      fun_prop
    have h3 (j : Fin n) (x : ℝ × ℝ) (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ univ) :
        S < ((1 - x.1) • (s, x.2) + x.1 • p j x.2).1 :=
      convex_Ioi S hs (hpS j x.2) (sub_nonneg.2 hx.1.2) hx.1.1 (sub_add_cancel 1 x.1)
    have h4 := HasWinding.prod_pairs π (W := W) (D := fun i j x =>
        f i ((1 - x.1) • (s, x.2) + x.1 • p j x.2) - f j ((1 - x.1) • (s, x.2) + x.1 • p j x.2))
      (fun i j _ => (hfc i (h2 j) (h3 j)).sub (hfc j (h2 j) (h3 j)))
      (fun i j hij e he t => sub_ne_zero.2 fun h => hij (hi _ (h3 j (e, t) ⟨he, mem_univ _⟩) h))
      (fun i j e he t => ?_) ?_
    · simpa using h4
    · have h4 : (1 - e) • (s, t + 1) + e • p j (t + 1) =
          (1 - e) • (s, t) + e • p (π j) t + (0, 1) := by
        rw [hp1]
        ext <;> simp
        ring
      simp only [h4, hπ _ (h3 (π j) (e, t) ⟨he, mem_univ _⟩)]
    · simpa [pairProduct] using hW s hs
  have h2 (i j : Fin n) (hij : i ≠ j) (e : ℝ) (he : e ∈ Icc 0 1) (t : ℝ) :
      (1 - e : ℂ) * (f i (p j t) - f j (p j t)) + e * (G t * (z i (s, t) - z j (s, t))) ≠ 0 := by
    intro h2
    have h3 := (hz t).2.2 i j
    have h4 : z i (s, t) - z j (s, t) = -((1 - e : ℂ) *
        ((G t)⁻¹ * (f i (p j t) - f j (p j t)) - (z i (s, t) - z j (s, t)))) := by
      have := h.ne_zero t
      field_simp
      linear_combination h2
    have h5 := congrArg norm h4
    rw [norm_neg, norm_mul] at h5
    have h6 : ‖(1 - e : ℂ)‖ ≤ 1 := by
      rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [he.1, he.2]
    have h7 := mul_le_mul h6 h3 (norm_nonneg _) zero_le_one
    have h8 := norm_pos_iff.2 (sub_ne_zero.2 ((hinj (s, t) hx).ne hij))
    linarith
  obtain ⟨hG, hG1⟩ := h.continuous_factor hδ
  have h3 := HasWinding.prod_pairs π (W := W) (D := fun i j x => (1 - x.1 : ℂ) *
      (f i (p j x.2) - f j (p j x.2)) + x.1 * (G x.2 * (z i (s, x.2) - z j (s, x.2))))
    (fun i j _ => ?_) h2 (fun i j e he t => ?_) ?_
  · have h4 : (Finset.univ.filter fun q : Fin n × Fin n => q.1 ≠ q.2).card = n * n - n := by
      have h4 : Finset.univ.filter (fun q : Fin n × Fin n => q.1 ≠ q.2) = Finset.univ.offDiag := by
        ext
        simp
      rw [h4, Finset.offDiag_card, Finset.card_fin]
    convert h3.div (HasWinding.prod fun _ : Fin (n * n - n) => hm) using 1
    · funext t
      simp [pairProduct, Finset.prod_mul_distrib, h4, h.ne_zero]
    · simp [Nat.cast_sub (Nat.le_mul_self n)]
      ring
  · have h4 (j : Fin n) : Continuous fun x : ℝ × ℝ => z j (s, x.2) := (hzc' j).comp continuous_snd
    have h5 (i : Fin n) : Continuous fun x : ℝ × ℝ => f i (p j x.2) :=
      ((hf i).continuousOn.comp_continuous (hpc j) (hpS j)).comp continuous_snd
    have h6 : Continuous fun x : ℝ × ℝ => (x.1 : ℂ) := continuous_ofReal.comp continuous_fst
    exact (((continuous_const.sub h6).mul ((h5 i).sub (h5 j))).add
      (h6.mul ((hG.comp continuous_snd).mul ((h4 i).sub (h4 j))))).continuousOn
  · rw [hp1, hπ _ (hpS _ _), hπ _ (hpS _ _), hG1, hz1, hz1]
  · simpa using h1

/-- **The windings of the values round the orbit** after a change of coordinates. -/
theorem IsTransition.exists_hasWinding_prod (h : IsTransition K K' δ c G τ) (hδ : 0 < δ) {m W : ℤ}
    (hm : HasWinding G 1 m) {f : Fin n → ℝ × ℝ → ℂ} {S r : ℝ} (hr : 0 < r)
    (hf : ∀ i, DifferentiableOn ℝ (f i) {x | S < x.1})
    (hf0 : ∀ i, Tendsto (f i) (comap Prod.fst atTop) (𝓝 0))
    (hf' : ∀ i, Tendsto (fderiv ℝ (f i)) (comap Prod.fst atTop) (𝓝 0))
    (hi : ∀ x : ℝ × ℝ, S < x.1 → Injective (f · x)) {π : Equiv.Perm (Fin n)}
    (hπ : ∀ x : ℝ × ℝ, S < x.1 → ∀ i, f i (x + (0, 1)) = f (π i) x)
    (hW : ∀ s, S < s → HasWinding (fun t => ∏ i, f i (s, t)) 1 W) :
    ∃ (η S' : ℝ) (z : Fin n → ℝ × ℝ → ℂ), 0 < η ∧ η < min δ r ∧ ∀ x : ℝ × ℝ, S' < x.1 →
      (∀ w, ‖w‖ ≤ η → S < (foot τ x w).1) ∧ Injective (z · x) ∧
      (∀ w i, ‖w‖ ≤ η ∧ (τ (x.2, w)).2.2 = f i (foot τ x w) ↔ w = z i x) ∧
      HasWinding (fun t => ∏ i, z i (x.1, t)) 1 (W - m * n) := by
  obtain ⟨η, S', z, hη, hηδ, hzc, hz⟩ := h.exists_values hδ hr
    (f := (Fin.cons 0 f : Fin (n + 1) → ℝ × ℝ → ℂ)) (S := S)
    (Fin.cases (differentiableOn_const 0) hf) (Fin.cases tendsto_const_nhds hf0)
    (Fin.cases (by rw [Fin.cons_zero, _root_.fderiv_zero]; exact tendsto_const_nhds) hf')
  have hηδ' : η < δ := hηδ.trans_le (min_le_left _ _)
  have hz0 (x : ℝ × ℝ) (hx : S' < x.1) : z 0 x = 0 :=
    (((hz x hx).2.1 0 0).1 ⟨by simpa using hη.le, by simp [h.map_zero]⟩).symm
  have hz1 (x : ℝ × ℝ) (hx : S' < x.1) (i : Fin n) : ‖z i.succ x‖ ≤ η ∧
      (τ (x.2, z i.succ x)).2.2 = f i (foot τ x (z i.succ x)) := by
    simpa using ((hz x hx).2.1 _ i.succ).2 rfl
  refine ⟨η, S', fun i => z i.succ, hη, hηδ, fun x hx => ⟨(hz x hx).1, fun i j hij => ?_,
    fun w i => by simpa using (hz x hx).2.1 w i.succ, ?_⟩⟩
  · have h1 := (hz1 x hx i).2
    rw [show z i.succ x = z j.succ x from hij, (hz1 x hx j).2] at h1
    exact (hi _ ((hz x hx).1 _ (hz1 x hx j).1) h1).symm
  generalize x.1 = s at hx ⊢
  have hs : S < s := by simpa [foot, h.map_zero] using (hz (s, 0) hx).1 0 (by simpa using hη.le)
  have h1 (t : ℝ) (i : Fin n) : ‖(G t)⁻¹ * f i (s, t + c) - z i.succ (s, t)‖ ≤
      ‖z i.succ (s, t)‖ / 2 := by
    simpa [hz0 (s, t) hx, foot, h.map_zero] using (hz (s, t) hx).2.2 i.succ 0
  have h2 (t : ℝ) (i : Fin n) : z i.succ (s, t) ≠ 0 := fun h2 => by
    have h3 := h1 t i
    rw [h2, norm_zero, zero_div, sub_zero, norm_le_zero_iff, mul_eq_zero, inv_eq_zero] at h3
    exact Finset.prod_ne_zero_iff.1 ((hW s hs).1 (t + c)) i (Finset.mem_univ i)
      (h3.resolve_left (h.ne_zero t))
  have h3 (t : ℝ) (i : Fin n) : z i.succ (s, t + 1) = z (π i).succ (s, t) := by
    obtain ⟨h3, h4⟩ := hz1 (s, t + 1) hx i
    have h5 : τ (t + 1, z i.succ (s, t + 1)) = τ (t, z i.succ (s, t + 1)) + (0, 1, 0) := by
      simpa using h.map_add_one (t, z i.succ (s, t + 1)) (h3.trans_lt hηδ')
    refine ((hz (s, t) hx).2.1 _ (π i).succ).1 ⟨h3, ?_⟩
    rw [Fin.cons_succ, ← hπ _ ((hz (s, t) hx).1 _ h3)]
    simpa [foot, h5, add_assoc] using h4
  obtain ⟨hG, hG1⟩ := h.continuous_factor hδ
  have hfc (i : Fin n) {X : Type} [TopologicalSpace X] {q : X → ℝ} (hq : Continuous q) :
      Continuous fun x => f i (s, q x) :=
    (hf i).continuousOn.comp_continuous (by fun_prop) fun x => hs
  have hπ' (t : ℝ) (i : Fin n) : f i (s, t + 1) = f (π i) (s, t) := by simpa using hπ (s, t) hs i
  have h4 : HasWinding (fun t => ∏ i, f i (s, t + c)) 1 W := by
    refine HasWinding.of_isPreconnected isPreconnected_univ (F := fun x => ∏ i, f i (s, x.2 + x.1))
      (s := 0) (continuous_finsetProd _ fun i _ => hfc i (by fun_prop)).continuousOn
      (fun e _ t => (hW s hs).1 (t + e)) one_pos (fun e _ t => ?_) (mem_univ _) (mem_univ _)
      (by simpa using hW s hs)
    refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_)
      (Equiv.prod_comp π fun i => f i (s, t + e))
    rw [← hπ' (t + e), add_right_comm]
  have h5 : HasWinding (fun t => ∏ i, G t * z (Fin.succ i) (s, t)) 1 W := by
    have h5 := HasWinding.of_isPreconnected isPreconnected_Icc (F := fun x => ∏ i,
      ((1 - x.1 : ℂ) * f i (s, x.2 + c) + x.1 * (G x.2 * z (Fin.succ i) (s, x.2)))) (T := 1)
      (k := W) ?_ (fun e he t => ?_) one_pos (fun e he t => ?_) (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) (by simpa using h4)
    · simpa using h5
    · have h6 (i : Fin n) : Continuous fun x : ℝ × ℝ => z i.succ (s, x.2) :=
        (hzc _).comp_continuous (by fun_prop) fun x => hx
      have h7 (i : Fin n) : Continuous fun x : ℝ × ℝ => f i (s, x.2 + c) := hfc i (by fun_prop)
      have h8 : Continuous fun x : ℝ × ℝ => (x.1 : ℂ) := continuous_ofReal.comp continuous_fst
      exact (continuous_finsetProd _ fun i _ => ((continuous_const.sub h8).mul (h7 i)).add
        (h8.mul ((hG.comp continuous_snd).mul (h6 i)))).continuousOn
    · refine Finset.prod_ne_zero_iff.2 fun i _ h6 => ?_
      have h7 : z i.succ (s, t) =
          -((1 - e : ℂ) * ((G t)⁻¹ * f i (s, t + c) - z i.succ (s, t))) := by
        have := h.ne_zero t
        field_simp
        linear_combination h6
      have h8 := congrArg norm h7
      rw [norm_neg, norm_mul] at h8
      have h9 : ‖(1 - e : ℂ)‖ ≤ 1 := by
        rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [he.1, he.2]
      have h10 := mul_le_mul h9 (h1 t i) (norm_nonneg _) zero_le_one
      linarith [norm_pos_iff.2 (h2 t i)]
    · refine Eq.trans (Finset.prod_congr rfl fun i _ => ?_) (Equiv.prod_comp π fun i =>
        (1 - e : ℂ) * f i (s, t + c) + e * (G t * z i.succ (s, t)))
      rw [← hπ' (t + c), add_right_comm, ← h3, hG1 t]
  convert h5.div (HasWinding.prod fun _ : Fin n => hm) using 1
  · funext t
    simp [Finset.prod_mul_distrib, h.ne_zero]
  · simp [mul_comm]

/-- The values of a curve in another chart are those after the change of coordinates. -/
private theorem exists_equiv_values {M : Type*} {Φ Φ' : ℝ × ℝ × ℂ → ℝ × M} {Z : Set (ℝ × M)}
    {S S₁ S' r η : ℝ} {m : ℕ}
    (hτ : ∀ q : ℝ × ℂ, ‖q.2‖ < δ → ‖(τ q).2.2‖ < 1 / 2 ∧ ∀ s, Φ' (s, q) = Φ (τ q + (s, 0, 0)))
    {f z : Fin n → ℝ × ℝ → ℂ}
    (hf : ∀ x : ℝ × ℝ, S < x.1 → {z | ‖z‖ < 1 / 2 ∧ Φ (x.1, x.2, z) ∈ Z} = range (f · x))
    (hη : 0 < η) (hηδ : η < min δ r) (hz : ∀ x : ℝ × ℝ, S₁ < x.1 →
      (∀ w, ‖w‖ ≤ η → S < (foot τ x w).1) ∧ Injective (z · x) ∧
        ∀ w i, ‖w‖ ≤ η ∧ (τ (x.2, w)).2.2 = f i (foot τ x w) ↔ w = z i x)
    {w : ℝ × ℝ → Fin m → ℂ} (hw : Tendsto w (comap Prod.fst atTop) (𝓝 0))
    (hwZ : ∀ x : ℝ × ℝ, S' < x.1 → Injective (w x) ∧
      {z | ‖z‖ < r ∧ Φ' (x.1, x.2, z) ∈ Z} = range (w x)) :
    ∀ᶠ s in atTop, ∀ t, ∃ e : Fin m ≃ Fin n, ∀ j, z (e j) (s, t) = w (s, t) j := by
  obtain ⟨S₂, hS₂⟩ := eventually_comap_fst.1 (hw.norm.eventually_le_const (by simpa using hη))
  filter_upwards [eventually_gt_atTop S₁, eventually_gt_atTop S', eventually_gt_atTop S₂] with s hs
    hs' hs₂ t
  obtain ⟨h1, h2, h3⟩ := hz (s, t) hs
  have h4 (u : ℂ) (hu : ‖u‖ ≤ η) : u ∈ range (w (s, t)) ↔ u ∈ range (z · (s, t)) := by
    obtain ⟨h4, h5⟩ := hτ (t, u) (hu.trans_lt (hηδ.trans_le (min_le_left _ _)))
    have h6 : τ (t, u) + (s, 0, 0) =
        ((foot τ (s, t) u).1, (foot τ (s, t) u).2, (τ (t, u)).2.2) := by
      ext <;> simp [foot, add_comm]
    rw [← (hwZ (s, t) hs').2, mem_ofPred_eq,
      and_iff_right (hu.trans_lt (hηδ.trans_le (min_le_right _ _))), h5 s, h6]
    refine (and_iff_right h4).symm.trans ((Set.ext_iff.1 (hf _ (h1 u hu)) _).trans
      (exists_congr fun i => ?_))
    rw [eq_comm, @eq_comm _ (z i (s, t)), ← h3, and_iff_right hu]
  have h5 : range (w (s, t)) = range (z · (s, t)) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨j, rfl⟩
      exact (h4 _ ((norm_le_pi_norm _ j).trans (hS₂ (s, t) hs₂))).1 (mem_range_self j)
    · rintro _ ⟨i, rfl⟩
      exact (h4 _ ((h3 _ i).2 rfl).1).2 (mem_range_self i)
  exact ⟨(Equiv.ofInjective _ (hwZ (s, t) hs').1).trans
    ((Equiv.setCongr h5).trans (Equiv.ofInjective _ h2).symm), fun j =>
      Equiv.apply_ofInjective_symm h2 _⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {σ : ℤˣ} {C : Set M} {Φ Φ' : ℝ × ℝ × ℂ → ℝ × M} {θ θ' : ℝ}
  (hΦ : IsFibredChart α X σ C K Φ) (hθ : HasRotation K θ) (hΦ' : IsFibredChart α X σ C K' Φ')
  (hθ' : HasRotation K' θ') {Z : Set (ℝ × M)} {S S' r : ℝ} {m : ℕ} {W : ℤ}
  {y : ℝ × ℝ → Fin n → ℂ} {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ} (hy : IsSheeted K S y y')
  (hyZ : ∀ x : ℝ × ℝ, S < x.1 → Injective (y x) ∧
    {z | ‖z‖ < 1 / 2 ∧ Φ (x.1, x.2, z) ∈ Z} = range (y x))
include hΦ hθ hΦ' hθ' hy hyZ

/-- The values of a curve as functions, and the change of coordinates. -/
private theorem exists_functions : ∃ (δ c : ℝ) (G : ℝ → ℂ) (τ : ℝ × ℂ → ℝ × ℝ × ℂ) (k : ℤ)
    (f : Fin n → ℝ × ℝ → ℂ) (π : Equiv.Perm (Fin n)), 0 < δ ∧ IsTransition K K' δ c G τ ∧
      (∀ q : ℝ × ℂ, ‖q.2‖ < δ → ‖(τ q).2.2‖ < 1 / 2 ∧ ∀ s, Φ' (s, q) = Φ (τ q + (s, 0, 0))) ∧
      HasWinding G 1 k ∧ θ = θ' + k ∧ (∀ i, DifferentiableOn ℝ (f i) {x | S < x.1}) ∧
      (∀ i, Tendsto (f i) (comap Prod.fst atTop) (𝓝 0)) ∧
      (∀ i, Tendsto (fderiv ℝ (f i)) (comap Prod.fst atTop) (𝓝 0)) ∧
      ∀ x : ℝ × ℝ, S < x.1 → Injective (f · x) ∧
        (∃ σ : Equiv.Perm (Fin n), ∀ i, f i x = y x (σ i)) ∧
        {z | ‖z‖ < 1 / 2 ∧ Φ (x.1, x.2, z) ∈ Z} = range (f · x) ∧
        ∀ i, f i (x + (0, 1)) = f (π i) x := by
  obtain ⟨f, π, hf, hyf⟩ := hy.exists_sheets_perm le_rfl fun x hx => (hyZ x hx).1
  have hf0 (i : Fin n) := hy.tendsto_sheet hΦ.toIsFibredTube le_rfl hf
    (fun x hx => ⟨(hyZ x hx).1, (hyf x hx).1⟩) i
  obtain ⟨δ, c, G, τ, hδ, hτ, hτΦ⟩ := hΦ.exists_isTransition hΦ'
  obtain ⟨hG, hG1⟩ := hτ.continuous_factor hδ
  obtain ⟨k, hk⟩ := Ends.exists_hasWinding hG hτ.ne_zero (by simpa using hG1 0)
  refine ⟨δ, c, G, τ, k, f, π, hδ, hτ, hτΦ, hk, hτ.eq_add_of_hasWinding hδ hΦ.toIsTubeStructure
    hΦ'.toIsTubeStructure hθ hθ' fun j => by simpa using hk.comp_add_const hG1 j 0,
    fun i => (hf i).differentiableOn (by simp), fun i => (hf0 i).1, fun i => (hf0 i).2,
    fun x hx => ?_⟩
  obtain ⟨⟨σ, hσ⟩, h1⟩ := hyf x hx
  have h2 : (f · x) = fun i => y x (σ i) := funext fun i => (hσ i).1.symm
  refine ⟨h2 ▸ (hyZ x hx).1.comp σ.injective, ⟨σ, fun i => (hσ i).1.symm⟩, ?_,
    fun i => by simpa using h1 1 i⟩
  rw [h2]
  exact (hyZ x hx).2.trans (σ.surjective.range_comp _).symm

variable (hr : 0 < r) {w : ℝ × ℝ → Fin m → ℂ} (hw : Tendsto w (comap Prod.fst atTop) (𝓝 0))
  (hwZ : ∀ x : ℝ × ℝ, S' < x.1 → Injective (w x) ∧
    {z | ‖z‖ < r ∧ Φ' (x.1, x.2, z) ∈ Z} = range (w x))
include hr hw hwZ

/-- **The windings of an end in two charts** about the same closed orbit. -/
theorem IsFibredChart.exists_hasWinding
    (hW : ∀ s, S < s → HasWinding (fun t => pairProduct (y (s, t))) 1 W) :
    m = n ∧ ∃ d : ℤ, θ' = θ + d ∧ ∀ᶠ s in atTop,
      HasWinding (fun t => pairProduct (w (s, t))) 1 (W + d * (n * (n - 1))) := by
  obtain ⟨δ, c, G, τ, k, f, π, hδ, hτ, hτΦ, hk, hkθ, hf, hf0, hf', hfy⟩ :=
    exists_functions hΦ hθ hΦ' hθ' hy hyZ
  obtain ⟨η, S₁, z, hη, hηδ, hz⟩ := hτ.exists_hasWinding hδ hk hr hf hf0 hf'
    (fun x hx => (hfy x hx).1) (fun x hx => (hfy x hx).2.2.2) fun s hs => by
      refine (congrArg (HasWinding · 1 W) (funext fun t => ?_)).mp (hW s hs)
      obtain ⟨-, ⟨σ, hσ⟩, -⟩ := hfy (s, t) hs
      rw [funext hσ, pairProduct_comp σ]
  have h1 := exists_equiv_values hτΦ (fun x hx => (hfy x hx).2.2.1) hη hηδ
    (fun x hx => ⟨(hz x hx).1, (hz x hx).2.1, (hz x hx).2.2.1⟩) hw hwZ
  obtain ⟨s, h2⟩ := h1.exists
  obtain ⟨e, -⟩ := h2 0
  refine ⟨by simpa using Fintype.card_congr e, -k, by rw [hkθ]; push_cast; ring, ?_⟩
  filter_upwards [h1, eventually_gt_atTop S₁] with s h1 hs
  refine (congrArg₂ (HasWinding · 1 ·) (funext fun t => ?_) (by ring)).mp (hz (s, 0) hs).2.2.2
  obtain ⟨e, he⟩ := h1 t
  rw [← pairProduct_comp e]
  exact congrArg pairProduct (funext he)

/-- **The windings of an end round the orbit** in two charts. -/
theorem IsFibredChart.exists_hasWinding_prod
    (hW : ∀ s, S < s → HasWinding (fun t => ∏ i, y (s, t) i) 1 W) :
    m = n ∧ ∃ d : ℤ, θ' = θ + d ∧ ∀ᶠ s in atTop,
      HasWinding (fun t => ∏ i, w (s, t) i) 1 (W + d * n) := by
  obtain ⟨δ, c, G, τ, k, f, π, hδ, hτ, hτΦ, hk, hkθ, hf, hf0, hf', hfy⟩ :=
    exists_functions hΦ hθ hΦ' hθ' hy hyZ
  obtain ⟨η, S₁, z, hη, hηδ, hz⟩ := hτ.exists_hasWinding_prod hδ hk hr hf hf0 hf'
    (fun x hx => (hfy x hx).1) (fun x hx => (hfy x hx).2.2.2) fun s hs => by
      refine (congrArg (HasWinding · 1 W) (funext fun t => ?_)).mp (hW s hs)
      obtain ⟨-, ⟨σ, hσ⟩, -⟩ := hfy (s, t) hs
      simp only [hσ]
      exact (Equiv.prod_comp σ _).symm
  have h1 := exists_equiv_values hτΦ (fun x hx => (hfy x hx).2.2.1) hη hηδ
    (fun x hx => ⟨(hz x hx).1, (hz x hx).2.1, (hz x hx).2.2.1⟩) hw hwZ
  obtain ⟨s, h2⟩ := h1.exists
  obtain ⟨e, -⟩ := h2 0
  refine ⟨by simpa using Fintype.card_congr e, -k, by rw [hkθ]; push_cast; ring, ?_⟩
  filter_upwards [h1, eventually_gt_atTop S₁] with s h1 hs
  refine (congrArg₂ (HasWinding · 1 ·) (funext fun t => ?_) (by ring)).mp (hz (s, 0) hs).2.2.2
  obtain ⟨e, he⟩ := h1 t
  rw [← Equiv.prod_comp e]
  exact Finset.prod_congr rfl fun j _ => he j

end EmbeddedContact.Ends
