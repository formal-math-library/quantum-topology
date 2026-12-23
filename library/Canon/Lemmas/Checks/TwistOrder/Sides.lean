/-
A curve of a square-root double does not separate it when both its sides reach the fold.
-/
import Canon.Lemmas.Manifold.SquareRootDouble.Basic
import Mathlib.Topology.Connected.Clopen

/-!
# Curves on one sheet of a double

Let `C` be a closed set in the upper sheet of the double of the region `0 ≤ f`.  A path from a point
of the region to a point with `f < 0` which misses `C` joins the two lifts of its first point in the
double without the lift of `C`, since it can be followed up to the fold and back on the other sheet.

## Main results

* `Checks.TwistOrder.isPreconnected_diff_of_mem_nhds`: a criterion for a set not to separate.
* `Checks.TwistOrder.exists_isPreconnected_lift`: the two lifts of a point.
-/

open scoped Manifold ContDiff Topology
open Manifold Set Function

noncomputable section

namespace Checks.TwistOrder

/-- A closed set `C` does not separate a preconnected set `S` if `C` and a preconnected set in `S`
without points of `C` together form a neighbourhood of `C`. -/
theorem isPreconnected_diff_of_mem_nhds {X : Type*} [TopologicalSpace X] {S C N : Set X}
    (hS : IsPreconnected S) (hC : IsClosed C) (hN : IsPreconnected N) (hNS : N ⊆ S \ C)
    (h : ∀ x ∈ C, C ∪ N ∈ 𝓝 x) : IsPreconnected (S \ C) := by
  refine isPreconnected_iff_subset_of_disjoint.2 fun u v hu hv huv hd => ?_
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → S \ C ⊆ u ∪ v → S \ C ∩ (u ∩ v) = ∅ → N ⊆ u →
      S \ C ⊆ u ∨ S \ C ⊆ v := by
    intro u v hu hv huv hd hNu
    have hU : IsOpen (C ∪ u) := isOpen_iff_mem_nhds.2 fun x hx => by
      by_cases hxC : x ∈ C
      · exact Filter.mem_of_superset (h x hxC) (union_subset_union_right C hNu)
      · exact Filter.mem_of_superset (hu.mem_nhds (hx.resolve_left hxC)) subset_union_right
    have hV : IsOpen (v \ C) := hv.sdiff hC
    have hcov : S ⊆ (C ∪ u) ∪ v \ C := fun x hx => by
      by_cases hxC : x ∈ C
      · exact .inl (.inl hxC)
      · exact (huv ⟨hx, hxC⟩).imp .inr fun hxv => ⟨hxv, hxC⟩
    have hdis : S ∩ ((C ∪ u) ∩ (v \ C)) = ∅ := eq_empty_iff_forall_notMem.2 fun x hx => by
      have : x ∈ S \ C ∩ (u ∩ v) :=
        ⟨⟨hx.1, hx.2.2.2⟩, hx.2.1.resolve_left hx.2.2.2, hx.2.2.1⟩
      rwa [hd] at this
    exact (isPreconnected_iff_subset_of_disjoint.1 hS _ _ hU hV hcov hdis).imp
      (fun hSu x hx => (hSu hx.1).resolve_left hx.2) fun hSv x hx => (hSv hx.1).1
  rcases isPreconnected_iff_subset_of_disjoint.1 hN u v hu hv (hNS.trans huv)
    (subset_empty_iff.1 (hd ▸ inter_subset_inter_left _ hNS)) with hNu | hNv
  · exact key u v hu hv huv hd hNu
  · exact (key v u hv hu (union_comm u v ▸ huv) (inter_comm u v ▸ hd) hNv).symm

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {f : M → ℝ} (h : RegularZero n f)
include h

/-- **The two lifts of a point.**  A curve from `c 0` to a point with `f < 0` joins the two lifts of
`c 0` to the double; the points over the curve are the only ones used. -/
theorem exists_isPreconnected_lift {c : ℝ → M} (hc : Continuous c) (h0 : 0 ≤ f (c 0))
    (h1 : f (c 1) < 0) :
    ∃ N : Set h.Double, IsPreconnected N ∧ (∀ y ∈ N, h.proj y ∈ c '' Icc 0 1) ∧
      ∀ y, h.proj y = c 0 → y ∈ N := by
  have hfc : Continuous fun t => f (c t) := h.contMDiff.continuous.comp hc
  -- the first zero
  obtain ⟨τ, ⟨hτ, hτ0⟩, hmin⟩ : ∃ τ, IsLeast (Icc 0 1 ∩ {t | f (c t) ≤ 0}) τ :=
    (isCompact_Icc.inter_right (isClosed_le hfc continuous_const)).exists_isLeast
      ⟨1, ⟨zero_le_one, le_rfl⟩, h1.le⟩
  have hpos : ∀ t ∈ Ico 0 τ, 0 < f (c t) := fun t ht => not_le.1 fun h =>
    not_le.2 ht.2 (hmin ⟨⟨ht.1, ht.2.le.trans hτ.2⟩, h⟩)
  have hτz : f (c τ) = 0 := by
    refine le_antisymm hτ0 ?_
    rcases hτ.1.eq_or_lt with h | hlt
    · exact h ▸ h0
    · have hmem : τ ∈ closure (Ico 0 τ) := by
        rw [closure_Ico hlt.ne]
        exact right_mem_Icc.2 hlt.le
      exact closure_minimal (fun t ht => (hpos t ht).le) (isClosed_le continuous_const hfc) hmem
  have hnn : ∀ t ∈ Icc 0 τ, 0 ≤ f (c t) := fun t ht =>
    ht.2.eq_or_lt.elim (fun h => h ▸ hτz.ge) fun h => (hpos t ⟨ht.1, h⟩).le
  refine ⟨{y | h.proj y ∈ c '' Icc 0 τ}, ?_, fun y hy => image_mono (Icc_subset_Icc_right hτ.2) hy,
    fun y hy => ⟨0, ⟨le_rfl, hτ.1⟩, hy.symm⟩⟩
  have hsq : Continuous fun t => √(f (c t)) := hfc.sqrt
  have hun := (isPreconnected_Icc.image _ (hc.prodMk hsq).continuousOn).union
    (s := (fun t => (c t, √(f (c t)))) '' Icc 0 τ) (t := (fun t => (c t, -√(f (c t)))) '' Icc 0 τ)
    (c τ, 0) ⟨τ, right_mem_Icc.2 hτ.1, by simp [hτz]⟩ ⟨τ, right_mem_Icc.2 hτ.1, by simp [hτz]⟩
    (isPreconnected_Icc.image _ (hc.prodMk hsq.neg).continuousOn)
  refine h.isClosedEmbedding_incl.isInducing.isPreconnected_image.1 ?_
  convert hun using 1
  ext ⟨p, t⟩
  constructor
  · rintro ⟨y, ⟨s, hs, hy⟩, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    have ht := h.height_sq y
    rw [← hy] at ht
    rcases (sq_eq_sq_iff_eq_or_eq_neg.1 (ht.trans (Real.sq_sqrt (hnn s hs)).symm)) with ht | ht
    · exact .inl ⟨s, hs, Prod.ext hy ht.symm⟩
    · exact .inr ⟨s, hs, Prod.ext hy ht.symm⟩
  · rintro (⟨s, hs, he⟩ | ⟨s, hs, he⟩) <;> obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    · exact ⟨h.point (c s) _ (Real.sq_sqrt (hnn s hs)), ⟨s, hs, rfl⟩, rfl⟩
    · exact ⟨h.point (c s) _ ((neg_sq _).trans (Real.sq_sqrt (hnn s hs))), ⟨s, hs, rfl⟩, rfl⟩

/-- The points of one height over a preconnected set. -/
theorem isPreconnected_setOf_height_eq {A : Set M} (hA : IsPreconnected A) {t : ℝ}
    (ht : ∀ p ∈ A, t ^ 2 = f p) : IsPreconnected {y | h.proj y ∈ A ∧ h.height y = t} := by
  refine h.isClosedEmbedding_incl.isInducing.isPreconnected_image.1 ?_
  convert hA.image (fun p => (p, t)) (continuous_id.prodMk continuous_const).continuousOn using 1
  ext ⟨p, s⟩
  constructor
  · rintro ⟨y, ⟨hy, rfl⟩, he⟩
    exact ⟨h.proj y, hy, he⟩
  · rintro ⟨q, hq, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
    exact ⟨h.point q t (ht q hq), ⟨hq, rfl⟩, rfl⟩

/-- **A curve that does not separate the double.**  Let `e` be a band about the closed set `C`, with
`f = 1` on its middle part, from which points with `f < 0` are reached in the band on both sides of
`C`.  Then the lift of `C` to the upper sheet does not separate its component of the double. -/
theorem isPreconnected_connectedComponent_diff {e : ℝ × ℝ → M} (he : Continuous e)
    (heo : IsOpenMap e) {C : Set M} (hC : IsClosed C) (hCe : ∀ q, e q ∈ C ↔ q.2 = 0)
    (hCs : C ⊆ range e) (hf : ∀ q : ℝ × ℝ, q.2 ∈ Icc (-1 : ℝ) 1 → f (e q) = 1) {q₁ q₂ : ℝ × ℝ}
    (h₁ : 0 < q₁.2) (h₂ : q₂.2 < 0) (hf₁ : f (e q₁) < 0) (hf₂ : f (e q₂) < 0) {y₀ : h.Double}
    (hy₀ : h.proj y₀ ∈ C ∧ h.height y₀ = 1) :
    IsPreconnected (connectedComponent y₀ \ {y | h.proj y ∈ C ∧ h.height y = 1}) := by
  have hsl : ∀ {a b : ℝ}, Ioo a b ⊆ Ioo (-1 : ℝ) 1 → ∀ t : ℝ, t ^ 2 = 1 →
      IsPreconnected {y | h.proj y ∈ e '' (univ ×ˢ Ioo a b) ∧ h.height y = t} := by
    intro a b hab t ht
    refine isPreconnected_setOf_height_eq h
      ((isPreconnected_univ.prod isPreconnected_Ioo).image _ he.continuousOn) ?_
    rintro _ ⟨q, hq, rfl⟩
    rw [ht, hf q (Ioo_subset_Icc_self (hab hq.2))]
  have hleg : ∀ {q : ℝ × ℝ} {s : ℝ}, f (e q) < 0 → s ∈ Ioo (-1 : ℝ) 1 → 0 < s * q.2 →
      ∃ N : Set h.Double, IsPreconnected N ∧ (∀ y ∈ N, h.proj y ∉ C) ∧
        ∀ y, h.proj y = e (q.1, s) → y ∈ N := by
    intro q s hq hs hsq
    obtain ⟨N, hN, hNc, hN0⟩ := exists_isPreconnected_lift h
      (c := fun t => e (q.1, (1 - t) * s + t * q.2)) (he.comp (by fun_prop))
      (by simpa using (hf (q.1, s) (Ioo_subset_Icc_self hs)).symm ▸ zero_le_one) (by simpa using hq)
    refine ⟨N, hN, fun y hy hyC => ?_, fun y hy => hN0 y (by simpa using hy)⟩
    obtain ⟨t, ht, hty⟩ := hNc y hy
    have h0 : (1 - t) * s + t * q.2 = 0 := (hCe _).1 (hty ▸ hyC)
    rcases ht.1.eq_or_lt with rfl | ht0
    · rw [sub_zero, one_mul, zero_mul, add_zero] at h0
      exact hsq.ne' (by rw [h0, zero_mul])
    · refine (add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 ht.2) (sq_nonneg s))
        (mul_pos ht0 hsq)).ne' ?_
      linear_combination s * h0
  have hp : Continuous h.proj := continuous_fst.comp h.isClosedEmbedding_incl.continuous
  have ht : Continuous h.height := continuous_snd.comp h.isClosedEmbedding_incl.continuous
  -- the sheet of `C`, its two sides, the other sheet, and the ways round the fold
  set T : ℝ → ℝ → ℝ → Set h.Double := fun a b t =>
    {y | h.proj y ∈ e '' (univ ×ˢ Ioo a b) ∧ h.height y = t}
  have hT : ∀ {q : ℝ × ℝ} {y : h.Double} {a b t : ℝ}, h.proj y = e q → h.height y = t →
      q.2 ∈ Ioo a b → y ∈ T a b t := fun hy ht hq => ⟨hy ▸ mem_image_of_mem e ⟨mem_univ _, hq⟩, ht⟩
  obtain ⟨L₁, hL₁, hLC₁, hL01⟩ := hleg (q := q₁) (s := 1 / 2) hf₁ (by norm_num) (by positivity)
  obtain ⟨L₂, hL₂, hLC₂, hL02⟩ := hleg (q := q₂) (s := -(1 / 2)) hf₂ (by norm_num) (by linarith)
  have hpt : ∀ {q : ℝ × ℝ}, q.2 ∈ Ioo (-1 : ℝ) 1 → ∀ t : ℝ, t ^ 2 = 1 →
      ∃ y, h.proj y = e q ∧ h.height y = t := fun {q} hq t ht =>
    ⟨h.point (e q) t (by rw [ht, hf q (Ioo_subset_Icc_self hq)]), rfl, rfl⟩
  obtain ⟨y₁, hy₁, hy₁'⟩ := hpt (q := (q₁.1, 1 / 2)) (by norm_num) 1 (one_pow 2)
  obtain ⟨z₁, hz₁, hz₁'⟩ := hpt (q := (q₁.1, 1 / 2)) (by norm_num) (-1) (by norm_num)
  obtain ⟨y₂, hy₂, hy₂'⟩ := hpt (q := (q₂.1, -(1 / 2))) (by norm_num) 1 (one_pow 2)
  obtain ⟨z₂, hz₂, hz₂'⟩ := hpt (q := (q₂.1, -(1 / 2))) (by norm_num) (-1) (by norm_num)
  have hy₁T : y₁ ∈ T 0 1 1 := hT hy₁ hy₁' (by norm_num)
  have hN : IsPreconnected ((((T 0 1 1 ∪ L₁) ∪ T (-1) 1 (-1)) ∪ L₂) ∪ T (-1) 0 1) :=
    .union y₂ (.inr (hL02 y₂ hy₂)) (hT hy₂ hy₂' (by norm_num))
      (.union z₂ (.inr (hT hz₂ hz₂' (by norm_num))) (hL02 z₂ hz₂)
        (.union z₁ (.inr (hL01 z₁ hz₁)) (hT hz₁ hz₁' (by norm_num))
          (.union y₁ hy₁T (hL01 y₁ hy₁)
            (hsl (Ioo_subset_Ioo_left (by norm_num)) 1 (one_pow 2)) hL₁)
          (hsl subset_rfl (-1) (by norm_num))) hL₂)
      (hsl (Ioo_subset_Ioo_right zero_le_one) 1 (one_pow 2))
  have hU : ∀ y, h.proj y ∈ C → h.height y = 1 → y ∈ T (-1) 1 1 := fun y hy ht => by
    obtain ⟨q, hq⟩ := hCs hy
    exact hT hq.symm ht (by rw [(hCe q).1 (hq ▸ hy)]; norm_num)
  refine isPreconnected_diff_of_mem_nhds isPreconnected_connectedComponent
    ((hC.preimage hp).inter (isClosed_eq ht continuous_const)) hN
    (fun y hy => ⟨?_, fun hyC => ?_⟩) fun y hy => ?_
  · exact (IsPreconnected.union y₁ (hT hy₁ hy₁' (by norm_num) : y₁ ∈ T (-1) 1 1)
      (.inl (.inl (.inl (.inl hy₁T)))) (hsl subset_rfl 1 (one_pow 2)) hN).subset_connectedComponent
      (.inl (hU y₀ hy₀.1 hy₀.2)) (.inr hy)
  · have hne : ∀ {a b : ℝ}, (0 : ℝ) ∉ Ioo a b → h.proj y ∉ e '' (univ ×ˢ Ioo a b) := by
      rintro a b hab ⟨q, hq, hqy⟩
      exact hab ((hCe q).1 (hqy ▸ hyC.1) ▸ hq.2)
    rcases hy with (((hy | hy) | hy) | hy) | hy
    · exact hne (by norm_num) hy.1
    · exact hLC₁ y hy hyC.1
    · exact absurd (hy.2.symm.trans hyC.2) (by norm_num)
    · exact hLC₂ y hy hyC.1
    · exact hne (by norm_num) hy.1
  · have hW : IsOpen (h.proj ⁻¹' (e '' (univ ×ˢ Ioo (-1) 1)) ∩ {y | 0 < h.height y}) :=
      ((heo _ (isOpen_univ.prod isOpen_Ioo)).preimage hp).inter (isOpen_lt continuous_const ht)
    refine Filter.mem_of_superset (hW.mem_nhds ⟨(hU y hy.1 hy.2).1, ?_⟩) ?_
    · exact lt_of_lt_of_eq one_pos hy.2.symm
    rintro z ⟨⟨q, hq, hz⟩, hz0⟩
    have hz1 : h.height z = 1 := by
      have := h.height_sq z
      rw [← hz, hf q (Ioo_subset_Icc_self hq.2)] at this
      exact (sq_eq_one_iff.1 this).resolve_right fun h => by linarith [hz0.out]
    rcases lt_trichotomy q.2 0 with h0 | h0 | h0
    · exact .inr (.inr (hT hz.symm hz1 ⟨hq.2.1, h0⟩))
    · exact .inl ⟨hz ▸ (hCe q).2 h0, hz1⟩
    · exact .inr (.inl (.inl (.inl (.inl (hT hz.symm hz1 ⟨h0, hq.2.2⟩)))))

end Checks.TwistOrder
