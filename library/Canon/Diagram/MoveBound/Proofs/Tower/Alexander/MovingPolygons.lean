/-
Moving graphs with two edges at every vertex are moving polygons.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Plane.Polygon
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.CyclicOrder
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# Moving polygons

A finite graph with two edges at every vertex falls into cycles.  If its vertices move in the plane
so that its edges stay straight and meet only at common ends, then its cycles are simple polygons
moving with them, disjoint from each other.

## Main results

* `LowDimensionalTopology.Tower.exists_cyclePartition`: the cycles of a graph with two edges at every vertex.
* `LowDimensionalTopology.Tower.exists_movingPolygons`: the moving polygons.

This file contains auxiliary lemmas only.
-/

open Set Canon.TriangleSurface

noncomputable section

namespace LowDimensionalTopology.Tower

variable {α : Type*} [DecidableEq α] {Z : Finset (Finset α)}

open Fin.NatCast in
/-- The edges joined to one vertex, in a graph with two edges at every vertex, form one cycle and
leave such a graph behind. -/
theorem exists_cycle_of_mem (h2 : ∀ e ∈ Z, e.card = 2)
    (hdeg : ∀ v ∈ vertices Z, (Z.filter (v ∈ ·)).card = 2) (hne : Z.Nonempty) :
    ∃ K : Finset (Finset α), K ⊆ Z ∧ K.Nonempty ∧
      (∀ v ∈ vertices (Z \ K), ((Z \ K).filter (v ∈ ·)).card = 2) ∧
      (∀ v ∈ vertices (Z \ K), v ∉ vertices K) ∧
      ∃ (m : ℕ) (u : ℕ → α), 3 ≤ m ∧ K.card = m ∧ (∀ j, u (j + m) = u j) ∧
        InjOn u (Iio m) ∧ InjOn (fun j => ({u j, u (j + 1)} : Finset α)) (Iio m) ∧
        (∀ j, {u j, u (j + 1)} ∈ K) ∧
        ∀ e ∈ K, ∃ j < m, e = {u j, u (j + 1)} := by
  classical
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨v₀, hv₀⟩ := Finset.card_pos.1 (by rw [h2 e₀ he₀]; exact two_pos : 0 < e₀.card)
  set K := Z.filter fun e => ∃ a ∈ e, Relation.ReflTransGen (EdgeLinked Z) v₀ a
  have hKZ : K ⊆ Z := Finset.filter_subset _ _
  have hvK : ∀ w ∈ vertices K, Relation.ReflTransGen (EdgeLinked Z) v₀ w := fun w hw => by
    obtain ⟨e, he, hwe⟩ := mem_vertices.1 hw
    obtain ⟨he, a, hae, ha⟩ := Finset.mem_filter.1 he
    exact ha.tail ⟨e, he, hae, hwe⟩
  have hfilter : ∀ w, Relation.ReflTransGen (EdgeLinked Z) v₀ w →
      K.filter (w ∈ ·) = Z.filter (w ∈ ·) := fun w hw => by
    ext e
    simp only [K, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, w, h.2, hw⟩, h.2⟩⟩
  have hout : ∀ v ∈ vertices (Z \ K), v ∉ vertices K := fun v hv hvK' => by
    obtain ⟨e, he, hve⟩ := mem_vertices.1 hv
    obtain ⟨heZ, heK⟩ := Finset.mem_sdiff.1 he
    exact heK (Finset.mem_filter.2 ⟨heZ, v, hve, hvK v hvK'⟩)
  have hrest : ∀ v ∈ vertices (Z \ K), (Z \ K).filter (v ∈ ·) = Z.filter (v ∈ ·) := fun v hv => by
    ext e
    simp only [Finset.mem_filter, Finset.mem_sdiff]
    exact ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, fun hK => hout v hv (mem_vertices.2 ⟨e, hK, h.2⟩)⟩, h.2⟩⟩
  have hKdeg : ∀ v ∈ vertices K, (K.filter (v ∈ ·)).card = 2 := fun v hv => by
    rw [hfilter v (hvK v hv)]
    obtain ⟨e, he, hve⟩ := mem_vertices.1 hv
    exact hdeg v (mem_vertices.2 ⟨e, hKZ he, hve⟩)
  have hreach : ∀ w, Relation.ReflTransGen (EdgeLinked Z) v₀ w →
      Relation.ReflTransGen (EdgeLinked K) v₀ w := fun w hw => by
    induction hw with
    | refl => exact .refl
    | @tail a b ha hab ih =>
      obtain ⟨e, he, hae, hbe⟩ := hab
      exact ih.tail ⟨e, Finset.mem_filter.2 ⟨he, a, hae, ha⟩, hae, hbe⟩
  have he₀K : e₀ ∈ K := Finset.mem_filter.2 ⟨he₀, v₀, hv₀, .refl⟩
  obtain ⟨n, hn, hn0, c, hc, hce, -⟩ := exists_cyclic_order ⟨e₀, he₀K⟩
    (fun e he => h2 e (hKZ he)) hKdeg
    fun v hv w hw => (reflTransGen_edgeLinked_symm (hreach v (hvK v hv))).trans
      (hreach w (hvK w hw))
  have hu : ∀ j : ℕ, ((j + 1 : ℕ) : Fin n) = (j : Fin n) + 1 := fun j => Nat.cast_succ j
  have hinj : Function.Injective fun i : Fin n => ({c i, c (i + 1)} : Finset α) := fun i i' h => by
    replace h : ({c i, c (i + 1)} : Finset α) = {c i', c (i' + 1)} := h
    have h₁ : c i ∈ ({c i', c (i' + 1)} : Finset α) := h ▸ Finset.mem_insert_self _ _
    have h₂ : c (i + 1) ∈ ({c i', c (i' + 1)} : Finset α) := h ▸ by simp
    simp only [Finset.mem_insert, Finset.mem_singleton, hc.eq_iff] at h₁ h₂
    rcases h₁ with h₁ | h₁
    · exact h₁
    rcases h₂ with h₂ | h₂
    · exfalso
      rw [h₁, add_assoc, add_eq_left] at h₂
      have h₃ := congrArg Fin.val h₂
      rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < n by omega),
        Nat.mod_eq_of_lt (show 1 + 1 < n by omega)] at h₃
      simp at h₃
    · exact add_right_cancel h₂
  refine ⟨K, hKZ, ⟨e₀, he₀K⟩, fun v hv => ?_, hout, n, fun j => c (j : Fin n), hn, ?_, fun j => ?_,
    fun a ha b hb h => ?_, fun a ha b hb h => ?_, fun j => ?_, fun e he => ?_⟩
  · rw [hrest v hv]
    obtain ⟨e, he, hve⟩ := mem_vertices.1 hv
    exact hdeg v (mem_vertices.2 ⟨e, (Finset.mem_sdiff.1 he).1, hve⟩)
  · have : K = Finset.univ.image fun i : Fin n => ({c i, c (i + 1)} : Finset α) := by
      ext e
      simp only [hce, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]
    rw [this, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · simp
  · simpa [Fin.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using
      congrArg Fin.val (hc h)
  · simp only [hu] at h
    simpa [Fin.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using
      congrArg Fin.val (hinj h)
  · exact (hce _).2 ⟨(j : Fin n), by simp only [hu]⟩
  · obtain ⟨i, rfl⟩ := (hce e).1 he
    exact ⟨i, i.2, by simp only [hu, Fin.cast_val_eq_self]⟩

/-- **The cycles.**  A graph with two edges at every vertex is split into cycles without common
vertices. -/
theorem exists_cyclePartition (h2 : ∀ e ∈ Z, e.card = 2)
    (hdeg : ∀ v ∈ vertices Z, (Z.filter (v ∈ ·)).card = 2) :
    ∃ (n : ℕ) (m : Fin n → ℕ) (u : Fin n → ℕ → α),
      (∀ i, 3 ≤ m i) ∧ ∑ i, m i = Z.card ∧ (∀ i j, u i (j + m i) = u i j) ∧
      (∀ i, InjOn (u i) (Iio (m i))) ∧
      (∀ i, InjOn (fun j => ({u i j, u i (j + 1)} : Finset α)) (Iio (m i))) ∧
      (∀ i j, {u i j, u i (j + 1)} ∈ Z) ∧
      (∀ i k j l, u i j = u k l → i = k) ∧
      ∀ e ∈ Z, ∃ i, ∃ j < m i, e = {u i j, u i (j + 1)} := by
  induction Z using Finset.strongInduction with
  | H Z ih =>
    rcases Z.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, Fin.elim0, fun i => i.elim0, (·.elim0), by simp, (·.elim0), (·.elim0), (·.elim0),
        (·.elim0), (·.elim0), by simp⟩
    obtain ⟨K, hKZ, hK, hdeg', hout, m₀, u₀, hm₀, hcard, hper, hinj, hpair,
        hedge, hall⟩ :=
      exists_cycle_of_mem h2 hdeg hne
    obtain ⟨n, m, u, hm, hsum, hper', hinj', hpair', hedge', hsep, hall'⟩ :=
      ih (Z \ K) (Finset.sdiff_ssubset hKZ hK) (fun e he => h2 e (Finset.mem_sdiff.1 he).1) hdeg'
    have hne' : ∀ i j l, u₀ j ≠ u i l := fun i j l h => hout (u i l)
      (mem_vertices.2 ⟨_, hedge' i l, by simp⟩) (mem_vertices.2 ⟨_, hedge j, by simp [h]⟩)
    refine ⟨n + 1, Fin.cons m₀ m, Fin.cons u₀ u, Fin.forall_fin_succ.2 ⟨hm₀, hm⟩, ?_,
      Fin.forall_fin_succ.2 ⟨hper, hper'⟩, Fin.forall_fin_succ.2 ⟨hinj, hinj'⟩,
      Fin.forall_fin_succ.2 ⟨hpair, hpair'⟩,
      Fin.forall_fin_succ.2 ⟨fun j => hKZ (hedge j),
        fun i j => (Finset.mem_sdiff.1 (hedge' i j)).1⟩, ?_, fun e he => ?_⟩
    · rw [Fin.sum_cons, hsum, ← hcard, add_comm, Finset.card_sdiff_add_card_eq_card hKZ]
    · intro i k j l h
      cases i using Fin.cases with
      | zero =>
        cases k using Fin.cases with
        | zero => rfl
        | succ k => exact absurd h (hne' k j l)
      | succ i =>
        cases k using Fin.cases with
        | zero => exact absurd h.symm (hne' i l j)
        | succ k => exact congrArg Fin.succ (hsep i k j l h)
    · by_cases heK : e ∈ K
      · exact ⟨0, hall e heK⟩
      · obtain ⟨i, hi⟩ := hall' e (Finset.mem_sdiff.2 ⟨he, heK⟩)
        exact ⟨i.succ, hi⟩

/-- **Moving polygons.**  A graph with two edges at every vertex whose vertices move linearly, each
edge in a fixed direction and meeting the others only at common ends, is finitely many moving
polygons. -/
theorem exists_movingPolygons {pos : α → ℝ →ᵃ[ℝ] ℂ} {a c : ℝ} (h2 : ∀ e ∈ Z, e.card = 2)
    (hdeg : ∀ v ∈ vertices Z, (Z.filter (v ∈ ·)).card = 2)
    (hpar : ∀ v w, {v, w} ∈ Z → ∃ d : ℂ, ∀ t, ∃ s : ℝ, pos w t - pos v t = s • d)
    (hinj : ∀ t ∈ Icc a c, InjOn (fun v => pos v t) (vertices Z : Set α))
    (hmeet : ∀ t ∈ Icc a c, ∀ e ∈ Z, ∀ f ∈ Z, e ≠ f →
      convexHull ℝ ((fun v => pos v t) '' e) ∩ convexHull ℝ ((fun v => pos v t) '' f) ⊆
        (fun v => pos v t) '' ↑(e ∩ f)) :
    ∃ (n : ℕ) (m : Fin n → ℕ) (p : Fin n → ℕ → ℝ →ᵃ[ℝ] ℂ),
      n ≤ Z.card ∧ ∑ i, m i = Z.card ∧
      (∀ i, ∀ t ∈ Icc a c, Plane.IsSimple (m i) fun j => p i j t) ∧
      (∀ i j, ∃ d : ℂ, ∀ t, ∃ s : ℝ, p i (j + 1) t - p i j t = s • d) ∧
      (∀ i j, i ≠ j → ∀ t ∈ Icc a c, Disjoint (Plane.chain (fun l => p i l t) 0 (m i))
        (Plane.chain (fun l => p j l t) 0 (m j))) ∧
      ∀ t ∈ Icc a c, ⋃ i, Plane.chain (fun l => p i l t) 0 (m i) =
        ⋃ e ∈ Z, convexHull ℝ ((fun v => pos v t) '' e) := by
  obtain ⟨n, m, u, hm, hsum, hper, hu, hpair, hedge, hsep, hall⟩ := exists_cyclePartition h2 hdeg
  have hvert : ∀ i j, u i j ∈ (vertices Z : Set α) := fun i j =>
    mem_vertices.2 ⟨_, hedge i j, by simp⟩
  have hseg : ∀ i j t, segment ℝ (pos (u i j) t) (pos (u i (j + 1)) t) =
      convexHull ℝ ((fun v => pos v t) '' ({u i j, u i (j + 1)} : Finset α)) := fun i j t => by
    rw [Finset.coe_insert, Finset.coe_singleton, image_pair, convexHull_pair]
  refine ⟨n, m, fun i j => pos (u i j), ?_, hsum, fun i t ht => ⟨hm i, fun j => ?_, ?_⟩,
    fun i j => hpar _ _ (hedge i j), fun i j hij t ht => ?_, fun t ht => ?_⟩
  · rw [← hsum]
    calc n = ∑ _i : Fin n, 1 := by simp
      _ ≤ ∑ i, m i := Finset.sum_le_sum fun i _ => le_trans (by norm_num) (hm i)
  · simp only [hper]
  · intro k hk l hl s hs r hr h
    have hne : ∀ j, pos (u i j) t ≠ pos (u i (j + 1)) t := fun j e => by
      have := h2 _ (hedge i j)
      rw [hinj t ht (hvert i j) (hvert i (j + 1)) e] at this
      simp at this
    rcases eq_or_ne k l with rfl | hkl
    · refine ⟨rfl, ?_⟩
      have h' : (s - r) • (pos (u i (k + 1)) t - pos (u i k) t) = 0 := by
        simp only [Plane.edgeAt] at h
        rw [← sub_eq_zero] at h
        rw [← h]
        module
      rcases smul_eq_zero.1 h' with h' | h'
      · exact sub_eq_zero.1 h'
      · exact absurd (sub_eq_zero.1 h').symm (hne k)
    exfalso
    -- a point of a half open edge at an end is its start
    have hstart : ∀ j q, q ∈ Ico (0 : ℝ) 1 → ∀ w ∈ ({u i j, u i (j + 1)} : Finset α),
        Plane.edgeAt (fun j => pos (u i j) t) j q = pos w t → w = u i j := by
      intro j q hq w hw e
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · rfl
      · exfalso
        have h' : (1 - q) • (pos (u i j) t - pos (u i (j + 1)) t) = 0 := by
          simp only [Plane.edgeAt] at e
          rw [← sub_eq_zero] at e
          rw [← e]
          module
        rcases smul_eq_zero.1 h' with h' | h'
        · linarith [hq.2]
        · exact hne j (sub_eq_zero.1 h')
    have hmem : ∀ j q, q ∈ Ico (0 : ℝ) 1 → Plane.edgeAt (fun j => pos (u i j) t) j q ∈
        convexHull ℝ ((fun v => pos v t) '' ({u i j, u i (j + 1)} : Finset α)) := fun j q hq => by
      rw [← hseg]
      exact ⟨1 - q, q, by linarith [hq.2], hq.1, by ring, rfl⟩
    have hdiff : ({u i k, u i (k + 1)} : Finset α) ≠ {u i l, u i (l + 1)} := fun e =>
      hkl (hpair i hk hl e)
    obtain ⟨w, hw, hwt⟩ := hmeet t ht _ (hedge i k) _ (hedge i l) hdiff
      ⟨hmem k s hs, h ▸ hmem l r hr⟩
    obtain ⟨hwk, hwl⟩ := Finset.mem_inter.1 (Finset.mem_coe.1 hw)
    have h₁ := hstart k s hs w hwk hwt.symm
    have h₂ := hstart l r hr w hwl (h.symm.trans hwt.symm)
    exact hkl (hu i hk hl (h₁.symm.trans h₂))
  · rw [Set.disjoint_left]
    intro x hx hx'
    obtain ⟨k, -, -, hk⟩ := Plane.mem_chain.1 hx
    obtain ⟨l, -, -, hl⟩ := Plane.mem_chain.1 hx'
    rw [hseg] at hk hl
    have hdiff : ({u i k, u i (k + 1)} : Finset α) ≠ {u j l, u j (l + 1)} := fun e => by
      have : u i k ∈ ({u j l, u j (l + 1)} : Finset α) := e ▸ Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with h | h <;> exact hij (hsep _ _ _ _ h)
    obtain ⟨w, hw, -⟩ := hmeet t ht _ (hedge i k) _ (hedge j l) hdiff ⟨hk, hl⟩
    simp only [Finset.coe_inter, Finset.coe_insert, Finset.coe_singleton, mem_inter_iff,
      mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with ⟨h₁ | h₁, h₂ | h₂⟩ <;> exact hij (hsep _ _ _ _ (h₁.symm.trans h₂))
  · ext x
    simp only [mem_iUnion, Plane.mem_chain, hseg]
    constructor
    · rintro ⟨i, l, -, -, hx⟩
      exact ⟨_, hedge i l, hx⟩
    · rintro ⟨e, he, hx⟩
      obtain ⟨i, l, hl, rfl⟩ := hall e he
      exact ⟨i, l, Nat.zero_le _, hl, hx⟩

end LowDimensionalTopology.Tower
