import Canon.CobordismLow.DimensionOne.Proofs.Open.Arcs
import Mathlib.Topology.UrysohnsLemma

/-!
# Radii small enough to cut arcs

Over a compact space of parameters, arcs which are injective immersions transversal to moving
centres, with ends outside the span of the centres, are cut by intervals of every small enough
radius about the centres.  The radius can be kept where the arcs are cut already.

## Main definitions

* `CobordismLow.DimensionOne.Arcs.IsTransversal`: arcs transversal to moving centres.

## Main results

* `CobordismLow.DimensionOne.Arcs.IsTransversal.exists_isCut`: a radius cutting transversal arcs.
-/

open Set Filter Topology Canon.Bordism
open scoped unitInterval

namespace CobordismLow.DimensionOne.Arcs

variable {P : Type*} [TopologicalSpace P] {m k : ℕ} (A : Arcs P m) (D : IntervalData P k)

/-- The arcs are injective immersions transversal to the centres with ends outside their span. -/
structure IsTransversal (c : Fin (k + 1) → C(P, ℝ)) : Prop where
  inj : ∀ {s : P} {i i' : Fin A.num} {u u' : ℝ}, u ∈ Icc 0 (A.stop i) → u' ∈ Icc 0 (A.stop i') →
    A.curve i (u, s) = A.curve i' (u', s) → i = i' ∧ u = u'
  velocity_ne_zero : ∀ {i u s}, u ∈ Icc 0 (A.stop i) → A.velocity i (u, s) ≠ 0
  start_notMem : ∀ i s, A.time i (0, s) ∉ Icc (c 0 s) (c (Fin.last k) s)
  stop_notMem : ∀ i s, A.time i (A.stop i, s) ∉ Icc (c 0 s) (c (Fin.last k) s)
  regular : ∀ {i u s}, u ∈ Icc 0 (A.stop i) → ∀ j, A.time i (u, s) = c j s →
    (A.velocity i (u, s)).2 0 ≠ 0

/-- Where an end or a point not moving in time is too near a centre. -/
def irregularSet : Set P :=
  (⋃ (i : Fin A.num) (e : Bool), {s | A.time i (cond e (A.stop i) 0, s) ∈
      Icc (D.centre 0 s - D.radius s) (D.centre (Fin.last k) s + D.radius s)}) ∪
    Prod.snd '' {x : (Fin A.num × Fin (k + 1) × ℝ) × P | x.1.2.2 ∈ Icc 0 (A.stop x.1.1) ∧
      |A.time x.1.1 (x.1.2.2, x.2) - D.centre x.1.2.1 x.2| ≤ D.radius x.2 ∧
      (A.velocity x.1.1 (x.1.2.2, x.2)).2 0 = 0}

/-- The irregular parameters form a closed set. -/
theorem isClosed_irregularSet [CompactSpace P] [T2Space P] : IsClosed (A.irregularSet D) := by
  refine (isClosed_iUnion_of_finite fun i ↦ isClosed_iUnion_of_finite fun e ↦ ?_).union ?_
  · exact (isClosed_le ((D.centre 0).continuous.sub D.radius.continuous)
      ((A.continuous_time i).comp (Continuous.prodMk_right _))).inter
      (isClosed_le ((A.continuous_time i).comp (Continuous.prodMk_right _))
        ((D.centre _).continuous.add D.radius.continuous))
  · refine ((IsCompact.of_isClosed_subset (s := ⋃ (i : Fin A.num) (j : Fin (k + 1)),
      (({i} : Set (Fin A.num)) ×ˢ ({j} : Set (Fin (k + 1))) ×ˢ Icc 0 (A.stop i)) ×ˢ (univ : Set P))
      ?_ ?_ ?_).image continuous_snd).isClosed
    · exact isCompact_iUnion fun i ↦ isCompact_iUnion fun j ↦
        (isCompact_singleton.prod (isCompact_singleton.prod isCompact_Icc)).prod isCompact_univ
    · have h : Continuous fun x : (Fin A.num × Fin (k + 1) × ℝ) × P ↦ (A.time x.1.1 (x.1.2.2, x.2),
          (A.velocity x.1.1 (x.1.2.2, x.2)).2 0, D.centre x.1.2.1 x.2) := by
        refine (continuous_prod_of_discrete_left.2 fun i ↦ ?_).comp
          (f := fun x : (Fin A.num × Fin (k + 1) × ℝ) × P ↦ (x.1.1, x.1.2.1, x.1.2.2, x.2))
          (g := fun y : Fin A.num × Fin (k + 1) × ℝ × P ↦ (A.time y.1 (y.2.2.1, y.2.2.2),
            (A.velocity y.1 (y.2.2.1, y.2.2.2)).2 0, D.centre y.2.1 y.2.2.2)) (by fun_prop)
        refine continuous_prod_of_discrete_left.2 fun j ↦ (A.continuous_time i).prodMk <|
          (((continuous_apply 0).comp (continuous_snd.comp (A.continuous_velocity i))).prodMk
            ((D.centre j).continuous.comp continuous_snd))
      have hp : Continuous fun x : (Fin A.num × Fin (k + 1) × ℝ) × P ↦ x.1.2.2 := by fun_prop
      have hs : Continuous fun x : (Fin A.num × Fin (k + 1) × ℝ) × P ↦ A.stop x.1.1 :=
        (continuous_of_discreteTopology (f := A.stop)).comp (continuous_fst.comp continuous_fst)
      have hu : IsClosed {x : (Fin A.num × Fin (k + 1) × ℝ) × P |
          x.1.2.2 ∈ Icc 0 (A.stop x.1.1)} :=
        (isClosed_le continuous_const hp).inter (isClosed_le hp hs)
      exact hu.inter ((isClosed_le ((h.fst.sub h.snd.snd).abs)
        (D.radius.continuous.comp continuous_snd)).inter (isClosed_eq h.snd.fst continuous_const))
    · exact fun x hx ↦ mem_iUnion₂.2 ⟨x.1.1, x.1.2.1, ⟨rfl, rfl, hx.1⟩, trivial⟩

/-- Transversal arcs over a compact space are cut by all small radii. -/
theorem IsTransversal.exists_pos [CompactSpace P] {c : Fin (k + 1) → C(P, ℝ)}
    (hA : A.IsTransversal c) :
    ∃ ε > 0, ∀ s : P,
      (∀ i, A.time i (0, s) ∉ Icc (c 0 s - ε) (c (Fin.last k) s + ε) ∧
        A.time i (A.stop i, s) ∉ Icc (c 0 s - ε) (c (Fin.last k) s + ε)) ∧
      ∀ i u, u ∈ Icc 0 (A.stop i) → ∀ j, |A.time i (u, s) - c j s| ≤ ε →
        (A.velocity i (u, s)).2 0 ≠ 0 := by
  have key : ∀ {Q : Type _} [TopologicalSpace Q] {K : Set Q}, IsCompact K → ∀ {f : Q → ℝ},
      Continuous f → (∀ q ∈ K, 0 < f q) → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q ∈ K, ε < f q := by
    intro Q _ K hK f hf hpos
    rcases K.eq_empty_or_nonempty with rfl | hne
    · simp
    obtain ⟨q₀, hq₀, hmin⟩ := hK.exists_isMinOn hne hf.continuousOn
    exact mem_of_superset (Ioo_mem_nhdsGT (hpos q₀ hq₀)) fun ε hε q hq ↦
      hε.2.trans_le (hmin hq)
  have hout : ∀ {x a b : ℝ}, x ∉ Icc a b → 0 < max (a - x) (x - b) := fun {x a b} h ↦ by
    simp only [mem_Icc, not_and_or, not_le] at h
    rcases h with h | h
    · exact lt_max_of_lt_left (sub_pos.2 h)
    · exact lt_max_of_lt_right (sub_pos.2 h)
  have hends : ∀ (i : Fin A.num) (v : ℝ), (∀ s, A.time i (v, s) ∉ Icc (c 0 s) (c (Fin.last k) s)) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s, A.time i (v, s) ∉ Icc (c 0 s - ε) (c (Fin.last k) s + ε) := by
    intro i v h
    have ht : Continuous fun s ↦ A.time i (v, s) :=
      (A.continuous_time i).comp (Continuous.prodMk_right v)
    filter_upwards [key isCompact_univ
      (f := fun s ↦ max (c 0 s - A.time i (v, s)) (A.time i (v, s) - c (Fin.last k) s))
      (by fun_prop) fun s _ ↦ hout (h s)] with ε hε s hs
    rcases lt_max_iff.1 (hε s trivial) with h' | h' <;> linarith [hs.1, hs.2]
  have hreg : ∀ (i : Fin A.num) (j : Fin (k + 1)), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ q : ℝ × P,
      q.1 ∈ Icc 0 (A.stop i) → |A.time i q - c j q.2| ≤ ε → (A.velocity i q).2 0 ≠ 0 := by
    intro i j
    have hpos : ∀ q ∈ Icc 0 (A.stop i) ×ˢ (univ : Set P),
        0 < max |A.time i q - c j q.2| |(A.velocity i q).2 0| := fun q hq ↦ by
      by_cases h : A.time i q = c j q.2
      · exact lt_max_of_lt_right (abs_pos.2 (hA.regular hq.1 j h))
      · exact lt_max_of_lt_left (abs_pos.2 (sub_ne_zero.2 h))
    filter_upwards [key (isCompact_Icc.prod isCompact_univ)
      (((A.continuous_time i).sub ((c j).continuous.comp continuous_snd)).abs.max
        (((continuous_apply 0).comp (continuous_snd.comp (A.continuous_velocity i))).abs)) hpos]
      with ε hε q hq hle h0
    have h : ε < max |A.time i q - c j q.2| |(A.velocity i q).2 0| := hε q ⟨hq, trivial⟩
    rw [h0, abs_zero, max_eq_left (abs_nonneg _)] at h
    exact absurd hle (not_le.2 h)
  obtain ⟨ε, hε, hpos⟩ := ((eventually_all.2 fun i ↦
    (hends i 0 (hA.start_notMem i)).and ((hends i (A.stop i) (hA.stop_notMem i)).and
      (eventually_all.2 (hreg i)))).and self_mem_nhdsWithin).exists
  exact ⟨ε, hpos, fun s ↦ ⟨fun i ↦ ⟨(hε i).1 s, (hε i).2.1 s⟩,
    fun i u hu j hle ↦ (hε i).2.2 j (u, s) hu hle⟩⟩

/-- Transversal arcs over a compact space are cut by some radius, which is the given one where a
function with values in the unit interval is one, and at most a constant where it is zero, provided
the given radius cuts them where the function is one. -/
theorem IsTransversal.exists_isCut [CompactSpace P] [T2Space P] (hA : A.IsTransversal D.centre)
    (c : C(P, I)) (hreg : ∀ s, c s = 1 → s ∉ A.irregularSet D) :
    ∃ (D' : IntervalData P k) (ε : ℝ), D'.centre = D.centre ∧
      (∀ s, c s = 1 → D'.radius s = D.radius s) ∧
      (∀ s, c s = 0 → D'.radius s = min (D.radius s) ε) ∧ A.IsCut D' := by
  obtain ⟨f, hf0, hf1, hf⟩ := exists_continuous_zero_one_of_isClosed
    (A.isClosed_irregularSet D) (isClosed_singleton.preimage c.continuous)
    (disjoint_left.2 fun s hs hc ↦ hreg s hc hs)
  obtain ⟨ε, hε, hsmall⟩ := hA.exists_pos
  let R : C(P, ℝ) := ⟨fun s ↦ min (D.radius s) (ε + D.radius s * (f s * c s)), by fun_prop⟩
  have hle : ∀ s, R s ≤ D.radius s := fun s ↦ min_le_left _ _
  have hleε : ∀ s ∈ A.irregularSet D, R s ≤ ε := fun s hs ↦
    (min_le_right _ _).trans_eq (by simp [hf0 hs])
  refine ⟨⟨D.centre, R, D.monotone_centre, fun s ↦ lt_min (D.radius_pos s)
    (by nlinarith [D.radius_pos s, mul_nonneg (hf s).1 (c s).2.1])⟩, ε, rfl, fun s hs ↦ ?_,
    fun s hs ↦ ?_, hA.inj, hA.velocity_ne_zero, fun i s h ↦ ?_, fun i s h ↦ ?_,
    fun {i u s} hu j h ↦ ?_⟩
  · change min (D.radius s) (ε + D.radius s * (f s * c s)) = D.radius s
    rw [hf1 (mem_preimage.2 (mem_singleton_iff.2 hs)), hs, min_eq_left]
    simpa using hε.le
  · change min (D.radius s) (ε + D.radius s * (f s * c s)) = min (D.radius s) ε
    rw [hs]
    simp
  all_goals by_cases hs : s ∈ A.irregularSet D
  · exact ((hsmall s).1 i).1 (Icc_subset_Icc (sub_le_sub_left (hleε s hs) _)
      (add_le_add_right (hleε s hs) _) h)
  · exact hs (Or.inl (mem_iUnion₂.2 ⟨i, false, Icc_subset_Icc (sub_le_sub_left (hle s) _)
      (add_le_add_right (hle s) _) h⟩))
  · exact ((hsmall s).1 i).2 (Icc_subset_Icc (sub_le_sub_left (hleε s hs) _)
      (add_le_add_right (hleε s hs) _) h)
  · exact hs (Or.inl (mem_iUnion₂.2 ⟨i, true, Icc_subset_Icc (sub_le_sub_left (hle s) _)
      (add_le_add_right (hle s) _) h⟩))
  · exact (hsmall s).2 i u hu j (h.trans (hleε s hs))
  · exact fun hv ↦ hs (Or.inr ⟨((i, j, u), s), ⟨hu, h.trans (hle s), hv⟩, rfl⟩)

end CobordismLow.DimensionOne.Arcs
