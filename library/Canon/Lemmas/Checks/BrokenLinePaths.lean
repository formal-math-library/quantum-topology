/-
Broken lines as continuous paths with finitely many domains of linearity.
-/
import Canon.Cluster.Scattering.MultiplierTheta
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Broken lines as paths

`Cluster.MultiplierBrokenLine` records a broken line by the list of its bends.  The source takes
a continuous proper path on `(-∞, 0]` with finitely many domains of linearity and a monomial for
each of them.  The two agree: the path and the monomials of a list of bends are such a path, and
every such path comes from exactly one list of bends.

* `Checks.BrokenLinePath.PathLine`: the broken lines in the form of the source.
* `Checks.BrokenLinePath.bijective_ofBends`: the two forms agree.
* `Checks.BrokenLinePath.monomial_zero`: the monomial of the last domain of linearity.
-/

open Cluster Filter Set Topology

noncomputable section

namespace Checks.BrokenLinePath

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {B : Matrix ι ex ℤ} {k : Type*} [CommRing k]
variable {𝔇 : ScatteringDiagram B k} {d : ι → ℕ+} {m₀ : ι → ℤ} {Q : ι → ℝ}

/-- A *broken line* in the form of the source, for an exponent `m₀ ∈ M° \ {0}` and with end point
`Q` off the support: a continuous proper path `γ` on `(-∞, 0]` that is linear between the finitely
many times of `breaks`, and a monomial for each domain of linearity.  The value of `monomial` at
`t` belongs to the domain that ends at `t` or has `t` in its interior. -/
@[ext]
structure PathLine (𝔇 : ScatteringDiagram B k) (d : ι → ℕ+) (m₀ : ι → ℤ) (Q : ι → ℝ) where
  /-- The path. -/
  path : Iic (0 : ℝ) → ι → ℝ
  /-- The times at which the path is not linear. -/
  breaks : Finset ℝ
  /-- The monomials of the domains of linearity. -/
  monomial : Iic (0 : ℝ) → k × (ι → ℤ)
  hasMultipliers : HasMultipliers B d
  initial_mem : IsMultiplierExponent d m₀
  initial_ne_zero : m₀ ≠ 0
  endpoint_notMem : Q ∉ 𝔇.support
  breaks_neg : ∀ t ∈ breaks, t < 0
  isProperMap : IsProperMap path
  /-- The path runs outside the singular locus. -/
  avoids_singularLocus : ∀ t, path t ∉ 𝔇.singularLocus
  /-- Times of one domain of linearity have the same monomial. -/
  monomial_eq : ∀ s t : Iic (0 : ℝ), (∀ r ∈ breaks, r < s ↔ r < t) → monomial s = monomial t
  /-- Condition (1). -/
  path_zero : path ⟨0, self_mem_Iic⟩ = Q
  /-- Condition (2), on the unbounded domain of linearity. -/
  monomial_first : ∀ t : Iic (0 : ℝ), (∀ r ∈ breaks, t ≤ r) → monomial t = (1, m₀)
  /-- Condition (3), on one domain of linearity. -/
  velocity : ∀ s t : Iic (0 : ℝ), (∀ r ∈ breaks, r < s ↔ r < t) →
    path t - path s = -((t : ℝ) - s) • fun i => ((monomial t).2 i : ℝ)
  /-- Condition (4), for the domain that ends at `s` and the next one, to which `t` belongs. -/
  bend : ∀ s t : Iic (0 : ℝ), (s : ℝ) ∈ breaks → s < t → (∀ r ∈ breaks, r ≤ s ∨ t ≤ r) →
    (monomial t).2 ≠ (monomial s).2 ∧ 𝔇.IsMultiplierBend d (path s) (monomial s).1 (monomial s).2
      (monomial t).1 (monomial t).2

/-- The monomial that a list of bends carries up to the time `t`, from the monomial `p` on. -/
def carried : k × (ι → ℤ) → List (ℝ × k × (ι → ℤ)) → ℝ → k × (ι → ℤ)
  | p, [], _ => p
  | p, b :: l, t => if t ≤ b.1 then p else carried b.2 l t

omit [Fintype ι] [CommRing k] in
/-- Between two bends a list of bends carries one monomial and moves with constant velocity. -/
theorem carried_eq_and_path_sub (p : k × (ι → ℤ)) (l : List (ℝ × k × (ι → ℤ))) (Q : ι → ℝ)
    {s t : ℝ} (h : ∀ b ∈ l, b.1 < s ↔ b.1 < t) :
    carried p l s = carried p l t ∧
      brokenPath p.2 (l.map fun b => (b.1, b.2.2)) Q t -
        brokenPath p.2 (l.map fun b => (b.1, b.2.2)) Q s =
        -(t - s) • fun i => ((carried p l t).2 i : ℝ) := by
  induction l generalizing p with
  | nil =>
    refine ⟨rfl, ?_⟩
    simp only [List.map_nil, brokenPath, carried]
    module
  | cons b l ih =>
    have hb := h b (List.mem_cons_self ..)
    simp only [List.map_cons, brokenPath, carried]
    by_cases ht : t ≤ b.1
    · have hs : s ≤ b.1 := not_lt.1 fun h' => absurd (hb.1 h') (not_lt.2 ht)
      rw [if_pos ht, if_pos hs, if_pos ht, if_pos hs]
      exact ⟨rfl, by module⟩
    · have hs : ¬ s ≤ b.1 := not_le.2 (hb.2 (not_le.1 ht))
      rw [if_neg ht, if_neg hs, if_neg ht, if_neg hs]
      exact ih b.2 fun c hc => h c (List.mem_cons_of_mem _ hc)

omit [Fintype ι] [CommRing k] in
/-- Before its first bend a list of bends carries the initial monomial. -/
theorem carried_of_forall_le (p : k × (ι → ℤ)) {l : List (ℝ × k × (ι → ℤ))} {t : ℝ}
    (h : ∀ b ∈ l, t ≤ b.1) : carried p l t = p := by
  cases l with
  | nil => rfl
  | cons b l => exact if_pos (h b (List.mem_cons_self ..))

omit [Fintype ι] in
/-- The path of a list of bends is continuous. -/
theorem continuous_brokenPath (m : ι → ℤ) (l : List (ℝ × (ι → ℤ))) (Q : ι → ℝ) :
    Continuous (brokenPath m l Q) := by
  induction l generalizing m with
  | nil => exact continuous_const.sub (continuous_id.smul continuous_const)
  | cons b l ih =>
    refine Continuous.if_le (continuous_const.add
      ((continuous_const.sub continuous_id).smul continuous_const)) (ih b.2) continuous_id
      continuous_const fun t ht => ?_
    simp [ht]

omit [Fintype ι] in
/-- The path of a list of bends before the time `0` ends at `Q`. -/
theorem brokenPath_zero (m : ι → ℤ) {l : List (ℝ × (ι → ℤ))} (Q : ι → ℝ)
    (h : ∀ b ∈ l, b.1 < 0) : brokenPath m l Q 0 = Q := by
  induction l generalizing m with
  | nil => simp [brokenPath]
  | cons b l ih =>
    rw [brokenPath, if_neg (not_le.2 (h b (List.mem_cons_self ..)))]
    exact ih b.2 fun c hc => h c (List.mem_cons_of_mem _ hc)

omit [Fintype ι] [CommRing k] in
/-- At a bend a relation between consecutive entries of the list holds between the monomials
before and after the bend. -/
theorem rel_carried (R : ℝ → k × (ι → ℤ) → k × (ι → ℤ) → Prop) (a : ℝ × k × (ι → ℤ))
    {l : List (ℝ × k × (ι → ℤ))} (hl : l.Pairwise fun a b => a.1 < b.1)
    (h : List.IsChain (fun a b => R b.1 a.2 b.2) (a :: l)) {s t : ℝ}
    (hs : s ∈ l.map Prod.fst) (hst : s < t) (ht : ∀ r ∈ l.map Prod.fst, r ≤ s ∨ t ≤ r) :
    R s (carried a.2 l s) (carried a.2 l t) := by
  induction l generalizing a with
  | nil => simp at hs
  | cons b l ih =>
    obtain ⟨hab, h'⟩ := List.isChain_cons_cons.1 h
    obtain ⟨hb, hl'⟩ := List.pairwise_cons.1 hl
    simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at hs ht
    rcases hs with rfl | hs
    · rw [carried, if_pos le_rfl, carried, if_neg (not_le.2 hst), carried_of_forall_le]
      · exact hab
      · exact fun c hc => (ht.2 c.1 (List.mem_map_of_mem hc)).resolve_left (not_le.2 (hb c hc))
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hs
      rw [carried, if_neg (not_le.2 (hb c hc)), carried, if_neg (not_le.2 ((hb c hc).trans hst))]
      exact ih b hl' h' hs ht.2

omit [Fintype ι] in
/-- A path that has a constant velocity other than `0` before some time, and is continuous, is a
proper map on `(-∞, 0]`. -/
theorem isProperMap_of_velocity [Finite ι] {P : ℝ → ι → ℝ} (hP : Continuous P) {v : ι → ℝ}
    (hv : v ≠ 0) {a : ℝ} (h : ∀ t ≤ a, P t = P a + (a - t) • v) :
    IsProperMap fun t : Iic (0 : ℝ) => P t := by
  have := Fintype.ofFinite ι
  refine isProperMap_iff_isCompact_preimage.2 ⟨hP.comp continuous_subtype_val, fun K hK => ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  obtain ⟨C, hC⟩ := (hK.image (continuous_apply i)).isBounded.exists_norm_le
  have hclosed : IsClosed ((fun t : Iic (0 : ℝ) => P t) ⁻¹' K) :=
    hK.isClosed.preimage (hP.comp continuous_subtype_val)
  refine IsCompact.of_isClosed_subset (isClosed_Iic.isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_Icc (a := a - (C + |P a i|) / |v i|) (b := 0))) hclosed fun t ht => ⟨?_, t.2⟩
  rcases le_total (t : ℝ) a with hta | hta
  · have h1 : |P t i| ≤ C := hC _ ⟨P t, ht, rfl⟩
    have h2 : P t i = P a i + (a - t) * v i := by rw [h t hta]; rfl
    have h3 : (a - t) * |v i| ≤ C + |P a i| := by
      rw [← abs_of_nonneg (sub_nonneg.2 hta), ← abs_mul,
        show (a - t) * v i = P t i - P a i by rw [h2]; ring]
      exact (abs_sub _ _).trans (add_le_add_left h1 _)
    have h4 := (le_div_iff₀ (abs_pos.2 hi)).2 h3
    linarith
  · have h5 : 0 ≤ (C + |P a i|) / |v i| := by
      have : 0 ≤ C := (norm_nonneg _).trans (hC _ ⟨P t, ht, rfl⟩)
      positivity
    linarith

/-- The broken line of the source with given bends. -/
def ofBends (γ : MultiplierBrokenLine 𝔇 d m₀ Q) : PathLine 𝔇 d m₀ Q where
  path t := brokenPath m₀ (γ.bends.map fun b => (b.1, b.2.2)) Q t
  breaks := (γ.bends.map Prod.fst).toFinset
  monomial t := carried (1, m₀) γ.bends t
  hasMultipliers := γ.hasMultipliers
  initial_mem := γ.initial_mem
  initial_ne_zero := γ.initial_ne_zero
  endpoint_notMem := γ.endpoint_notMem
  breaks_neg t ht := by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ht)
    exact γ.times_neg b hb
  isProperMap := by
    obtain ⟨a, ha⟩ : ∃ a : ℝ, ∀ b ∈ γ.bends, a ≤ b.1 := by
      obtain ⟨a, ha⟩ := (γ.bends.map Prod.fst).toFinset.finite_toSet.bddBelow
      exact ⟨a, fun b hb => ha (List.mem_toFinset.2 (List.mem_map_of_mem hb))⟩
    refine isProperMap_of_velocity (continuous_brokenPath m₀ _ Q) (a := a)
      (v := fun i => (m₀ i : ℝ)) (fun h => γ.initial_ne_zero ?_) fun t ht => ?_
    · exact funext fun i => Int.cast_eq_zero.1 (congrFun h i)
    · have h := (carried_eq_and_path_sub (1, m₀) γ.bends Q (s := a) (t := t) fun b hb =>
        iff_of_false (not_lt.2 (ha b hb)) (not_lt.2 (ht.trans (ha b hb)))).2
      rw [carried_of_forall_le _ fun b hb => ht.trans (ha b hb)] at h
      rw [sub_eq_iff_eq_add.1 h]
      module
  avoids_singularLocus t := γ.avoids_singularLocus t t.2
  monomial_eq s t h := (carried_eq_and_path_sub (1, m₀) γ.bends Q fun b hb =>
    h b.1 (List.mem_toFinset.2 (List.mem_map_of_mem hb))).1
  path_zero := brokenPath_zero m₀ Q fun b hb => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    exact γ.times_neg c hc
  monomial_first t h := carried_of_forall_le _ fun b hb =>
    h b.1 (List.mem_toFinset.2 (List.mem_map_of_mem hb))
  velocity s t h := (carried_eq_and_path_sub (1, m₀) γ.bends Q fun b hb =>
    h b.1 (List.mem_toFinset.2 (List.mem_map_of_mem hb))).2
  bend s t hs hst h := rel_carried (fun r p p' => p'.2 ≠ p.2 ∧ 𝔇.IsMultiplierBend d
    (brokenPath m₀ (γ.bends.map fun b => (b.1, b.2.2)) Q r) p.1 p.2 p'.1 p'.2) (0, 1, m₀)
    γ.times_increasing γ.bend_rule (List.mem_toFinset.1 hs) hst
    fun r hr => h r (List.mem_toFinset.2 hr)

omit [Fintype ι] [CommRing k] in
/-- A list of bends carries the initial monomial until its first bend, and after a bend the
monomial listed with it. -/
theorem carried_cases (p : k × (ι → ℤ)) {l : List (ℝ × k × (ι → ℤ))}
    (hl : l.Pairwise fun a b => a.1 < b.1) (t : ℝ) :
    (∀ b ∈ l, t ≤ b.1) ∧ carried p l t = p ∨
      ∃ b ∈ l, b.1 < t ∧ (∀ c ∈ l, c.1 ≤ b.1 ∨ t ≤ c.1) ∧ carried p l t = b.2 := by
  induction l generalizing p with
  | nil => exact Or.inl ⟨by simp, rfl⟩
  | cons b l ih =>
    obtain ⟨hb, hl'⟩ := List.pairwise_cons.1 hl
    rcases le_or_gt t b.1 with ht | ht
    · exact Or.inl ⟨List.forall_mem_cons.2 ⟨ht, fun c hc => ht.trans (hb c hc).le⟩, if_pos ht⟩
    · right
      rw [carried, if_neg (not_le.2 ht)]
      rcases ih b.2 hl' with ⟨h, h'⟩ | ⟨c, hc, hct, h, h'⟩
      · exact ⟨b, List.mem_cons_self .., ht, List.forall_mem_cons.2 ⟨Or.inl le_rfl,
          fun c hc => Or.inr (h c hc)⟩, h'⟩
      · exact ⟨c, List.mem_cons_of_mem _ hc, hct, List.forall_mem_cons.2 ⟨Or.inl (hb c hc).le, h⟩,
          h'⟩

/-- After a time before `0` there is a later one, at most `0`, without elements of a given finite
set in between. -/
theorem exists_next (T : Finset ℝ) {t : ℝ} (ht : t < 0) :
    ∃ s : Iic (0 : ℝ), t < s ∧ ∀ r ∈ T, r ≤ t ∨ s ≤ r := by
  obtain ⟨s, hs, hmin⟩ := ((insert 0 T).filter (t < ·)).exists_min_image id
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_insert_self .., ht⟩⟩
  refine ⟨⟨s, hmin 0 (Finset.mem_filter.2 ⟨Finset.mem_insert_self .., ht⟩)⟩,
    (Finset.mem_filter.1 hs).2, fun r hr => ?_⟩
  rcases le_or_gt r t with h | h
  · exact Or.inl h
  · exact Or.inr (hmin r (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hr, h⟩))

/-- Two lists of bends with the same times carry the same monomials only if they are equal. -/
theorem injective_ofBends :
    Function.Injective (ofBends : MultiplierBrokenLine 𝔇 d m₀ Q → PathLine 𝔇 d m₀ Q) := by
  intro γ γ' h
  have hT : (γ.bends.map Prod.fst).toFinset = (γ'.bends.map Prod.fst).toFinset :=
    congrArg PathLine.breaks h
  have hm (t : Iic (0 : ℝ)) : carried (1, m₀) γ.bends t = carried (1, m₀) γ'.bends t :=
    congrFun (congrArg PathLine.monomial h) t
  have hsort (δ : MultiplierBrokenLine 𝔇 d m₀ Q) : (δ.bends.map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.2 δ.times_increasing
  have hlist : γ.bends.map Prod.fst = γ'.bends.map Prod.fst :=
    (List.perm_of_nodup_nodup_toFinset_eq ((hsort γ).imp fun h => h.ne)
      ((hsort γ').imp fun h => h.ne) hT).eq_of_pairwise' (hsort γ) (hsort γ')
  choose! next hnext using fun t (ht : t < 0) =>
    exists_next (γ.bends.map Prod.fst).toFinset ht
  have key (δ : MultiplierBrokenLine 𝔇 d m₀ Q)
      (hδ : (δ.bends.map Prod.fst).toFinset = (γ.bends.map Prod.fst).toFinset) :
      (δ.bends.map Prod.fst).map (fun t => (t, carried (1, m₀) δ.bends (next t))) = δ.bends := by
    rw [List.map_map]
    refine (List.map_congr_left fun b hb => ?_).trans (List.map_id _)
    obtain ⟨h1, h2⟩ := hnext b.1 (δ.times_neg b hb)
    rcases carried_cases (1, m₀) δ.times_increasing (next b.1) with ⟨h3, -⟩ | ⟨c, hc, h3, h4, h5⟩
    · exact absurd h1 (not_lt.2 (h3 b hb))
    · have h6 : b.1 ≤ c.1 := (h4 b hb).resolve_right (not_le.2 h1)
      have h7 : c.1 ≤ b.1 :=
        (h2 c.1 (hδ ▸ List.mem_toFinset.2 (List.mem_map_of_mem hc))).resolve_right (not_le.2 h3)
      have h8 : c = b :=
        List.inj_on_of_nodup_map ((hsort δ).imp fun h => h.ne) hc hb (le_antisymm h7 h6)
      exact Prod.ext rfl (h5.trans (congrArg Prod.snd h8))
  have hbends : γ.bends = γ'.bends := by
    rw [← key γ rfl, ← key γ' hT.symm, hlist]
    exact List.map_congr_left fun t _ => Prod.ext rfl (hm (next t))
  obtain ⟨l⟩ := γ
  obtain ⟨l'⟩ := γ'
  obtain rfl : l = l' := hbends
  rfl

/-- A continuous function on `(-∞, 0]` that is constant on each of finitely many domains is
constant. -/
theorem eq_zero_of_domains {E : Type*} [TopologicalSpace E] [T2Space E] {T : Finset ℝ}
    (hT : ∀ r ∈ T, r < 0) {D : Iic (0 : ℝ) → E} (hD : Continuous D)
    (h : ∀ s t : Iic (0 : ℝ), (∀ r ∈ T, r < s ↔ r < t) → D s = D t) (t : Iic (0 : ℝ)) :
    D t = D ⟨0, self_mem_Iic⟩ := by
  induction hn : (T.filter ((t : ℝ) ≤ ·)).card using Nat.strong_induction_on generalizing t with
  | _ n ih =>
    rcases (T.filter ((t : ℝ) ≤ ·)).eq_empty_or_nonempty with hempty | hne
    · refine h t _ fun r hr => iff_of_true (not_le.1 fun hle => ?_) (hT r hr)
      exact Finset.notMem_empty r (hempty ▸ Finset.mem_filter.2 ⟨hr, hle⟩)
    · obtain ⟨r, hr, hmin⟩ := (T.filter ((t : ℝ) ≤ ·)).exists_min_image id hne
      obtain ⟨hrT, htr⟩ := Finset.mem_filter.1 hr
      have hr0 : r < 0 := hT r hrT
      obtain ⟨s, hrs, hs⟩ := exists_next T hr0
      have h1 : D t = D ⟨r, hr0.le⟩ := h _ _ fun r' hr' => ⟨fun h' => h'.trans_le htr, fun h' =>
        not_le.1 fun hle => absurd (hmin r' (Finset.mem_filter.2 ⟨hr', hle⟩)) (not_le.2 h')⟩
      have h2 : Tendsto (fun y : ℝ => D ⟨min y 0, min_le_right y 0⟩) (𝓝[>] r)
          (𝓝 (D ⟨r, hr0.le⟩)) := by
        have hc : Continuous fun y : ℝ => D ⟨min y 0, min_le_right y 0⟩ :=
          hD.comp ((continuous_id.min continuous_const).subtype_mk _)
        have := (hc.tendsto r).mono_left (nhdsWithin_le_nhds (s := Ioi r))
        simpa [min_eq_left hr0.le] using this
      refine h1.trans (tendsto_nhds_unique h2 (Tendsto.congr' ?_ tendsto_const_nhds))
      filter_upwards [Ioo_mem_nhdsGT hrs] with y hy
      have hy0 : y ≤ 0 := hy.2.le.trans s.2
      refine (ih _ ?_ _ rfl).symm
      rw [← hn]
      refine Finset.card_lt_card ⟨fun r' hr' => ?_, fun hsub => ?_⟩
      · obtain ⟨hr'T, hyr'⟩ := Finset.mem_filter.1 hr'
        simp only [min_eq_left hy0] at hyr'
        exact Finset.mem_filter.2 ⟨hr'T, htr.trans (hy.1.le.trans hyr')⟩
      · have := (Finset.mem_filter.1 (hsub hr)).2
        simp only [min_eq_left hy0] at this
        exact absurd this (not_le.2 hy.1)

omit [Fintype ι] [CommRing k] in
/-- A relation between the monomials before and after each bend makes the list of bends a
chain. -/
theorem isChain_of_carried (R : ℝ → k × (ι → ℤ) → k × (ι → ℤ) → Prop) (a : ℝ × k × (ι → ℤ))
    {l : List (ℝ × k × (ι → ℤ))} (hl : l.Pairwise fun a b => a.1 < b.1)
    (h : ∀ b ∈ l, R b.1 (carried a.2 l b.1) b.2) :
    List.IsChain (fun a b => R b.1 a.2 b.2) (a :: l) := by
  induction l generalizing a with
  | nil => exact List.isChain_singleton _
  | cons b l ih =>
    obtain ⟨hb, hl'⟩ := List.pairwise_cons.1 hl
    refine List.isChain_cons_cons.2 ⟨?_, ih b hl' fun c hc => ?_⟩
    · simpa [carried] using h b (List.mem_cons_self ..)
    · simpa [carried, not_le.2 (hb c hc)] using h c (List.mem_cons_of_mem _ hc)

/-- Every broken line of the source comes from a list of bends. -/
theorem surjective_ofBends :
    Function.Surjective (ofBends : MultiplierBrokenLine 𝔇 d m₀ Q → PathLine 𝔇 d m₀ Q) := by
  intro x
  choose! next hnext using fun t (ht : t < 0) => exists_next x.breaks ht
  obtain ⟨l, hl⟩ : ∃ l : List (ℝ × k × (ι → ℤ)),
      l = (x.breaks.sort (· ≤ ·)).map fun t => (t, x.monomial (next t)) := ⟨_, rfl⟩
  have hmap : l.map Prod.fst = x.breaks.sort (· ≤ ·) := by
    rw [hl, List.map_map]
    exact List.map_id _
  have hmem (r : ℝ) : r ∈ x.breaks ↔ r ∈ l.map Prod.fst := by rw [hmap, Finset.mem_sort]
  have hval (b) (hb : b ∈ l) : b.1 < 0 ∧ b.2 = x.monomial (next b.1) := by
    rw [hl] at hb
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hb
    exact ⟨x.breaks_neg r ((Finset.mem_sort _).1 hr), rfl⟩
  have hsorted : l.Pairwise fun a b => a.1 < b.1 := by
    have h := x.breaks.sortedLT_sort.pairwise
    rw [← hmap] at h
    exact List.pairwise_map.1 h
  have hmono (t : Iic (0 : ℝ)) : carried (1, m₀) l t = x.monomial t := by
    rcases carried_cases (1, m₀) hsorted t with ⟨h, h'⟩ | ⟨b, hb, h1, h2, h3⟩
    · rw [h', x.monomial_first t fun r hr => ?_]
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ((hmem r).1 hr)
      exact h b hb
    · rw [h3, (hval b hb).2]
      obtain ⟨h4, h5⟩ := hnext b.1 (hval b hb).1
      refine x.monomial_eq _ _ fun r hr => ?_
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ((hmem r).1 hr)
      constructor
      · exact fun h => ((h5 c.1 hr).resolve_right (not_le.2 h)).trans_lt h1
      · exact fun h => ((h2 c hc).resolve_right (not_le.2 h)).trans_lt h4
  have hpath (t : Iic (0 : ℝ)) :
      brokenPath m₀ (l.map fun b => (b.1, b.2.2)) Q t = x.path t := by
    have hD : Continuous fun t : Iic (0 : ℝ) =>
        brokenPath m₀ (l.map fun b => (b.1, b.2.2)) Q t - x.path t :=
      ((continuous_brokenPath m₀ _ Q).comp continuous_subtype_val).sub x.isProperMap.continuous
    have h := eq_zero_of_domains x.breaks_neg hD (fun s t hst => ?_) t
    · rw [x.path_zero, brokenPath_zero m₀ Q, sub_self] at h
      · exact sub_eq_zero.1 h
      · intro b hb
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
        exact (hval c hc).1
    · have h1 := (carried_eq_and_path_sub (1, m₀) l Q (s := s) (t := t) fun b hb =>
        hst b.1 ((hmem _).2 (List.mem_map_of_mem hb))).2
      rw [hmono t, ← x.velocity s t hst] at h1
      exact (sub_eq_sub_iff_sub_eq_sub.1 h1).symm
  refine ⟨{ bends := l
            initial_ne_zero := x.initial_ne_zero
            initial_mem := x.initial_mem
            hasMultipliers := x.hasMultipliers
            endpoint_notMem := x.endpoint_notMem
            times_increasing := hsorted
            times_neg := fun b hb => (hval b hb).1
            bend_rule := isChain_of_carried (fun r p p' => p'.2 ≠ p.2 ∧ 𝔇.IsMultiplierBend d
              (brokenPath m₀ (l.map fun b => (b.1, b.2.2)) Q r) p.1 p.2 p'.1 p'.2) (0, 1, m₀)
              hsorted fun b hb => ?_
            avoids_singularLocus := fun t ht => ?_ }, ?_⟩
  · obtain ⟨h0, h1⟩ := hval b hb
    obtain ⟨h2, h3⟩ := hnext b.1 h0
    have h4 := x.bend ⟨b.1, h0.le⟩ (next b.1) ((hmem _).2 (List.mem_map_of_mem hb)) h2 h3
    rw [← hpath, ← hmono ⟨b.1, h0.le⟩, ← h1] at h4
    exact h4
  · rw [hpath ⟨t, ht⟩]
    exact x.avoids_singularLocus _
  · refine PathLine.ext (funext hpath) ?_ (funext hmono)
    exact Finset.ext fun r => List.mem_toFinset.trans (hmem r).symm

/-- **The two forms agree.** The broken lines of the source are those given by lists of bends. -/
theorem bijective_ofBends :
    Function.Bijective (ofBends : MultiplierBrokenLine 𝔇 d m₀ Q → PathLine 𝔇 d m₀ Q) :=
  ⟨injective_ofBends, surjective_ofBends⟩

omit [Fintype ι] [CommRing k] in
/-- After all its bends a list of bends carries the monomial of the last one. -/
theorem carried_zero (p : k × (ι → ℤ)) {l : List (ℝ × k × (ι → ℤ))} (h : ∀ b ∈ l, b.1 < 0) :
    carried p l 0 = ((l.getLast?.map fun b => b.2.1).getD p.1,
      (l.getLast?.map fun b => b.2.2).getD p.2) := by
  induction l generalizing p with
  | nil => rfl
  | cons b l ih =>
    rw [carried, if_neg (not_le.2 (h b (List.mem_cons_self ..))),
      ih b.2 fun c hc => h c (List.mem_cons_of_mem _ hc), List.getLast?_cons]
    cases l.getLast? <;> rfl

/-- The monomial of the last domain of linearity is the final monomial of the list of bends. -/
theorem monomial_zero (γ : MultiplierBrokenLine 𝔇 d m₀ Q) :
    (ofBends γ).monomial ⟨0, self_mem_Iic⟩ = (γ.finalCoeff, γ.finalExponent) :=
  carried_zero _ γ.times_neg

end Checks.BrokenLinePath
