/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Cluster.Scattering.ConsistentFamily
import Canon.Lemmas.Cluster.Scattering.PolynomialPath

/-!
# The transport of a consistent family of wall functions

For a consistent family the product of the crossings along a generic path between two points on no
rational hyperplane is a function of the two points. It composes along triples of points, is
trivial between points with the same signs, and is one crossing between the two sides of a
generic point of a hyperplane.

## Main definitions

* `Cluster.pathTransport`: the product of the crossings between two points.

## Main statements

* `Cluster.IsConsistentFamily.crossingComp_pathTransport`;
* `Cluster.IsConsistentFamily.coeff_pathTransport_of_sign`;
* `Cluster.IsConsistentFamily.coeff_pathTransport_cross`.
-/

open Matrix Finset

namespace Cluster

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {k : Type*} [CommRing k]
  {F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k}

/-! ### Restrictions and reversals of generic paths -/

/-- The velocity of a path moved by an affine change of time. -/
theorem IsGenericPath.deriv_comp_affine {γ : ℝ → ι → ℝ} (hγ : IsGenericPath γ) (α β t : ℝ) :
    deriv (fun u => γ (α + β * u)) t = β • deriv γ (α + β * t) := by
  have hd := ((hγ.1.differentiable (by simp)) (α + β * t)).hasDerivAt
  have hφ : HasDerivAt (fun u => α + β * u) β t := by
    simpa using ((hasDerivAt_id' t).const_mul β).const_add α
  exact (hd.scomp t hφ).deriv

/-- An affine change of time keeps a path generic. -/
theorem IsGenericPath.comp_affine {γ : ℝ → ι → ℝ} (hγ : IsGenericPath γ) {α β : ℝ} (hβ : β ≠ 0)
    (hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, α + β * t ∈ Set.Icc (0 : ℝ) 1)
    (h0 : IsGenericOn 0 (γ α)) (h1 : IsGenericOn 0 (γ (α + β))) :
    IsGenericPath fun u => γ (α + β * u) := by
  refine ⟨hγ.1.comp (contDiff_const.add (contDiff_const.mul contDiff_id)), fun t ht => ?_,
    by simpa using h0, by simpa using h1, fun t ht c hc hct => ?_⟩
  · rw [hγ.deriv_comp_affine]
    exact smul_ne_zero hβ (hγ.2.1 _ (hmem t ht))
  · obtain ⟨hgen, hd⟩ := hγ.2.2.2.2 _ (hmem t ht) c hc hct
    refine ⟨hgen, ?_⟩
    rw [hγ.deriv_comp_affine, intPairing_smul_right]
    exact mul_ne_zero hβ hd

/-- The crossings of a generic path are crossed with a non-zero velocity. -/
theorem IsCrossingTimes.sign_ne_zero {γ : ℝ → ι → ℝ} {N : ℕ} {ts : List ℝ} {n : ℝ → ex →₀ ℕ}
    (hγ : IsGenericPath γ) (h : IsCrossingTimes γ N ts n) {t : ℝ} (ht : t ∈ ts) :
    SignType.sign (intPairing (wallNormal (n t)) (deriv γ t)) ≠ 0 := by
  obtain ⟨⟨h0, h1⟩, hn, -, hz⟩ := h.2.1 t ht
  rw [Ne, sign_eq_zero_iff]
  exact (hγ.2.2.2.2 t ⟨h0.le, h1.le⟩ _ (wallNormal_ne_zero (ne_zero_of_gcd_eq_one hn)) hz).2

omit [Fintype ι] in
/-- The part of a list of crossing times of small degree. -/
theorem IsCrossingTimes.filter [Fintype ι] {γ : ℝ → ι → ℝ} {N M : ℕ} {ts : List ℝ}
    {n : ℝ → ex →₀ ℕ} (h : IsCrossingTimes γ N ts n) (hM : M ≤ N) :
    IsCrossingTimes γ M (ts.filter fun t => (n t).degree ≤ M) n := by
  refine ⟨h.1.filter _, fun t ht => ?_, fun t ht ν hν0 hν hz => ?_⟩
  · rw [List.mem_filter, decide_eq_true_eq] at ht
    exact ⟨(h.2.1 t ht.1).1, (h.2.1 t ht.1).2.1, ht.2, (h.2.1 t ht.1).2.2.2⟩
  · obtain ⟨hts, c, hc⟩ := h.2.2 t ht ν hν0 (hν.trans hM) hz
    refine ⟨List.mem_filter.2 ⟨hts, decide_eq_true_iff.2 ?_⟩, c, hc⟩
    have hc0 : 0 < c := Nat.pos_of_ne_zero fun h0 => hν0 (by rw [hc, h0, zero_smul])
    rw [hc, map_nsmul, smul_eq_mul] at hν
    exact (Nat.le_mul_of_pos_left _ hc0).trans hν

/-- An increasing list without `τ` is the part below `τ` and the part above it. -/
theorem eq_filter_append_filter {τ : ℝ} :
    ∀ {l : List ℝ}, l.Pairwise (· < ·) → τ ∉ l →
      l = (l.filter fun t => t < τ) ++ l.filter fun t => τ < t
  | [], _, _ => rfl
  | t :: l, hl, hτ => by
    rw [List.pairwise_cons] at hl
    rw [List.mem_cons, not_or] at hτ
    have ih := eq_filter_append_filter hl.2 hτ.2
    rcases lt_or_gt_of_ne hτ.1 with h | h
    · have hnone : (l.filter fun u => u < τ) = [] :=
        List.filter_eq_nil_iff.2 fun u hu => by simpa using (h.trans (hl.1 u hu)).le
      rw [hnone, List.nil_append] at ih
      rw [List.filter_cons_of_neg (by simpa using h.le),
        List.filter_cons_of_pos (by simpa using h), hnone, List.nil_append, ← ih]
    · rw [List.filter_cons_of_pos (by simpa using h), List.filter_cons_of_neg (by simpa using h.le),
        List.cons_append, ← ih]

variable [DecidableEq ι] {B : Matrix ι ex ℤ} {q : kˣ}

/-! ### Composites of lists of crossings -/

omit [Fintype ι] in
/-- The composite along a concatenation. -/
theorem eventProduct_append [Fintype ι]
    (l l' : List ((ex →₀ ℕ) × PowerSeries k × SignType)) :
    eventProduct B q (l ++ l') = crossingComp B (eventProduct B q l') (eventProduct B q l) := by
  induction l with
  | nil => exact (crossingComp_one_right _).symm
  | cons e l ih => rw [List.cons_append, eventProduct, ih, eventProduct, crossingComp_assoc]

/-- A composite back along a list is inverse to the composite along it. -/
theorem crossingComp_eventProduct_reverse (hB : ∀ i j : ex, B i j = -B j i)
    {l : List ((ex →₀ ℕ) × PowerSeries k × SignType)} (hl : IsEventSeq l)
    (hσ : ∀ e ∈ l, e.2.2 ≠ 0) :
    crossingComp B (eventProduct B q (l.reverse.map fun e => (e.1, e.2.1, -e.2.2)))
      (eventProduct B q l) = fun _ => 1 := by
  induction l with
  | nil => exact crossingComp_one_left _
  | cons e l ih =>
    rw [List.reverse_cons, List.map_append, eventProduct_append, List.map_singleton, eventProduct,
      eventProduct, eventProduct, crossingComp_one_left, crossingComp_assoc,
      ← crossingComp_assoc _ _ (eventProduct B q l),
      ih (fun x hx => hl x (List.mem_cons_of_mem e hx))
        (fun x hx => hσ x (List.mem_cons_of_mem e hx)), crossingComp_one_right,
      crossingComp_wallAutomorphism_neg hB q (hl e List.mem_cons_self).1
        (hl e List.mem_cons_self).2 (hσ e List.mem_cons_self)]

/-- A crossing of a degree that is not below `ν` acts trivially below `ν`. -/
theorem coeff_wallAutomorphism_of_not_le (q : kˣ) {n ν : ex →₀ ℕ} (hn : n ≠ 0) (hnν : ¬n ≤ ν)
    {f : PowerSeries k} (hf : PowerSeries.constantCoeff f = 1) (σ : SignType) (m : ι → ℤ)
    {μ : ex →₀ ℕ} (hμ : μ ≤ ν) :
    MvPowerSeries.coeff μ (wallAutomorphism q n f σ m) = if μ = 0 then 1 else 0 := by
  split_ifs with h
  · rw [h]
    exact coeff_wallAutomorphism_zero q hn hf σ m
  · refine coeff_monomialAutomorphism_eq_zero q n _ m fun j hj => ?_
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact h (by rw [hj, zero_smul])
    · exact hnν (le_trans (Finsupp.le_def.2 fun i => by
        simpa using Nat.le_mul_of_pos_left (n i) hj0) (hj ▸ hμ))

/-- Below `ν` a composite only depends on the crossings of degrees below `ν`. -/
theorem coeff_eventProduct_filter (q : kˣ) (P : (ex →₀ ℕ) → Bool) {ν : ex →₀ ℕ}
    {l : List ((ex →₀ ℕ) × PowerSeries k × SignType)} (hl : IsEventSeq l)
    (hP : ∀ e ∈ l, e.1 ≤ ν → P e.1 = true) (m : ι → ℤ) {μ : ex →₀ ℕ} (hμ : μ ≤ ν) :
    MvPowerSeries.coeff μ (eventProduct B q (l.filter fun e => P e.1) m) =
      MvPowerSeries.coeff μ (eventProduct B q l m) := by
  induction l generalizing m μ with
  | nil => rfl
  | cons e l ih =>
    have ih' := fun m (μ : ex →₀ ℕ) (hμ : μ ≤ ν) =>
      ih (fun x hx => hl x (List.mem_cons_of_mem e hx))
        (fun x hx => hP x (List.mem_cons_of_mem e hx)) m hμ
    rw [List.filter_cons, eventProduct, coeff_crossingComp]
    split_ifs with he
    · rw [eventProduct, coeff_crossingComp]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [ih' _ p.2 (le_trans ((mem_antidiagonal.1 hp).symm ▸ le_add_self) hμ)]
    · have hne : ¬e.1 ≤ ν := fun h => he (hP e List.mem_cons_self h)
      rw [Finset.sum_eq_single (0, μ)]
      · rw [coeff_wallAutomorphism_zero q (hl e List.mem_cons_self).1
          (hl e List.mem_cons_self).2, one_mul, wallExponent_zero, add_zero, ih' m μ hμ]
      · intro p hp hne'
        rw [coeff_wallAutomorphism_of_not_le q (hl e List.mem_cons_self).1 hne
          (hl e List.mem_cons_self).2 _ _ (le_trans ((mem_antidiagonal.1 hp).symm ▸ le_self_add) hμ),
          if_neg fun h0 => hne' (Prod.ext h0 (by simpa [h0] using mem_antidiagonal.1 hp)), zero_mul]
      · simp

omit [DecidableEq ι] in
/-- The crossings of a family along a list of times. -/
theorem isEventSeq_crossingEvent (hF : ∀ n y, PowerSeries.constantCoeff (F n y) = 1)
    {γ : ℝ → ι → ℝ} {N : ℕ} {ts : List ℝ} {n : ℝ → ex →₀ ℕ} (h : IsCrossingTimes γ N ts n) :
    IsEventSeq (ts.map (crossingEvent F γ n)) := fun e he => by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
  exact ⟨ne_zero_of_gcd_eq_one (h.2.1 t ht).2.1, hF _ _⟩

open Classical in
/-- The product of the crossings of a family between two points, coefficient by coefficient along
some generic path between them; the identity between a point and itself. -/
noncomputable def pathTransport (B : Matrix ι ex ℤ) (q : kˣ)
    (F : (ex →₀ ℕ) → (ι → ℝ) → PowerSeries k) (a b : ι → ℝ) : (ι → ℤ) → MvPowerSeries ex k := fun m ν =>
  if a = b then MvPowerSeries.coeff ν 1 else
  if h : ∃ γ, IsGenericPath γ ∧ γ 0 = a ∧ γ 1 = b then
    MvPowerSeries.coeff ν (eventProduct B q
      ((h.choose_spec.1.exists_isCrossingTimes (ex := ex) ν.degree).choose.map
        (crossingEvent F h.choose
          (h.choose_spec.1.exists_isCrossingTimes (ex := ex) ν.degree).choose_spec.choose)) m)
  else MvPowerSeries.coeff ν 1

/-- The transport from a point to itself. -/
theorem pathTransport_self (a : ι → ℝ) : pathTransport B q F a a = fun _ => 1 := by
  funext m
  ext ν
  exact if_pos rfl

namespace IsConsistentFamily

/-- The transport is the product along any generic path, to any degree of crossings. -/
theorem coeff_pathTransport_eq (hF : IsConsistentFamily B q F) {γ : ℝ → ι → ℝ}
    (hγ : IsGenericPath γ) (hne : γ 0 ≠ γ 1) {N : ℕ} {ts : List ℝ} {n : ℝ → ex →₀ ℕ}
    (hts : IsCrossingTimes γ N ts n) {ν : ex →₀ ℕ} (hν : ν.degree ≤ N) (m : ι → ℤ) :
    MvPowerSeries.coeff ν (pathTransport B q F (γ 0) (γ 1) m) =
      MvPowerSeries.coeff ν (eventProduct B q (ts.map (crossingEvent F γ n)) m) := by
  have h : ∃ γ', IsGenericPath γ' ∧ γ' 0 = γ 0 ∧ γ' 1 = γ 1 := ⟨γ, hγ, rfl, rfl⟩
  rw [MvPowerSeries.coeff_apply, pathTransport, if_neg hne, dif_pos h]
  obtain ⟨hγ', h0, h1⟩ := h.choose_spec
  rw [hF.2 _ _ hγ' hγ h0 h1 ν _ _ _ _
    (hγ'.exists_isCrossingTimes (ex := ex) ν.degree).choose_spec.choose_spec (hts.filter hν) m,
    ← coeff_eventProduct_filter q (fun p => decide (p.degree ≤ ν.degree))
      (isEventSeq_crossingEvent hF.1 hts)
      (fun e _ he => decide_eq_true_iff.2 (Finsupp.degree_mono he)) m (le_refl ν), List.filter_map]
  rfl

/-- The transport back is inverse. -/
theorem crossingComp_pathTransport_symm (hB : ∀ i j : ex, B i j = -B j i)
    (hF : IsConsistentFamily B q F) {a b : ι → ℝ} (ha : IsGenericOn 0 a) (hb : IsGenericOn 0 b) :
    crossingComp B (pathTransport B q F b a) (pathTransport B q F a b) = fun _ => 1 := by
  rcases eq_or_ne a b with rfl | hab
  · rw [pathTransport_self, crossingComp_one_left]
  obtain ⟨γ, hγ, h0, h1, -⟩ :=
    exists_isGenericPath_segment hab ha hb isOpen_univ fun _ _ => trivial
  set δ : ℝ → ι → ℝ := fun u => γ (1 + -1 * u) with hδdef
  have hδ : IsGenericPath δ := hγ.comp_affine (by norm_num)
    (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩) (h1 ▸ hb)
    (by simpa [h0] using ha)
  funext m
  ext ν
  obtain ⟨ts, n, hts⟩ := hγ.exists_isCrossingTimes (ex := ex) ν.degree
  have hδts : IsCrossingTimes δ ν.degree (ts.reverse.map fun t => 1 - t) fun t => n (1 - t) := by
    refine ⟨List.pairwise_map.2 ((List.pairwise_reverse.2 hts.1).imp fun hab => by linarith),
      fun t ht => ?_, fun t ht μ hμ0 hμ hz => ?_⟩
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
      obtain ⟨⟨hu0, hu1⟩, hp, hd, hz⟩ := hts.2.1 u (List.mem_reverse.1 hu)
      refine ⟨⟨by linarith, by linarith⟩, by simpa using hp, by simpa using hd, ?_⟩
      simpa [δ, sub_eq_add_neg, add_comm] using hz
    · obtain ⟨hmem, c, hc⟩ := hts.2.2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩ μ hμ0 hμ
        (by simpa [δ, sub_eq_add_neg] using hz)
      exact ⟨List.mem_map.2 ⟨1 - t, List.mem_reverse.2 hmem, by ring⟩, c, hc⟩
  have hlist : (ts.reverse.map fun t => 1 - t).map (crossingEvent F δ fun t => n (1 - t)) =
      (ts.map (crossingEvent F γ n)).reverse.map fun e => (e.1, e.2.1, -e.2.2) := by
    rw [← List.map_reverse, List.map_map, List.map_map]
    refine List.map_congr_left fun t _ => ?_
    have e : (1 : ℝ) + -1 * (1 - t) = t := by ring
    simp only [Function.comp_apply, crossingEvent, δ, hγ.deriv_comp_affine, intPairing_smul_right,
      sub_sub_cancel, e]
    rw [neg_one_mul, Left.sign_neg]
  have e0 : δ 0 = b := by simp [δ, h1]
  have e1 : δ 1 = a := by simp [δ, h0]
  have hinv := congrArg (fun Θ => MvPowerSeries.coeff ν (Θ m))
    (crossingComp_eventProduct_reverse (q := q) hB (isEventSeq_crossingEvent hF.1 hts) fun e he =>
      by obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he; exact hts.sign_ne_zero hγ ht)
  refine Eq.trans ?_ hinv
  rw [coeff_crossingComp, coeff_crossingComp]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← h0, ← h1, hF.coeff_pathTransport_eq hγ (by rw [h0, h1]; exact hab) hts
    (Finsupp.degree_mono ((mem_antidiagonal.1 hp) ▸ le_self_add))]
  congr 1
  rw [h0, h1, ← e0, ← e1, hF.coeff_pathTransport_eq hδ (by rw [e0, e1]; exact hab.symm) hδts
    (Finsupp.degree_mono ((mem_antidiagonal.1 hp) ▸ le_add_self)), hlist]

/-- The transports along a path through a point compose. -/
theorem crossingComp_pathTransport_of_through (hF : IsConsistentFamily B q F) {γ : ℝ → ι → ℝ}
    (hγ : IsGenericPath γ) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hτ : IsGenericOn 0 (γ τ))
    (h0τ : γ 0 ≠ γ τ) (hτ1' : γ τ ≠ γ 1) (h01 : γ 0 ≠ γ 1) :
    crossingComp B (pathTransport B q F (γ τ) (γ 1)) (pathTransport B q F (γ 0) (γ τ)) =
      pathTransport B q F (γ 0) (γ 1) := by
  funext m
  ext ν
  obtain ⟨ts, n, hts⟩ := hγ.exists_isCrossingTimes (ex := ex) ν.degree
  have hnot : τ ∉ ts := fun h => wallNormal_ne_zero (ne_zero_of_gcd_eq_one (hts.2.1 τ h).2.1)
    (hτ.eq_zero (hts.2.1 τ h).2.2.2)
  have hsplit : ts = (ts.filter fun t => t < τ) ++ ts.filter fun t => τ < t := by
    exact eq_filter_append_filter hts.1 hnot
  -- the two halves
  have half : ∀ α β : ℝ, 0 < β → 0 ≤ α → α + β ≤ 1 → IsGenericOn 0 (γ α) →
      IsGenericOn 0 (γ (α + β)) → γ α ≠ γ (α + β) → ∀ μ ≤ ν, ∀ m,
      MvPowerSeries.coeff μ (pathTransport B q F (γ α) (γ (α + β)) m) =
        MvPowerSeries.coeff μ (eventProduct B q
          ((ts.filter fun t => α < t ∧ t < α + β).map (crossingEvent F γ n)) m) := by
    intro α β hβ hα hαβ hga hgb hne μ hμ m
    set δ : ℝ → ι → ℝ := fun u => γ (α + β * u) with hδdef
    have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, α + β * t ∈ Set.Icc (0 : ℝ) 1 := fun t ht =>
      ⟨add_nonneg hα (mul_nonneg hβ.le ht.1),
        le_trans (by nlinarith [ht.2]) hαβ⟩
    have hδ : IsGenericPath δ := hγ.comp_affine hβ.ne' hmem hga hgb
    have hδts : IsCrossingTimes δ ν.degree
        ((ts.filter fun t => α < t ∧ t < α + β).map fun t => (t - α) / β)
        fun t => n (α + β * t) := by
      refine ⟨List.pairwise_map.2 ((hts.1.filter _).imp fun hab =>
        div_lt_div_of_pos_right (by linarith) hβ), fun t ht => ?_, fun t ht μ' hμ0 hμ' hz => ?_⟩
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ht
        rw [List.mem_filter, decide_eq_true_eq] at hu
        obtain ⟨hu, hu0, hu1⟩ := hu
        have e : α + β * ((u - α) / β) = u := by field_simp; ring
        obtain ⟨-, hp, hd, hz⟩ := hts.2.1 u hu
        refine ⟨⟨div_pos (by linarith) hβ, (div_lt_one hβ).2 (by linarith)⟩, ?_, ?_, ?_⟩
        · simp only [e]
          exact hp
        · simp only [e]
          exact hd
        · simp only [δ, e]
          exact hz
      · obtain ⟨hm', c, hc⟩ := hts.2.2 _ (hmem t ht) μ' hμ0 hμ' hz
        refine ⟨List.mem_map.2 ⟨α + β * t, List.mem_filter.2 ⟨hm', decide_eq_true_iff.2 ?_⟩,
          by field_simp; ring⟩, c, hc⟩
        have hne0 : t ≠ 0 := fun h => wallNormal_ne_zero hμ0 (hga.eq_zero (by
          simpa [δ, h] using hz))
        have hne1 : t ≠ 1 := fun h => wallNormal_ne_zero hμ0 (hgb.eq_zero (by
          simpa [δ, h] using hz))
        constructor
        · nlinarith [lt_of_le_of_ne ht.1 hne0.symm]
        · nlinarith [lt_of_le_of_ne ht.2 hne1]
    have e0 : δ 0 = γ α := by simp [δ]
    have e1 : δ 1 = γ (α + β) := by simp [δ]
    rw [← e0, ← e1, hF.coeff_pathTransport_eq hδ (by rw [e0, e1]; exact hne) hδts
      (Finsupp.degree_mono hμ), List.map_map]
    congr 2
    refine List.map_congr_left fun t ht => ?_
    have e : α + β * ((t - α) / β) = t := by field_simp; ring
    simp only [Function.comp_apply, crossingEvent, δ, hγ.deriv_comp_affine, intPairing_smul_right,
      e, sign_mul, sign_pos hβ, one_mul]
  rw [hF.coeff_pathTransport_eq hγ h01 hts le_rfl, coeff_crossingComp]
  conv_rhs => rw [hsplit, List.map_append, eventProduct_append, coeff_crossingComp]
  refine Finset.sum_congr rfl fun p hp => ?_
  have h1 := half 0 τ hτ0 le_rfl (by linarith) hγ.2.2.1 (by rwa [zero_add])
    (by rwa [zero_add]) p.1 ((mem_antidiagonal.1 hp) ▸ le_self_add) m
  have h2 := half τ (1 - τ) (by linarith) hτ0.le (by linarith) hτ
    (by rw [add_sub_cancel]; exact hγ.2.2.2.1) (by rwa [add_sub_cancel]) p.2
    ((mem_antidiagonal.1 hp) ▸ le_add_self) (m + wallExponent B p.1)
  rw [zero_add] at h1
  rw [add_sub_cancel] at h2
  rw [h1, h2]
  have e1 : (ts.filter fun t => 0 < t ∧ t < τ) = ts.filter fun t => t < τ :=
    List.filter_congr fun t ht => by simp [(hts.2.1 t ht).1.1]
  have e2 : (ts.filter fun t => τ < t ∧ t < 1) = ts.filter fun t => τ < t :=
    List.filter_congr fun t ht => by simp [(hts.2.1 t ht).1.2]
  rw [e1, e2]

/-- The transports compose along every triple of points on no rational hyperplane. -/
theorem crossingComp_pathTransport (hB : ∀ i j : ex, B i j = -B j i)
    (hF : IsConsistentFamily B q F) {a b c : ι → ℝ} (ha : IsGenericOn 0 a) (hb : IsGenericOn 0 b)
    (hc : IsGenericOn 0 c) :
    crossingComp B (pathTransport B q F b c) (pathTransport B q F a b) =
      pathTransport B q F a c := by
  rcases eq_or_ne a b with rfl | hab
  · rw [pathTransport_self, crossingComp_one_right]
  rcases eq_or_ne b c with rfl | hbc
  · rw [pathTransport_self, crossingComp_one_left]
  rcases eq_or_ne a c with rfl | hac
  · rw [pathTransport_self, hF.crossingComp_pathTransport_symm hB ha hb]
  have key : ∀ {x y z : ι → ℝ}, x ≠ y → y ≠ z → x ≠ z → IsGenericOn 0 x → IsGenericOn 0 y →
      IsGenericOn 0 z → (∀ l : ℝ, y - x = l • (z - x) → 0 < l ∧ l < 1) →
      crossingComp B (pathTransport B q F y z) (pathTransport B q F x y) =
        pathTransport B q F x z := by
    intro x y z hxy hyz hxz hx hy hz h
    obtain ⟨γ, τ, hγ, hτ0, hτ1, rfl, rfl, rfl⟩ := exists_isGenericPath_through hxz hx hy hz h
    exact hF.crossingComp_pathTransport_of_through hγ hτ0 hτ1 hy hxy hyz hxz
  by_cases h : ∀ l : ℝ, b - a = l • (c - a) → 0 < l ∧ l < 1
  · exact key hab hbc hac ha hb hc h
  push Not at h
  obtain ⟨l, hl, hl'⟩ := h
  have hca : c - a ≠ 0 := sub_ne_zero.2 hac.symm
  have hl0 : l ≠ 0 := fun h0 => hab (by
    rw [h0, zero_smul, sub_eq_zero] at hl
    exact hl.symm)
  have hl1 : l ≠ 1 := fun h1 => hbc (by
    rw [h1, one_smul] at hl
    exact sub_left_injective hl)
  rcases lt_or_gt_of_ne hl0 with hneg | hpos
  · -- `a` is between `b` and `c`
    rw [← key hab.symm hac hbc hb ha hc fun l' hl'' => ?_, ← crossingComp_assoc,
      hF.crossingComp_pathTransport_symm hB ha hb, crossingComp_one_right]
    have e : a - b = -l • (c - a) := by rw [neg_smul, ← hl, neg_sub]
    have e' : c - b = (1 - l) • (c - a) := by rw [sub_smul, one_smul, ← hl]; abel
    rw [e, e', smul_smul] at hl''
    have := smul_left_injective ℝ hca hl''
    constructor <;> nlinarith
  · -- `c` is between `a` and `b`
    have hl1' : 1 < l := lt_of_le_of_ne (hl' hpos) hl1.symm
    rw [← key hac hbc.symm hab ha hc hb fun l' hl'' => ?_, crossingComp_assoc,
      hF.crossingComp_pathTransport_symm hB hc hb, crossingComp_one_left]
    rw [hl, smul_smul] at hl''
    have := smul_left_injective ℝ hca (show (1 : ℝ) • (c - a) = (l' * l) • (c - a) by
      rw [one_smul, ← hl''])
    constructor <;> nlinarith

/-- Between points with the same signs on the degrees below `ν` the transport is trivial below
`ν`. -/
theorem coeff_pathTransport_of_sign (hF : IsConsistentFamily B q F) {a b : ι → ℝ}
    (ha : IsGenericOn 0 a) (hb : IsGenericOn 0 b) {ν : ex →₀ ℕ}
    (hab : ∀ p ≤ ν, p ≠ 0 → 0 < intPairing (wallNormal p) a * intPairing (wallNormal p) b)
    (m : ι → ℤ) {μ : ex →₀ ℕ} (hμ : μ ≤ ν) :
    MvPowerSeries.coeff μ (pathTransport B q F a b m) = if μ = 0 then 1 else 0 := by
  classical
  rw [← MvPowerSeries.coeff_one]
  rcases eq_or_ne a b with rfl | hne
  · rw [pathTransport_self]
  let U : Set (ι → ℝ) := ⋂ p ∈ ((Finset.Iic ν).erase 0 : Finset (ex →₀ ℕ)),
    {z | 0 < intPairing (wallNormal p) a * intPairing (wallNormal p) z}
  have hU : IsOpen U := isOpen_biInter_finset fun p _ =>
    isOpen_lt continuous_const (continuous_const.mul (continuous_intPairing _))
  obtain ⟨γ, hγ, rfl, rfl, hγU⟩ := exists_isGenericPath_segment hne ha hb hU fun t ht => by
    refine Set.mem_iInter₂.2 fun p hp => ?_
    obtain ⟨hp0, hp⟩ := Finset.mem_erase.1 hp
    have h1 := hab p (Finset.mem_Iic.1 hp) hp0
    have h2 : 0 < intPairing (wallNormal p) a * intPairing (wallNormal p) a :=
      mul_self_pos.2 (left_ne_zero_of_mul h1.ne')
    rw [Set.mem_ofPred_eq, intPairing_add_right, intPairing_smul_right, sub_eq_add_neg b a,
      intPairing_add_right, ← neg_one_smul ℝ a, intPairing_smul_right]
    rcases ht.1.eq_or_lt with rfl | h0
    · linarith
    · nlinarith [mul_pos h0 h1, ht.2]
  obtain ⟨ts, n, hts⟩ := hγ.exists_isCrossingTimes (ex := ex) ν.degree
  rw [hF.coeff_pathTransport_eq hγ hne hts (Finsupp.degree_mono hμ),
    ← coeff_eventProduct_filter q (fun p => decide (p ≤ ν)) (isEventSeq_crossingEvent hF.1 hts)
      (fun e _ he => decide_eq_true_iff.2 he) m hμ, List.filter_eq_nil_iff.2 ?_]
  · rfl
  intro e he hle
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
  obtain ⟨⟨h0, h1⟩, hp, -, hz⟩ := hts.2.1 t ht
  have h := Set.mem_iInter₂.1 (hγU t ⟨h0.le, h1.le⟩) (n t)
    (Finset.mem_erase.2 ⟨ne_zero_of_gcd_eq_one hp, Finset.mem_Iic.2 (decide_eq_true_iff.1 hle)⟩)
  rw [Set.mem_ofPred_eq, hz, mul_zero] at h
  exact lt_irrefl _ h

/-- Between the two sides of a generic point of the hyperplane of `n` the transport below `ν` is
the crossing of the series there. -/
theorem coeff_pathTransport_cross (hB : ∀ i j : ex, B i j = -B j i)
    (hF : IsConsistentFamily B q F) {n : ex →₀ ℕ} (hn : Finset.univ.gcd n = 1) {x : ι → ℝ}
    (hx : IsGenericOn (wallNormal n) x) {a b : ι → ℝ} (ha : IsGenericOn 0 a)
    (hb : IsGenericOn 0 b) {σ : SignType} (hσ : σ ≠ 0) {ν : ex →₀ ℕ}
    (hax : ∀ p ≤ ν, p ≠ 0 →
      (intPairing (wallNormal p) x ≠ 0 →
        0 < intPairing (wallNormal p) a * intPairing (wallNormal p) x) ∧
      (intPairing (wallNormal p) x = 0 → SignType.sign (intPairing (wallNormal p) a) = -σ))
    (hbx : ∀ p ≤ ν, p ≠ 0 →
      (intPairing (wallNormal p) x ≠ 0 →
        0 < intPairing (wallNormal p) b * intPairing (wallNormal p) x) ∧
      (intPairing (wallNormal p) x = 0 → SignType.sign (intPairing (wallNormal p) b) = σ))
    (m : ι → ℤ) {μ : ex →₀ ℕ} (hμ : μ ≤ ν) :
    MvPowerSeries.coeff μ (pathTransport B q F a b m) =
      MvPowerSeries.coeff μ (wallAutomorphism q n (F n x) σ m) := by
  classical
  have hn0 := ne_zero_of_gcd_eq_one hn
  let R : (ι → ℤ) → ι → ℝ := fun c => Int.cast ∘ c
  let e : (ι → ℤ) × (ι → ℤ) → ι → ℝ := fun p =>
    intPairing p.1 x • R p.2 - intPairing p.2 x • R p.1
  obtain ⟨w₀, hw₀⟩ :=
    exists_forall_dotProduct_ne_zero ((Set.countable_range R).union (Set.countable_range e))
  have hR : ∀ c : ι → ℤ, c ≠ 0 → R c ≠ 0 := fun c hc h =>
    hc (funext fun i => by simpa [R] using congrFun h i)
  obtain ⟨w, hw, hnw⟩ : ∃ w : ι → ℝ, (∀ c ∈ Set.range R ∪ Set.range e, c ≠ 0 → c ⬝ᵥ w ≠ 0) ∧
      SignType.sign (intPairing (wallNormal n) w) = σ := by
    have h0 : intPairing (wallNormal n) w₀ ≠ 0 :=
      hw₀ _ (Or.inl ⟨_, rfl⟩) (hR _ (wallNormal_ne_zero hn0))
    rcases eq_or_ne (SignType.sign (intPairing (wallNormal n) w₀)) σ with h | h
    · exact ⟨w₀, hw₀, h⟩
    · refine ⟨(-1 : ℝ) • w₀, fun c hc hc0 => ?_, ?_⟩
      · rw [dotProduct_smul, smul_eq_mul]
        exact mul_ne_zero (by norm_num) (hw₀ c hc hc0)
      · rw [intPairing_smul_right, neg_one_mul, Left.sign_neg]
        have h' : SignType.sign (intPairing (wallNormal n) w₀) ≠ 0 := fun h' =>
          h0 (sign_eq_zero_iff.1 h')
        exact (by decide : ∀ σ σ' : SignType, σ ≠ 0 → σ' ≠ σ → σ' ≠ 0 → -σ' = σ) σ _ hσ h h'
  have hcw : ∀ c : ι → ℤ, c ≠ 0 → intPairing c w ≠ 0 := fun c hc =>
    hw (R c) (Or.inl ⟨c, rfl⟩) (hR c hc)
  -- a small scale
  have hev : ∀ᶠ s in nhds (0 : ℝ), ∀ p ∈ (Finset.Iic ν : Finset (ex →₀ ℕ)),
      intPairing (wallNormal p) x ≠ 0 →
        0 < intPairing (wallNormal p) x *
          (intPairing (wallNormal p) x - s * intPairing (wallNormal p) w) ∧
        0 < intPairing (wallNormal p) x *
          (intPairing (wallNormal p) x + s * intPairing (wallNormal p) w) := by
    rw [Filter.eventually_all_finset]
    intro p _
    by_cases hp : intPairing (wallNormal p) x = 0
    · exact Filter.Eventually.of_forall fun s h => absurd hp h
    · refine Filter.Eventually.mono (Filter.Eventually.and ?_ ?_) fun s hs _ => hs
      · exact (isOpen_lt continuous_const (by fun_prop)).mem_nhds
          (by simpa using mul_self_pos.2 hp)
      · exact (isOpen_lt continuous_const (by fun_prop)).mem_nhds
          (by simpa using mul_self_pos.2 hp)
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hev
  have hbad : ((⋃ c ∈ {c : ι → ℤ | c ≠ 0}, {s : ℝ | intPairing c x + s * intPairing c w = 0}) ∪
      ⋃ c ∈ {c : ι → ℤ | c ≠ 0}, {s : ℝ | intPairing c x + s * -intPairing c w = 0}).Countable :=
    ((Set.to_countable _).biUnion fun c hc => countable_setOf_add_mul_eq_zero (hcw c hc)).union
      ((Set.to_countable _).biUnion fun c hc =>
        countable_setOf_add_mul_eq_zero (neg_ne_zero.2 (hcw c hc)))
  obtain ⟨s, hs0, hsδ, hs⟩ := exists_mem_Ioo_notMem hδ hbad
  simp only [Set.mem_union, Set.mem_iUnion, not_or, Set.mem_ofPred_eq, exists_prop, not_exists,
    not_and] at hs
  have hnear := hδs (show dist s 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs0]
    exact hsδ)
  set γ : ℝ → ι → ℝ := fun t => x + ((2 * t - 1) * s) • w with hγdef
  have hpair : ∀ (c : ι → ℤ) t,
      intPairing c (γ t) = intPairing c x + (2 * t - 1) * s * intPairing c w := fun c t => by
    simp only [γ, intPairing_add_right, intPairing_smul_right]
  have hderiv : ∀ t, deriv γ t = (2 * s) • w := fun t => by
    refine HasDerivAt.deriv ?_
    change HasDerivAt (fun t => x + ((2 * t - 1) * s) • w) _ t
    simpa using ((((hasDerivAt_id' t).const_mul (2 : ℝ)).sub_const 1).mul_const s
      |>.smul_const w).const_add x
  have h0gen : IsGenericOn 0 (γ 0) := isGenericOn_zero fun c hc h => hs.2 c hc (by
    rw [hpair] at h
    linarith)
  have h1gen : IsGenericOn 0 (γ 1) := isGenericOn_zero fun c hc h => hs.1 c hc (by
    rw [hpair] at h
    linarith)
  have hγ : IsGenericPath γ := by
    refine ⟨contDiff_const.add (((contDiff_const.mul contDiff_id).sub contDiff_const).mul
      contDiff_const |>.smul contDiff_const), fun t _ h => ?_, h0gen, h1gen,
      fun t _ c hc hct => ⟨?_, ?_⟩⟩
    · rw [hderiv] at h
      have := congrArg (intPairing (wallNormal n)) h
      rw [intPairing_smul_right, show intPairing (wallNormal n) (0 : ι → ℝ) = 0 by
        simp [intPairing]] at this
      exact hcw _ (wallNormal_ne_zero hn0)
        ((mul_eq_zero.1 this).resolve_left (mul_ne_zero two_ne_zero hs0.ne'))
    · rcases eq_or_ne (2 * t - 1) 0 with ht | ht
      · have hγt : γ t = x := by simp [γ, ht]
        rw [hγt] at hct ⊢
        exact hx.of_intPairing_eq_zero hc hct
      · refine ⟨hct, fun d hd => ?_⟩
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
        refine ⟨c i, d i, hi, ?_⟩
        by_contra hne
        rw [hpair] at hct hd
        have hcx : intPairing c x ≠ 0 := fun h => by
          rw [h, zero_add] at hct
          exact mul_ne_zero (mul_ne_zero ht hs0.ne') (hcw c hc) hct
        refine hw (e (c, d)) (Or.inr ⟨_, rfl⟩)
          (fun h => hne (zsmul_eq_zsmul_of_real hcx (sub_eq_zero.1 h))) ?_
        change (intPairing c x • R d - intPairing d x • R c) ⬝ᵥ w = 0
        rw [sub_dotProduct, smul_dotProduct, smul_dotProduct]
        change intPairing c x * intPairing d w - intPairing d x * intPairing c w = 0
        linear_combination intPairing d w * hct - intPairing c w * hd
    · rw [hderiv, intPairing_smul_right]
      exact mul_ne_zero (mul_ne_zero two_ne_zero hs0.ne') (hcw c hc)
  have h01 : γ 0 ≠ γ 1 := fun h => by
    have := congrArg (intPairing (wallNormal n)) h
    rw [hpair, hpair] at this
    exact mul_ne_zero hs0.ne' (hcw _ (wallNormal_ne_zero hn0)) (by linarith)
  -- the signs of the two end points
  have hend : ∀ p ≤ ν, p ≠ 0 →
      0 < intPairing (wallNormal p) a * intPairing (wallNormal p) (γ 0) ∧
      0 < intPairing (wallNormal p) (γ 1) * intPairing (wallNormal p) b := by
    intro p hp hp0
    rw [hpair, hpair]
    by_cases hpx : intPairing (wallNormal p) x = 0
    · obtain ⟨c, rfl⟩ := hx.exists_eq_nsmul hn hpx
      have hc : (0 : ℝ) < c := Nat.cast_pos.2 (Nat.pos_of_ne_zero fun h => hp0 (by simp [h]))
      have hA := (hax _ hp hp0).2 hpx
      have hC := (hbx _ hp hp0).2 hpx
      rw [hpx]
      simp only [wallNormal_nsmul, intPairing_zsmul_left, Int.cast_natCast] at hA hC ⊢
      rw [sign_mul, sign_pos hc, one_mul] at hA hC
      have key : ∀ {A W : ℝ}, SignType.sign A = SignType.sign W → W ≠ 0 → 0 < A * W := by
        intro A W h hW
        rw [← sign_eq_one_iff, sign_mul, h, ← sign_mul, sign_eq_one_iff]
        exact mul_self_pos.2 hW
      have hwn := hcw _ (wallNormal_ne_zero hn0)
      refine ⟨?_, ?_⟩
      · have := key (A := intPairing (wallNormal n) a) (W := -intPairing (wallNormal n) w)
          (by rw [hA, Left.sign_neg, hnw]) (neg_ne_zero.2 hwn)
        nlinarith [mul_pos (mul_pos hc hc) (mul_pos hs0 this)]
      · have := key (A := intPairing (wallNormal n) b) (W := intPairing (wallNormal n) w)
          (by rw [hC, hnw]) hwn
        nlinarith [mul_pos (mul_pos hc hc) (mul_pos hs0 this)]
    · obtain ⟨hA, hC⟩ := hnear p (Finset.mem_Iic.2 hp) hpx
      have h1 := (hax p hp hp0).1 hpx
      have h2 := (hbx p hp hp0).1 hpx
      constructor
      · nlinarith [mul_pos h1 hA, mul_self_pos.2 hpx]
      · nlinarith [mul_pos h2 hC, mul_self_pos.2 hpx]
  rw [← hF.crossingComp_pathTransport hB ha h1gen hb,
    ← hF.crossingComp_pathTransport hB ha h0gen h1gen, coeff_crossingComp,
    Finset.sum_eq_single (μ, 0)]
  rotate_left
  · intro r hr hne
    rw [hF.coeff_pathTransport_of_sign h1gen hb (fun p hp hp0 => (hend p hp hp0).2) _
      (le_trans ((mem_antidiagonal.1 hr) ▸ le_add_self) hμ),
      if_neg fun h => hne (Prod.ext (by simpa [h] using mem_antidiagonal.1 hr) h), mul_zero]
  · simp
  rw [hF.coeff_pathTransport_of_sign h1gen hb (fun p hp hp0 => (hend p hp hp0).2) _ zero_le,
    if_pos rfl, mul_one, coeff_crossingComp, Finset.sum_eq_single (0, μ)]
  rotate_left
  · intro r hr hne
    rw [hF.coeff_pathTransport_of_sign ha h0gen (fun p hp hp0 => (hend p hp hp0).1) _
      (le_trans (le_self_add.trans (mem_antidiagonal.1 hr).le) hμ),
      if_neg fun h => hne (Prod.ext h (by simpa [h] using mem_antidiagonal.1 hr)), zero_mul]
  · simp
  rw [hF.coeff_pathTransport_of_sign ha h0gen (fun p hp hp0 => (hend p hp hp0).1) _ zero_le,
    if_pos rfl, one_mul, wallExponent_zero, add_zero]
  obtain ⟨ts, N, hts⟩ := hγ.exists_isCrossingTimes (ex := ex) ν.degree
  rw [hF.coeff_pathTransport_eq hγ h01 hts (Finsupp.degree_mono hμ),
    ← coeff_eventProduct_filter q (fun p => decide (p ≤ ν)) (isEventSeq_crossingEvent hF.1 hts)
      (fun e _ he => decide_eq_true_iff.2 he) m hμ, List.filter_map]
  have hhalf : ∀ t ∈ ts, N t ≤ ν → t = 1 / 2 ∧ N t = n := by
    intro t ht hle
    obtain ⟨⟨ht0, ht1⟩, hp, -, hz⟩ := hts.2.1 t ht
    have hpx : intPairing (wallNormal (N t)) x = 0 := by
      by_contra hpx
      obtain ⟨hA, hC⟩ := hnear (N t) (Finset.mem_Iic.2 hle) hpx
      rw [hpair] at hz
      have e : intPairing (wallNormal (N t)) x * (intPairing (wallNormal (N t)) x +
          (2 * t - 1) * s * intPairing (wallNormal (N t)) w) = 0 := by rw [hz, mul_zero]
      nlinarith [mul_pos ht0 hC, mul_pos (sub_pos.2 ht1) hA]
    refine ⟨?_, (hx.normal_eq hn hp hpx)⟩
    rw [hpair, hpx, zero_add] at hz
    have := (mul_eq_zero.1 hz).resolve_right
      (hcw _ (wallNormal_ne_zero (ne_zero_of_gcd_eq_one hp)))
    have := (mul_eq_zero.1 this).resolve_right hs0.ne'
    linarith
  have hmid : γ (1 / 2) = x := by simp [γ]
  by_cases hnν : n ≤ ν
  · obtain ⟨hh, c, hc⟩ := hts.2.2 (1 / 2) ⟨by norm_num, by norm_num⟩ n hn0
      (Finsupp.degree_mono hnν) (by rw [hmid]; exact hx.1)
    have hN : N (1 / 2) = n :=
      (eq_of_zsmul_wallNormal (n := N (1 / 2)) (n' := n) (hts.2.1 _ hh).2.1 hn (a := 1)
        (b := (c : ℤ)) one_ne_zero (by rw [one_smul, hc, wallNormal_nsmul])).symm
    have hlist : ts.filter ((fun e : (ex →₀ ℕ) × PowerSeries k × SignType => decide (e.1 ≤ ν)) ∘
        crossingEvent F γ N) = [1 / 2] := by
      refine List.perm_singleton.1 ((List.perm_ext_iff_of_nodup
        ((hts.1.imp fun h => h.ne).filter _) (List.nodup_singleton _)).2 fun t => ?_)
      simp only [List.mem_filter, List.mem_singleton, Function.comp_apply, crossingEvent]
      exact ⟨fun h => (hhalf t h.1 (decide_eq_true_iff.1 h.2)).1,
        fun h => h ▸ ⟨hh, decide_eq_true_iff.2 (hN.le.trans hnν)⟩⟩
    rw [hlist, List.map_singleton, eventProduct, eventProduct, crossingComp_one_left]
    simp only [crossingEvent, hN, hmid, hderiv, intPairing_smul_right, sign_mul, sign_pos hs0,
      sign_pos (two_pos : (0 : ℝ) < 2), one_mul, hnw]
  · rw [List.filter_eq_nil_iff.2 fun t ht hle => hnν (by
      have hle' := decide_eq_true_iff.1 hle
      exact (hhalf t ht hle').2 ▸ hle'), List.map_nil, eventProduct,
      coeff_wallAutomorphism_of_not_le q hn0 hnν (hF.1 n x) σ m hμ, MvPowerSeries.coeff_one]

end IsConsistentFamily

end Cluster
