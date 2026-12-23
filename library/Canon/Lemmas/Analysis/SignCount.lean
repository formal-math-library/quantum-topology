/-
Counting the zeros at which a function changes sign.
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.DiscreteSubset
import Mathlib.Data.Sign.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Signed count of sign changes

A continuous function on an interval that changes sign at each of its zeros has finitely many,
and their signs add up to half the difference of the signs at the two ends.

## Main results

* `exists_finset_zeros_sum_sign`: the count.
-/

open Set Filter Topology

/-- A continuous function without zero on an interval has one sign there. -/
theorem sign_eq_of_forall_ne_zero {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (h : ∀ u ∈ Icc a b, f u ≠ 0) :
    SignType.sign (f a) = SignType.sign (f b) := by
  have ha := h a (left_mem_Icc.2 hab)
  have hb := h b (right_mem_Icc.2 hab)
  rcases ha.lt_or_gt with ha | ha <;> rcases hb.lt_or_gt with hb | hb
  · rw [sign_neg ha, sign_neg hb]
  · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc hab hf ⟨ha.le, hb.le⟩
    exact absurd hu0 (h u hu)
  · obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' hab hf ⟨hb.le, ha.le⟩
    exact absurd hu0 (h u hu)
  · rw [sign_pos ha, sign_pos hb]

/-- **Signed count of zeros.**  If a continuous function on an interval is not zero at the ends
and changes its sign at each zero, in the sense `σ`, then it has finitely many zeros and the
senses add up to half the difference of the signs at the ends. -/
theorem exists_finset_zeros_sum_sign {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Icc a b)) (ha : f a ≠ 0) (hb : f b ≠ 0) (σ : ℝ → ℤ)
    (hz : ∀ u ∈ Ioo a b, f u = 0 → σ u ≠ 0 ∧ (∀ᶠ v in 𝓝[>] u, (SignType.sign (f v) : ℤ) = σ u) ∧
      ∀ᶠ v in 𝓝[<] u, (SignType.sign (f v) : ℤ) = -σ u) :
    ∃ Z : Finset ℝ, (∀ u, u ∈ Z ↔ u ∈ Icc a b ∧ f u = 0) ∧
      2 * ∑ u ∈ Z, σ u = (SignType.sign (f b) : ℤ) - (SignType.sign (f a) : ℤ) := by
  classical
  set S := {u | u ∈ Icc a b ∧ f u = 0}
  have hmem : ∀ u ∈ S, u ∈ Ioo a b := fun u hu =>
    ⟨hu.1.1.lt_of_ne fun h => ha (h ▸ hu.2), hu.1.2.lt_of_ne fun h => hb (h ▸ hu.2)⟩
  have hfin : S.Finite := by
    have hclosed : IsClosed S := hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    refine (isCompact_Icc.of_isClosed_subset hclosed fun u hu => hu.1).finite ?_
    rw [isDiscrete_iff_discreteTopology, discreteTopology_subtype_iff]
    intro u hu
    obtain ⟨hσ, hr, hl⟩ := hz u (hmem u hu) hu.2
    rw [inf_principal_eq_bot, ← nhdsLT_sup_nhdsGT, mem_sup]
    refine ⟨hl.mono fun v hv hvS => hσ ?_, hr.mono fun v hv hvS => hσ ?_⟩
    · simpa [hvS.2] using hv.symm
    · simpa [hvS.2] using hv.symm
  refine ⟨hfin.toFinset, fun u => hfin.mem_toFinset, ?_⟩
  suffices key : ∀ (n : ℕ) (b' : ℝ), a ≤ b' → b' ≤ b → f b' ≠ 0 →
      (hfin.toFinset.filter (· ≤ b')).card = n →
      2 * ∑ u ∈ hfin.toFinset.filter (· ≤ b'), σ u = (SignType.sign (f b') : ℤ) - (SignType.sign (f a) : ℤ) by
    have h := key _ b hab le_rfl hb rfl
    rwa [Finset.filter_true_of_mem fun u hu => ((hfin.mem_toFinset).1 hu).1.2] at h
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro b' hab' hb'b hfb' hn
    set Z := hfin.toFinset.filter (· ≤ b') with hZ
    have hsub : Icc a b' ⊆ Icc a b := Icc_subset_Icc_right hb'b
    rcases Z.eq_empty_or_nonempty with hem | hne
    · rw [hem, Finset.sum_empty, mul_zero]
      have : SignType.sign (f a) = SignType.sign (f b') :=
        sign_eq_of_forall_ne_zero hab' (hf.mono hsub) fun u hu h0 => by
          have : u ∈ Z := Finset.mem_filter.2 ⟨hfin.mem_toFinset.2 ⟨hsub hu, h0⟩, hu.2⟩
          rw [hem] at this
          exact absurd this (Finset.notMem_empty u)
      simp [this]
    · set m := Z.max' hne with hmdef
      obtain ⟨hmS, hmb'⟩ := Finset.mem_filter.1 (Z.max'_mem hne)
      rw [hfin.mem_toFinset] at hmS
      obtain ⟨hσ, hr, hl⟩ := hz m (hmem m hmS) hmS.2
      have hlow : ∀ᶠ v in 𝓝[<] m, a < v ∧ ∀ u ∈ Z, u ≠ m → u < v := by
        refine Eventually.and
          (Filter.mem_of_superset (Ioo_mem_nhdsLT (hmem m hmS).1) fun v hv => hv.1) ?_
        refine (Filter.eventually_all_finset Z).2 fun u hu => ?_
        rcases eq_or_ne u m with rfl | hne'
        · exact .of_forall fun v h => absurd rfl h
        · exact Filter.mem_of_superset (Ioo_mem_nhdsLT ((Z.le_max' u hu).lt_of_ne hne'))
            fun v hv _ => hv.1
      obtain ⟨v, ⟨⟨hav, hvZ⟩, hvs⟩, hvm⟩ :=
        ((hlow.and hl).and eventually_mem_nhdsWithin).exists
      have hvm : v < m := hvm
      have hfv : f v ≠ 0 := fun h0 => hσ (by simpa [h0] using hvs.symm)
      have hsplit : Z = insert m (hfin.toFinset.filter (· ≤ v)) := by
        ext u
        simp only [Finset.mem_insert, hZ, Finset.mem_filter]
        refine ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩
        · rcases eq_or_ne u m with h | h
          exacts [Or.inl h, Or.inr ⟨h1, (hvZ u (Finset.mem_filter.2 ⟨h1, h2⟩) h).le⟩]
        · rintro (rfl | ⟨h1, h2⟩)
          exacts [⟨hfin.mem_toFinset.2 hmS, hmb'⟩, ⟨h1, by linarith⟩]
      have hnot : m ∉ hfin.toFinset.filter (· ≤ v) :=
        fun h => (Finset.mem_filter.1 h).2.not_gt hvm
      have hmb : m < b' := hmb'.lt_of_ne fun h => hfb' (h ▸ hmS.2)
      obtain ⟨w, ⟨hws, hw⟩⟩ := (hr.and (Ioo_mem_nhdsGT hmb)).exists
      have hright : SignType.sign (f w) = SignType.sign (f b') :=
        sign_eq_of_forall_ne_zero hw.2.le
          (hf.mono (Icc_subset_Icc (by linarith [hw.1, (hmem m hmS).1]) hb'b)) fun u hu h0 => by
            have hu' : u ∈ Z := Finset.mem_filter.2
              ⟨hfin.mem_toFinset.2 ⟨⟨by linarith [hu.1, hw.1, (hmem m hmS).1],
                hu.2.trans hb'b⟩, h0⟩, hu.2⟩
            linarith [Z.le_max' u hu', hu.1, hw.1]
      have hcard : (hfin.toFinset.filter (· ≤ v)).card < n := by
        rw [← hn, hsplit, Finset.card_insert_of_notMem hnot]
        omega
      have h := ih _ hcard v hav.le (by linarith) hfv rfl
      have e1 : (SignType.sign (f b') : ℤ) = σ m := by rw [← hright]; exact hws
      have e2 : (SignType.sign (f v) : ℤ) = -σ m := hvs
      rw [hsplit, Finset.sum_insert hnot]
      linarith
