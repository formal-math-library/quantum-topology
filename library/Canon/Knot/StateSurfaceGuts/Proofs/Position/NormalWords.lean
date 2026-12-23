/-
The words of side curves without a direct crossing back.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalSideCurve
import Canon.Knot.StateSurfaceGuts.Proofs.Position.Word

/-!
# Words of side curves

A side curve meets the middle discs at isolated times, each time through a slab.  When it never
crosses a disc back directly, the word of any stretch of it has a letter for each meeting.

## Main results

* `SkeinStructure.Guts.IsSideCurve.finite_crossings`: finitely many meetings in bounded time.
* `SkeinStructure.Guts.IsSideCurve.length_word_eq`: the word of a stretch has full length.
-/

open Set Topology Metric Filter
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts.IsSideCurve

open DiscSystem

variable {X : Type*} [TopologicalSpace X] [T2Space X] {P T : Set X} {γ : ℝ → X} {J : Set ℝ}
  {m : ℕ} {D : DiscSystem P m}

omit [T2Space X] in
/-- A meeting time has a crossing interval about it, with the meeting in its middle. -/
theorem exists_interval_of_mem_middle (hγ : IsSideCurve P T γ J) (hk : ∀ i, D.sides i ≠ 0)
    (hwid : ∀ (i : Fin m) (z : closedBall (0 : ℂ) 1) (t : ℝ), ‖(z : ℂ)‖ = 1 → |t| ≤ 1 →
      (D.slab i (z, t) ∈ T ↔ D.slab i (z, 0) ∈ T))
    {r : ℝ} (hr : r ∈ J) (hm : γ r ∈ D.middle) :
    ∃ (i : Fin m) (z : closedBall (0 : ℂ) 1) (d : Bool) (τ : ℝ → ℝ),
      D.IsCrossingInterval γ J i z d τ ∧ τ 0 = r := by
  obtain ⟨i, ⟨z, u⟩, hu, he⟩ := mem_iUnion.1 hm
  obtain rfl : u = 0 := hu
  obtain ⟨d, τ, hτ, hτr⟩ := hγ.exists_crossingInterval hk hwid hr
    (show (0 : ℝ) ∈ Icc (-1 : ℝ) 1 from ⟨by norm_num, by norm_num⟩) he.symm
  exact ⟨i, z, d, τ, hτ, by simpa using hτr⟩

omit [T2Space X] in
/-- Near a meeting time there is no other. -/
theorem eventually_eq_of_mem_middle (hγ : IsSideCurve P T γ J) (hk : ∀ i, D.sides i ≠ 0)
    (hwid : ∀ (i : Fin m) (z : closedBall (0 : ℂ) 1) (t : ℝ), ‖(z : ℂ)‖ = 1 → |t| ≤ 1 →
      (D.slab i (z, t) ∈ T ↔ D.slab i (z, 0) ∈ T))
    {r : ℝ} (hr : r ∈ J) (hm : γ r ∈ D.middle) : ∀ᶠ r' in 𝓝 r, γ r' ∈ D.middle → r' = r := by
  obtain ⟨i, z, d, τ, hτ, rfl⟩ := hγ.exists_interval_of_mem_middle hk hwid hr hm
  obtain ⟨hc, hmono, -, -, -⟩ := id hτ
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  filter_upwards [Ioo_mem_nhds (hmono (left_mem_Icc.2 (by norm_num)) h0 (by norm_num))
    (hmono h0 (right_mem_Icc.2 (by norm_num)) one_pos)] with r' hr' hm'
  obtain ⟨u, hu, rfl⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hc
    (Ioo_subset_Icc_self hr')
  rw [eq_of_mem_middle hτ hu hm']

/-- A side curve meets the middle discs finitely often in bounded time. -/
theorem finite_crossings (hγ : IsSideCurve P T γ J) (hk : ∀ i, D.sides i ≠ 0)
    (hwid : ∀ (i : Fin m) (z : closedBall (0 : ℂ) 1) (t : ℝ), ‖(z : ℂ)‖ = 1 → |t| ≤ 1 →
      (D.slab i (z, t) ∈ T ↔ D.slab i (z, 0) ∈ T))
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) : {r ∈ Icc s t | γ r ∈ D.middle}.Finite := by
  have hsub : Icc s t ⊆ J := hγ.ordConnected.out hs ht
  have hcl : IsClosed {r ∈ Icc s t | γ r ∈ D.middle} :=
    (hγ.continuousOn.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc D.isClosed_middle
  refine (isCompact_Icc.of_isClosed_subset hcl fun r hr => hr.1).finite
    (isDiscrete_iff_nhdsNE.2 fun r hr => ?_)
  rw [← empty_mem_iff_bot, mem_inf_principal]
  filter_upwards [(hγ.eventually_eq_of_mem_middle hk hwid (hsub hr.1) hr.2).filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with r' h hne hS
  exact hne (h hS.2)

/-- **Words without cancellation.** Where a side curve never crosses a disc back directly, the
word of a stretch of it between points off the middle discs has a letter for each meeting. -/
theorem length_word_eq (hγ : IsSideCurve P T γ J) (hk : ∀ i, D.sides i ≠ 0)
    (hwid : ∀ (i : Fin m) (z : closedBall (0 : ℂ) 1) (t : ℝ), ‖(z : ℂ)‖ = 1 → |t| ≤ 1 →
      (D.slab i (z, t) ∈ T ↔ D.slab i (z, 0) ∈ T))
    (hback : ∀ (i : Fin m) (z₁ z₂ : closedBall (0 : ℂ) 1) (d : Bool) (τ₁ τ₂ : ℝ → ℝ),
      D.IsCrossingInterval γ J i z₁ d τ₁ → D.IsCrossingInterval γ J i z₂ (!d) τ₂ →
      τ₁ 0 < τ₂ 0 → ∃ r ∈ Ioo (τ₁ 0) (τ₂ 0), γ r ∈ D.middle)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : s < t) (hsm : γ s ∉ D.middle)
    (htm : γ t ∉ D.middle) {x y : X} (δ : Path x y)
    (hδ : ∀ u : I, δ u = γ (s + (u : ℝ) * (t - s))) :
    (D.word δ).toWord.length = {r ∈ Icc s t | γ r ∈ D.middle}.ncard := by
  have hfin := hγ.finite_crossings (D := D) hk hwid hs ht
  set F := hfin.toFinset with hF
  have hmemF : ∀ {r}, r ∈ F ↔ r ∈ Icc s t ∧ γ r ∈ D.middle := fun {r} => hfin.mem_toFinset
  set n := F.card
  rw [ncard_eq_toFinset_card _ hfin, ← hF]
  let e : Fin n ↪o ℝ := F.orderEmbOfFin rfl
  have he : ∀ k, e k ∈ Icc s t ∧ γ (e k) ∈ D.middle := fun k =>
    hmemF.1 (F.orderEmbOfFin_mem rfl k)
  have hlt : ∀ k, s < e k ∧ e k < t := fun k =>
    ⟨(he k).1.1.lt_of_ne fun h => hsm (h ▸ (he k).2),
      (he k).1.2.lt_of_ne fun h => htm (h ▸ (he k).2)⟩
  choose i z d τ hτ hτ0 using fun k => hγ.exists_interval_of_mem_middle hk hwid
    (hγ.ordConnected.out hs ht (he k).1) (he k).2
  have hpos : 0 < t - s := sub_pos.2 hst
  let u : Fin n → I := fun k => ⟨(e k - s) / (t - s), div_nonneg (by linarith [hlt k]) hpos.le,
    (div_le_one hpos).2 (by linarith [hlt k])⟩
  have hu : ∀ k, s + (u k : ℝ) * (t - s) = e k := fun k => by
    show s + (e k - s) / (t - s) * (t - s) = e k
    rw [div_mul_cancel₀ _ hpos.ne']
    ring
  have hmid : ∀ v, δ v ∈ D.middle → v ∈ range u := fun v hv => by
    rw [hδ] at hv
    have hmem : s + (v : ℝ) * (t - s) ∈ F :=
      hmemF.2 ⟨⟨by nlinarith [v.2.1], by nlinarith [v.2.2]⟩, hv⟩
    obtain ⟨k, hk'⟩ : ∃ k, e k = s + (v : ℝ) * (t - s) := by
      have := (Finset.range_orderEmbOfFin F rfl).superset (Finset.mem_coe.2 hmem)
      exact this
    refine ⟨k, Subtype.ext ?_⟩
    show (e k - s) / (t - s) = v
    rw [hk', add_sub_cancel_left, mul_div_cancel_right₀ _ hpos.ne']
  have hl : ∀ k, D.CrossesAt δ (i k, d k) (u k) := fun k => by
    obtain ⟨hc, hmono, -, -, hγτ⟩ := id (hτ k)
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hl1 : τ k (-1) < e k := hτ0 k ▸ hmono (left_mem_Icc.2 (by norm_num)) h0 (by norm_num)
    have hr1 : e k < τ k 1 := hτ0 k ▸ hmono h0 (right_mem_Icc.2 (by norm_num)) one_pos
    have hh : height (d k) * height (d k) = 1 := by cases d k <;> simp [height]
    have hev : ∀ᶠ v : I in 𝓝 (u k), s + (v : ℝ) * (t - s) ∈ Ioo (τ k (-1)) (τ k 1) := by
      have hcont : Continuous fun v : I => s + (v : ℝ) * (t - s) := by fun_prop
      exact hcont.continuousAt.eventually_mem (Ioo_mem_nhds (by rw [hu]; exact hl1)
        (by rw [hu]; exact hr1))
    refine ⟨?_, ?_, ?_⟩
    · rw [hδ, hu, ← hτ0 k, hγτ 0 h0]
      exact mem_range_self _
    · filter_upwards [hev.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with v hv hvu
      obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hc
        (Ioo_subset_Icc_self hv)
      refine ⟨(z k, height (d k) * w), ?_, by rw [hδ, ← hwe, hγτ w hw]⟩
      show 0 < height (d k) * (height (d k) * w)
      rw [← mul_assoc, hh, one_mul]
      refine (hmono.lt_iff_lt h0 hw).1 ?_
      rw [hτ0, hwe, ← hu k]
      nlinarith [show (u k : ℝ) < v from hvu]
    · filter_upwards [hev.filter_mono nhdsWithin_le_nhds, eventually_mem_nhdsWithin] with v hv hvu
      obtain ⟨w, hw, hwe⟩ := intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hc
        (Ioo_subset_Icc_self hv)
      refine ⟨(z k, height (d k) * w), ?_, by rw [hδ, ← hwe, hγτ w hw]⟩
      show height (d k) * (height (d k) * w) < 0
      rw [← mul_assoc, hh, one_mul]
      refine (hmono.lt_iff_lt hw h0).1 ?_
      rw [hτ0, hwe, ← hu k]
      nlinarith [show (v : ℝ) < u k from hvu]
  have hsm' : StrictMono u := fun k k' h => by
    show (e k - s) / (t - s) < (e k' - s) / (t - s)
    exact div_lt_div_of_pos_right (by linarith [e.strictMono h]) hpos
  rw [D.word_eq_mk_of_crossesAt hsm' (fun k => div_pos (by linarith [hlt k]) hpos)
    (fun k => (div_lt_one hpos).2 (by linarith [hlt k])) (fun k => (i k, d k)) hmid hl]
  refine (length_word_eq_iff fun k => (i k, d k)).2 fun j hj hij => ?_
  by_contra hd
  set k : Fin n := ⟨j, by omega⟩
  set k' : Fin n := ⟨j + 1, hj⟩
  have hd' : d k' = !(d k) := by
    revert hd
    show ¬ d k = d k' → _
    cases d k <;> cases d k' <;> simp
  obtain ⟨r, hr, hrm⟩ := hback (i k) (z k) (z k') (d k) (τ k) (τ k') (hτ k)
    (by
      have h := hτ k'
      rwa [hd', show i k' = i k from hij.symm] at h)
    (by rw [hτ0, hτ0]; exact e.strictMono (show k < k' from Nat.lt_succ_self j))
  rw [hτ0, hτ0] at hr
  obtain ⟨v, hv⟩ : ∃ v, e v = r := (Finset.range_orderEmbOfFin F rfl).superset
    (Finset.mem_coe.2 (hmemF.2 ⟨⟨by linarith [hlt k, hr.1], by linarith [hlt k', hr.2]⟩, hrm⟩))
  rw [← hv, mem_Ioo, e.lt_iff_lt, e.lt_iff_lt] at hr
  exact absurd (show (j : ℕ) < v from hr.1) (Nat.not_lt.2 (Nat.le_of_lt_succ hr.2))

end SkeinStructure.Guts.IsSideCurve

end
