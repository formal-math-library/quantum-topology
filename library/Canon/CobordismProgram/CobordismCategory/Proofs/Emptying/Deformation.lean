import Canon.CobordismProgram.CobordismCategory.Proofs.Emptying.Insertion
import Canon.CobordismProgram.CobordismCategory.Proofs.Emptying.NullBordant
import Canon.CobordismProgram.CobordismCategory.Proofs.Emptying.Squeeze
import Mathlib.Order.Interval.Set.Infinite

/-!
# Emptying levels of a family of members joined to the empty one

A sliced family over a compact convex set of parameters whose members are joined to the empty
member deforms to one each of whose members has a level with no point over the closed unit ball.
In finitely many disjoint slabs, off finitely many levels which are already empty on a given set
of parameters, the family is squeezed to products, and long bordisms of the products to the empty
member are inserted.

## Main definitions

* `CobordismProgram.Emptying.IsEmptyOver`: a level with no point over the closed unit ball.

## Main results

* `CobordismProgram.Emptying.IsSliced.exists_deformation`: the deformation.
-/

open Set Filter Metric
open CobordismProgram.Submanifolds
open scoped Topology InnerProductSpace

noncomputable section

namespace CobordismProgram.Emptying

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : FieldKind E} {d : ℕ} {Y : Submodule ℝ E} {η τ : E}

/-- The member has no point at height `a` over the closed unit ball of the directions of `Y`
orthogonal to `τ`. -/
def IsEmptyOver (Y : Submodule ℝ E) (τ : E) (a : ℝ) (μ : Member D) : Prop :=
  ∀ e ∈ carrier μ, ⟪τ, e⟫_ℝ = a → 1 < ‖Y.starProjection e - a • τ‖

/-- An empty level stays empty for nearby parameters. -/
theorem IsSliced.eventually_isEmptyOver {P : Type} [TopologicalSpace P] {v : P → Member D}
    (hv : IsSliced D d Y v) (hτ : ‖τ‖ = 1) {a : ℝ} {s₀ : P} (h : IsEmptyOver Y τ a (v s₀)) :
    ∀ᶠ s in 𝓝 s₀, IsEmptyOver Y τ a (v s) := by
  obtain ⟨K, hK, hev⟩ := hv.exists_nhds_isCompact s₀ (1 + |a|)
  let S : Set E := {e | ⟪τ, e⟫_ℝ = a} ∩ {e | ‖Y.starProjection e - a • τ‖ ≤ 1}
  have hS : IsClosed S := (isClosed_eq (continuous_const.inner continuous_id)
      continuous_const).inter
    (isClosed_le (Y.starProjection.continuous.sub continuous_const).norm continuous_const)
  have h₁ : ∀ᶠ s in 𝓝 s₀, ∀ e ∈ K ∩ S, e ∉ carrier (v s) :=
    (hK.inter_right hS).eventually_forall_of_forall_eventually fun e he ↦
      (hv.isClosed_familyGraph.preimage continuous_swap).isOpen_compl.mem_nhds
        fun h' ↦ not_le.2 (h e h' he.2.1) he.2.2
  filter_upwards [h₁, hev] with s hs hsK e he hea
  by_contra hle
  rw [not_lt] at hle
  refine hs e ⟨hsK e he ?_, hea, hle⟩ he
  calc ‖Y.starProjection e‖ = ‖(Y.starProjection e - a • τ) + a • τ‖ := by rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ 1 + |a| := by rw [norm_smul, hτ, mul_one, Real.norm_eq_abs]; linarith

section Congr

variable {a δ : ℝ} {z : E} {μ μ' : Member D}

omit [FiniteDimensional ℝ E] in
/-- Members which agree near a height have the same tangent spaces at this height. -/
theorem tangentSpan_congr_of_eqOn_slab (hδ : 0 < δ)
    (h : ∀ e, |⟪τ, e⟫_ℝ - a| < δ → μ e = μ' e) {e : E} (he : ⟪τ, e⟫_ℝ = a) :
    tangentSpan (carrier μ) e = tangentSpan (carrier μ') e := by
  refine congrArg (Submodule.span ℝ) (tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2
    (eventuallyEq_set.2 ?_)))
  have hc : ContinuousAt (fun x ↦ |⟪τ, x⟫_ℝ - a|) e :=
    ((continuous_const.inner continuous_id).sub continuous_const).abs.continuousAt
  filter_upwards [hc.eventually (eventually_lt_nhds (by simpa [he] using hδ))] with x hx
  simp only [carrier, mem_ofPred_eq, h x hx]

/-- Regularity at a point depends only on the member near its height. -/
theorem IsRegular.congr_slab (hτY : τ ∈ Y) (hz : ⟪τ, z⟫_ℝ = a) (hδ : 0 < δ)
    (h : ∀ e, |⟪τ, e⟫_ℝ - a| < δ → μ e = μ' e) (hreg : IsRegular Y z μ) : IsRegular Y z μ' := by
  intro e he hez
  have hea : ⟪τ, e⟫_ℝ = a := by
    rw [← hz, ← hez, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 hτY]
  rw [← tangentSpan_congr_of_eqOn_slab hδ h hea]
  refine hreg e ?_ hez
  simpa only [carrier, mem_ofPred_eq, h e (by simpa [hea] using hδ)] using he

/-- The flattened member depends only on the member near the height. -/
theorem flatten_congr_slab (hτY : τ ∈ Y) (hz : ⟪τ, z⟫_ℝ = a) (hδ : 0 < δ)
    (h : ∀ e, |⟪τ, e⟫_ℝ - a| < δ → μ e = μ' e) : flatten Y z μ = flatten Y z μ' := by
  have hg : ∀ e, ⟪τ, e - Y.starProjection e + z⟫_ℝ = a := fun e ↦ by
    rw [inner_add_right, hz, inner_sub_right, ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.2 hτY, sub_self, zero_add]
  have hμ : ∀ e, μ (e - Y.starProjection e + z) = μ' (e - Y.starProjection e + z) :=
    fun e ↦ h _ (by simpa [hg e] using hδ)
  have hpre : (fun e ↦ e - Y.starProjection e + z) ⁻¹' carrier μ =
      (fun e ↦ e - Y.starProjection e + z) ⁻¹' carrier μ' := by
    ext e
    simp only [mem_preimage, carrier, mem_ofPred_eq, hμ e]
  funext e
  by_cases he : e ∈ (fun e ↦ e - Y.starProjection e + z) ⁻¹' carrier μ'
  · rw [flatten, flatten, transfer_of_mem he, transfer_of_mem (hpre ▸ he), hpre, hμ e,
      tangentSpan_congr_of_eqOn_slab hδ h (hg e)]
  · simp only [flatten, transfer, if_neg he, if_neg (hpre ▸ he)]

end Congr

/-- A ramp which is `1` up to `r` and `0` from `R` on. -/
def ramp (r R t : ℝ) : ℝ := max 0 (min 1 ((R - t) / (R - r)))

/-- The ramp is continuous. -/
theorem continuous_ramp (r R : ℝ) : Continuous (ramp r R) := by
  unfold ramp
  fun_prop

/-- The ramp has values in the unit interval. -/
theorem ramp_mem_Icc (r R t : ℝ) : ramp r R t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- The ramp is one up to its first end. -/
theorem ramp_eq_one {r R t : ℝ} (h : r < R) (ht : t ≤ r) : ramp r R t = 1 := by
  have h₁ : 1 ≤ (R - t) / (R - r) := (one_le_div (by linarith)).2 (by linarith)
  rw [ramp, min_eq_left h₁, max_eq_right zero_le_one]

/-- The ramp vanishes from its second end on. -/
theorem lt_of_ramp_ne_zero {r R t : ℝ} (h : r < R) (ht : ramp r R t ≠ 0) : t < R := by
  by_contra hle
  refine ht (max_eq_left ((min_le_right _ _).trans ?_))
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {C : Set F}

/-- A retraction of a convex set into a closed ball around one of its points. -/
theorem exists_retraction_closedBall (hC : Convex ℝ C) (s₀ : C) {r : ℝ} (hr : 0 < r) :
    ∃ ρ : C(C, C), (∀ s, dist s s₀ ≤ r → ρ s = s) ∧ ∀ s, dist (ρ s) s₀ ≤ r := by
  let c : C → ℝ := fun s ↦ r / max r ‖(s : F) - s₀‖
  have hpos : ∀ s : C, 0 < max r ‖(s : F) - s₀‖ := fun s ↦ hr.trans_le (le_max_left _ _)
  have hc : ∀ s, c s ∈ Icc (0 : ℝ) 1 := fun s ↦
    ⟨(div_pos hr (hpos s)).le, (div_le_one (hpos s)).2 (le_max_left _ _)⟩
  have hmem : ∀ s : C, (s₀ : F) + c s • ((s : F) - s₀) ∈ C := fun s ↦
    hC.add_smul_sub_mem s₀.2 s.2 (hc s)
  refine ⟨⟨fun s ↦ ⟨_, hmem s⟩, Continuous.subtype_mk (continuous_const.add
    ((continuous_const.div (by fun_prop) fun s ↦ (hpos s).ne').smul (by fun_prop))) _⟩,
      fun s hs ↦ Subtype.ext ?_, fun s ↦ ?_⟩
  · rw [Subtype.dist_eq, dist_eq_norm] at hs
    show (s₀ : F) + (r / max r ‖(s : F) - s₀‖) • ((s : F) - s₀) = s
    rw [max_eq_left hs, div_self hr.ne', one_smul, add_sub_cancel]
  · rw [Subtype.dist_eq, dist_eq_norm]
    show ‖(s₀ : F) + c s • ((s : F) - s₀) - s₀‖ ≤ r
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hc s).1]
    show r / max r ‖(s : F) - s₀‖ * ‖(s : F) - s₀‖ ≤ r
    rw [div_mul_eq_mul_div, div_le_iff₀ (hpos s)]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le

/-- A family over a compact convex set of members joined to the empty one deforms to one with
empty levels, keeping empty levels on a given closed set of parameters. -/
theorem IsSliced.exists_deformation {v : C → Member D} (hv : IsSliced D d Y v) (hC : Convex ℝ C)
    (hCc : IsCompact C) (hηY : η ∈ Y) (hη : ‖η‖ = 1) (hτY : τ ∈ Y) (hτ : ‖τ‖ = 1)
    (hτη : ⟪τ, η⟫_ℝ = 0)
    (hnull : ∀ s, ∃ γ : unitInterval → Member D,
      IsSliced D d Y γ ∧ γ 0 = v s ∧ γ 1 = emptyMember D)
    {B : Set C} (hB : IsClosed B) (hBe : ∀ s ∈ B, ∃ a, IsEmptyOver Y τ a (v s)) :
    ∃ W : C × unitInterval → Member D, IsSliced D d Y W ∧ (∀ s, W (s, 0) = v s) ∧
      (∀ s, ∃ a, IsEmptyOver Y τ a (W (s, 1))) ∧
      ∀ s ∈ B, ∀ t, ∃ a, IsEmptyOver Y τ a (W (s, t)) := by
  classical
  have : CompactSpace C := isCompact_iff_compactSpace.1 hCc
  -- finitely many levels empty on the given set
  choose lev hlev using hBe
  obtain ⟨tb, htb⟩ := hB.isCompact.elim_finite_subcover
    (fun b : B ↦ interior {s | IsEmptyOver Y τ (lev b.1 b.2) (v s)}) (fun _ ↦ isOpen_interior)
    fun s hs ↦ mem_iUnion.2 ⟨⟨s, hs⟩, mem_interior_iff_mem_nhds.2
      (hv.eventually_isEmptyOver hτ (hlev s hs))⟩
  set bad : Finset ℝ := tb.image fun b ↦ lev b.1 b.2 with hbad
  have hbadB : ∀ s ∈ B, ∃ b ∈ bad, IsEmptyOver Y τ b (v s) := fun s hs ↦ by
    obtain ⟨b, hb, hsb⟩ := mem_iUnion₂.1 (htb hs)
    exact ⟨_, Finset.mem_image_of_mem _ hb, (interior_subset hsb :)⟩
  -- null bordant fibres near each parameter
  have hloc : ∀ s : C, ∃ z₀ ∈ Y, ∃ ε > 0, ∀ z ∈ Y, dist z z₀ < ε →
      (∀ s', dist s' s < ε → IsRegular Y z (v s')) ∧
        ∀ {P' : Type} [TopologicalSpace P'] (φ : C(P', C)), (∀ x, dist (φ x) s < ε) →
          IsBordant D d Y η (fun x ↦ Emptying.flatten Y z (v (φ x))) fun _ ↦ emptyMember D := by
    intro s
    obtain ⟨z₀, hz₀, -, hreg⟩ := exists_isRegular_dist_lt hv.isFamily s Y Y.zero_mem one_pos
    obtain ⟨γ, hγ, hγ₀, hγ₁⟩ := hnull s
    obtain ⟨ε, hε, h⟩ :=
      hv.exists_isBordant_empty_near hC hηY hη hτY hτ hτη s hγ hγ₀ hγ₁ hz₀ hreg
    exact ⟨z₀, hz₀, ε, hε, h⟩
  choose z₀ hz₀ ε hε hz using hloc
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover (fun s ↦ ball s (ε s / 3))
    (fun s ↦ isOpen_ball) fun s _ ↦ mem_iUnion.2 ⟨s, mem_ball_self (by linarith [hε s])⟩
  -- distinct levels off the bad ones
  obtain ⟨lvl, hlvl, hinj⟩ : ∃ lvl : C → ℝ, (∀ j ∈ J, |lvl j - ⟪τ, z₀ j⟫_ℝ| < ε j / 2 ∧
      lvl j ∉ bad) ∧ InjOn lvl J := by
    suffices ∀ S : Finset C, ∃ lvl : C → ℝ, (∀ j ∈ S, |lvl j - ⟪τ, z₀ j⟫_ℝ| < ε j / 2 ∧
        lvl j ∉ bad) ∧ InjOn lvl S from this J
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨0, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩
    | insert j S hj ih =>
      obtain ⟨lvl, h₁, h₂⟩ := ih
      obtain ⟨x, hx, hxn⟩ := ((Ioo_infinite (show ⟪τ, z₀ j⟫_ℝ - ε j / 2 < ⟪τ, z₀ j⟫_ℝ + ε j / 2 by
        linarith [hε j])).sdiff (bad ∪ S.image lvl).finite_toSet).nonempty
      rw [Finset.mem_coe, Finset.mem_union, not_or] at hxn
      refine ⟨Function.update lvl j x, fun i hi ↦ ?_, ?_⟩
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [Function.update_self]
          exact ⟨abs_lt.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩, hxn.1⟩
        · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
          exact h₁ i hi
      · rw [Finset.coe_insert, injOn_insert (by simpa using hj)]
        have heq : ∀ i ∈ (S : Set C), Function.update lvl j x i = lvl i := fun i hi ↦
          Function.update_of_ne (ne_of_mem_of_not_mem (Finset.mem_coe.1 hi) hj) _ _
        refine ⟨h₂.congr fun i hi ↦ (heq i hi).symm, ?_⟩
        rintro ⟨i, hi, hix⟩
        rw [Function.update_self, heq i hi] at hix
        exact hxn.2 (Finset.mem_image.2 ⟨i, hi, hix⟩)
  -- the width
  obtain ⟨δ, hδ, hwidth⟩ : ∃ δ > 0, (∀ j ∈ J, δ < ε j / 2) ∧
      (∀ j ∈ J, ∀ b ∈ bad, δ < |lvl j - b|) ∧
        ∀ j ∈ J, ∀ i ∈ J, i ≠ j → 2 * δ < |lvl j - lvl i| := by
    have hev : ∀ {c : ℝ}, 0 < c → ∀ᶠ δ : ℝ in 𝓝[>] 0, δ < c := fun hc ↦
      (eventually_lt_nhds hc).filter_mono nhdsWithin_le_nhds
    have h₁ : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ (∀ j ∈ J, δ < ε j / 2) ∧
        (∀ j ∈ J, ∀ b ∈ bad, δ < |lvl j - b|) ∧
          ∀ j ∈ J, ∀ i ∈ J, i ≠ j → 2 * δ < |lvl j - lvl i| := by
      refine (eventually_mem_nhdsWithin (a := (0 : ℝ))).and ((Finset.eventually_all J).2 ?_ |>.and
        (((Finset.eventually_all J).2 ?_).and ((Finset.eventually_all J).2 ?_)))
      · exact fun j _ ↦ hev (by linarith [hε j])
      · exact fun j hj ↦ (Finset.eventually_all bad).2 fun b hb ↦
          hev (abs_pos.2 (sub_ne_zero.2 fun h ↦ (hlvl j hj).2 (h ▸ hb)))
      · refine fun j hj ↦ (Finset.eventually_all J).2 fun i hi ↦ ?_
        by_cases hij : i = j
        · exact Eventually.of_forall fun δ h ↦ absurd hij h
        · have : 0 < |lvl j - lvl i| := abs_pos.2 (sub_ne_zero.2 fun h ↦ hij (hinj hi hj h.symm))
          exact (hev (half_pos this)).mono fun δ hδ _ ↦ by linarith
    exact h₁.exists
  obtain ⟨hwε, hwbad, hwlvl⟩ := hwidth
  -- the slabs one after the other
  suffices key : ∀ S ⊆ J, ∃ u : C × unitInterval → Member D, IsSliced D d Y u ∧
      (∀ s, u (s, 0) = v s) ∧
      (∀ q e, (∀ i ∈ S, δ ≤ |⟪τ, e⟫_ℝ - lvl i|) → u q e = v q.1 e) ∧
      ∀ i ∈ S, ∀ s, dist s i ≤ ε i / 3 → IsEmptyOver Y τ (lvl i) (u (s, 1)) by
    obtain ⟨u, hu, hu₀, huv, hue⟩ := key J subset_rfl
    refine ⟨u, hu, hu₀, fun s ↦ ?_, fun s hs t ↦ ?_⟩
    · obtain ⟨j, hj, hsj⟩ := mem_iUnion₂.1 (hJ (mem_univ s))
      exact ⟨_, hue j hj s (le_of_lt (mem_ball.1 hsj))⟩
    · obtain ⟨b, hb, hsb⟩ := hbadB s hs
      refine ⟨b, fun e he hea ↦ hsb e ?_ hea⟩
      have h := huv (s, t) e fun i hi ↦ by
        rw [hea, abs_sub_comm]
        exact (hwbad i hi b hb).le
      simpa only [carrier, mem_ofPred_eq, h] using he
  intro S
  induction S using Finset.induction_on with
  | empty => exact fun _ ↦ ⟨fun q ↦ v q.1, hv.comp ⟨Prod.fst, continuous_fst⟩, fun _ ↦ rfl,
      fun _ _ _ ↦ rfl, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | insert j S hjS ih =>
    intro hsub
    obtain ⟨hjJ, hSJ⟩ := Finset.insert_subset_iff.1 hsub
    obtain ⟨u, hu, hu₀, huv, hue⟩ := ih hSJ
    set a := lvl j with ha
    set y₀ := z₀ j - ⟪τ, z₀ j⟫_ℝ • τ with hy₀
    have hττ : ⟪τ, τ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hτ, one_pow]
    have hy₀Y : y₀ ∈ Y := Y.sub_mem (hz₀ j) (Y.smul_mem _ hτY)
    have hτy : ⟪τ, y₀⟫_ℝ = 0 := by
      rw [hy₀, inner_sub_right, real_inner_smul_right, hττ, mul_one, sub_self]
    have hzt : ∀ t : ℝ, |t - a| ≤ δ → dist (y₀ + t • τ) (z₀ j) < ε j := fun t ht ↦ by
      rw [dist_eq_norm, show y₀ + t • τ - z₀ j = (t - ⟪τ, z₀ j⟫_ℝ) • τ by rw [hy₀]; module,
        norm_smul, hτ, mul_one, Real.norm_eq_abs]
      linarith [abs_sub_le t a ⟪τ, z₀ j⟫_ℝ, (hlvl j hjJ).1, hwε j hjJ]
    have hτz : ∀ t : ℝ, ⟪τ, y₀ + t • τ⟫_ℝ = t := fun t ↦ by
      rw [inner_add_right, hτy, real_inner_smul_right, hττ, mul_one, zero_add]
    -- in the slab the family is still the given one
    obtain ⟨δ', hδ', huv'⟩ : ∃ δ' > 0, ∀ t, |t - a| ≤ δ → ∀ q e, |⟪τ, e⟫_ℝ - t| < δ' →
        u q e = v q.1 e := by
      have hev : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r ∧ ∀ i ∈ S, r + 2 * δ < |lvl j - lvl i| := by
        refine (eventually_mem_nhdsWithin (a := (0 : ℝ))).and
          ((Finset.eventually_all S).2 fun i hi ↦ ?_)
        have h : 0 < |lvl j - lvl i| - 2 * δ := by
          linarith [hwlvl j hjJ i (hSJ hi) (ne_of_mem_of_not_mem hi hjS)]
        exact ((eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds).mono
          fun r hr ↦ by linarith
      obtain ⟨r, hr, hri⟩ := hev.exists
      refine ⟨r, hr, fun t ht q e he ↦ huv q e fun i hi ↦ ?_⟩
      have h₁ := abs_sub_le a t (lvl i)
      have h₂ := abs_sub_le t ⟪τ, e⟫_ℝ (lvl i)
      rw [abs_sub_comm a t] at h₁
      rw [abs_sub_comm t ⟪τ, e⟫_ℝ] at h₂
      linarith [hri i hi]
    -- squeeze
    let l : C(C × unitInterval, ℝ) := ⟨fun q ↦ ramp (ε j / 2) (2 * ε j / 3) (dist q.1 j) *
      min 1 (2 * (q.2 : ℝ)), ((continuous_ramp _ _).comp (continuous_fst.dist continuous_const)).mul
        (by fun_prop)⟩
    have hl : ∀ q, l q ∈ Icc (0 : ℝ) 1 := fun q ↦ by
      have h₁ := ramp_mem_Icc (ε j / 2) (2 * ε j / 3) (dist q.1 j)
      have h₂ : 0 ≤ min 1 (2 * (q.2 : ℝ)) := le_min zero_le_one (by linarith [q.2.2.1])
      exact ⟨mul_nonneg h₁.1 h₂, mul_le_one₀ h₁.2 h₂ (min_le_left _ _)⟩
    have hu₁ := hu.squeeze (a := a) hτY hτ hy₀Y hτy hδ l hl fun q hq t ht ↦ by
      have hd : dist q.1 j < 2 * ε j / 3 := by
        refine lt_of_ramp_ne_zero (r := ε j / 2) (R := 2 * ε j / 3) (by linarith [hε j]) fun h0 ↦ ?_
        have hq' : ramp (ε j / 2) (2 * ε j / 3) (dist q.1 j) * min 1 (2 * (q.2 : ℝ)) = 1 := hq
        rw [h0, zero_mul] at hq'
        exact zero_ne_one hq'
      refine ((hz j _ (Y.add_mem hy₀Y (Y.smul_mem t hτY)) (hzt t ht)).1 q.1
        (by linarith [hε j])).congr_slab hτY (hτz t) hδ' fun e he ↦ (huv' t ht q e he).symm
    -- the bordism
    obtain ⟨ρ, hρid, hρ⟩ := exists_retraction_closedBall hC j
      (show 0 < 3 * ε j / 4 by linarith [hε j])
    have hB' := ((hz j _ (Y.add_mem hy₀Y (Y.smul_mem a hτY)) (hzt a (by simpa using hδ.le))).2
      ρ fun x ↦ (hρ x).trans_lt (by linarith [hε j])).comp
        (⟨Prod.fst, continuous_fst⟩ : C(C × unitInterval, C))
    let m : C(C × unitInterval, ℝ) := ⟨fun q ↦ ramp (ε j / 3) (5 * ε j / 12) (dist q.1 j) *
      max 0 (3 * (q.2 : ℝ) - 2), ((continuous_ramp _ _).comp
        (continuous_fst.dist continuous_const)).mul (by fun_prop)⟩
    have hm : ∀ q, m q ∈ Icc (0 : ℝ) 1 := fun q ↦ by
      have h₁ := ramp_mem_Icc (ε j / 3) (5 * ε j / 12) (dist q.1 j)
      have h₂ : 0 ≤ max 0 (3 * (q.2 : ℝ) - 2) := le_max_left _ _
      exact ⟨mul_nonneg h₁.1 h₂,
        mul_le_one₀ h₁.2 h₂ (max_le zero_le_one (by linarith [q.2.2.2]))⟩
    let O : Set (C × unitInterval) := {q | dist q.1 j < ε j / 2 ∧ 1 / 2 < (q.2 : ℝ)}
    have hO : IsOpen O := (isOpen_lt (continuous_fst.dist continuous_const) continuous_const).inter
      (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
    have hmO : tsupport m ⊆ O := by
      refine (closure_minimal (t := {q : C × unitInterval |
        dist q.1 j ≤ 5 * ε j / 12 ∧ 2 / 3 ≤ (q.2 : ℝ)}) (fun q hq ↦ ?_) ?_).trans fun q hq ↦
          ⟨by linarith [hq.1, hε j], by linarith [hq.2]⟩
      · obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hq
        refine ⟨(lt_of_ramp_ne_zero (by linarith [hε j]) h₁).le, le_of_not_gt fun h ↦ h₂ ?_⟩
        exact max_eq_left (by linarith)
      · exact (isClosed_le (continuous_fst.dist continuous_const) continuous_const).inter
          (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd))
    obtain ⟨u₂, hu₂, hu₂₀, hu₂out, hu₂e⟩ := hu₁.exists_insertion hB' hτY hηY hη hτη
      (show 0 < δ / 8 by linarith) m hm hO hmO fun q hq e he ↦ by
      have hl₁ : l q = 1 := by
        show ramp (ε j / 2) (2 * ε j / 3) (dist q.1 j) * min 1 (2 * (q.2 : ℝ)) = 1
        have h₁ : ε j / 2 < 2 * ε j / 3 := by linarith only [hε j]
        have h₂ : (1 : ℝ) ≤ 2 * (q.2 : ℝ) := by
          have h₃ : (1 : ℝ) / 2 < (q.2 : ℝ) := hq.2
          linarith only [h₃]
        rw [ramp_eq_one h₁ hq.1.le, min_eq_left h₂, one_mul]
      rw [hl₁, squeeze_one hδ he]
      show _ = Emptying.flatten Y (y₀ + a • τ) (v (ρ q.1)) e
      rw [hρid q.1 (by linarith [hq.1, hε j]), flatten_congr_slab hτY (hτz a) hδ'
        fun e he ↦ huv' a (by simpa using hδ.le) q e he]
    have hout : ∀ q e, δ ≤ |⟪τ, e⟫_ℝ - a| → u₂ q e = u q e := fun q e he ↦ by
      rw [hu₂out q e (by linarith), squeeze_apply_of_le hδ he fun h ↦
        hu.isFamily.isAdmissible ⟨(e, q), h⟩]
    refine ⟨u₂, hu₂, fun s ↦ ?_, fun q e he ↦ ?_, fun i hi s hs ↦ ?_⟩
    · rw [hu₂₀ (s, 0) (by simp [m]), ← hu₀ s]
      funext e
      rw [show l (s, 0) = 0 by simp [l]]
      exact squeeze_zero fun h ↦ hu.isFamily.isAdmissible ⟨(e, (s, 0)), h⟩
    · rw [hout q e (he j (Finset.mem_insert_self _ _)),
        huv q e fun i hi ↦ he i (Finset.mem_insert_of_mem hi)]
    · rcases Finset.mem_insert.1 hi with rfl | hi
      · intro e he hea
        have hm₁ : m (s, 1) = 1 := by
          show ramp (ε i / 3) (5 * ε i / 12) (dist s i) * max 0 (3 * ((1 : unitInterval)
              : ℝ) - 2) = 1
          rw [ramp_eq_one (R := 5 * ε i / 12) (by linarith [hε i]) hs]
          norm_num
        refine (hu₂e (s, 1) hm₁ e he hea).trans_le ?_
        have h : ⟪η, e⟫_ℝ = ⟪η, Y.starProjection e - lvl i • τ⟫_ℝ := by
          rw [inner_sub_right, ← Submodule.inner_starProjection_left_eq_right,
            Submodule.starProjection_eq_self_iff.2 hηY, real_inner_smul_right,
            real_inner_comm τ η, hτη, mul_zero, sub_zero]
        rw [h]
        exact (abs_real_inner_le_norm _ _).trans (by rw [hη, one_mul])
      · intro e he hea
        refine hue i hi s hs e ?_ hea
        have h := hout (s, 1) e (by
          rw [hea, abs_sub_comm]
          linarith [hwlvl j hjJ i (hSJ hi) (ne_of_mem_of_not_mem hi hjS)])
        simpa only [carrier, mem_ofPred_eq, h] using he

end CobordismProgram.Emptying
