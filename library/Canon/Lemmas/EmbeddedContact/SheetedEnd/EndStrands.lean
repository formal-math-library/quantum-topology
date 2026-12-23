/-
The values of a holomorphic curve near a closed orbit are the strands of its ends.
-/
import Canon.Lemmas.EmbeddedContact.Adjunction.VerticalEnds
import Canon.Lemmas.EmbeddedContact.Index.Copy
import Canon.Lemmas.EmbeddedContact.Local.Branches
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartEnds
import Canon.Lemmas.EmbeddedContact.SheetedEnd.ChartOrbit
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Cycles
import Canon.Lemmas.EmbeddedContact.SheetedEnd.HalfCylinderEnd
import Canon.Lemmas.EmbeddedContact.SheetedEnd.RotationBound

/-!
# The values far out are the strands of the ends

Near a closed orbit an embedded holomorphic curve is the graph of a function with several values,
and its ends are half-cylinders. Far out the values are the strands of the ends, each of them once.
So the values turn round the orbit as often as all ends together.

## Main results

* `EmbeddedContact.Ends.IsFibredChart.exists_equiv_strand`: the values are the strands.
* `EmbeddedContact.Ends.IsFibredChart.exists_sum_winding`: the winding numbers.
-/

open Filter Function Manifold3 Metric Set Topology FarFloer.Taubes
open scoped ContDiff Manifold

noncomputable section

namespace EmbeddedContact

section Points

variable {M : Type*} {u : Parametrisation M}

/-- Points near the puncture in logarithmic coordinates. -/
theorem Parametrisation.endPoint_exp (p : u.Domain) (x : ℝ × ℝ) :
    u.endPoint p 1 (Real.exp (-(2 * Real.pi * x.1)), x.2) = (chartAt ℂ p).symm (chartAt ℂ p p +
      Complex.exp (-(2 * Real.pi * (x.1 + x.2 * Complex.I)))) := by
  rw [endPoint, Complex.ofReal_exp, ← Complex.exp_add]
  congr 3
  push_cast
  simp
  ring

/-- Logarithmic coordinates are unique up to the period. -/
theorem Parametrisation.exists_forall_endPoint_eq (p : u.Domain) : ∃ S, ∀ x x' : ℝ × ℝ,
    S < x.1 → S < x'.1 → u.endPoint p 1 (Real.exp (-(2 * Real.pi * x.1)), x.2) =
      u.endPoint p 1 (Real.exp (-(2 * Real.pi * x'.1)), x'.2) → ∃ k : ℤ, x = x' + (0, (k : ℝ)) := by
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 (chartAt ℂ p).open_target _
    ((chartAt ℂ p).map_source (mem_chart_source ℂ p))
  have h2 {x : ℝ × ℝ} (hx : -Real.log ε / (2 * Real.pi) < x.1) : chartAt ℂ p p +
      Complex.exp (-(2 * Real.pi * (x.1 + x.2 * Complex.I))) ∈ (chartAt ℂ p).target := by
    refine h1 ?_
    rw [mem_ball_iff_norm, add_sub_cancel_left, Complex.norm_exp]
    rw [div_lt_iff₀ Real.two_pi_pos, neg_lt, ← Real.exp_lt_exp, Real.exp_log hε] at hx
    refine lt_of_eq_of_lt (congrArg _ ?_) hx
    simp [mul_comm]
  refine ⟨-Real.log ε / (2 * Real.pi), fun x x' hx hx' h => ?_⟩
  rw [endPoint_exp, endPoint_exp] at h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (add_left_cancel ((chartAt ℂ p).symm.injOn (h2 hx) (h2 hx') h))
  have h3 : (2 * Real.pi : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h4 : (x.1 + x.2 * Complex.I : ℂ) = x'.1 + (x'.2 + (-k : ℤ)) * Complex.I := by
    refine mul_left_cancel₀ h3 ?_
    push_cast
    linear_combination -hk
  refine ⟨-k, Prod.ext ?_ ?_⟩
  · simpa using congrArg Complex.re h4
  · simpa using congrArg Complex.im h4

end Points

namespace Ends

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {X : M → ℝ × Space →L[ℝ] ℝ × Space} {o : Manifold.Orientation (𝓡 3) M} {C : Set M} {σ : ℤˣ}
  {K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ} {Φ : ℝ × ℝ × ℂ → ℝ × M} {u : Parametrisation M}
  {n : ℕ} {y : ℝ × ℝ → Fin n → ℂ}

omit [T2Space M] [CompactSpace M] in
/-- In a fibred chart points near the axis are near the orbit. -/
theorem IsFibredChart.eventually_mem (hΦ : IsFibredChart α X σ C K Φ) {V : Set M} (hV : V ∈ 𝓝ˢ C) :
    ∀ᶠ z in 𝓝 (0 : ℂ), ∀ s t : ℝ, (Φ (s, t, z)).2 ∈ V := by
  obtain ⟨γ, T, hγ, rfl, h1, h2⟩ := hΦ.exists_isReebOrbit
  have h3 : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ t ∈ Icc (0 : ℝ) 1, (Φ (0, t, z)).2 ∈ V := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun t _ => ?_
    have h4 : Continuous fun q : ℂ × ℝ => (Φ (0, q.2, q.1)).2 :=
      hΦ.contMDiff.continuous.snd.comp (by fun_prop)
    refine h4.continuousAt (mem_nhdsSet_iff_forall.1 hV _ ?_)
    rw [h1]
    exact mem_range_self _
  filter_upwards [h3] with z hz s t
  have h4 : Periodic (fun t => (Φ (0, t, z)).2) 1 := fun t => by
    simpa using congrArg Prod.snd (hΦ.map_add_one (0, t, z))
  obtain ⟨t', ht', h5⟩ := h4.exists_mem_Ico₀ one_pos t
  have h6 : (Φ (s, t, z)).2 = (Φ (0, t, z)).2 := by
    simpa [raise] using congrArg Prod.snd (h2 s (0, t, z))
  exact (h6.trans h5) ▸ hz t' (Ico_subset_Icc_self ht')

/-- **The points of a curve in a fibred chart** are far out near the punctures that are ends at the
orbit. -/
theorem IsFibredChart.eventually_mem_of_map_eq (hΦ : IsFibredChart α X σ C K Φ)
    (hα : IsContactForm o α) (hu : u.IsTamedCurve α X)
    (hy : Tendsto y (comap Prod.fst atTop) (𝓝 0)) {N : u.Domain → Set u.Domain}
    (hN : ∀ z ∈ u.punctures, ∀ a, u.IsEnd α z σ C a → N z ∈ 𝓝[≠] z) :
    ∀ᶠ x in comap Prod.fst atTop, ∀ j, ∀ v ∈ u.interior, u.map v = Φ (x.1, x.2, y x j) →
      ∃ z ∈ u.punctures, (∃ a, u.IsEnd α z σ C a) ∧ v ∈ N z := by
  have := hu.1
  have hy' (j : Fin n) : Tendsto (fun x => y x j) (comap Prod.fst atTop) (𝓝 0) :=
    tendsto_pi_nhds.1 hy j
  have hH (R : ℝ) : ∀ᶠ x in comap Prod.fst atTop, ∀ j, R < (σ : ℤ) * (Φ (x.1, x.2, y x j)).1 := by
    obtain ⟨T, hT, B, hB⟩ := hΦ.exists_abs_sub_le
    refine eventually_all.2 fun j => ?_
    filter_upwards [(hy' j).norm.eventually_lt_const (norm_zero.trans_lt one_pos),
      (tendsto_comap.const_mul_atTop hT).eventually_gt_atTop (R + B)] with x h1 h2
    linarith [(abs_le.1 (hB x.1 x.2 _ h1)).1]
  have hV {V : Set M} (h : V ∈ 𝓝ˢ C) :
      ∀ᶠ x in comap Prod.fst atTop, ∀ j, (Φ (x.1, x.2, y x j)).2 ∈ V :=
    eventually_all.2 fun j => ((hy' j).eventually (hΦ.eventually_mem h)).mono fun x h => h x.1 x.2
  let G (v : u.Domain) : Prop := ∃ z ∈ u.punctures, (∃ a, u.IsEnd α z σ C a) ∧ v ∈ N z
  have h1 (v₀ : u.Domain) : ∃ N₀ ∈ 𝓝 v₀, ∀ᶠ x in comap Prod.fst atTop, ∀ j, ∀ v ∈ N₀,
      v ∈ u.interior → u.map v = Φ (x.1, x.2, y x j) → G v := by
    by_cases hv₀ : v₀ ∈ u.interior
    · have h2 : ContinuousAt (fun v => ((σ : ℤ) : ℝ) * (u.map v).1) v₀ := continuousAt_const.mul
        (hu.2.2.2.2.1.continuousOn.continuousAt (hu.isOpen_interior.mem_nhds hv₀)).fst
      refine ⟨_, h2.eventually_lt_const (lt_add_one _),
        (hH ((σ : ℤ) * (u.map v₀).1 + 1)).mono fun x h3 j v hv _ h4 => ?_⟩
      exact absurd (h4 ▸ hv) (h3 j).not_gt
    have hv₀ := not_not.1 hv₀
    obtain ⟨σ', C', a, he⟩ := hu.2.2.2.2.2.2.1 v₀ hv₀
    have he' := he.tendsToEnd hα
    by_cases hσ : σ' = σ
    · subst hσ
      by_cases hC : C' = C
      · subst hC
        refine ⟨_, eventually_nhdsWithin_iff.1 (hN v₀ hv₀ a he), .of_forall fun x j v hv hvi _ =>
          ⟨v₀, hv₀, ⟨a, he⟩, hv ?_⟩⟩
        rintro rfl
        exact hvi hv₀
      · obtain ⟨-, γ', T', -, hγ', hC', -⟩ := he
        obtain ⟨γ, T, hγ, hC'', -⟩ := hΦ.exists_isReebOrbit
        have h2 : C' ∈ reebOrbits α := ⟨γ', T', hγ', hC'⟩
        have h3 : C ∈ reebOrbits α := ⟨γ, T, hγ, hC''⟩
        obtain ⟨V', hV', V, hV0, h4⟩ := Filter.disjoint_iff.1 (disjoint_nhdsSet_nhdsSet
          (isCompact_of_mem_reebOrbits hα h2).isClosed (isCompact_of_mem_reebOrbits hα h3).isClosed
          (disjoint_left.2 fun x hx hx' => hC (eq_of_mem_reebOrbits hα h2 h3 hx hx')))
        refine ⟨_, eventually_nhdsWithin_iff.1 (he'.near hV'), (hV hV0).mono
          fun x h5 j v hv hvi h6 => ?_⟩
        exact absurd (h5 j)
          (disjoint_left.1 h4 (h6 ▸ hv (by rintro rfl; exact hvi hv₀) 0 (by simp)))
    · refine ⟨_, eventually_nhdsWithin_iff.1 (he'.height 0), (hH 0).mono
        fun x h5 j v hv hvi h6 => absurd (eq_of_pos_mul (hv ?_ 0 (by simp)) (h6 ▸ h5 j)) hσ⟩
      rintro rfl
      exact hvi hv₀
  choose N₀ hN₀ h1 using h1
  obtain ⟨t, ht⟩ := isCompact_univ.elim_nhds_subcover _ fun v _ => hN₀ v
  filter_upwards [(eventually_all_finset t).2 fun v _ => h1 v] with x hx j v hv h2
  obtain ⟨w, hw, h3⟩ := mem_iUnion₂.1 (ht.2 (mem_univ v))
  exact hx w hw j v h3 hv h2

/-- **The values of a curve near a closed orbit** are the strands of its ends. -/
theorem IsFibredChart.exists_equiv_strand (hΦ : IsFibredChart α X σ C K Φ)
    (hα : IsContactForm o α) (hu : u.IsTamedCurve α X) (hi : InjOn u.map u.interior)
    (hn : IsNondegenerateTube n K) {s₀ : ℝ} {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}
    (hy : IsSheeted K s₀ y y')
    (hyu : ∀ x : ℝ × ℝ, s₀ < x.1 → {z | ‖z‖ < 1 ∧ Φ (x.1, x.2, z) ∈ u.image} = range (y x))
    {P : Finset u.Domain} (hP : ∀ z, z ∈ P ↔ z ∈ u.punctures ∧ ∃ a, u.IsEnd α z σ C a)
    {a : u.Domain → ℕ} {s₁ t₀ : u.Domain → ℝ} {w : u.Domain → ℝ × ℝ → ℝ × ℝ × ℂ}
    {g : u.Domain → ℝ × ℝ → ℂ} (ha : ∀ z ∈ P, 0 < a z)
    (hw : ∀ z ∈ P, IsHalfCylinder (pulledBack (a z) K) (s₁ z) (w z) ∧ IsSheet (w z) (g z) ∧
      ∀ x : ℝ × ℝ, s₁ z < x.1 →
        u.map (u.endPoint z 1 (Real.exp (-(2 * Real.pi * x.1)), x.2 + t₀ z)) =
          Φ (a z * (w z x).1, a z * (w z x).2.1, (w z x).2.2)) :
    ∃ S, ∀ x : ℝ × ℝ, S < x.1 → Injective (y x) ∧ ∃ τ : ((z : P) × Fin (a z)) ≃ Fin n,
      ∀ q, y x (τ q) = strand (g q.1) (a q.1) q.2 x := by
  have := hu.2.1
  obtain ⟨S₀, hS₀⟩ := hy.exists_forall_injective hΦ.toIsFibredTube hn
  let E (z : u.Domain) (x : ℝ × ℝ) : u.Domain :=
    u.endPoint z 1 (Real.exp (-(2 * Real.pi * x.1)), x.2 + t₀ z)
  -- far out different points of the half-cylinders are different points of the surface
  have h1 : ∃ S, ∀ z ∈ P, ∀ x : ℝ × ℝ, S < x.1 → s₁ z < x.1 ∧ E z x ∈ u.interior ∧
      ‖(w z x).2.2‖ < 1 ∧ (w z x).2.2 = g z ((w z x).1, (w z x).2.1) ∧
      ∀ z' ∈ P, ∀ x' : ℝ × ℝ, S < x'.1 → E z x = E z' x' →
        z = z' ∧ ∃ k : ℤ, x = x' + (0, (k : ℝ)) := by
    obtain ⟨U, hU, hUd⟩ := P.finite_toSet.t2_separation
    have h2 (z : u.Domain) (hz : z ∈ P) : ∀ᶠ S in atTop, ∀ x : ℝ × ℝ, S < x.1 → s₁ z < x.1 ∧
        (E z x ∈ U z ∧ E z x ∈ u.interior) ∧ ‖(w z x).2.2‖ < 1 ∧
        (w z x).2.2 = g z ((w z x).1, (w z x).2.1) ∧ ∀ x' : ℝ × ℝ, S < x'.1 → E z x = E z x' →
          ∃ k : ℤ, x = x' + (0, (k : ℝ)) := by
      obtain ⟨S₁, hS₁⟩ := eventually_atTop.1 <| eventually_endPoint_exp (p := z)
        (P := fun v => v ∈ U z ∧ v ∈ u.interior)
        (inter_mem (mem_nhdsWithin_of_mem_nhds ((hU z).2.mem_nhds (hU z).1)) (by
          filter_upwards [mem_nhdsWithin_of_mem_nhds ((u.punctures.finite_toSet.subset
            (sdiff_subset (t := {z}))).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl),
            self_mem_nhdsWithin] with v h3 h4 h5 using h3 ⟨h5, h4⟩))
      obtain ⟨S₂, hS₂⟩ := Parametrisation.exists_forall_endPoint_eq z
      have h3 := ((continuous_snd.norm.tendsto (0 : ℝ × ℂ)).comp
        (hw z hz).1.tendsto).eventually_lt_const (norm_zero.trans_lt one_pos)
      obtain ⟨S₃, hS₃⟩ :=
        eventually_atTop.1 (eventually_comap.1 (h3.and (hw z hz).2.1.eventually_eq))
      filter_upwards [eventually_ge_atTop S₁, eventually_ge_atTop S₂, eventually_ge_atTop S₃,
        eventually_ge_atTop (s₁ z)] with S h4 h5 h6 h7 x hx
      have h8 := hS₃ x.1 (h6.trans hx.le) x rfl
      refine ⟨h7.trans_lt hx, hS₁ x.1 (h4.trans hx.le) (x.2 + t₀ z), h8.1, h8.2,
        fun x' hx' h9 => ?_⟩
      obtain ⟨k, hk⟩ :=
        hS₂ (x.1, x.2 + t₀ z) (x'.1, x'.2 + t₀ z) (h5.trans_lt hx) (h5.trans_lt hx') h9
      refine ⟨k, Prod.ext (by simpa using congrArg Prod.fst hk) ?_⟩
      have h10 := congrArg Prod.snd hk
      simp only [Prod.snd_add] at h10 ⊢
      linarith
    obtain ⟨S, hS⟩ := ((eventually_all_finset P).2 h2).exists
    refine ⟨S, fun z hz x hx => ?_⟩
    obtain ⟨h3, h4, h5, h6, h7⟩ := hS z hz x hx
    refine ⟨h3, h4.2, h5, h6, fun z' hz' x' hx' h8 => ?_⟩
    obtain rfl : z = z' := by_contra fun h9 => disjoint_left.1 (hUd hz hz' h9) h4.1
      (h8 ▸ (hS z' hz' x' hx').2.1.1)
    exact ⟨rfl, h7 x' hx' h8⟩
  obtain ⟨S₁, hS₁⟩ := h1
  -- each strand is a value of the function, and different strands are different values
  have h2 : ∀ᶠ x : ℝ × ℝ in comap Prod.fst atTop, ∀ q : (z : P) × Fin (a z), ∃ x' : ℝ × ℝ,
      S₁ < x'.1 ∧ w q.1 x' =
        (x.1 / a q.1, (x.2 + q.2) / a q.1, strand (g q.1) (a q.1) q.2 x) := by
    refine eventually_all.2 fun ⟨z, i⟩ => ?_
    have h2 : Tendsto (fun x : ℝ × ℝ => (x.1 / a z, (x.2 + i) / a z)) (comap Prod.fst atTop)
        (comap Prod.fst atTop) := tendsto_comap_iff.2
      (tendsto_comap.atTop_div_const (Nat.cast_pos.2 (ha z z.2)))
    exact h2.eventually ((hw z z.2).2.1.eventually_exists S₁)
  have h3 := hΦ.eventually_mem_of_map_eq hα hu hy.tendsto_zero (N := fun z => E z '' {x | S₁ < x.1})
    fun z hz b hb => eventually_of_endPoint_exp ((eventually_gt_atTop S₁).mono fun s hs t =>
      ⟨(s, t - t₀ z), hs, by simp [E]⟩)
  have h4 : ∀ᶠ x : ℝ × ℝ in comap Prod.fst atTop, ∀ z ∈ P, ∀ τ (k : ℤ),
      g z (x.1 / a z, τ + k) = g z (x.1 / a z, τ) := by
    refine (eventually_all_finset P).2 fun z hz => ?_
    obtain ⟨σ₀, hσ₀⟩ := (hw z hz).2.1.exists_periodic
    filter_upwards [(tendsto_comap.atTop_div_const
      (Nat.cast_pos.2 (ha z hz) : (0 : ℝ) < a z)).eventually_gt_atTop σ₀] with x hx τ k
    have h5 : Periodic (fun τ => g z (x.1 / a z, τ)) 1 := fun τ => hσ₀ _ τ hx
    simpa using h5.int_mul k τ
  obtain ⟨S, hS⟩ := eventually_atTop.1 (eventually_comap.1 (h2.and (h3.and h4)))
  refine ⟨max S (max S₀ s₀), fun x hx => ?_⟩
  obtain ⟨h2, h3, h4⟩ := hS x.1 ((le_max_left _ _).trans hx.le) x rfl
  have hy0 := hS₀ x ((le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt hx))
  have hyx := hyu x ((le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hx))
  refine ⟨hy0, ?_⟩
  choose X' hX' hwX using h2
  let f (q : (z : P) × Fin (a z)) : ℂ := strand (g q.1) (a q.1) q.2 x
  have ha' (z : P) : (a z : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ha z z.2).ne'
  have h5 (q : (z : P) × Fin (a z)) : u.map (E q.1 (X' q)) = Φ (x.1, x.2, f q) := by
    refine ((hw q.1 q.1.2).2.2 _ (hS₁ q.1 q.1.2 _ (hX' q)).1).trans ?_
    rw [hwX, mul_div_cancel₀ _ (ha' q.1), mul_div_cancel₀ _ (ha' q.1)]
    simpa using hΦ.map_add_int (x.1, x.2, f q) (q.2 : ℕ)
  have hf : Injective f := fun q q' h => by
    obtain ⟨hz, k, hk⟩ := (hS₁ q.1 q.1.2 _ (hX' q)).2.2.2.2 q'.1 q'.1.2 _ (hX' q')
      (hi (hS₁ q.1 q.1.2 _ (hX' q)).2.1 (hS₁ q'.1 q'.1.2 _ (hX' q')).2.1
        ((h5 q).trans ((congrArg (fun v => Φ (x.1, x.2, v)) h).trans (h5 q').symm)))
    obtain ⟨z, i⟩ := q
    obtain ⟨z', i'⟩ := q'
    obtain rfl : z = z' := Subtype.ext hz
    have h6 := hwX ⟨z, i⟩
    rw [hk, (hw z z.2).1.map_add_int _ _ (hS₁ z z.2 _ (hX' ⟨z, i'⟩)).1] at h6
    have h7 := congrArg (fun v => v.2.1)
      ((congrArg (· + (0, (k : ℝ), 0)) (hwX ⟨z, i'⟩)).symm.trans h6)
    simp only [Prod.snd_add, Prod.fst_add] at h7
    have h8 : (i' : ℝ) + a z * k = i := by
      have := ha' z
      field_simp at h7
      linarith
    have h9 : (i' : ℤ) + a z * k = i := by exact_mod_cast h8
    have h10 : (i' : ℤ) = i := by
      rw [← Int.emod_eq_of_lt (Nat.cast_nonneg i') (Nat.cast_lt.2 i'.2),
        ← Int.add_mul_emod_self_left _ _ k, h9,
        Int.emod_eq_of_lt (Nat.cast_nonneg i) (Nat.cast_lt.2 i.2)]
    obtain rfl : i' = i := Fin.ext (by exact_mod_cast h10)
    rfl
  have hfy : range f = range (y x) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨q, rfl⟩
      have h6 := hS₁ q.1 q.1.2 _ (hX' q)
      refine hyx.le ⟨?_, h5 q ▸ mem_image_of_mem _ h6.2.1⟩
      have h7 := h6.2.2.1
      rwa [hwX] at h7
    · rintro _ ⟨j, rfl⟩
      obtain ⟨h6, v, hv, hvx⟩ := hyx.ge (mem_range_self j)
      obtain ⟨z, hz, hza, x', hx', rfl⟩ := h3 j v hv hvx
      have hzP := (hP z).2 ⟨hz, hza⟩
      have h7 := hS₁ z hzP x' hx'
      obtain ⟨k, hk⟩ := hΦ.exists_eq_add (x.1, x.2, y x j)
        (a z * (w z x').1, a z * (w z x').2.1, (w z x').2.2) h6 h7.2.2.1
        (hvx.symm.trans ((hw z hzP).2.2 x' h7.1))
      have h8 := ha' ⟨z, hzP⟩
      have h9 : (0 : ℤ) < a z := Nat.cast_pos.2 (ha z hzP)
      have h10 := Int.emod_lt_of_pos k h9
      have h11 := Int.emod_nonneg k h9.ne'
      obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le h11
      refine ⟨⟨⟨z, hzP⟩, i, by exact_mod_cast hi ▸ h10⟩, ?_⟩
      have h12 : a z * (w z x').1 = x.1 := by simpa using congrArg Prod.fst hk
      have h13 : a z * (w z x').2.1 = x.2 + k := by simpa using congrArg (fun v => v.2.1) hk
      have h14 : (w z x').2.2 = y x j := by simpa using congrArg (fun v => v.2.2) hk
      have h15 : (k : ℝ) = a z * (k / a z : ℤ) + i := by
        exact_mod_cast (hi ▸ Int.mul_ediv_add_emod k (a z)).symm
      have h16 : (w z x').1 = x.1 / a z := eq_div_of_mul_eq h8 ((mul_comm _ _).trans h12)
      have h17 : (w z x').2.1 = (x.2 + i) / a z + (k / a z : ℤ) := by
        field_simp
        linarith
      refine (h4 z hzP _ (k / a z)).symm.trans ?_
      rw [← h14, h7.2.2.2.1, h16, h17]
  refine ⟨(Equiv.ofInjective f hf).trans
    ((Equiv.setCongr hfy).trans (Equiv.ofInjective _ hy0).symm), fun q => ?_⟩
  simp [Equiv.apply_ofInjective_symm, f]

variable {J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x} {θ s₀ : ℝ}
  {y' : ℝ × ℝ → Fin n → ℝ × ℝ →L[ℝ] ℂ}

section Winding

variable {ψ : (x : M) → TangentSpace (𝓡 3) x} (hα : IsContactForm o α) (hn : IsNondegenerateReeb α)
  (hJ : IsCompatibleStructure α J) (hΦ : IsFibredChart α (complexStructure α J) σ C K Φ)
  (hψ : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, ψ x⟩ : TangentBundle (𝓡 3) M))
  (hψα : ∀ x, α x (fun _ => ψ x) = 0)
  (hΨψ : ∀ θ : ℝ, ∃ a : ℝ, modelDeriv (fun q => (Φ (0, q)).2) (θ, 0) (0, 1) =
    (show EuclideanSpace ℝ (Fin 3) from ψ (Φ (0, θ, 0)).2) + a • reebVector α (Φ (0, θ, 0)).2)
  (hu : u.IsCurve α J) (hi : InjOn u.map u.interior) (hy : IsSheeted K s₀ y y')
  (hyu : ∀ x : ℝ × ℝ, s₀ < x.1 → {z | ‖z‖ < 1 ∧ Φ (x.1, x.2, z) ∈ u.image} = range (y x))
  {P : Finset u.Domain} (hP : ∀ z, z ∈ P ↔ z ∈ u.punctures ∧ ∃ a, u.IsEnd α z σ C a)
  {a : u.Domain → ℕ} (ha : ∀ z ∈ P, u.IsEnd α z σ C (a z))
include hα hn hJ hΦ hψ hψα hΨψ hu hi hy hyu hP ha

/-- **The ends of a curve** in a fibred chart, their windings, and the values of the curve far
out. -/
theorem IsFibredChart.exists_strands : ∃ (g : u.Domain → ℝ × ℝ → ℂ) (s₁ : u.Domain → ℝ)
    (w : u.Domain → ℝ × ℝ → ℝ × ℝ × ℂ) (S : ℝ),
    (∀ z ∈ P, IsHalfCylinder (pulledBack (a z) K) (s₁ z) (w z) ∧
      IsSheet (w z) (g z) ∧ ∀ k : ℤ, (∀ᶠ s in atTop, HasWinding (fun t => g z (s, t)) 1 k) →
        HasEndWinding α J ψ u z k) ∧
    ∀ x : ℝ × ℝ, S < x.1 → Injective (y x) ∧ ∃ τ : ((z : P) × Fin (a z)) ≃ Fin n,
      ∀ q, y x (τ q) = strand (g q.1) (a q.1) q.2 x := by
  choose! g s₁ t₀ w hw hg hwu hgw using fun z hz => hΦ.exists_end hα hn hJ hψ hψα hΨψ hu (ha z hz)
  obtain ⟨S, hS⟩ := hΦ.exists_equiv_strand hα (hu.isTamedCurve hα hJ) hi
    (hΦ.isNondegenerateTube hα hn n) hy hyu hP (fun z hz => (ha z hz).1)
    fun z hz => ⟨hw z hz, hg z hz, hwu z hz⟩
  exact ⟨g, s₁, w, S, fun z hz => ⟨hw z hz, hg z hz, hgw z hz⟩, hS⟩

/-- **The values turn round the orbit** as often as all ends together. -/
theorem IsFibredChart.exists_sum_winding (hθ : HasRotation K θ) {W : ℤ}
    (hW : ∀ᶠ s in atTop, HasWinding (fun t => ∏ i, y (s, t) i) 1 W) :
    ∃ k : u.Domain → ℤ, (∀ z ∈ P, HasEndWinding α J ψ u z (k z)) ∧ ∑ z ∈ P, k z = W ∧
      ∑ z ∈ P, a z = n := by
  classical
  obtain ⟨g, s₁, w, S, hw, hS⟩ :=
    hΦ.exists_strands hα hn hJ hψ hψα hΨψ hu hi hy hyu hP ha
  have h1 (z : P) : ∃ k : ℤ, ∀ᶠ s in atTop, HasWinding (fun t => g z (s, t)) 1 k := by
    obtain h | ⟨k, -, h⟩ := exists_winding_le_floor hΦ.toIsFibredTube.toIsTubeStructure hθ
      (ha z z.2).1 (hΦ.isNondegenerateTube hα hn _ _ (ha z z.2).1 le_rfl) (hw z z.2).1
      (hw z z.2).2.1
    swap
    · exact ⟨k, h⟩
    obtain ⟨s₂, hs₂⟩ := eventually_comap_fst.1 h
    obtain ⟨s, h1, h2, h3⟩ := (hW.and ((eventually_gt_atTop S).and ((tendsto_id.atTop_div_const
      (Nat.cast_pos.2 (ha z z.2).1)).eventually_gt_atTop s₂))).exists
    obtain ⟨-, τ, hτ⟩ := hS (s, 0) h2
    exact (h1.1 0 (Finset.prod_eq_zero (Finset.mem_univ (τ ⟨z, 0, (ha z z.2).1⟩))
      ((hτ _).trans (hs₂ _ h3)))).elim
  choose k hk using h1
  refine ⟨fun z => if h : z ∈ P then k ⟨z, h⟩ else 0, fun z hz => ?_, ?_, ?_⟩
  · simpa [hz] using (hw z hz).2.2 _ (hk ⟨z, hz⟩)
  · have h2 := eventually_all.2 fun z : P =>
      (hw z z.2).2.1.eventually_hasWinding_prod_strand (ha z z.2).1 (hk z)
    obtain ⟨s, h3, h4, h5⟩ := (hW.and (h2.and (eventually_gt_atTop S))).exists
    have h6 : HasWinding (fun t => ∏ i, y (s, t) i) 1 (∑ z, k z) := by
      convert HasWinding.prod h4 using 2 with t
      obtain ⟨-, τ, hτ⟩ := hS (s, t) h5
      rw [← τ.prod_comp, Fintype.prod_sigma]
      simp only [hτ]
    rw [← h6.unique h3, ← Finset.sum_coe_sort P]
    simp
  · obtain ⟨-, τ, -⟩ := hS (S + 1, 0) (lt_add_one S)
    simpa [← Finset.sum_coe_sort P] using Fintype.card_congr τ

end Winding

end Ends

end EmbeddedContact
