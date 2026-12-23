/-
A side flow is followed along a family of sides and signs.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Edge
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.KeptSigns
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Transport
import Canon.Lemmas.Manifold.Orientation.LocallyConstant
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Other.Proofs.Lemmas.Manifold.FamilyMotion

/-!
# Families of sides and signs

Let the sides and signs move in a family in which the sign stays transverse to the edge. For short
times a motion that fixes an open set follows them, so it preserves orientation, and carries an
isolated flow along; the interval being connected, the flow reaches the end of the family.

## Main results

* `Canon.Sutured.HasIsolatedFlow.of_family`
-/

noncomputable section

open Set Filter Topology Module Function
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

variable [T2Space N] [CompactSpace N] [PreconnectedSpace N] {o : Manifold.Orientation (𝓡 3) N}
  {H S : ℝ → N → ℝ}

/-- Two times between which some neighbourhood stays off the edge carry the same isolated flows. -/
theorem hasIsolatedFlow_of_near
    (hH : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => H p.1 p.2)
    (hS : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => S p.1 p.2)
    {I : Set ℝ} (hI : Convex ℝ I) (hc : ∀ t ∈ I, Chartwise.IsCompactSide (H t))
    (ht : ∀ t ∈ I, ∀ x, H t x = 0 → S t x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (H t y, S t y)) x))
    {K : Set N} {x₀ : N} (hK : K ∈ 𝓝 x₀) (hKc : IsClosed K) {U : Set N} (hU : IsOpen U)
    (hKU : K ⊆ U) (hfree : ∀ t ∈ I, ∀ x ∈ U, H t x ≠ 0) {a b : ℝ} (ha : a ∈ I) (hb : b ∈ I)
    (h : HasIsolatedFlow o (H a) (S a)) : HasIsolatedFlow o (H b) (S b) := by
  let γ : ℝ → ℝ := fun r => a + r * (b - a)
  have hγI : ∀ r ∈ Icc (0 : ℝ) 1, γ r ∈ I := fun r hr => by
    have := hI ha hb (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r)
    simpa [γ, show a + r * (b - a) = (1 - r) * a + r * b by ring] using this
  have hγ : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ).prod (𝓡 3)) ∞
      fun p : ℝ × N => ((γ p.1, p.2) : ℝ × N) :=
    ((show ContDiff ℝ ∞ γ by fun_prop).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have hat : ∀ t : ℝ, ContMDiff (𝓡 3) (𝓘(ℝ).prod (𝓡 3)) ∞ fun y : N => ((t, y) : ℝ × N) :=
    fun t => contMDiff_const.prodMk contMDiff_id
  have hHs : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (H t) := fun t => hH.comp (hat t)
  have hSs : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (S t) := fun t => hS.comp (hat t)
  have hHc := hH.continuous
  have hSc := hS.continuous
  obtain ⟨e, hec, -, he0, heoff, heZ⟩ := exists_motion_of_family (M := N) (ι := Fin 2)
    (σ := ![fun p => H (γ p.1) p.2, fun p => S (γ p.1) p.2])
    (Z := ![{p | H (γ p.1) p.2 = 0}, {p | H (γ p.1) p.2 = 0 ∧ S (γ p.1) p.2 = 0}])
    (L := Uᶜ) (W := Kᶜ)
    (fun i => by fin_cases i <;> [exact hH.comp hγ; exact hS.comp hγ])
    (fun i => by
      have hH' : Continuous fun p : ℝ × N => H (γ p.1) p.2 := (hH.comp hγ).continuous
      have hS' : Continuous fun p : ℝ × N => S (γ p.1) p.2 := (hS.comp hγ).continuous
      fin_cases i
      · exact isClosed_eq hH' continuous_const
      · exact (isClosed_eq hH' continuous_const).inter (isClosed_eq hS' continuous_const))
    hU.isClosed_compl.isCompact hKc.isOpen_compl (compl_subset_compl.2 hKU)
    (fun i p hp hp1 hpU => by
      fin_cases i
      · exact hfree _ (hγI _ hp1) _ hpU hp
      · exact hfree _ (hγI _ hp1) _ hpU hp.1)
    (fun i p hp _ => by fin_cases i <;> [exact hp; exact hp.2])
    (fun r hr x _ v => by
      have hd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (H (γ r)) x := (hHs _ x).mdifferentiableAt (by simp)
      by_cases hx : H (γ r) x = 0 ∧ S (γ r) x = 0
      · obtain ⟨w, hw0, hw1⟩ := (surjective_mfderiv_pair_iff hd
          ((hSs _ x).mdifferentiableAt (by simp))).1 (ht _ (hγI r hr) x hx.1 hx.2) (v 0) (v 1)
        exact ⟨w, fun i _ => by fin_cases i <;> [exact hw0; exact hw1]⟩
      by_cases hx0 : H (γ r) x = 0
      · let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (H (γ r)) x
        obtain ⟨w, hw⟩ := LinearMap.surjective (f := D.toLinearMap) (fun e =>
          (hc _ (hγI r hr)).regular x hx0
            (ContinuousLinearMap.ext fun u => LinearMap.congr_fun e u))
          (v 0)
        exact ⟨w, fun i hi => by fin_cases i <;> [exact hw; exact absurd hi hx]⟩
      · exact ⟨0, fun i hi => by fin_cases i <;> [exact absurd hi hx0; exact absurd hi hx]⟩)
    (fun i p hp _ => Eventually.of_forall fun q hq => by
      fin_cases i
      · exact hq 0 hp
      · exact ⟨hq 0 hp.1, hq 1 hp⟩)
  have hfix : ∀ᶠ x in 𝓝 x₀, e 1 x = x :=
    eventually_of_mem hK fun x hx => heoff 1 x (not_not_intro hx)
  have hpres := preserves_of_eventually_eq_id o (e 1) hfix
  have hm := h.map (e 1) hpres ((hHs a).mdifferentiable (by simp))
    ((hSs a).mdifferentiable (by simp))
  have hγ0 : γ 0 = a := by simp [γ]
  have hγ1 : γ 1 = b := by simp [γ]
  have hcurve : ∀ x, Continuous fun r => e r x := fun x =>
    hec.comp (continuous_id.prodMk continuous_const)
  have hγc : Continuous γ := by fun_prop
  have h1m : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hz : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x, H (γ r) (e r x) = 0 ↔ H a x = 0 := fun r hr x => by
    rw [← hγ0]
    exact heZ r hr 0 x
  have hz' : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x,
      (H (γ r) (e r x) = 0 ∧ S (γ r) (e r x) = 0) ↔ (H a x = 0 ∧ S a x = 0) := fun r hr x => by
    rw [← hγ0]
    exact heZ r hr 1 x
  have hpos : ∀ x, 0 < H b (e 1 x) ↔ 0 < H a x := fun x => by
    have := pos_iff_of_zero_iff (g := fun r => H (γ r) (e r x))
      (hHc.comp (hγc.prodMk (hcurve x))).continuousOn fun r hr => by
        rw [hz r hr x, he0, hγ0]
    simpa [hγ1, hγ0, he0] using this
  have hzero : ∀ x, H b (e 1 x) = 0 ↔ H a x = 0 := fun x => hγ1 ▸ hz 1 h1m x
  have hspos : ∀ x, H a x = 0 → (0 < S b (e 1 x) ↔ 0 < S a x) := fun x hx => by
    have := pos_iff_of_zero_iff (g := fun r => S (γ r) (e r x))
      (hSc.comp (hγc.prodMk (hcurve x))).continuousOn fun r hr => by
        have h2 := hz' r hr x
        rw [(hz r hr x).2 hx, hx] at h2
        simpa [he0, hγ0] using h2
    simpa [hγ1, hγ0, he0] using this
  have hszero : ∀ x, H a x = 0 → (S b (e 1 x) = 0 ↔ S a x = 0) := fun x hx => by
    have h2 := hz' 1 h1m x
    rw [(hz 1 h1m x).2 hx, hx, hγ1] at h2
    simpa using h2
  have hback : ∀ x, e 1 ((e 1).symm x) = x := (e 1).apply_symm_apply
  have hbij : ∀ y, Bijective (differential (𝓡 3) (𝓡 3) (e 1).symm y) := fun y =>
    bijective_differential ((e 1).symm.isLocalDiffeomorph y) (by simp)
  refine hm.congr_edge ⟨(hHs a).comp (e 1).symm.contMDiff, fun x hx hd => ?_,
      (isClosed_le continuous_const ((hHs a).continuous.comp (e 1).symm.continuous)).isCompact⟩
    (hc b hb) ?_ (fun x hx => ?_) ((hSs a).comp (e 1).symm.contMDiff) (hSs b) (fun x hx hx' => ?_)
    (ht b hb)
  · refine (hc a ha).regular _ hx (ContinuousLinearMap.ext fun w => ?_)
    obtain ⟨u, rfl⟩ := (hbij x).2 w
    rw [mfderiv_comp x ((hHs a _).mdifferentiableAt (by simp))
      ((e 1).symm.mdifferentiable (by simp) x)] at hd
    exact DFunLike.congr_fun hd u
  · ext x
    have h1 := hpos ((e 1).symm x)
    have h2 := hzero ((e 1).symm x)
    rw [hback] at h1 h2
    simp only [mem_ofPred_eq, comp_apply, le_iff_lt_or_eq, eq_comm (a := (0 : ℝ)), h1, h2]
  · have h1 := hspos ((e 1).symm x) hx
    have h2 := hszero ((e 1).symm x) hx
    rw [hback] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  · have hpair : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (H a y, S a y)) ((e 1).symm x) :=
      ((hHs a _).mdifferentiableAt (by simp)).prodMk_space ((hSs a _).mdifferentiableAt (by simp))
    rw [show (fun y => ((H a ∘ (e 1).symm) y, (S a ∘ (e 1).symm) y)) =
      (fun y => (H a y, S a y)) ∘ (e 1).symm from rfl,
      mfderiv_comp x hpair ((e 1).symm.mdifferentiable (by simp) x)]
    exact (ht a ha _ hx hx').comp (hbij x).2

/-- An isolated flow is followed along a family of sides and signs that stay transverse. -/
theorem HasIsolatedFlow.of_family
    (hH : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => H p.1 p.2)
    (hS : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × N => S p.1 p.2)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, Chartwise.IsCompactSide (H t))
    (ht : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, H t x = 0 → S t x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (H t y, S t y)) x))
    (h : HasIsolatedFlow o (H 0) (S 0)) : HasIsolatedFlow o (H 1) (S 1) := by
  refine (isPreconnected_Icc.induction₂
    (fun a b => HasIsolatedFlow o (H a) (S a) ↔ HasIsolatedFlow o (H b) (S b))
    (fun t₀ ht₀ => ?_) (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm)
    (left_mem_Icc.2 (zero_le_one' ℝ)) (right_mem_Icc.2 zero_le_one)).1 h
  rcases isEmpty_or_nonempty N with hN | hN
  · refine eventually_of_mem self_mem_nhdsWithin fun b hb => ⟨fun hf => ?_, fun hf => ?_⟩
    · exact hf.congr_edge (hc t₀ ht₀) (hc b hb) (Set.ext fun x => isEmptyElim x)
        (fun x => isEmptyElim x) (fun x => isEmptyElim x) (fun x => isEmptyElim x)
        (fun x => isEmptyElim x) (fun x => isEmptyElim x)
    · exact hf.congr_edge (hc b hb) (hc t₀ ht₀) (Set.ext fun x => isEmptyElim x)
        (fun x => isEmptyElim x) (fun x => isEmptyElim x) (fun x => isEmptyElim x)
        (fun x => isEmptyElim x) (fun x => isEmptyElim x)
  obtain ⟨x₀, hx₀⟩ := (dense_setOf_ne_zero (hc t₀ ht₀).regular).nonempty
  obtain ⟨A, hA, B, hB, hAB⟩ := mem_nhds_prod_iff.1
    ((isOpen_ne_fun hH.continuous continuous_const).mem_nhds
      (show (t₀, x₀) ∈ {p : ℝ × N | H p.1 p.2 ≠ 0} from hx₀))
  obtain ⟨U, hUB, hU, hxU⟩ := mem_nhds_iff.1 hB
  obtain ⟨K, hK, hKc, hKU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hxU)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hA
  have hI : Convex ℝ (Icc (0 : ℝ) 1 ∩ Metric.ball t₀ δ) := (convex_Icc _ _).inter (convex_ball _ _)
  have hfree : ∀ t ∈ Icc (0 : ℝ) 1 ∩ Metric.ball t₀ δ, ∀ x ∈ U, H t x ≠ 0 :=
    fun t htm x hx => hAB (mk_mem_prod (hball htm.2) (hUB hx))
  refine mem_of_superset (inter_mem_nhdsWithin _ (Metric.ball_mem_nhds t₀ hδ)) fun b hb => ?_
  exact ⟨hasIsolatedFlow_of_near hH hS hI (fun t h => hc t h.1) (fun t h => ht t h.1) hK hKc hU
      hKU hfree ⟨ht₀, Metric.mem_ball_self hδ⟩ hb,
    hasIsolatedFlow_of_near hH hS hI (fun t h => hc t h.1) (fun t h => ht t h.1) hK hKc hU
      hKU hfree hb ⟨ht₀, Metric.mem_ball_self hδ⟩⟩

end Canon.Sutured
