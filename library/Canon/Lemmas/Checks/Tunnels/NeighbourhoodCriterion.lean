/-
A criterion for smooth regular neighbourhoods.
-/
import Canon.FurtherTheorems.SmoothNeighbourhood
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# A criterion for smooth regular neighbourhoods

A compact set `N` with regular local equations at its frontier is a smooth regular neighbourhood of
the zero set of a function `L` without critical points in the rest of `N`, if `L` grows towards the
outside of `N` at the frontier.  The function `L` need not be constant on the frontier.

## Main results

* `Checks.Tunnels.mvfderiv_neg_of_frontier`: the outward directions do not depend on the equation.
* `Checks.Tunnels.exists_boundaryFunction`: local equations give a global one.
* `Checks.Tunnels.isSmoothRegularNeighbourhood_of_frontier`: the criterion.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Checks.Tunnels

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- Through every point there is a curve along which the functions that are differentiable at the
point have their derivative in a given direction. -/
theorem exists_curve (x : M) (v : EuclideanSpace ℝ (Fin n)) : ∃ c : ℝ → M, c 0 = x ∧
    ContinuousAt c 0 ∧ ∀ f : M → ℝ, MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x →
      HasDerivAt (f ∘ c) (mvfderiv (𝓡 n) f x v) 0 := by
  set ψ := extChartAt (𝓡 n) x
  have hψ : ψ x ∈ ψ.target := mem_extChartAt_target x
  have hψs : ψ.symm (ψ x + (0 : ℝ) • v) = x := by rw [zero_smul, add_zero, extChartAt_to_inv]
  have hl : HasDerivAt (fun r : ℝ => ψ x + r • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add (ψ x)
  refine ⟨fun r => ψ.symm (ψ x + r • v), hψs, ?_, fun f hf => ?_⟩
  · exact ContinuousAt.comp (g := ψ.symm) (f := fun r : ℝ => ψ x + r • v)
      (by rw [zero_smul, add_zero]; exact continuousAt_extChartAt_symm x) hl.continuousAt
  · have h1 := hf.hasMFDerivAt.2
    rw [writtenInExtChartAt, extChartAt_model_space_eq_id, modelWithCornersSelf_coe,
      range_id] at h1
    have h2 : HasFDerivAt (f ∘ ψ.symm) (mvfderiv (𝓡 n) f x : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
        (ψ x + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact hasFDerivWithinAt_univ.1 h1
    exact h2.comp_hasDerivAt 0 hl

/-- A functional that does not vanish takes negative values. -/
theorem exists_apply_neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →L[ℝ] ℝ}
    (h : A ≠ 0) : ∃ v, A v < 0 := by
  by_contra! h'
  exact h (ContinuousLinearMap.ext fun u => (h' u).antisymm' (by
    have := h' (-u)
    rwa [map_neg, neg_nonneg] at this))

/-- A function with a zero at which its derivative is negative is negative soon afterwards. -/
theorem eventually_neg_of_hasDerivAt {φ : ℝ → ℝ} {d : ℝ} (h : HasDerivAt φ d 0) (hd : d < 0)
    (h0 : φ 0 = 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), φ t < 0 := by
  have h1 := (hasDerivAt_iff_tendsto_slope.1 h).eventually (eventually_lt_nhds hd)
  filter_upwards [h1.filter_mono (nhdsWithin_mono _ fun t (ht : 0 < t) => ht.ne'),
    self_mem_nhdsWithin] with t ht ht0
  rw [slope_def_field, h0, sub_zero, sub_zero] at ht
  exact (div_neg_iff.1 ht).resolve_left (fun h => (mem_Ioi.1 ht0).not_gt h.2) |>.1

/-- The local equation of a closed set vanishes at the points of its frontier. -/
theorem eq_zero_of_mem_frontier {N : Set M} (hN : IsClosed N) {x : M} (hx : x ∈ frontier N)
    {f : M → ℝ} (hf : ContinuousAt f x) (hfN : ∀ᶠ y in 𝓝 x, y ∈ N ↔ 0 ≤ f y) : f x = 0 := by
  rw [hN.frontier_eq] at hx
  refine (not_lt.1 fun h => hx.2 (mem_interior_iff_mem_nhds.2 ?_)).antisymm
    (hfN.self_of_nhds.1 hx.1)
  filter_upwards [hfN, hf.eventually (eventually_gt_nhds h)] with y hy hy'
  exact hy.2 (le_of_lt hy')

/-- **Outward directions.**  If one local equation of a closed set decreases in a direction, then so
does every other one that is regular. -/
theorem mvfderiv_neg_of_frontier {N : Set M} (hN : IsClosed N) {x : M} (hx : x ∈ frontier N)
    {f g : M → ℝ} (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x)
    (hfN : ∀ᶠ y in 𝓝 x, y ∈ N ↔ 0 ≤ f y) (hg : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) g x)
    (hgN : ∀ᶠ y in 𝓝 x, y ∈ N ↔ 0 ≤ g y) (hg0 : mvfderiv (𝓡 n) g x ≠ 0)
    {v : EuclideanSpace ℝ (Fin n)} (hv : mvfderiv (𝓡 n) f x v < 0) :
    mvfderiv (𝓡 n) g x v < 0 := by
  set A : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := mvfderiv (𝓡 n) f x
  set B : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := mvfderiv (𝓡 n) g x
  have key : ∀ w, A w < 0 → B w ≤ 0 := fun w hw => by
    obtain ⟨c, hc0, hc, hcf⟩ := exists_curve x w
    by_contra! h
    have h1 := eventually_neg_of_hasDerivAt (hcf f hf) hw (by
      rw [comp_apply, hc0]; exact eq_zero_of_mem_frontier hN hx hf.continuousAt hfN)
    have h2 := eventually_neg_of_hasDerivAt (hcf g hg).neg (neg_neg_of_pos h) (by
      change -g (c 0) = 0
      rw [hc0, eq_zero_of_mem_frontier hN hx hg.continuousAt hgN, neg_zero])
    have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 ≤ f (c t) ↔ 0 ≤ g (c t) :=
      (hc.eventually (p := fun y => 0 ≤ f y ↔ 0 ≤ g y) (by
        rw [hc0]
        filter_upwards [hfN, hgN] with y hy hy'
        exact hy.symm.trans hy')).filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht1, ht2, ht3⟩ := (h1.and (h2.and h3)).exists
    exact absurd (ht3.2 (neg_neg_iff_pos.1 ht2).le) (not_le.2 ht1)
  refine (key v hv).lt_of_ne fun h => ?_
  obtain ⟨u, hu⟩ : ∃ u, 0 < B u := by
    obtain ⟨u, hu⟩ := exists_apply_neg (A := B) hg0
    exact ⟨-u, by rwa [map_neg, neg_pos]⟩
  have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, A (v + ε • u) < 0 := by
    have hc : Continuous fun ε : ℝ => A (v + ε • u) := by fun_prop
    refine (hc.tendsto' 0 (A v) (by simp)).eventually (eventually_lt_nhds hv) |>.filter_mono
      nhdsWithin_le_nhds
  obtain ⟨ε, hε, hε0⟩ := (h1.and self_mem_nhdsWithin).exists
  have h2 := key _ hε
  rw [map_add, map_smul, h, zero_add, smul_eq_mul] at h2
  exact absurd h2 (not_le.2 (mul_pos hε0 hu))

variable [IsManifold (𝓡 n) ∞ M]

/-- **Nearby directions.**  If two smooth functions decrease and increase in a direction at one
point, then they do so in some direction at the points nearby. -/
theorem eventually_exists_direction {f g : M → ℝ} {x : M}
    (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x) (hg : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ g x)
    {v : EuclideanSpace ℝ (Fin n)} (hv : mvfderiv (𝓡 n) f x v < 0)
    (hv' : 0 < mvfderiv (𝓡 n) g x v) :
    ∀ᶠ y in 𝓝 x, ∃ w : EuclideanSpace ℝ (Fin n), mvfderiv (𝓡 n) f y w < 0 ∧
      0 < mvfderiv (𝓡 n) g y w := by
  let T (f : M → ℝ) : M → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    inTangentCoordinates (𝓡 n) 𝓘(ℝ, ℝ) id f (mfderiv (𝓡 n) 𝓘(ℝ, ℝ) f) x
  have h1 {y : M} (hy : y ∈ (chartAt (EuclideanSpace ℝ (Fin n)) x).source) :
      ∃ A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n), ∀ (f : M → ℝ) v,
        T f y v = mvfderiv (𝓡 n) f y (A v) := by
    obtain ⟨A, hA⟩ := isInvertible_mfderivWithin_extChartAt_symm (I := 𝓡 n) (x := x)
      ((extChartAt (𝓡 n) x).map_source (x := y) (by rwa [extChartAt_source]))
    refine ⟨A, fun f v => ?_⟩
    simp only [T]
    rw [inTangentCoordinates_eq_mfderiv_comp (by exact hy) (by rw [chartAt_self_eq]; trivial)]
    simp only [id_eq]
    rw [← hA, extChartAt_model_space_eq_id, PartialEquiv.refl_coe, mfderiv_id]
    rfl
  obtain ⟨A, hA⟩ := h1 (mem_chart_source _ x)
  have h2 (f : M → ℝ) (hf : ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f x) :
      ContinuousAt (fun y => T f y (A.symm v)) x :=
    (hf.mfderiv_const (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const
  have h3 (f : M → ℝ) : T f x (A.symm v) = mvfderiv (𝓡 n) f x v := by
    rw [hA, A.apply_symm_apply]
  filter_upwards [(h2 f hf).eventually (eventually_lt_nhds ((h3 f).trans_lt hv)),
    (h2 g hg).eventually (eventually_gt_nhds (hv'.trans_eq (h3 g).symm)),
    (chartAt (EuclideanSpace ℝ (Fin n)) x).open_source.mem_nhds (mem_chart_source _ x)]
    with y hy hy' hys
  obtain ⟨B, hB⟩ := h1 hys
  exact ⟨B (A.symm v), by rwa [← hB], by rwa [← hB]⟩

omit [IsManifold (𝓡 n) ∞ M] in
/-- The derivative of a function vanishes at a zero near which the function is nowhere negative. -/
theorem mvfderiv_eq_zero_of_nonneg {g : M → ℝ} {x : M}
    (hg : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) g x) (h0 : ∀ᶠ y in 𝓝 x, 0 ≤ g y) (hx : g x = 0)
    (v : EuclideanSpace ℝ (Fin n)) : mvfderiv (𝓡 n) g x v = 0 := by
  obtain ⟨c, hc0, hc, hcg⟩ := exists_curve x v
  refine IsLocalMin.hasDerivAt_eq_zero (f := g ∘ c) (a := 0) ?_ (hcg g hg)
  filter_upwards [hc.eventually (p := fun y => 0 ≤ g y) (by rwa [hc0])] with t ht
  rwa [comp_apply, comp_apply, hc0, hx]

variable [T2Space M] [SigmaCompactSpace M]

/-- **A global equation.**  A closed set with compact frontier which has regular local equations at
the points of its frontier has a global one. -/
theorem exists_boundaryFunction {N : Set M} (hN : IsClosed N) (hNc : IsCompact (frontier N))
    (hloc : ∀ x ∈ frontier N, ∃ f : M → ℝ, (∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f y) ∧
      (∀ᶠ y in 𝓝 x, y ∈ N ↔ 0 ≤ f y) ∧ mvfderiv (𝓡 n) f x ≠ 0) :
    ∃ F : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ F ∧ (∀ y, y ∈ N ↔ 0 ≤ F y) ∧
      (∀ y ∈ interior N, 0 < F y) ∧ ∀ x ∈ frontier N, mvfderiv (𝓡 n) F x ≠ 0 := by
  let Out (x : M) (v : EuclideanSpace ℝ (Fin n)) : Prop := ∃ f : M → ℝ,
    MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f x ∧ (∀ᶠ y in 𝓝 x, y ∈ N ↔ 0 ≤ f y) ∧
      mvfderiv (𝓡 n) f x v < 0
  obtain ⟨u, hu, hu0, hu1, hud⟩ : ∃ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ y ∈ N, 0 ≤ u y) ∧ (∀ y ∉ N, u y ≤ 0) ∧ ∀ x ∈ frontier N, ∀ v, Out x v →
        mvfderiv (𝓡 n) u x v ≤ 0 ∧ (x ∈ frontier N → mvfderiv (𝓡 n) u x v < 0) := by
    refine hNc.induction_on (p := fun t => ∃ u : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u ∧
      (∀ y ∈ N, 0 ≤ u y) ∧ (∀ y ∉ N, u y ≤ 0) ∧ ∀ x ∈ frontier N, ∀ v, Out x v →
        mvfderiv (𝓡 n) u x v ≤ 0 ∧ (x ∈ t → mvfderiv (𝓡 n) u x v < 0)) ?_ ?_ ?_ fun x hx => ?_
    · refine ⟨fun _ => 0, contMDiff_const, fun _ _ => le_rfl, fun _ _ => le_rfl, fun x _ v _ => ?_⟩
      rw [mvfderiv_const]
      exact ⟨le_rfl, fun h => h.elim⟩
    · rintro s t hst ⟨u, hu, hu0, hu1, hud⟩
      exact ⟨u, hu, hu0, hu1, fun x hx v hv => ⟨(hud x hx v hv).1, fun h =>
        (hud x hx v hv).2 (hst h)⟩⟩
    · rintro s t ⟨u, hu, hu0, hu1, hud⟩ ⟨w, hw, hw0, hw1, hwd⟩
      refine ⟨fun y => u y + w y, hu.add hw, fun y hy => add_nonneg (hu0 y hy) (hw0 y hy),
        fun y hy => add_nonpos (hu1 y hy) (hw1 y hy), fun x hx v hv => ?_⟩
      rw [mvfderiv_fun_add (hu.mdifferentiableAt (by simp)) (hw.mdifferentiableAt (by simp))]
      have h1 := hud x hx v hv
      have h2 := hwd x hx v hv
      exact ⟨add_nonpos h1.1 h2.1, fun h => h.elim (fun h => add_neg_of_neg_of_nonpos (h1.2 h) h2.1)
        fun h => add_neg_of_nonpos_of_neg h1.1 (h2.2 h)⟩
    · obtain ⟨f, hf, hfN, hfd⟩ := hloc x hx
      have hreg : ∀ᶠ y in 𝓝 x, mvfderiv (𝓡 n) f y ≠ 0 := by
        obtain ⟨v, hv⟩ := exists_apply_neg (E := EuclideanSpace ℝ (Fin n)) hfd
        refine (eventually_exists_direction hf.self_of_nhds hf.self_of_nhds.neg hv (by
          rw [mvfderiv_fun_neg]; exact neg_pos.2 hv)).mono fun y hy h => ?_
        obtain ⟨w, hw, -⟩ := hy
        rw [h] at hw
        exact lt_irrefl _ hw
      obtain ⟨O, hO, hOo, hxO⟩ := eventually_nhds_iff.1 (hf.and (hfN.and hreg))
      obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 n) x).mem_iff.1
        (hOo.mem_nhds hxO)
      have hsupp : tsupport (fun y => χ y * f y) ⊆ tsupport χ := tsupport_mul_subset_left
      refine ⟨{y | 0 < χ y}, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const χ.continuous).mem_nhds (by simp)),
        fun y => χ y * f y, contMDiff_of_tsupport fun y hy =>
          χ.contMDiff.contMDiffAt.mul (hO y (hχ (hsupp hy))).1, fun y hy => ?_, fun y hy => ?_,
          fun y hy v hv => ?_⟩
      · by_cases h : χ y = 0
        · exact (mul_eq_zero_of_left h _).ge
        · exact mul_nonneg χ.nonneg ((hO y (hχ (subset_tsupport _ h))).2.1.1 hy)
      · by_cases h : χ y = 0
        · exact (mul_eq_zero_of_left h _).le
        · exact mul_nonpos_of_nonneg_of_nonpos χ.nonneg
            (le_of_lt (not_le.1 fun h' => hy ((hO y (hχ (subset_tsupport _ h))).2.1.2 h')))
      · by_cases h : y ∈ O
        · obtain ⟨g, hg, hgN, hgv⟩ := hv
          have hfy : ∀ᶠ z in 𝓝 y, z ∈ N ↔ 0 ≤ f z := by
            filter_upwards [hOo.mem_nhds h] with z hz using (hO z hz).2.1
          have hfy' : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) f y :=
            (hO y h).1.mdifferentiableAt (by simp)
          have h1 := mvfderiv_neg_of_frontier hN hy hg hgN hfy' hfy (hO y h).2.2 hgv
          have h2 : mvfderiv (𝓡 n) (fun y => χ y * f y) y v = χ y * mvfderiv (𝓡 n) f y v := by
            rw [mvfderiv_fun_mul (χ.contMDiff.mdifferentiableAt (by simp)) hfy',
              eq_zero_of_mem_frontier hN hy hfy'.continuousAt hfy, zero_smul, add_zero]
            rfl
          rw [h2]
          exact ⟨mul_nonpos_of_nonneg_of_nonpos χ.nonneg h1.le,
            fun h3 => mul_neg_of_pos_of_neg h3 h1⟩
        · have h1 : (fun y => χ y * f y) =ᶠ[𝓝 y] fun _ => 0 :=
            notMem_tsupport_iff_eventuallyEq.1 fun h2 => h (hχ (hsupp h2))
          have h2 : mvfderiv (𝓡 n) (fun y => χ y * f y) y v = 0 :=
            (DFunLike.congr_fun (h1.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ))) v).trans
              (DFunLike.congr_fun (mvfderiv_const (I := 𝓡 n) (0 : ℝ)) v)
          rw [h2]
          exact ⟨le_rfl, fun h3 => absurd (hχ (subset_tsupport _ (ne_of_gt h3))) h⟩
  obtain ⟨g, hgs, hg, hg0⟩ := isOpen_interior.exists_contMDiff_support_eq (𝓡 n) (s := interior N)
    (n := ⊤)
  obtain ⟨k, hks, hk, hk0⟩ := hN.isOpen_compl.exists_contMDiff_support_eq (𝓡 n) (n := ⊤)
  have hgN : ∀ y, g y ≠ 0 ↔ y ∈ interior N := fun y => by rw [← hgs]; rfl
  have hkN : ∀ y, k y ≠ 0 ↔ y ∉ N := fun y => by rw [← mem_compl_iff, ← hks]; rfl
  refine ⟨fun y => u y + g y - k y, (hu.add hg).sub hk, fun y => ⟨fun hy => ?_, fun hy => ?_⟩,
    fun y hy => ?_, fun x hx h => ?_⟩
  · have h1 : k y = 0 := not_not.1 (mt (hkN y).1 (not_not.2 hy))
    linarith [hu0 y hy, hg0 y]
  · by_contra hy'
    have h1 : g y = 0 := not_not.1 (mt (hgN y).1 fun h => hy' (interior_subset h))
    have h2 := (hk0 y).lt_of_ne' ((hkN y).2 hy')
    linarith [hu1 y hy']
  · have h1 := (hg0 y).lt_of_ne' ((hgN y).2 hy)
    have h2 : k y = 0 := not_not.1 (mt (hkN y).1 (not_not.2 (interior_subset hy)))
    linarith [hu0 y (interior_subset hy)]
  · obtain ⟨f, hf, hfN, hfd⟩ := hloc x hx
    obtain ⟨v, hv⟩ := exists_apply_neg (E := EuclideanSpace ℝ (Fin n)) hfd
    have h1 := (hud x hx v ⟨f, hf.self_of_nhds.mdifferentiableAt (by simp), hfN, hv⟩).2 hx
    have hxN : x ∈ N := hN.frontier_subset hx
    have h2 := mvfderiv_eq_zero_of_nonneg (hg.mdifferentiableAt (by simp)) (.of_forall hg0)
      (not_not.1 (mt (hgN x).1 (hN.frontier_eq ▸ hx).2)) v
    have h3 := mvfderiv_eq_zero_of_nonneg (hk.mdifferentiableAt (by simp)) (.of_forall hk0)
      (not_not.1 (mt (hkN x).1 (not_not.2 hxN))) v
    have h4 := DFunLike.congr_fun h v
    have h6 : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) (fun y => u y + g y) x :=
      (hu.add hg).mdifferentiableAt (by simp)
    rw [mvfderiv_fun_sub h6 (hk.mdifferentiableAt (by simp)),
      mvfderiv_fun_add (hu.mdifferentiableAt (by simp)) (hg.mdifferentiableAt (by simp))] at h4
    have h5 : mvfderiv (𝓡 n) u x v + mvfderiv (𝓡 n) g x v - mvfderiv (𝓡 n) k x v = 0 := h4
    linarith

/-- **A criterion for smooth regular neighbourhoods.**  Let `L` be smooth at the points of the
compact set `N`, with values at least zero there, and let `X` be its zero set in `N`.  If `L` has no
critical point in `N` outside `X`, and the frontier of `N` has regular local equations that decrease
in a direction in which `L` increases, then `N` is a smooth regular neighbourhood of `X`. -/
theorem isSmoothRegularNeighbourhood_of_frontier {X N : Set M} {L : M → ℝ} (hN : IsCompact N)
    (hL : ∀ x ∈ N, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ L x) (hL0 : ∀ x ∈ N, 0 ≤ L x)
    (hX : ∀ x, x ∈ X ↔ x ∈ N ∧ L x = 0) (hXN : X ⊆ interior N)
    (hreg : ∀ x ∈ N, x ∉ X → mvfderiv (𝓡 n) L x ≠ 0)
    (hloc : ∀ x ∈ frontier N, ∃ f : M → ℝ, (∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f y) ∧
      (∀ᶠ y in 𝓝 x, y ∈ N ↔ 0 ≤ f y) ∧ ∃ v : EuclideanSpace ℝ (Fin n),
        mvfderiv (𝓡 n) f x v < 0 ∧ 0 < mvfderiv (𝓡 n) L x v) :
    Supplements.IsSmoothRegularNeighbourhood n X N := by
  have hNf : IsCompact (frontier N) := hN.of_isClosed_subset isClosed_frontier
    hN.isClosed.frontier_subset
  have hloc' : ∀ x ∈ frontier N, ∃ f : M → ℝ, (∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ f y) ∧
      (∀ᶠ y in 𝓝 x, y ∈ N ↔ 0 ≤ f y) ∧ mvfderiv (𝓡 n) f x ≠ 0 := fun x hx => by
    obtain ⟨f, hf, hfN, v, hv, -⟩ := hloc x hx
    exact ⟨f, hf, hfN, fun h => lt_irrefl (0 : ℝ) (by rwa [h] at hv)⟩
  obtain ⟨F, hF, hFN, hF0, hFd⟩ := exists_boundaryFunction hN.isClosed hNf hloc'
  -- near the frontier the two functions have a common direction
  let P (y : M) : Prop := ∃ w : EuclideanSpace ℝ (Fin n), mvfderiv (𝓡 n) F y w < 0 ∧
    0 < mvfderiv (𝓡 n) L y w
  have hP : ∀ x ∈ frontier N, P x := fun x hx => by
    obtain ⟨f, hf, hfN, v, hv, hv'⟩ := hloc x hx
    exact ⟨v, mvfderiv_neg_of_frontier hN.isClosed hx (hf.self_of_nhds.mdifferentiableAt (by simp))
      hfN (hF.mdifferentiableAt (by simp)) (Eventually.of_forall hFN) (hFd x hx) hv, hv'⟩
  obtain ⟨δ, hδ, hPδ⟩ : ∃ δ > 0, ∀ x ∈ N, F x ≤ δ → P x := by
    have hK : IsCompact {x | x ∈ N ∧ ¬P x} := by
      refine hN.of_isClosed_subset (isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun x hx => ?_))
        fun x hx => hx.1
      by_cases hxN : x ∈ N
      · obtain ⟨v, hv, hv'⟩ : P x := not_not.1 fun h => hx ⟨hxN, h⟩
        filter_upwards [eventually_exists_direction hF.contMDiffAt (hL x hxN) hv hv'] with y hy h
        exact h.2 hy
      · exact mem_of_superset (hN.isClosed.isOpen_compl.mem_nhds hxN) fun y hy h => hy h.1
    rcases {x | x ∈ N ∧ ¬P x}.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun x hx _ => not_not.1 fun h' => h.subset ⟨hx, h'⟩⟩
    · obtain ⟨z, hz, hmin⟩ := hK.exists_isMinOn h hF.continuous.continuousOn
      have hz0 : 0 < F z := hF0 z (by
        by_contra h'
        exact hz.2 (hP z (hN.isClosed.frontier_eq ▸ ⟨hz.1, h'⟩)))
      refine ⟨F z / 2, half_pos hz0, fun x hx hxF => not_not.1 fun h' => ?_⟩
      have : F z ≤ F x := hmin ⟨hx, h'⟩
      linarith
  obtain ⟨C, hC0, hC⟩ : ∃ C > 0, ∀ x ∈ N, L x < C := by
    obtain ⟨C, hC⟩ := (hN.image_of_continuousOn fun x hx =>
      (hL x hx).continuousAt.continuousWithinAt).bddAbove
    exact ⟨max C 0 + 1, by positivity, fun x hx =>
      ((hC (mem_image_of_mem L hx)).trans (le_max_left C 0)).trans_lt (lt_add_one _)⟩
  set s := Real.smoothTransition
  have hs : ContDiff ℝ ∞ s := Real.smoothTransition.contDiff
  have hsd : ∀ u, HasDerivAt s (deriv s u) u := fun u =>
    (hs.differentiable (by simp) u).hasDerivAt
  have hs' : ∀ u, 0 ≤ deriv s u := fun u => Real.smoothTransition.monotone.deriv_nonneg
  set e : ℝ → ℝ := fun u => u * s u
  have he : ContDiff ℝ ∞ e := contDiff_id.mul hs
  have he0 : ∀ u ≤ 0, e u = 0 := fun u hu => by
    simp only [e, s, Real.smoothTransition.zero_of_nonpos hu, mul_zero]
  have hep : ∀ u, 0 < u → 0 < e u := fun u hu =>
    mul_pos hu (Real.smoothTransition.pos_of_pos hu)
  have hem : ∀ u v, 0 < v → u < v → e u < e v := fun u v hv huv => by
    rcases le_or_gt u 0 with hu | hu
    · exact (he0 u hu).trans_lt (hep v hv)
    · exact mul_lt_mul huv (Real.smoothTransition.monotone huv.le)
        (Real.smoothTransition.pos_of_pos hu) hv.le
  set r : M → ℝ := fun y => s (F y / δ) * L y + C * (1 - s (F y / δ)) + e (δ - F y)
  have hr1 : ∀ y, δ ≤ F y → r y = L y := fun y hy => by
    have h1 : s (F y / δ) = 1 := Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 hy)
    simp only [r, h1, he0 _ (sub_nonpos.2 hy)]
    ring
  have hr0 : ∀ y, F y ≤ 0 → r y = C + e (δ - F y) := fun y hy => by
    have h1 : s (F y / δ) = 0 :=
      Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hy hδ.le)
    simp only [r, h1]
    ring
  have hNF : ∀ y ∉ N, F y < 0 := fun y hy => not_le.1 fun h => hy ((hFN y).2 h)
  have hs0 : ∀ u, 0 ≤ s u := Real.smoothTransition.nonneg
  have hs1 : ∀ u, s u ≤ 1 := Real.smoothTransition.le_one
  have hrN : ∀ y ∈ N, e (δ - F y) ≤ r y ∧ r y ≤ C + e (δ - F y) := fun y hy => by
    have h1 := mul_nonneg (hs0 (F y / δ)) (hL0 y hy)
    have h2 := mul_nonneg hC0.le (sub_nonneg.2 (hs1 (F y / δ)))
    have h3 := mul_le_mul_of_nonneg_left (hC y hy).le (hs0 (F y / δ))
    constructor <;> simp only [r] <;> linarith
  have hen : ∀ u, 0 ≤ e u := fun u => by
    rcases le_or_gt u 0 with hu | hu
    exacts [(he0 u hu).ge, (hep u hu).le]
  have hrc : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ r := fun y => by
    have h1 : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun y => s (F y / δ) :=
      (hs.comp (contDiff_id.div_const δ)).contMDiff.comp hF
    have h2 : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun y => e (δ - F y) :=
      (he.comp (contDiff_const.sub contDiff_id)).contMDiff.comp hF
    by_cases hy : y ∈ N
    · exact ((h1.contMDiffAt.mul (hL y hy)).add (contMDiffAt_const.mul
        (contMDiffAt_const.sub h1.contMDiffAt))).add h2.contMDiffAt
    · refine (contMDiffAt_const.add h2.contMDiffAt :
        ContMDiffAt (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun y => C + e (δ - F y)) y).congr_of_eventuallyEq ?_
      filter_upwards [hF.continuous.continuousAt.eventually (eventually_lt_nhds (hNF y hy))]
        with z hz using hr0 z (le_of_lt hz)
  refine ⟨hN, r, C + e δ, add_pos hC0 (hep δ hδ), hrc, fun y => ?_, fun y => ⟨fun hy => ?_,
    fun hy => ?_⟩, Set.ext fun y => ⟨fun hy => ?_, fun hy => ?_⟩, fun x hx hxX => ?_⟩
  · by_cases hy : y ∈ N
    · exact (hen _).trans (hrN y hy).1
    · rw [hr0 y (hNF y hy).le]
      exact add_nonneg hC0.le (hen _)
  · by_cases hyN : y ∈ N
    · refine (hX y).2 ⟨hyN, ?_⟩
      rcases le_or_gt δ (F y) with h | h
      · rwa [← hr1 y h]
      · linarith [(hrN y hyN).1, hep (δ - F y) (sub_pos.2 h)]
    · linarith [hr0 y (hNF y hyN).le, hen (δ - F y)]
  · obtain ⟨hyN, hyL⟩ := (hX y).1 hy
    rw [hr1 y (not_lt.1 fun h => ?_), hyL]
    obtain ⟨w, -, hw⟩ := hPδ y hyN h.le
    refine hw.ne' (mvfderiv_eq_zero_of_nonneg ((hL y hyN).mdifferentiableAt (by simp)) ?_ hyL w)
    filter_upwards [mem_interior_iff_mem_nhds.1 (hXN hy)] with z hz using hL0 z hz
  · refine (hrN y hy).2.trans (add_le_add_right ?_ C)
    rcases ((hFN y).1 hy).eq_or_lt with h | h
    · rw [← h, sub_zero]
    · exact (hem _ _ hδ (sub_lt_self δ h)).le
  · by_contra hyN
    have h1 := hNF y hyN
    have h2 := hem δ (δ - F y) (by linarith) (by linarith)
    have h3 : r y ≤ C + e δ := hy
    linarith [hr0 y h1.le]
  · rcases lt_or_ge δ (F x) with h | h
    · intro h0
      refine hreg x hx hxX ?_
      have h1 : r =ᶠ[𝓝 x] L := by
        filter_upwards [hF.continuous.continuousAt.eventually (eventually_gt_nhds h)] with z hz
          using hr1 z (le_of_lt hz)
      exact (h1.mfderiv_eq (I := 𝓡 n) (I' := 𝓘(ℝ, ℝ))).symm.trans h0
    · intro h0
      obtain ⟨w, hw, hw'⟩ := hPδ x hx h
      obtain ⟨c, hc0, -, hcf⟩ := exists_curve x w
      have hFc := hcf F (hF.mdifferentiableAt (by simp))
      have hLc := hcf L ((hL x hx).mdifferentiableAt (by simp))
      have hrc' := hcf r (hrc.mdifferentiableAt (by simp))
      have h1 : mvfderiv (𝓡 n) r x w = 0 := DFunLike.congr_fun h0 w
      rw [h1] at hrc'
      set p := mvfderiv (𝓡 n) F x w
      set q := mvfderiv (𝓡 n) L x w
      have h2 : HasDerivAt (fun t => s ((F ∘ c) t / δ)) (deriv s (F x / δ) * (p / δ)) 0 := by
        have := (hsd ((F ∘ c) 0 / δ)).comp 0 (hFc.div_const δ)
        rwa [comp_apply, hc0] at this
      have h3 : HasDerivAt (fun t => s (δ - (F ∘ c) t)) (deriv s (δ - F x) * -p) 0 := by
        have := (hsd (δ - (F ∘ c) 0)).comp 0 (hFc.const_sub δ)
        rwa [comp_apply, hc0] at this
      have h4 := ((h2.mul hLc).add ((h2.const_sub 1).const_mul C)).add ((hFc.const_sub δ).mul h3)
      have h5 := h4.unique hrc'
      simp only [comp_apply, hc0] at h5
      have h6 : 0 < -p := neg_pos.2 hw
      have h7 := mul_nonneg (mul_nonneg (hs' (F x / δ)) (div_pos h6 hδ).le)
        (sub_nonneg.2 (hC x hx).le)
      have h8 := mul_nonneg (hs0 (F x / δ)) hw'.le
      have h9 := mul_nonneg h6.le (hs0 (δ - F x))
      have h10 := mul_nonneg (sub_nonneg.2 h) (mul_nonneg (hs' (δ - F x)) h6.le)
      have h11 : deriv s (F x / δ) * (-p / δ) * (C - L x) + s (F x / δ) * q + -p * s (δ - F x) +
          (δ - F x) * (deriv s (δ - F x) * -p) = 0 := by
        rw [← h5]
        ring
      rcases h.lt_or_eq with h | h
      · linarith [mul_pos h6 (Real.smoothTransition.pos_of_pos (sub_pos.2 h))]
      · have h12 : s (F x / δ) = 1 := by
          rw [h, div_self hδ.ne']
          exact Real.smoothTransition.one
        rw [h12, one_mul] at h8 h11
        linarith

end Checks.Tunnels
