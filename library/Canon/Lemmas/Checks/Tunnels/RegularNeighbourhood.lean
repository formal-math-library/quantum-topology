/-
A knot with thin tunnels and its smooth regular neighbourhood.
-/
import Canon.Lemmas.Analysis.Staircase
import Canon.Lemmas.Checks.Spine.Tunnels
import Canon.Lemmas.Checks.Tunnels.Continuation
import Canon.Lemmas.Checks.Tunnels.NeighbourhoodCriterion
import Canon.Lemmas.Manifold3.TunnelFilling.NormalForm

/-!
# The regular neighbourhood of a knot with tunnels

The normal form of a regular neighbourhood of a knot with tunnels is a smooth regular neighbourhood,
if the tunnels are thin.

## Main results

* `Checks.Tunnels.isSmoothRegularNeighbourhood_of_growsAt`: the criterion for thin tunnels.
-/

open Set Function Filter Complex
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace Checks.Tunnels

open Manifold3 Manifold3.TunnelFilling

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The velocity of a curve computes the derivatives of functions along it. -/
theorem exists_direction {γ : ℝ → M} {s : ℝ} {x : M} (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ s)
    (hx : γ s = x) : ∃ v : EuclideanSpace ℝ (Fin 3), ∀ (f : M → ℝ) (d : ℝ),
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f x → HasDerivAt (fun r => f (γ r)) d s →
        mvfderiv (𝓡 3) f x v = d := by
  subst hx
  exact ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s (1 : ℝ), fun f d hf h =>
    (DFunLike.congr_fun ((mfderiv_comp s (hf.mdifferentiableAt (by simp)) hγ).symm.trans
      h.hasFDerivAt.hasMFDerivAt.mfderiv) (1 : ℝ)).trans (one_smul ℝ d)⟩

/-- Smooth functions of the coordinates are smooth functions on the manifold. -/
theorem exists_apply_eq_contMDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {ψ : E → M} (hψ : ContMDiff 𝓘(ℝ, E) (𝓡 3) ∞ ψ)
    (hb : ∀ p, Bijective (mfderiv 𝓘(ℝ, E) (𝓡 3) ψ p)) {F : E → ℝ} (hF : ContDiff ℝ ∞ F)
    (h : FactorsThrough F ψ) :
    ∃ f : M → ℝ, ∀ p, f (ψ p) = F p ∧ ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f (ψ p) :=
  ⟨extend ψ F 0, fun p => ⟨h.extend_apply 0 p, Manifold.contMDiffAt_of_comp_eventuallyEq (by simp)
    hψ.contMDiffAt (hb p) hF.contMDiff.contMDiffAt (Eventually.of_forall (h.extend_apply 0))⟩⟩

variable [IsManifold (𝓡 3) ∞ M] [T2Space M] {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K} {t : ℕ}
  {φ : Fin t → E3 → M} {J : Type*} [Fintype J] {a : J → ℝ} {v : J → ℂ}

open Spine in
/-- **The neighbourhood of a knot with tunnels.**  If the function of the tube grows at the ends of
the tunnels, then the tube with the tunnels is a smooth regular neighbourhood of the graph formed by
the knot, the radii of the tube and the axes of the tunnels. -/
theorem isSmoothRegularNeighbourhood_of_growsAt [SigmaCompactSpace M]
    (hφ : IsTunnelCharts T.closedTube φ) (hv : ∀ j, ‖v j‖ = 1) {η : ℝ} (hη : 0 < η) (hη1 : η < 1)
    (hg : ∀ i q, q 0 ^ 2 + q 1 ^ 2 ≤ 4 → 1 - η ≤ |q 2| → |q 2| ≤ 1 →
      GrowsAt (spokeLevel a v T) (φ i) q)
    (hX : range (K 0) ∪ ((⋃ i, φ i '' axisSegment) ∪ ⋃ j, radius T (a j) (v j)) ⊆
      interior (T.closedTube ∪ ⋃ i, φ i '' tunnelModel)) :
    Supplements.IsSmoothRegularNeighbourhood 3
      (range (K 0) ∪ ((⋃ i, φ i '' axisSegment) ∪ ⋃ j, radius T (a j) (v j)))
      (T.closedTube ∪ ⋃ i, φ i '' tunnelModel) := by
  obtain ⟨hφ1, hφ2, hφ3⟩ := hφ
  obtain ⟨L, hLT, hLφ⟩ := exists_growsAt hφ1 hφ2 hφ3 hη hη1 hg
  set N : Set M := T.closedTube ∪ ⋃ i, φ i '' tunnelModel
  set X : Set M := range (K 0) ∪ ((⋃ i, φ i '' axisSegment) ∪ ⋃ j, radius T (a j) (v j))
  have hφc : ∀ i, Continuous (φ i) := fun i => (hφ1 i).1.contMDiff.continuous
  have hTc : IsClosed T.closedTube := T.isCompact_closedTube.isClosed
  have hmemT : ∀ i q, φ i q ∈ T.closedTube ↔ 1 ≤ |q 2| := fun i => Set.ext_iff.1 (hφ3 i)
  -- the points of the neighbourhood
  have hNe : N = T.closedTube ∪ ⋃ i, φ i '' tunnelCore := by
    refine subset_antisymm (union_subset subset_union_left (iUnion_subset fun i => ?_))
      (union_subset_union_right _ (iUnion_mono fun i => image_mono fun q hq => hq.1))
    rintro _ ⟨q, hq, rfl⟩
    rcases le_total 1 |q 2| with h | h
    · exact Or.inl ((hmemT i q).2 h)
    · exact (mem_tunnelCore hq h).imp (hmemT i q).2 fun h => mem_iUnion.2 ⟨i, q, h, rfl⟩
  have hNcases : ∀ x ∈ N, (∃ s w, ‖w‖ ≤ 1 ∧ T 0 (s, w) = x) ∨ ∃ i, ∃ q ∈ tunnelCore, φ i q = x := by
    intro x hx
    rw [hNe] at hx
    rcases hx with hx | hx
    · obtain ⟨j, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
      obtain rfl : j = 0 := Subsingleton.elim _ _
      exact Or.inl ⟨s, w, by simpa using hw, rfl⟩
    · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
      exact Or.inr ⟨i, q, hq, rfl⟩
  have hLT' : ∀ s w, ‖w‖ ≤ 1 → L =ᶠ[𝓝 (T 0 (s, w))] spokeLevel a v T := fun s w hw =>
    hLT _ (T.apply_mem_closedTube_iff.2 hw)
  have hgrow : ∀ i, ∀ q ∈ tunnelCore, GrowsAt L (φ i) q := fun i q hq => hLφ i q hq.2.2 hq.2.1
  have hLs : ∀ x ∈ N, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ L x := fun x hx => by
    rcases hNcases x hx with ⟨s, w, hw, rfl⟩ | ⟨i, q, hq, rfl⟩
    · exact (contMDiffAt_spokeLevel a v T (s, w)).congr_of_eventuallyEq (hLT' s w hw)
    · exact (hgrow i q hq).1
  have hL0 : ∀ x ∈ N, 0 ≤ L x := fun x hx => by
    rcases hNcases x hx with ⟨s, w, hw, rfl⟩ | ⟨i, q, hq, rfl⟩
    · rw [(hLT' s w hw).self_of_nhds, spokeLevel_apply]
      exact spokeFn_nonneg a v _
    · by_cases h : q 0 = 0 ∧ q 1 = 0
      · exact ((hgrow i q hq).2.1 h.1 h.2).ge
      · exact ((hgrow i q hq).2.2 (not_and_or.1 h)).1.le
  have hray : ∀ j (r : ℝ), (r : ℂ) * v j * conj (v j) = r := fun j r => by
    rw [mul_assoc, mul_conj, normSq_eq_norm_sq, hv, one_pow, ofReal_one, mul_one]
  have hXL : ∀ x, x ∈ X ↔ x ∈ N ∧ L x = 0 := by
    refine fun x => ⟨fun hx => ⟨interior_subset (hX hx), ?_⟩, fun ⟨hx, hx0⟩ => ?_⟩
    · rcases hx with ⟨s, rfl⟩ | hx | hx
      · rw [← T.core 0 s, (hLT' s 0 (by simp)).self_of_nhds, spokeLevel_apply]
        exact (spokeFn_eq_zero_iff a v).2 (.inl rfl)
      · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hx
        exact (hgrow i q (axisSegment_subset hq)).2.1 hq.1 hq.2.1
      · obtain ⟨j, r, hr, rfl⟩ := mem_iUnion.1 hx
        dsimp only
        rw [(hLT' _ _ (by simpa [hv, abs_of_nonneg hr.1] using hr.2)).self_of_nhds,
          spokeLevel_apply]
        refine (spokeFn_eq_zero_iff a v).2 (.inr ⟨j, by simp, ?_⟩)
        rw [hray]
        exact ⟨hr.1, ofReal_im r⟩
    · rcases hNcases x hx with ⟨s, w, hw, rfl⟩ | ⟨i, q, hq, rfl⟩
      · rw [(hLT' s w hw).self_of_nhds, spokeLevel_apply, spokeFn_eq_zero_iff] at hx0
        rcases hx0 with h | ⟨j, hj, h1, h2⟩
        · obtain rfl : w = 0 := h
          exact .inl ⟨s, (T.core 0 s).symm⟩
        · obtain ⟨k, hk⟩ := (Real.cos_eq_one_iff _).1 hj
          set r := (w * conj (v j)).re
          have h3 : w * conj (v j) = r := Complex.ext rfl (h2.trans (ofReal_im r).symm)
          have h4 : w = r * v j := by
            rw [← h3, mul_assoc, mul_comm (conj _), mul_conj, normSq_eq_norm_sq, hv, one_pow,
              ofReal_one, mul_one]
          have h5 : s = a j + k * (2 * Real.pi) := by linarith
          refine .inr (.inr (mem_iUnion.2 ⟨j, r, ⟨h1, ?_⟩, ?_⟩))
          · rwa [h4, norm_mul, hv, mul_one, norm_real, Real.norm_of_nonneg h1] at hw
          · dsimp only
            rw [h5, T.apply_add_int_mul, ← h4]
      · have h : q 0 = 0 ∧ q 1 = 0 := by
          by_contra h
          exact ((hgrow i q hq).2.2 (not_and_or.1 h)).1.ne' hx0
        exact .inr (.inl (mem_iUnion.2 ⟨i, q, ⟨h.1, h.2, hq.2.1⟩, rfl⟩))
  -- the directions along which the function grows
  have hTd : ∀ s w, ‖w‖ ≤ 1 → T 0 (s, w) ∉ X → ∃ u : EuclideanSpace ℝ (Fin 3),
      0 < mvfderiv (𝓡 3) L (T 0 (s, w)) u ∧ ∀ (f : M → ℝ) (d : ℝ),
        ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f (T 0 (s, w)) →
          HasDerivAt (fun r : ℝ => f (T 0 (s, r * w))) d 1 →
            mvfderiv (𝓡 3) f (T 0 (s, w)) u = d := by
    intro s w hw hx
    have hc : ContDiff ℝ ∞ fun r : ℝ => ((s, r * w) : ℝ × ℂ) :=
      contDiff_const.prodMk (ofRealCLM.contDiff.mul contDiff_const)
    obtain ⟨u, hu⟩ := exists_direction (γ := fun r : ℝ => T 0 (s, r * w)) (s := 1)
      (x := T 0 (s, w)) (((T.contMDiff_self 0).comp hc.contMDiff).mdifferentiableAt (by simp))
      (by simp)
    refine ⟨u, ?_, hu⟩
    obtain ⟨d, hd, h⟩ := exists_hasDerivAt_spokeFn a v s w
    have hN : T 0 (s, w) ∈ N := .inl (T.apply_mem_closedTube_iff.2 hw)
    have h0 : spokeFn a v (s, w) ≠ 0 := fun h0 => hx ((hXL _).2 ⟨hN, by
      rw [(hLT' s w hw).self_of_nhds, spokeLevel_apply, h0]⟩)
    have h1 := (spokeFn_nonneg a v (s, w)).lt_of_ne' h0
    rw [hu L d (hLs _ hN) (h.congr_of_eventuallyEq ?_)]
    · linarith
    · have h2 : Tendsto (fun r : ℝ => T 0 (s, r * w)) (𝓝 1) (𝓝 (T 0 (s, w))) :=
        ((T.continuous 0).comp hc.continuous).tendsto' 1 _ (by simp)
      filter_upwards [h2.eventually (hLT' s w hw)] with r hr
      rw [hr, spokeLevel_apply]
  have hφd : ∀ i, ∀ q ∈ tunnelCore, φ i q ∉ X → ∃ u : EuclideanSpace ℝ (Fin 3),
      0 < mvfderiv (𝓡 3) L (φ i q) u ∧ ∀ (f : M → ℝ) (d : ℝ),
        ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f (φ i q) →
          HasDerivAt (fun r : ℝ => f (φ i (thin r q))) d 1 → mvfderiv (𝓡 3) f (φ i q) u = d := by
    intro i q hq hx
    have hc : ContDiff ℝ ∞ fun r : ℝ => thin r q := by
      rw [contDiff_piLp]
      intro i
      fin_cases i
      exacts [contDiff_id.mul contDiff_const, contDiff_id.mul contDiff_const, contDiff_const]
    obtain ⟨u, hu⟩ := exists_direction (γ := fun r : ℝ => φ i (thin r q)) (s := 1) (x := φ i q)
      (((hφ1 i).1.contMDiff.comp hc.contMDiff).mdifferentiableAt (by simp)) (by rw [thin_one])
    refine ⟨u, ?_, hu⟩
    obtain ⟨h1, h2, h3⟩ := hgrow i q hq
    have hq0 : q 0 ≠ 0 ∨ q 1 ≠ 0 := by
      by_contra! h
      exact hx ((hXL _).2 ⟨hNe ▸ .inr (mem_iUnion.2 ⟨i, q, hq, rfl⟩), h2 h.1 h.2⟩)
    obtain ⟨-, d, hd, h⟩ := h3 hq0
    rwa [hu L d h1 h]
  have hNc : IsCompact N := by
    rw [hNe]
    exact T.isCompact_closedTube.union (isCompact_iUnion fun i =>
      isCompact_tunnelCore.image (hφc i))
  refine isSmoothRegularNeighbourhood_of_frontier hNc hLs hL0 hXL hX (fun x hx hxX h => ?_)
    fun x hx => ?_
  · rcases hNcases x hx with ⟨s, w, hw, rfl⟩ | ⟨i, q, hq, rfl⟩
    · obtain ⟨u, hu, -⟩ := hTd s w hw hxX
      rw [h] at hu
      exact lt_irrefl _ hu
    · obtain ⟨u, hu, -⟩ := hφd i q hq hxX
      rw [h] at hu
      exact lt_irrefl _ hu
  have hxN : x ∈ N := hNc.isClosed.frontier_subset hx
  have hxX : x ∉ X := fun h => hx.2 (hX h)
  -- the local equation of the tube
  obtain ⟨f₀, hf₀⟩ := exists_apply_eq_contMDiffAt (T.contMDiff_self 0) (T.mfderiv_self_bijective 0)
    (F := fun p => 1 - ‖p.2‖ ^ 2) (contDiff_const.sub ((contDiff_norm_sq ℝ).comp contDiff_snd))
    fun p p' h => by
      have h1 := (T.injective (s := p.1) (w := p.2) (t := p'.1) (w' := p'.2) h).2.1
      simp only [h1]
  have hT₀ : ∀ s w, ∀ᶠ y in 𝓝 (T 0 (s, w)), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f₀ y ∧
      (y ∈ T.closedTube ↔ 0 ≤ f₀ y) := fun s w => by
    filter_upwards [(T.isOpenMap 0).isOpen_range.mem_nhds (mem_range_self (s, w))]
    rintro _ ⟨⟨s', w'⟩, rfl⟩
    refine ⟨(hf₀ _).2, ?_⟩
    rw [(hf₀ _).1, T.apply_mem_closedTube_iff, sub_nonneg, sq_le_one_iff₀ (norm_nonneg _)]
  have hTu : ∀ s w, ‖w‖ = 1 → HasDerivAt (fun r : ℝ => f₀ (T 0 (s, r * w))) (-2) 1 :=
    fun s w hw => by
      have h1 : (fun r : ℝ => f₀ (T 0 (s, r * w))) = fun r => 1 - r ^ 2 := by
        funext r
        rw [(hf₀ _).1, norm_mul, hw, mul_one, norm_real, Real.norm_eq_abs, sq_abs]
      rw [h1]
      exact ((hasDerivAt_pow 2 (1 : ℝ)).const_sub 1).congr_deriv (by simp)
  by_cases hc : x ∈ ⋃ i, φ i '' tunnelCore
  · obtain ⟨i, q, hq, rfl⟩ := mem_iUnion.1 hc
    have hb : ∀ q, Bijective (mfderiv (𝓡 3) (𝓡 3) (φ i) q) := fun q =>
      (((hφ1 i).1 q).mfderivToContinuousLinearEquiv (by simp)).bijective
    have hcoord : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : E3 => q i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
    set χ := Real.smoothTransition
    set R : E3 → ℝ := fun q => q 0 ^ 2 + q 1 ^ 2
    have hR : ContDiff ℝ ∞ R := ((hcoord 0).pow 2).add ((hcoord 1).pow 2)
    have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff
    obtain ⟨f, hf⟩ := exists_apply_eq_contMDiffAt (hφ1 i).1.contMDiff hb
      (F := fun q => q 2 ^ 2 - 1) (((hcoord 2).pow 2).sub contDiff_const)
      ((hφ1 i).2.factorsThrough _)
    obtain ⟨g, hg⟩ := exists_apply_eq_contMDiffAt (hφ1 i).1.contMDiff hb
      (F := fun q => 2 * (1 - χ (R q))) (contDiff_const.mul (contDiff_const.sub (hχ.comp hR)))
      ((hφ1 i).2.factorsThrough _)
    have hNφ : ∀ q', φ i q' ∈ N ↔ q' ∈ tunnelModel := fun q' => by
      refine ⟨fun h => ?_, fun h => .inr (mem_iUnion.2 ⟨i, q', h, rfl⟩)⟩
      rcases h with h | h
      · rw [tunnelModel_eq]
        exact .inl ((hmemT i q').1 h)
      · obtain ⟨j, p, hp, h⟩ := mem_iUnion.1 h
        obtain rfl : j = i := by
          by_contra hij
          exact disjoint_left.1 (hφ2 hij) (mem_range_self p) (h ▸ mem_range_self q')
        rwa [← (hφ1 j).2 h]
    have hnear : ∀ᶠ y in 𝓝 (φ i q), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => f y + g y) y ∧
        (y ∈ N ↔ 0 ≤ f y + g y) ∧ (y ∈ T.closedTube ↔ 0 ≤ f y) ∧ 0 ≤ g y := by
      filter_upwards [(hφ1 i).1.isOpenMap.isOpen_range.mem_nhds (mem_range_self q)]
      rintro _ ⟨q', rfl⟩
      refine ⟨(hf q').2.add (hg q').2, ?_, ?_, ?_⟩
      · rw [hNφ, (hf q').1, (hg q').1, sub_add_eq_add_sub, sub_nonneg]
        rfl
      · rw [hmemT, (hf q').1, sub_nonneg, one_le_sq_iff_one_le_abs]
      · rw [(hg q').1]
        exact mul_nonneg two_pos.le (sub_nonneg.2 (Real.smoothTransition.le_one _))
    have hfN := hnear.mono fun y h => h.2.1
    have h0 : q 2 ^ 2 - 1 + 2 * (1 - χ (R q)) = 0 := by
      have h := eq_zero_of_mem_frontier hNc.isClosed hx hnear.self_of_nhds.1.continuousAt hfN
      rwa [(hf q).1, (hg q).1] at h
    refine ⟨fun y => f y + g y, hnear.mono fun y h => h.1, hfN, ?_⟩
    rcases hq.2.1.lt_or_eq with hz | hz
    · obtain ⟨u, hu, hu'⟩ := hφd i q hq hxX
      refine ⟨u, ?_, hu⟩
      have hz' : q 2 ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2 hz
      have hR0 : 0 < R q := by
        by_contra! h
        have h1 : χ (R q) = 0 := Real.smoothTransition.zero_of_nonpos h
        rw [h1] at h0
        linarith [sq_nonneg (q 2)]
      have hR1 : R q < 1 := by
        by_contra! h
        have h1 : χ (R q) = 1 := Real.smoothTransition.one_of_one_le h
        rw [h1] at h0
        linarith
      have h1 : HasDerivAt (fun r : ℝ => r ^ 2 * R q) (2 * R q) 1 :=
        ((hasDerivAt_pow 2 (1 : ℝ)).mul_const _).congr_deriv (by simp)
      have h2 : HasDerivAt (fun r : ℝ => χ (r ^ 2 * R q)) (deriv χ (R q) * (2 * R q)) 1 := by
        have h3 := (hχ.differentiable (by simp) (1 ^ 2 * R q)).hasDerivAt.comp (1 : ℝ) h1
        rwa [one_pow, one_mul] at h3
      rw [hu' _ _ hnear.self_of_nhds.1 (((h2.const_sub 1).const_mul 2).const_add (q 2 ^ 2 - 1)
        |>.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_))]
      · have h3 := mul_pos (Real.deriv_smoothTransition_pos hR0 hR1) (mul_pos two_pos hR0)
        linarith
      · have h3 : R (thin r q) = r ^ 2 * R q := by
          simp only [R, thin]
          simp
          ring
        dsimp only
        rw [(hf _).1, (hg _).1, h3]
        rfl
    · have hz' : q 2 ^ 2 = 1 := by rw [← sq_abs, hz, one_pow]
      have hxT : φ i q ∈ T.closedTube := (hmemT i q).2 hz.ge
      have hxT' : φ i q ∈ frontier T.closedTube :=
        ⟨subset_closure hxT, fun h => hx.2 (interior_mono subset_union_left h)⟩
      have hgq : g (φ i q) = 0 := by
        rw [(hg q).1]
        linarith
      obtain ⟨j, ⟨s, w⟩, ⟨-, hw⟩, hsw⟩ := mem_iUnion.1 hxT
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rw [mem_closedBall_zero_iff] at hw
      rw [← hsw] at hxX hxT' hgq hnear ⊢
      have hw1 : ‖w‖ = 1 := by
        have h := eq_zero_of_mem_frontier hTc hxT' (hf₀ (s, w)).2.continuousAt
          ((hT₀ s w).mono fun y h => h.2)
        rw [(hf₀ _).1, sub_eq_zero] at h
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).1 h.symm
      obtain ⟨u, hu, hu'⟩ := hTd s w hw hxX
      refine ⟨u, ?_, hu⟩
      have hfs : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f (T 0 (s, w)) := hsw ▸ (hf q).2
      have hgs : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ g (T 0 (s, w)) := hsw ▸ (hg q).2
      have hfr : mvfderiv (𝓡 3) f (T 0 (s, w)) ≠ 0 := fun h => by
        obtain ⟨u', hu'⟩ := exists_direction (γ := fun r : ℝ => φ i (r • q)) (s := 1)
          (x := T 0 (s, w)) (((hφ1 i).1.contMDiff.comp
            (contDiff_id.smul contDiff_const).contMDiff).mdifferentiableAt (by simp))
          (by rw [one_smul, hsw])
        have h1 : HasDerivAt (fun r : ℝ => f (φ i (r • q))) 2 1 := by
          have h2 : (fun r : ℝ => f (φ i (r • q))) = fun r => r ^ 2 - 1 := by
            funext r
            rw [(hf _).1, PiLp.smul_apply, smul_eq_mul, mul_pow, hz', mul_one]
          rw [h2]
          exact ((hasDerivAt_pow 2 (1 : ℝ)).sub_const 1).congr_deriv (by simp)
        have h3 := hu' f 2 hfs h1
        rw [h] at h3
        exact two_ne_zero h3.symm
      have h1 := mvfderiv_neg_of_frontier hTc hxT' ((hf₀ (s, w)).2.mdifferentiableAt (by simp))
        ((hT₀ s w).mono fun y h => h.2) (hfs.mdifferentiableAt (by simp))
        (hnear.mono fun y h => h.2.2.1) hfr (v := u)
        (by rw [hu' f₀ (-2) (hf₀ _).2 (hTu s w hw1)]; norm_num)
      have h2 := mvfderiv_eq_zero_of_nonneg (hgs.mdifferentiableAt (by simp))
        (hnear.mono fun y h => h.2.2.2) hgq u
      rw [mvfderiv_fun_add (hfs.mdifferentiableAt (by simp)) (hgs.mdifferentiableAt (by simp))]
      exact (congrArg (mvfderiv (𝓡 3) f (T 0 (s, w)) u + ·) h2).trans_lt (by rwa [add_zero])
  · obtain ⟨s, w, hw, rfl⟩ := (hNcases x hxN).resolve_right fun ⟨i, q, hq, h⟩ =>
      hc (mem_iUnion.2 ⟨i, q, hq, h⟩)
    have hU : IsOpen (⋃ i, φ i '' tunnelCore)ᶜ := (isClosed_iUnion_of_finite fun i =>
      (isCompact_tunnelCore.image (hφc i)).isClosed).isOpen_compl
    have hfN : ∀ᶠ y in 𝓝 (T 0 (s, w)), y ∈ N ↔ 0 ≤ f₀ y := by
      filter_upwards [hT₀ s w, hU.mem_nhds hc] with y hy hy'
      rw [← hy.2, hNe]
      exact or_iff_left hy'
    have hw1 : ‖w‖ = 1 := by
      have h := eq_zero_of_mem_frontier hNc.isClosed hx (hf₀ (s, w)).2.continuousAt hfN
      rw [(hf₀ _).1, sub_eq_zero] at h
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).1 h.symm
    obtain ⟨u, hu, hu'⟩ := hTd s w hw hxX
    refine ⟨f₀, (hT₀ s w).mono fun y h => h.1, hfN, u, ?_, hu⟩
    rw [hu' f₀ (-2) (hf₀ _).2 (hTu s w hw1)]
    norm_num

end Checks.Tunnels
