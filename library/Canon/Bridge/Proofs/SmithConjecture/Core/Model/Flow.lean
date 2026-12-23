/-
Collars of invariant regular levels by flows commuting with a periodic map.
-/
import Canon.Other.Proofs.Lemmas.Manifold.FlowCollar
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Equivariant collars of a regular level

A smooth periodic map of a compact manifold carries the fields to fields by its differential. The
average of the translates of a field along which an invariant function rises at unit speed rises at
unit speed too, and its flow commutes with the map.

## Main results

* `SmithConjecture.exists_equivariant_field`: the averaged field;
* `SmithConjecture.exists_isFlowCollar_of_flow`: a band for a given flow;
* `SmithConjecture.exists_equivariant_isFlowCollar`: the equivariant collar.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace SmithConjecture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {g : M → M} {p : ℕ}

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A periodic smooth map and a field along which an invariant function rises at unit speed give
such a field commuting with the map. -/
theorem exists_equivariant_field (hp : 0 < p) (hper : g^[p] = id)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g) {W : Set M} (hW : IsOpen W) (hWg : MapsTo g W W)
    {F : M → ℝ} (hF : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F W) (hFg : ∀ x ∈ W, F (g x) = F x)
    {X : (y : M) → TangentSpace 𝓘(ℝ, E) y}
    (hX : CMDiff ∞ (fun y ↦ (⟨y, X y⟩ : TangentBundle 𝓘(ℝ, E) M))) {V : Set M}
    (hVW : V ⊆ W) (hXF : ∀ y ∈ V, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) F y (X y) = (1 : ℝ)) :
    ∃ Y : (y : M) → TangentSpace 𝓘(ℝ, E) y,
      CMDiff ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle 𝓘(ℝ, E) M)) ∧
      (∀ y, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g y (Y y) = Y (g y)) ∧
      ∀ y, (∀ i ≤ p, g^[i] y ∈ V) → mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) F y (Y y) = (1 : ℝ) := by
  have hgi : ∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g^[i] := fun i => by
    induction i with
    | zero => exact contMDiff_id
    | succ i ih => rw [iterate_succ']; exact hg.comp ih
  have hWi : ∀ i, MapsTo g^[i] W W := fun i => hWg.iterate i
  have hFi : ∀ i, ∀ x ∈ W, F (g^[i] x) = F x := fun i => by
    induction i with
    | zero => exact fun _ _ => rfl
    | succ i ih => exact fun x hx => by rw [iterate_succ_apply', hFg _ (hWi i hx), ih x hx]
  have hback : ∀ i ≤ p, ∀ y, g^[i] (g^[p - i] y) = y := fun i hi y => by
    rw [← iterate_add_apply, Nat.add_sub_cancel' hi, hper, id]
  -- derivatives as maps of the model space, so that their values can be rewritten along equations
  let D : (M → M) → M → (E →L[ℝ] E) := fun f y => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) f y
  let dF : M → (E →L[ℝ] ℝ) := fun y => mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) F y
  let X' : M → E := fun y => X y
  let Z : ℕ → M → E := fun i y => D g^[i] (g^[p - i] y) (X' (g^[p - i] y))
  have hZs : ∀ i ≤ p, CMDiff ∞ (fun y ↦
      (⟨y, (show TangentSpace 𝓘(ℝ, E) y from Z i y)⟩ : TangentBundle 𝓘(ℝ, E) M)) := by
    intro i hi
    refine ((ContMDiff.contMDiff_tangentMap (hgi i) (by simp)).comp
      (hX.comp (hgi (p - i)))).congr fun y => ?_
    exact Bundle.TotalSpace.ext (hback i hi y).symm HEq.rfl
  have hchain : ∀ i z u, D g^[i + 1] z u = D g (g^[i] z) (D g^[i] z u) := fun i z u => by
    have := mfderiv_comp z (g := g) (f := g^[i]) ((hg _).mdifferentiableAt (by simp))
      ((hgi i z).mdifferentiableAt (by simp))
    simp only [D, iterate_succ', this]
    rfl
  have hstep : ∀ i < p, ∀ y, D g y (Z i y) = Z (i + 1) (g y) := by
    intro i hi y
    have he : g^[p - (i + 1)] (g y) = g^[p - i] y := by
      rw [← iterate_succ_apply, show (p - (i + 1)).succ = p - i by omega]
    show _ = D g^[i + 1] (g^[p - (i + 1)] (g y)) (X' (g^[p - (i + 1)] (g y)))
    rw [he, hchain, hback i hi.le y]
  have hcycle : ∀ y, Z p y = Z 0 y := fun y => by
    simp only [Z, Nat.sub_self, Nat.sub_zero, hper, iterate_zero, id]
  let S : M → E := fun y => ∑ i ∈ Finset.range p, Z i y
  refine ⟨fun y => (p : ℝ)⁻¹ • S y, ?_, fun y => ?_, fun y hy => ?_⟩
  · exact ContMDiff.const_smul_section (ContMDiff.sum_section fun i hi =>
      hZs i (Finset.mem_range.1 hi).le)
  · show D g y ((p : ℝ)⁻¹ • S y) = (p : ℝ)⁻¹ • S (g y)
    rw [map_smul, map_sum, Finset.sum_congr rfl fun i hi => hstep i (Finset.mem_range.1 hi) y]
    have := Finset.sum_range_succ' (fun i => Z i (g y)) p
    rw [Finset.sum_range_succ, hcycle] at this
    rw [← add_right_cancel this]
  · show dF y ((p : ℝ)⁻¹ • S y) = 1
    have hterm : ∀ i ∈ Finset.range p, dF y (Z i y) = 1 := by
      intro i hi
      set z := g^[p - i] y with hz
      have hzy : g^[i] z = y := hback i (Finset.mem_range.1 hi).le y
      have hzV : z ∈ V := hy _ (Nat.sub_le p i)
      have hcomp := mfderiv_comp z (g := F) (f := g^[i])
        ((hF.contMDiffAt (hW.mem_nhds (hWi i (hVW hzV)))).mdifferentiableAt (by simp))
        ((hgi i z).mdifferentiableAt (by simp))
      have heq : F ∘ g^[i] =ᶠ[𝓝 z] F := by
        filter_upwards [hW.mem_nhds (hVW hzV)] with x hx using hFi i x hx
      rw [heq.mfderiv_eq] at hcomp
      show dF y (D g^[i] z (X' z)) = 1
      rw [← hzy]
      exact (DFunLike.congr_fun hcomp (X z)).symm.trans (hXF z hzV)
    rw [map_smul, map_sum, Finset.sum_congr rfl hterm]
    simp [hp.ne']

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- A given flow along which a function rises at unit speed on an open set around a compact part
of its zero level has a band about that part. -/
theorem exists_isFlowCollar_of_flow {W : Set M} (hW : IsOpen W)
    {F : M → ℝ} (hF : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F W) {C : Set M} (hC : IsCompact C)
    (h0 : ∀ x ∈ C, F x = 0) {Y : M → E} (hY : CMDiff ∞ (fun x ↦
      (⟨x, (show TangentSpace 𝓘(ℝ, E) x from Y x)⟩ : TangentBundle 𝓘(ℝ, E) M)))
    {Φ : ℝ → M → M} (hΦ0 : ∀ x, Φ 0 x = x) (hadd : ∀ s t x, Φ (s + t) x = Φ s (Φ t x))
    (hint : ∀ x, IsMIntegralCurve (fun t => Φ t x)
      (fun y => (show TangentSpace 𝓘(ℝ, E) y from Y y)))
    (hΦ : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun q : ℝ × M => Φ q.1 q.2)
    {V : Set M} (hV : IsOpen V) (hCV : C ⊆ V) (hVW : V ⊆ W)
    (hYF : ∀ y ∈ V, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) F y (Y y) = (1 : ℝ)) :
    ∃ (δ : ℝ) (Ω : Set M), Canon.IsFlowCollar F Φ Y δ Ω ∧ C ⊆ Ω ∧ Ω ⊆ V ∧ 0 < δ := by
  have hflow : Continuous fun q : M × ℝ => Φ q.2 q.1 := hΦ.continuous.comp continuous_swap
  -- the points whose flow lines stay in the open set for a given time
  let band : ℝ → Set M := fun r => {x | ∀ t ∈ Icc (-r) r, Φ t x ∈ V}
  have hband : ∀ r, IsOpen (band r) := fun r => isOpen_iff_eventually.2 fun x hx =>
    isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      (hflow.tendsto (x, t)).eventually_mem (hV.mem_nhds (hx t ht))
  have hrise : ∀ r x, x ∈ band r → ∀ t ∈ Icc (-r) r, F (Φ t x) = F x + t := by
    intro r x hx t ht
    have hd : ∀ u ∈ Icc (-r) r, HasDerivAt (fun u => F (Φ u x) - u) 0 u := fun u hu => by
      have h1 := (((hF.contMDiffAt (hW.mem_nhds (hVW (hx u hu)))).mdifferentiableAt
        (by simp)).hasMFDerivAt.comp u (hint x u)).hasFDerivAt
      let L : ℝ →L[ℝ] ℝ := (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) F (Φ u x)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (Φ u x)))
      have h2 : HasFDerivAt (fun u => F (Φ u x)) L u := h1
      have hL : L 1 = 1 :=
        (congrArg (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) F (Φ u x)) (one_smul ℝ (Y (Φ u x)))).trans
          (hYF _ (hx u hu))
      exact (h2.hasDerivAt.sub (hasDerivAt_id u)).congr_deriv (by rw [hL, sub_self])
    have hconst := constant_of_has_deriv_right_zero
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (Ico_subset_Icc_self hu)).hasDerivWithinAt)
    have := (hconst t ht).trans (hconst 0 ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩).symm
    simp only [hΦ0, sub_zero] at this
    linarith
  obtain ⟨O, O', hO, -, h0O, hCO, hOV⟩ := generalized_tube_lemma isCompact_singleton hC
    (hV.preimage hΦ.continuous) (s := {(0 : ℝ)}) fun q hq => by
      rw [mem_preimage, mem_singleton_iff.1 hq.1, hΦ0]; exact hCV hq.2
  obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO 0 (h0O rfl)
  set δ := ε / 4 with hδ
  have hbig : C ⊆ band (3 * δ) := fun x hx t ht => by
    have hball : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact hOV (show (t, x) ∈ O ×ˢ O' from ⟨hεO hball, hCO hx⟩)
  have hsmall : band (2 * δ) ⊆ V := fun x hx => by
    simpa [hΦ0] using hx 0 ⟨by linarith, by linarith⟩
  refine ⟨δ, {x ∈ band (2 * δ) | |F x| < δ ∧ Φ (-F x) x ∈ band (3 * δ)},
    ⟨?_, hF.mono fun x hx => hVW (hsmall hx.1), hΦ, hY, hΦ0, hadd, hint, fun x hx => hx.2.1,
      fun x hx t ht => ?_⟩, fun x hx => ?_, fun x hx => hsmall hx.1, by positivity⟩
  · have hFc : ContinuousOn F (band (2 * δ)) := hF.continuousOn.mono (hsmall.trans hVW)
    have h1 : ContinuousOn (fun x => (|F x|, Φ (-F x) x)) (band (2 * δ)) :=
      hFc.abs.prodMk (hflow.comp_continuousOn (continuousOn_id.prodMk hFc.neg))
    exact h1.isOpen_inter_preimage (hband _) (isOpen_Iio.prod (hband _))
  · obtain ⟨hx₁, hx₂, hx₃⟩ := hx
    obtain ⟨hl, hr⟩ := abs_lt.1 hx₂
    obtain ⟨htl, htr⟩ := abs_lt.1 ht
    have hroot : F (Φ (-F x) x) = 0 := by
      rw [hrise _ x hx₁ _ ⟨by linarith, by linarith⟩, add_neg_cancel]
    have heq : Φ t x = Φ (F x + t) (Φ (-F x) x) := by rw [← hadd]; ring_nf
    have hFt : F (Φ t x) = F x + t := by
      rw [heq, hrise _ _ hx₃ _ ⟨by linarith, by linarith⟩, hroot, zero_add]
    refine ⟨⟨fun u hu => ?_, by rwa [hFt], ?_⟩, hFt⟩
    · rw [heq, ← hadd]
      exact hx₃ _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · rw [hFt, ← hadd, show -(F x + t) + t = -F x by ring]
      exact hx₃
  · refine ⟨fun t ht => hbig hx t ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_, ?_⟩
    · rw [h0 x hx, abs_zero]; positivity
    · rw [h0 x hx, neg_zero, hΦ0]; exact hbig hx

/-- Near a compact invariant part of an invariant regular zero level of a compact manifold there
is a collar by a flow commuting with a periodic map, over an invariant band. -/
theorem exists_equivariant_isFlowCollar [CompactSpace M] (hp : 0 < p) (hper : g^[p] = id)
    (hg : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ g) {W : Set M} (hW : IsOpen W) (hWg : MapsTo g W W)
    {F : M → ℝ} (hF : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ F W) (hFg : ∀ x ∈ W, F (g x) = F x)
    {C : Set M} (hC : IsCompact C) (hCW : C ⊆ W) (hCg : MapsTo g C C)
    (hreg : ∀ x ∈ C, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) F x ≠ 0) (h0 : ∀ x ∈ C, F x = 0) :
    ∃ (Φ : ℝ → M → M) (X : M → E) (δ : ℝ) (Ω : Set M),
      Canon.IsFlowCollar F Φ X δ Ω ∧ C ⊆ Ω ∧ Ω ⊆ W ∧ 0 < δ ∧ MapsTo g Ω Ω ∧
        ∀ t x, Φ t (g x) = g (Φ t x) := by
  obtain ⟨X, -, V, hX, -, -, hV, hCV, hVW, hXF⟩ :=
    Canon.exists_field_mfderiv_eq_one hW hF hC hCW hreg
  obtain ⟨Y, hY, hYg, hYF⟩ := exists_equivariant_field hp hper hg hW hWg hF hFg hX hVW hXF
  obtain ⟨Φ, hΦ0, hadd, hint, -⟩ :=
    Canon.exists_flow_of_eq_zero hY isCompact_univ fun x hx => absurd (mem_univ x) hx
  have hΦ := Canon.contMDiff_flow_of_eq_zero hY hΦ0 hint isCompact_univ
    fun x hx => absurd (mem_univ x) hx
  have hcomm : ∀ t x, Φ t (g x) = g (Φ t x) := by
    intro t x
    have hcurve : IsMIntegralCurve (fun s => g (Φ s x)) Y := fun s => by
      refine ((hg _).mdifferentiableAt (by simp)).hasMFDerivAt.comp s (hint x s) |>.congr_mfderiv ?_
      refine ContinuousLinearMap.ext fun (c : ℝ) => ?_
      let A : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) g (Φ s x)
      let Y' : M → E := fun y => Y y
      show A (c • Y' (Φ s x)) = c • Y' (g (Φ s x))
      rw [map_smul, show A (Y' (Φ s x)) = Y' (g (Φ s x)) from hYg (Φ s x)]
    exact (congrFun (isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless (t₀ := 0)
      (hY.of_le (by simp)) (hint (g x)) hcurve (by simp [hΦ0])) t)
  have hcont : ∀ i, Continuous g^[i] := fun i => hg.continuous.iterate i
  obtain ⟨δ, Ω, hc, hCΩ, hΩV, hδ⟩ := exists_isFlowCollar_of_flow hW hF hC h0 hY hΦ0 hadd
    hint hΦ (V := V ∩ ⋂ i ∈ Finset.range (p + 1), g^[i] ⁻¹' V)
    (hV.inter (isOpen_biInter_finset fun i _ => hV.preimage (hcont i)))
    (fun x hx => ⟨hCV hx, mem_iInter₂.2 fun i _ => hCV (hCg.iterate i hx)⟩)
    (inter_subset_left.trans hVW)
    (fun y hy => hYF y fun i hi => mem_iInter₂.1 hy.2 i (Finset.mem_range.2 (by omega)))
  have hΩW : Ω ⊆ W := (hΩV.trans inter_subset_left).trans hVW
  let Ω' : Set M := {x | ∀ i ≤ p, g^[i] x ∈ Ω}
  have hΩ' : Ω' ⊆ Ω := fun x hx => hx 0 (Nat.zero_le p)
  have hiter : ∀ i, ∀ x ∈ W, F (g^[i] x) = F x := fun i => by
    induction i with
    | zero => exact fun _ _ => rfl
    | succ i ih =>
      exact fun x hx => by rw [iterate_succ_apply', hFg _ (hWg.iterate i hx), ih x hx]
  refine ⟨Φ, Y, δ, Ω', ⟨?_, hc.smooth.mono hΩ', hΦ, hY, hΦ0, hadd, hint,
    fun x hx => hc.abs_lt x (hΩ' hx), fun x hx t ht => ?_⟩,
    fun x hx i _ => hCΩ (hCg.iterate i hx), hΩ'.trans hΩW, hδ, fun x hx i hi => ?_, hcomm⟩
  · exact (finite_Iic p).isOpen_biInter (fun i _ => hc.isOpen.preimage (hcont i))
      |> fun h => by convert h using 1; ext x; simp [Ω']
  · refine ⟨fun i hi => ?_, (hc.move x (hΩ' hx) t ht).2⟩
    have he : g^[i] (Φ t x) = Φ t (g^[i] x) := by
      clear hi
      induction i with
      | zero => rfl
      | succ i ih => rw [iterate_succ_apply', ih, iterate_succ_apply', hcomm]
    rw [he]
    exact (hc.move _ (hx i hi) t (by rwa [hiter i x (hΩW (hΩ' hx))])).1
  · rw [← iterate_succ_apply]
    rcases lt_or_eq_of_le hi with h | h
    · exact hx (i + 1) h
    · rw [h, iterate_succ_apply', hper, id]
      exact hx 1 hp

end SmithConjecture
