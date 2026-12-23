/-
Equivariant complex functions with regular zeros for free actions of finite groups.
-/
import Canon.Lemmas.CassonGordon.Section.RegularZeros
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Separation.Hausdorff

/-!
# Equivariant functions with regular zeros

A finite commutative group `G` acts freely on a compact Hausdorff space `M`, which is a smooth
manifold off a closed invariant set `C` with a neighbourhood whose translates are disjoint.  For
a character `χ` a section of the flat line bundle of `χ` on the quotient is a function `s` with
`s (g • x) = χ g * s x`.  Such a function exists which does not vanish near `C` and whose zeros
are regular: a locally constant function near `C` is cut off, and multiples of equivariant bump
functions with plateaus are added.

## Main results

* `Manifold.exists_equivariant_bump`: an equivariant bump function with a plateau.
* `Manifold.exists_equivariant_regular_zeros`: the equivariant function.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Topology

noncomputable section

namespace Manifold

variable {G : Type*} [CommGroup G] [Fintype G] (χ : G →* Circle)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] [MulAction G N]

/-- **An equivariant bump function with a plateau.**  Near a point with trivial stabiliser there
is a smooth function which transforms by the character, has compact support, has norm at most
the order of the group and is equal to `1` near the point. -/
theorem exists_equivariant_bump (hsm : ∀ g : G, ContMDiff I I ∞ (g • · : N → N)) {x : N}
    (hx : ∀ g : G, g • x = x → g = 1) :
    ∃ (ψ : N → ℂ) (D U T : Set N), ContMDiff I 𝓘(ℝ, ℂ) ∞ ψ ∧
      (∀ g y, ψ (g • y) = χ g * ψ y) ∧ IsCompact D ∧ (∀ y ∉ D, ψ y = 0) ∧
      (∀ y, ‖ψ y‖ ≤ Fintype.card G) ∧ IsOpen U ∧ (∀ y ∈ U, ψ y = 1) ∧ T ∈ 𝓝 x ∧ IsCompact T ∧
      T ⊆ U := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace H N
  obtain ⟨O, hO, hdisj⟩ := (Set.finite_range fun g : G => g • x).t2_separation
  set V : Set N := ⋂ g : G, (g • ·) ⁻¹' O (g • x) with hV
  have hVo : IsOpen V := isOpen_iInter_of_finite fun g => (hO _).2.preimage (hsm g).continuous
  have hxV : x ∈ V := mem_iInter.2 fun g => (hO _).1
  have hVdisj : ∀ g : G, ∀ y ∈ V, g • y ∈ V → g = 1 := by
    intro g y hy hgy
    refine hx g (hdisj.elim_set (mem_range_self g) ⟨1, one_smul G x⟩ (g • y) ?_ ?_)
    · exact mem_iInter.1 hy g
    · have h := mem_iInter.1 hgy 1
      rwa [mem_preimage, one_smul, one_smul] at h
  obtain ⟨D, hD, hDV, hDc⟩ := local_compact_nhds (hVo.mem_nhds hxV)
  obtain ⟨b, hb1, hb0, hb01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞))
    (s := {x}) (t := D) isClosed_singleton
    (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hD))
  rw [nhdsSet_singleton] at hb1
  obtain ⟨U, hUb, hUo, hxU⟩ := mem_nhds_iff.1 hb1
  obtain ⟨T, hT, hTU, hTc⟩ := local_compact_nhds (hUo.mem_nhds hxU)
  refine ⟨fun y => ∑ g : G, (χ g : ℂ) * (b (g⁻¹ • y) : ℂ), ⋃ g : G, (g • ·) '' D, U, T, ?_, ?_,
    isCompact_iUnion fun g => hDc.image (hsm g).continuous, ?_, ?_, hUo, ?_, hT, hTc, hTU⟩
  · exact contMDiff_finsetSum fun g _ => (ContinuousLinearMap.mul ℝ ℂ (χ g : ℂ)).contMDiff.comp
      (Complex.ofRealCLM.contMDiff.comp (b.contMDiff.comp (hsm g⁻¹)))
  · intro g y
    rw [Finset.mul_sum]
    refine (Equiv.sum_comp (Equiv.mulLeft g) _).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    simp only [Equiv.coe_mulLeft]
    rw [mul_inv_rev, mul_smul, inv_smul_smul, map_mul, Circle.coe_mul, mul_assoc]
  · intro y hy
    refine Finset.sum_eq_zero fun g _ => ?_
    rw [hb0 (g⁻¹ • y) fun h => hy (mem_iUnion.2 ⟨g, _, h, smul_inv_smul g y⟩)]
    simp
  · intro y
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => (1 : ℝ)) fun g _ => ?_).trans
      (by simp))
    rw [norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (hb01 _).1]
    exact (hb01 _).2
  · intro y hy
    have hby : b y = 1 := hUb hy
    have hyD : y ∈ D := by
      by_contra hyD
      exact zero_ne_one ((hb0 y hyD).symm.trans hby)
    show ∑ g : G, (χ g : ℂ) * (b (g⁻¹ • y) : ℂ) = 1
    rw [Finset.sum_eq_single 1]
    · simp [hby]
    · intro g _ hg
      rw [hb0 (g⁻¹ • y) fun h => hg (inv_eq_one.1 (hVdisj g⁻¹ y (hDV hyD) (hDV h)))]
      simp
    · simp

variable [I.Boundaryless] {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [MulAction G M] [ContinuousConstSMul G M]

omit [I.Boundaryless] in
/-- Near a closed invariant set with a neighbourhood whose translates are disjoint there is a
locally constant function of norm one transforming by the character, and the open manifold
carries a smooth function transforming by the character which agrees with it near the set. -/
theorem exists_equivariant_germ
    {C UC : Set M} (hC : IsClosed C) (hCinv : ∀ g : G, ∀ x ∈ C, g • x ∈ C) (hUC : IsOpen UC)
    (hUCdisj : ∀ g : G, ∀ x ∈ UC, g • x ∈ UC → g = 1) (hCUC : ∀ x ∈ C, ∃ g : G, g • x ∈ UC)
    (hsm : ∀ g : G, ContMDiff I I ∞ (g • · : N → N)) {e : N → M} (he : Continuous e)
    (heq : ∀ (g : G) (y : N), e (g • y) = g • e y) :
    ∃ (F₀ : M → ℂ) (V : Set M) (s₁ : N → ℂ), IsOpen V ∧ C ⊆ V ∧
      (∀ (g : G) x, F₀ (g • x) = χ g * F₀ x) ∧ (∀ x ∈ V, ∀ᶠ z in 𝓝 x, F₀ z = F₀ x) ∧
      (∀ x ∈ V, ‖F₀ x‖ = 1) ∧ ContMDiff I 𝓘(ℝ, ℂ) ∞ s₁ ∧
      (∀ (g : G) y, s₁ (g • y) = χ g * s₁ y) ∧ (∀ y, e y ∈ V → s₁ y = F₀ (e y)) ∧
      ∀ (g : G) x, g • x ∈ UC → F₀ x = (χ g⁻¹ : ℂ) := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace H N
  -- the locally constant function on the translates of `UC`
  set U : Set M := {x | ∃ g : G, g • x ∈ UC} with hU
  have hUo : IsOpen U := by
    rw [hU, Set.ofPred_exists]
    exact isOpen_iUnion fun g => hUC.preimage (continuous_const_smul g)
  set F₀ : M → ℂ := fun x => ∑ g : G, if g⁻¹ • x ∈ UC then (χ g : ℂ) else 0 with hF₀
  have hF₀eq : ∀ (g : G) x, F₀ (g • x) = χ g * F₀ x := by
    intro g x
    simp only [hF₀]
    rw [Finset.mul_sum]
    refine (Equiv.sum_comp (Equiv.mulLeft g) _).symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    simp only [Equiv.coe_mulLeft, mul_inv_rev, mul_smul, inv_smul_smul, map_mul, Circle.coe_mul,
      mul_ite, mul_zero]
  have hF₀val : ∀ (g : G), ∀ x, g • x ∈ UC → F₀ x = (χ g⁻¹ : ℂ) := by
    intro g x hx
    simp only [hF₀]
    rw [Finset.sum_eq_single g⁻¹, inv_inv, if_pos hx]
    · intro k _ hk
      refine if_neg fun hk' => hk ?_
      have h := hUCdisj (k⁻¹ * g⁻¹) (g • x) hx (by rwa [mul_smul, inv_smul_smul])
      rwa [inv_mul_eq_one] at h
    · simp
  have hF₀loc : ∀ x ∈ U, ∀ᶠ z in 𝓝 x, F₀ z = F₀ x := by
    rintro x ⟨g, hg⟩
    filter_upwards [(hUC.preimage (continuous_const_smul g)).mem_nhds hg] with z hz
    rw [hF₀val g z hz, hF₀val g x hg]
  have hF₀norm : ∀ x ∈ U, ‖F₀ x‖ = 1 := fun x ⟨g, hg⟩ => by
    rw [hF₀val g x hg, Circle.norm_coe]
  -- the cut-off
  obtain ⟨W₁, hW₁o, hCW₁, hW₁U⟩ := normal_exists_closure_subset hC hUo hCUC
  obtain ⟨W₂, hW₂o, hW₁₂, hW₂U⟩ := normal_exists_closure_subset isClosed_closure hUo hW₁U
  obtain ⟨f, hf1, hf0, hf01⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := (⊤ : ℕ∞))
    (s := e ⁻¹' closure W₁) (t := e ⁻¹' closure W₂) (isClosed_closure.preimage he)
    ((preimage_mono hW₁₂).trans (interior_maximal (preimage_mono subset_closure)
      (hW₂o.preimage he)))
  set ρ : N → ℝ := fun y => ∏ g : G, f (g • y) with hρ
  have hρinv : ∀ (g : G) y, ρ (g • y) = ρ y := by
    intro g y
    simp only [hρ, ← mul_smul]
    exact Equiv.prod_comp (Equiv.mulRight g) fun k => f (k • y)
  have hρsm : ContMDiff I 𝓘(ℝ, ℝ) ∞ ρ := contMDiff_finsetProd fun g _ => f.contMDiff.comp (hsm g)
  set V₁ : Set M := ⋂ g : G, (g • ·) ⁻¹' W₁ with hV₁
  have hV₁o : IsOpen V₁ :=
    isOpen_iInter_of_finite fun g => hW₁o.preimage (continuous_const_smul g)
  have hCV₁ : C ⊆ V₁ := fun x hx => mem_iInter.2 fun g => hCW₁ (hCinv g x hx)
  have hV₁U : V₁ ⊆ U := fun x hx => hW₁U (subset_closure (by simpa using mem_iInter.1 hx 1))
  have hρ1 : ∀ y, e y ∈ V₁ → ρ y = 1 := fun y hy => Finset.prod_eq_one fun g _ =>
    hf1.self_of_nhdsSet _ (subset_closure (by rw [heq]; exact mem_iInter.1 hy g))
  have hρ0 : ∀ y, e y ∉ closure W₂ → ρ y = 0 := fun y hy =>
    Finset.prod_eq_zero (Finset.mem_univ 1) (by rw [one_smul]; exact hf0 y hy)
  set s₁ : N → ℂ := fun y => (ρ y : ℂ) * F₀ (e y) with hs₁
  have hs₁sm : ContMDiff I 𝓘(ℝ, ℂ) ∞ s₁ := by
    intro y
    by_cases hy : e y ∈ U
    · refine (((ContinuousLinearMap.mul ℝ ℂ).flip (F₀ (e y))).contMDiff.comp
        (Complex.ofRealCLM.contMDiff.comp hρsm)).contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [he.continuousAt.preimage_mem_nhds (hF₀loc _ hy)] with z hz
      simp only [mem_ofPred_eq, mem_preimage] at hz
      simp [hs₁, hz, mul_comm]
    · refine (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_closure.preimage he).isOpen_compl.mem_nhds
        (fun h => hy (hW₂U h))] with z hz
      simp [hs₁, hρ0 z hz]
  have hs₁eq : ∀ (g : G) y, s₁ (g • y) = χ g * s₁ y := by
    intro g y
    simp only [hs₁, hρinv, heq, hF₀eq]
    ring
  exact ⟨F₀, V₁, s₁, hV₁o, hCV₁, hF₀eq, fun x hx => hF₀loc x (hV₁U hx),
    fun x hx => hF₀norm x (hV₁U hx), hs₁sm, hs₁eq, fun y hy => by simp [hs₁, hρ1 y hy],
    hF₀val⟩

/-- **An equivariant function with regular zeros.**  For a free action on a compact space which
is smooth off a closed invariant set with a neighbourhood whose translates are disjoint, there is
a function transforming by the character, smooth off this set, with no zero on it and with
regular zeros off it. -/
theorem exists_equivariant_regular_zeros (hfree : ∀ (g : G) (x : M), g • x = x → g = 1)
    {C UC : Set M} (hC : IsClosed C) (hCinv : ∀ g : G, ∀ x ∈ C, g • x ∈ C) (hUC : IsOpen UC)
    (hUCdisj : ∀ g : G, ∀ x ∈ UC, g • x ∈ UC → g = 1) (hCUC : ∀ x ∈ C, ∃ g : G, g • x ∈ UC)
    (hsm : ∀ g : G, ContMDiff I I ∞ (g • · : N → N)) {e : N → M} (he : IsOpenEmbedding e)
    (heq : ∀ (g : G) (y : N), e (g • y) = g • e y) (hrange : range e = Cᶜ) :
    ∃ s : C(M, ℂ), (∀ (g : G) (x : M), s (g • x) = χ g * s x) ∧
      ContMDiff I 𝓘(ℝ, ℂ) ∞ (s ∘ e) ∧ (∀ x ∈ C, s x ≠ 0) ∧
      (∀ (g : G), ∀ x ∈ C, g • x ∈ UC → ∀ᶠ z in 𝓝 x, s z = (χ g⁻¹ : ℂ)) ∧
      ∀ y, s (e y) = 0 → Surjective (mfderiv I 𝓘(ℝ, ℂ) (s ∘ e) y) := by
  classical
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace H N
  obtain ⟨F₀, V₁, s₁, hV₁o, hCV₁, hF₀eq, hF₀loc, hF₀norm, hs₁sm, hs₁eq, hs₁V, hF₀val⟩ :=
    exists_equivariant_germ χ hC hCinv hUC hUCdisj hCUC hsm he.continuous heq
  -- the bumps
  have hfreeN : ∀ (y : N) (g : G), g • y = y → g = 1 := fun y g h =>
    hfree g (e y) (by rw [← heq, h])
  choose ψ D Ub T hψsm hψeq hDc hψ0 hψle hUbo hψU hT hTc hTU using
    fun y : N => exists_equivariant_bump χ hsm (hfreeN y)
  have hKc : IsCompact (e ⁻¹' V₁ᶜ) := by
    refine he.isInducing.isCompact_preimage' hV₁o.isClosed_compl.isCompact ?_
    rw [hrange]
    exact compl_subset_compl.2 hCV₁
  obtain ⟨t, -, ht⟩ := hKc.elim_nhds_subcover T fun y _ => hT y
  set δ : ℝ := 1 / (2 * ((t.card + 1) * (Fintype.card G + 1))) with hδ
  obtain ⟨c, hc, hreg⟩ := exists_forall_surjective_mfderiv_of_plateaus t hs₁sm hψsm hUbo
    hTU hψU hTc (δ := δ) (by positivity)
  set σ : N → ℂ := fun y => s₁ y + ∑ j ∈ t, c j * ψ j y with hσ
  have hσsm : ContMDiff I 𝓘(ℝ, ℂ) ∞ σ := hs₁sm.add
    (contMDiff_finsetSum fun j _ => (ContinuousLinearMap.mul ℝ ℂ (c j)).contMDiff.comp (hψsm j))
  have hbound : ∀ y, ‖∑ j ∈ t, c j * ψ j y‖ < 1 := by
    intro y
    have h1 : ‖∑ j ∈ t, c j * ψ j y‖ ≤ ∑ _j ∈ t, δ * Fintype.card G :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
        rw [norm_mul]
        exact mul_le_mul (hc j).le (hψle j y) (norm_nonneg _) (by positivity))
    refine h1.trans_lt ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : δ * (2 * ((t.card + 1) * (Fintype.card G + 1))) = 1 := by
      rw [hδ]; field_simp
    have h3 : 0 < δ := by positivity
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) t.card)
      (Nat.cast_nonneg (α := ℝ) (Fintype.card G))) h3.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) t.card) h3.le,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card G)) h3.le]
  have hσeq : ∀ (g : G) y, σ (g • y) = χ g * σ y := by
    intro g y
    show s₁ (g • y) + ∑ j ∈ t, c j * ψ j (g • y) = χ g * (s₁ y + ∑ j ∈ t, c j * ψ j y)
    rw [hs₁eq, mul_add, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun j _ => by rw [hψeq, mul_left_comm])
  -- the extension
  set s : M → ℂ := extend e σ F₀ with hs
  have hse : s ∘ e = σ := funext fun y => he.injective.extend_apply _ _ y
  have hsC : ∀ x ∈ C, s x = F₀ x := fun x hx =>
    extend_apply' _ _ _ fun h => absurd (hrange.le h) (by simpa using hx)
  have hev : ∀ x ∈ C, ∀ᶠ z in 𝓝 x, s z = F₀ x := by
    intro x hx
    have hcl : IsClosed (e '' ⋃ j ∈ t, D j) :=
      ((t.isCompact_biUnion fun j _ => hDc j).image he.continuous).isClosed
    have hxn : x ∉ e '' ⋃ j ∈ t, D j := fun h =>
      absurd (hrange.le (image_subset_range _ _ h)) (by simpa using hx)
    filter_upwards [hV₁o.mem_nhds (hCV₁ hx), hcl.isOpen_compl.mem_nhds hxn,
      hF₀loc x (hCV₁ hx)] with z hz hzn hzx
    rw [← hzx]
    by_cases hzr : z ∈ range e
    · obtain ⟨y, rfl⟩ := hzr
      show (s ∘ e) y = _
      rw [hse]
      show s₁ y + ∑ j ∈ t, c j * ψ j y = F₀ (e y)
      rw [hs₁V y hz]
      rw [Finset.sum_eq_zero fun j hj => by
        rw [hψ0 j y fun h => hzn (mem_image_of_mem e (mem_iUnion₂.2 ⟨j, hj, h⟩)), mul_zero],
        add_zero]
    · exact extend_apply' _ _ _ hzr
  have hscont : Continuous s := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ C
    · exact (continuousAt_const (y := F₀ x)).congr ((hev x hx).mono fun z h => h.symm)
    · obtain ⟨y, rfl⟩ := hrange.ge hx
      rw [← he.continuousAt_iff, hse]
      exact hσsm.continuous.continuousAt
  have hseq : ∀ (g : G) (x : M), s (g • x) = χ g * s x := by
    intro g x
    by_cases hx : x ∈ C
    · rw [hsC x hx, hsC _ (hCinv g x hx), hF₀eq]
    · obtain ⟨y, rfl⟩ := hrange.ge hx
      rw [← heq, ← comp_apply (f := s) (g := e), ← comp_apply (f := s) (g := e) (x := y), hse,
        hσeq]
  refine ⟨⟨s, hscont⟩, hseq, by rw [ContinuousMap.coe_mk, hse]; exact hσsm, fun x hx => ?_,
    fun g x hx hgx => (hev x hx).mono fun z hz => hz.trans (hF₀val g x hgx), fun y hy => ?_⟩
  · rw [ContinuousMap.coe_mk, hsC x hx, ← norm_ne_zero_iff, hF₀norm x (hCV₁ hx)]
    exact one_ne_zero
  · rw [ContinuousMap.coe_mk] at hy ⊢
    rw [hse]
    rw [← comp_apply (f := s) (g := e), hse] at hy
    by_cases hyK : e y ∈ V₁
    · exfalso
      have h1 : ‖s₁ y‖ = 1 := by
        rw [hs₁V y hyK, hF₀norm _ hyK]
      rw [show s₁ y = -∑ j ∈ t, c j * ψ j y from eq_neg_of_add_eq_zero_left hy, norm_neg] at h1
      linarith [hbound y]
    · obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.1 (ht hyK)
      exact hreg i hi y hyi hy

end Manifold
