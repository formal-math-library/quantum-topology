/-
Generic perturbations of real functions on manifolds of any finite dimension are Morse.
-/
import Canon.Lemmas.Manifold.MorseGeneric
import Canon.Lemmas.Bordism.MorseValues
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Morse perturbations in any dimension

`Canon.Lemmas.Manifold.MorseGeneric` perturbs functions on surfaces.  Here the model vector
space is any finite-dimensional normed space `E`: the parameters are the linear forms on `E`, so
no inner product is needed, and the manifold may have boundary and corners, as long as the
perturbation lives on compact sets of interior points.

## Main results

* `BordismPresentation.exists_mem_forall_nondegenerate`: Sard's lemma for the differential.
* `BordismPresentation.exists_contMDiff_forall_nondegenerate`: Morse perturbations relative to a
  closed set.
* `BordismPresentation.finite_setOf_isCriticalPoint`: a function with only non-degenerate
  critical points on a compact manifold has finitely many.
* `BordismPresentation.exists_injOn_criticalPoints`: the critical values can be separated by an
  arbitrarily small change away from a closed set.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric MeasureTheory

noncomputable section

namespace BordismPresentation

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Sard's lemma for the differential of `g`: in every non-empty open set of linear forms there is
an `a` such that all critical points of `g + a` in `U` are non-degenerate. -/
theorem exists_mem_forall_nondegenerate {U : Set E} (hU : IsOpen U) {g : E → ℝ}
    (hg : ContDiffOn ℝ ∞ g U) {O : Set (E →L[ℝ] ℝ)} (hO : IsOpen O) (hne : O.Nonempty) :
    ∃ a ∈ O, ∀ x ∈ U, fderiv ℝ (fun y => g y + a y) x = 0 →
      ∀ u : E, u ≠ 0 → ∃ v, fderiv ℝ (fderiv ℝ (fun y => g y + a y)) x u v ≠ 0 := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have hrank : Module.finrank ℝ (E →L[ℝ] ℝ) = Module.finrank ℝ E := by
    rw [← LinearMap.toContinuousLinearMap.finrank_eq]
    exact Module.finrank_linearMap_self ℝ ℝ E
  let Φ : (E →L[ℝ] ℝ) ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hrank
  let F : E → E := fun x => -Φ (fderiv ℝ g x)
  let F' : E → E →L[ℝ] E := fun x =>
    -((Φ : (E →L[ℝ] ℝ) →L[ℝ] E) ∘L fderiv ℝ (fderiv ℝ g) x)
  have hF : ∀ x ∈ U, HasFDerivAt F (F' x) x := by
    intro x hx
    have hgx : ContDiffAt ℝ ∞ g x := hg.contDiffAt (hU.mem_nhds hx)
    have hd : DifferentiableAt ℝ (fderiv ℝ g) x :=
      (hgx.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
    exact ((Φ : (E →L[ℝ] ℝ) →L[ℝ] E).hasFDerivAt.comp x hd.hasFDerivAt).neg
  have hnull : (Measure.addHaar : Measure E) (F '' {x ∈ U | (F' x).det = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero _
      (fun x hx => (hF x hx.1).hasFDerivWithinAt) (fun x hx => hx.2)
  have hO' : IsOpen (Φ '' O) := Φ.toHomeomorph.isOpenMap O hO
  have hpos : (Measure.addHaar : Measure E) (Φ '' O) ≠ 0 :=
    (hO'.measure_pos _ (hne.image _)).ne'
  obtain ⟨_, ⟨a, haO, rfl⟩, ha⟩ : ∃ b ∈ Φ '' O, b ∉ F '' {x ∈ U | (F' x).det = 0} := by
    by_contra hcon
    push Not at hcon
    exact hpos (measure_mono_null hcon hnull)
  refine ⟨a, haO, fun x hx hcrit u hu => ?_⟩
  by_contra hdeg
  push Not at hdeg
  have hgd : DifferentiableOn ℝ g U := hg.differentiableOn (by simp)
  have hderiv : ∀ y ∈ U, fderiv ℝ (fun z => g z + a z) y = fderiv ℝ g y + a := fun y hy =>
    (((hgd y hy).differentiableAt (hU.mem_nhds hy)).hasFDerivAt.add a.hasFDerivAt).fderiv
  have hev : fderiv ℝ (fun z => g z + a z) =ᶠ[𝓝 x] fun y => fderiv ℝ g y + a :=
    eventuallyEq_of_mem (hU.mem_nhds hx) hderiv
  rw [hev.fderiv_eq, fderiv_add_const] at hdeg
  rw [hderiv x hx] at hcrit
  refine ha ⟨x, ⟨hx, ?_⟩, ?_⟩
  · rw [ContinuousLinearMap.det, LinearMap.det_eq_zero_iff_ker_ne_bot]
    intro hker
    refine hu ?_
    have hmem : u ∈ LinearMap.ker (F' x : E →ₗ[ℝ] E) := by
      rw [LinearMap.mem_ker]
      have h0 : fderiv ℝ (fderiv ℝ g) x u = 0 := ContinuousLinearMap.ext hdeg
      simp [F', h0]
    rw [hker] at hmem
    simpa using hmem
  · have h : fderiv ℝ g x = -a := eq_neg_of_add_eq_zero_left hcrit
    simp [F, h]

/-- Having a degenerate critical point in a compact subset of `U` is a closed condition on the
parameter of a family of functions with jointly continuous first and second derivatives. -/
theorem isClosed_setOf_exists_degenerate {P : Type*} [TopologicalSpace P]
    {U K : Set E} (hK : IsCompact K) (hKU : K ⊆ U) {G : P → E → ℝ}
    (h1 : ContinuousOn (fun q : P × E => fderiv ℝ (G q.1) q.2) (univ ×ˢ U))
    (h2 : ContinuousOn (fun q : P × E => fderiv ℝ (fderiv ℝ (G q.1)) q.2) (univ ×ˢ U)) :
    IsClosed {a : P | ∃ x ∈ K, fderiv ℝ (G a) x = 0 ∧
      ∃ u : E, u ≠ 0 ∧ ∀ v, fderiv ℝ (fderiv ℝ (G a)) x u v = 0} := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hmaps : ∀ q : P × K, ((q.1, (q.2 : E)) : P × E) ∈ (univ : Set P) ×ˢ U :=
    fun q => ⟨mem_univ _, hKU q.2.2⟩
  have hincl : Continuous (fun q : P × K => ((q.1, (q.2 : E)) : P × E)) := by fun_prop
  have hT : IsClosed ({q : P × K | fderiv ℝ (G q.1) (q.2 : E) = 0} ∩
      (fun q : P × K => fderiv ℝ (fderiv ℝ (G q.1)) (q.2 : E)) ⁻¹'
        {A | ∃ u : E, u ≠ 0 ∧ A u = 0}) :=
    (isClosed_eq (h1.comp_continuous hincl hmaps) continuous_const).inter
      (MorsePerturbation.isClosed_setOf_exists_ne_zero_apply_eq_zero.preimage
        (h2.comp_continuous hincl hmaps))
  convert isClosedMap_fst_of_compactSpace _ hT using 1
  ext a
  constructor
  · rintro ⟨x, hxK, hcrit, u, hu, hdeg⟩
    exact ⟨(a, ⟨x, hxK⟩), ⟨hcrit, u, hu, ContinuousLinearMap.ext hdeg⟩, rfl⟩
  · rintro ⟨⟨a', x⟩, ⟨hcrit, u, hu, hdeg⟩, rfl⟩
    exact ⟨x, x.2, hcrit, u, hu, fun v => DFunLike.congr_fun hdeg v⟩

end Calculus

section Perturbation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {h : M → ℝ} {Λ : M → E}

/-- The degenerate perturbations of `h` by the linear forms composed with `Λ`, with degenerate
point in a compact set of interior points, form a closed set. -/
theorem isClosed_setOf_exists_degenerate_perturbation (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hΛ : ContMDiff I 𝓘(ℝ, E) ∞ Λ) {Z : Set M} (hZ : IsCompact Z)
    (hZi : ∀ x ∈ Z, I.IsInteriorPoint x) :
    IsClosed {a : E →L[ℝ] ℝ | ∃ x ∈ Z,
      Manifold.IsCriticalPoint I (fun x => h x + a (Λ x)) x ∧
        ¬Manifold.IsNondegenerateCriticalPointB I (fun x => h x + a (Λ x)) x} := by
  have key : ∀ z ∈ Z, ∃ ε : ℝ, 0 < ε ∧
      closedBall (extChartAt I z z) ε ⊆ interior (extChartAt I z).target := fun z hz =>
    nhds_basis_closedBall.mem_iff.1
      (isOpen_interior.mem_nhds (ModelWithCorners.isInteriorPoint_iff.1 (hZi z hz)))
  choose! ε hε hεsub using key
  obtain ⟨t, htZ, hcover⟩ := hZ.elim_nhds_subcover _ fun z hz =>
    ((continuousOn_extChartAt (I := I) z).isOpen_inter_preimage (isOpen_extChartAt_source z)
      isOpen_ball).mem_nhds ⟨mem_extChartAt_source z, mem_ball_self (hε z hz)⟩
  have hs : ∀ a : E →L[ℝ] ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => h x + a (Λ x) := fun a =>
    hh.add (a.contMDiff.comp hΛ)
  set K : M → Set E := fun z => closedBall (extChartAt I z z) (ε z) ∩ (extChartAt I z).symm ⁻¹' Z
    with hKdef
  have hKt : ∀ z ∈ t, K z ⊆ interior (extChartAt I z).target := fun z hz =>
    inter_subset_left.trans (hεsub z (htZ z hz))
  have hunion : {a : E →L[ℝ] ℝ | ∃ x ∈ Z,
      Manifold.IsCriticalPoint I (fun x => h x + a (Λ x)) x ∧
        ¬Manifold.IsNondegenerateCriticalPointB I (fun x => h x + a (Λ x)) x} =
      ⋃ z ∈ t, {a : E →L[ℝ] ℝ | ∃ y ∈ K z,
        fderiv ℝ ((fun x => h x + a (Λ x)) ∘ (extChartAt I z).symm) y = 0 ∧ ∃ u : E, u ≠ 0 ∧
          ∀ v, fderiv ℝ (fderiv ℝ ((fun x => h x + a (Λ x)) ∘ (extChartAt I z).symm)) y u v
            = 0} := by
    ext a
    simp only [mem_ofPred_eq, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨x, hx, hbad⟩
      obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hcover hx)
      have hy : extChartAt I z x ∈ K z := by
        refine ⟨ball_subset_closedBall hxz.2, ?_⟩
        rw [mem_preimage, (extChartAt I z).left_inv hxz.1]
        exact hx
      refine ⟨z, hz, extChartAt I z x, hy, ?_⟩
      rw [← Manifold.isCriticalPoint_and_not_isNondegenerateCriticalPoint_iff (hs a) z
        (hKt z hz hy), (extChartAt I z).left_inv hxz.1]
      exact hbad
    · rintro ⟨z, hz, y, hy, hbad⟩
      exact ⟨_, hy.2, (Manifold.isCriticalPoint_and_not_isNondegenerateCriticalPoint_iff (hs a) z
        (hKt z hz hy)).2 hbad⟩
  rw [hunion]
  refine isClosed_biUnion_finset fun z hz => ?_
  have hKc : IsCompact (K z) :=
    (isCompact_closedBall _ _).of_isClosed_subset
      (((continuousOn_extChartAt_symm z).mono
        ((hεsub z (htZ z hz)).trans interior_subset)).preimage_isClosed_of_isClosed
        isClosed_closedBall hZ.isClosed) inter_subset_left
  set U := interior (extChartAt I z).target with hUdef
  have hmaps : MapsTo (Prod.snd : (E →L[ℝ] ℝ) × E → E) (univ ×ˢ U) U := fun q hq => hq.2
  have hF : ContDiffOn ℝ ∞ (fun q : (E →L[ℝ] ℝ) × E =>
      (h ∘ (extChartAt I z).symm) q.2 + q.1 ((Λ ∘ (extChartAt I z).symm) q.2)) (univ ×ˢ U) :=
    ((Manifold.contDiffOn_comp_extChartAt_symm hh z).comp contDiffOn_snd hmaps).add
      (contDiffOn_fst.clm_apply
        ((Manifold.contDiffOn_comp_extChartAt_symm hΛ z).comp contDiffOn_snd hmaps))
  obtain ⟨h1, h2⟩ := Manifold.continuousOn_fderiv_snd isOpen_interior
    (hF.of_le (WithTop.coe_le_coe.2 le_top))
  exact isClosed_setOf_exists_degenerate hKc (hKt z hz) h1 h2

/-- One step of the perturbation: if `Λ`, read in the chart at `x₀`, is the identity on an open
`U`, there are arbitrarily small forms `a` for which `h + a ∘ Λ` has no degenerate critical point
on `Z` or on the image of `U`. -/
theorem exists_norm_lt_forall_nondegenerate (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hΛ : ContMDiff I 𝓘(ℝ, E) ∞ Λ) {Z : Set M} (hZ : IsCompact Z)
    (hZi : ∀ x ∈ Z, I.IsInteriorPoint x)
    (hgood : ∀ x ∈ Z, Manifold.IsCriticalPoint I h x →
      Manifold.IsNondegenerateCriticalPointB I h x) (x₀ : M)
    {U : Set E} (hU : IsOpen U) (hUt : U ⊆ (extChartAt I x₀).target)
    (hΛU : ∀ y ∈ U, Λ ((extChartAt I x₀).symm y) = y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a : E →L[ℝ] ℝ, ‖a‖ < δ ∧ ∀ x ∈ Z ∪ (extChartAt I x₀).symm '' U,
      Manifold.IsCriticalPoint I (fun x => h x + a (Λ x)) x →
        Manifold.IsNondegenerateCriticalPointB I (fun x => h x + a (Λ x)) x := by
  have hcl := isClosed_setOf_exists_degenerate_perturbation hh hΛ hZ hZi
  set B : Set (E →L[ℝ] ℝ) := {a | ∃ x ∈ Z,
    Manifold.IsCriticalPoint I (fun x => h x + a (Λ x)) x ∧
      ¬Manifold.IsNondegenerateCriticalPointB I (fun x => h x + a (Λ x)) x} with hB
  have h0 : (0 : E →L[ℝ] ℝ) ∉ B := by
    rintro ⟨x, hx, hc, hn⟩
    simp only [zero_apply, add_zero] at hc hn
    exact hn (hgood x hx hc)
  have hUi : U ⊆ interior (extChartAt I x₀).target := interior_maximal hUt hU
  obtain ⟨a, ha, hP⟩ := exists_mem_forall_nondegenerate hU
    ((Manifold.contDiffOn_comp_extChartAt_symm hh x₀).mono hUi)
    (isOpen_ball.inter hcl.isOpen_compl) ⟨0, mem_ball_self hδ, h0⟩
  refine ⟨a, mem_ball_zero_iff.1 ha.1, ?_⟩
  rintro x (hx | ⟨y, hy, rfl⟩) hc
  · by_contra hn
    exact ha.2 ⟨x, hx, hc, hn⟩
  · have hs : ContMDiff I 𝓘(ℝ, ℝ) ∞ fun x => h x + a (Λ x) := hh.add (a.contMDiff.comp hΛ)
    have heq : (fun x => h x + a (Λ x)) ∘ (extChartAt I x₀).symm =ᶠ[𝓝 y]
        fun y' => (h ∘ (extChartAt I x₀).symm) y' + a y' := by
      filter_upwards [hU.mem_nhds hy] with y' hy'
      simp only [Function.comp_apply, hΛU y' hy']
    rw [Manifold.isCriticalPoint_extChartAt_symm_iff hs x₀ (hUi hy), heq.fderiv_eq] at hc
    rw [Manifold.isNondegenerateCriticalPoint_extChartAt_symm_iff hs x₀ (hUi hy), heq.fderiv_eq,
      heq.fderiv.fderiv_eq]
    exact ⟨hc, hP y hy hc⟩

/-- **Morse perturbations relative to a closed set.**  Let `f₀` be a smooth function with no
degenerate critical point on a compact set `Z₀` of interior points, let `C` be a compact set of
interior points and `S` a closed set disjoint from `C`.  Then `f₀` can be changed by less than any
given `ε > 0`, without changing it on `S`, into a smooth function with no degenerate critical
point on `Z₀ ∪ C`. -/
theorem exists_contMDiff_forall_nondegenerate {f₀ : M → ℝ} (hf₀ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₀)
    {Z₀ C S : Set M} (hZ₀ : IsCompact Z₀) (hZ₀i : ∀ x ∈ Z₀, I.IsInteriorPoint x)
    (hgood : ∀ x ∈ Z₀, Manifold.IsCriticalPoint I f₀ x →
      Manifold.IsNondegenerateCriticalPointB I f₀ x)
    (hC : IsCompact C) (hCi : ∀ x ∈ C, I.IsInteriorPoint x) (hS : IsClosed S)
    (hCS : Disjoint C S) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (∀ w ∈ S, f w = f₀ w) ∧ (∀ w, |f w - f₀ w| < ε) ∧
      ∀ w ∈ Z₀ ∪ C, Manifold.IsCriticalPoint I f w →
        Manifold.IsNondegenerateCriticalPointB I f w := by
  -- the statement is proved for the sets covered by finitely many chart balls
  have key : ∀ x ∈ C, ∃ V ∈ 𝓝 x, ∀ (g : M → ℝ) (Z : Set M), ContMDiff I 𝓘(ℝ, ℝ) ∞ g →
      IsCompact Z → (∀ w ∈ Z, I.IsInteriorPoint w) → (∀ w ∈ Z, Manifold.IsCriticalPoint I g w →
        Manifold.IsNondegenerateCriticalPointB I g w) → ∀ η : ℝ, 0 < η →
      ∃ (g' : M → ℝ) (Z' : Set M), ContMDiff I 𝓘(ℝ, ℝ) ∞ g' ∧ IsCompact Z' ∧ Z ∪ V ⊆ Z' ∧
        (∀ w ∈ Z', I.IsInteriorPoint w) ∧ (∀ w ∈ S, g' w = g w) ∧ (∀ w, |g' w - g w| < η) ∧
        ∀ w ∈ Z', Manifold.IsCriticalPoint I g' w →
          Manifold.IsNondegenerateCriticalPointB I g' w := by
    intro x hx
    have h1 : interior (extChartAt I x).target ∈ 𝓝 (extChartAt I x x) :=
      isOpen_interior.mem_nhds (ModelWithCorners.isInteriorPoint_iff.1 (hCi x hx))
    have h2 : (extChartAt I x).symm ⁻¹' Sᶜ ∈ 𝓝 (extChartAt I x x) := by
      refine (continuousAt_extChartAt_symm x).preimage_mem_nhds ?_
      rw [extChartAt_to_inv]
      exact hS.isOpen_compl.mem_nhds (disjoint_left.1 hCS hx)
    obtain ⟨ρ, hρ, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem h1 h2)
    set c := extChartAt I x x with hc
    have htarget : closedBall c ρ ⊆ (extChartAt I x).target :=
      hsub.trans (inter_subset_left.trans interior_subset)
    let bump : SmoothBumpFunction I x :=
      ⟨⟨ρ / 2, ρ, by positivity, by linarith⟩, inter_subset_left.trans htarget⟩
    set Λ : M → E := fun w => bump w • extChartAt I x w with hΛdef
    have hΛ : ContMDiff I 𝓘(ℝ, E) ∞ Λ := bump.contMDiff_smul contMDiffOn_extChartAt
    have hball : ball c (ρ / 2) ⊆ (extChartAt I x).target :=
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))).trans htarget
    have hΛU : ∀ y ∈ ball c (ρ / 2), Λ ((extChartAt I x).symm y) = y := by
      intro y hy
      have hyt := hball hy
      have hs : (extChartAt I x).symm y ∈ (chartAt H x).source := by
        rw [← extChartAt_source I]
        exact (extChartAt I x).map_target hyt
      have h1 : bump ((extChartAt I x).symm y) = 1 := by
        apply bump.one_of_dist_le hs
        rw [(extChartAt I x).right_inv hyt]
        exact (mem_ball.1 hy).le
      show bump _ • extChartAt I x _ = y
      rw [h1, one_smul, (extChartAt I x).right_inv hyt]
    have hsupp : ∀ w, bump w ≠ 0 →
        w ∈ (extChartAt I x).source ∧ extChartAt I x w ∈ ball c ρ := by
      intro w hne
      have hw : w ∈ Function.support bump := hne
      rw [bump.support_eq_inter_preimage, ← extChartAt_source I] at hw
      exact hw
    have hΛS : ∀ w ∈ S, Λ w = 0 := by
      intro w hw
      have h0 : bump w = 0 := by
        by_contra hne
        obtain ⟨h1, h2⟩ := hsupp w hne
        have hmem := (hsub (ball_subset_closedBall h2)).2
        rw [mem_preimage, (extChartAt I x).left_inv h1] at hmem
        exact hmem hw
      simp [Λ, h0]
    have hΛB : ∀ w, ‖Λ w‖ ≤ ‖c‖ + ρ := by
      intro w
      by_cases hne : bump w = 0
      · have h0 : Λ w = 0 := by simp [Λ, hne]
        rw [h0, norm_zero]
        positivity
      · obtain ⟨-, h2⟩ := hsupp w hne
        have h3 : ‖extChartAt I x w - c‖ < ρ := mem_ball_iff_norm.1 h2
        have h4 : ‖extChartAt I x w‖ ≤ ‖c‖ + ρ := by
          have := norm_le_norm_add_norm_sub' (extChartAt I x w) c
          linarith [norm_sub_rev (extChartAt I x w) c]
        calc ‖Λ w‖ = ‖(bump w : ℝ)‖ * ‖extChartAt I x w‖ := norm_smul _ _
          _ ≤ 1 * (‖c‖ + ρ) := by
              rw [Real.norm_of_nonneg bump.nonneg]
              exact mul_le_mul bump.le_one h4 (norm_nonneg _) zero_le_one
          _ = ‖c‖ + ρ := one_mul _
    have hKc : IsCompact ((extChartAt I x).symm '' closedBall c (ρ / 4)) :=
      (isCompact_closedBall _ _).image_of_continuousOn
        ((continuousOn_extChartAt_symm x).mono
          ((closedBall_subset_ball (by linarith)).trans hball))
    have hKi : ∀ w ∈ (extChartAt I x).symm '' closedBall c (ρ / 4), I.IsInteriorPoint w := by
      rintro w ⟨y, hy, rfl⟩
      exact ((Manifold.isLocalDiffeomorphAt_extChartAt_symm x
        (interior_maximal hball isOpen_ball
          (closedBall_subset_ball (by linarith) hy))).isInteriorPoint_iff
        (by simp)).1 BoundarylessManifold.isInteriorPoint
    refine ⟨(extChartAt I x).symm '' closedBall c (ρ / 4), ?_, ?_⟩
    · have h : (extChartAt I x).source ∩ extChartAt I x ⁻¹' ball c (ρ / 4) ∈ 𝓝 x :=
        ((continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
          isOpen_ball).mem_nhds ⟨mem_extChartAt_source x, mem_ball_self (by positivity)⟩
      filter_upwards [h] with w hw
      exact ⟨extChartAt I x w, ball_subset_closedBall hw.2, (extChartAt I x).left_inv hw.1⟩
    · intro g Z hg hZ hZi hZg η hη
      obtain ⟨a, ha, hgood'⟩ := exists_norm_lt_forall_nondegenerate hg hΛ hZ hZi hZg x
        isOpen_ball hball hΛU (δ := η / (‖c‖ + ρ + 1)) (by positivity)
      refine ⟨fun w => g w + a (Λ w), Z ∪ (extChartAt I x).symm '' closedBall c (ρ / 4),
        hg.add (a.contMDiff.comp hΛ), hZ.union hKc, subset_rfl, ?_, ?_, ?_, ?_⟩
      · rintro w (hw | hw)
        exacts [hZi w hw, hKi w hw]
      · intro w hw
        simp [hΛS w hw]
      · intro w
        have h1 : |a (Λ w)| ≤ ‖a‖ * ‖Λ w‖ := a.le_opNorm _
        have h2 : ‖a‖ * ‖Λ w‖ ≤ η / (‖c‖ + ρ + 1) * (‖c‖ + ρ) :=
          mul_le_mul ha.le (hΛB w) (norm_nonneg _) (by positivity)
        have h3 : η / (‖c‖ + ρ + 1) * (‖c‖ + ρ) < η := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
        simpa using (h1.trans h2).trans_lt h3
      · rintro w (hw | hw)
        · exact hgood' w (Or.inl hw)
        · exact hgood' w (Or.inr (image_mono (closedBall_subset_ball (by linarith)) hw))
  choose! V hV hstep using key
  obtain ⟨t, htC, hcover⟩ := hC.elim_nhds_subcover V hV
  suffices ∀ s : Finset M, (∀ x ∈ s, x ∈ C) → ∀ η : ℝ, 0 < η →
      ∃ (g : M → ℝ) (Z : Set M), ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ IsCompact Z ∧
        Z₀ ∪ (⋃ x ∈ s, V x) ⊆ Z ∧ (∀ w ∈ Z, I.IsInteriorPoint w) ∧ (∀ w ∈ S, g w = f₀ w) ∧
        (∀ w, |g w - f₀ w| < η) ∧
        ∀ w ∈ Z, Manifold.IsCriticalPoint I g w →
          Manifold.IsNondegenerateCriticalPointB I g w by
    obtain ⟨g, Z, hg, -, hsub, -, hgS, hgε, hgood'⟩ := this t htC ε hε
    refine ⟨g, hg, hgS, hgε, fun w hw => hgood' w (hsub ?_)⟩
    exact hw.imp id (hcover ·)
  classical
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ η hη
    exact ⟨f₀, Z₀, hf₀, hZ₀, by simp, hZ₀i, fun _ _ => rfl, fun w => by simpa using hη, hgood⟩
  | insert x s hxs ih =>
    intro hsC η hη
    obtain ⟨g, Z, hg, hZ, hsub, hZi, hgS, hgη, hgood₁⟩ :=
      ih (fun y hy => hsC y (Finset.mem_insert_of_mem hy)) (η / 2) (by positivity)
    obtain ⟨g', Z', hg', hZ', hsub', hZi', hgS', hgη', hgood₂⟩ :=
      hstep x (hsC x (Finset.mem_insert_self _ _)) g Z hg hZ hZi hgood₁ (η / 2) (by positivity)
    refine ⟨g', Z', hg', hZ', ?_, hZi', fun w hw => (hgS' w hw).trans (hgS w hw), ?_, hgood₂⟩
    · rintro w (hw | hw)
      · exact hsub' (Or.inl (hsub (Or.inl hw)))
      · rw [Finset.set_biUnion_insert] at hw
        rcases hw with hw | hw
        · exact hsub' (Or.inr hw)
        · exact hsub' (Or.inl (hsub (Or.inr hw)))
    · intro w
      have := abs_sub_le (g' w) (g w) (f₀ w)
      linarith [hgη w, hgη' w]

end Perturbation

section Values

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] {f : M → ℝ}

omit [T2Space M] [CompactSpace M] in
/-- In a compact set in which all critical points of a smooth function are non-degenerate there
are finitely many of them. -/
theorem finite_setOf_isCriticalPoint_inter (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) {C : Set M}
    (hC : IsCompact C)
    (hnd : ∀ x ∈ C, Manifold.IsCriticalPoint I f x →
      Manifold.IsNondegenerateCriticalPointB I f x) :
    (C ∩ {x | Manifold.IsCriticalPoint I f x}).Finite := by
  have hclosed : IsClosed {x | Manifold.IsCriticalPoint I f x} :=
    Manifold.isClosed_setOf_isCriticalPoint (hf.of_le (by simp))
  refine (hC.inter_right hclosed).finite
    (isDiscrete_iff_forall_mem_exists_isOpen.2 fun p hpp => ?_)
  obtain ⟨hpC, hp⟩ := hpp
  obtain ⟨hpi, -⟩ := hnd p hpC hp
  set φ := extChartAt I p with hφ
  set U := interior φ.target with hU
  have hyU : φ p ∈ U := ModelWithCorners.isInteriorPoint_iff.1 hpi
  have hp' : Manifold.IsNondegenerateCriticalPointB I f (φ.symm (φ p)) := by
    rw [hφ, extChartAt_to_inv]
    exact hnd p hpC hp
  obtain ⟨h0, hinj⟩ :=
    (Manifold.isNondegenerateCriticalPoint_extChartAt_symm_iff hf p hyU).1 hp'
  set g := f ∘ φ.symm with hg
  have hgd : DifferentiableAt ℝ (fderiv ℝ g) (φ p) := by
    have h1 : ContDiffAt ℝ ∞ g (φ p) :=
      (Manifold.contDiffOn_comp_extChartAt_symm hf p).contDiffAt (isOpen_interior.mem_nhds hyU)
    exact (h1.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hanti : ∃ C, AntilipschitzWith C (fderiv ℝ (fderiv ℝ g) (φ p)) := by
    obtain ⟨C, -, hC⟩ := (fderiv ℝ (fderiv ℝ g) (φ p)).toLinearMap.injective_iff_antilipschitz.1
      (LinearMap.ker_eq_bot.1 ((LinearMap.ker_eq_bot').2 fun u hu => by
        by_contra hne
        obtain ⟨v, hv⟩ := hinj u hne
        exact hv (DFunLike.congr_fun hu v)))
    exact ⟨C, hC⟩
  have hev := hgd.hasFDerivAt.eventually_ne (c := fderiv ℝ g (φ p)) hanti
  obtain ⟨W, hW, hWo, hpW⟩ := _root_.eventually_nhds_iff.1
    (eventually_nhdsWithin_iff.1 hev)
  refine ⟨φ.source ∩ φ ⁻¹' (W ∩ U), ?_, ?_⟩
  · exact (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
      (hWo.inter isOpen_interior)
  · ext x
    constructor
    · rintro ⟨⟨hxs, hxW, hxU⟩, -, hx⟩
      by_contra hne
      refine hW (φ x) hxW (fun h => hne (φ.injOn hxs (mem_extChartAt_source p) h)) ?_
      have hx' : Manifold.IsCriticalPoint I f (φ.symm (φ x)) := by
        rw [φ.left_inv hxs]
        exact hx
      rw [(Manifold.isCriticalPoint_extChartAt_symm_iff hf p hxU).1 hx', h0]
    · rintro rfl
      exact ⟨⟨mem_extChartAt_source _, hpW, hyU⟩, hpC, hp⟩

omit [T2Space M] in
/-- A smooth function on a compact manifold all of whose critical points are non-degenerate has
finitely many critical points. -/
theorem finite_setOf_isCriticalPoint (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hnd : ∀ x, Manifold.IsCriticalPoint I f x → Manifold.IsNondegenerateCriticalPointB I f x) :
    {x | Manifold.IsCriticalPoint I f x}.Finite := by
  simpa using finite_setOf_isCriticalPoint_inter hf isCompact_univ fun x _ => hnd x

/-- **Separating critical values.**  On a compact manifold a function with only non-degenerate
critical points, none of them in the closed set `S`, can be changed by less than `ε`, and not at
all on `S`, into one with the same critical points, non-degenerate and on pairwise distinct
levels, which differs from it by a constant near each of them. -/
theorem exists_injOn_criticalPoints (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    (hnd : ∀ x, Manifold.IsCriticalPoint I f x → Manifold.IsNondegenerateCriticalPointB I f x)
    {S : Set M} (hS : IsClosed S) (hfS : ∀ x ∈ S, ¬Manifold.IsCriticalPoint I f x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ (∀ x ∈ S, g x = f x) ∧ (∀ x, |g x - f x| < ε) ∧
      {x | Manifold.IsCriticalPoint I g x} = {x | Manifold.IsCriticalPoint I f x} ∧
      (∀ x, Manifold.IsCriticalPoint I g x → Manifold.IsNondegenerateCriticalPointB I g x) ∧
      InjOn g {x | Manifold.IsCriticalPoint I g x} := by
  classical
  have hfin := finite_setOf_isCriticalPoint hf hnd
  suffices key : ∀ P : Finset M, (∀ p ∈ P, Manifold.IsCriticalPoint I f p) → ∀ η : ℝ, 0 < η →
      ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ g ∧ (∀ x ∈ S, g x = f x) ∧ (∀ x, |g x - f x| < η) ∧
        (∀ x, Manifold.IsCriticalPoint I g x ↔ Manifold.IsCriticalPoint I f x) ∧
        (∀ x, Manifold.IsCriticalPoint I g x → Manifold.IsNondegenerateCriticalPointB I g x) ∧
        InjOn g P by
    obtain ⟨g, hg, hgS, hgε, hcrit, hgnd, hinj⟩ := key hfin.toFinset (fun p hp => by
      simpa using hp) ε hε
    have heq : {x | Manifold.IsCriticalPoint I g x} = {x | Manifold.IsCriticalPoint I f x} :=
      Set.ext hcrit
    exact ⟨g, hg, hgS, hgε, heq, hgnd, heq ▸ by simpa using hinj⟩
  intro P
  induction P using Finset.induction_on with
  | empty =>
    intro _ η hη
    exact ⟨f, hf, fun _ _ => rfl, fun x => by simpa using hη, fun _ => Iff.rfl, hnd, by simp⟩
  | insert p P hpP ih =>
    intro hP η hη
    obtain ⟨g, hg, hgS, hgη, hcrit, hgnd, hinj⟩ :=
      ih (fun q hq => hP q (Finset.mem_insert_of_mem hq)) (η / 2) (by positivity)
    have hpc : Manifold.IsCriticalPoint I f p := hP p (Finset.mem_insert_self _ _)
    set U₀ : Set M := Sᶜ ∩ ({x | Manifold.IsCriticalPoint I f x} \ {p})ᶜ with hU₀
    have hU₀o : IsOpen U₀ :=
      hS.isOpen_compl.inter (hfin.subset sdiff_subset).isClosed.isOpen_compl
    have hpU₀ : p ∈ U₀ := ⟨fun h => hfS p h hpc, fun hq => hq.2 rfl⟩
    obtain ⟨ρ, hρ⟩ :=
      (SmoothBumpFunction.nhds_basis_support (I := I) (hU₀o.mem_nhds hpU₀)).ex_mem
    have hρ0 : ∀ x, x ∉ U₀ → ρ x = 0 := fun x hx =>
      image_eq_zero_of_notMem_tsupport fun hx' => hx (hρ hx')
    set V : Set M := interior (ρ ⁻¹' {1}) with hV
    have hpV : p ∈ V := mem_interior_iff_mem_nhds.2 ρ.eventuallyEq_one
    have hKcrit : ∀ x ∈ tsupport ρ \ V, ¬Manifold.IsCriticalPoint I g x := by
      rintro x ⟨hxT, hxV⟩ hx
      by_cases hxp : x = p
      · exact hxV (hxp ▸ hpV)
      · exact (hρ hxT).2 ⟨(hcrit x).1 hx, hxp⟩
    obtain ⟨δ, hδ, hstable⟩ := Manifold.exists_pos_forall_not_isCriticalPoint_add_mul
      (hg.of_le (by simp)) (ρ.contMDiff.of_le (by simp))
      ((isClosed_tsupport ρ).sdiff isOpen_interior).isCompact hKcrit
    obtain ⟨c, hcI, hcB⟩ := ((Ioo_infinite (neg_lt_self (lt_min hδ (half_pos hη)))).sdiff
      (P.finite_toSet.image fun q => g q - g p)).nonempty
    have hc : |c| < min δ (η / 2) := abs_lt.2 hcI
    set g' : M → ℝ := fun y => g y + c * ρ y with hg'
    have hg's : ContMDiff I 𝓘(ℝ, ℝ) ∞ g' :=
      hg.add ((contMDiff_const (I := I) (I' := 𝓘(ℝ, ℝ)) (c := c)).smul ρ.contMDiff)
    have hgerm : ∀ x, x ∉ tsupport ρ \ V → ∃ d : ℝ, ∀ᶠ y in 𝓝 x, g' y = g y + d := by
      intro x hx
      by_cases hxV : x ∈ V
      · refine ⟨c, ?_⟩
        filter_upwards [isOpen_interior.mem_nhds hxV] with y hy
        have hy' : y ∈ ρ ⁻¹' {1} := interior_subset hy
        have h1 : ρ y = 1 := hy'
        simp [hg', h1]
      · refine ⟨0, ?_⟩
        filter_upwards [(isClosed_tsupport ρ).isOpen_compl.mem_nhds fun h => hx ⟨h, hxV⟩]
          with y hy
        simp [hg', image_eq_zero_of_notMem_tsupport hy]
    have hcrit' : ∀ x, Manifold.IsCriticalPoint I g' x ↔ Manifold.IsCriticalPoint I g x := by
      intro x
      by_cases hx : x ∈ tsupport ρ \ V
      · exact iff_of_false (hstable c (hc.trans_le (min_le_left _ _)) x hx) (hKcrit x hx)
      · obtain ⟨d, hd⟩ := hgerm x hx
        exact Manifold.isCriticalPoint_congr_add_const hd
    refine ⟨g', hg's, fun x hx => ?_, fun x => ?_, fun x => (hcrit' x).trans (hcrit x),
      fun x hx => ?_, ?_⟩
    · have h0 : ρ x = 0 := hρ0 x fun h => h.1 hx
      simp [hg', h0, hgS x hx]
    · have h1 : |c * ρ x| ≤ |c| := by
        rw [abs_mul, abs_of_nonneg ρ.nonneg]
        exact mul_le_of_le_one_right (abs_nonneg c) ρ.le_one
      have h2 := abs_add_le (g x - f x) (c * ρ x)
      have h3 : |c| < η / 2 := hc.trans_le (min_le_right _ _)
      have h4 : g' x - f x = g x - f x + c * ρ x := by simp [hg']; ring
      rw [h4]
      linarith [hgη x]
    · have hxg := (hcrit' x).1 hx
      obtain ⟨d, hd⟩ := hgerm x fun h => hKcrit x h hxg
      exact (Manifold.isNondegenerateCriticalPoint_congr_add_const (hgnd x hxg).1
        ((hg x).of_le (by decide)) hd).2 (hgnd x hxg)
    · have hq' : ∀ q ∈ P, g' q = g q := fun q hq => by
        have h0 : ρ q = 0 := hρ0 q fun h =>
          h.2 ⟨hP q (Finset.mem_insert_of_mem hq), fun hqp => hpP (by rwa [← hqp])⟩
        simp [hg', h0]
      have hne : ∀ q ∈ P, g' p ≠ g' q := by
        intro q hq heq
        rw [hq' q hq] at heq
        simp only [hg', ρ.eq_one, mul_one] at heq
        exact hcB ⟨q, hq, by linarith⟩
      rw [Finset.coe_insert]
      intro x hx y hy hxy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · exact absurd hxy (hne y hy)
      · exact absurd hxy.symm (hne x hx)
      · exact hinj hx hy (by rw [← hq' x hx, ← hq' y hy]; exact hxy)

end Values

end BordismPresentation
