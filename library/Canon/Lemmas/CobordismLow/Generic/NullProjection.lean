import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Parameters of an overdetermined system of equations

A family of systems of equations in unknowns `z`, depending on a parameter `p`, in which the
equations outnumber the unknowns and can be moved independently by the parameter, has no
solution for almost all parameters: the parameters with a solution form a set of Hausdorff
dimension at most `dim P + dim Z - dim W`. This is the only case of Sard's theorem that the
perturbations of coordinate functions of bordisms need.

## Main results

* `CobordismLow.dimH_fst_zeros_le`: the bound on the dimension.
* `CobordismLow.dense_setOf_forall_ne_zero`: for countably many such systems the parameters
  without solutions are dense.
-/

open Set Topology Module

namespace CobordismLow

variable {P Z W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The parameters with a solution of a system whose derivative in the parameter is onto form a
set of dimension at most the number of parameters and unknowns minus the number of equations. -/
theorem dimH_fst_zeros_le {Φ : P × Z → W} {S : Set (P × Z)}
    (hS : ∀ x ∈ S, Φ x = 0 ∧ ContDiffAt ℝ 1 Φ x ∧
      Function.Surjective ((fderiv ℝ Φ x).comp (ContinuousLinearMap.inl ℝ P Z))) :
    dimH (Prod.fst '' S) ≤ ((finrank ℝ P + finrank ℝ Z - finrank ℝ W : ℕ) : ℕ∞) := by
  have key : ∀ x ∈ S, ∃ U ∈ 𝓝 x,
      dimH (Prod.fst '' (S ∩ U)) ≤ ((finrank ℝ P + finrank ℝ Z - finrank ℝ W : ℕ) : ℕ∞) := by
    intro x hx
    obtain ⟨h0, hd, hsurj⟩ := hS x hx
    set L : P →L[ℝ] W := (fderiv ℝ Φ x).comp (ContinuousLinearMap.inl ℝ P Z) with hL
    obtain ⟨q, hq⟩ :=
      LinearMap.exists_leftInverse_of_injective L.ker.subtype (Submodule.ker_subtype _)
    let π : P →L[ℝ] L.ker := LinearMap.toContinuousLinearMap q
    have hπ : ∀ v : L.ker, π v = v := fun v => LinearMap.congr_fun hq v
    have hrange : finrank ℝ W + finrank ℝ L.ker = finrank ℝ P := by
      have h := LinearMap.finrank_range_add_finrank_ker (L : P →ₗ[ℝ] W)
      rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h
      exact h
    let D : P × Z →L[ℝ] W × L.ker × Z :=
      (fderiv ℝ Φ x).prod
        ((π.comp (ContinuousLinearMap.fst ℝ P Z)).prod (ContinuousLinearMap.snd ℝ P Z))
    have hinj : Function.Injective D := by
      refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
      obtain ⟨p, z⟩ := v
      obtain ⟨h1, h2, rfl⟩ : fderiv ℝ Φ x (p, z) = 0 ∧ π p = 0 ∧ z = 0 := by
        simpa [D, Prod.ext_iff] using hv
      have hp : p ∈ L.ker := by
        show L p = 0
        simpa [hL] using h1
      have hp0 : (⟨p, hp⟩ : L.ker) = 0 := (hπ ⟨p, hp⟩).symm.trans h2
      simpa using congrArg Subtype.val hp0
    have hrk : finrank ℝ (P × Z) = finrank ℝ (W × L.ker × Z) := by
      simp only [Module.finrank_prod]
      omega
    let D' : (P × Z) ≃L[ℝ] W × L.ker × Z :=
      (LinearEquiv.ofInjectiveOfFinrankEq (D : P × Z →ₗ[ℝ] W × L.ker × Z) hinj
        hrk).toContinuousLinearEquiv
    let Ψ : P × Z → W × L.ker × Z := fun y => (Φ y, π y.1, y.2)
    have hΨd : HasFDerivAt Ψ (D' : P × Z →L[ℝ] W × L.ker × Z) x := by
      have h : HasFDerivAt Ψ D x := (hd.differentiableAt one_ne_zero).hasFDerivAt.prodMk
        (((π.comp (ContinuousLinearMap.fst ℝ P Z)).hasFDerivAt).prodMk
          (ContinuousLinearMap.snd ℝ P Z).hasFDerivAt)
      convert! h using 1
    have hΨc : ContDiffAt ℝ 1 Ψ x := hd.prodMk
      (((π.comp (ContinuousLinearMap.fst ℝ P Z)).contDiff.contDiffAt).prodMk contDiffAt_snd)
    let e := hΨc.toOpenPartialHomeomorph Ψ hΨd one_ne_zero
    obtain ⟨C, V, hV, hlip⟩ := (hΨc.to_localInverse hΨd one_ne_zero).exists_lipschitzOnWith
    refine ⟨e.source ∩ Ψ ⁻¹' V,
      Filter.inter_mem (e.open_source.mem_nhds (hΨc.mem_toOpenPartialHomeomorph_source hΨd
        one_ne_zero)) (hΨc.continuousAt.preimage_mem_nhds hV), ?_⟩
    let ι : L.ker × Z → W × L.ker × Z := fun y => (0, y)
    have hι : LipschitzWith 1 ι := (LipschitzWith.const (0 : W)).prodMk LipschitzWith.id |>.weaken
      (by simp)
    have hfst : LipschitzWith 1 (Prod.fst : P × Z → P) := LipschitzWith.prod_fst
    have hg : LipschitzOnWith (1 * (C * 1))
        (Prod.fst ∘ hΨc.localInverse hΨd one_ne_zero ∘ ι) (ι ⁻¹' V) :=
      hfst.comp_lipschitzOnWith (hlip.comp hι.lipschitzOnWith (mapsTo_preimage ι V))
    calc dimH (Prod.fst '' (S ∩ (e.source ∩ Ψ ⁻¹' V)))
        ≤ dimH ((Prod.fst ∘ hΨc.localInverse hΨd one_ne_zero ∘ ι) '' (ι ⁻¹' V)) := by
          refine dimH_mono ?_
          rintro _ ⟨y, ⟨hyS, hysrc, hyV⟩, rfl⟩
          have hy0 : ι (π y.1, y.2) = Ψ y := Prod.ext (hS y hyS).1.symm rfl
          refine ⟨(π y.1, y.2), show ι (π y.1, y.2) ∈ V by rw [hy0]; exact hyV, ?_⟩
          show (hΨc.localInverse hΨd one_ne_zero (ι (π y.1, y.2))).1 = y.1
          rw [hy0]
          exact congrArg Prod.fst (e.left_inv hysrc)
      _ ≤ dimH (ι ⁻¹' V) := hg.dimH_image_le
      _ ≤ dimH (univ : Set (L.ker × Z)) := dimH_mono (subset_univ _)
      _ = finrank ℝ (L.ker × Z) := Real.dimH_univ_eq_finrank _
      _ = _ := by
        rw [Module.finrank_prod]
        norm_cast
        omega
  choose! U hU hUd using key
  obtain ⟨u, huS, huc, hu⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (s := S) fun x hx => mem_nhdsWithin_of_mem_nhds (hU x hx)
  refine (dimH_mono (image_mono (fun y hy => ?_ : S ⊆ ⋃ x ∈ u, S ∩ U x))).trans ?_
  · obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (hu hy)
    exact mem_iUnion₂.2 ⟨x, hx, hy, hyx⟩
  · rw [image_iUnion₂, dimH_bUnion huc]
    exact iSup₂_le fun x hx => hUd x (huS hx)

/-- Parameters without solutions of countably many overdetermined systems, each of which can be
moved independently by the parameter, are dense. -/
theorem dense_setOf_forall_ne_zero {ι : Type*} [Countable ι] {Z W : ι → Type*}
    [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)] [∀ i, FiniteDimensional ℝ (Z i)]
    [∀ i, NormedAddCommGroup (W i)] [∀ i, NormedSpace ℝ (W i)] [∀ i, FiniteDimensional ℝ (W i)]
    (Φ : ∀ i, P × Z i → W i) (U : ∀ i, Set (P × Z i))
    (hdim : ∀ i, finrank ℝ (Z i) < finrank ℝ (W i))
    (hΦ : ∀ i, ∀ x ∈ U i, Φ i x = 0 → ContDiffAt ℝ 1 (Φ i) x ∧
      Function.Surjective ((fderiv ℝ (Φ i) x).comp (ContinuousLinearMap.inl ℝ P (Z i)))) :
    Dense {p : P | ∀ i z, (p, z) ∈ U i → Φ i (p, z) ≠ 0} := by
  let B : ι → Set P := fun i => Prod.fst '' {x ∈ U i | Φ i x = 0}
  have hset : {p : P | ∀ i z, (p, z) ∈ U i → Φ i (p, z) ≠ 0} = (⋃ i, B i)ᶜ := by
    ext p
    simp [B]
  rw [hset]
  rcases Nat.eq_zero_or_pos (finrank ℝ P) with hP | hP
  · have hB : ∀ i, B i = ∅ := fun i => by
      refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨x, ⟨hxU, hx0⟩, rfl⟩
      have h := LinearMap.finrank_le_finrank_of_surjective
        (f := ((fderiv ℝ (Φ i) x).comp (ContinuousLinearMap.inl ℝ P (Z i)) : P →ₗ[ℝ] W i))
        (hΦ i x hxU hx0).2
      have := hdim i
      omega
    simp [hB]
  · refine dense_compl_of_dimH_lt_finrank (lt_of_le_of_lt ?_
      (show ((finrank ℝ P - 1 : ℕ) : ENNReal) < finrank ℝ P by
        exact_mod_cast Nat.sub_lt hP one_pos))
    rw [dimH_iUnion]
    refine iSup_le fun i => (dimH_fst_zeros_le fun x hx => ⟨hx.2, hΦ i x hx.1 hx.2⟩).trans ?_
    have := hdim i
    norm_cast
    omega

end CobordismLow
