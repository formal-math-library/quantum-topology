/-
The local homotopy of a complex as a map of smooth functions.
-/
import Canon.Lemmas.Analysis.EllipticTorus.CubeNorm
import Canon.Lemmas.Analysis.EllipticTorus.LocalParametrix

/-!
# The local homotopy on functions

An operator of some order between two cut-offs takes smooth functions to test functions of the
cube with the expected coefficients.  So the local homotopy of a complex acts on smooth functions,
has values in the bundle and lowers the degree by one.

## Main definitions

* `EllipticTorus.SymbolComplex.LocalHomotopy.apply`: the homotopy on smooth functions.

## Main results

* `EllipticTorus.eq_of_coeff_eq`: coefficients determine a test function.
* `EllipticTorus.IsPseudoLocalInCube.isSmoothing_of_disjoint`: parts between disjoint supports.
* `EllipticTorus.SymbolComplex.LocalHomotopy.coeff_apply`: the coefficients.
-/

open MeasureTheory Set Filter
open scoped ContDiff Topology

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

omit [DecidableEq ι] in
/-- A smooth function supported in the cube is determined by its coefficients. -/
theorem eq_of_coeff_eq {f g : (ι → ℝ) → V} (hf : ContDiff ℝ ∞ f) (hfs : tsupport f ⊆ openCube ι)
    (hg : ContDiff ℝ ∞ g) (hgs : tsupport g ⊆ openCube ι) (h : coeff f = coeff g) : f = g := by
  classical
  have e : ∀ {F : (ι → ℝ) → V}, ContDiff ℝ ∞ F → tsupport F ⊆ openCube ι →
      periodize F = fourierSeries (coeff F) := fun {F} hF hFs => by
    rw [← coeff_periodize hFs]
    exact eq_fourierSeries (isPeriodic_periodize F) (contDiff_periodize hFs hF).continuous
      (kerNorm_coeff_ne_top 0 (isPeriodic_periodize F) (contDiff_periodize hFs hF))
  funext x
  by_cases hx : x ∈ openCube ι
  · rw [← periodize_of_mem_openCube f hx, e hf hfs, h, ← e hg hgs, periodize_of_mem_openCube g hx]
  · rw [image_eq_zero_of_notMem_tsupport fun h' => hx (hfs h'),
      image_eq_zero_of_notMem_tsupport fun h' => hx (hgs h')]

omit [DecidableEq ι] in
/-- A cut-off series of a family with all norms finite is a test function. -/
theorem IsTest.contDiff_smul_fourierSeries {η : (ι → ℝ) → ℝ} (hη : IsTest η)
    {c : (ι → ℤ) → V} (hc : ∀ s, sobNorm s c ≠ ⊤) :
    ContDiff ℝ ∞ (fun z => (η z : ℂ) • fourierSeries c z) ∧
      tsupport (fun z => (η z : ℂ) • fourierSeries c z) ⊆ tsupport η ∧
      coeff (fun z => (η z : ℂ) • fourierSeries c z) = cutMul η c := by
  classical
  have hs := contDiff_infty_fourierSeries_of_sobNorm hc
  refine ⟨(hη.contDiff_smul hs).1, (hη.contDiff_smul hs).2, ?_⟩
  rw [coeff_cut_smul hη.2 hη.1 (integrableOn_unitCube hs.continuous),
    coeff_fourierSeries (kerNorm_ne_top_of_sobNorm (hc _))]
  rfl

omit [DecidableEq ι] in
/-- The coefficients of a continuous function have finite order. -/
theorem hasFiniteOrder_coeff_of_continuous {U : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] [FiniteDimensional ℂ U] {f : (ι → ℝ) → U} (hf : Continuous f) :
    HasFiniteOrder (coeff f) :=
  ⟨0, by
    have : CompleteSpace U := FiniteDimensional.complete ℂ U
    rw [sobNorm_zero_coeff (memLp_two_of_continuous hf)]
    exact ENNReal.ofReal_ne_top⟩

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

/-- An operator that is pseudo-local inside the cube is smoothing between cut-offs with disjoint
supports. -/
theorem IsPseudoLocalInCube.isSmoothing_of_disjoint {d : ℤ} {G : ((ι → ℤ) → V) → (ι → ℤ) → W}
    (hG : IsPseudoLocalInCube G) (hGo : IsOfOrder d G) {σ τ : (ι → ℝ) → ℝ} (hσ : IsTest σ)
    (hτ : IsTest τ) (hd : Disjoint (tsupport σ) (tsupport τ)) :
    IsSmoothing fun c => cutMul σ (G (cutMul τ c)) := by
  obtain ⟨ρ, hρ, hρO, hρ1⟩ := exists_isTest_between (isClosed_tsupport τ)
    (isOpen_openCube.inter (isClosed_tsupport σ).isOpen_compl)
    (fun x hx => ⟨hτ.2 hx, fun hx' => hd.le_bot ⟨hx', hx⟩⟩) inter_subset_left
  refine (IsSmoothing.of_comp_left hσ.isOfOrder_cutMul (hG τ ρ hτ hρ hρ1).2).congr fun c hc => ?_
  have hGc := hGo.hasFiniteOrder (hτ.hasFiniteOrder_cutMul hc)
  have hzero : cutMul σ (cutMul ρ (G (cutMul τ c))) = 0 := by
    have h0 := hρ.comp_cutMul_eq_of_eq_on_test (F := cutMul (V := W) σ)
      hσ.isOfOrder_cutMul (IsOfOrder.zero (d := 0)) (fun f hf hs => ?_) hGc
    · exact h0
    · rw [cutMul, ← coeff_cut_smul hσ.2 hσ.1 (integrableOn_unitCube hf.continuous),
        ← coeff_zero (ι := ι) (E := W)]
      refine congrArg coeff (funext fun x => ?_)
      by_cases hx : x ∈ tsupport σ
      · rw [image_eq_zero_of_notMem_tsupport fun h => (hρO (hs h)).2 hx, smul_zero, Pi.zero_apply]
      · rw [image_eq_zero_of_notMem_tsupport hx, Complex.ofReal_zero, zero_smul, Pi.zero_apply]
  rw [hσ.isOfOrder_cutMul.map_sub hGc (hρ.hasFiniteOrder_cutMul hGc), hzero, sub_zero]

end

namespace SymbolComplex.LocalHomotopy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [CompleteSpace V] {C : SymbolComplex ι V} {x₀ : ι → ℝ} (L : LocalHomotopy C x₀)
  {f : (ι → ℝ) → V}

/-- The homotopy on functions, between two cut-offs. -/
def apply (f : (ι → ℝ) → V) : (ι → ℝ) → V := fun z =>
  (L.cutoff z : ℂ) • fourierSeries (L.homotopy (coeff fun y => (L.cutoff y : ℂ) • f y)) z

omit [FiniteDimensional ℂ V] in
/-- The inner set lies in the outer one. -/
theorem inner_subset_outer : L.inner ⊆ L.outer := fun x hx =>
  L.tsupport_cutoff (subset_closure (by
    simp [(L.cutoff_eq_one x (subset_closure hx)).eq_of_nhds]))

/-- The values on a smooth function are a test function with the coefficients of the
homotopy. -/
theorem apply_spec (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (L.apply f) ∧ tsupport (L.apply f) ⊆ tsupport L.cutoff ∧
      coeff (L.apply f) = L.homotopy (coeff f) := by
  have hη := L.isTest_cutoff
  have hg := hη.contDiff_smul hf
  have hall : ∀ s, sobNorm s (L.homotopy (coeff fun y => (L.cutoff y : ℂ) • f y)) ≠ ⊤ := fun s =>
    L.isOfOrder_homotopy.sobNorm_ne_top
      (sobNorm_coeff_ne_top_of_tsupport _ (hg.2.trans hη.2) hg.1)
  obtain ⟨h1, h2, h3⟩ := hη.contDiff_smul_fourierSeries hall
  refine ⟨h1, h2, h3.trans ?_⟩
  rw [coeff_cut_smul hη.2 hη.1 (integrableOn_unitCube hf.continuous)]
  exact L.homotopy_cutMul _ (hasFiniteOrder_coeff_of_continuous hf.continuous)

/-- The values are supported in the outer set. -/
theorem tsupport_apply (hf : ContDiff ℝ ∞ f) : tsupport (L.apply f) ⊆ L.outer :=
  (L.apply_spec hf).2.1.trans L.tsupport_cutoff

/-- The values are in the bundle. -/
theorem bundle_apply (hf : ContDiff ℝ ∞ f) (z : ι → ℝ) (hz : z ∈ L.outer) :
    C.bundle z (L.apply f z) = L.apply f z := by
  obtain ⟨h1, h2, h3⟩ := L.apply_spec hf
  have hO : tsupport (L.apply f) ⊆ L.outer := h2.trans L.tsupport_cutoff
  have hs : HasSymbol C.domain 0 (fun x _ => C.bundle x) fun g x => C.bundle x (g x) :=
    HasSymbol.coeff C.contDiffOn_bundle
  obtain ⟨hb, hbs⟩ := hs.contDiff_indicator C.isOpen_domain L.isOpen_outer
    (fun x hx => (L.outer_subset hx).1) h1 hO
  have hcube : L.outer ⊆ openCube ι := fun x hx => (L.outer_subset hx).2
  have e := eq_of_coeff_eq hb ((hbs.trans hO).trans hcube) h1 (hO.trans hcube) (by
    rw [← L.represents_bundleOp _ h1 hO, h3,
      L.bundleOp_homotopy _ (hasFiniteOrder_coeff_of_continuous hf.continuous)])
  simpa [hz] using congrFun e z

/-- The values have one degree less. -/
theorem proj_apply (p : ℤ) (hf : ContDiff ℝ ∞ f) (z : ι → ℝ) :
    C.proj p (L.apply f z) = L.apply (fun y => C.proj (p + 1) (f y)) z := by
  obtain ⟨h1, h2, h3⟩ := L.apply_spec hf
  have hf' : ContDiff ℝ ∞ fun y => C.proj (p + 1) (f y) :=
    ((C.proj (p + 1)).restrictScalars ℝ).contDiff.comp hf
  obtain ⟨k1, k2, k3⟩ := L.apply_spec hf'
  have hcube : L.outer ⊆ openCube ι := fun x hx => (L.outer_subset hx).2
  have hps : tsupport (fun y => C.proj p (L.apply f y)) ⊆ openCube ι :=
    ((tsupport_comp_subset (map_zero (C.proj p)) _).trans (L.tsupport_apply hf)).trans hcube
  refine congrFun (eq_of_coeff_eq (((C.proj p).restrictScalars ℝ).contDiff.comp h1) hps k1
    ((L.tsupport_apply hf').trans hcube) ?_) z
  rw [k3]
  calc coeff (fun y => C.proj p (L.apply f y))
      = componentMap (C.proj p) (coeff (L.apply f)) :=
        funext fun n => coeff_clm_comp _ (integrableOn_unitCube h1.continuous) n
    _ = L.homotopy (componentMap (C.proj (p + 1)) (coeff f)) := by
        rw [h3, L.componentMap_homotopy p _ (hasFiniteOrder_coeff_of_continuous hf.continuous)]
    _ = _ := congrArg L.homotopy (funext fun n =>
        (coeff_clm_comp _ (integrableOn_unitCube hf.continuous) n).symm)

end SymbolComplex.LocalHomotopy

end EllipticTorus
