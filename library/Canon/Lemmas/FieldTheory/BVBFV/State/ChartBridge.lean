/-
Integrals over the boundary and over pairs of boundary points as kernel integrals.
-/
import Canon.FieldTheory.BVBFV.AbelianBF
import Canon.Lemmas.FieldTheory.BVBFV.State.PowerKernel
import Canon.Lemmas.Manifold.Integral.Fubini
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.CrossForm

/-!
# Kernel integrals in one and two entries

The integral over the boundary of the product of a form with a field, and over pairs of boundary
points of a product of two fields with a form on pairs, are integrals of kernels over the powers
of the boundary in the sense of regular functionals.

## Main results

* `BVBFV.kernelValue_singleKernel`: one entry.
* `BVBFV.kernelValue_pairKernel`: two entries.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory Module Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n : ℕ} {P : PolarisedManifold n}

/-- The standard basis, indexed by the rank. -/
def powerStandardBasis (n : ℕ) :
    Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)

/-- The vectors of the standard basis. -/
theorem powerStandardBasis_apply (a : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) :
    powerStandardBasis n a = EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1 := by
  simp [powerStandardBasis]

/-- Its measure is Lebesgue measure. -/
theorem addHaar_standardBasis : (powerStandardBasis n).addHaar = volume :=
  (Basis.addHaar_reindex _ _).trans (EuclideanSpace.basisFun (Fin n) ℝ).addHaar_eq_volume

/-- The sign of the standard frame of a chart. -/
theorem powerChartSign_eq_frameSign (c z : P.N) :
    powerChartSign c z = Manifold.frameSign (P.boundaryOrientation.toFun z) fun a =>
      tangentCoordChange (𝓡 n) c z z (powerStandardBasis n a) := by
  simp only [powerChartSign, powerStandardBasis_apply]

/-- The entry and the coordinate of a coordinate, by its number. -/
theorem val_powerIndex_symm {m : ℕ} (v : Fin m) (r : Fin n) :
    (((powerIndex n m).symm (v, r) : Fin (0 * (n + 1) + m * n)) : ℕ) = r + n * v := by
  simp [powerIndex, coordinateIndex]

/-- The kernel on one entry given by a form on the boundary. -/
def singleKernel {q : ℕ} (η : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ)
    (y : Fin 1 → P.N) : PowerVector n 1 [⋀^Fin q]→L[ℝ] ℝ :=
  (show EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ from η (y 0)).compContinuousLinearMap
    (ContinuousLinearMap.proj 0)

/-- The kernel of a smooth form is smooth. -/
theorem isSmoothKernel_singleKernel {q : ℕ}
    {η : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ}
    (hη : Manifold.IsSmoothForm (𝓡 n) η) : IsSmoothKernel (singleKernel η) := by
  intro c
  have h := (ContinuousAlternatingMap.compContinuousLinearMapCLM
    (ContinuousLinearMap.proj 0 : PowerVector n 1 →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      (EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ) →L[ℝ] PowerVector n 1 [⋀^Fin q]→L[ℝ] ℝ)
    |>.contDiff.comp_contDiffOn ((hη (c 0)).comp
      ((ContinuousLinearMap.proj 0 : PowerVector n 1 →L[ℝ] EuclideanSpace ℝ (Fin n)).contDiff
        |>.contDiffOn (s := powerTarget c)) fun u hu => hu 0)
  refine h.congr fun u _ => ContinuousAlternatingMap.ext fun v => ?_
  rfl

/-- The frame of one entry is the frame of its chart. -/
theorem powerFrame_one (c y : Fin 1 → P.N) (a : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))
    (h : finrank ℝ (EuclideanSpace ℝ (Fin n)) = 0 * (n + 1) + 1 * n) :
    powerFrame c y (Fin.cast h a) 0 =
      tangentCoordChange (𝓡 n) (c 0) (y 0) (y 0) (powerStandardBasis n a) := by
  have hx : powerIndex n 1 (Fin.cast h a) = (0, Fin.cast finrank_euclideanSpace_fin a) := by
    rw [← Equiv.eq_symm_apply]
    exact Fin.ext (by simp [val_powerIndex_symm])
  simp only [powerFrame, hx, powerStandardBasis_apply]
  exact Pi.single_eq_same _ _

/-- **One entry**: the integral against a field is the integral over the boundary of the
product. -/
theorem kernelValue_singleKernel {q : ℕ}
    {η : (x : P.N) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ}
    (i : Fin 1 → (boundaryFields P).Index) (β : ∀ k, (boundaryFields P).space (i k)) :
    powerKernelValue i (singleKernel η) β = boundaryWedgeIntegral η (stateFieldForm (i 0) (β 0)) := by
  by_cases hq : q + boundaryDegree (i 0) = finrank ℝ (EuclideanSpace ℝ (Fin n))
  swap
  · rw [boundaryWedgeIntegral, Manifold.integral, dif_neg hq, kernelValue_eq_zero]
    simpa using hq
  rw [boundaryWedgeIntegral, Manifold.integral, dif_pos hq]
  refine Eq.trans ?_ (Manifold.chartSum_basis (𝓡 n) P.boundaryOrientation
    (Manifold.wedgeForms η (stateFieldForm (i 0) (β 0))) hq (finBasis ℝ _) (powerStandardBasis n)
    (fun c => ⇑((Manifold.chartPartition (𝓡 n) P.N).1 c)) id)
  rw [Manifold.chartSum, addHaar_standardBasis,
    finsum_eq_sum_of_support_subset _ (s := chartCentres P) ?_]
  · simp only [powerKernelValue]
    refine Finset.sum_equiv (Equiv.funUnique (Fin 1) P.N)
      (fun x => by simp [Fintype.mem_piFinset]) fun c _ => ?_
    have hset : powerTarget c =
        (MeasurableEquiv.funUnique (Fin 1) (EuclideanSpace ℝ (Fin n))) ⁻¹'
          (extChartAt (𝓡 n) (c 0)).target := by
      ext u
      exact ⟨fun hu => hu 0, fun hu v => by rw [Subsingleton.elim v 0]; exact hu⟩
    rw [kernelTerm, hset]
    refine Eq.trans ?_ ((volume_preserving_funUnique (Fin 1)
      (EuclideanSpace ℝ (Fin n))).setIntegral_preimage_emb
        (MeasurableEquiv.measurableEmbedding _) _ _)
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    show powerWeight c u * kernelCoeff i (singleKernel η) β c u =
      ((Manifold.chartPartition (𝓡 n) P.N).1 (c 0) (powerPoint c u 0) * _) • _
    rw [powerWeight, Fin.prod_univ_one, Fin.prod_univ_one, powerChartSign_eq_frameSign,
      smul_eq_mul]
    refine congrArg₂ (· * ·) rfl ?_
    have hd : finrank ℝ (EuclideanSpace ℝ (Fin n)) = 0 * (n + 1) + 1 * n := by simp
    rw [kernelCoeff, wedgeValue_congr_cast _ hd]
    have hlist : (⟨q, singleKernel η (powerPoint c u)⟩ ::
        List.ofFn (fieldAt i β (powerPoint c u))) =
        ([⟨q, η (powerPoint c u 0)⟩, ⟨boundaryDegree (i 0), fieldValue (i 0) (β 0)
          (powerPoint c u 0)⟩] : List (HomForm (EuclideanSpace ℝ (Fin n)))).map fun a =>
          (⟨a.1, a.2.compContinuousLinearMap (ContinuousLinearMap.proj 0)⟩ :
            HomForm (PowerVector n 1)) := by
      rw [show fieldAt i β (powerPoint c u) = fun k => _ from funext (fieldAt_eq _ _ _)]
      simp only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil]
      rfl
    rw [hlist]
    erw [wedgeValue_map_comp]
    rw [show ⇑(ContinuousLinearMap.proj 0 :
        PowerVector n 1 →L[ℝ] EuclideanSpace ℝ (Fin n)) ∘
          (powerFrame c (powerPoint c u) ∘ Fin.cast hd) = fun a =>
        tangentCoordChange (𝓡 n) (c 0) (powerPoint c u 0) (powerPoint c u 0) (powerStandardBasis n a)
      from funext fun a => powerFrame_one c (powerPoint c u) a hd, wedgeValue_cons_wedgeForm _ _
        (M := boundaryDegree (i 0)) (by simp [degreeSum]) hq]
    rw [show wedgeForm (boundaryDegree (i 0)) [(⟨boundaryDegree (i 0), fieldValue (i 0) (β 0)
        (powerPoint c u 0)⟩ : HomForm (EuclideanSpace ℝ (Fin n)))] =
        fieldValue (i 0) (β 0) (powerPoint c u 0) from ?_]
    · rfl
    · refine ContinuousAlternatingMap.ext fun v => ?_
      rw [wedgeForm_apply, wedgeValue_cons_wedgeForm _ _ (M := 0) rfl (Nat.add_zero _),
        show wedgeForm 0 ([] : List (HomForm (EuclideanSpace ℝ (Fin n)))) =
          ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0) (1 : ℝ)
          from rfl,
        Manifold.WedgeAlgebra.wedgeAt_comm, Manifold.LocalCohomology.wedgeAt_degree_zero]
      simp only [Nat.mul_zero, pow_zero, one_smul, ContinuousAlternatingMap.constOfIsEmpty_apply,
        one_mul]
      rfl
  · intro c hc
    rw [Finset.mem_coe, chartCentres, Set.Finite.mem_toFinset]
    by_contra h0
    refine hc (setIntegral_eq_zero_of_forall_eq_zero fun z _ => ?_)
    have : (Manifold.chartPartition (𝓡 n) P.N).1 c ((extChartAt (𝓡 n) c).symm z) = 0 :=
      by_contra fun h => h0 ⟨_, h⟩
    show ((Manifold.chartPartition (𝓡 n) P.N).1 c ((extChartAt (𝓡 n) c).symm z) * _) • _ = _
    rw [this, zero_mul, zero_smul]

/-- The kernel on two entries given by a form on pairs. -/
def pairKernel {k : ℕ}
    (K : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin k]→L[ℝ] ℝ)
    (y : Fin 2 → P.N) : PowerVector n 2 [⋀^Fin k]→L[ℝ] ℝ :=
  (show (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) [⋀^Fin k]→L[ℝ] ℝ from
    K (y 0, y 1)).compContinuousLinearMap
      ((ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1))

/-- The kernel of a smooth form on pairs is smooth. -/
theorem isSmoothKernel_pairKernel {k : ℕ}
    {K : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin k]→L[ℝ] ℝ}
    (hK : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) K) : IsSmoothKernel (pairKernel K) := by
  intro c
  set L : PowerVector n 2 →L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
    (ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1)
  have htgt : ∀ u ∈ powerTarget c, L u ∈ (extChartAt ((𝓡 n).prod (𝓡 n)) (c 0, c 1)).target := by
    intro u hu
    rw [extChartAt_prod]
    exact ⟨hu 0, hu 1⟩
  have h := (ContinuousAlternatingMap.compContinuousLinearMapCLM L :
      ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) [⋀^Fin k]→L[ℝ] ℝ) →L[ℝ]
        PowerVector n 2 [⋀^Fin k]→L[ℝ] ℝ).contDiff.comp_contDiffOn
    ((hK (c 0, c 1)).comp (L.contDiff.contDiffOn (s := powerTarget c)) htgt)
  refine h.congr fun u hu => ContinuousAlternatingMap.ext fun v => ?_
  have hsymm : (extChartAt ((𝓡 n).prod (𝓡 n)) (c 0, c 1)).symm (L u) =
      (powerPoint c u 0, powerPoint c u 1) := by
    rw [extChartAt_prod]
    rfl
  have hx : ∀ l, powerPoint c u l ∈ (extChartAt (𝓡 n) (c l)).source :=
    fun l => (extChartAt (𝓡 n) (c l)).map_target (hu l)
  show kernelInChart (pairKernel K) c u v =
    Manifold.formInChartB ((𝓡 n).prod (𝓡 n)) (c 0, c 1) K (L u) (L ∘ v)
  unfold Manifold.formInChartB
  rw [hsymm]
  refine congrArg (fun w : Fin k → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
    (show (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) [⋀^Fin k]→L[ℝ] ℝ from
      K (powerPoint c u 0, powerPoint c u 1)) w) (funext fun a => ?_)
  show ((tangentCoordChange (𝓡 n) (c 0) (powerPoint c u 0) (powerPoint c u 0) (v a 0),
      tangentCoordChange (𝓡 n) (c 1) (powerPoint c u 1) (powerPoint c u 1) (v a 1)) :
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =
    tangentCoordChange ((𝓡 n).prod (𝓡 n)) (c 0, c 1) (powerPoint c u 0, powerPoint c u 1)
      (powerPoint c u 0, powerPoint c u 1) (v a 0, v a 1)
  rw [tangentCoordChange_prod
    (p := (c 0, c 1)) (q := (powerPoint c u 0, powerPoint c u 1))
    (z := (powerPoint c u 0, powerPoint c u 1)) ⟨hx 0, mem_extChartAt_source _⟩
    ⟨hx 1, mem_extChartAt_source _⟩]
  rfl

/-- The standard basis of a pair of model spaces. -/
def pairBasis (n : ℕ) :
    Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) ℝ
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  ((powerStandardBasis n).prod (powerStandardBasis n)).reindex (_root_.Orientation.finSumFinrankEquiv ℝ _ _)

/-- Its measure is Lebesgue measure. -/
theorem addHaar_pairBasis :
    (pairBasis n).addHaar = (volume : Measure (EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n))) := by
  rw [pairBasis, Basis.addHaar_reindex, Basis.prod_addHaar, addHaar_standardBasis,
    Measure.volume_eq_prod]

/-- The sign of the standard frame of a product of two charts. -/
theorem frameSign_pairBasis {c x : P.N} {c' y : P.N} (hx : x ∈ (extChartAt (𝓡 n) c).source)
    (hy : y ∈ (extChartAt (𝓡 n) c').source) :
    Manifold.frameSign ((P.boundaryOrientation.prod P.boundaryOrientation).toFun (x, y))
        (fun a => (tangentCoordChange ((𝓡 n).prod (𝓡 n)) (c, c') (x, y) (x, y) (pairBasis n a) :
          TangentSpace ((𝓡 n).prod (𝓡 n)) (x, y))) =
      powerChartSign c x * powerChartSign c' y := by
  let A : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.equivOfDetNeZero (tangentCoordChange (𝓡 n) c x x : _ →ₗ[ℝ] _)
      (Manifold.det_tangentCoordChange_ne_zero' (𝓡 n) hx (mem_extChartAt_source x))
  let A' : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.equivOfDetNeZero (tangentCoordChange (𝓡 n) c' y y : _ →ₗ[ℝ] _)
      (Manifold.det_tangentCoordChange_ne_zero' (𝓡 n) hy (mem_extChartAt_source y))
  have hb : (fun a => (tangentCoordChange ((𝓡 n).prod (𝓡 n)) (c, c') (x, y) (x, y) (pairBasis n a) :
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) =
      ⇑((((powerStandardBasis n).map A).prod ((powerStandardBasis n).map A')).reindex
        (_root_.Orientation.finSumFinrankEquiv ℝ _ _)) := by
    funext a
    rw [tangentCoordChange_prod (p := (c, c')) (q := (x, y)) (z := (x, y))
      ⟨hx, mem_extChartAt_source x⟩ ⟨hy, mem_extChartAt_source y⟩]
    simp only [pairBasis, Basis.reindex_apply]
    rcases (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n))).symm a with v | v <;>
      simp [A, A']
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) x) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  have : FiniteDimensional ℝ (TangentSpace (𝓡 n) y) :=
    inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
  rw [powerChartSign_eq_frameSign, powerChartSign_eq_frameSign]
  refine Eq.trans ?_ ((Manifold.frameSign_prod (V := TangentSpace (𝓡 n) x)
    (W := TangentSpace (𝓡 n) y) (P.boundaryOrientation.toFun x) (P.boundaryOrientation.toFun y)
    ((powerStandardBasis n).map A) ((powerStandardBasis n).map A')).trans ?_)
  · exact congrArg _ hb
  · rfl

/-- The frame of two entries is the frame of the product of their charts. -/
theorem powerFrame_two {c y : Fin 2 → P.N} (h0 : y 0 ∈ (extChartAt (𝓡 n) (c 0)).source)
    (h1 : y 1 ∈ (extChartAt (𝓡 n) (c 1)).source)
    (a : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))))
    (h : finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =
      0 * (n + 1) + 2 * n) :
    (powerFrame c y (Fin.cast h a) 0, powerFrame c y (Fin.cast h a) 1) =
      tangentCoordChange ((𝓡 n).prod (𝓡 n)) (c 0, c 1) (y 0, y 1) (y 0, y 1) (pairBasis n a) := by
  obtain ⟨s, rfl⟩ := (_root_.Orientation.finSumFinrankEquiv ℝ (EuclideanSpace ℝ (Fin n))
    (EuclideanSpace ℝ (Fin n))).surjective a
  rw [tangentCoordChange_prod (p := (c 0, c 1)) (q := (y 0, y 1)) (z := (y 0, y 1))
    ⟨h0, mem_extChartAt_source _⟩ ⟨h1, mem_extChartAt_source _⟩, pairBasis,
    Basis.reindex_apply, Equiv.symm_apply_apply]
  rcases s with v | v
  · have hx : powerIndex n 2 (Fin.cast h (_root_.Orientation.finSumFinrankEquiv ℝ
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) (Sum.inl v))) =
        (0, Fin.cast finrank_euclideanSpace_fin v) := by
      rw [← Equiv.eq_symm_apply]
      exact Fin.ext (by simp [val_powerIndex_symm, _root_.Orientation.finSumFinrankEquiv])
    simp [powerFrame, hx, powerStandardBasis_apply]
  · have hx : powerIndex n 2 (Fin.cast h (_root_.Orientation.finSumFinrankEquiv ℝ
        (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)) (Sum.inr v))) =
        (1, Fin.cast finrank_euclideanSpace_fin v) := by
      rw [← Equiv.eq_symm_apply]
      exact Fin.ext (by
        simp [val_powerIndex_symm, _root_.Orientation.finSumFinrankEquiv, add_comm])
    simp [powerFrame, hx, powerStandardBasis_apply]

/-- **Two entries**: the integral against two fields is the integral over pairs of boundary
points of their product with the form. -/
theorem kernelValue_pairKernel {k : ℕ}
    {K : (z : P.N × P.N) → TangentSpace ((𝓡 n).prod (𝓡 n)) z [⋀^Fin k]→L[ℝ] ℝ}
    (hK : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) K)
    (i : Fin 2 → (boundaryFields P).Index) (β : ∀ k, (boundaryFields P).space (i k)) :
    powerKernelValue i (pairKernel K) β = (-1) ^ (k * boundaryDegree (i 0)) *
      Manifold.integral ((𝓡 n).prod (𝓡 n)) (P.boundaryOrientation.prod P.boundaryOrientation)
        (Manifold.wedgeForms
          (Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst (stateFieldForm (i 0) (β 0)))
          (Manifold.wedgeForms K
            (Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd (stateFieldForm (i 1) (β 1))))) := by
  set α := Manifold.wedgeForms
    (Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.fst (stateFieldForm (i 0) (β 0)))
    (Manifold.wedgeForms K
      (Manifold.pullback ((𝓡 n).prod (𝓡 n)) (𝓡 n) Prod.snd (stateFieldForm (i 1) (β 1)))) with hαdef
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) =
      0 * (n + 1) + 2 * n := by
    simp [two_mul]
  by_cases hdeg : boundaryDegree (i 0) + (k + boundaryDegree (i 1)) =
      finrank ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
  swap
  · rw [Manifold.integral, dif_neg hdeg, mul_zero, kernelValue_eq_zero]
    rw [Fin.sum_univ_two]
    omega
  have hα : Manifold.IsSmoothForm ((𝓡 n).prod (𝓡 n)) α :=
    Manifold.WedgeAlgebra.isSmoothForm_wedgeForms
      ((isSmoothForm_boundaryForm _ _).pullback contMDiff_fst)
      (Manifold.WedgeAlgebra.isSmoothForm_wedgeForms hK
        ((isSmoothForm_boundaryForm _ _).pullback contMDiff_snd))
  set ρ := (Manifold.chartPartition (𝓡 n) P.N).1 with hρ
  set W := Manifold.prodPartition ρ.toPartitionOfUnity ρ.toPartitionOfUnity with hW
  have h1 : Manifold.integral ((𝓡 n).prod (𝓡 n))
      (P.boundaryOrientation.prod P.boundaryOrientation) α =
      Manifold.chartSum ((𝓡 n).prod (𝓡 n)) (P.boundaryOrientation.prod P.boundaryOrientation) α
        hdeg (pairBasis n) (pairBasis n).addHaar (fun c => ⇑(W c)) id := by
    rw [← Manifold.chartSum_basis ((𝓡 n).prod (𝓡 n)) _ α hdeg (pairBasis n)
      (finBasis ℝ (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))]
    refine Eq.trans ?_ (Manifold.chartSum_eq_of_partition ((𝓡 n).prod (𝓡 n)) _
      (hα.continuousInCharts _) isClosed_closure.isCompact hdeg _
      (Manifold.chartPartition ((𝓡 n).prod (𝓡 n)) (P.N × P.N)).1.toPartitionOfUnity id
      (Manifold.chartPartition_isSubordinate _) _ id Manifold.prodPartition_isSubordinate)
    rw [Manifold.integral, dif_pos hdeg]
    rfl
  rw [h1, Manifold.chartSum, addHaar_pairBasis,
    finsum_eq_sum_of_support_subset _ (s := chartCentres P ×ˢ chartCentres P) ?_, Finset.mul_sum]
  · simp only [powerKernelValue]
    refine Finset.sum_equiv (finTwoArrowEquiv P.N)
      (fun x => by simp [Fintype.mem_piFinset, Fin.forall_fin_two]) fun c _ => ?_
    have hset : powerTarget c =
        (MeasurableEquiv.finTwoArrow (α := EuclideanSpace ℝ (Fin n))) ⁻¹'
          (extChartAt ((𝓡 n).prod (𝓡 n)) (c 0, c 1)).target := by
      ext u
      rw [extChartAt_prod]
      exact ⟨fun hu => ⟨hu 0, hu 1⟩, fun hu => Fin.forall_fin_two.2 ⟨hu.1, hu.2⟩⟩
    rw [kernelTerm, hset, ← integral_const_mul]
    refine Eq.trans ?_ ((volume_preserving_finTwoArrow
      (EuclideanSpace ℝ (Fin n))).setIntegral_preimage_emb
        (MeasurableEquiv.measurableEmbedding _) _ _)
    have hmeas : MeasurableSet ((MeasurableEquiv.finTwoArrow (α := EuclideanSpace ℝ (Fin n))) ⁻¹'
        (extChartAt ((𝓡 n).prod (𝓡 n)) (c 0, c 1)).target) :=
      (Manifold.measurableSet_extChartAt_target _ _).preimage (MeasurableEquiv.measurable _)
    refine setIntegral_congr_fun hmeas fun u hu => ?_
    have hsymm : (extChartAt ((𝓡 n).prod (𝓡 n)) (c 0, c 1)).symm (u 0, u 1) =
        (powerPoint c u 0, powerPoint c u 1) := by
      rw [extChartAt_prod]
      rfl
    have hu' : u ∈ powerTarget c := hset ▸ hu
    have hx : ∀ l, powerPoint c u l ∈ (extChartAt (𝓡 n) (c l)).source :=
      fun l => (extChartAt (𝓡 n) (c l)).map_target (hu' l)
    show powerWeight c u * kernelCoeff i (pairKernel K) β c u = (-1) ^ (k * boundaryDegree (i 0)) *
      (((W (c 0, c 1)) ((extChartAt ((𝓡 n).prod (𝓡 n)) (c 0, c 1)).symm (u 0, u 1)) *
        Manifold.frameSign ((P.boundaryOrientation.prod P.boundaryOrientation).toFun
            ((extChartAt ((𝓡 n).prod (𝓡 n)) (c 0, c 1)).symm (u 0, u 1)))
          (fun a => tangentCoordChange ((𝓡 n).prod (𝓡 n)) (c 0, c 1)
            ((extChartAt ((𝓡 n).prod (𝓡 n)) (c 0, c 1)).symm (u 0, u 1))
            ((extChartAt ((𝓡 n).prod (𝓡 n)) (c 0, c 1)).symm (u 0, u 1)) (pairBasis n a))) *
        α ((extChartAt ((𝓡 n).prod (𝓡 n)) (c 0, c 1)).symm (u 0, u 1))
          (fun a => tangentCoordChange ((𝓡 n).prod (𝓡 n)) (c 0, c 1)
            ((extChartAt ((𝓡 n).prod (𝓡 n)) (c 0, c 1)).symm (u 0, u 1))
            ((extChartAt ((𝓡 n).prod (𝓡 n)) (c 0, c 1)).symm (u 0, u 1))
            (pairBasis n (Fin.cast hdeg a))))
    rw [hsymm]
    refine Eq.trans ?_ (congrArg (fun s => (-1 : ℝ) ^ (k * boundaryDegree (i 0)) *
      ((W (c 0, c 1)) (powerPoint c u 0, powerPoint c u 1) * s *
        α (powerPoint c u 0, powerPoint c u 1)
          (fun a => tangentCoordChange ((𝓡 n).prod (𝓡 n)) (c 0, c 1)
            (powerPoint c u 0, powerPoint c u 1) (powerPoint c u 0, powerPoint c u 1)
            (pairBasis n (Fin.cast hdeg a))))) (frameSign_pairBasis (hx 0) (hx 1))).symm
    rw [powerWeight, Fin.prod_univ_two, Fin.prod_univ_two, kernelCoeff,
      wedgeValue_congr_cast _ hfr]
    have hlist : (⟨k, pairKernel K (powerPoint c u)⟩ ::
        List.ofFn (fieldAt i β (powerPoint c u))) =
        ([⟨k, K (powerPoint c u 0, powerPoint c u 1)⟩,
          ⟨boundaryDegree (i 0), (fieldValue (i 0) (β 0) (powerPoint c u 0)).compContinuousLinearMap
            (ContinuousLinearMap.fst ℝ _ _)⟩,
          ⟨boundaryDegree (i 1), (fieldValue (i 1) (β 1) (powerPoint c u 1)).compContinuousLinearMap
            (ContinuousLinearMap.snd ℝ _ _)⟩] :
          List (HomForm (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))).map fun a =>
          (⟨a.1, a.2.compContinuousLinearMap
            ((ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1))⟩ :
            HomForm (PowerVector n 2)) := by
      rw [show fieldAt i β (powerPoint c u) = fun l => _ from funext (fieldAt_eq _ _ _)]
      simp only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil]
      rfl
    rw [hlist]
    erw [wedgeValue_map_comp]
    rw [show ⇑((ContinuousLinearMap.proj 0).prod (ContinuousLinearMap.proj 1) :
        PowerVector n 2 →L[ℝ] EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∘
          (powerFrame c (powerPoint c u) ∘ Fin.cast hfr) = fun a =>
        tangentCoordChange ((𝓡 n).prod (𝓡 n)) (c 0, c 1) (powerPoint c u 0, powerPoint c u 1)
          (powerPoint c u 0, powerPoint c u 1) (pairBasis n a)
      from funext fun a => powerFrame_two (hx 0) (hx 1) a hfr,
      wedgeValue_swap]
    rw [wedgeValue_cons_wedgeForm _ _ (M := k + boundaryDegree (i 1)) (by simp [degreeSum]) hdeg]
    have hin : wedgeForm (k + boundaryDegree (i 1)) ([⟨k, K (powerPoint c u 0, powerPoint c u 1)⟩,
        ⟨boundaryDegree (i 1), (fieldValue (i 1) (β 1) (powerPoint c u 1)).compContinuousLinearMap
          (ContinuousLinearMap.snd ℝ _ _)⟩] :
        List (HomForm (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))) =
        Manifold.wedgeAt (K (powerPoint c u 0, powerPoint c u 1))
          ((fieldValue (i 1) (β 1) (powerPoint c u 1)).compContinuousLinearMap
            (ContinuousLinearMap.snd ℝ _ _)) := by
      refine ContinuousAlternatingMap.ext fun v => ?_
      exact (wedgeForm_apply _ _).trans (wedgeValue_pair _ _ rfl _)
    rw [hin]
    show _ = _ * (ρ (c 0) (powerPoint c u 0) * ρ (c 1) (powerPoint c u 1) * _ * _)
    simp only [hαdef, Manifold.wedgeForms, Manifold.pullback, mfderiv_fst, mfderiv_snd, hρ]
    ring_nf
    rfl
  · rintro ⟨c, c'⟩ hc
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, chartCentres,
      Set.Finite.mem_toFinset]
    refine ⟨?_, ?_⟩ <;> by_contra h0 <;>
      refine hc (setIntegral_eq_zero_of_forall_eq_zero fun z _ => ?_)
    · have : ∀ x, ρ c x = 0 := fun x => by_contra fun h => h0 ⟨x, h⟩
      show ((ρ c _ * ρ c' _) * _) • _ = _
      rw [this, zero_mul, zero_mul, zero_smul]
    · have : ∀ x, ρ c' x = 0 := fun x => by_contra fun h => h0 ⟨x, h⟩
      show ((ρ c _ * ρ c' _) * _) • _ = _
      rw [this, mul_zero, zero_mul, zero_smul]

end BVBFV
