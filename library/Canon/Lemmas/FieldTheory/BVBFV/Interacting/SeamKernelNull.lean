/-
A kernel on the seam which integrates to zero against all fields vanishes almost everywhere.
-/
import Canon.Lemmas.Analysis.Distribution.ProductTest
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.SeamTestForms
import Canon.Lemmas.FieldTheory.BVBFV.State.PowerKernel
import Canon.Lemmas.FieldTheory.BVBFV.TopForm

/-!
# Kernels determined by their integrals

A block homogeneous kernel on the configurations of `k` points of the seam whose integrals
against all products of smooth forms of complementary degrees vanish is zero almost everywhere in
the coordinates of every product of charts.

## Main results

* `BVBFV.BoundaryGluing.ae_eq_zero_of_forall_integral_kernelIntegrand`

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

variable {n k : ℕ}

/-- The coordinate vectors of configurations without bulk points, numbered as in
`BVBFV.coordinateIndex`. -/
def seamBasis (n k : ℕ) : Basis (Fin (0 * (n + 1) + k * n)) ℝ (PowerVector n k) :=
  (blockBasis n k).reindex (((coordinateIndex n 0 k).trans (Equiv.emptySum _ _)).trans
    (Equiv.sigmaEquivProd _ _).symm).symm

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- The differential of the product of charts at given coordinates, on the tuples of points. -/
def powerTangent (e : Fin k → N) (v : PowerVector n k) : PowerVector n k →L[ℝ] PowerVector n k :=
  ContinuousLinearMap.pi fun r =>
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
      tangentCoordChange (𝓡 n) (e r) ((extChartAt (𝓡 n) (e r)).symm (v r))
        ((extChartAt (𝓡 n) (e r)).symm (v r))).comp (ContinuousLinearMap.proj r)

/-- The frame of a product of charts on tuples of points. -/
theorem snd_configurationFrame_eq {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [IsManifold (𝓡∂ (n + 1)) ∞ M]
    (c x : Fin 0 → M) (e : Fin k → N) (v : PowerVector n k) :
    (fun i => (configurationFrame c x e (fun r => (extChartAt (𝓡 n) (e r)).symm (v r)) i).2) =
      powerTangent e v ∘ seamBasis n k := by
  funext i
  rcases h : coordinateIndex n 0 k i with ⟨w, -⟩ | ⟨r, a⟩
  · exact w.elim0
  · rw [Function.comp_apply, seamBasis, Basis.reindex_apply]
    simp only [configurationFrame, h, Equiv.symm_symm, Equiv.trans_apply, Equiv.emptySum_apply_inr,
      Equiv.sigmaEquivProd_symm_apply, blockBasis_apply]
    funext s
    by_cases hs : s = r
    · subst hs
      simp [powerTangent]
    · simp [powerTangent, Pi.single_eq_of_ne hs]

/-- The differential of a product of charts is surjective at coordinates in the targets. -/
theorem surjective_powerTangent {e : Fin k → N} {v : PowerVector n k}
    (hv : ∀ r, v r ∈ (extChartAt (𝓡 n) (e r)).target) :
    Function.Surjective (powerTangent e v) := fun w => by
  refine ⟨fun r => tangentCoordChange (𝓡 n) ((extChartAt (𝓡 n) (e r)).symm (v r)) (e r)
    ((extChartAt (𝓡 n) (e r)).symm (v r)) (w r), funext fun r => ?_⟩
  have hy := (extChartAt (𝓡 n) (e r)).map_target (hv r)
  exact (tangentCoordChange_comp (I := 𝓡 n)
    ⟨⟨mem_extChartAt_source (I := 𝓡 n) _, hy⟩, mem_extChartAt_source (I := 𝓡 n) _⟩).trans
      (tangentCoordChange_self (I := 𝓡 n) (mem_extChartAt_source (I := 𝓡 n) _))

namespace BoundaryGluing

variable {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P) {D : ℕ} {deg q : Fin k → ℕ}

/-- The product of forms with a kernel is a form of top degree. -/
theorem isTopForm_kernelIntegrand (fs : (Fin k → G.S) → List (HomForm (PowerVector n k)))
    (κ : SeamKernel G k) : IsTopForm (n := n) (kernelIntegrand G fs κ) :=
  Supplements.isTopForm_add
    (Supplements.isTopForm_wedgeValue_snd fun _ y => fs y ++ [⟨κ.1, κ.2.1 y⟩])
    (Supplements.isTopForm_mul (fun _ _ => Complex.I)
      (Supplements.isTopForm_wedgeValue_snd fun _ y => fs y ++ [⟨κ.1, κ.2.2 y⟩]))

/-- **A kernel which integrates to zero against all fields vanishes almost everywhere.** -/
theorem ae_eq_zero_of_forall_integral_kernelIntegrand (hq : ∀ r, q r + deg r = n)
    (δ δ' : (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ)
    (hhom : IsBlockHomogeneous G (⟨D, δ, δ'⟩ : SeamKernel G k) deg)
    (h : ∀ θ : ∀ r, (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin (q r)]→L[ℝ] ℝ,
      (∀ r, IsSmoothForm (𝓡 n) (θ r)) →
        IsConfigurationIntegrable P.orientation G.seamOrientation
            (kernelIntegrand G (fun y => List.ofFn fun r => seamFactor G (θ r) r y) ⟨D, δ, δ'⟩) ∧
          configurationIntegral P.orientation G.seamOrientation
            (kernelIntegrand G (fun y => List.ofFn fun r => seamFactor G (θ r) r y) ⟨D, δ, δ'⟩) = 0)
    (c : Fin 0 → P.M) (e : Fin k → G.S) :
    ∀ᵐ u ∂(volume.restrict (configurationTarget (n := n) c e)),
      δ (configurationBoundaryPoint e u) = 0 ∧ δ' (configurationBoundaryPoint e u) = 0 := by
  classical
  set T := powerTangent (n := n) e
  set pt : PowerVector n k → Fin k → G.S := fun v r => (extChartAt (𝓡 n) (e r)).symm (v r) with hpt
  set tgt : Set (ConfigurationVector n 0 k) := configurationTarget (n := n) c e with htgt
  set S' : Set (PowerVector n k) := {v : PowerVector n k | Prod.mk 0 v ∈ tgt}
  have hu0 : ∀ u : ConfigurationVector n 0 k, u = (0, u.2) := fun u =>
    Prod.ext (funext fun w => w.elim0) rfl
  have htarget : tgt = {u : ConfigurationVector n 0 k | u.2 ∈ S'} := by
    ext u
    show u ∈ tgt ↔ ((0, u.2) : ConfigurationVector n 0 k) ∈ tgt
    rw [← hu0 u]
  have hS' : MeasurableSet S' :=
    (measurableSet_target (n := n) (c := c) (e := e)).preimage measurable_prodMk_left
  have hS'U : ∀ v ∈ S', ∀ r, v r ∈ (extChartAt (𝓡 n) (e r)).target := fun v hv r => hv.2.1 r
  have hrestr : (volume : Measure (ConfigurationVector n 0 k)).restrict tgt =
        (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))).prod (volume.restrict S') := by
    rw [htarget, show {u : ConfigurationVector n 0 k | u.2 ∈ S'} = Set.univ ×ˢ S' from by
      ext u; simp, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  -- the components
  set comp : ((Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ) →
      (∀ r, Fin (q r) → Fin n) → PowerVector n k → ℝ := fun δ J v =>
    wedgeValue (List.ofFn (fun r => (⟨q r, (coordinateForm (J r)).compContinuousLinearMap
      (ContinuousLinearMap.proj r)⟩ : HomForm (PowerVector n k))) ++
        [⟨D, (δ (pt v)).compContinuousLinearMap (T v)⟩]) (seamBasis n k)
  have hcomp : ∀ J, ∀ᵐ v ∂(volume.restrict S'), comp δ J v = 0 ∧ comp δ' J v = 0 := by
    intro J
    set g : PowerVector n k → ℂ := fun v =>
      (configurationSign P.orientation G.seamOrientation c
        (configurationBulkPoint c ((0, v) : ConfigurationVector n 0 k)) e (pt v) : ℂ) *
          ((comp δ J v : ℂ) + Complex.I * (comp δ' J v : ℂ))
    refine ((ae_eq_zero_of_forall_integral_prod_smul_eq_zero (g := g)
      (μ := volume.restrict S') (fun r => isOpen_extChartAt_target (I := 𝓡 n) (e r))
      fun φ hφ hφc hφU => ?_).and (ae_restrict_mem hS')).mono fun v hv => ?_
    swap
    · have h0 := hv.1 (hS'U v hv.2)
      rcases mul_eq_zero.1 h0 with h1 | h1
      · exact absurd (Complex.ofReal_eq_zero.1 h1) (configurationSign_ne_zero _ _ _ _ _ _)
      · simpa [Complex.ext_iff] using h1
    choose θ hθ hθ0 hθu using fun r =>
      exists_isSmoothForm_chart (e r) (hφ r) (hφc r) (hφU r) (coordinateForm (J r))
    obtain ⟨hint, hzero⟩ := h θ hθ
    set F := kernelIntegrand G (fun y => List.ofFn fun r => seamFactor G (θ r) r y) ⟨D, δ, δ'⟩
    have htop : IsTopForm (n := n) F := isTopForm_kernelIntegrand G _ _
    have hsupp : ∀ x y, ¬IsInCharts (n := n) c e x y → ∀ w, F x y w = 0 := by
      intro x y hxy w
      obtain ⟨r, hr⟩ : ∃ r, y r ∉ (extChartAt (𝓡 n) (e r)).source := by
        by_contra hne
        push Not at hne
        exact hxy ⟨fun w => w.elim0, hne⟩
      have hmem : ∀ tail : List (HomForm (PowerVector n k)),
          (⟨q r, 0⟩ : HomForm (PowerVector n k)) ∈
          List.ofFn (fun s => seamFactor G (θ s) s y) ++ tail := fun tail => by
        refine List.mem_append_left _ (List.mem_ofFn.2 ⟨r, ?_⟩)
        simp only [seamFactor, hθ0 r (y r) hr]
        rfl
      show (_ : ℂ) + Complex.I * (_ : ℂ) = 0
      rw [wedgeValue_eq_zero_of_mem (hmem _), wedgeValue_eq_zero_of_mem (hmem _)]
      simp
    have hcoef : ∀ u ∈ configurationTarget (n := n) c e,
        chartCoefficient P.orientation G.seamOrientation F c e u =
          (∏ r, φ r (u.2 r)) • g u.2 := by
      intro u hu
      have hval : ∀ δ : (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ,
          wedgeValue (List.ofFn (fun r => seamFactor G (θ r) r (pt u.2)) ++ [⟨D, δ (pt u.2)⟩])
            (T u.2 ∘ seamBasis n k) = (∏ r, φ r (u.2 r)) * comp δ J u.2 := fun δ => by
        rw [← wedgeValue_map_comp, List.map_append, List.map_ofFn, List.map_singleton,
          List.ofFn_eq_map, show (List.finRange k).map (((fun a : HomForm (PowerVector n k) =>
            a.comp (T u.2)) ∘ fun r => seamFactor G (θ r) r (pt u.2))) = (List.finRange k).map
              fun r => (⟨q r, φ r (u.2 r) • (coordinateForm (J r)).compContinuousLinearMap
                (ContinuousLinearMap.proj r)⟩ : HomForm (PowerVector n k)) from
            List.map_congr_left fun r _ => ?_, wedgeValue_map_smul, ← List.ofFn_eq_map,
          ← List.ofFn_eq_map, List.prod_ofFn]
        · rfl
        · refine congrArg (Sigma.mk (q r)) (ContinuousAlternatingMap.ext fun w => ?_)
          exact congrArg
            (fun a : EuclideanSpace ℝ (Fin n) [⋀^Fin (q r)]→L[ℝ] ℝ => a fun i => w i r)
            (hθu r (u.2 r) (hu.2.1 r))
      have hframe : (fun a => (configurationFrame c (configurationBulkPoint c u) e (pt u.2) a).2) =
          T u.2 ∘ seamBasis n k := snd_configurationFrame_eq c _ e u.2
      show (_ : ℂ) * ((wedgeValue _ _ : ℂ) + Complex.I * (wedgeValue _ _ : ℂ)) = _
      show (configurationSign P.orientation G.seamOrientation c (configurationBulkPoint c u) e
        (pt u.2) : ℂ) * ((wedgeValue (List.ofFn (fun r => seamFactor G (θ r) r (pt u.2)) ++
          [⟨D, δ (pt u.2)⟩]) (fun a => (configurationFrame c (configurationBulkPoint c u) e
            (pt u.2) a).2) : ℂ) + Complex.I *
          (wedgeValue (List.ofFn (fun r => seamFactor G (θ r) r (pt u.2)) ++
            [⟨D, δ' (pt u.2)⟩]) (fun a => (configurationFrame c (configurationBulkPoint c u) e
              (pt u.2) a).2) : ℂ)) = _
      rw [hframe, hval, hval, Complex.real_smul]
      show _ = _ * ((configurationSign P.orientation G.seamOrientation c
        (configurationBulkPoint c ((0, u.2) : ConfigurationVector n 0 k)) e (pt u.2) : ℂ) * _)
      rw [← hu0 u]
      push_cast
      ring
    obtain ⟨hI, hV⟩ := configurationIntegral_eq_chart htop hint c e hsupp
    rw [hzero, setIntegral_congr_fun measurableSet_target hcoef, ← htgt, htarget,
      setIntegral_snd S' fun v => (∏ r, φ r (v r)) • g v] at hV
    refine ⟨?_, hV.symm⟩
    have hI' : Integrable (fun u : ConfigurationVector n 0 k => (∏ r, φ r (u.2 r)) • g u.2)
        ((volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))).prod
          (volume.restrict S')) := hrestr ▸ hI.congr_fun hcoef measurableSet_target
    have : NeZero (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))) :=
      ⟨fun h0 => by simpa [volume_pi] using congrArg (fun μ => μ Set.univ) h0⟩
    exact hI'.prod_right_ae.exists.choose_spec
  have hall : ∀ᵐ v ∂(volume.restrict S'), δ (pt v) = 0 ∧ δ' (pt v) = 0 := by
    filter_upwards [ae_all_iff.2 hcomp, ae_restrict_mem hS'] with v hv hvS
    have key : ∀ δ : (Fin k → G.S) → PowerVector n k [⋀^Fin D]→L[ℝ] ℝ,
        (∀ (y : Fin k → G.S) (a : Fin k → ℝ) (w : Fin D → PowerVector n k),
          δ y (fun i r => a r • w i r) = (∏ r, a r ^ deg r) * δ y w) →
        (∀ J, comp δ J v = 0) → δ (pt v) = 0 := fun δ hδ hJ => by
      have h0 : (δ (pt v)).compContinuousLinearMap (T v) = 0 :=
        eq_zero_of_forall_wedgeValue_coordinateForm hq (fun a w => by
          refine Eq.trans ?_ (hδ (pt v) a fun i => T v (w i))
          refine congrArg (δ (pt v)) (funext fun i => funext fun r => ?_)
          exact map_smul (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
            tangentCoordChange (𝓡 n) (e r) (pt v r) (pt v r)) (a r) (w i r)) (seamBasis n k) hJ
      refine ContinuousAlternatingMap.ext fun w => ?_
      choose w' hw' using fun i => surjective_powerTangent (hS'U v hvS) (w i)
      have := congrArg (fun a => a w') h0
      simpa [Function.comp_def, T, hw'] using this
    exact ⟨key δ (fun y a w => (hhom y a w).1) fun J => (hv J).1,
      key δ' (fun y a w => (hhom y a w).2) fun J => (hv J).2⟩
  rw [hrestr]
  exact Measure.quasiMeasurePreserving_snd.ae hall

end BoundaryGluing

end BVBFV
