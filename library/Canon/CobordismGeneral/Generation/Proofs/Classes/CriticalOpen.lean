import Canon.CobordismGeneral.Generation.Proofs.Classes.ChartJets
import Canon.CobordismLow.DimensionTwo.Proofs.Small.PointConditions
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Manifold.SmoothAlongFibres

/-!
# Open conditions on critical data, in every dimension

A graph of a family over tangent coordinates, composed with the frames, gives frame charts at all
nearby points with jets continuous in the point, and any other chart agrees with them on what a
condition may see.  So an open condition on critical data is a condition on points.

## Main definitions

* `CobordismGeneral.IsOpenCondition Q`, `IsCriticalIn Q σ p`.
* `CobordismGeneral.frameMap u`, `planeChart sec y u`: a graph over a frame.

## Main results

* `CobordismGeneral.exists_frameCharts`: charts with continuous jets.
* `CobordismGeneral.isOpen_setOf_isCriticalIn`, `isPointProperty_isCriticalIn`,
  `criticalSub_eq_pointSub`.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open CobordismLow.Opens (value)
open scoped ContDiff Topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace CobordismGeneral

open CobordismLow

variable {n : ℕ} {L : Type} [TopologicalSpace L]

/-- A condition on data which is open on jets with symmetric Hessian and reads the cubic term only
on the kernel of the Hessian. -/
structure IsOpenCondition (Q : CriticalData (n + 1) L → Prop) : Prop where
  /-- Among the jets with symmetric Hessian those of data in the condition form an open set. -/
  isOpen : IsOpen {z : SymmetricJet (n + 1) L | Q (ofJet z.1)}
  /-- Only the cubic term on the kernel matters. -/
  isKernelDetermined : IsKernelDetermined Q

section FrameMap

variable {V : Type*} [TopologicalSpace V] [AddCommGroup V] [Module ℝ V] [ContinuousAdd V]
  [ContinuousSMul ℝ V]

/-- The linear map with given values on the coordinate vectors. -/
def frameMap (u : Fin (n + 1) → V) : (Fin (n + 1) → ℝ) →L[ℝ] V :=
  ∑ i, (ContinuousLinearMap.proj i : (Fin (n + 1) → ℝ) →L[ℝ] ℝ).smulRight (u i)

/-- The linear map of a frame, in coordinates. -/
theorem frameMap_apply (u : Fin (n + 1) → V) (ξ : (Fin (n + 1) → ℝ)) :
    frameMap u ξ = ∑ i, ξ i • u i := by
  simp [frameMap]

/-- It is Mathlib's linear combination of the vectors, as a continuous map. -/
theorem coe_frameMap (u : Fin (n + 1) → V) :
    (frameMap u : (Fin (n + 1) → ℝ) →ₗ[ℝ] V) = Fintype.linearCombination ℝ u :=
  LinearMap.ext fun ξ ↦ (frameMap_apply u ξ).trans (Fintype.linearCombination_apply ℝ u ξ).symm

end FrameMap

/-- As many independent vectors as the dimension give a bijection. -/
theorem bijective_frameMap_of_finrank {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] (hV : Module.finrank ℝ V = n + 1) {u : Fin (n + 1) → V}
    (hu : LinearIndependent ℝ u) : Function.Bijective (frameMap u) := by
  have hinj : Function.Injective (frameMap u : (Fin (n + 1) → ℝ) →ₗ[ℝ] V) :=
    (injective_iff_map_eq_zero _).2 fun ξ hξ ↦
      funext (Fintype.linearIndependent_iff.1 hu ξ ((frameMap_apply u ξ).symm.trans hξ))
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by rw [hV, Module.finrank_fin_fun])).1 hinj⟩

/-- Independent vectors of the coordinates give a bijection. -/
theorem bijective_frameMap {M : Fin (n + 1) → Fin (n + 1) → ℝ} (hM : LinearIndependent ℝ M) :
    Function.Bijective (frameMap M) :=
  bijective_frameMap_of_finrank (Module.finrank_fin_fun ℝ) hM

section Chart

variable {S : Set (Ambient (n + 1))} {x : Ambient (n + 1)} {v : Fin (n + 1) → Ambient (n + 1)}
    {c : (Fin (n + 1) → ℝ) → Ambient (n + 1)}

/-- A frame chart is continuous at its centre. -/
theorem IsFrameChart.continuousAt (hc : IsFrameChart S x v c) : ContinuousAt c 0 :=
  (continuousAt_pi.2 fun j ↦ (hc.contDiffAt_fst j).continuousAt).prodMk
    hc.contDiffAt_snd.continuousAt

/-- The differential of a frame chart in finitely many coordinates. -/
theorem IsFrameChart.hasFDerivAt_projLinear (hc : IsFrameChart S x v c) (N : ℕ) :
    HasFDerivAt (fun ξ ↦ projLinear (n + 1) N (c ξ))
      (frameMap fun i ↦ projLinear (n + 1) N (v i)) 0 := by
  have h₁ : HasFDerivAt (fun ξ ↦ (projLinear (n + 1) N (c ξ)).1)
      ((ContinuousLinearMap.fst ℝ _ _).comp (frameMap fun i ↦ projLinear (n + 1) N (v i))) 0 :=
    hasFDerivAt_pi'.2 fun j ↦ ((hc.contDiffAt_fst j).differentiableAt
      (by simp)).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun w ↦ by
        rw [hc.fderiv_fst]
        simp [frameMap_apply, projLinear])
  have h₂ : HasFDerivAt (fun ξ ↦ (projLinear (n + 1) N (c ξ)).2)
      ((ContinuousLinearMap.snd ℝ _ _).comp (frameMap fun i ↦ projLinear (n + 1) N (v i))) 0 :=
    (hc.contDiffAt_snd.differentiableAt (by simp)).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by
        rw [hc.fderiv_snd]
        simp [frameMap_apply, projLinear])
  exact (h₁.prodMk h₂).congr_fderiv (ContinuousLinearMap.ext fun w ↦ rfl)

/-- A frame chart is smooth in finitely many coordinates. -/
theorem IsFrameChart.contDiffAt_projLinear (hc : IsFrameChart S x v c) (N : ℕ) :
    ContDiffAt ℝ ∞ (fun ξ ↦ projLinear (n + 1) N (c ξ)) 0 :=
  (contDiffAt_pi.2 fun j : Fin N ↦ hc.contDiffAt_fst j).prodMk hc.contDiffAt_snd

end Chart

section PlaneChart

variable {N : ℕ} {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] {P : Type*}
  [TopologicalSpace P] {sec : T × P → (Fin N → ℝ) × (Fin (n + 1) → ℝ)} {O : Set (T × P)}

/-- A graph over the plane through a point spanned by two vectors, in the ambient coordinates. -/
def planeChart (sec : T × P → (Fin N → ℝ) × (Fin (n + 1) → ℝ)) (y : T × P) (u : Fin (n + 1) → T)
    (ξ : (Fin (n + 1) → ℝ)) : Ambient (n + 1) :=
  inclLinear (n + 1) N (sec (y.1 + frameMap u ξ, y.2))

omit [TopologicalSpace P] in
/-- The plane through a point has derivative the given linear map. -/
theorem hasFDerivAt_add_frameMap (y : T × P) (u : Fin (n + 1) → T) :
    HasFDerivAt (fun ξ ↦ y.1 + frameMap u ξ) (frameMap u) 0 :=
  (frameMap u).hasFDerivAt.const_add y.1

/-- A graph over a plane is a frame chart for the images of its two vectors. -/
theorem isFrameChart_planeChart (hsec : IsSmoothAlongFibres sec O) (hO : IsOpen O) {y : T × P}
    (hy : y ∈ O) {u : Fin (n + 1) → T} {S : Set (Ambient (n + 1))}
    {v : Fin (n + 1) → Ambient (n + 1)}
    (hS : ∀ e, (e, y.2) ∈ O → inclLinear (n + 1) N (sec (e, y.2)) ∈ S)
    (hv : ∀ i, inclLinear (n + 1) N (fibreDeriv sec y (u i)) = v i) :
    IsFrameChart S (inclLinear (n + 1) N (sec y)) v (planeChart sec y u) := by
  have h₀ : y.1 + frameMap u 0 = y.1 := by simp
  have hd : HasFDerivAt (fun ξ ↦ sec (y.1 + frameMap u ξ, y.2))
      ((fibreDeriv sec y).comp (frameMap u)) 0 :=
    HasFDerivAt.comp (g := fun e ↦ sec (e, y.2)) (0 : Fin (n + 1) → ℝ)
      (h₀.symm ▸ hsec.hasFDerivAt hy) (hasFDerivAt_add_frameMap y u)
  have hc : ContDiffAt ℝ ∞ (fun ξ ↦ sec (y.1 + frameMap u ξ, y.2)) 0 :=
    ContDiffAt.comp (g := fun e ↦ sec (e, y.2)) 0 (h₀.symm ▸ hsec.1 y hy)
      (contDiff_const.add (frameMap u).contDiff).contDiffAt
  have hd' : ∀ (g : (Fin N → ℝ) × (Fin (n + 1) → ℝ) →L[ℝ] ℝ) (w : Fin (n + 1) → ℝ),
      fderiv ℝ (fun ξ ↦ g (sec (y.1 + frameMap u ξ, y.2))) 0 w =
        ∑ i, w i * g (fibreDeriv sec y (u i)) := fun g w ↦ by
    have h := g.hasFDerivAt.comp (0 : Fin (n + 1) → ℝ) hd
    rw [show fderiv ℝ (fun ξ ↦ g (sec (y.1 + frameMap u ξ, y.2))) 0 = _ from h.fderiv]
    simp [frameMap_apply]
  refine
    { apply_zero := by simp [planeChart]
      eventually_mem := ?_
      contDiffAt_fst := fun j ↦ ?_
      contDiffAt_snd := hc.snd
      fderiv_fst := fun j w ↦ ?_
      fderiv_snd := fun w ↦ ?_ }
  · have hcont : ContinuousAt (fun ξ ↦ (y.1 + frameMap u ξ, y.2)) 0 :=
      (hasFDerivAt_add_frameMap y u).continuousAt.prodMk continuousAt_const
    filter_upwards [hcont.eventually (hO.mem_nhds (by simpa using hy))] with ξ hξ
    exact hS _ hξ
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) j).comp
      ((ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin (n + 1) → ℝ)).comp
        (inclLinear (n + 1) N))).contDiff.contDiffAt.comp 0 hc
  · exact (hd' ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ℕ ↦ ℝ) j).comp
      ((ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin (n + 1) → ℝ)).comp (inclLinear (n + 1) N))) w).trans
        (by simp [hv])
  · have h := (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin (n + 1) → ℝ)).hasFDerivAt.comp
      (0 : Fin (n + 1) → ℝ) hd
    rw [show fderiv ℝ (fun ξ ↦ (planeChart sec y u ξ).2) 0 = _ from h.fderiv]
    simp [frameMap_apply, inclLinear, ← hv]

/-- The jets of graphs over planes vary continuously with the plane. -/
theorem continuous_chartJet_planeChart (hsec : IsSmoothAlongFibres sec O) (hO : IsOpen O)
    {Y : Type*} [TopologicalSpace Y] {b : Y → T × P} {u : Y → Fin (n + 1) → T} {lab : Y → L}
    (hb : Continuous b) (hu : Continuous u) (hlab : Continuous lab) (hbO : ∀ q, b q ∈ O) :
    Continuous (fun q ↦ chartJet (planeChart sec (b q) (u q)) (lab q)) ∧
      Continuous fun q ↦ fderiv ℝ (fun ξ ↦ (planeChart sec (b q) (u q) ξ).2 (Fin.last n)) 0 := by
  let A : (Fin (n + 1) → ℝ) × Y → T := fun z ↦ (b z.2).1 + frameMap (u z.2) z.1
  have hA : IsSmoothAlongFibres A univ := by
    have h := IsSmoothAlongFibres.of_contDiff_param
      (g := fun z : (Fin (n + 1) → ℝ) × (T × (Fin (n + 1) → T)) ↦ z.2.1 + ∑ i, z.1 i • z.2.2 i)
      (by fun_prop) (φ := fun q ↦ ((b q).1, u q)) (hb.fst.prodMk hu) univ
    simpa only [A, frameMap_apply] using h
  let U : Set ((Fin (n + 1) → ℝ) × Y) := {z | (A z, (b z.2).2) ∈ O}
  have hU : IsOpen U :=
    hO.preimage ((continuousOn_univ.1 hA.continuousOn).prodMk (hb.snd.comp continuous_snd))
  have h₀ : ∀ q, ((0 : Fin (n + 1) → ℝ), q) ∈ U := fun q ↦ by simpa [U, A] using hbO q
  have hΨ : IsSmoothAlongFibres (fun z ↦ sec (A z, (b z.2).2)) U :=
    (hsec.pullback hb.snd).comp (hA.mono (subset_univ _)) hU
      (hO.preimage (continuous_fst.prodMk (hb.snd.comp continuous_snd))) fun _ hz ↦ hz
  have hG : ∀ i, IsSmoothAlongFibres (fun z ↦ (sec (A z, (b z.2).2)).2 i) U := fun i ↦
    hΨ.comp_left ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))
  have h₁ := (hG (Fin.last n)).fibreDeriv hU
  have ht : IsSmoothAlongFibres (fun z ↦ (sec (A z, (b z.2).2)).2) U :=
    hΨ.comp_left (ContinuousLinearMap.snd ℝ _ _)
  have h₂ := h₁.fibreDeriv hU
  have h₃ := h₂.fibreDeriv hU
  have e : Continuous fun q : Y ↦ ((0 : Fin (n + 1) → ℝ), q) := Continuous.prodMk_right _
  exact ⟨(h₂.continuousOn.comp_continuous e h₀).prodMk
    ((h₃.continuousOn.comp_continuous e h₀).prodMk
      (((ht.fibreDeriv hU).continuousOn.comp_continuous e h₀).prodMk hlab)),
    h₁.continuousOn.comp_continuous e h₀⟩

omit [TopologicalSpace L] in
/-- A chart whose times are those of a graph along a submersion has a critical point only if the
graph over the plane of its differential has, and then the same data up to cubic terms off the
kernel. -/
theorem mem_of_planeChart (hsec : IsSmoothAlongFibres sec O) {y : T × P} (hy : y ∈ O)
    {u : Fin (n + 1) → T} (hu : Function.Surjective (frameMap u))
    {c : (Fin (n + 1) → ℝ) → Ambient (n + 1)}
    (hc : ContDiffAt ℝ ∞ (fun ξ ↦ (c ξ).2) 0) {ψ : (Fin (n + 1) → ℝ) → T} (hψ : ContDiffAt ℝ ∞ ψ 0)
    (hψ₀ : ψ 0 = y.1) (hd : HasFDerivAt ψ (frameMap u) 0)
    (he : ∀ᶠ ξ in 𝓝 0, (c ξ).2 = (sec (ψ ξ, y.2)).2)
    (hcrit : fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0) {Q : CriticalData (n + 1) L → Prop}
    (hQ : IsKernelDetermined Q) (a : L) :
    fderiv ℝ (fun ξ ↦ (planeChart sec y u ξ).2 (Fin.last n)) 0 = 0 ∧
      (Q (criticalData (planeChart sec y u) a) → Q (criticalData c a)) := by
  have h₀ : y.1 + frameMap u 0 = y.1 := by simp
  have hp := hasFDerivAt_add_frameMap y u
  have ht : ∀ i, ContDiffAt ℝ ∞ (fun e ↦ (sec (e, y.2)).2 i) y.1 := fun i ↦
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin (n + 1) → ℝ))).contDiff.contDiffAt.comp _
          (hsec.1 y hy)
  have hslope : fderiv ℝ (fun ξ ↦ (c ξ).2) 0 =
      fderiv ℝ (fun ξ ↦ (planeChart sec y u ξ).2) 0 := by
    have hg := ((contDiffAt_pi.2 ht).differentiableAt (by simp)).hasFDerivAt
    rw [Filter.EventuallyEq.fderiv_eq (he :
      (fun ξ ↦ (c ξ).2) =ᶠ[𝓝 0] (fun e ↦ (sec (e, y.2)).2) ∘ ψ)]
    have hcomp : ∀ {φ : (Fin (n + 1) → ℝ) → T}, HasFDerivAt φ (frameMap u) 0 → φ 0 = y.1 →
        fderiv ℝ ((fun e ↦ (sec (e, y.2)).2) ∘ φ) 0 =
          (fderiv ℝ (fun e ↦ (sec (e, y.2)).2) y.1).comp (frameMap u) := fun {φ} hφ e₀ ↦
      (HasFDerivAt.comp (0 : Fin (n + 1) → ℝ) (by rw [e₀]; exact hg) hφ).fderiv
    exact (hcomp hd hψ₀).trans (hcomp hp h₀).symm
  have hplane : ContDiffAt ℝ ∞ (fun ξ ↦ y.1 + frameMap u ξ) 0 :=
    (contDiff_const.add (frameMap u).contDiff).contDiffAt
  have h3 : (3 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have hchart : ContDiffAt ℝ ∞ (fun ξ ↦ (planeChart sec y u ξ).2) 0 :=
    contDiffAt_pi.2 fun i ↦ ContDiffAt.comp (g := fun e ↦ (sec (e, y.2)).2 i) 0
      (h₀.symm ▸ ht i) hplane
  exact mem_of_comp_eq (t := fun e ↦ (sec (e, y.2)).2 (Fin.last n)) hchart hc
    (h₀.symm ▸ (ht (Fin.last n)).of_le h3) (hplane.of_le h3) (hψ.of_le h3) (hψ₀.trans h₀.symm)
    (hd.fderiv.trans hp.fderiv.symm) (by rwa [hp.fderiv]) (Eventually.of_forall fun _ ↦ rfl)
    (he.mono fun ξ hξ ↦ congrFun hξ (Fin.last n)) hslope hQ hcrit

end PlaneChart

/-- A vertical tangent vector at a point of a graph is the derivative of the graph in the
direction of its projection. -/
theorem inclLinear_fibreDeriv_project {l N : ℕ} {M : Set (Point (n + 1) l)}
    (hN : ∀ p ∈ M, ∀ j, N ≤ j → p.1.1 j = 0)
    {T : Submodule ℝ ((Fin N → ℝ) × (Fin (n + 1) → ℝ))}
    (π : (Fin N → ℝ) × (Fin (n + 1) → ℝ) →L[ℝ] T) (hπ : ∀ x : T, π x = x)
    {O : Set (T × TopologicalSimplex l)} (hO : IsOpen O)
    {W : Set (((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × TopologicalSimplex l)} (hW : IsOpen W)
    {sec : T × TopologicalSimplex l → (Fin N → ℝ) × (Fin (n + 1) → ℝ)}
    (hsec : IsSmoothAlongFibres sec O)
    (hval : ∀ x ∈ O, (sec x, x.2) ∈ inclPoint N ⁻¹' M ∧ π (sec x) = x.1)
    (huniq : ∀ q ∈ W, q ∈ inclPoint N ⁻¹' M → (π q.1, q.2) ∈ O ∧ sec (π q.1, q.2) = q.1)
    {q : ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × TopologicalSimplex l} (hqW : q ∈ W)
    (hq : q ∈ inclPoint N ⁻¹' M) {e : Ambient (n + 1)}
    (he : e ∈ verticalTangent M (inclPoint N q)) :
    inclLinear (n + 1) N (fibreDeriv sec (π q.1, q.2) (π (projLinear (n + 1) N e))) = e := by
  rw [verticalTangent_inclPoint hN,
    span_tangentConeAt_of_graph π hπ hO hW hsec hval huniq hqW hq] at he
  obtain ⟨w, ⟨y, rfl⟩, rfl⟩ := he
  simp only [ContinuousLinearMap.coe_coe, projLinear_inclLinear]
  rw [hsec.fibreDeriv_section hO π (ι := ContinuousLinearMap.id ℝ T)
    (fun z hz ↦ (hval z hz).2) (huniq q hqW hq).1 y]
  rfl

variable {m : ℕ} {k : Fin (n + 1) → ℕ} {a : SimplexCategory}

/-- Near each point of a labelled family there are frame charts at all points, with jets
continuous in the point, which have a critical point when any frame chart there has, and then the
same data up to cubic terms off the kernel. -/
theorem exists_frameCharts (σ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a)
    (p : σ.family.total) :
    ∃ (X : Set σ.family.total) (c : ↥X → (Fin (n + 1) → ℝ) → Ambient (n + 1)), IsOpen X ∧ p ∈ X ∧
      (∀ q : ↥X, IsFrameChart (fibre σ.family.total q.1.1.2) q.1.1.1 (value σ q.1).1 (c q)) ∧
      Continuous (fun q : ↥X ↦ chartJet (c q) (value σ q.1).2) ∧
      Continuous (fun q : ↥X ↦ fderiv ℝ (fun ξ ↦ (c q ξ).2 (Fin.last n)) 0) ∧
      ∀ (q : ↥X) (c' : (Fin (n + 1) → ℝ) → Ambient (n + 1)),
        IsFrameChart (fibre σ.family.total q.1.1.2) q.1.1.1 (value σ q.1).1 c' →
        fderiv ℝ (fun ξ ↦ (c' ξ).2 (Fin.last n)) 0 = 0 → ∀ {Q : CriticalData (n + 1) L → Prop},
          IsKernelDetermined Q → fderiv ℝ (fun ξ ↦ (c q ξ).2 (Fin.last n)) 0 = 0 ∧
            (Q (criticalData (c q) (value σ q.1).2) → Q (criticalData c' (value σ q.1).2)) := by
  classical
  have hM : IsBordismFamily σ.family.intervals σ.family.total :=
    σ.family.isBordismFamily_total
  obtain ⟨N, hN, hfam⟩ := hM.exists_chart
  let pr : σ.family.total → ((Fin N → ℝ) × (Fin (n + 1) → ℝ)) × TopologicalSimplex a.len :=
    fun q ↦ (projLinear (n + 1) N q.1.1, q.1.2)
  have hpr : Continuous pr :=
    ((projLinear (n + 1) N).continuous.comp continuous_subtype_val.fst).prodMk
        continuous_subtype_val.snd
  have hincl : ∀ q, inclPoint N (pr q) = q.1 := fun q ↦ inclPoint_projLinear (hN q.1 q.2)
  have hprS : ∀ q, pr q ∈ inclPoint N ⁻¹' σ.family.total := fun q ↦ by
    rw [mem_preimage, hincl]
    exact q.2
  let T := Submodule.span ℝ
    (tangentConeAt ℝ {e | (e, (pr p).2) ∈ inclPoint N ⁻¹' σ.family.total} (pr p).1)
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T.subtype T.ker_subtype
  let π : (Fin N → ℝ) × (Fin (n + 1) → ℝ) →L[ℝ] T := π₀.toContinuousLinearMap
  have hπ : ∀ y : T, π y = y := fun y ↦ DFunLike.congr_fun hπ₀ y
  obtain ⟨O, W, sec, hO, hW, hpW, hsec, hval, huniq⟩ :=
    hfam.exists_graph (p := pr p) (hprS p) rfl π hπ
  -- the frame read on the graph
  let u : σ.family.total → Fin (n + 1) → T := fun q i ↦ π (projLinear (n + 1) N ((value σ q).1 i))
  have hu : Continuous u := continuous_pi fun i ↦ π.continuous.comp
    ((projLinear (n + 1) N).continuous.comp ((continuous_apply i).comp (continuous_fst.comp
      (σ.str : TangentField (labelType (n + 1) L) σ.family.total).continuous_value)))
  let b : σ.family.total → T × TopologicalSimplex a.len := fun q ↦ (π (pr q).1, (pr q).2)
  have hb : Continuous b := (π.continuous.comp hpr.fst).prodMk hpr.snd
  have hX : ∀ q : ↥(pr ⁻¹' W), b q.1 ∈ O ∧ sec (b q.1) = (pr q.1).1 := fun q ↦
    huniq _ q.2 (hprS q.1)
  have hframe : ∀ (q : ↥(pr ⁻¹' W)) i,
      inclLinear (n + 1) N (fibreDeriv sec (b q.1) (u q.1 i)) = (value σ q.1).1 i := fun q i ↦
    inclLinear_fibreDeriv_project hN π hπ hO hW hsec hval huniq q.2 (hprS q.1) <| by
      rw [hincl]
      exact ((σ.str : TangentField (labelType (n + 1) L) σ.family.total).isAdmissible q.1).2 i
  refine ⟨pr ⁻¹' W, fun q ↦ planeChart sec (b q.1) (u q.1), hW.preimage hpr, hpW,
    fun q ↦ ?_, ?_, ?_, fun q c' hc' hcrit Q hQ ↦ ?_⟩
  · have h := isFrameChart_planeChart (S := fibre σ.family.total q.1.1.2) hsec hO (hX q).1
      (fun e he ↦ ?_) (hframe q)
    · rwa [(hX q).2, show inclLinear (n + 1) N (pr q.1).1 = q.1.1.1 from
        congrArg Prod.fst ((inclPoint_eq (pr q.1)).symm.trans (hincl q.1))] at h
    · change (inclLinear (n + 1) N (sec (e, q.1.1.2)), q.1.1.2) ∈ σ.family.total
      rw [← inclPoint_eq (sec (e, q.1.1.2), q.1.1.2)]
      exact (hval _ he).1
  · exact (continuous_chartJet_planeChart hsec hO (hb.comp continuous_subtype_val)
      (hu.comp continuous_subtype_val) (continuous_snd.comp
        ((σ.str : TangentField (labelType (n + 1) L) σ.family.total).continuous_value.comp
          continuous_subtype_val)) fun q ↦ (hX q).1).1
  · exact (continuous_chartJet_planeChart hsec hO (hb.comp continuous_subtype_val)
      (hu.comp continuous_subtype_val) (lab := fun _ ↦ 0) continuous_const fun q ↦ (hX q).1).2
  -- another chart at the same point
  · have hu' : LinearIndependent ℝ (u q.1) :=
      LinearIndependent.of_comp
        ((inclLinear (n + 1) N).comp (fibreDeriv sec (b q.1))).toLinearMap <| by
        simpa [Function.comp_def, hframe q] using
          ((σ.str : TangentField (labelType (n + 1) L) σ.family.total).isAdmissible q.1).1
    have hsurj := (bijective_frameMap_of_finrank (hfam.finrank_span_tangentConeAt (hprS p)) hu').2
    refine mem_of_planeChart hsec (hX q).1 hsurj hc'.contDiffAt_snd
      (ψ := fun ξ ↦ π (projLinear (n + 1) N (c' ξ)))
      (π.contDiff.contDiffAt.comp 0 (hc'.contDiffAt_projLinear N))
      (congrArg (fun e ↦ π (projLinear (n + 1) N e)) hc'.apply_zero)
      ((π.hasFDerivAt.comp (0 : Fin (n + 1) → ℝ) (hc'.hasFDerivAt_projLinear N)).congr_fderiv
        (ContinuousLinearMap.ext fun ξ ↦ by simp [frameMap_apply, u])) ?_ hcrit hQ _
    have hp' : Tendsto (fun ξ ↦ (projLinear (n + 1) N (c' ξ), (pr q.1).2)) (𝓝 0) (𝓝 (pr q.1)) := by
      have h := ((projLinear (n + 1) N).continuous.continuousAt.comp hc'.continuousAt).prodMk
        (continuousAt_const (y := (pr q.1).2))
      simp only [ContinuousAt, Function.comp_def, hc'.apply_zero] at h
      exact h
    filter_upwards [hc'.eventually_mem, hp'.eventually (hW.mem_nhds q.2)] with ξ hξ hξW
    have hmem : inclPoint N (projLinear (n + 1) N (c' ξ), (pr q.1).2) = (c' ξ, q.1.1.2) :=
      inclPoint_projLinear (p := ((c' ξ, q.1.1.2) : Point (n + 1) a.len)) (hN _ hξ)
    have h := (huniq _ hξW (show inclPoint N _ ∈ σ.family.total by rw [hmem]; exact hξ)).2
    exact (congrArg Prod.snd h).symm

/-- At a point of a labelled family every critical point in a frame chart has data in `Q`. -/
def IsCriticalIn (Q : CriticalData (n + 1) L → Prop) : Tower.PointProperty (labelType (n + 1) L) :=
  fun {_ _ _} σ p ↦ ∀ c, IsFrameChart (fibre σ.family.total p.1.2) p.1.1 (value σ p).1 c →
    fderiv ℝ (fun ξ ↦ (c ξ).2 (Fin.last n)) 0 = 0 → Q (criticalData c (value σ p).2)

variable {Q : CriticalData (n + 1) L → Prop}

/-- A condition varying with the point, open in point and jet and reading the cubic term only on
the kernel, holds at the critical charts of an open set of points. -/
theorem isOpen_setOf_isCriticalIn
    {σ : StructuredFamily (fieldStructure (labelType (n + 1) L)) m k a}
    {P : σ.family.total → CriticalData (n + 1) L → Prop}
    (hP : IsOpen {z : σ.family.total × SymmetricJet (n + 1) L | P z.1 (ofJet z.2.1)})
    (hker : ∀ p, IsKernelDetermined (P p)) : IsOpen {p | IsCriticalIn (P p) σ p} := by
  refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
  obtain ⟨X, c, hX, hpX, hchart, hjet, hd, hind⟩ := exists_frameCharts σ p
  have key : ∀ᶠ q : ↥X in 𝓝 ⟨p, hpX⟩, IsCriticalIn (P q.1) σ q.1 := by
    by_cases h₀ : fderiv ℝ (fun ξ ↦ (c ⟨p, hpX⟩ ξ).2 (Fin.last n)) 0 = 0
    · have hPp := hp _ (hchart ⟨p, hpX⟩) h₀
      rw [criticalData_eq_ofJet (hchart ⟨p, hpX⟩).contDiffAt_snd] at hPp
      filter_upwards [(hP.preimage (continuous_subtype_val.prodMk (hjet.subtype_mk fun q ↦
          chartJet_symm (hchart q).contDiffAt_snd _))).mem_nhds
        (show (⟨p, hpX⟩ : ↥X) ∈ _ from hPp)] with q hq c' hc' hcrit
      refine (hind q c' hc' hcrit (hker q.1)).2 ?_
      rw [criticalData_eq_ofJet (hchart q).contDiffAt_snd]
      exact hq
    · filter_upwards [hd.continuousAt.eventually_ne h₀] with q hq c' hc' hcrit
      exact absurd (hind q c' hc' hcrit (hker q.1)).1 hq
  exact (nhds_subtype_eq_comap (h := hpX) ▸ key : ∀ᶠ q : ↥X in comap Subtype.val (𝓝 p), _)
    |> fun h ↦ by
      rw [eventually_comap] at h
      filter_upwards [h, hX.mem_nhds hpX] with q hq hqX
      exact hq ⟨q, hqX⟩ rfl

/-- **Critical data are open.** An open condition on critical data is a point property. -/
theorem isPointProperty_isCriticalIn (hQ : IsOpenCondition Q) :
    Tower.IsPointProperty (IsCriticalIn Q) where
  congr {m m' k k' a b σ τ p q} h := by
    have hv : value τ q = value σ p := by
      obtain ⟨⟨e, s⟩, hp⟩ := p
      obtain ⟨⟨e', s'⟩, hq⟩ := q
      obtain rfl : e' = e := h.fst_eq
      exact h.value_eq e' hq hp
    have hcomp : ∀ {v c}, IsFrameChart (fibre τ.family.total q.1.2) q.1.1 v c ↔
        IsFrameChart (fibre σ.family.total p.1.2) p.1.1 v c := fun {v c} ↦ by
      constructor <;> intro hc
      · refine { hc with apply_zero := hc.apply_zero.trans h.fst_eq, eventually_mem := ?_ }
        filter_upwards [hc.eventually_mem,
          (hc.apply_zero ▸ hc.continuousAt.tendsto).eventually h.mem_iff] with ξ hξ hiff
        exact hiff.1 hξ
      · refine { hc with apply_zero := hc.apply_zero.trans h.fst_eq.symm, eventually_mem := ?_ }
        filter_upwards [hc.eventually_mem,
          ((hc.apply_zero.trans h.fst_eq.symm) ▸ hc.continuousAt.tendsto).eventually h.mem_iff]
          with ξ hξ hiff
        exact hiff.2 hξ
    simp only [IsCriticalIn, hv, hcomp]
  isOpen σ :=
    isOpen_setOf_isCriticalIn (hQ.isOpen.preimage continuous_snd) fun _ ↦ hQ.isKernelDetermined

/-- The classes of open conditions on critical data are cut out by point properties. -/
theorem criticalSub_eq_pointSub (hQ : IsOpenCondition Q) :
    criticalSub Q = Tower.pointSub (isPointProperty_isCriticalIn hQ) :=
  rfl

end CobordismGeneral
