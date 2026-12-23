/-
The faces at the boundary of the product of two forms and a kernel.
-/
import Canon.Lemmas.FieldTheory.BVBFV.GaugeLagrangian.KernelPairing
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.CollapseLimit

/-!
# The faces at the boundary

Where one of two points or both of them tend to a point of the boundary, the product of a form that
vanishes on `∂₂M` at the first, a kernel with the boundary conditions of a propagator, and a form
that vanishes on `∂₁M` at the second tends to zero.  So the faces at the boundary do not contribute
to Stokes' theorem.

## Main results

* `BVBFV.exists_tendsto_innerPair`: a form on the two-point space has a limit where both points tend
  to one point of the boundary.
* `BVBFV.stratumFace_kernelFactors_boundary`: **the faces at the boundary are zero.**

This file contains lemmas and auxiliary definitions only.
-/

open Function Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV

/-- Products of three forms that tend to forms tend to the product of these. -/
theorem tendsto_wedgeValue_three {α X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter α} {p q r : ℕ} {a : α → X [⋀^Fin p]→L[ℝ] ℝ} {b : α → X [⋀^Fin q]→L[ℝ] ℝ}
    {c : α → X [⋀^Fin r]→L[ℝ] ℝ} {a₀ : X [⋀^Fin p]→L[ℝ] ℝ} {b₀ : X [⋀^Fin q]→L[ℝ] ℝ}
    {c₀ : X [⋀^Fin r]→L[ℝ] ℝ} (ha : Tendsto a l (𝓝 a₀)) (hb : Tendsto b l (𝓝 b₀))
    (hc : Tendsto c l (𝓝 c₀)) {N : ℕ} (w : Fin N → X) :
    Tendsto (fun t => wedgeValue ([⟨p, a t⟩, ⟨q, b t⟩, ⟨r, c t⟩] : List (HomForm X)) w) l
      (𝓝 (wedgeValue ([⟨p, a₀⟩, ⟨q, b₀⟩, ⟨r, c₀⟩] : List (HomForm X)) w)) := by
  refine tendsto_wedgeValue_map (J := Fin 3) [0, 1, 2]
    (f := fun t => ![⟨p, a t⟩, ⟨q, b t⟩, ⟨r, c t⟩]) (H := ![⟨p, a₀⟩, ⟨q, b₀⟩, ⟨r, c₀⟩]) ?_ w
  intro j _
  fin_cases j
  · exact tendstoFactor_mk ha
  · exact tendstoFactor_mk hb
  · exact tendstoFactor_mk hc

section Cluster

variable {n k m : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {k' o m' mOut : ℕ}
  (σ : Fin (k' + 1) ⊕ Fin o ≃ Fin k) (π : Fin m' ⊕ Fin mOut ≃ Fin m) (x' : Fin o → P.M)
  (y' : Fin (mOut + 1) → P.N) {u : ConfigurationVector n k' m'}

/-- The tangent vectors of a face, given by those of its point and of the relative positions. -/
abbrev boundaryFaceProjection (n k' o m' mOut : ℕ) :
    (ConfigurationVector n o (mOut + 1) × ConfigurationVector n k' m') →L[ℝ] FaceSpace n k' m' :=
  ((boundaryProjection n 0).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    (ContinuousLinearMap.snd ℝ _ _)

/-- The velocity of a point of a cluster. -/
theorem bulkProjection_inl_comp_boundaryClusterDeriv (y : P.N) (t : ℝ)
    (u : ConfigurationVector n k' m') (i : Fin (k' + 1)) :
    (bulkProjection n (σ (Sum.inl i))).comp (boundaryClusterDeriv G σ π y t u) =
      (show FaceSpace n k' m' →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv 𝓘(ℝ, FaceSpace n k' m') (𝓡∂ (n + 1)) (fun z => (collapsePoints G y t z).1 i)
          (0, u)).comp (boundaryFaceProjection n k' o m' mOut) := by
  refine ContinuousLinearMap.ext fun z => ?_
  rw [show (bulkProjection n (σ (Sum.inl i))).comp (boundaryClusterDeriv G σ π y t u) z =
    (collapseDeriv G y t (0, u) (z.1.2 0, z.2)).1 i by simp [boundaryClusterDeriv]]
  rfl

/-- A point of a cluster in the positions of the cluster. -/
theorem boundaryClusterPoints_inl (t : ℝ) (u : ConfigurationVector n k' m') (i : Fin (k' + 1)) :
    (boundaryClusterPoints G σ π x' y' t u).1 (σ (Sum.inl i)) =
      (collapsePoints G (y' 0) t (0, u)).1 i := by
  simp [boundaryClusterPoints]

/-- A point outside a cluster stays. -/
theorem tendstoWithDeriv_outer (j : Fin o) :
    TendstoWithDeriv (𝓡∂ (n + 1)) (𝓝[>] (0 : ℝ))
      (fun t => (boundaryClusterPoints G σ π x' y' t u).1 (σ (Sum.inr j)))
      (fun t => (bulkProjection n (σ (Sum.inr j))).comp (boundaryClusterDeriv G σ π (y' 0) t u))
      (x' j) ((bulkProjection n j).comp (ContinuousLinearMap.fst ℝ _ _)) := by
  refine (tendstoWithDeriv_const _ _).congr (.of_forall fun t => ?_) (.of_forall fun t => ?_)
  · simp [boundaryClusterPoints]
  · refine ContinuousLinearMap.ext fun z => ?_
    simp [boundaryClusterDeriv]

/-- A point of a cluster tends to the point of collapse moving along the boundary. -/
theorem tendstoWithDeriv_inner (hincl : G.incl = P.incl) (hu : ∀ v, 0 < u.1 v 0)
    (i : Fin (k' + 1)) :
    TendstoWithDeriv (𝓡∂ (n + 1)) (𝓝[>] (0 : ℝ))
      (fun t => (boundaryClusterPoints G σ π x' y' t u).1 (σ (Sum.inl i)))
      (fun t => (bulkProjection n (σ (Sum.inl i))).comp (boundaryClusterDeriv G σ π (y' 0) t u))
      (P.incl (y' 0)) ((inclDeriv P (y' 0)).comp
        ((boundaryProjection n 0).comp (ContinuousLinearMap.fst ℝ _ _))) := by
  refine ((tendstoWithDeriv_collapse (y := y' 0) hincl hu (Sum.inl i)).comp
    (boundaryFaceProjection n k' o m' mOut)).congr (.of_forall fun t => ?_) (.of_forall fun t => ?_)
  · exact (boundaryClusterPoints_inl σ π x' y' t u i).symm
  · exact (bulkProjection_inl_comp_boundaryClusterDeriv σ π (y' 0) t u i).symm

/-- A form on the two-point space at two points of a cluster has a limit. -/
theorem exists_tendsto_innerPair (hincl : G.incl = P.incl) {d : ℕ} {η : P.PairForm d}
    (hη : IsSmoothOnTwoPoints P η) (hu : u ∈ relativeDomain (n := n) (k' := k') m')
    {i i' : Fin (k' + 1)} (hi : i ≠ i') :
    ∃ α : (ConfigurationVector n o (mOut + 1) × ConfigurationVector n k' m') [⋀^Fin d]→L[ℝ] ℝ,
      Tendsto (fun t => (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
          [⋀^Fin d]→L[ℝ] ℝ from η ((boundaryClusterPoints G σ π x' y' t u).1 (σ (Sum.inl i)),
            (boundaryClusterPoints G σ π x' y' t u).1 (σ (Sum.inl i')))).compContinuousLinearMap
        (((bulkProjection n (σ (Sum.inl i))).comp (boundaryClusterDeriv G σ π (y' 0) t u)).prod
          ((bulkProjection n (σ (Sum.inl i'))).comp (boundaryClusterDeriv G σ π (y' 0) t u))))
        (𝓝[>] 0) (𝓝 α) := by
  let Γ : FaceGraph k' m' P :=
    { coeffDeg := fun _ => 0
      coeff := fun _ => 0
      smooth_coeff := fun _ => Manifold.isSmoothForm_zero
      fieldDeg := fun _ => 0
      field := fun _ => 0
      smooth_field := fun _ => Manifold.isSmoothForm_zero
      edgeCount := 1
      ends := fun _ => (Sum.inl i, Sum.inl i')
      edge_ne := fun _ h => hi (Sum.inl_injective h)
      edge_bulk := fun _ _ _ h => Sum.inl_ne_inr (congrArg Prod.fst h)
      edgeDeg := fun _ => d
      eta := fun _ => η
      smooth_eta := fun _ => hη }
  obtain ⟨F, hF⟩ := hη.2 (P.incl (y' 0))
  obtain ⟨a₀, ha₀⟩ := exists_tendsto_actualForm (y := y' 0) hincl hu.1 Γ (F := fun _ => F)
    (fun _ => hF) (fun _ h => hi (hu.2.1 h)) (Sum.inr (Sum.inr 0))
  refine ⟨_, (tendsto_compContinuousLinearMap ha₀ (tendsto_const_nhds
    (x := boundaryFaceProjection n k' o m' mOut))).congr fun t => ?_⟩
  rw [bulkProjection_inl_comp_boundaryClusterDeriv, bulkProjection_inl_comp_boundaryClusterDeriv,
    boundaryClusterPoints_inl, boundaryClusterPoints_inl]
  rfl

end Cluster

section Boundary

variable {n : ℕ} {P : PolarisedManifold n} {η : P.PairForm n} {p q : ℕ}
  {b : P.PointForm q} {a : P.PointForm p}
  {k' o m' mOut : ℕ} (σ : Fin (k' + 1) ⊕ Fin o ≃ Fin 2) (π : Fin m' ⊕ Fin mOut ≃ Fin 0)
  {x' : Fin o → P.M} (y' : Fin (mOut + 1) → P.N) {u : ConfigurationVector n k' m'}
  (hη : IsSmoothOnTwoPoints P η)
  (hηA : ∀ z ∈ P.aPart, ∀ y : P.M, P.incl z ≠ y → ∀ (u : Fin n → TangentSpace (𝓡 n) z)
    (w : Fin n → TangentSpace (𝓡∂ (n + 1)) y),
    η (P.incl z, y) (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i)) = 0)
  (hηB : ∀ z ∈ P.bPart, ∀ x : P.M, x ≠ P.incl z → ∀ (u : Fin n → TangentSpace (𝓡 n) z)
    (w : Fin n → TangentSpace (𝓡∂ (n + 1)) x),
    η (x, P.incl z) (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i))) = 0)
include hη hηA hηB

/-- The limit of the product at a cluster at the boundary is zero. -/
theorem tendsto_kernelFactors_boundary
    (hb : b ∈ Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q)
    (ha : a ∈ Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p)
    (hx : ∀ v, (𝓡∂ (n + 1)).IsInteriorPoint (x' v))
    (hu : u ∈ relativeDomain (n := n) (k' := k') m') {N : ℕ}
    (w : Fin N → ConfigurationVector n o (mOut + 1) × ConfigurationVector n k' m') :
    Tendsto (fun t => wedgeValue (valueList (kernelData P η) (kernelFactors P b a)
        (boundaryClusterPoints (kernelData P η) σ π x' y' t u).1
        (boundaryClusterPoints (kernelData P η) σ π x' y' t u).2)
      (boundaryClusterDeriv (kernelData P η) σ π (y' 0) t u ∘ w)) (𝓝[>] 0) (𝓝 0) := by
  set G := kernelData P η
  let X := ConfigurationVector n o (mOut + 1) × ConfigurationVector n k' m'
  let pt : Fin 2 → ℝ → P.M := fun v t => (boundaryClusterPoints G σ π x' y' t u).1 v
  let A : Fin 2 → ℝ → X →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := fun v t =>
    (bulkProjection n v).comp (boundaryClusterDeriv G σ π (y' 0) t u)
  -- it is enough that the factors converge, one of them to zero
  have key : ∀ {β : X [⋀^Fin q]→L[ℝ] ℝ} {γ : X [⋀^Fin n]→L[ℝ] ℝ} {α : X [⋀^Fin p]→L[ℝ] ℝ},
      Tendsto (fun t => (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ from
        b (pt 0 t)).compContinuousLinearMap (A 0 t)) (𝓝[>] 0) (𝓝 β) →
      Tendsto (fun t => (show (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)))
        [⋀^Fin n]→L[ℝ] ℝ from η (pt 0 t, pt 1 t)).compContinuousLinearMap ((A 0 t).prod (A 1 t)))
          (𝓝[>] 0) (𝓝 γ) →
      Tendsto (fun t => (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin p]→L[ℝ] ℝ from
        a (pt 1 t)).compContinuousLinearMap (A 1 t)) (𝓝[>] 0) (𝓝 α) →
      β = 0 ∨ γ = 0 ∨ α = 0 →
      Tendsto (fun t => wedgeValue (valueList G (kernelFactors P b a)
        (boundaryClusterPoints G σ π x' y' t u).1 (boundaryClusterPoints G σ π x' y' t u).2)
          (boundaryClusterDeriv G σ π (y' 0) t u ∘ w)) (𝓝[>] 0) (𝓝 0) := by
    intro β γ α hβ hγ hα h0
    have h := tendsto_wedgeValue_three hβ hγ hα w
    rw [show wedgeValue ([⟨q, β⟩, ⟨n, γ⟩, ⟨p, α⟩] : List (HomForm X)) w = 0 from ?_] at h
    · refine h.congr fun t => ?_
      rw [← wedgeValue_map_comp]
      rfl
    · rcases h0 with rfl | rfl | rfl
      · exact wedgeValue_eq_zero_of_mem (q := q) (by simp) w
      · exact wedgeValue_eq_zero_of_mem (q := n) (by simp) w
      · exact wedgeValue_eq_zero_of_mem (q := p) (by simp) w
  set y := y' 0
  have hin := fun i => tendstoWithDeriv_inner (G := G) σ π x' y' rfl hu.1 i
  have hout := fun j => tendstoWithDeriv_outer (G := G) σ π x' y' (u := u) j
  have hne : ∀ v, x' v ≠ P.incl y := fun v h =>
    ((𝓡∂ (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).mp (hx v)
      (h ▸ isBoundaryPoint_incl P y)
  let D : X →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (boundaryProjection n (0 : Fin (mOut + 1))).comp (ContinuousLinearMap.fst ℝ _ _)
  have hform : ∀ {r : ℕ} {f : P.PointForm r}, Manifold.IsSmoothForm (𝓡∂ (n + 1)) f → ∀ c,
      ContinuousWithinAt (Manifold.formInChartB (𝓡∂ (n + 1)) c f) (range (𝓡∂ (n + 1)))
        (extChartAt (𝓡∂ (n + 1)) c c) := fun hf c =>
    (Manifold.IsSmoothForm.contDiffWithinAt hf c).continuousWithinAt
  have hzero : ∀ {r : ℕ} {f : P.PointForm r} {s : Set P.N},
      f ∈ Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s r → y ∈ s →
      (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin r]→L[ℝ] ℝ from
        f (P.incl y)).compContinuousLinearMap ((inclDeriv P y).comp D) = 0 := fun hf hy => by
    ext v
    exact DFunLike.congr_fun (hf.2 y hy) fun i => D (v i)
  obtain ⟨s, hs⟩ := σ.surjective 0
  obtain ⟨s', hs'⟩ := σ.surjective 1
  rcases s with i | i <;> rcases s' with i' | i'
  · have hi : i ≠ i' := fun h => by simp [h, hs'] at hs
    have h0 := hin i
    have h1 := hin i'
    obtain ⟨γ, hγ⟩ := exists_tendsto_innerPair (G := G) σ π x' y' rfl hη hu hi
    rw [hs] at h0 hγ
    rw [hs'] at h1 hγ
    refine key (h0.tendsto_pullback (hform hb.1 _)) hγ (h1.tendsto_pullback (hform ha.1 _)) ?_
    by_cases hy : y ∈ P.aPart
    · exact Or.inr (Or.inr (hzero ha hy))
    · exact Or.inl (hzero hb hy)
  · have h0 := hin i
    have h1 := hout i'
    rw [hs] at h0
    rw [hs'] at h1
    refine key (h0.tendsto_pullback (hform hb.1 _)) ((h0.prodMk h1).tendsto_pullback
      (hη.contDiffWithinAt _ (hne i').symm).continuousWithinAt)
        (h1.tendsto_pullback (hform ha.1 _)) ?_
    by_cases hy : y ∈ P.aPart
    · refine Or.inr (Or.inl ?_)
      ext v
      exact hηA y hy _ (hne i').symm (fun j => D (v j)) fun j => (v j).1.1 i'
    · exact Or.inl (hzero hb hy)
  · have h0 := hout i
    have h1 := hin i'
    rw [hs] at h0
    rw [hs'] at h1
    refine key (h0.tendsto_pullback (hform hb.1 _)) ((h0.prodMk h1).tendsto_pullback
      (hη.contDiffWithinAt _ (hne i)).continuousWithinAt)
        (h1.tendsto_pullback (hform ha.1 _)) ?_
    by_cases hy : y ∈ P.aPart
    · exact Or.inr (Or.inr (hzero ha hy))
    · refine Or.inr (Or.inl ?_)
      ext v
      exact hηB y hy _ (hne i) (fun j => D (v j)) fun j => (v j).1.1 i
  · rcases (show ∀ v : Fin 2, v = 0 ∨ v = 1 by decide) (σ (Sum.inl 0)) with h | h
    · exact absurd (σ.injective (h.trans hs.symm)) Sum.inl_ne_inr
    · exact absurd (σ.injective (h.trans hs'.symm)) Sum.inl_ne_inr

/-- **The faces at the boundary vanish.** -/
theorem stratumFace_kernelFactors_boundary
    (hb : b ∈ Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q)
    (ha : a ∈ Manifold.relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p)
    (T : BoundaryStratum 2 0) :
    stratumFace (kernelData P η) (kernelFactors P b a) (Sum.inl T) (fun _ => 1) = 0 := by
  refine (configurationIntegral_congr (F' := fun _ _ _ => 0) fun x' y' _ _ hx w => ?_).2.trans ?_
  · rw [boundaryClusterFace, MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u hu =>
      (tendsto_kernelFactors_boundary T.bulk T.side y' hη hηA hηB hb ha hx hu _).limUnder_eq]
    simp
  · simp [configurationIntegral, configurationIntegrand]

end Boundary

end BVBFV
