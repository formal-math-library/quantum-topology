import Canon.CobordismGeneral.FramedFunctions.Proofs.BlockReduction
import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.FibreCalculus
import Canon.CobordismGeneral.FramedFunctions.Proofs.Euclidean.Setting

/-!
# The restriction of a family to the graph of a nondegenerate block

Let a smooth graph over the last coordinates lie where the derivatives along the first ones
vanish, and let their block of the Hessian be nondegenerate.  The restriction of the family to the
graph has as differential, Hessian and third derivative on the diagonal those of the family pulled
back by the differential of the graph, which is the orthogonal lift of the block.  So a critical
point is in position exactly when its block is and the restricted jet is.

## Main definitions

* `CobordismGeneral.FramedFunctions.Euclidean.IsBlockGraph`: the hypotheses.
* `CobordismGeneral.FramedFunctions.Euclidean.graphRestrict`: the restriction.

## Main results

* `CobordismGeneral.FramedFunctions.Euclidean.IsBlockGraph.fibreDeriv_graphRestrict`,
  `fibreDeriv_graphRestrict_eq_zero_iff`: the differential and the critical points.
* `CobordismGeneral.FramedFunctions.Euclidean.IsBlockGraph.hessian_graphRestrict`,
  `cubic_graphRestrict`: the Hessian and the cubic term.
* `CobordismGeneral.FramedFunctions.Euclidean.IsBlockGraph.isPositionedAt_iff`: the splitting.
-/

open Set Filter Canon.Bordism
open scoped Topology

noncomputable section

namespace CobordismGeneral.FramedFunctions.Euclidean

variable {m r l : ℕ}

/-- The point of a graph over a point of its base. -/
def graphPoint (σ : Point r l → Fin (m + r) → ℝ) (v : Point r l) : Point (m + r) l := (σ v, v.2)

/-- The restriction of a family to a graph. -/
def graphRestrict (f : Point (m + r) l → ℝ) (σ : Point r l → Fin (m + r) → ℝ) (v : Point r l) :
    ℝ :=
  f (graphPoint σ v)

/-- A smooth graph over the last coordinates along which the derivatives along the first ones
vanish. -/
structure IsBlockGraph (f : Point (m + r) l → ℝ) (V : Set (Point (m + r) l))
    (D : Set (Point r l)) (σ : Point r l → Fin (m + r) → ℝ) : Prop where
  /-- The domain of the family is open. -/
  isOpen_domain : IsOpen V
  /-- The base is open. -/
  isOpen_base : IsOpen D
  /-- The family is smooth along the variables. -/
  smooth : IsSmoothAlongFibres f V
  /-- The graph is smooth along the variables. -/
  smooth_graph : IsSmoothAlongFibres σ D
  /-- The graph lies in the domain. -/
  mem_domain : MapsTo (graphPoint σ) D V
  /-- The last coordinates of the graph are those of the base. -/
  apply_coord : ∀ v ∈ D, ∀ i : Fin r, σ v (Fin.natAdd m i) = v.1 i
  /-- The derivatives along the first coordinates vanish on the graph. -/
  fibreDeriv_apply_eq_zero : ∀ v ∈ D, ∀ u ∈ flag (m + r) m, fibreDeriv f (graphPoint σ v) u = 0

namespace IsBlockGraph

variable {f : Point (m + r) l → ℝ} {V : Set (Point (m + r) l)} {D : Set (Point r l)}
  {σ : Point r l → Fin (m + r) → ℝ} {v : Point r l}

/-- The base near a point, with the parameter held. -/
theorem eventually_mem (h : IsBlockGraph f V D σ) (hv : v ∈ D) : ∀ᶠ e in 𝓝 v.1, (e, v.2) ∈ D :=
  ((Continuous.prodMk_left v.2).tendsto v.1).eventually (h.isOpen_base.eventually_mem hv)

/-- The lift has the given last coordinates. -/
theorem fibreDeriv_graph_coord (h : IsBlockGraph f V D σ) (hv : v ∈ D) (z : Fin r → ℝ)
    (i : Fin r) : fibreDeriv σ v z (Fin.natAdd m i) = z i := by
  have h₁ := (hasFDerivAt_pi'.1 (h.smooth_graph.hasFDerivAt hv) (Fin.natAdd m i))
  have h₂ : HasFDerivAt (fun e : Fin r → ℝ ↦ σ (e, v.2) (Fin.natAdd m i))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) i) v.1 :=
    (hasFDerivAt_apply i v.1).congr_of_eventuallyEq
      ((h.eventually_mem hv).mono fun e he ↦ h.apply_coord (e, v.2) he i)
  exact DFunLike.congr_fun (h₁.unique h₂) z

/-- The second derivative of the graph lies in the first coordinates. -/
theorem secondDeriv_graph_mem_flag (h : IsBlockGraph f V D σ) (hv : v ∈ D) (z w : Fin r → ℝ) :
    fibreDeriv (fibreDeriv σ) v w z ∈ flag (m + r) m := by
  intro j hj
  obtain ⟨i, rfl⟩ : ∃ i : Fin r, j = Fin.natAdd m i :=
    ⟨⟨(j : ℕ) - m, by omega⟩, Fin.ext (by simp; omega)⟩
  have hd := ((h.smooth_graph.fibreDeriv h.isOpen_base).hasFDerivAt hv).clm_apply
    (hasFDerivAt_const z v.1)
  have h₁ := hasFDerivAt_pi'.1 hd (Fin.natAdd m i)
  have h₂ : HasFDerivAt (fun e : Fin r → ℝ ↦ fibreDeriv σ (e, v.2) z (Fin.natAdd m i))
      (0 : (Fin r → ℝ) →L[ℝ] ℝ) v.1 :=
    (hasFDerivAt_const (z i) v.1).congr_of_eventuallyEq
      ((h.eventually_mem hv).mono fun e he ↦ h.fibreDeriv_graph_coord (v := (e, v.2)) he z i)
  simpa using DFunLike.congr_fun (h₁.unique h₂) w

/-- The restriction is smooth along the variables. -/
theorem smooth_graphRestrict (h : IsBlockGraph f V D σ) :
    IsSmoothAlongFibres (graphRestrict f σ) D :=
  h.smooth.comp h.smooth_graph h.isOpen_base h.isOpen_domain h.mem_domain

/-- **The differential of the restriction.** -/
theorem fibreDeriv_graphRestrict (h : IsBlockGraph f V D σ) (hv : v ∈ D) :
    fibreDeriv (graphRestrict f σ) v =
      (fibreDeriv f (graphPoint σ v)).comp (fibreDeriv σ v) :=
  (HasFDerivAt.comp (f := fun e ↦ σ (e, v.2)) (g := fun x ↦ f (x, v.2)) v.1
    (h.smooth.hasFDerivAt (h.mem_domain hv))
    (h.smooth_graph.hasFDerivAt hv)).fderiv

/-- A vector is a lift plus a vector in the first coordinates. -/
theorem sub_lift_mem_flag (h : IsBlockGraph f V D σ) (hv : v ∈ D) (u : Fin (m + r) → ℝ) :
    u - fibreDeriv σ v (fun i ↦ u (Fin.natAdd m i)) ∈ flag (m + r) m := by
  intro j hj
  obtain ⟨i, rfl⟩ : ∃ i : Fin r, j = Fin.natAdd m i :=
    ⟨⟨(j : ℕ) - m, by omega⟩, Fin.ext (by simp; omega)⟩
  simp [h.fibreDeriv_graph_coord hv]

/-- **The critical points of the restriction** are those of the family on the graph. -/
theorem fibreDeriv_graphRestrict_eq_zero_iff (h : IsBlockGraph f V D σ) (hv : v ∈ D) :
    fibreDeriv (graphRestrict f σ) v = 0 ↔ fibreDeriv f (graphPoint σ v) = 0 := by
  rw [h.fibreDeriv_graphRestrict hv]
  refine ⟨fun h0 ↦ ContinuousLinearMap.ext fun u ↦ ?_, fun h0 ↦ by simp [h0]⟩
  have hz := DFunLike.congr_fun h0 fun i ↦ u (Fin.natAdd m i)
  simp only [ContinuousLinearMap.comp_apply, zero_apply] at hz
  rw [← sub_add_cancel u (fibreDeriv σ v fun i ↦ u (Fin.natAdd m i)), map_add, hz,
    h.fibreDeriv_apply_eq_zero v hv _ (h.sub_lift_mem_flag hv u)]
  simp

/-- The differential of the family along the graph has as derivative the Hessian on the lift. -/
theorem hasFDerivAt_fibreDeriv_graph (h : IsBlockGraph f V D σ) (hv : v ∈ D) :
    HasFDerivAt (fun e ↦ fibreDeriv f (graphPoint σ (e, v.2)))
      ((fibreDeriv (fibreDeriv f) (graphPoint σ v)).comp (fibreDeriv σ v)) v.1 :=
  HasFDerivAt.comp (f := fun e ↦ σ (e, v.2)) (g := fun x ↦ fibreDeriv f (x, v.2)) v.1
    ((h.smooth.fibreDeriv h.isOpen_domain).hasFDerivAt (h.mem_domain hv))
    (h.smooth_graph.hasFDerivAt hv)

/-- The lift is orthogonal to the first coordinates. -/
theorem hessian_lift_apply (h : IsBlockGraph f V D σ) (hv : v ∈ D) (w : Fin r → ℝ)
    {u : Fin (m + r) → ℝ} (hu : u ∈ flag (m + r) m) :
    fibreDeriv (fibreDeriv f) (graphPoint σ v) (fibreDeriv σ v w) u = 0 := by
  have h₁ := (h.hasFDerivAt_fibreDeriv_graph hv).clm_apply (hasFDerivAt_const u v.1)
  have h₂ : HasFDerivAt (fun e ↦ fibreDeriv f (graphPoint σ (e, v.2)) u)
      (0 : (Fin r → ℝ) →L[ℝ] ℝ) v.1 :=
    (hasFDerivAt_const (0 : ℝ) v.1).congr_of_eventuallyEq
      ((h.eventually_mem hv).mono fun e he ↦ h.fibreDeriv_apply_eq_zero (e, v.2) he u hu)
  simpa using DFunLike.congr_fun (h₁.unique h₂) w

/-- **The Hessian of the restriction** is pulled back by the lift. -/
theorem hessian_graphRestrict (h : IsBlockGraph f V D σ) (hv : v ∈ D) (w z : Fin r → ℝ) :
    fibreDeriv (fibreDeriv (graphRestrict f σ)) v w z =
      fibreDeriv (fibreDeriv f) (graphPoint σ v) (fibreDeriv σ v w) (fibreDeriv σ v z) := by
  have h₁ := (h.hasFDerivAt_fibreDeriv_graph hv).clm_apply
    (((h.smooth_graph.fibreDeriv h.isOpen_base).hasFDerivAt hv).clm_apply
      (hasFDerivAt_const z v.1))
  have h₂ := ((h.smooth_graphRestrict.fibreDeriv h.isOpen_base).hasFDerivAt hv).clm_apply
    (hasFDerivAt_const z v.1)
  have h₃ := h₁.congr_of_eventuallyEq ((h.eventually_mem hv).mono fun e he ↦
    (DFunLike.congr_fun (h.fibreDeriv_graphRestrict (v := (e, v.2)) he) z :))
  have h₄ := DFunLike.congr_fun (h₂.unique h₃) w
  simpa [h.fibreDeriv_apply_eq_zero v hv _ (h.secondDeriv_graph_mem_flag hv z w)] using h₄

/-- **The cubic term of the restriction** is that of the family on the lift. -/
theorem cubic_graphRestrict (h : IsBlockGraph f V D σ) (hv : v ∈ D) (z : Fin r → ℝ) :
    fibreDeriv (fibreDeriv (fibreDeriv (graphRestrict f σ))) v z z z =
      fibreDeriv (fibreDeriv (fibreDeriv f)) (graphPoint σ v) (fibreDeriv σ v z) (fibreDeriv σ v z)
        (fibreDeriv σ v z) := by
  have hι := (((h.smooth_graph.fibreDeriv h.isOpen_base).hasFDerivAt hv).clm_apply
    (hasFDerivAt_const z v.1))
  have hH : HasFDerivAt (fun e ↦ fibreDeriv (fibreDeriv f) (graphPoint σ (e, v.2))) _ v.1 :=
    HasFDerivAt.comp (f := fun e ↦ σ (e, v.2))
      (g := fun x ↦ fibreDeriv (fibreDeriv f) (x, v.2)) v.1
      (((h.smooth.fibreDeriv h.isOpen_domain).fibreDeriv h.isOpen_domain).hasFDerivAt
        (h.mem_domain hv)) (h.smooth_graph.hasFDerivAt hv)
  have h₁ := (hH.clm_apply hι).clm_apply hι
  have h₂ := ((((h.smooth_graphRestrict.fibreDeriv h.isOpen_base).fibreDeriv
    h.isOpen_base).hasFDerivAt hv).clm_apply (hasFDerivAt_const z v.1)).clm_apply
    (hasFDerivAt_const z v.1)
  have h₃ := h₁.congr_of_eventuallyEq ((h.eventually_mem hv).mono fun e he ↦
    (h.hessian_graphRestrict (v := (e, v.2)) he z z :))
  have h₄ := DFunLike.congr_fun (h₂.unique h₃) z
  have h₅ := h.secondDeriv_graph_mem_flag hv z z
  simpa [h.hessian_lift_apply hv z h₅,
    fibreDeriv_fibreDeriv_comm h.smooth (h.mem_domain hv) (fibreDeriv (fibreDeriv σ) v z z)] using
      h₄

/-- The lift splits a nondegenerate block. -/
theorem isBlockSplitting (h : IsBlockGraph f V D σ) (hv : v ∈ D)
    (hreg : ∀ y ∈ flag (m + r) m, (∀ u ∈ flag (m + r) m,
      fibreDeriv (fibreDeriv f) (graphPoint σ v) y u = 0) → y = 0) :
    IsBlockSplitting (fibreDeriv (fibreDeriv f) (graphPoint σ v)) m (fibreDeriv σ v) where
  dim_eq := rfl
  apply_coord z i j hj := by
    rw [show j = Fin.natAdd m i from Fin.ext (by simp [hj]), h.fibreDeriv_graph_coord hv]
  orthogonal z _ hu := h.hessian_lift_apply hv z hu
  regular := hreg

/-- **Position on the graph.** Where the block is nondegenerate the family is in position exactly
when the block is and the restriction, with the label pulled back, is. -/
theorem isPositionedAt_iff (h : IsBlockGraph f V D σ) (hv : v ∈ D)
    (hreg : ∀ y ∈ flag (m + r) m, (∀ u ∈ flag (m + r) m,
      fibreDeriv (fibreDeriv f) (graphPoint σ v) y u = 0) → y = 0)
    (ω : Label (m + r) l) {ω' : Label r l}
    (hω : ω' v = (ω (graphPoint σ v)).comp (fibreDeriv σ v)) :
    IsPositionedAt f ω (m + r) (graphPoint σ v) ↔
      IsPositionedAt f ω m (graphPoint σ v) ∧ IsPositionedAt (graphRestrict f σ) ω' r v :=
  (h.isBlockSplitting hv hreg).isInPosition_iff (fun z w ↦ h.hessian_graphRestrict hv z w)
    (fun z ↦ h.cubic_graphRestrict hv z) fun z ↦ by rw [hω]; rfl

end IsBlockGraph

end CobordismGeneral.FramedFunctions.Euclidean
