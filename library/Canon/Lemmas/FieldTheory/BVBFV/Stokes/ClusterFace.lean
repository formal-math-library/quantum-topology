/-
The faces of configuration integrals where a cluster of points collapses.
-/
import Canon.FieldTheory.BVBFV.Collapse
import Mathlib.Data.Fintype.Sort

/-!
# Faces of clusters

A list of forms on configurations of `k` points of `M` and `m` points of `N` is given. For a
cluster of at least one bulk point and any boundary points that meet at a point of the boundary,
and for a cluster of at least two bulk points that meet in the interior, the face is the form on
the outer configurations, the point of collapse among them, obtained by integrating the limit of
the product over the relative positions, in the coordinates of `BVBFV.collapsePoints` and
`BVBFV.interiorPoints`.

These are the terms of Stokes' formula on configurations; the sign of each comes from bringing
the coordinates into the product order.

* `BVBFV.boundaryClusterFace`: the face of a cluster at the boundary.
* `BVBFV.interiorClusterFace`: the face of a cluster in the interior.
-/

open scoped Manifold ContDiff
open MeasureTheory Filter Topology

noncomputable section

namespace BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {k m : ℕ}

section Boundary

variable (G : GaugeData n M N) {k' kOut m' mOut : ℕ} (σ : Fin (k' + 1) ⊕ Fin kOut ≃ Fin k)
  (π : Fin m' ⊕ Fin mOut ≃ Fin m)

/-- The configuration with the cluster at scale `t` and relative positions `u` about the first
boundary point of an outer configuration. -/
def boundaryClusterPoints (x' : Fin kOut → M) (y' : Fin (mOut + 1) → N) (t : ℝ)
    (u : ConfigurationVector n k' m') : (Fin k → M) × (Fin m → N) :=
  (Sum.elim (collapsePoints G (y' 0) t (0, u)).1 x' ∘ σ.symm,
    Sum.elim (collapsePoints G (y' 0) t (0, u)).2 (Fin.tail y') ∘ π.symm)

/-- The differential of `BVBFV.boundaryClusterPoints` in the outer configuration and the relative
positions, the point of collapse moving in the chart at it. -/
def boundaryClusterDeriv (y : N) (t : ℝ) (u : ConfigurationVector n k' m') :
    (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m') →L[ℝ]
      ConfigurationVector n k m :=
  let inner : (ConfigurationVector n kOut (mOut + 1) × ConfigurationVector n k' m') →L[ℝ]
      EuclideanSpace ℝ (Fin n) × ConfigurationVector n k' m' :=
    (((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.snd ℝ _ _)).comp
      (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)
  (ContinuousLinearMap.pi fun v => Sum.elim
      (fun i => ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)).comp
        ((collapseDeriv G y t (0, u)).comp inner))
      (fun i => ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.fst ℝ _ _)).comp
        (ContinuousLinearMap.fst ℝ _ _))
      (σ.symm v)).prod
    (ContinuousLinearMap.pi fun b => Sum.elim
      (fun i => ((ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _)).comp
        ((collapseDeriv G y t (0, u)).comp inner))
      (fun i => ((ContinuousLinearMap.proj i.succ).comp (ContinuousLinearMap.snd ℝ _ _)).comp
        (ContinuousLinearMap.fst ℝ _ _))
      (π.symm b))

/-- The coordinates of the slots in the order first point of the cluster, outer bulk points, outer
boundary points, other points of the cluster, as a list of dimensions and positions. -/
def boundaryClusterOrder : List (ℤ × ℕ) :=
  ((n : ℤ) + 1, (σ (Sum.inl 0)).1) ::
    ((List.finRange kOut).map fun i => ((n : ℤ) + 1, (σ (Sum.inr i)).1)) ++
    ((List.finRange mOut).map fun i => ((n : ℤ), k + (π (Sum.inr i)).1)) ++
    ((List.finRange k').map fun i => ((n : ℤ) + 1, (σ (Sum.inl i.succ)).1)) ++
    (List.finRange m').map fun i => ((n : ℤ), k + (π (Sum.inl i)).1)

/-- The face of the cluster at a point of the boundary, as a form of top degree on the outer
configurations: the signed integral over the relative positions of the limit at scale zero of the
product of `L`. -/
def boundaryClusterFace (oN : Manifold.Orientation (𝓡 n) N)
    (L : (Fin k → M) → (Fin m → N) → List (HomForm (ConfigurationVector n k m)))
    (x' : Fin kOut → M) (y' : Fin (mOut + 1) → N)
    (w : Fin (kOut * (n + 1) + (mOut + 1) * n) → ConfigurationVector n kOut (mOut + 1)) : ℝ :=
  (((sortingSign (boundaryClusterOrder (n := n) σ π) : ℤˣ) : ℤ) : ℝ) *
    relativeSign oN (y' 0) (k' + m') *
    ∫ u in relativeDomain (n := n) (k' := k') m', limUnder (𝓝[>] 0) fun t =>
      wedgeValue
        (L (boundaryClusterPoints G σ π x' y' t u).1 (boundaryClusterPoints G σ π x' y' t u).2)
        (boundaryClusterDeriv G σ π (y' 0) t u ∘
          Fin.append (fun i => (w i, 0)) fun i => (0, relativeFrame i))

end Boundary

section Interior

variable {j kOut : ℕ} (σ : Fin (j + 2) ⊕ Fin kOut ≃ Fin k)

/-- The configuration with the cluster at scale `t` and relative positions `u` about the first
bulk point of an outer configuration. -/
def interiorClusterPoints (x' : Fin (kOut + 1) → M) (ε t : ℝ) (u : ConfigurationVector n j 1) :
    Fin k → M :=
  Sum.elim (interiorPoints (x' 0) ε t (0, u)) (Fin.tail x') ∘ σ.symm

/-- The differential of `BVBFV.interiorClusterPoints` in the outer configuration and the relative
positions, the point of collapse moving in the chart at it. -/
def interiorClusterDeriv (x : M) (ε t : ℝ) (u : ConfigurationVector n j 1) :
    (ConfigurationVector n (kOut + 1) m × ConfigurationVector n j 1) →L[ℝ]
      ConfigurationVector n k m :=
  let inner : (ConfigurationVector n (kOut + 1) m × ConfigurationVector n j 1) →L[ℝ]
      EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1 :=
    (((ContinuousLinearMap.proj 0).comp (ContinuousLinearMap.fst ℝ _ _)).comp
      (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _)
  (ContinuousLinearMap.pi fun v => Sum.elim
      (fun i => (show (EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1) →L[ℝ]
          EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)) × ConfigurationVector n j 1) (𝓡∂ (n + 1))
          (fun z => interiorPoints x ε t z i) (0, u)).comp inner)
      (fun i => ((ContinuousLinearMap.proj i.succ).comp (ContinuousLinearMap.fst ℝ _ _)).comp
        (ContinuousLinearMap.fst ℝ _ _))
      (σ.symm v)).prod
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))

/-- The coordinates of the slots of the bulk in the order second point of the cluster, first
point, outer points, other points of the cluster, as a list of dimensions and positions. -/
def interiorClusterOrder : List (ℤ × ℕ) :=
  ((n : ℤ) + 1, (σ (Sum.inl 1)).1) :: ((n : ℤ) + 1, (σ (Sum.inl 0)).1) ::
    ((List.finRange kOut).map fun i => ((n : ℤ) + 1, (σ (Sum.inr i)).1)) ++
    ((List.finRange m).map fun i => ((n : ℤ), k + i.1)) ++
    (List.finRange j).map fun i => ((n : ℤ) + 1, (σ (Sum.inl i.succ.succ)).1)

/-- The face of the cluster at an interior point, as a form of top degree on the outer
configurations: the signed difference of the integrals over the two halves of the relative
positions of the limit at scale zero of the product of `L`. -/
def interiorClusterFace (oM : Manifold.Orientation (𝓡∂ (n + 1)) M)
    (L : (Fin k → M) → (Fin m → N) → List (HomForm (ConfigurationVector n k m)))
    (x' : Fin (kOut + 1) → M) (y : Fin m → N)
    (w : Fin ((kOut + 1) * (n + 1) + m * n) → ConfigurationVector n (kOut + 1) m) : ℝ :=
  let part : ℝ → ℝ := fun ε => ∫ u in interiorDomain (n := n) (j := j) ε,
    limUnder (𝓝[>] 0) fun t =>
      wedgeValue (L (interiorClusterPoints σ x' ε t u) y)
        (interiorClusterDeriv σ (x' 0) ε t u ∘
          Fin.append (fun i => (w i, 0)) fun i =>
            (0, match coordinateIndex n j 1 i with
              | Sum.inl (v, a) => (Pi.single v (EuclideanSpace.single a 1), 0)
              | Sum.inr (v, a) => (0, Pi.single v (EuclideanSpace.single a 1))));
  (-1 : ℝ) ^ (n * m + 1) * (((sortingSign (interiorClusterOrder (n := n) (m := m) σ) : ℤˣ) : ℤ) : ℝ) *
    Manifold.frameSign (oM.toFun (x' 0))
      (fun a => (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1 :
        EuclideanSpace ℝ (Fin (n + 1)))) ^ (j + 1) *
    (part 1 - part (-1))

end Interior

end BVBFV
