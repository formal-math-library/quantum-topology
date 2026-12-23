/-
The interior of a manifold with boundary or corners as a manifold without boundary.
-/
import Canon.Geometry.Manifold.Bordism.Halation
import Canon.Lemmas.Bordism.MorseChart
import Canon.Lemmas.Manifold.HalfSpaceImmersion

/-!
# The interior of a manifold, without boundary

`SmoothManifoldCat.InteriorEmbedding` asks for an embedding in the sense of Mathlib's
`IsSmoothEmbedding`, which is linear in suitable charts.  If the target has boundary or corners,
the position of its charts matters: a point, for instance, may have no such embedding into the
interior.  In a manifold without boundary this does not happen.  This file takes the interior of a
manifold `Y` as a manifold without boundary.

## Main definitions

* `SmoothManifoldCat.interior Y`: the interior of `Y`, modelled on the vector space `Y.E`.
* `SmoothManifoldCat.interiorIso Y`: it is isomorphic in `Man` to the open submanifold of the
  interior points of `Y`.

## Main results

* `SmoothManifoldCat.exists_interiorEmbedding_interior`: a smooth topological embedding with
  injective differentials of a manifold without boundary, with interior points as values, is an
  `InteriorEmbedding` in `Y.interior`.
* `SmoothManifoldCat.exists_interiorEmbedding_interior_halfSpace`: the same for a manifold with
  boundary.
-/

open Set Function Manifold TopologicalSpace Topology
open scoped ContDiff Topology

noncomputable section

namespace SmoothManifoldCat

variable (Y : SmoothManifoldCat)

/-- The open subset of the interior points of `Y`. -/
def interiorOpens : Opens Y.M :=
  ⟨Y.I.interior Y.M, Y.I.isOpen_interior (n := ∞) (by simp)⟩

/-- The charts of the interior of `Y` in the vector space on which `Y` is modelled. -/
@[reducible]
def interiorCharts : ChartedSpace Y.E Y.interiorOpens where
  atlas := range fun p : Y.interiorOpens => (interiorChartAt Y.I p.1).subtypeRestr ⟨p⟩
  chartAt p := (interiorChartAt Y.I p.1).subtypeRestr ⟨p⟩
  mem_chart_source p := by
    simpa using mem_interiorChartAt_source_self (I := Y.I) p.2
  chart_mem_atlas p := ⟨p, rfl⟩

variable {Y} in
/-- The inverse of a chart of the interior is that of the extended chart of `Y`. -/
theorem interiorCharts_symm {p : Y.interiorOpens} {y : Y.E}
    (hy : y ∈ ((interiorChartAt Y.I p.1).subtypeRestr ⟨p⟩).target) :
    y ∈ (extChartAt Y.I p.1).target ∧ ((((interiorChartAt Y.I p.1).subtypeRestr ⟨p⟩).symm y :
      Y.interiorOpens) : Y.M) = (extChartAt Y.I p.1).symm y :=
  ⟨((interiorChartAt Y.I p.1).subtypeRestr_target_subset ⟨p⟩ hy).1,
    (interiorChartAt Y.I p.1).subtypeRestr_symm_apply ⟨p⟩ hy⟩

/-- The charts of the interior are smoothly compatible. -/
theorem isManifold_interiorOpens :
    letI := Y.interiorCharts
    IsManifold 𝓘(ℝ, Y.E) ∞ Y.interiorOpens := by
  let _ := Y.interiorCharts
  refine isManifold_of_contDiffOn _ _ _ ?_
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩
  refine ((contDiffOn_ext_coord_change (I := Y.I) (n := ∞) q.1 p.1).mono ?_).congr ?_
  · rintro y ⟨hy, -⟩
    obtain ⟨h₁, h₂⟩ := interiorCharts_symm hy.1
    refine ⟨h₁, ?_⟩
    have h : ((((interiorChartAt Y.I p.1).subtypeRestr ⟨p⟩).symm y : Y.interiorOpens) : Y.M) ∈
        (interiorChartAt Y.I q.1).source := by
      simpa using hy.2
    change (extChartAt Y.I p.1).symm y ∈ (extChartAt Y.I q.1).source
    exact h₂ ▸ h.1
  · rintro y ⟨hy, -⟩
    exact congrArg (extChartAt Y.I q.1) (interiorCharts_symm hy.1).2

/-- The interior of `Y`, as a manifold without boundary modelled on the vector space `Y.E`. -/
def interior : SmoothManifoldCat where
  E := Y.E
  H := Y.E
  I := 𝓘(ℝ, Y.E)
  M := Y.interiorOpens
  chartedSpace := Y.interiorCharts
  isManifold := Y.isManifold_interiorOpens

/-- The inclusion of the interior. -/
def interiorVal (p : Y.interior.M) : Y.M := p.1

/-- The inclusion of the interior is smooth. -/
theorem contMDiff_interiorVal : ContMDiff Y.interior.I Y.I ∞ Y.interiorVal := by
  intro p
  let c := (interiorChartAt Y.I p.1).subtypeRestr ⟨p⟩
  have hc : c p ∈ c.target := c.map_source (Y.interior.chartedSpace.mem_chart_source p)
  have key : ∀ y ∈ c.target, extChartAt Y.I p.1 (c.symm y).1 = y := fun y hy => by
    obtain ⟨h₁, h₂⟩ := interiorCharts_symm hy
    exact (congrArg (extChartAt Y.I p.1) h₂).trans ((extChartAt Y.I p.1).right_inv h₁)
  exact contMDiffAt_iff.2 ⟨continuous_subtype_val.continuousAt,
    contDiffWithinAt_id.congr_of_eventuallyEq
      (mem_nhdsWithin_of_mem_nhds (Filter.mem_of_superset (c.open_target.mem_nhds hc) key))
      (key _ hc)⟩

variable {X Y : SmoothManifoldCat} {f : X.M → Y.M}

/-- A map into the interior of `Y`, as a map to the interior. -/
def toInterior (f : X.M → Y.M) (hr : range f ⊆ Y.I.interior Y.M) (x : X.M) : Y.interior.M :=
  ⟨f x, hr ⟨x, rfl⟩⟩

/-- A smooth map into the interior of `Y` is smooth as a map to the interior. -/
theorem contMDiff_toInterior (hf : ContMDiff X.I Y.I ∞ f) (hr : range f ⊆ Y.I.interior Y.M) :
    ContMDiff X.I Y.interior.I ∞ (toInterior f hr) := by
  intro x
  refine contMDiffAt_iff.2 ⟨(hf.continuous.subtype_mk _).continuousAt, ?_⟩
  exact (contMDiffAt_iff.1 (hf x)).2

/-- The interior of `Y` is isomorphic in `Man` to the open submanifold of the interior points. -/
def interiorIso (Y : SmoothManifoldCat) : Y.interior ≅ Y.ofOpens Y.interiorOpens where
  hom := ⟨fun p => p, (ContMDiff.subtypeVal_comp_iff (I := Y.interior.I) (I' := Y.I) _ _).mp
    Y.contMDiff_interiorVal⟩
  inv := ⟨toInterior (X := Y.ofOpens Y.interiorOpens) Subtype.val (by simp [interiorOpens]),
    contMDiff_toInterior (X := Y.ofOpens Y.interiorOpens)
      (contMDiff_subtype_val (I := Y.I) (U := Y.interiorOpens)) _⟩
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- If `f` has injective differentials, then so has `f` as a map to the interior. -/
theorem injective_mfderiv_toInterior (hf : ContMDiff X.I Y.I ∞ f)
    (hd : ∀ x, Injective (mfderiv X.I Y.I f x)) (hr : range f ⊆ Y.I.interior Y.M) (x : X.M) :
    Injective (mfderiv X.I Y.interior.I (toInterior f hr) x) := by
  have h := mfderiv_comp x (Y.contMDiff_interiorVal.mdifferentiableAt (by simp))
    ((contMDiff_toInterior hf hr).mdifferentiableAt (x := x) (by simp))
  have h' := hd x
  have e : f = Y.interiorVal ∘ toInterior f hr := rfl
  rw [e, h] at h'
  exact Injective.of_comp h'

/-- **Embeddings of a manifold without boundary into the interior.**  A smooth map `f` from a
manifold without boundary to `Y` that is a topological embedding with injective differentials and
has only interior points as values is an embedding into the interior of `Y` taken as a manifold
without boundary. -/
theorem exists_interiorEmbedding_interior {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [T2Space M] [SecondCountableTopology M] {f : M → Y.M} (hf : ContMDiff 𝓘(ℝ, E) Y.I ∞ f)
    (he : IsEmbedding f) (hd : ∀ x, Injective (mfderiv 𝓘(ℝ, E) Y.I f x))
    (hr : range f ⊆ Y.I.interior Y.M) :
    ∃ e : InteriorEmbedding { E := E, H := E, I := 𝓘(ℝ, E), M := M } Y.interior,
      ∀ x, Y.interiorVal (e.toFun x) = f x := by
  let X : SmoothManifoldCat := { E := E, H := E, I := 𝓘(ℝ, E), M := M }
  refine ⟨⟨toInterior (X := X) f hr, ⟨?_, he.codRestrict _ _⟩, ?_⟩, fun _ => rfl⟩
  · let _ := Y.interiorCharts
    have := Y.isManifold_interiorOpens
    exact Manifold.isImmersion_of_injective_mfderiv (E'' := Y.E) (N := Y.interiorOpens) (by simp)
      (contMDiff_toInterior (X := X) hf hr) (injective_mfderiv_toInterior (X := X) hf hd hr)
  · intro p _
    let _ := Y.interiorCharts
    exact BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, Y.E)) (M := Y.interiorOpens) (x := p)

/-- **Embeddings of a manifold with boundary into the interior.**  The same for a manifold with
boundary in the place of the manifold without boundary. -/
theorem exists_interiorEmbedding_interior_halfSpace {n : ℕ} [NeZero n] {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
    [T2Space M] [SecondCountableTopology M] {f : M → Y.M} (hf : ContMDiff (𝓡∂ n) Y.I ∞ f)
    (he : IsEmbedding f) (hd : ∀ x, Injective (mfderiv (𝓡∂ n) Y.I f x))
    (hr : range f ⊆ Y.I.interior Y.M) :
    ∃ e : InteriorEmbedding
        { E := EuclideanSpace ℝ (Fin n), H := EuclideanHalfSpace n, I := 𝓡∂ n, M := M }
        Y.interior, ∀ x, Y.interiorVal (e.toFun x) = f x := by
  let X : SmoothManifoldCat :=
    { E := EuclideanSpace ℝ (Fin n), H := EuclideanHalfSpace n, I := 𝓡∂ n, M := M }
  refine ⟨⟨toInterior (X := X) f hr, ⟨?_, he.codRestrict _ _⟩, ?_⟩, fun _ => rfl⟩
  · let _ := Y.interiorCharts
    have := Y.isManifold_interiorOpens
    rcases isEmpty_or_nonempty M with hM | ⟨⟨x⟩⟩
    · exact ⟨Y.E, inferInstance, inferInstance, fun x => isEmptyElim x⟩
    · refine Manifold.HalfSpace.isImmersion_of_injective_mfderiv (E := Y.E) (N := Y.interiorOpens)
        ?_ (contMDiff_toInterior (X := X) hf hr) (injective_mfderiv_toInterior (X := X) hf hd hr)
      let A : EuclideanSpace ℝ (Fin n) →L[ℝ] Y.E := mfderiv (𝓡∂ n) Y.I f x
      have hA : Injective A.toLinearMap := hd x
      simpa using LinearMap.finrank_le_finrank_of_injective hA
  · intro p _
    let _ := Y.interiorCharts
    exact BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, Y.E)) (M := Y.interiorOpens) (x := p)

end SmoothManifoldCat
