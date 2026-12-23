import Canon.ChainFactorization.HomeoRelBoundary
import Canon.Lemmas.BlobComplex.CircleGluing
import Canon.Lemmas.ChainFactorization.IntervalHomeo

/-!
# Tests for the homeomorphisms that fix the boundary

* A family of elements is continuous exactly when it is jointly continuous as a family of maps,
  and inversion is continuous: it is a topological group with the compact-open topology.
* The product acts by the second factor first.
* Elements fix the ends of the interval and act non-trivially inside; the reflection is none.
* The group of the interval is neither discrete nor indiscrete: it has non-constant paths and
  separates.
-/

noncomputable section

open Set Topology BlobComplex BlobComplex.ManifoldSanity

namespace ChainFactorization.HomeoRelBoundarySanity

variable {n : ℕ}

/-- A family is continuous exactly when it is jointly continuous. -/
theorem continuous_iff : ∀ {P : Type} [TopologicalSpace P] {X : Manifold 1}
    (φ : P → homeoRelBoundary X), Continuous φ ↔ Continuous fun q : P × X => φ q.1 q.2 := by
  intro P _ X φ
  have : LocallyCompactSpace X := inferInstance
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact continuous_eval.comp
      (((homeoRelBoundary.isInducing_toContinuousMap.continuous.comp h).comp continuous_fst).prodMk
        continuous_snd)
  · exact homeoRelBoundary.isInducing_toContinuousMap.continuous_iff.2
      (ContinuousMap.continuous_of_continuous_uncurry _ h)

/-- Inversion is continuous. -/
theorem continuous_inv : ∀ X : Manifold (n + 1),
    Continuous fun f : homeoRelBoundary X => f⁻¹ := by
  intro X
  refine homeoRelBoundary.isInducing_toContinuousMap.continuous_iff.2
    (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  refine continuous_def.2 fun U hU => isOpen_iff_mem_nhds.2 ?_
  rintro ⟨f, x⟩ (hfx : f.1.symm x ∈ U)
  have hK : IsCompact Uᶜ := hU.isClosed_compl.isCompact
  have hx : x ∉ f.1 '' Uᶜ := by
    rintro ⟨y, hy, rfl⟩
    exact hy (by simpa using hfx)
  obtain ⟨V, W, hV, hW, hxV, hKW, hVW⟩ := SeparatedNhds.of_isCompact_isCompact
    isCompact_singleton (hK.image f.1.continuous) (disjoint_singleton_left.2 hx)
  have hO : IsOpen {g : homeoRelBoundary X | MapsTo g Uᶜ W} :=
    (ContinuousMap.isOpen_setOfPred_mapsTo hK hW).preimage
      homeoRelBoundary.isInducing_toContinuousMap.continuous
  refine Filter.mem_of_superset ((hO.prod hV).mem_nhds
    ⟨fun y hy => hKW ⟨y, hy, rfl⟩, hxV rfl⟩) ?_
  rintro ⟨g, y⟩ ⟨hg, hy⟩
  show g.1.symm y ∈ U
  by_contra hc
  have h1 : g (g.1.symm y) ∈ W := hg hc
  rw [show g (g.1.symm y) = y from g.1.apply_symm_apply y] at h1
  exact disjoint_left.1 hVW hy h1

/-- The second factor acts first. -/
theorem mul_apply : ∀ {X : Manifold 1} (f g : homeoRelBoundary X) (x : X),
    (f * g) x = f (g x) := fun _ _ _ => rfl

/-- The reflection of the interval is no element. -/
theorem not_exists_reflection :
    ¬∃ f : homeoRelBoundary interval, ∀ t : unitInterval, f t = unitInterval.symm t := by
  rintro ⟨f, hf⟩
  have h : f (0 : unitInterval) = (0 : unitInterval) :=
    f.2 (0 : unitInterval)
      (show (0 : unitInterval) ∈ TopManifold.boundary 1 unitInterval by
        rw [TopManifold.boundary_unitInterval]; simp)
  have h' := (hf 0).symm.trans h
  simp at h'
  exact one_ne_zero (congrArg Subtype.val h' : (1 : ℝ) = 0)

/-- The bends of the interval, as elements. -/
def bend (s : unitInterval) : homeoRelBoundary interval :=
  ⟨IntervalHomeo.bend s, fun (t : unitInterval) ht => by
    have ht' : t ∈ TopManifold.boundary 1 unitInterval := ht
    rw [TopManifold.boundary_unitInterval] at ht'
    exact IntervalHomeo.bend_end s t ht'⟩

/-- An element that moves a point inside. -/
theorem exists_ne_id : ∃ (f : homeoRelBoundary interval) (t : unitInterval), f t ≠ t :=
  ⟨bend 1, IntervalHomeo.half, IntervalHomeo.bend_one_half⟩

/-- The bends form a path, so the group is not discrete. -/
theorem not_discreteTopology : ¬ DiscreteTopology (homeoRelBoundary interval) := by
  intro
  have hc : Continuous bend := (continuous_iff bend).2 IntervalHomeo.continuous_bendFun
  exact IntervalHomeo.bend_zero_half (congrArg (fun f : homeoRelBoundary interval =>
      (f (IntervalHomeo.half : interval) : unitInterval))
    (IsPreconnected.constant isPreconnected_univ hc.continuousOn (mem_univ (0 : unitInterval))
      (mem_univ (1 : unitInterval))))

/-- The group separates points. -/
theorem t2Space : ∀ X : Manifold 1, T2Space (homeoRelBoundary X) := fun _ =>
  T2Space.of_injective_continuous (f := homeoRelBoundary.toContinuousMap)
    (fun _ _ h => homeoRelBoundary.ext fun x => congrFun (congrArg DFunLike.coe h) x)
    homeoRelBoundary.isInducing_toContinuousMap.continuous

end ChainFactorization.HomeoRelBoundarySanity

end
