/-
Tests for the map of a decorated cobordism.
-/
import Canon.CGP.StateSpace.Sanity
import Canon.CGP.TqftMap
import Canon.Lemmas.CGP.StateMapComp
import Canon.Lemmas.CGP.UnionVectors

/-!
# Tests for `tqftMap`

`V(M)` sends `[W]` to `[M ∘ W]` and nothing else does; gluings go to composites and the cylinder
over a decorated surface to the identity; the mapping cylinder of a diffeomorphism `f` sends the
vector of `W`, read through `f`, to that of `W`; on `V(∅)` the empty cobordisms add their weights.
The space of the decorated sphere `Ŝ_0` is not zero at the odd levels, and neither is the map of a
unit ball; a degree cylinder shifts the classes.
-/

noncomputable section

namespace CGP.TqftMapSanity

open scoped Manifold ContDiff
open CGP AlgebraicTopology BordismB Set

variable {r : ℕ} [NeZero r]

/-- `V(M) [W] = [M ∘ W]`. -/
theorem tqftMap_of {S T E : DecoratedSurface r} [IsEmpty E.surface.carrier]
    {M : DecoratedCobordism S T} {W : DecoratedCobordism E S} {X : DecoratedCobordism E T}
    (hX : W.IsGluing M X) : tqftMap M (StateSpace.of W) = StateSpace.of X :=
  isStateMap_tqftMap M E W X hX

/-- `V(M)` is the only map induced by `M`. -/
theorem isStateMap_iff {S T : DecoratedSurface r} (M : DecoratedCobordism S T)
    (f : StateSpace r S →ₗ[ℂ] StateSpace r T) : IsStateMap M f ↔ f = tqftMap M :=
  ⟨IsStateMap.eq_tqftMap, fun h => h ▸ isStateMap_tqftMap M⟩

/-- The empty cobordism of weight `n'` raises the weight of an empty cobordism by `n'`. -/
theorem tqftMap_empty (n n' : ℤ) :
    tqftMap (DecoratedCobordism.empty (r := r) n')
        (StateSpace.of (DecoratedCobordism.empty (r := r) n)) =
      StateSpace.of (DecoratedCobordism.empty (r := r) (n + n')) :=
  tqftMap_of (DecoratedCobordism.isGluing_empty n n')

/-- The empty cobordism of weight `0` gives the identity of `V(∅)`, and so not zero. -/
theorem tqftMap_empty_zero (hr : 2 ≤ r) (h4 : ¬ 4 ∣ r) :
    tqftMap (DecoratedCobordism.empty (r := r) 0) = LinearMap.id ∧
      tqftMap (DecoratedCobordism.empty (r := r) 0) ≠ 0 :=
  ⟨isStateMap_empty_id.eq_tqftMap.symm,
    fun h => not_isStateMap_empty_zero hr h4 (h ▸ isStateMap_tqftMap _)⟩

/-- At the level `2` the empty cobordism of weight `1` does not give the identity. -/
theorem tqftMap_empty_one_ne_id :
    tqftMap (DecoratedCobordism.empty (r := 2) 1) ≠ LinearMap.id :=
  fun h => not_isStateMap_empty_one_id (h ▸ isStateMap_tqftMap _)

/-- A gluing goes to the composite. -/
theorem tqftMap_comp {S T U : DecoratedSurface r} {M : DecoratedCobordism S T}
    {N : DecoratedCobordism T U} {X : DecoratedCobordism S U} (hX : M.IsGluing N X) :
    tqftMap X = tqftMap N ∘ₗ tqftMap M :=
  IsStateMap.comp_of_isGluing hX (isStateMap_tqftMap M) (isStateMap_tqftMap N)
    (isStateMap_tqftMap X)

/-- Diffeomorphic decorated cobordisms have one map. -/
theorem tqftMap_congr {S T : DecoratedSurface r} {M M' : DecoratedCobordism S T}
    (h : M.IsDiffeomorphic M') : tqftMap M = tqftMap M' :=
  ((isStateMap_tqftMap M).of_isDiffeomorphic h).eq_tqftMap

/-- A mapping cylinder of `f` takes `[W ∘ f]` to `[W]`. -/
theorem tqftMap_of_isMappingCylinder {S T E : DecoratedSurface r} [IsEmpty E.surface.carrier]
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hm : MarkedPoint.map f '' S.marks = T.marks) (hb : ∀ i, f (S.base i) ∈ range T.base)
    (hc : relativeCohomology.IsPullbackOn ℤ (ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) 1 f
      S.cohomologyClass T.cohomologyClass)
    (hL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = T.lagrangian)
    {C : DecoratedCobordism S T} (hC : C.IsMappingCylinder f) (W : DecoratedCobordism E T) :
    tqftMap C (StateSpace.of (W.relabelOut f hf hm hb hc)) = StateSpace.of W :=
  IsStateMap.apply_of_isMappingCylinder hf hm hb hc hL hC (isStateMap_tqftMap C) W

/-- The cylinder over a decorated surface gives the identity. -/
theorem tqftMap_cylinder {S : DecoratedSurface r} {C : DecoratedCobordism S S}
    (hC : C.IsMappingCylinder (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)) :
    tqftMap C = LinearMap.id := by
  have hL : S.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
      ⟨Diffeomorph.refl (𝓡 2) S.surface.carrier ∞, Diffeomorph.continuous _⟩) = S.lagrangian :=
    (congrArg S.lagrangian.comap (singularCohomologyB.map_id ..)).trans (Submodule.comap_id _)
  refine Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun W => LinearMap.ext_ring ?_)
  have := W.1.2
  exact (congrArg (tqftMap C ∘ StateSpace.of) (W.2.relabelOut_refl (MarkDiscs.preserves_refl S)
    (MarkDiscs.map_refl_image_marks S) (fun i => ⟨i, rfl⟩) S.isPullbackOn_refl).symm).trans
      (tqftMap_of_isMappingCylinder _ _ _ _ hL hC W.2)

/-! ### Surfaces with points -/

/-- **The identity on a space that is not zero:** at the odd levels `r ≥ 2` the decorated sphere
`Ŝ_0` has a space that is not zero, and the cylinder over it gives the identity. -/
theorem exists_tqftMap_hatSphere (hr2 : 2 ≤ r) (hr : Odd r) :
    Nontrivial (StateSpace r (sphere r 0)) ∧
      ∃ C : DecoratedCobordism (sphere r 0) (sphere r 0),
        C.IsMappingCylinder (Diffeomorph.refl (𝓡 2) (sphere r 0).surface.carrier ∞) ∧
          tqftMap C = LinearMap.id ∧ tqftMap C ≠ 0 := by
  have := StateSpace.nontrivial_hatSphere_zero hr2 hr
  obtain ⟨C, hC, -⟩ := exists_identityCylinder_isStateMap (sphere r 0)
  have h := tqftMap_cylinder hC
  refine ⟨this, C, hC, h, fun h0 => ?_⟩
  obtain ⟨v, hv⟩ := exists_ne (0 : StateSpace r (sphere r 0))
  exact hv (LinearMap.congr_fun (h.symm.trans h0) v)

/-- **A value:** at the odd levels `r ≥ 2` a unit ball, from `∅` to `Ŝ_0`, takes the vector of the
empty cobordism to one on which a pairing is `η d(0)`, so its map is not zero. -/
theorem exists_tqftMap_unitBall (hr2 : 2 ≤ r) (hr : Odd r) :
    ∃ (B : UnitBall.Model) (φ : StateSpace r (sphere r 0) →ₗ[ℂ] ℂ),
      φ (tqftMap (B.cobordism r 0) (StateSpace.of (DecoratedCobordism.empty (r := r) 0))) =
        eta r * modifiedDim r 0 ∧ tqftMap (B.cobordism r 0) ≠ 0 := by
  obtain ⟨B, φ, hφ, h0⟩ := StateSpace.exists_pairing_sphere_zero hr hr2
  have h : tqftMap (B.cobordism r 0) (StateSpace.of (DecoratedCobordism.empty (r := r) 0)) =
      StateSpace.of (B.cobordism r 0) := by
    refine tqftMap_of ?_
    have h := DecoratedCobordism.isGluing_ofIsEmpty_left (DecoratedSurface.empty r)
      (B.cobordism r 0) 0
    rwa [zero_add] at h
  exact ⟨B, φ, (congrArg φ h).trans hφ, fun h' => h0 (h.symm.trans (LinearMap.congr_fun h' _))⟩

/-- The degree cylinder of `φ ∈ H⁰(S; ℂ / 2ℤ)` shifts the class of each decorated cobordism by
`φ`, over every surface. -/
theorem exists_tqftMap_degreeCylinder (S : DecoratedSurface r)
    (φ : Fin S.numComponentsB → ℂ ⧸ AddSubgroup.zmultiples (2 : ℂ)) :
    ∃ C : DecoratedCobordism S S, C.IsDegreeCylinder φ ∧
      ∀ (E : DecoratedSurface r) [IsEmpty E.surface.carrier] (W : DecoratedCobordism E S),
        tqftMap C (StateSpace.of W) = StateSpace.of (W.degreeShift φ) := by
  obtain ⟨C, f, hC, hf, h, -⟩ := exists_degreeCylinder_isStateMap S φ
  exact ⟨C, hC, fun E _ W => hf.eq_tqftMap ▸ h E W⟩

end CGP.TqftMapSanity

end
