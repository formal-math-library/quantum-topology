import Canon.Lemmas.InstantonFloer.TorusGluing

/-!
# A marked vertical segment in the cylinder over the flat three-torus

In the cylinder `[0, 1] × ℝ³ / ℤ³`, the vertical segment over the origin is a smooth one-manifold,
cut out by three coordinates (`exists_chart_segment`).  A vector of the torus that is not zero is
not a velocity of a curve in the segment (`notMem_span_segment`), so the plane of the first two
coordinate directions of the torus is transverse to it.

* `AdditionalLemmas.MarkedTorus.plane`: the plane of the first two coordinate directions of `ℝ³`.
* `AdditionalLemmas.MarkedTorus.planeAt`: the same plane in the tangent spaces of the cylinder.
-/

open Set Topology
open scoped Manifold ContDiff
open Manifold (FlatTorus)
open Manifold.ProdOverHalfSpace
open InstantonFloer InstantonFloer.TorusAxis
open InstantonFloer.OrientedCylinder (Space)

noncomputable section

namespace AdditionalLemmas.MarkedTorus

/-- The first two coordinate directions of `ℝ³`. -/
def direction (i : Fin 2) : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single i.castSucc 1

/-- The first two coordinate directions of `ℝ³` are independent. -/
theorem linearIndependent_direction : LinearIndependent ℝ direction := by
  have h := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.linearIndependent.comp Fin.castSucc
    (Fin.castSucc_injective 2)
  rwa [show ⇑(EuclideanSpace.basisFun (Fin 3) ℝ) ∘ Fin.castSucc = direction from
    funext fun i => EuclideanSpace.basisFun_apply _ _ _] at h

/-- The plane of the first two coordinate directions of `ℝ³`. -/
def plane : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℝ (range direction)

/-- The plane of the first two coordinate directions of `ℝ³` has dimension two. -/
theorem finrank_plane : Module.finrank ℝ plane = 2 :=
  (finrank_span_eq_card linearIndependent_direction).trans (Fintype.card_fin 2)

/-- The first two coordinate directions lie in the plane that they span. -/
theorem direction_mem_plane (i : Fin 2) : direction i ∈ plane :=
  Submodule.subset_span (mem_range_self i)

/-- The inclusion of the vectors of the torus in the tangent space of the cylinder. -/
def lift : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin (3 + 1)) :=
  (modelEquiv 3).toLinearMap ∘ₗ LinearMap.inr ℝ (EuclideanSpace ℝ (Fin 1)) _

/-- The inclusion of the vectors of the torus in the tangent space of the cylinder is injective. -/
theorem lift_injective : Function.Injective lift :=
  (modelEquiv 3).injective.comp LinearMap.inr_injective

/-- The plane of the first two coordinate directions of the torus, in the tangent spaces of the
cylinder. -/
def planeAt : Submodule ℝ (EuclideanSpace ℝ (Fin (3 + 1))) :=
  plane.map lift

/-- The vectors of `planeAt` are the lifts of the vectors of `plane`. -/
theorem mem_planeAt {w : EuclideanSpace ℝ (Fin (3 + 1))} :
    w ∈ planeAt ↔ ∃ u ∈ plane, modelEquiv 3 (0, u) = w :=
  Iff.rfl

/-- A map that fixes the vectors of the torus maps the plane onto itself. -/
theorem mem_planeAt_iff_of_fixed
    {L : EuclideanSpace ℝ (Fin (3 + 1)) → EuclideanSpace ℝ (Fin (3 + 1))}
    (hL : ∀ u, L (modelEquiv 3 (0, u)) = modelEquiv 3 (0, u))
    {w : EuclideanSpace ℝ (Fin (3 + 1))} : w ∈ planeAt ↔ ∃ v ∈ planeAt, L v = w := by
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, ⟨u, hu, rfl⟩, hL u⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, (hL u).symm⟩

/-- The plane in the tangent spaces of the cylinder has dimension two. -/
theorem finrank_planeAt : Module.finrank ℝ planeAt = 2 :=
  (plane.equivMapOfInjective lift lift_injective).finrank_eq.symm.trans finrank_plane

/-- The plane in the tangent spaces of the cylinder is spanned by the two vertical fields. -/
theorem span_vertical (p : Space 3 (FlatTorus 3)) :
    Submodule.span ℝ (range fun i => vertical (direction i) p) = planeAt := by
  rw [planeAt, plane, Submodule.map_span, ← range_comp]
  rfl

/-- A one-sided velocity of a curve that runs in a vertical segment has no component in the
directions of the torus. -/
theorem snd_eq_zero_of_hasMFDerivWithinAt {x : FlatTorus 3} {γ : ℝ → Space 3 (FlatTorus 3)}
    {w : EuclideanSpace ℝ (Fin (3 + 1))} (hγ : γ '' Ici 0 ⊆ cylinderOver {x})
    (hd : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡∂ (3 + 1)) γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)) :
    ((modelEquiv 3).symm w).2 = 0 := by
  have hπ : HasMFDerivAt (𝓡∂ (3 + 1)) (𝓡 3)
      (fun p : Space 3 (FlatTorus 3) => (toProd p).2) (γ 0)
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3))).comp
        (modelEquiv 3).symm.toContinuousLinearMap) :=
    (hasMFDerivAt_snd (I := 𝓡∂ 1) (I' := 𝓡 3) (toProd (γ 0))).comp (γ 0)
      (hasMFDerivAt_toProd (γ 0))
  have hx : ∀ t ∈ Ici (0 : ℝ), (toProd (γ t)).2 = x := fun t ht => hγ ⟨t, ht, rfl⟩
  have hconst : HasMFDerivWithinAt 𝓘(ℝ, ℝ) (𝓡 3) (fun _ : ℝ => x) (Ici 0) 0 _ :=
    (hπ.comp_hasMFDerivWithinAt 0 hd).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t ht => (hx t ht).symm) (hx 0 self_mem_Ici).symm
  have h := (uniqueMDiffOn_iff_uniqueDiffOn.2 (uniqueDiffOn_Ici 0) 0 self_mem_Ici).eq hconst
    (hasMFDerivWithinAt_const x (Ici 0) (0 : ℝ))
  have h1 : ((modelEquiv 3).symm ((1 : ℝ) • w)).2 = 0 := DFunLike.congr_fun h (1 : ℝ)
  rwa [one_smul] at h1

/-- A vector of the torus that is not zero is not a combination of one-sided velocities of curves
that run in a vertical segment. -/
theorem notMem_span_segment (x : FlatTorus 3) (p : Space 3 (FlatTorus 3))
    {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    modelEquiv 3 (0, u) ∉ Submodule.span ℝ {w : EuclideanSpace ℝ (Fin (3 + 1)) |
      ∃ γ : ℝ → Space 3 (FlatTorus 3), γ 0 = p ∧ γ '' Ici 0 ⊆ cylinderOver {x} ∧
        HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ (3 + 1)) γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)} := by
  intro h
  have hle : Submodule.span ℝ {w : EuclideanSpace ℝ (Fin (3 + 1)) |
      ∃ γ : ℝ → Space 3 (FlatTorus 3), γ 0 = p ∧ γ '' Ici 0 ⊆ cylinderOver {x} ∧
        HasMFDerivWithinAt 𝓘(ℝ) (𝓡∂ (3 + 1)) γ (Ici 0) 0 ((1 : ℝ →L[ℝ] ℝ).smulRight w)} ≤
      LinearMap.ker (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 3)) ∘ₗ
        (modelEquiv 3).symm.toLinearMap) := by
    refine Submodule.span_le.2 ?_
    rintro w ⟨γ, -, hγ, hd⟩
    exact snd_eq_zero_of_hasMFDerivWithinAt hγ hd
  have h1 : ((modelEquiv 3).symm (modelEquiv 3 (0, u))).2 = 0 := hle h
  rw [ContinuousLinearEquiv.symm_apply_apply] at h1
  exact hu h1

/-- Around each of its points, a vertical segment is cut out by three coordinates of a chart of the
cylinder. -/
theorem exists_chart_segment (x : FlatTorus 3) {p : Space 3 (FlatTorus 3)}
    (hp : p ∈ cylinderOver {x}) :
    ∃ φ ∈ IsManifold.maximalAtlas (𝓡∂ (3 + 1)) ∞ (Space 3 (FlatTorus 3)), p ∈ φ.source ∧
      ∀ y ∈ φ.source, y ∈ cylinderOver {x} ↔ (φ y).1 1 = 0 ∧ (φ y).1 2 = 0 ∧ (φ y).1 3 = 0 := by
  obtain ⟨φ, hφ, hpφ, hφy⟩ := exists_chart_arc p
  have hpx : (toProd p).2 = x := hp
  exact ⟨φ, hφ, hpφ, fun y hy => hpx ▸ (hφy y hy).2⟩

end AdditionalLemmas.MarkedTorus
