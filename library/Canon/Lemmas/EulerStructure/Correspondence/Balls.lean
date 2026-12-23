/-
One-cycles carried by disjoint balls bound.
-/
import Canon.Lemmas.EulerStructure.Correspondence.Carried

/-!
# Cycles carried by balls

A subset which meets every component of a locally connected space in the interior of an embedded
ball is contracted, in the space, to one point in each component.  So its one-cycles bound.

## Main results

* `AlgebraicTopology.mem_range_of_mem_carriedChains_of_balls`: one-cycles carried by balls bound.
-/

universe u

open CategoryTheory Set Topology

noncomputable section

namespace AlgebraicTopology

variable {X Y D : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace D]

/-- A map which is homotopic to one through a totally disconnected space sends one-cycles to
boundaries. -/
theorem map_mem_range_of_homotopic [TotallyDisconnectedSpace D] {f : C(Y, X)} {h : C(Y, D)}
    {g : C(D, X)} (hf : f.Homotopic (g.comp h)) {c : (intChains Y).X 1}
    (hc : ((intChains Y).d 1 0).hom c = 0) :
    ((((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)).f 1).hom c ∈
        LinearMap.range ((intChains X).d 2 1).hom := by
  obtain ⟨z, rfl⟩ := Torsion.exists_cycle_of_d_eq_zero _ 0 c hc
  let F := ((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f)
  have h0 : HomologicalComplex.homologyMap F 1 = 0 := by
    have h1 : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom f) = 0 := by
      refine (singularHomologyFunctor_map_eq_of_homotopic (f := TopCat.ofHom f)
        (g := TopCat.ofHom h ≫ TopCat.ofHom g) _ 1 hf).trans ?_
      rw [Functor.map_comp, (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
        (ModuleCat.{u} ℤ) 1 (ModuleCat.of ℤ (ULift.{u} ℤ)) (TopCat.of D) one_ne_zero).eq_zero_of_tgt
          (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj _).map (TopCat.ofHom h)),
        Limits.zero_comp]
    exact h1
  have h2 : ((intChains X).homologyπ 1).hom ((HomologicalComplex.cyclesMap F 1).hom z) = 0 := by
    have h3 := congrArg (fun φ => φ.hom z) (HomologicalComplex.homologyπ_naturality F 1)
    rw [h0] at h3
    exact h3.symm
  rw [Torsion.homologyπ_eq_zero_iff] at h2
  have h4 := congrArg (fun φ => φ.hom z) (HomologicalComplex.cyclesMap_i F 1)
  have h5 : ((intChains X).iCycles 1).hom ((HomologicalComplex.cyclesMap F 1).hom z) =
      (F.f 1).hom (((intChains Y).iCycles 1).hom z) := h4
  rwa [h5] at h2

/-- **One-cycles carried by balls bound**, if the balls lie in different components. -/
theorem mem_range_of_mem_carriedChains_of_balls {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [LocallyConnectedSpace X] {B : Set X}
    (hB : ∀ x : X, ∃ φ : Metric.closedBall (0 : E) 1 → X, IsEmbedding φ ∧
      B ∩ connectedComponent x = interior (range φ)) {c : (intChains X).X 1}
    (h : c ∈ carriedChains B 1) (hc : ((intChains X).d 1 0).hom c = 0) :
    c ∈ LinearMap.range ((intChains X).d 2 1).hom := by
  choose φ hφ hφB using hB
  -- the ball in the component of a point of `B`, and the point in this ball
  let r : ConnectedComponents X → X := Function.surjInv ConnectedComponents.surjective_coe
  have hr : ∀ a, (r a : ConnectedComponents X) = a :=
    Function.surjInv_eq ConnectedComponents.surjective_coe
  have hψ : ∀ y : B, ∃ z, φ (r (y : X)) z = y := fun y => by
    have h1 : (y : X) ∈ interior (range (φ (r (y : X)))) :=
      (hφB _).le ⟨y.2, ConnectedComponents.coe_eq_coe'.1 (hr _).symm⟩
    exact mem_range.1 (interior_subset h1)
  choose ψ hψ using hψ
  have hloc : ∀ y₀ : B, ∀ᶠ y : B in 𝓝 y₀, ((y : X) : ConnectedComponents X) = (y₀ : X) := fun y₀ =>
    (ConnectedComponents.continuous_coe.comp continuous_subtype_val).continuousAt
      ((isOpen_discrete {((y₀ : X) : ConnectedComponents X)}).mem_nhds rfl)
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun y₀ => by
    rw [(hφ (r (y₀ : X))).isInducing.continuousAt_iff]
    refine continuous_subtype_val.continuousAt.congr ?_
    filter_upwards [hloc y₀] with y hy
    rw [Function.comp_apply, ← hy, hψ]
  let S : unitInterval × Metric.closedBall (0 : E) 1 → Metric.closedBall (0 : E) 1 := fun z =>
    ⟨(1 - z.1 : ℝ) • (z.2 : E), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 z.1.2.2)]
      exact mul_le_one₀ (sub_le_self _ z.1.2.1) (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2.2)⟩
  have hS : Continuous S := by fun_prop
  have hH : Continuous fun z : unitInterval × B => φ (r (z.2 : X)) (S (z.1, ψ z.2)) := by
    refine continuous_iff_continuousAt.2 fun z₀ => ?_
    have h1 : Continuous fun z : unitInterval × B => φ (r (z₀.2 : X)) (S (z.1, ψ z.2)) :=
      (hφ _).continuous.comp (by fun_prop)
    refine h1.continuousAt.congr ?_
    filter_upwards [continuous_snd.continuousAt.eventually (hloc z₀.2)] with z hz
    rw [hz]
  let g : C(ConnectedComponents X, X) :=
    ⟨fun a => φ (r a) ⟨0, by simp⟩, continuous_of_discreteTopology⟩
  let p : C(B, ConnectedComponents X) :=
    ⟨fun y => (y : X), ConnectedComponents.continuous_coe.comp continuous_subtype_val⟩
  let H : ContinuousMap.Homotopy (⟨Subtype.val, continuous_subtype_val⟩ : C(B, X)) (g.comp p) :=
    { toFun := fun z => φ (r (z.2 : X)) (S (z.1, ψ z.2))
      continuous_toFun := hH
      map_zero_left := fun y => by
        have h1 : S (0, ψ y) = ψ y := Subtype.ext (by simp [S])
        rw [h1, hψ]
        rfl
      map_one_left := fun y => by
        have h1 : S (1, ψ y) = ⟨0, by simp⟩ := Subtype.ext (by simp [S])
        rw [h1]
        rfl }
  obtain ⟨ζ, rfl⟩ := h
  refine map_mem_range_of_homotopic ⟨H⟩ (carriedChains_map_injective B 0 ?_)
  have h := (((singularChainComplexFunctor (ModuleCat.{u} ℤ)).obj
    (ModuleCat.of ℤ (ULift.{u} ℤ))).map (TopCat.ofHom
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥B, X)))).comm 1 0
  rw [map_zero]
  exact (congrArg (fun f => f.hom ζ) h).symm.trans hc

end AlgebraicTopology
