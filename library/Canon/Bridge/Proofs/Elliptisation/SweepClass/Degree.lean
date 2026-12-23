/-
Maps of the three-sphere that carry a class.
-/
import Canon.Other.Proofs.Lemmas.Manifold.FundamentalCycle.Propagation
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalChains

/-!
# Maps of the three-sphere that carry a class

A map `g` of the 3-sphere carries a class at a point `y` when the image of some 3-cycle is not
null modulo the chains that miss `y`.  For closed manifolds this is the statement that the degree
of `g` is not zero.  It is kept under homotopy, excludes null-homotopic maps and does not depend on
the point.  It is also kept under composition with a map that is a local homeomorphism at a point
whose image has no other preimage, as is the map that collapses the pieces cut off by a surgery.

## Main results

* `Elliptisation.CarriesClass.of_homotopic`, `Elliptisation.CarriesClass.not_nullhomotopic`.
* `Elliptisation.CarriesClass.comp`: composition with such a map.
* `Elliptisation.CarriesClass.of_preconnected`: change of the point.
-/

noncomputable section

open Set Topology Canon
open scoped Manifold

namespace Elliptisation

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- A map of the 3-sphere carries a class at `y`: the image of some 3-cycle is not null modulo
the chains that miss `y`. -/
def CarriesClass (g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X)) (y : X) : Prop :=
  ∃ w : singularChains (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3, singularBoundary
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2 w = 0 ∧
    ¬ IsNullAway {y} (pushChain g 3 w)

/-- Homotopic maps carry the same classes. -/
theorem CarriesClass.of_homotopic {g g' : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X)} {y :
    X} (h : CarriesClass g y)
    (hg : g.Homotopic g') : CarriesClass g' y := by
  obtain ⟨w, hw, hn⟩ := h
  refine ⟨w, hw, fun hn' => hn ?_⟩
  obtain ⟨a, ha⟩ := exists_boundary_eq_sub_of_homotopic hg hw
  rw [← sub_add_cancel (pushChain g 3 w) (pushChain g' 3 w), ← ha]
  exact (isNullAway_boundary a).add hn'

/-- A constant map sends every 3-chain to a boundary, as a constant 3-simplex is the boundary of
a constant 4-simplex. -/
theorem exists_boundary_eq_pushChain_const (c : Y) (z : singularChains X 3) :
    ∃ a, singularBoundary Y 3 a = pushChain (ContinuousMap.const X c) 3 z := by
  let k : SingularSimplex Y 3 := ContinuousMap.const _ c
  let k' : SingularSimplex Y 4 := ContinuousMap.const _ c
  have hk : singularBoundary Y 3 k'.toChain = k.toChain := by
    rw [singularBoundary_toChain]
    show ∑ i : Fin 5, (-1 : ℤ) ^ (i : ℕ) • k.toChain = k.toChain
    simp [Fin.sum_univ_five]
  refine ⟨evalChain (fun _ : SingularSimplex X 3 => k'.toChain) z, ?_⟩
  refine DFunLike.congr_fun (singularChains_addHom_ext
    (f := (singularBoundary Y 3).comp (evalChain fun _ => k'.toChain))
    (g := pushChain (ContinuousMap.const X c) 3) fun σ => ?_) z
  rw [AddMonoidHom.comp_apply, evalChain_toChain, hk, pushChain_toChain]
  rfl

/-- A map that carries a class is not null-homotopic. -/
theorem CarriesClass.not_nullhomotopic {g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X)} {y
    : X} (h : CarriesClass g y) :
    ¬ g.Nullhomotopic := by
  rintro ⟨c, hc⟩
  obtain ⟨w, -, hn⟩ := h.of_homotopic hc
  obtain ⟨a, ha⟩ := exists_boundary_eq_pushChain_const c w
  exact hn (ha ▸ isNullAway_boundary a)

/-- Pushed along a map that is an open embedding near `y` and sends no other point to the image
of `y`, a cycle that is not null away from `y` is not null away from the image. -/
theorem isNullAway_of_pushChain_isOpenEmbedding [T1Space X] [T1Space Y] {c : C(X, Y)} {y : X}
    {U : Set X} (hU : IsOpen U) (hyU : y ∈ U) (hc : IsOpenEmbedding (U.domRestrict c))
    (hy : ∀ x, c x = c y → x = y) {n : ℕ} {z : singularChains X n} (hz : IsCycleAway {y} z)
    (h : IsNullAway {c y} (pushChain c n z)) : IsNullAway {y} z := by
  have hm : MapsTo c ({y} : Set X)ᶜ ({c y} : Set Y)ᶜ := fun x hx h' => hx (hy x h')
  obtain ⟨z', hz', hsub⟩ := exists_pushChain_isNullAway_sub (U := U) isClosed_singleton
    (singleton_subset_iff.2 (hU.interior_eq.symm ▸ hyU)) hz
  -- the part in `U`, read in the image of `U`
  set V := range (U.domRestrict c)
  let e : U ≃ₜ V := hc.toIsEmbedding.toHomeomorph
  have he : (subtypeInclusion V).comp (e : C(U, V)) = c.comp (subtypeInclusion U) :=
    ContinuousMap.ext fun _ => rfl
  have hcV : ({c y} : Set Y) ⊆ interior V := by
    rw [hc.isOpen_range.interior_eq, singleton_subset_iff]
    exact ⟨⟨y, hyU⟩, rfl⟩
  have hVnull : IsNullAway (((↑) : V → Y) ⁻¹' {c y}) (pushChain (e : C(U, V)) n z') := by
    refine IsNullAway.of_pushChain isClosed_singleton hcV
      (hz'.pushChain (e : C(U, V)) fun x hx hx' => hx (hy x hx')) ?_
    rw [← pushChain_comp, he, pushChain_comp]
    have := h.sub (hsub.pushChain c hm)
    rwa [map_sub, sub_sub_cancel] at this
  have hUnull : IsNullAway (((↑) : U → X) ⁻¹' {y}) z' := by
    have := hVnull.pushChain (e.symm : C(V, U)) (B := ((↑) : U → X) ⁻¹' {y}) fun v hv hv' => by
      refine hv ?_
      have h1 : (e (e.symm v) : Y) = c (e.symm v : X) := rfl
      rw [e.apply_symm_apply, show ((e.symm v : U) : X) = y from hv'] at h1
      exact h1
    rwa [← pushChain_comp, show (e.symm : C(V, U)).comp (e : C(U, V)) = ContinuousMap.id U from
      ContinuousMap.ext e.symm_apply_apply, pushChain_id] at this
  have := hsub.add (hUnull.pushChain (subtypeInclusion U) (B := {y}) fun x hx hx' => hx hx')
  rwa [sub_add_cancel] at this

/-- Composition with a map that is an open embedding near `y` and sends no other point to the
image of `y` keeps the class. -/
theorem CarriesClass.comp [T1Space X] [T1Space Y] {g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin
    4)) 1, X)} {y : X} (h : CarriesClass g y)
    {c : C(X, Y)} {U : Set X} (hU : IsOpen U) (hyU : y ∈ U)
    (hc : IsOpenEmbedding (U.domRestrict c)) (hy : ∀ x, c x = c y → x = y) :
    CarriesClass (c.comp g) (c y) := by
  obtain ⟨w, hw, hn⟩ := h
  refine ⟨w, hw, fun hn' => hn ?_⟩
  rw [pushChain_comp] at hn'
  refine isNullAway_of_pushChain_isOpenEmbedding hU hyU hc hy ?_ hn'
  rw [isCycleAway_succ, ← pushChain_singularBoundary, hw, map_zero]
  exact zero_mem _

/-- On a connected 3-manifold the point does not matter. -/
theorem CarriesClass.of_preconnected [T2Space X] [PreconnectedSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4))
        1, X)} {y : X} (h : CarriesClass g y)
    (y' : X) : CarriesClass g y' := by
  obtain ⟨w, hw, hn⟩ := h
  refine ⟨w, hw, fun hn' => hn (IsNullAway.of_preconnected (m := 2) ?_ hn' y)⟩
  exact isSingularCycle_succ.2 (by rw [← pushChain_singularBoundary, hw, map_zero])

end Elliptisation

end
