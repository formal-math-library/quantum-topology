/-
The local sign of an oriented smoothing of the boundary of a 4-manifold.
-/
import Canon.Bridge.Proofs.ShadowStateSum.Boundary.SmoothingUnique
import Canon.Lemmas.Export.LocalDegreeSign
import Canon.Lemmas.FiniteTypeFoundations.Capping.LocalSign
import Canon.Lemmas.Manifold3.OrientedRegluingSign

/-!
# Local signs of smoothings

A homeomorphism of oriented 3-manifolds preserves orientation if it carries one positive map in
every open set to a positive map.  A smoothing of the boundary of an oriented 4-manifold is a
positive map on every positively listed tetrahedron.

## Main results

* `FurtherTheorems.ShadowExistence.homeomorphPreserves_of_positive`.
* `FurtherTheorems.ShadowExistence.hasLocalSign_of_isBoundarySmoothing`.
-/

open Set Filter Topology Function Module Geometry Geometry.SimplicialComplex
open Geometry.SimplicialComplex.Orientation (simplexPoint)
open scoped Manifold

noncomputable section

namespace FurtherTheorems.ShadowExistence

variable {N N' : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) 1 N] [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N']
  [IsManifold (𝓡 3) 1 N'] {o : Manifold.Orientation (𝓡 3) N} {o' : Manifold.Orientation (𝓡 3) N'}

/-- A homeomorphism preserves orientation if every open set has a point at which it carries some
positive map to a positive map. -/
theorem homeomorphPreserves_of_positive {Φ : N ≃ₜ N'} {V : Set (EuclideanSpace ℝ (Fin 3))}
    (hV : IsOpen V)
    (hΦ : ∀ O : Set N, IsOpen O → O.Nonempty → ∃ φ : EuclideanSpace ℝ (Fin 3) → N, ∃ v ∈ V,
      ContinuousOn φ V ∧ InjOn φ V ∧ φ v ∈ O ∧ o.HasLocalSign φ v 1 ∧
        o'.HasLocalSign (Φ ∘ φ) v 1) : o.HomeomorphPreserves o' Φ := by
  refine FiniteTypeFoundations.homeomorphPreserves_of_hasLocalSign fun U f hU hc hi y hy hs => ?_
  have hc' : ContinuousOn (Φ ∘ f) U := Φ.continuous.comp_continuousOn hc
  have hi' : InjOn (Φ ∘ f) U := fun a ha b hb e => hi ha hb (Φ.injective e)
  obtain ⟨s, hs'⟩ := Manifold.Orientation.exists_hasLocalSign (by norm_num) o' hU hc' hi' hy
  obtain ⟨z, hz, ⟨φ, v, hv, hφc, hφi, hvz, h1, h2⟩, h3, h4⟩ :=
    Manifold3.exists_mem_preimage_of_dense hU hc hi hy
      (W := {x | ∃ φ : EuclideanSpace ℝ (Fin 3) → N, ∃ v ∈ V, ContinuousOn φ V ∧ InjOn φ V ∧
        φ v = x ∧ o.HasLocalSign φ v 1 ∧ o'.HasLocalSign (Φ ∘ φ) v 1})
      (dense_iff_inter_open.2 fun O hO hne => by
        obtain ⟨φ, v, hv, hc, hi, hvO, h⟩ := hΦ O hO hne
        exact ⟨φ v, hvO, φ, v, hv, hc, hi, rfl, h⟩)
      ((hs.eventually hU hc hi hy).and (hs'.eventually hU hc' hi' hy))
  obtain ⟨W, T, hW, hzW, hTc, hTi, hTV, rfl, hφT⟩ :=
    FiniteTypeFoundations.exists_transition hU hc hi hz
      (Export.isOpenEmbedding_restrict_of_injOn
        (fun x => ⟨OpenPartialHomeomorph.refl _, mem_univ x⟩)
        (fun x => ⟨chartAt _ x, mem_chart_source _ x⟩) hV hφc hφi) hv hvz.symm
  have hT : IsOrientationPreservingAt T z :=
    FiniteTypeFoundations.isOrientationPreservingAt_of_hasLocalSign hW hTc hTi hTV hzW hφc hφi
      h1 (h3.congr hφT.symm)
  have hΦT : (Φ ∘ φ) ∘ T =ᶠ[𝓝 z] Φ ∘ f := hφT.mono fun w hw => congrArg Φ hw
  exact ((FiniteTypeFoundations.hasLocalSign_comp h2 hT).congr hΦT).unique hU hc' hi' hz h4 ▸ hs'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {W : SimplicialComplex ℝ E} {oW : W.Orientation 4} {h : (W.boundary 4).space ≃ₜ N}

/-- **The sign of a smoothing.**  A smoothing, read in positively changed coordinates of a boundary
tetrahedron whose listing is positive, has local sign one. -/
theorem hasLocalSign_of_isBoundarySmoothing (hs : oW.IsBoundarySmoothing h o) {a : E}
    {u : Fin 4 → E} (hu : (W.boundary 4).IsOrderedFace u)
    (hau : oW.toFun (Fin.cons a u : Fin 5 → E) = 1) {a₀ v₀ : EuclideanSpace ℝ (Fin 3)}
    {L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : 0 < LinearMap.det L.toLinearMap)
    (hv₀ : ∀ᶠ v in 𝓝 (a₀ + L v₀), simplexPoint u v ∈ convexHull ℝ (range u))
    {f : EuclideanSpace ℝ (Fin 3) → N}
    (hf : ∀ᶠ v in 𝓝 v₀, ∀ y : (W.boundary 4).space,
      (y : E) = simplexPoint u (a₀ + L v) → f v = h y) : o.HasLocalSign f v₀ 1 := by
  classical
  have hsub : ∀ v, simplexPoint u v ∈ convexHull ℝ (range u) →
      simplexPoint u v ∈ (W.boundary 4).space := fun v hv =>
    (W.boundary 4).convexHull_subset_space hu.2 (by simpa using hv)
  let x : (W.boundary 4).space := ⟨_, hsub _ hv₀.self_of_nhds⟩
  have ha : W.IsOrderedFace (Fin.cons a u : Fin 5 → E) := by_contra fun hn => by
    rw [oW.toFun_eq_zero _ hn] at hau
    exact zero_ne_one hau
  obtain ⟨G, T, hG, hGy, hTo⟩ := hs.exists_read hu ha hv₀ (x := x) rfl
  rw [if_pos hau] at hTo
  -- the smoothing on the tetrahedron
  let k : EuclideanSpace ℝ (Fin 3) → N := fun v =>
    if hv : simplexPoint u v ∈ (W.boundary 4).space then h ⟨_, hv⟩ else h x
  have hk : ∀ v (hv : simplexPoint u v ∈ (W.boundary 4).space), k v = h ⟨_, hv⟩ := fun v hv =>
    dif_pos hv
  have hkx : k (a₀ + L v₀) = h x := hk _ x.2
  have h1 : o.HasLocalSign k (a₀ + L v₀) 1 := by
    refine ⟨T.toLinearEquiv, Or.inl ⟨rfl, ?_⟩, ?_⟩
    · rw [hkx, ← hTo, Basis.orientation_map, Basis.orientation_reindex]
      rfl
    · obtain ⟨K, S, hS, hKS⟩ := hG.exists_lipschitzOnWith
      refine (isOrientationPreservingAt_of_hasFDerivAt_id (g := fun v => T.symm (G v))
        ((T.symm.hasFDerivAt.comp _ hG.hasFDerivAt).congr_fderiv ?_) ?_).congr ?_
      · ext v
        simp
      · filter_upwards [eventually_mem_nhds_iff.2 hS] with v hv
        exact T.symm.continuous.continuousAt.comp (hKS.continuousOn.continuousAt hv)
      · filter_upwards [hv₀, hGy] with v hv hvG
        rw [hkx, hk v (hsub v hv), (hvG ⟨_, hsub v hv⟩ rfl).2]
        rfl
  let L' := (L.toLinearMap.equivOfDetNeZero hL.ne').toContinuousLinearEquiv
  have h2 : o.HasLocalSign (fun v => k (L' v + a₀)) v₀ (1 * 1) :=
    Manifold.Orientation.HasLocalSign.comp_linear_add L' a₀ (Or.inl ⟨rfl, hL⟩)
      (add_comm a₀ (L v₀) ▸ h1)
  rw [one_mul] at h2
  refine h2.congr ?_
  filter_upwards [hf, (continuous_const.add L.continuous).continuousAt.eventually hv₀] with v hv hv'
  exact (congrArg k (add_comm _ _)).trans
    ((hk _ (hsub _ hv')).trans (hv ⟨_, hsub _ hv'⟩ rfl).symm)

end FurtherTheorems.ShadowExistence
