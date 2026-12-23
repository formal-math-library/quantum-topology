/-
A closed curve of a decomposing surface in a component of `R(γ)` is null homologous exactly when it
cuts off a piece that misses the annuli.
-/
import Canon.Lemmas.Checks.Sutured.CurveSides.Component
import Canon.Lemmas.Checks.Sutured.CurveSides.Cut
import Canon.Lemmas.Topology.SuperlevelComponent

/-!
# Null homologous curves in `R(γ)`

Let `V` be a component of `R(γ)` with boundary, that is, one that meets the annuli, and let `C` be a
closed component of the intersection of `V` with a decomposing surface.  The circle `C` is null
homologous in `V` exactly when some component of `V ∖ C` misses the annuli.  So
`Sutured.DecomposingSurface.IsBoundaryCoherent` puts its condition exactly on the null homologous
curves.

## Main results

* `Checks.CurveSides.inclusionHomologyMap_curve_eq_zero_iff`
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold Sutured
open scoped Manifold ContDiff

namespace Checks.CurveSides

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (S : DecomposingSurface γ)

/-- **A closed component `C` of the intersection of a decomposing surface with a component `V` of
`R(γ)` with boundary is null homologous in `V` exactly when it cuts off a piece of `V` that misses
the boundary.** -/
theorem inclusionHomologyMap_curve_eq_zero_iff {v : M}
    (hA : (connectedComponentIn γ.surfaceR v ∩ γ.annuli).Nonempty) {y : M}
    (hy : y ∈ S.carrier ∩ connectedComponentIn γ.surfaceR v)
    (hC : Nonempty
      (connectedComponentIn (S.carrier ∩ connectedComponentIn γ.surfaceR v) y ≃ₜ Circle)) :
    inclusionHomologyMap ℤ (connectedComponentIn γ.surfaceR v)
        (connectedComponentIn (S.carrier ∩ connectedComponentIn γ.surfaceR v) y)
        ((connectedComponentIn_subset _ _).trans inter_subset_right) 1 = 0 ↔
      ∃ w ∈ connectedComponentIn γ.surfaceR v \
          connectedComponentIn (S.carrier ∩ connectedComponentIn γ.surfaceR v) y,
        Disjoint (connectedComponentIn (connectedComponentIn γ.surfaceR v \
          connectedComponentIn (S.carrier ∩ connectedComponentIn γ.surfaceR v) y) w) γ.annuli := by
  have hv : v ∈ γ.surfaceR := by
    by_contra h
    rw [connectedComponentIn_eq_empty h] at hA
    exact not_nonempty_empty (hA.mono inter_subset_left)
  obtain ⟨x, hx⟩ := exists_curve_eq S hy hC
  set V := connectedComponentIn γ.surfaceR v
  set C := connectedComponentIn (S.carrier ∩ V) y
  have hCV : C ⊆ V := (connectedComponentIn_subset _ _).trans inter_subset_right
  obtain ⟨u, hu, hr⟩ : ∃ u : Circle × ℝ → V, IsOpenEmbedding u ∧
      range (fun z => (u (z, 0) : M)) = C := hx ▸ exists_band S hv (hx.trans_subset hCV)
  have : CompactSpace V := compactSpace_component v
  have : PreconnectedSpace V := Subtype.preconnectedSpace isPreconnected_connectedComponentIn
  obtain ⟨μ⟩ : Nonempty (ROrientation ℤ 2 ↥(boundary 2 V)ᶜ) := nonempty_rOrientation_component hv
  obtain ⟨a, haV, haA⟩ := hA
  have hmain := homologyMap_core_eq_zero_iff (isTopologicalManifold_component hv)
    ⟨⟨a, haV⟩, (mem_boundary_component_iff hv _).2 haA⟩ μ hu
  -- the circle and its inclusion
  have hemb : IsEmbedding fun z => (u (z, 0) : M) :=
    IsEmbedding.subtypeVal.comp (hu.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ)))
  let k : Circle ≃ₜ C := hemb.toHomeomorph.trans (Homeomorph.setCongr hr)
  let kc : C(Circle, C) := ⟨k, k.continuous⟩
  have hk : QuasiIso (singularChainMap ℤ kc) :=
    quasiIso_singularChainMap_of_homotopyEquiv ℤ _ k.toHomotopyEquiv fun _ => rfl
  have hiso : IsIso (HomologicalComplex.homologyMap (singularChainMap ℤ kc) 1) :=
    (quasiIsoAt_iff_isIso_homologyMap _ 1).1 inferInstance
  have e : singularChainMap ℤ (core hu.continuous) =
      singularChainMap ℤ kc ≫ inclusionChainMap ℤ V C hCV := by
    rw [inclusionChainMap, ← singularChainMap_comp]
    rfl
  rw [e, HomologicalComplex.homologyMap_comp, Preadditive.IsIso.comp_left_eq_zero] at hmain
  refine hmain.trans ?_
  -- the pieces
  have himg : Subtype.val '' {y : V | ∀ z, u (z, 0) ≠ y} = V \ C := by
    ext q
    rw [← hr]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2, fun ⟨z, hz⟩ => hp z (Subtype.ext hz)⟩
    · rintro ⟨hq, hqC⟩
      exact ⟨⟨q, hq⟩, fun z hz => hqC ⟨z, congrArg Subtype.val hz⟩, rfl⟩
  have hpiece : ∀ w : V, Disjoint (connectedComponentIn {y : V | ∀ z, u (z, 0) ≠ y} w)
      (boundary 2 V) ↔ Disjoint (connectedComponentIn (V \ C) (w : M)) γ.annuli := fun w => by
    rw [← himg, ← IsEmbedding.subtypeVal.image_connectedComponentIn_eq, disjoint_left,
      disjoint_left]
    constructor
    · rintro h _ ⟨q, hq, rfl⟩ hqA
      exact h hq ((mem_boundary_component_iff hv q).2 hqA)
    · exact fun h q hq hqb => h (mem_image_of_mem _ hq) ((mem_boundary_component_iff hv q).1 hqb)
  constructor
  · rintro ⟨w, hw, h⟩
    exact ⟨w, himg ▸ mem_image_of_mem _ (show w ∈ {y : V | ∀ z, u (z, 0) ≠ y} from hw),
      (hpiece w).1 h⟩
  · rintro ⟨w, hw, h⟩
    obtain ⟨q, hq, rfl⟩ := himg.symm ▸ hw
    exact ⟨q, hq, (hpiece q).2 h⟩

end Checks.CurveSides
