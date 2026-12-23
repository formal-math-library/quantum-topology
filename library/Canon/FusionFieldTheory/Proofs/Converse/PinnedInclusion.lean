/-
Pinned points over a union of path components.
-/
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.PinnedFull
import Canon.Lemmas.CobordismLow.DimensionOne.ComponentInclusion
import Canon.Lemmas.HigherCat.VertexPower

/-!
# Pinned points over a union of path components

When a map of bisimplicial spaces is levelwise the inclusion of a union of path components, a
point of the pinned space of the target whose underlying point and whose marks are in the image
comes from the pinned space of the source.

* `CobordismLow.DualLink.IsComponentInclusion.vertexPower_map`: powers of component inclusions.
* `FusionFieldTheory.exists_mapPoint_pinnedMap_eq`: the lift of a pinned point.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace CobordismLow.DualLink.IsComponentInclusion

/-- A power of a component inclusion by the vertices of a simplex is a component inclusion. -/
theorem vertexPower_map {A X : SSet.{u}} {i : A ⟶ X} (hi : IsComponentInclusion i)
    (a : SimplexCategoryᵒᵖ) : IsComponentInclusion ((vertexPower.obj a).map i) where
  injective l := fun _ _ h => funext fun v => hi.injective l (congrFun h v)
  mem_range := by
    rintro m s v ⟨r, hr⟩
    choose t ht using fun w => hi.mem_range (s w) v ⟨r w, congrFun hr w⟩
    exact ⟨t, funext ht⟩

/-- An injection of sets gives a component inclusion of discrete simplicial sets. -/
theorem discrete_map {I J : Type u} {f : I → J} (hf : Function.Injective f) :
    IsComponentInclusion (discrete.map (↾f)) where
  injective _ := hf
  mem_range := by
    rintro m s v ⟨r, hr⟩
    exact ⟨r, hr⟩

end CobordismLow.DualLink.IsComponentInclusion

namespace FusionFieldTheory

open CobordismLow.DualLink

/-- A pinned point of the target of a component inclusion whose underlying point and whose marks
are in the image is the image of a pinned point. -/
theorem exists_mapPoint_pinnedMap_eq {Y Y' : SimplicialObject (SimplicialObject SSet.{u})}
    (φ : Y ⟶ Y') (hφ : ∀ a b, IsComponentInclusion ((φ.app a).app b)) {N : ℕ}
    (e : levelPoint (pinned Y') N) (h : mapPoint (pinnedι Y') e ∈ Set.range (mapPoint φ))
    (hm : ∀ i, marksOf e i ∈ Set.range (mapPoint φ)) :
    ∃ e' : levelPoint (pinned Y) N, mapPoint (pinnedMap φ) e' = e := by
  obtain ⟨x, hx⟩ := h
  choose y hy using hm
  obtain ⟨ψ, hψ⟩ := (hφ (op ⦋N⦌) (op ⦋0⦌)).exists_lift_hoPullback
    (((IsComponentInclusion.discrete_map ((hφ (op ⦋0⦌) (op ⦋0⦌)).injective (op ⦋0⦌))))
      |>.vertexPower_map (op ⦋N⦌))
    ((hφ (op ⦋0⦌) (op ⦋0⦌)).vertexPower_map (op ⦋N⦌))
    (congrArg (fun t => (t.app (op ⦋N⦌)).app (op ⦋0⦌)) (vertexLeg_naturality φ))
    (congrArg (fun t => (t.app (op ⦋N⦌)).app (op ⦋0⦌)) (markLeg_naturality φ))
    (SSet.const e : (Δ[0] : SSet.{u}) ⟶ _)
    (fun t => ⟨x, hx.trans (congrArg _ (const_app_vertex e t)).symm⟩)
    (fun t => ⟨y, (funext hy).trans (congrArg _ (const_app_vertex e t)).symm⟩)
  exact ⟨ψ.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 _)),
    (congrArg (fun g => g.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) hψ).trans
      (const_app_vertex e _)⟩

end FusionFieldTheory
