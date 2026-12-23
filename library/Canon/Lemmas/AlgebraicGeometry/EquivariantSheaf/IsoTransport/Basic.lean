/-
Isomorphisms of diagrams of graded rings.
-/
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductColimit
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ProductMap

/-!
# Isomorphisms of diagrams of graded rings

A morphism that matches the opens as ordered sets and identifies the rings of functions gives an
isomorphism of the categories of opens and weights, and restriction along it transports modules
and complexes from the target to the source.

## Main definitions and results

* `AlgebraicGeometry.GradedRingDiagram.Map.IsReindexing`: such morphisms, with their products.
* `AlgebraicGeometry.GradedRingDiagram.Map.IsReindexing.transport`: the transport on derived
  categories.
-/

open CategoryTheory CategoryTheory.Linear TensorProduct

noncomputable section

namespace AlgebraicGeometry.GradedRingDiagram

variable {P Q P' Q' : Type} [Preorder P] [Preorder Q] [Preorder P'] [Preorder Q']
  {X : GradedRingDiagram P} {Y : GradedRingDiagram Q} {X' : GradedRingDiagram P'}
  {Y' : GradedRingDiagram Q'}

namespace Map

/-- A morphism matches the opens as ordered sets and identifies the rings of functions. -/
structure IsReindexing (φ : Map X Y) : Prop where
  bijective_app : ∀ U, Function.Bijective (φ.app U)
  bijective_base : Function.Bijective φ.base
  le_of_base_le : ∀ {U V}, φ.base U ≤ φ.base V → U ≤ V

namespace IsReindexing

variable {φ : Map X' X} (hφ : φ.IsReindexing) {ψ : Map Y' Y} (hψ : ψ.IsReindexing)

include hφ hψ in
/-- A product of two such morphisms is one. -/
theorem prodMap : (prodMap φ ψ).IsReindexing where
  bijective_app U := by
    let e := Algebra.TensorProduct.congr (AlgEquiv.ofBijective _ (hφ.bijective_app U.1))
      (AlgEquiv.ofBijective _ (hψ.bijective_app U.2))
    have h : ∀ f, (Map.prodMap φ ψ).app U f = e f := fun f => by
      induction f using TensorProduct.induction_on with
      | zero => exact (map_zero _).trans (map_zero e).symm
      | add f f' hf hf' =>
        exact (map_add _ f f').trans
          ((congrArg₂ (· + ·) hf hf').trans (map_add e f f').symm)
      | tmul a b => exact prodMap_app_tmul φ ψ U a b
    exact (funext h : ⇑((Map.prodMap φ ψ).app U) = e) ▸ e.bijective
  bijective_base := hφ.bijective_base.prodMap hψ.bijective_base
  le_of_base_le h := ⟨hφ.le_of_base_le h.1, hψ.le_of_base_le h.2⟩

/-- The functor of opens and weights. -/
abbrev site : X'.Site ⥤ X.Site :=
  φ.siteFunctor hφ.bijective_app

theorem bijective_site_obj : Function.Bijective hφ.site.obj := by
  refine ⟨fun A B h => ?_, fun B => ?_⟩
  · obtain ⟨U, a⟩ := A
    obtain ⟨V, b⟩ := B
    have h' : (⟨φ.base U, a⟩ : X.Site) = ⟨φ.base V, b⟩ := h
    simp only [Site.mk.injEq] at h'
    obtain rfl := hφ.bijective_base.1 h'.1
    obtain rfl := h'.2
    rfl
  · obtain ⟨U, hU⟩ := hφ.bijective_base.2 B.pos
    exact ⟨⟨U, B.wt⟩, by show (⟨φ.base U, B.wt⟩ : X.Site) = B; rw [hU]⟩

theorem faithful_site : hφ.site.Faithful where
  map_injective {A B f g} h := Subtype.ext <| by
    rw [← φ.siteFunctor_map_app hφ.bijective_app f, ← φ.siteFunctor_map_app hφ.bijective_app g, h]

theorem full_site : hφ.site.Full where
  map_surjective {A B} g := ⟨⟨φ.app B.pos g.1, φ.app_mem_piece g.2.1, fun hn => by
    rw [g.2.2 fun h => hn (hφ.le_of_base_le h)]
    exact map_zero _⟩,
      Subtype.ext ((φ.appEquiv hφ.bijective_app B.pos).symm_apply_apply g.1)⟩

/-- Restriction of modules along the functor of opens and weights. -/
abbrev restriction : X.Modules ⥤ X'.Modules :=
  RightModule.restrict (k := ℂ) hφ.site

/-- **The transport of complexes to the source.** -/
abbrev transport : DerivedCategory X.Modules ⥤ DerivedCategory X'.Modules :=
  hφ.restriction.mapDerivedCategory

end IsReindexing

end Map

end AlgebraicGeometry.GradedRingDiagram

end
