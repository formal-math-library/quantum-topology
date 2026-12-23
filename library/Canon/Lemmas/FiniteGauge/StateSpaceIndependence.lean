/-
The state space of the cylinder state sum does not depend on the triangulation of the surface.
-/
import Canon.Lemmas.FiniteGauge.CylinderCount
import Canon.Lemmas.FiniteGauge.SectionsColouring
import Canon.Lemmas.FiniteGauge.TransgressionIndependence
import Canon.Lemmas.Triangulation.HomologyVanishing

/-!
# The state space of a closed surface does not depend on the triangulation

The image of the normalised state sum of a triangulated cylinder over a triangulated closed
oriented surface is isomorphic to the space of sections of the transgression line bundle, and
this line bundle depends only on the fundamental class of the oriented triangulation.  So two
oriented triangulations of a surface with the same fundamental class, with any triangulated
cylinders over them, have isomorphic state spaces.

* `ModuleCat.sectionsSubmoduleEquivOfIso`: an isomorphism of functors to modules identifies
  their spaces of sections.
* `FiniteGauge.nonempty_range_stateSum_linearEquiv_of_fundamentalClass_eq`: the images of the
  cylinder state sums of two oriented triangulations with the same fundamental class are
  isomorphic.
-/

universe u v w

open CategoryTheory

namespace ModuleCat

variable {k : Type*} [Field k] {J : Type*} [Category J] {F G : J ⥤ ModuleCat.{w} k}

/-- An isomorphism of functors to modules identifies their spaces of sections: a section goes
to the family of the images of its values. -/
noncomputable def sectionsSubmoduleEquivOfIso (α : F ≅ G) :
    sectionsSubmodule F ≃ₗ[k] sectionsSubmodule G where
  toFun s := ⟨fun j => (α.hom.app j).hom (s.1 j), (mem_sectionsSubmodule_iff G _).mpr
    fun {j j'} f => by
      have h1 := (mem_sectionsSubmodule_iff F s.1).mp s.2 f
      have h2 := congrArg (fun φ => φ.hom (s.1 j)) (α.hom.naturality f)
      change (G.map f).hom ((α.hom.app j).hom (s.1 j)) = (α.hom.app j').hom (s.1 j')
      rw [← h1]
      exact h2.symm⟩
  map_add' s t := Subtype.ext (funext fun j => map_add _ _ _)
  map_smul' c s := Subtype.ext (funext fun j => map_smul _ _ _)
  invFun s := ⟨fun j => (α.inv.app j).hom (s.1 j), (mem_sectionsSubmodule_iff F _).mpr
    fun {j j'} f => by
      have h1 := (mem_sectionsSubmodule_iff G s.1).mp s.2 f
      have h2 := congrArg (fun φ => φ.hom (s.1 j)) (α.inv.naturality f)
      change (F.map f).hom ((α.inv.app j).hom (s.1 j)) = (α.inv.app j').hom (s.1 j')
      rw [← h1]
      exact h2.symm⟩
  left_inv s := Subtype.ext (funext fun j =>
    congrArg (fun φ => φ.hom (s.1 j)) (α.hom_inv_id_app j))
  right_inv s := Subtype.ext (funext fun j =>
    congrArg (fun φ => φ.hom (s.1 j)) (α.inv_hom_id_app j))

end ModuleCat

namespace FiniteGauge

open PrincipalBundleB in
/-- **The state space of a closed oriented surface does not depend on the triangulation.**  Let
`ω` be a `3`-cocycle of a finite group, and let `o`, `o'` be orientations of two triangulations
of a surface with the same fundamental class.  Then the images of the normalised state sums of
any two triangulated cylinders over the two triangulations are isomorphic vector spaces: both
are the sections of the transgression line bundle of the oriented surface. -/
theorem nonempty_range_stateSum_linearEquiv_of_fundamentalClass_eq {G : Type v} [Group G]
    [Finite G] {ω : G → G → G → Circle} (hω : groupCohomology.IsMulCocycle₃B ω) {S : Type u}
    [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {T T' : TriangulationB S}
    (o : T.Orientation 2) (o' : T'.Orientation 2)
    (h : T.fundamentalClass o = T'.fundamentalClass o') (C : T.Cylinder) (ε : C.Orientation o)
    (C' : T'.Cylinder) (ε' : C'.Orientation o') :
    Nonempty (LinearMap.range (C.stateSum ε ω) ≃ₗ[ℂ] LinearMap.range (C'.stateSum ε' ω)) := by
  obtain ⟨α⟩ := nonempty_transgressionLineBundle_iso_of_fundamentalClass_eq hω o o' h
  obtain ⟨e⟩ := nonempty_range_linearEquiv_sections hω o _
    (C.stateSum_apply_colouring (fun s hs => T.card_le_of_chartedSpace hs) ε hω)
  obtain ⟨e'⟩ := nonempty_range_linearEquiv_sections hω o' _
    (C'.stateSum_apply_colouring (fun s hs => T'.card_le_of_chartedSpace hs) ε' hω)
  have β : transgression ω o ≅ transgression ω o' :=
    Functor.isoWhiskerRight α (forget₂ HermitianSpace (ModuleCat ℂ))
  exact ⟨e.trans ((ModuleCat.sectionsSubmoduleEquivOfIso β).trans e'.symm)⟩

end FiniteGauge
