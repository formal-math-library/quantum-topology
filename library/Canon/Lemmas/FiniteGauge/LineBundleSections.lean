/-
The sections of the line bundle of a group 3-cocycle over the bundles on a surface.
-/
import Canon.Lemmas.FiniteGauge.LineBundle
import Canon.Lemmas.FiniteGauge.SectionsEquivalence

/-!
# The sections of the line bundle of a cocycle

On a space with an oriented triangulation all of whose singular `3`-cycles are boundaries, the
line bundle of a group `3`-cocycle over the principal bundles, for a base cycle homologous to
the cycle of the triangulation, is naturally isomorphic to the lattice line bundle
(`FiniteGauge.lineBundleRebaseIso`, `FiniteGauge.lineBundleIso`).  So the two bundles have
isomorphic spaces of sections, and the descriptions of the sections of the lattice line bundle
by the flat colourings of the triangulation and, along an equivalence of groupoids, by twisted
functions hold for the line bundle.

## Main results

* `ModuleCat.nonempty_sectionsSubmodule_linearEquiv_of_iso`: naturally isomorphic functors to
  modules have isomorphic spaces of sections.
* `FiniteGauge.PrincipalBundleB.nonempty_range_linearEquiv_sections_lineBundle`: the image of an
  averaging projector on the functions of the flat colourings is the space of sections.
* `FiniteGauge.PrincipalBundleB.exists_circle_linearMap_range_lineBundle`: along an equivalence
  of groupoids, the image is a space of functions twisted by scalars of the circle.
-/

universe u v w

open CategoryTheory AlgebraicTopology

namespace ModuleCat

variable {R : Type*} [Ring R] {J : Type*} [Category J]

/-- Naturally isomorphic functors to modules have isomorphic modules of sections: a natural
isomorphism carries sections to sections. -/
theorem nonempty_sectionsSubmodule_linearEquiv_of_iso {F G : J ⥤ ModuleCat.{w} R} (η : F ≅ G) :
    Nonempty (sectionsSubmodule F ≃ₗ[R] sectionsSubmodule G) := by
  have key : ∀ {F G : J ⥤ ModuleCat.{w} R} (η : F ⟶ G) (s : sectionsSubmodule F),
      (fun j => (η.app j).hom (s.1 j)) ∈ sectionsSubmodule G := by
    intro F G η s j j' f
    change (G.map f).hom ((η.app j).hom (s.1 j)) = (η.app j').hom (s.1 j')
    rw [← show (F.map f).hom (s.1 j) = s.1 j' from s.2 f, ← LinearMap.comp_apply,
      ← LinearMap.comp_apply, ← ModuleCat.hom_comp, ← ModuleCat.hom_comp, η.naturality]
  exact ⟨
    { toFun := fun s => ⟨fun j => (η.hom.app j).hom (s.1 j), key η.hom s⟩
      map_add' := fun s t => Subtype.ext (funext fun j => map_add _ _ _)
      map_smul' := fun c s => Subtype.ext (funext fun j => map_smul _ _ _)
      invFun := fun s => ⟨fun j => (η.inv.app j).hom (s.1 j), key η.inv s⟩
      left_inv := fun s => Subtype.ext (funext fun j => by
        change (η.inv.app j).hom ((η.hom.app j).hom (s.1 j)) = s.1 j
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.hom_inv_id_app]
        rfl)
      right_inv := fun s => Subtype.ext (funext fun j => by
        change (η.hom.app j).hom ((η.inv.app j).hom (s.1 j)) = s.1 j
        rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Iso.inv_hom_id_app]
        rfl) }⟩

end ModuleCat

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {D : Type*} [Category D]

/-- **The image of the projector and the sections of the line bundle of a cocycle.**  Let `T` be
a triangulation of `X` oriented by `o` in dimension `2`, all singular `3`-cycles of `X` being
boundaries, `Γ` a finite group, `ω` a circle-valued `3`-cocycle of `Γ` and `Z` a linear
endomorphism of the functions on the flat colourings of `T` that averages over the points over
the vertices as in `nonempty_range_linearEquiv_sections`.  Then the image of `Z` is isomorphic
to the space of sections of the line bundle of `ω`, for every base cycle `y₀` to which the
cycle of the triangulation is homologous. -/
theorem nonempty_range_linearEquiv_sections_lineBundle [Finite Γ] {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) {T : TriangulationB X} (o : T.Orientation 2)
    (h3 : ∀ z : singularChain X 3, singularChainBoundary X 3 z = 0 →
      ∃ c : singularChain X 4, singularChainBoundary X 4 c = z)
    {y₀ : singularChain X 2} [Fact (singularChainBoundary X 2 y₀ = 0)]
    (h : o.cycle (ContinuousMap.id X) ∈ homologousChains y₀)
    (Z : (T.FlatColouring Γ → ℂ) →ₗ[ℂ] (T.FlatColouring Γ → ℂ))
    (hZ : ∀ (f : T.FlatColouring Γ → ℂ) (P : PrincipalBundleB Γ X)
      (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}),
      Z f (P.colouring T t) = (Nat.card Γ : ℂ)⁻¹ ^ T.numVertices *
        ∑ᶠ t' : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)},
          (P.framingPhase ω o t' t : ℂ) * f (P.colouring T t')) :
    Nonempty (LinearMap.range Z ≃ₗ[ℂ] ModuleCat.sectionsSubmodule
      (cycleLineBundle ω hω y₀ ⋙ forget₂ HermitianSpace (ModuleCat ℂ))) := by
  obtain ⟨e⟩ := nonempty_range_linearEquiv_sections hω o Z hZ
  obtain ⟨e'⟩ := ModuleCat.nonempty_sectionsSubmodule_linearEquiv_of_iso
    (Functor.isoWhiskerRight (lineBundleRebaseIso hω h ≪≫ lineBundleIso hω o h3)
      (forget₂ HermitianSpace (ModuleCat ℂ)))
  exact ⟨e.trans e'.symm⟩

/-- **The image of the projector as functions twisted by unitary scalars.**  In the situation of
`nonempty_range_linearEquiv_sections_lineBundle`, let `E` be an equivalence from the principal
`Γ`-bundles over `X` to a category `D`, and let `ℓ d` be unit vectors of the hermitian lines of
the line bundle of `ω`, for a base cycle to which the cycle of the triangulation is homologous,
transported along `E`.  Then every arrow `φ : d ⟶ d'` sends `ℓ d` to
`c φ • ℓ d'` for scalars `c φ` of the circle, and there is an injective linear map from the
image of `Z` to the functions on the objects of `D` whose image consists of the functions `f`
with `f d' = c φ * f d` for every arrow `φ : d ⟶ d'`. -/
theorem exists_circle_linearMap_range_lineBundle [Finite Γ] {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) {T : TriangulationB X} (o : T.Orientation 2)
    (h3 : ∀ z : singularChain X 3, singularChainBoundary X 3 z = 0 →
      ∃ c : singularChain X 4, singularChainBoundary X 4 c = z)
    {y₀ : singularChain X 2} [Fact (singularChainBoundary X 2 y₀ = 0)]
    (h : o.cycle (ContinuousMap.id X) ∈ homologousChains y₀)
    (Z : (T.FlatColouring Γ → ℂ) →ₗ[ℂ] (T.FlatColouring Γ → ℂ))
    (hZ : ∀ (f : T.FlatColouring Γ → ℂ) (P : PrincipalBundleB Γ X)
      (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}),
      Z f (P.colouring T t) = (Nat.card Γ : ℂ)⁻¹ ^ T.numVertices *
        ∑ᶠ t' : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)},
          (P.framingPhase ω o t' t : ℂ) * f (P.colouring T t'))
    (E : PrincipalBundleB Γ X ≌ D) (ℓ : ∀ d, (E.inverse ⋙ cycleLineBundle ω hω y₀).obj d)
    (hℓ : ∀ d, ‖ℓ d‖ = 1) :
    ∃ c : ∀ ⦃d d' : D⦄, (d ⟶ d') → Circle,
      (∀ ⦃d d' : D⦄ (φ : d ⟶ d'),
        (E.inverse ⋙ cycleLineBundle ω hω y₀).map φ (ℓ d) = (c φ : ℂ) • ℓ d') ∧
      ∃ Φ : LinearMap.range Z →ₗ[ℂ] (D → ℂ), Function.Injective Φ ∧
        Set.range Φ = {f | ∀ ⦃d d' : D⦄ (φ : d ⟶ d'), f d' = (c φ : ℂ) * f d} := by
  let I : ∀ P : PrincipalBundleB Γ X, P.lineSpace ω y₀ ≃ₗᵢ[ℂ] P.transgressionSpace ω o :=
    fun P => (P.lineRebaseIsometry ω h).trans (P.lineIsometry hω o h3)
  obtain ⟨c, hc, hΦ⟩ := exists_circle_linearMap_range_of_equivalence hω o Z hZ E
    (fun d => I (E.inverse.obj d) (ℓ d)) (fun d => (I (E.inverse.obj d)).norm_map (ℓ d) ▸ hℓ d)
  refine ⟨c, fun d d' φ => ?_, hΦ⟩
  apply (I (E.inverse.obj d')).injective
  have hnat : I (E.inverse.obj d') ((E.inverse ⋙ cycleLineBundle ω hω y₀).map φ (ℓ d)) =
      (E.inverse ⋙ transgressionLineBundle ω hω o).map φ (I (E.inverse.obj d) (ℓ d)) :=
    Subtype.ext (funext fun _ => rfl)
  rw [hnat, hc φ]
  exact (map_smul _ _ _).symm

end PrincipalBundleB

end FiniteGauge
