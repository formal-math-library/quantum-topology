/-
The sections of the transgression line bundle, transported along an equivalence of groupoids.
-/
import Canon.Lemmas.FiniteGauge.SectionsColouring

/-!
# The transgression line bundle transported along an equivalence

Let `E` be an equivalence from the groupoid of principal `Γ`-bundles over `X` to a category `D`
(for a connected base with base point: the action groupoid of `Γ` acting by conjugation on the
homomorphisms from the fundamental group to `Γ`), and let `ω` be a circle-valued `3`-cocycle of
`Γ`.  The transgression line bundle transported along `E` assigns a line to every object of `D`
and an isomorphism of lines to every arrow.

* `FiniteGauge.PrincipalBundleB.exists_linearMap_sections_of_equivalence`: if non-zero vectors
  `ℓ d` of the lines are such that every arrow `φ : d ⟶ d'` sends `ℓ d` to `c φ • ℓ d'`, then
  the sections of the transgression line bundle are the functions `f` on the objects of `D` with
  `f d' = c φ * f d` for every arrow `φ : d ⟶ d'`.
* `FiniteGauge.PrincipalBundleB.exists_linearMap_range_of_equivalence`: the same for the image
  of a projector that averages over the points over the vertices of a triangulation.
* `FiniteGauge.PrincipalBundleB.exists_circle_linearMap_range_of_equivalence`: for unit vectors
  `ℓ d` of the hermitian lines, the scalars `c φ` exist and lie on the circle, the arrows being
  unitary.
-/

open CategoryTheory MulOpposite

universe u v

/-- A unitary isomorphism onto a line carries a unit vector to a multiple of any given unit vector
by a scalar of the circle. -/
theorem LinearIsometryEquiv.exists_circle_smul_eq_of_finrank_eq_one {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W]
    (hW : Module.finrank ℂ W = 1) (f : V ≃ₗᵢ[ℂ] W) {v : V} {w : W} (hv : ‖v‖ = 1)
    (hw : ‖w‖ = 1) : ∃ z : Circle, f v = (z : ℂ) • w := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hW hw0 (f v)
  have hna : ‖a‖ = 1 := by
    have h := congrArg norm ha
    rwa [norm_smul, hw, mul_one, f.norm_map, hv] at h
  exact ⟨⟨a, mem_sphere_zero_iff_norm.2 hna⟩, ha.symm⟩

namespace FiniteGauge

namespace PrincipalBundleB

variable {Γ : Type v} [Group Γ] {X : Type u} [TopologicalSpace X] {D : Type*} [Category D]

/-- **Sections of the transported transgression line bundle.** Let `E` be an equivalence from
the principal `Γ`-bundles over `X` to a category `D`, `ω` a circle-valued `3`-cocycle, and
`ℓ d` non-zero vectors of the lines of the transgression line bundle transported along `E` such
that every arrow `φ : d ⟶ d'` sends `ℓ d` to `c φ • ℓ d'`.  Then there is an injective linear
map from the sections of the transgression line bundle to the functions on the objects of `D`
whose image consists of the functions `f` with `f d' = c φ * f d` for every arrow
`φ : d ⟶ d'`. -/
theorem exists_linearMap_sections_of_equivalence {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) {T : TriangulationB X} (o : T.Orientation 2)
    (E : PrincipalBundleB Γ X ≌ D) (ℓ : ∀ d, (E.inverse ⋙ transgression ω o).obj d)
    (c : ∀ ⦃d d' : D⦄, (d ⟶ d') → Circle) (hℓ : ∀ d, ℓ d ≠ 0)
    (hc : ∀ ⦃d d' : D⦄ (φ : d ⟶ d'),
      (E.inverse ⋙ transgression ω o).map φ (ℓ d) = (c φ : ℂ) • ℓ d') :
    ∃ Φ : ModuleCat.sectionsSubmodule (transgression ω o) →ₗ[ℂ] (D → ℂ),
      Function.Injective Φ ∧
      Set.range Φ = {f | ∀ ⦃d d' : D⦄ (φ : d ⟶ d'), f d' = (c φ : ℂ) * f d} := by
  obtain ⟨Φ, -, hinj, hrange⟩ := ModuleCat.exists_linearMap_sectionsSubmodule
    (transgression ω o) (fun d => E.inverse.obj d)
    (fun Q => ⟨E.functor.obj Q, ⟨(E.unitIso.app Q).inv⟩⟩) ℓ hℓ
    (fun d v => exists_smul_eq_of_finrank_eq_one
      ((E.inverse.obj d).finrank_transgressionLine hω o) (hℓ d) v)
  refine ⟨Φ, hinj, ?_⟩
  rw [hrange]
  ext f
  constructor
  · intro hf d d' φ
    exact hf d d' (E.inverse.map φ) (c φ) (hc φ)
  · intro hf d d' φ a ha
    obtain ⟨ψ, rfl⟩ := E.inverse.map_surjective φ
    have hac : a = (c ψ : ℂ) := smul_left_injective ℂ (hℓ d') (ha.symm.trans (hc ψ))
    rw [hac]
    exact hf ψ

/-- **The image of the projector as twisted functions.** Let `Z` be a linear endomorphism of
the functions on the flat colourings of `T` that averages over the points over the vertices as
in `nonempty_range_linearEquiv_sections`, let `E` be an equivalence from the principal
`Γ`-bundles over `X` to a category `D`, and let `ℓ`, `c` trivialise the transgression line
bundle transported along `E` as in `exists_linearMap_sections_of_equivalence`.  Then there is
an injective linear map from the image of `Z` to the functions on the objects of `D` whose
image consists of the functions `f` with `f d' = c φ * f d` for every arrow `φ : d ⟶ d'`. -/
theorem exists_linearMap_range_of_equivalence [Finite Γ] {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) {T : TriangulationB X} (o : T.Orientation 2)
    (Z : (T.FlatColouring Γ → ℂ) →ₗ[ℂ] (T.FlatColouring Γ → ℂ))
    (hZ : ∀ (f : T.FlatColouring Γ → ℂ) (P : PrincipalBundleB Γ X)
      (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}),
      Z f (P.colouring T t) = (Nat.card Γ : ℂ)⁻¹ ^ T.numVertices *
        ∑ᶠ t' : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)},
          (P.framingPhase ω o t' t : ℂ) * f (P.colouring T t'))
    (E : PrincipalBundleB Γ X ≌ D) (ℓ : ∀ d, (E.inverse ⋙ transgression ω o).obj d)
    (c : ∀ ⦃d d' : D⦄, (d ⟶ d') → Circle) (hℓ : ∀ d, ℓ d ≠ 0)
    (hc : ∀ ⦃d d' : D⦄ (φ : d ⟶ d'),
      (E.inverse ⋙ transgression ω o).map φ (ℓ d) = (c φ : ℂ) • ℓ d') :
    ∃ Φ : LinearMap.range Z →ₗ[ℂ] (D → ℂ), Function.Injective Φ ∧
      Set.range Φ = {f | ∀ ⦃d d' : D⦄ (φ : d ⟶ d'), f d' = (c φ : ℂ) * f d} := by
  obtain ⟨e⟩ := nonempty_range_linearEquiv_sections hω o Z hZ
  obtain ⟨Φ, hinj, hrange⟩ := exists_linearMap_sections_of_equivalence hω o E ℓ c hℓ hc
  refine ⟨Φ.comp e.toLinearMap, hinj.comp e.injective, ?_⟩
  rw [LinearMap.coe_comp, Set.range_comp, LinearEquiv.coe_coe, e.surjective.range_eq,
    Set.image_univ, hrange]

/-- **The image of the projector as functions twisted by unitary scalars.** Let `Z` be a linear
endomorphism of the functions on the flat colourings of `T` that averages over the points over
the vertices as in `nonempty_range_linearEquiv_sections`, let `E` be an equivalence from the
principal `Γ`-bundles over `X` to a category `D`, and let `ℓ d` be unit vectors of the hermitian
lines of the transgression line bundle transported along `E`.  Then every arrow `φ : d ⟶ d'`
sends `ℓ d` to `c φ • ℓ d'` for scalars `c φ` of the circle, and there is an injective linear
map from the image of `Z` to the functions on the objects of `D` whose image consists of the
functions `f` with `f d' = c φ * f d` for every arrow `φ : d ⟶ d'`. -/
theorem exists_circle_linearMap_range_of_equivalence [Finite Γ] {ω : Γ → Γ → Γ → Circle}
    (hω : groupCohomology.IsMulCocycle₃B ω) {T : TriangulationB X} (o : T.Orientation 2)
    (Z : (T.FlatColouring Γ → ℂ) →ₗ[ℂ] (T.FlatColouring Γ → ℂ))
    (hZ : ∀ (f : T.FlatColouring Γ → ℂ) (P : PrincipalBundleB Γ X)
      (t : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)}),
      Z f (P.colouring T t) = (Nat.card Γ : ℂ)⁻¹ ^ T.numVertices *
        ∑ᶠ t' : ∀ i, P.proj ⁻¹' {T.toHomeomorph (T.complex.vertex i)},
          (P.framingPhase ω o t' t : ℂ) * f (P.colouring T t'))
    (E : PrincipalBundleB Γ X ≌ D)
    (ℓ : ∀ d, (E.inverse ⋙ transgressionLineBundle ω hω o).obj d) (hℓ : ∀ d, ‖ℓ d‖ = 1) :
    ∃ c : ∀ ⦃d d' : D⦄, (d ⟶ d') → Circle,
      (∀ ⦃d d' : D⦄ (φ : d ⟶ d'),
        (E.inverse ⋙ transgressionLineBundle ω hω o).map φ (ℓ d) = (c φ : ℂ) • ℓ d') ∧
      ∃ Φ : LinearMap.range Z →ₗ[ℂ] (D → ℂ), Function.Injective Φ ∧
        Set.range Φ = {f | ∀ ⦃d d' : D⦄ (φ : d ⟶ d'), f d' = (c φ : ℂ) * f d} := by
  have h : ∀ ⦃d d' : D⦄ (φ : d ⟶ d'), ∃ z : Circle,
      (E.inverse ⋙ transgressionLineBundle ω hω o).map φ (ℓ d) = (z : ℂ) • ℓ d' :=
    fun d d' φ => LinearIsometryEquiv.exists_circle_smul_eq_of_finrank_eq_one
      ((E.inverse.obj d').finrank_transgressionLine hω o)
      ((E.inverse ⋙ transgressionLineBundle ω hω o).map φ) (hℓ d) (hℓ d')
  choose c hc using h
  have hℓ0 : ∀ d, ℓ d ≠ 0 := fun d h0 => by
    have h1 := hℓ d
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  exact ⟨c, hc, exists_linearMap_range_of_equivalence hω o Z hZ E ℓ c hℓ0 hc⟩

end PrincipalBundleB

end FiniteGauge
