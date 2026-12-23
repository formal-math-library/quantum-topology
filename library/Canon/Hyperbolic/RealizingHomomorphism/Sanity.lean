/-
Tests of the homomorphisms to `PSL(2, ℂ)` that realize an ideal triangulation.
-/
import Canon.Hyperbolic.RealizingHomomorphism
import Canon.Hyperbolic.PleatedSurface.Sanity
import Canon.Lemmas.Hyperbolic.ProjectiveLift

/-!
# Homomorphisms that realize an ideal triangulation: tests

* The lift.  Any homomorphism to `SL(2, ℂ)` above `r` decides whether `r` realizes a
  triangulation (`homRealizes_iff_of_lift`), and when `r` has a lift, which is so for every `r`
  on a free group, `r` realizes the triangulation exactly when some map from a universal cover
  satisfies the conditions on the edges and the faces and is equivariant for `r` itself, the
  element `r γ` acting through every matrix above it (`homRealizes_iff_of_exists_lift`,
  `homRealizes_iff_of_mulEquiv_freeGroup`).  The universal cover may be fixed in advance
  (`homRealizes_iff_exists_isPleatedSurface`).
  On the punctured monogon this holds for every `r` on the fan, its universal cover
  (`homRealizes_monogon_iff`).
* Characters.  A function on the fundamental group realizes the triangulation as a character if
  and only if it is the character of a homomorphism to `SL(2, ℂ)` whose composite to
  `PSL(2, ℂ)` realizes it (`realizes_iff_exists_homRealizes`).  On the punctured monogon two
  homomorphisms to `SL(2, ℂ)` have the same character while the composite of one of them
  realizes the triangulation and that of the other does not
  (`exists_character_eq_and_homRealizes_and_not_homRealizes`).
* Examples.  The trivial homomorphism on the ideal triangle (`homRealizes_triangle`); on the
  punctured monogon the homomorphisms of the pleated surfaces bent by an angle
  (`homRealizes_monogon`); on the sphere with three punctures the class of the homomorphism onto
  a group of integer matrices (`homRealizes_sphere`).
* Non-examples.  The trivial homomorphism on the punctured monogon
  (`not_homRealizes_one_monogon`); any homomorphism on two disjoint ideal triangles
  (`not_homRealizes_twoTriangles`).
* Properties.  Conjugate homomorphisms realize the same triangulations (`homRealizes_conj`), and
  a surface with a realizing homomorphism is path connected
  (`pathConnectedSpace_of_homRealizes`).
-/

noncomputable section

namespace Hyperbolic

namespace RealizingHom

namespace Sanity

open Matrix UpperHalfSpace Pleated Pleated.Sanity

universe u

variable {S : Type u} [TopologicalSpace S] {F E : Type*}

/-- The conditions of a pleated surface stated for a homomorphism `r` to `PSL(2, ℂ)` itself: the
conditions on the cover, the edges and the faces, and the equivariance in which the element of
`PSL(2, ℂ)` attached to the class that moves `x` to `y` acts through every matrix above it. -/
def IsEquivariantPleating {X : Type*} [TopologicalSpace X] (T : Surface.IdealTriangulation S F E)
    (p : C(X, S)) (x₀' : X) {x₀ : S}
    (r : FundamentalGroup S x₀ →* ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (f : X → UpperHalfSpace) : Prop :=
  IsCoveringMap p ∧ Function.Surjective p ∧ SimplyConnectedSpace X ∧
    (∀ e : E, ∀ x ∈ p ⁻¹' T.edgeSet e,
      Topology.IsEmbedding ((connectedComponentIn (p ⁻¹' T.edgeSet e) x).domRestrict f) ∧
        IsGeodesicLine (f '' connectedComponentIn (p ⁻¹' T.edgeSet e) x)) ∧
    (∀ x ∈ (p ⁻¹' ⋃ e, T.edgeSet e)ᶜ,
      Topology.IsEmbedding
          ((closure (connectedComponentIn (p ⁻¹' ⋃ e, T.edgeSet e)ᶜ x)).domRestrict f) ∧
        IsIdealTriangle (f '' closure (connectedComponentIn (p ⁻¹' ⋃ e, T.edgeSet e)ᶜ x))) ∧
    ∃ h₀ : p x₀' = x₀, ∀ (x y : X) (a : Path x₀' x) (b : Path x₀' y) (h : p x = p y)
      (g : SpecialLinearGroup (Fin 2) ℂ),
      (g : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r (deckClass p h₀ a b h) → f y = g • f x

/-! ### The lift -/

/-- Choice. Any lift decides: if `ρ` is a homomorphism to `SL(2, ℂ)` above `r`, then `r` realizes
the triangulation if and only if `ρ` carries a pleated surface. -/
theorem homRealizes_iff_of_lift (T : Surface.IdealTriangulation S F E) {x₀ : S}
    (r : FundamentalGroup S x₀ →* ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ)
    (hρ : ∀ γ, (ρ γ : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r γ) :
    HomRealizesIdealTriangulation T r ↔
      ∃ (X : Type u) (_ : TopologicalSpace X) (p : C(X, S)) (x₀' : X) (f : X → UpperHalfSpace),
        IsPleatedSurface T p x₀' ρ f := by
  constructor
  · rintro ⟨ρ', hρ', X, _, p, x₀', f, hf⟩
    exact ⟨X, _, p, x₀', f,
      isPleatedSurface_of_coe_eq T p x₀' ρ' ρ f (fun γ => (hρ' γ).trans (hρ γ).symm) hf⟩
  · rintro ⟨X, _, p, x₀', f, hf⟩
    exact ⟨ρ, hρ, X, _, p, x₀', f, hf⟩

/-- Value. The composite to `PSL(2, ℂ)` of a homomorphism `ρ` to `SL(2, ℂ)` realizes the
triangulation if and only if `ρ` carries a pleated surface. -/
theorem homRealizes_comp_mk_iff (T : Surface.IdealTriangulation S F E) {x₀ : S}
    (ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ) :
    HomRealizesIdealTriangulation T
        ((QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp ρ) ↔
      ∃ (X : Type u) (_ : TopologicalSpace X) (p : C(X, S)) (x₀' : X) (f : X → UpperHalfSpace),
        IsPleatedSurface T p x₀' ρ f :=
  homRealizes_iff_of_lift T _ ρ fun _ => rfl

/-- Value. For a homomorphism `ρ` to `SL(2, ℂ)` above `r`, a map is a pleated surface for `ρ` if
and only if it satisfies the conditions stated for `r` itself, with `r γ` acting through every
matrix above it. -/
theorem isPleatedSurface_iff_isEquivariantPleating {X : Type*} [TopologicalSpace X]
    (T : Surface.IdealTriangulation S F E) (p : C(X, S)) (x₀' : X) {x₀ : S}
    (r : FundamentalGroup S x₀ →* ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ)
    (hρ : ∀ γ, (ρ γ : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r γ) (f : X → UpperHalfSpace) :
    IsPleatedSurface T p x₀' ρ f ↔ IsEquivariantPleating T p x₀' r f := by
  constructor
  · rintro ⟨hcov, hsurj, hsc, hedge, hface, h₀, heq⟩
    refine ⟨hcov, hsurj, hsc, hedge, hface, h₀, fun x y a b hxy g hg => ?_⟩
    rw [heq x y a b hxy]
    exact smul_eq_smul_of_coe_eq ((hρ _).trans hg.symm) _
  · rintro ⟨hcov, hsurj, hsc, hedge, hface, h₀, heq⟩
    exact ⟨hcov, hsurj, hsc, hedge, hface, h₀, fun x y a b hxy => heq x y a b hxy _ (hρ _)⟩

/-- The source's notion. If `r` has a lift to `SL(2, ℂ)`, then `r` realizes the triangulation if
and only if some map from a universal cover satisfies the conditions on the edges and the faces
and is equivariant for `r`. -/
theorem homRealizes_iff_of_exists_lift (T : Surface.IdealTriangulation S F E) {x₀ : S}
    (r : FundamentalGroup S x₀ →* ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (hr : ∃ ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ,
      ∀ γ, (ρ γ : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r γ) :
    HomRealizesIdealTriangulation T r ↔
      ∃ (X : Type u) (_ : TopologicalSpace X) (p : C(X, S)) (x₀' : X) (f : X → UpperHalfSpace),
        IsEquivariantPleating T p x₀' r f := by
  obtain ⟨ρ, hρ⟩ := hr
  rw [homRealizes_iff_of_lift T r ρ hρ]
  constructor
  · rintro ⟨X, _, p, x₀', f, hf⟩
    exact ⟨X, _, p, x₀', f, (isPleatedSurface_iff_isEquivariantPleating T p x₀' r ρ hρ f).mp hf⟩
  · rintro ⟨X, _, p, x₀', f, hf⟩
    exact ⟨X, _, p, x₀', f, (isPleatedSurface_iff_isEquivariantPleating T p x₀' r ρ hρ f).mpr hf⟩

/-- The source's notion. When the fundamental group is free, every homomorphism to `PSL(2, ℂ)`
has a lift, and it realizes the triangulation if and only if some map from a universal cover
satisfies the conditions on the edges and the faces and is equivariant for it. -/
theorem homRealizes_iff_of_mulEquiv_freeGroup (T : Surface.IdealTriangulation S F E) {x₀ : S}
    {α : Type*} (e : FundamentalGroup S x₀ ≃* FreeGroup α)
    (r : FundamentalGroup S x₀ →* ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    HomRealizesIdealTriangulation T r ↔
      ∃ (X : Type u) (_ : TopologicalSpace X) (p : C(X, S)) (x₀' : X) (f : X → UpperHalfSpace),
        IsEquivariantPleating T p x₀' r f := by
  refine homRealizes_iff_of_exists_lift T r ?_
  obtain ⟨σ, hσ⟩ := exists_lift_of_freeGroup (r.comp e.symm.toMonoidHom)
  refine ⟨σ.comp e.toMonoidHom, fun γ => ?_⟩
  have h : (σ (e γ) : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r (e.symm (e γ)) := hσ (e γ)
  rw [e.symm_apply_apply] at h
  exact h

/-- Choice. The universal cover may be fixed in advance: for a universal covering `p'` with a
base point over the base point of the fundamental group, `r` realizes the triangulation if and
only if a lift of `r` carries a pleated surface on this cover. -/
theorem homRealizes_iff_exists_isPleatedSurface {X' : Type u} [TopologicalSpace X']
    (T : Surface.IdealTriangulation S F E) {x₀ : S}
    (r : FundamentalGroup S x₀ →* ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (p' : C(X', S)) (hp' : IsCoveringMap p') [SimplyConnectedSpace X'] (x₁ : X')
    (h₁ : p' x₁ = x₀) :
    HomRealizesIdealTriangulation T r ↔
      ∃ ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ,
        (∀ γ, (ρ γ : ProjectiveSpecialLinearGroup (Fin 2) ℂ) = r γ) ∧
          ∃ f : X' → UpperHalfSpace, IsPleatedSurface T p' x₁ ρ f := by
  constructor
  · rintro ⟨ρ, hρ, X, _, p, x₀', f, hf⟩
    exact ⟨ρ, hρ, exists_isPleatedSurface_of_isCoveringMap T p x₀' ρ f hf p' hp' x₁ h₁⟩
  · rintro ⟨ρ, hρ, f, hf⟩
    exact ⟨ρ, hρ, X', _, p', x₁, f, hf⟩

/-! ### Characters -/

/-- Link. A function on the fundamental group realizes the triangulation as a character, in the
sense of `Hyperbolic.RealizesIdealTriangulation`, if and only if it is the character of a
homomorphism to `SL(2, ℂ)` whose composite to `PSL(2, ℂ)` realizes the triangulation. -/
theorem realizes_iff_exists_homRealizes (T : Surface.IdealTriangulation S F E) {x₀ : S}
    (χ : FundamentalGroup S x₀ → ℂ) :
    RealizesIdealTriangulation T χ ↔
      ∃ ρ : FundamentalGroup S x₀ →* SpecialLinearGroup (Fin 2) ℂ,
        CharacterVariety.character ρ = χ ∧ HomRealizesIdealTriangulation T
          ((QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp ρ) := by
  constructor
  · rintro ⟨ρ, hρ, h⟩
    exact ⟨ρ, hρ, (homRealizes_comp_mk_iff T ρ).mpr h⟩
  · rintro ⟨ρ, hρ, h⟩
    exact ⟨ρ, hρ, (homRealizes_comp_mk_iff T ρ).mp h⟩

/-! ### Properties -/

/-- Property. A homomorphism conjugate to a realizing one realizes the same triangulation. -/
theorem homRealizes_conj (T : Surface.IdealTriangulation S F E) {x₀ : S}
    (r : FundamentalGroup S x₀ →* ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (g : SpecialLinearGroup (Fin 2) ℂ) (h : HomRealizesIdealTriangulation T r) :
    HomRealizesIdealTriangulation T
      ((MulAut.conj (g : ProjectiveSpecialLinearGroup (Fin 2) ℂ)).toMonoidHom.comp r) := by
  obtain ⟨ρ, hρ, X, _, p, x₀', f, hf⟩ := h
  refine ⟨(MulAut.conj g).toMonoidHom.comp ρ, fun γ => ?_, X, _, p, x₀', _,
    isPleatedSurface_conj T p x₀' ρ f g hf⟩
  show ((g * ρ γ * g⁻¹ : SpecialLinearGroup (Fin 2) ℂ) :
      ProjectiveSpecialLinearGroup (Fin 2) ℂ) =
    (g : ProjectiveSpecialLinearGroup (Fin 2) ℂ) * r γ *
      (g : ProjectiveSpecialLinearGroup (Fin 2) ℂ)⁻¹
  rw [← hρ γ]
  rfl

/-- Property. Only a path connected surface has a homomorphism that realizes an ideal
triangulation. -/
theorem pathConnectedSpace_of_homRealizes (T : Surface.IdealTriangulation S F E) {x₀ : S}
    (r : FundamentalGroup S x₀ →* ProjectiveSpecialLinearGroup (Fin 2) ℂ)
    (h : HomRealizesIdealTriangulation T r) : PathConnectedSpace S := by
  obtain ⟨ρ, -, X, _, p, x₀', f, hf⟩ := h
  exact pathConnectedSpace_of_isPleatedSurface T p x₀' ρ f hf

/-! ### Examples -/

/-- Example. On the ideal triangle, triangulated by itself, the trivial homomorphism realizes
the triangulation. -/
theorem homRealizes_triangle (x₀ : Surface.idealTriangle) :
    HomRealizesIdealTriangulation Surface.IdealTriangulation.triangle
      (1 : FundamentalGroup Surface.idealTriangle x₀ →*
        ProjectiveSpecialLinearGroup (Fin 2) ℂ) :=
  ⟨1, fun _ => rfl, _, _, ContinuousMap.id _, x₀, triangleChart, isPleatedSurface_triangle x₀⟩

/-- Example. On the punctured monogon, for every complex number `u` of modulus `1`, the class in
`PSL(2, ℂ)` of the homomorphism of the pleated surface bent by the angle of `u²`, whose values
are the powers of the matrix acting by `z ↦ u² z + 1`, realizes the triangulation. -/
theorem homRealizes_monogon (u : ℂ) (hu : Complex.normSq u = 1) :
    HomRealizesIdealTriangulation monogonTriangulation
      ((QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp
        (monogonHolonomy (bendMatrix u hu))) :=
  ⟨_, fun _ => rfl, _, _, fanProj, fanBase, _, isPleatedSurface_monogon u hu⟩

/-- Example. On the sphere with three punctures, the class in `PSL(2, ℂ)` of the homomorphism of
the pleated surface without bending, an isomorphism of the fundamental group onto a group of
integer matrices, realizes the triangulation. -/
theorem homRealizes_sphere :
    HomRealizesIdealTriangulation sphereTriangulation
      ((QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp
        sphereHolonomy) :=
  ⟨_, fun _ => rfl, _, _, sphereProj, UpperHalfPlane.I, _, isPleatedSurface_sphere⟩

/-! ### Non-examples -/

/-- Non-example. On the punctured monogon the trivial homomorphism does not realize the
triangulation: its lifts have values `1` and `-1`, which act trivially, and an equivariant map
would identify two points of a face of the lifted triangulation. -/
theorem not_homRealizes_one_monogon :
    ¬ HomRealizesIdealTriangulation monogonTriangulation
      (1 : FundamentalGroup (Surface.IdealRealization monogonSide) (fanProj fanBase) →*
        ProjectiveSpecialLinearGroup (Fin 2) ℂ) := by
  intro h
  obtain ⟨X, _, p, x₀', f, hf⟩ := (homRealizes_iff_of_lift monogonTriangulation 1 1
    fun _ => rfl).mp h
  exact not_isPleatedSurface_monogon_one_cover p x₀' f hf

/-- Non-example. On two disjoint ideal triangles no homomorphism realizes the triangulation by
the two triangles. -/
theorem not_homRealizes_twoTriangles
    {x₀ : Surface.IdealRealization Surface.IdealTriangulation.twoSide}
    (r : FundamentalGroup (Surface.IdealRealization Surface.IdealTriangulation.twoSide) x₀ →*
      ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    ¬ HomRealizesIdealTriangulation Surface.IdealTriangulation.twoTriangles r := by
  rintro ⟨ρ, -, X, _, p, x₀', f, hf⟩
  exact not_isPleatedSurface_twoTriangles p x₀' ρ f hf

/-- The source's notion on an example. On the punctured monogon, whose fundamental group is
infinite cyclic, a homomorphism `r` to `PSL(2, ℂ)` realizes the triangulation if and only if some
map from the fan, its universal cover, satisfies the conditions on the edges and the faces and is
equivariant for `r`: no lift of `r` enters. -/
theorem homRealizes_monogon_iff
    (r : FundamentalGroup (Surface.IdealRealization monogonSide) (fanProj fanBase) →*
      ProjectiveSpecialLinearGroup (Fin 2) ℂ) :
    HomRealizesIdealTriangulation monogonTriangulation r ↔
      ∃ f : fan → UpperHalfSpace,
        IsEquivariantPleating monogonTriangulation fanProj fanBase r f := by
  have := simplyConnectedSpace_fan
  obtain ⟨e⟩ := nonempty_fundamentalGroup_monogon_mulEquiv
  obtain ⟨ρ, hρ⟩ := exists_lift_of_mulEquiv_int e r
  rw [homRealizes_iff_exists_isPleatedSurface monogonTriangulation r fanProj isCoveringMap_fanProj
    fanBase rfl]
  constructor
  · rintro ⟨ρ', hρ', f, hf⟩
    exact ⟨f, (isPleatedSurface_iff_isEquivariantPleating _ _ _ r ρ' hρ' f).mp hf⟩
  · rintro ⟨f, hf⟩
    exact ⟨ρ, hρ, f, (isPleatedSurface_iff_isEquivariantPleating _ _ _ r ρ hρ f).mpr hf⟩

/-- Value. Realizing is a property of the homomorphism and not of its character: on the
punctured monogon there are two homomorphisms to `SL(2, ℂ)` with the same character, the
constant function `2`, such that the composite to `PSL(2, ℂ)` of the first realizes the
triangulation and that of the second, the trivial homomorphism, does not. -/
theorem exists_character_eq_and_homRealizes_and_not_homRealizes :
    ∃ ρ ρ' : FundamentalGroup (Surface.IdealRealization monogonSide) (fanProj fanBase) →*
        SpecialLinearGroup (Fin 2) ℂ,
      CharacterVariety.character ρ = CharacterVariety.character ρ' ∧
        HomRealizesIdealTriangulation monogonTriangulation
          ((QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp ρ) ∧
        ¬ HomRealizesIdealTriangulation monogonTriangulation
          ((QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp ρ') := by
  have h1 : Complex.normSq 1 = 1 := by simp
  refine ⟨monogonHolonomy (bendMatrix 1 h1), 1, funext fun γ => ?_, homRealizes_monogon 1 h1, ?_⟩
  · have e2 : CharacterVariety.character
        (1 : FundamentalGroup (Surface.IdealRealization monogonSide) (fanProj fanBase) →*
          SpecialLinearGroup (Fin 2) ℂ) γ = 2 := by
      show Matrix.trace (1 : SpecialLinearGroup (Fin 2) ℂ).1 = 2
      rw [Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one]
      simp
    rw [e2]
    exact trace_monogonHolonomy_bendMatrix_one h1 γ
  · have e : (QuotientGroup.mk' (Subgroup.center (SpecialLinearGroup (Fin 2) ℂ))).comp
        (1 : FundamentalGroup (Surface.IdealRealization monogonSide) (fanProj fanBase) →*
          SpecialLinearGroup (Fin 2) ℂ) = 1 := by
      ext γ
      rfl
    rw [e]
    exact not_homRealizes_one_monogon

end Sanity

end RealizingHom

end Hyperbolic

end
