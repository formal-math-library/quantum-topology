/-
The closed invariant that the spanning steps use.
-/
import Canon.DGGPR.Proofs.Spanning.Reduction
import Canon.DGGPR.Proofs.UniversalTQFT

/-!
# The setting of the spanning steps

The steps compare values of one closed invariant: constant on diffeomorphism classes,
multiplicative, equal to the renormalised invariant on connected closed cobordisms and to a
power of `δ` times the product of the values of the components on all closed cobordisms.

## Main definitions

* `DGGPR.Spanning.IsInvariantExtension`.

## Main results

* `DGGPR.Spanning.IsInvariantExtension.exists_spansBeside_unit`: spanning from the three steps
  for this invariant.
-/

open scoped Manifold ContDiff
open CategoryTheory MonoidalCategory DGGPR.Universal

noncomputable section

universe v

namespace DGGPR.Spanning

variable {k : Type v} [Field k] {C : Type (v + 1)} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C]

/-- A function on closed cobordisms that extends the renormalised invariant. -/
structure IsInvariantExtension (θ : 𝟭 C ≅ 𝟭 C) {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
    (hF : TensorCat.IsDualCoend (𝟭 C) F i) (Λ : 𝟙_ C ⟶ F)
    (t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k) (D dm : k)
    (Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
      DecoratedSurface.empty → k) : Prop where
  /-- Diffeomorphic cobordisms have the same value. -/
  congr : ∀ X X' : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty, X.IsAdmissible → X'.IsAdmissible → X.IsDiffeomorphic X' → Z X = Z X'
  /-- The values of composites are products. -/
  mul : ∀ (M N X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty), M.IsAdmissible → N.IsAdmissible → M.IsGluing N X → Z X = Z M * Z N
  /-- Connected closed cobordisms have the renormalised invariant. -/
  closed : ∀ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty, X.IsAdmissible → ConnectedSpace X.toBordismB.carrier →
      ∃ T : RibbonGraphB.InManifold C X.toBordismB.orientation, X.HasClosedGraph T ∧
        (∀ e ∈ T.strands, Projective e.2.2.2 → ∃ z,
          Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D (D / dm) T e.2.2.2 z) ∧
        ∀ (V : C) (z : k), Lyubashenko.IsRenormalizedValueAt k θ hF Λ t D (D / dm) T V z →
          Z X = (D / dm) ^ X.weight * z
  /-- The value of every closed cobordism is a product over its components. -/
  parts : ∀ X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty, Z X = (D / dm) ^ X.weight *
      ∏ᶠ U ∈ ClosedInvariant.components X,
        ClosedInvariant.partValue θ hF Λ t D (D / dm) X U

variable {θ : 𝟭 C ≅ 𝟭 C} {F : C} {i : ∀ X : C, X ⊗ (ᘁX : C) ⟶ F}
  {hF : TensorCat.IsDualCoend (𝟭 C) F i} {Λ : 𝟙_ C ⟶ F}
  {t : ∀ P : (isProjective C).FullSubcategory, (P.obj ⟶ P.obj) →ₗ[k] k} {D dm : k}
  {Z : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty → k}

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The three steps give spanning for an extension of the invariant. -/
theorem IsInvariantExtension.exists_spansBeside_unit
    (hZ : IsInvariantExtension θ hF Λ t D dm Z)
    (finger : ∀ S : DecoratedSurface C, ∃ (R : DecoratedSurface C)
      (g : (⟨R⟩ : Cob (cobordismLaws C)) ⟶ ⟨S⟩), HasProjectivePoints R ∧
        complexity R = complexity S ∧ SpansBeside (value hZ.congr) fun _ : Unit => g)
    (compress : ∀ S : DecoratedSurface C, HasProjectivePoints S → betti S ≠ 0 →
      ∃ (n : ℕ) (R : Fin n → DecoratedSurface C)
        (G : ∀ a, (⟨R a⟩ : Cob (cobordismLaws C)) ⟶ ⟨S⟩),
        SpansBeside (value hZ.congr) G ∧ ∀ a, complexity (R a) < complexity S)
    (neck : ∀ S : DecoratedSurface C, HasProjectivePoints S → betti S = 0 →
      Nonempty S.surface.carrier →
      ∃ (n : ℕ) (R : Fin n → DecoratedSurface C)
        (G : ∀ a, (⟨R a⟩ : Cob (cobordismLaws C)) ⟶ ⟨S⟩),
        SpansBeside (value hZ.congr) G ∧ ∀ a, complexity (R a) < complexity S)
    (S : Cob (cobordismLaws C)) :
    ∃ (n : ℕ) (g : Fin n → (𝟙_ (Cob (cobordismLaws C)) ⟶ S)), SpansBeside (value hZ.congr) g :=
  exists_spansBeside_unit_of_steps finger compress neck S

end DGGPR.Spanning

end
