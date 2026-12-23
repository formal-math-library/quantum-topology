import Canon.AlgebraicGeometry.RanSpace.HorizontalDisk

/-!
# Factorization algebras of affine D-schemes: functoriality

The factorization spaces over a scheme form a category. A horizontal map of algebras with flat
connections gives a map of their factorization spaces in the opposite direction.

## Main definitions

* `ComplementaryLemmas.FactorizationMap`: maps of factorization spaces.
* `ComplementaryLemmas.factMap`: the map of factorization spaces of a horizontal map.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Prestack

noncomputable section

namespace ComplementaryLemmas

section

variable {X B : Scheme.{u}} {p : X ⟶ B}

/-- A map of factorization spaces: a map over the Ran space that preserves the products over
disjoint points.
See more: GLC II (Kac–Moody localization and the FLE), §B.1.6. -/
@[ext]
structure FactorizationMap (T T' : FactorizationSpace p) where
  /-- The map of spaces. -/
  toMap : T.space ⟶ T'.space
  comp_toRan : toMap ≫ T'.toRan = T.toRan
  map_mul {S : (AffineOver B)ᵒᵖ} (t₁ t₂ : T.space.obj S) (h h') :
    toMap.app S (T.fact.mul t₁ t₂ h) = T'.fact.mul (toMap.app S t₁) (toMap.app S t₂) h'

theorem FactorizationMap.toRan_app {T T' : FactorizationSpace p} (f : FactorizationMap T T')
    {S : (AffineOver B)ᵒᵖ} (t : T.space.obj S) :
    T'.toRan.app S (f.toMap.app S t) = T.toRan.app S t := by
  rw [← f.comp_toRan]
  rfl

/-- The category of factorization spaces over `X`. -/
instance : Category (FactorizationSpace p) where
  Hom := FactorizationMap
  id T := ⟨𝟙 _, Category.id_comp _, fun _ _ _ _ => rfl⟩
  comp {T T' T''} f g :=
    { toMap := f.toMap ≫ g.toMap
      comp_toRan := by rw [Category.assoc, g.comp_toRan, f.comp_toRan]
      map_mul t₁ t₂ h h' := (congrArg (g.toMap.app _) (f.map_mul t₁ t₂ h
        (by rwa [f.toRan_app, f.toRan_app]))).trans (g.map_mul _ _ _ h') }

end

variable {k R A A' : Type u} [CommRing k] [CommRing R] [Algebra k R] [CommRing A] [Algebra R A]
  [CommRing A'] [Algebra R A']

/-- The composite of a horizontal section of `Spec A'` with the map `Spec A' → Spec A` of a
horizontal map `A → A'`. -/
def ArcPoint.comap {nabla : Derivation k R R → A → A} {nabla' : Derivation k R R → A' → A'}
    (ψ : A →ₐ[R] A') (hψ : ∀ θ a, ψ (nabla θ a) = nabla' θ (ψ a))
    {S : (AffineOver (Spec (CommRingCat.of k)))ᵒᵖ} (t : ArcPoint nabla' S) : ArcPoint nabla S :=
  ⟨t.1,
    { toFun J hJ := (t.2.toFun J hJ).comp ψ
      compatible hJ hJ' h a := t.2.compatible hJ hJ' h (ψ a)
      horizontal θ J hJ hJ' a f hf :=
        (congrArg (t.2.toFun J hJ) (hψ θ a)).trans (t.2.horizontal θ hJ hJ' (ψ a) f hf) }⟩

variable [Algebra k A] [IsScalarTower k R A] [Algebra k A'] [IsScalarTower k R A']

/-- The map `Spec Fact(A') → Spec Fact(A)` of a horizontal map `A → A'`.
See more: GLC II (Kac–Moody localization and the FLE), §C.8.4. -/
def factMap {c : FlatConnection k R A} {c' : FlatConnection k R A'} (ψ : A →ₐ[R] A')
    (hψ : ∀ θ a, ψ (c θ a) = c' θ (ψ a)) : c'.fact ⟶ c.fact where
  toMap := { app S := TypeCat.ofHom (ArcPoint.comap ψ hψ) }
  comp_toRan := rfl
  map_mul t₁ t₂ h h' := ArcPoint.eq_mul h' (ArcPoint.mul_fst h)
    (fun J hJ hJ' => congrArg (AlgHom.comp · ψ) (ArcPoint.agree_mul_left h J hJ hJ'))
    (fun J hJ hJ' => congrArg (AlgHom.comp · ψ) (ArcPoint.agree_mul_right h J hJ hJ'))

end ComplementaryLemmas
