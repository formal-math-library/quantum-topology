/-
Tests of topological quantum field theories with corners.
-/
import Canon.Bordism.CornerTQFT
import Canon.Bordism.CornerBicategory.Sanity
import Canon.Lemmas.Bordism.EulerCharExamples
import Canon.Lemmas.Bordism.GluingUnique
import Canon.Lemmas.Bordism.TwoClosed
import Canon.Lemmas.Bordism.TwoEulerChar
import Canon.Manifold.Orientation.ModelChange
import Canon.Manifold.Orientation.Sphere
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

/-!
# Tests of topological quantum field theories with corners

Examples.  For an additive symmetric tensor category `A`, the constant 2-functor at `A`, which
sends every cobordism to the identity functor, is a theory with corners (`constTheory`): its
value on every closed manifold is the unit object, and its value on every cobordism between closed
manifolds is the identity.  The Euler characteristic theory at a non-zero complex number `u`
(`eulerTheory`) multiplies by `u ^ (χ W - χ g)` for a cobordism `W` from `f` to `g`; this is
additive under both gluings, and the number of the sphere `S²` in it is `u²`
(`exists_closedNumber_eulerTheory`).

Values on closed manifolds.  For every theory `Z`: the value on the empty closed manifold is the
unit object; the value on a disjoint union of closed manifolds is the tensor product of the
values, naturally in the cobordisms; closed manifolds related by an orientation-preserving
diffeomorphism have isomorphic values; equivalent cobordisms have the same value, the cylinder
has the identity as value, and the value of a cobordism glued from two is the composite of the
two values.  A closed manifold of the top dimension, a cobordism from the empty manifold to
itself, has an endomorphism of the unit object as value (`closedNumber`); the number of the
empty manifold is the identity, and the number of two manifolds glued along the empty manifold
is the product of the numbers.

Values on cobordisms.  The functor of a glued cobordism is the composite of the two functors, up
to the isomorphism `compIso`, the functor of a cylinder is the identity, up to `idIso`, and the
functors are additive.  Through `compIso`, the natural transformation of a horizontal composite
of two 2-cells is the horizontal composite of the two natural transformations.  The tensor
product of the category of the empty manifold is additive in each variable.

Twists.  Any two closed manifolds have exactly one twist (`existsUnique_isTwist`), and a theory
carries it to the symmetry of the category of the empty manifold, so the twists of two manifolds
in the two orders have inverse values (`closedValues_map_twist`); besides the tensor functor
this is the only law of a theory (`exists_mk_iff`).

What fails.  The rule which sends every closed manifold to a zero object is not the restriction
of a theory, unless the unit object is zero (`not_isZero_closedValues_id`).
-/

namespace BordismB.CornerTQFTSanity

open CategoryTheory Bicategory MonoidalCategory
open Oriented (CobBicat)
open Oriented.CobBicat (emptyObj IsTwist closedValues)

universe v u

noncomputable section

variable {m : ℕ}

instance : IsEmpty (emptyObj m).as.carrier :=
  inferInstanceAs (IsEmpty (ClosedOrientedManifold.empty m).carrier)

/-! ### The constant theory -/

/-- The constant 2-functor at an additive category `A`: every object goes to `A`, every 1-cell
to the identity functor and every 2-cell to the identity transformation. -/
def constPseudofunctor (C : Type 1) [Bicategory.{1, 1} C] (A : AdditiveCat.{v, u}) :
    Pseudofunctor C AdditiveCat.{v, u} where
  obj _ := A
  map _ := 𝟙 A
  map₂ _ := 𝟙 (𝟙 A)
  mapId _ := Iso.refl _
  mapComp _ _ := (Bicategory.leftUnitor (𝟙 A)).symm

section Unit

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

private theorem unit_natural_left :
    𝟙 (𝟙_ C) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C) := by
  simp

private theorem unit_natural_right :
    𝟙_ C ◁ 𝟙 (𝟙_ C) ≫ (λ_ (𝟙_ C)).hom = (λ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C) := by
  simp

private theorem unit_associativity :
    (λ_ (𝟙_ C)).hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C) =
      (α_ (𝟙_ C) (𝟙_ C) (𝟙_ C)).hom ≫ 𝟙_ C ◁ (λ_ (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom := by
  rw [Category.comp_id, MonoidalCategory.unitors_equal, ← MonoidalCategory.triangle_assoc,
    ← MonoidalCategory.unitors_equal]

private theorem unit_left_unitality :
    (λ_ (𝟙_ C)).hom = (Iso.refl (𝟙_ C)).hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C) := by
  simp

private theorem unit_braiding [BraidedCategory C] :
    (λ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C) = (β_ (𝟙_ C) (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom := by
  rw [Category.comp_id, braiding_leftUnitor, MonoidalCategory.unitors_equal]

private theorem unit_right_unitality :
    (ρ_ (𝟙_ C)).hom = 𝟙_ C ◁ (Iso.refl (𝟙_ C)).hom ≫ (λ_ (𝟙_ C)).hom ≫ 𝟙 (𝟙_ C) := by
  simp [MonoidalCategory.unitors_equal]

end Unit

instance (m : ℕ) (A : AdditiveCat.{v, u}) [MonoidalCategory A.carrier] :
    MonoidalCategory ((constPseudofunctor (CobBicat m) A).obj (emptyObj m)).carrier :=
  inferInstanceAs (MonoidalCategory A.carrier)

instance (m : ℕ) (A : AdditiveCat.{v, u}) [MonoidalCategory A.carrier]
    [SymmetricCategory A.carrier] :
    SymmetricCategory ((constPseudofunctor (CobBicat m) A).obj (emptyObj m)).carrier :=
  inferInstanceAs (SymmetricCategory A.carrier)

instance (m : ℕ) (A : AdditiveCat.{v, u}) [MonoidalCategory A.carrier]
    [MonoidalPreadditive A.carrier] :
    MonoidalPreadditive ((constPseudofunctor (CobBicat m) A).obj (emptyObj m)).carrier :=
  inferInstanceAs (MonoidalPreadditive A.carrier)

/-- The constant theory with corners at an additive symmetric tensor category `A`: the constant
2-functor at `A`, with the tensor product of `A` on the category of the empty manifold. -/
def constTheory (m : ℕ) (A : AdditiveCat.{v, u}) [MonoidalCategory A.carrier]
    [SymmetricCategory A.carrier] [MonoidalPreadditive A.carrier] :
    TQFTWithCorners.{v, u} m where
  toPseudofunctor := constPseudofunctor (CobBicat m) A
  restriction := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => MonoidalCategory.leftUnitor _
      μIso_hom_natural_left := fun _ _ => unit_natural_left A.carrier
      μIso_hom_natural_right := fun _ _ => unit_natural_right A.carrier
      associativity := fun _ _ _ => unit_associativity A.carrier
      left_unitality := fun _ => unit_left_unitality A.carrier
      right_unitality := fun _ => unit_right_unitality A.carrier }
  map_twist _ _ := unit_braiding A.carrier

/-- The constant theory at `A` takes the unit object of `A` as value on every closed manifold,
and the identity on every cobordism between closed manifolds. -/
theorem closedValues_constTheory (m : ℕ) (A : AdditiveCat.{v, u})
    [MonoidalCategory A.carrier] [SymmetricCategory A.carrier] [MonoidalPreadditive A.carrier]
    {M M' : emptyObj m ⟶ emptyObj m}
    (N : M ⟶ M') :
    (closedValues (constTheory m A).toPseudofunctor).obj M = 𝟙_ A.carrier ∧
      (closedValues (constTheory m A).toPseudofunctor).map N = 𝟙 (𝟙_ A.carrier) :=
  ⟨rfl, rfl⟩

variable (Z : TQFTWithCorners.{v, u} m)

/-! ### Values on closed manifolds -/

/-- The identity 1-cell of the object of the empty manifold is the empty closed manifold: its
cobordism has no points. -/
theorem isEmpty_hom_id_emptyObj (m : ℕ) :
    IsEmpty (cylinder (emptyObj m).as).carrier :=
  CobBicat.isEmpty_id_emptyObj m

/-- The value of a theory on the empty closed manifold is the unit object. -/
theorem nonempty_iso_unit :
    Nonempty (𝟙_ (Z.toPseudofunctor.obj (emptyObj m)).carrier ≅
      (closedValues Z.toPseudofunctor).obj (𝟙 (emptyObj m))) :=
  ⟨Functor.Monoidal.εIso (closedValues Z.toPseudofunctor)⟩

include Z in
/-- When the unit object of the category of the empty manifold is not a zero object, the value
of a theory on the empty closed manifold is not a zero object: the rule which sends every closed
manifold to zero is not the restriction of a theory. -/
theorem not_isZero_closedValues_id
    (h : ¬ Limits.IsZero (𝟙_ (Z.toPseudofunctor.obj (emptyObj m)).carrier)) :
    ¬ Limits.IsZero ((closedValues Z.toPseudofunctor).obj (𝟙 (emptyObj m))) :=
  fun h' => h (h'.of_iso (Functor.Monoidal.εIso (closedValues Z.toPseudofunctor)))

/-- The value of a theory on a disjoint union of closed manifolds is the tensor product of the
values, and the value on a disjoint union of cobordisms is the tensor product of the values,
through these isomorphisms. -/
theorem μIso_natural {M₁ M₁' M₂ M₂' : emptyObj m ⟶ emptyObj m} (N₁ : M₁ ⟶ M₁') (N₂ : M₂ ⟶ M₂') :
    ((closedValues Z.toPseudofunctor).map N₁ ⊗ₘ (closedValues Z.toPseudofunctor).map N₂) ≫
        (Functor.Monoidal.μIso (closedValues Z.toPseudofunctor) M₁' M₂').hom =
      (Functor.Monoidal.μIso (closedValues Z.toPseudofunctor) M₁ M₂).hom ≫
        (closedValues Z.toPseudofunctor).map
          (Bicategory.whiskerRight N₁ M₂ ≫ Bicategory.whiskerLeft M₁' N₂) := by
  have h := Functor.LaxMonoidal.μ_natural (closedValues Z.toPseudofunctor) N₁ N₂
  rw [MonoidalCategory.tensorHom_def N₁ N₂] at h
  exact h

include Z in
/-- Closed manifolds related by an orientation-preserving diffeomorphism have isomorphic
values. -/
theorem nonempty_iso_closedValues_of_equiv {M M' : emptyObj m ⟶ emptyObj m}
    (h : BordismB.Equiv (M := (emptyObj m).as) (N := (emptyObj m).as) M M') :
    Nonempty ((closedValues Z.toPseudofunctor).obj M ≅
      (closedValues Z.toPseudofunctor).obj M') :=
  (Oriented.CobBicat.Sanity.nonempty_iso_of_equiv h).map (closedValues Z.toPseudofunctor).mapIso

include Z in
/-- Equivalent cobordisms between closed manifolds have the same value, and the cylinder over a
closed manifold has the identity as value. -/
theorem closedValues_map_of_equiv {M M' : emptyObj m ⟶ emptyObj m}
    (W W' : TwoBordism (M := (emptyObj m).as) (N := (emptyObj m).as) M M') (h : W.Equiv W') :
    (closedValues Z.toPseudofunctor).map (TwoBordism.Class.mk W) =
        (closedValues Z.toPseudofunctor).map (TwoBordism.Class.mk W') ∧
      (closedValues Z.toPseudofunctor).map (TwoBordism.Class.mk
        (TwoBordism.cylinder (M := (emptyObj m).as) (N := (emptyObj m).as) M) : M ⟶ M) = 𝟙 _ :=
  ⟨congrArg (closedValues Z.toPseudofunctor).map (TwoBordism.Class.mk_eq_mk_iff.2 h),
    (congrArg (closedValues Z.toPseudofunctor).map
      (CornerBicatSanity.id₂_eq M)).trans
      ((closedValues Z.toPseudofunctor).map_id M)⟩

include Z in
/-- A theory respects gluing: the value of a class of cobordisms which is a vertical composite
of the classes of `N` and `N'`, glued along a closed manifold, is the composite of the values
of `N` and `N'`. -/
theorem closedValues_map_of_isVComp {M M' M'' : emptyObj m ⟶ emptyObj m} (N : M ⟶ M')
    (N' : M' ⟶ M'') (κ : M ⟶ M'')
    (h : TwoBordism.Class.IsVComp (M := (emptyObj m).as) (N := (emptyObj m).as) N N' κ) :
    (closedValues Z.toPseudofunctor).map κ =
      (closedValues Z.toPseudofunctor).map N ≫ (closedValues Z.toPseudofunctor).map N' :=
  (congrArg (closedValues Z.toPseudofunctor).map
    ((CornerBicatSanity.isVComp_iff N N' κ).1 h)).trans ((closedValues Z.toPseudofunctor).map_comp N N')

/-- The number of a closed manifold of the top dimension, a 2-cell `N` from the empty closed
manifold to itself: the endomorphism of the unit object which corresponds to the value of `N`
under the isomorphism of the unit object with the value of the empty closed manifold. -/
def closedNumber (N : 𝟙 (emptyObj m) ⟶ 𝟙 (emptyObj m)) :
    𝟙_ (Z.toPseudofunctor.obj (emptyObj m)).carrier ⟶
      𝟙_ (Z.toPseudofunctor.obj (emptyObj m)).carrier :=
  (Functor.Monoidal.εIso (closedValues Z.toPseudofunctor)).hom ≫
    (closedValues Z.toPseudofunctor).map N ≫
      (Functor.Monoidal.εIso (closedValues Z.toPseudofunctor)).inv

/-- The number of the empty manifold is the identity, and the number of two closed manifolds
glued along the empty closed manifold, their disjoint union, is the product of the numbers. -/
theorem closedNumber_id_comp (N N' : 𝟙 (emptyObj m) ⟶ 𝟙 (emptyObj m)) :
    closedNumber Z (𝟙 _) = 𝟙 _ ∧
      closedNumber Z (N ≫ N') = closedNumber Z N ≫ closedNumber Z N' := by
  refine ⟨?_, ?_⟩
  · simp [closedNumber]
  · simp [closedNumber]

/-- In the constant theory every closed manifold of the top dimension has the number `1`. -/
theorem closedNumber_constTheory (m : ℕ) (A : AdditiveCat.{v, u})
    [MonoidalCategory A.carrier] [SymmetricCategory A.carrier] [MonoidalPreadditive A.carrier]
    (N : 𝟙 (emptyObj m) ⟶ 𝟙 (emptyObj m)) : closedNumber (constTheory m A) N = 𝟙 _ := by
  have h : (closedValues (constTheory m A).toPseudofunctor).map N = 𝟙 _ := rfl
  simp [closedNumber, h]

/-! ### Twists -/

/-- Every two closed manifolds have exactly one twist. -/
theorem existsUnique_isTwist (m : ℕ) (f g : emptyObj m ⟶ emptyObj m) :
    ∃! η : f ≫ g ⟶ g ≫ f, IsTwist η := by
  have hK :=
    isGluing_glueL_glueR (M := (emptyObj m).as) (N := (emptyObj m).as) (P := (emptyObj m).as)
    f g
  obtain ⟨⟨c₁, c₂⟩, ⟨i₁, i₂⟩, ⟨hcov, heq⟩, h₁, h₂, -, -, -⟩ :=
    isGluing_glueL_glueR (M := (emptyObj m).as) (N := (emptyObj m).as) (P := (emptyObj m).as) g f
  have hK' : IsGluing (M := (emptyObj m).as) (N := (emptyObj m).as) (P := (emptyObj m).as)
      f g (g ≫ f) (glueR g f) (glueL g f) :=
    ⟨⟨c₂, c₁⟩, ⟨i₂, i₁⟩,
      ⟨by rw [Set.union_comm]; exact hcov,
        fun w₁ w₂ => ⟨fun h => ((heq w₂ w₁).1 h.symm).elim fun y _ => isEmptyElim y,
          fun ⟨y, _⟩ => isEmptyElim y⟩⟩,
      fun w _ => h₂ w fun ⟨p, _, _⟩ => isEmptyElim p.2,
      fun w _ => h₁ w fun ⟨p, _, _⟩ => isEmptyElim p.2,
      fun y => isEmptyElim y,
      ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩, ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩⟩
  obtain ⟨ψ, hψ₁, hψ₂⟩ := hK.exists_comparison hK'
  let Ψ := (hK.isLocalDiffeomorph_comparison hK' hψ₁ hψ₂).diffeomorphOfBijective
    (hK.bijective_comparison hK' hψ₁ hψ₂)
  refine ⟨TwoBordism.Class.mk (TwoBordism.mappingCylinder Ψ
    (hK.preserves_comparison hK' hψ₁ hψ₂) ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩),
    ⟨ψ, ⟨Ψ, _, _, _, fun _ => rfl, rfl⟩, hψ₁, hψ₂⟩, ?_⟩
  rintro η ⟨Θ, ⟨Φ, _, _, _, hΦ, hη⟩, hΘ₁, hΘ₂⟩
  refine hη.trans ?_
  have : Φ = Ψ := Diffeomorph.ext fun x => by
    refine (hΦ x).trans ?_
    rcases hK.exists_eq x with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · exact (hΘ₁ w).trans (hψ₁ w).symm
    · exact (hΘ₂ w).trans (hψ₂ w).symm
  subst this
  rfl

include Z in
/-- Any two closed manifolds have exactly one twist, and every theory carries it to the symmetry
of the category of the empty manifold, read through the isomorphisms of the tensor product of
values: the law on twists is not vacuous. -/
theorem exists_isTwist_map (M M' : EndMonoidal (emptyObj m)) :
    ∃ η : M ⊗ M' ⟶ M' ⊗ M, IsTwist η ∧ (∀ θ : M ⊗ M' ⟶ M' ⊗ M, IsTwist θ → θ = η) ∧
      (closedValues Z.toPseudofunctor).map η =
        (Functor.Monoidal.μIso (closedValues Z.toPseudofunctor) M M').inv ≫ (β_ _ _).hom ≫
          (Functor.Monoidal.μIso (closedValues Z.toPseudofunctor) M' M).hom := by
  obtain ⟨η, hη, huniq⟩ := existsUnique_isTwist m M M'
  exact ⟨η, hη, huniq, (Iso.eq_inv_comp _).2 (Z.map_twist η hη)⟩

/-- Two closed manifolds have one twist, so a theory gives their exchange one value. -/
theorem existsUnique_isTwist_and_value :
    (∀ (m : ℕ) (f g : emptyObj m ⟶ emptyObj m), ∃! η : f ≫ g ⟶ g ≫ f, IsTwist η) ∧
      ∀ (m : ℕ) (Z : TQFTWithCorners.{0, 0} m) (f g : emptyObj m ⟶ emptyObj m)
        (η θ : f ≫ g ⟶ g ≫ f), IsTwist η → IsTwist θ →
        (CobBicat.closedValues Z.toPseudofunctor).map η =
          (CobBicat.closedValues Z.toPseudofunctor).map θ :=
  ⟨existsUnique_isTwist, fun m Z f g _ _ hη hθ =>
    congrArg _ ((existsUnique_isTwist m f g).unique hη hθ)⟩

/-- The value of a twist is the symmetry, read through the isomorphisms of the tensor product of
values, and the twists of two closed manifolds in the two orders have inverse values. -/
theorem closedValues_map_twist {M M' : EndMonoidal (emptyObj m)} (η : M ⊗ M' ⟶ M' ⊗ M)
    (θ : M' ⊗ M ⟶ M ⊗ M') (hη : IsTwist η) (hθ : IsTwist θ) :
    (closedValues Z.toPseudofunctor).map η =
        (Functor.Monoidal.μIso (closedValues Z.toPseudofunctor) M M').inv ≫ (β_ _ _).hom ≫
          (Functor.Monoidal.μIso (closedValues Z.toPseudofunctor) M' M).hom ∧
      (closedValues Z.toPseudofunctor).map η ≫ (closedValues Z.toPseudofunctor).map θ =
        𝟙 _ := by
  have h₁ := Z.map_twist η hη
  have h₂ := Z.map_twist θ hθ
  refine ⟨(Iso.eq_inv_comp _).2 h₁, ?_⟩
  rw [(Iso.eq_inv_comp (Functor.Monoidal.μIso _ M M')).2 h₁,
    (Iso.eq_inv_comp (Functor.Monoidal.μIso _ M' M)).2 h₂]
  simp

/-- A 2-functor with a symmetric tensor structure on the category of the empty manifold and a
monoidal structure on its values on closed manifolds makes a theory exactly when the value of
every twist is the symmetry, read through the isomorphisms of that monoidal structure. -/
theorem exists_mk_iff (F : Pseudofunctor (CobBicat m) AdditiveCat.{v, u})
    [MonoidalCategory (F.obj (emptyObj m)).carrier]
    [SymmetricCategory (F.obj (emptyObj m)).carrier]
    [MonoidalPreadditive (F.obj (emptyObj m)).carrier] (r : (closedValues F).Monoidal) :
    (∃ h, (TQFTWithCorners.mk F r h).toPseudofunctor = F) ↔
      ∀ {M M' : EndMonoidal (emptyObj m)} (η : M ⊗ M' ⟶ M' ⊗ M), IsTwist η →
        (closedValues F).map η = (Functor.Monoidal.μIso (closedValues F) M M').inv ≫
          (β_ _ _).hom ≫ (Functor.Monoidal.μIso (closedValues F) M' M).hom :=
  ⟨fun ⟨h, _⟩ _ _ η hη => (Iso.eq_inv_comp _).2 (h η hη),
    fun h => ⟨fun η hη => (Iso.eq_inv_comp (Functor.Monoidal.μIso (closedValues F) _ _)).1
      (h η hη), rfl⟩⟩

/-! ### The Euler characteristic theory -/

section Euler

open TwoBordism.Class (eulerDefect)

/-- The additive category of complex vector spaces. -/
abbrev complexModules : AdditiveCat.{0, 1} where
  carrier := Cat.of (ModuleCat.{0} ℂ)
  preadditive := inferInstanceAs (Preadditive (ModuleCat.{0} ℂ))
  hasFiniteBiproducts :=
    haveI : Limits.HasFiniteBiproducts (ModuleCat.{0} ℂ) := Limits.HasFiniteBiproducts.of_hasFiniteProducts
    inferInstanceAs (Limits.HasFiniteBiproducts (ModuleCat.{0} ℂ))

/-- The multiplication by a scalar, natural in the vector space. -/
def scalarNat (c : ℂ) : 𝟭 (ModuleCat.{0} ℂ) ⟶ 𝟭 (ModuleCat.{0} ℂ) where
  app X := c • 𝟙 X
  naturality X Y f := by simp

/-- The multiplication by a scalar, as a 2-cell from the identity functor of vector spaces
to itself. -/
def scalar (c : ℂ) : (𝟙 complexModules : complexModules ⟶ complexModules) ⟶ 𝟙 complexModules :=
  ⟨NatTrans.toCatHom₂ (scalarNat c)⟩

/-- Two 2-cells with the same components are equal. -/
theorem scalar_ext {c d : (𝟙 complexModules : complexModules ⟶ complexModules) ⟶ 𝟙 complexModules}
    (h : ∀ X, c.hom.toNatTrans.app X = d.hom.toNatTrans.app X) : c = d :=
  Bicategory.LocallyInduced.Hom₂.ext (Cat.Hom₂.ext (NatTrans.ext (funext h)))

/-- The multiplication by `1` is the identity. -/
theorem scalar_one : scalar 1 = 𝟙 (𝟙 complexModules) :=
  scalar_ext fun (X : ModuleCat.{0} ℂ) => one_smul ℂ (𝟙 X)

/-- The multiplication by a product is the composite. -/
theorem scalar_mul (c d : ℂ) : scalar (c * d) = scalar c ≫ scalar d :=
  scalar_ext fun (X : ModuleCat.{0} ℂ) => by
    change (c * d) • 𝟙 X = (c • 𝟙 X) ≫ (d • 𝟙 X)
    simp [smul_smul, mul_comm]

/-- A scalar whiskered on the left by the identity functor. -/
theorem scalar_whiskerLeft (c : ℂ) :
    Bicategory.whiskerLeft (𝟙 complexModules) (scalar c) =
      (Bicategory.leftUnitor (𝟙 complexModules)).hom ≫ scalar c ≫ (Bicategory.leftUnitor (𝟙 complexModules)).inv :=
  Bicategory.id_whiskerLeft _

/-- A scalar whiskered on the right by the identity functor. -/
theorem scalar_whiskerRight (c : ℂ) :
    Bicategory.whiskerRight (scalar c) (𝟙 complexModules) =
      (Bicategory.rightUnitor (𝟙 complexModules)).hom ≫ scalar c ≫ (Bicategory.rightUnitor (𝟙 complexModules)).inv :=
  Bicategory.whiskerRight_id _

/-- The weight `u ^ (χ W - χ g)` of the class of a bordism `W` from `f` to `g`. -/
def weight {a b : CobBicat m} {f g : a ⟶ b} (u : ℂˣ) (η : f ⟶ g) : ℂ :=
  ((u ^ eulerDefect (M := a.as) (N := b.as) η : ℂˣ) : ℂ)

/-- Whiskering on the left keeps the weight. -/
theorem weight_whiskerLeft {a b c : CobBicat m} (u : ℂˣ) (f : a ⟶ b) {g h : b ⟶ c} (η : g ⟶ h) :
    weight u (f ◁ η) = weight u η := by
  rw [weight, weight, CobBicat.whiskerLeft_eq, TwoBordism.Class.eulerDefect_hglue, TwoBordism.Class.eulerDefect_id, zero_add]

/-- Whiskering on the right keeps the weight. -/
theorem weight_whiskerRight {a b c : CobBicat m} (u : ℂˣ) {f g : a ⟶ b} (η : f ⟶ g) (h : b ⟶ c) :
    weight u (η ▷ h) = weight u η := by
  rw [weight, weight, CobBicat.whiskerRight_eq, TwoBordism.Class.eulerDefect_hglue, TwoBordism.Class.eulerDefect_id, add_zero]

/-- An identity has weight `1`. -/
theorem weight_id {a b : CobBicat m} (u : ℂˣ) (f : a ⟶ b) : weight u (𝟙 f) = 1 := by
  simp [weight, CobBicat.id₂_eq, TwoBordism.Class.eulerDefect_id]

/-- The weight of a vertical composite is the product. -/
theorem weight_comp {a b : CobBicat m} {f g h : a ⟶ b} (u : ℂˣ) (η : f ⟶ g) (θ : g ⟶ h) :
    weight u (η ≫ θ) = weight u η * weight u θ := by
  rw [weight, weight, weight, CobBicat.comp₂_eq, TwoBordism.Class.eulerDefect_vcomp, zpow_add, Units.val_mul]

/-- A class of Euler defect zero has weight `1`. -/
theorem weight_eq_one_of_defect {a b : CobBicat m} {f g : a ⟶ b} (u : ℂˣ) {η : f ⟶ g}
  (h : eulerDefect (M := a.as) (N := b.as) η = 0) : weight u η = 1 := by
  simp [weight, h]

/-- The Euler 2-functor: every object goes to the vector spaces, every 1-cell to the identity
functor and every 2-cell to the multiplication by its weight. -/
def eulerPseudofunctor (m : ℕ) (u : ℂˣ) : Pseudofunctor (CobBicat m) AdditiveCat.{0, 1} where
  obj _ := complexModules
  map _ := 𝟙 complexModules
  map₂ η := scalar (weight u η)
  mapId _ := Iso.refl _
  mapComp _ _ := (Bicategory.leftUnitor (𝟙 complexModules)).symm
  map₂_id f := by rw [weight_id, scalar_one]
  map₂_comp η θ := by rw [weight_comp, scalar_mul]
  map₂_whisker_left := by
    intro a b c f g h η
    rw [weight_whiskerLeft, scalar_whiskerLeft]
    simp
  map₂_whisker_right η h := by
    rw [weight_whiskerRight, scalar_whiskerRight]
    simp [Bicategory.unitors_equal, Bicategory.unitors_inv_equal]
  map₂_associator f g h := by
    rw [weight_eq_one_of_defect u (by exact TwoBordism.Class.eulerDefect_ofDiffeo _), scalar_one]
    simp [Bicategory.unitors_inv_equal]
  map₂_left_unitor f := by
    rw [weight_eq_one_of_defect u (by exact TwoBordism.Class.eulerDefect_ofDiffeo _), scalar_one]
    simp
  map₂_right_unitor f := by
    rw [weight_eq_one_of_defect u (by exact TwoBordism.Class.eulerDefect_ofDiffeo _), scalar_one]
    simp [Bicategory.unitors_inv_equal]

/-- A twist has weight `1`. -/
theorem weight_isTwist {f g : emptyObj m ⟶ emptyObj m} (u : ℂˣ) {η : f ≫ g ⟶ g ≫ f} (h : IsTwist η) :
    weight u η = 1 := by
  refine weight_eq_one_of_defect u ?_
  obtain ⟨Θ, ⟨Ψ, h₁, h₂, h₃, -, rfl⟩, -⟩ := h
  exact TwoBordism.Class.eulerDefect_ofDiffeo ⟨Ψ, h₁, h₂, h₃⟩

instance (u : ℂˣ) : MonoidalCategory ((eulerPseudofunctor m u).obj (emptyObj m)).carrier :=
  inferInstanceAs (MonoidalCategory (ModuleCat.{0} ℂ))
instance (u : ℂˣ) : SymmetricCategory ((eulerPseudofunctor m u).obj (emptyObj m)).carrier :=
  inferInstanceAs (SymmetricCategory (ModuleCat.{0} ℂ))
instance (u : ℂˣ) : MonoidalPreadditive ((eulerPseudofunctor m u).obj (emptyObj m)).carrier :=
  inferInstanceAs (MonoidalPreadditive (ModuleCat.{0} ℂ))

private theorem smul_natural_left (c : ℂ) :
    (c • 𝟙 (𝟙_ (ModuleCat.{0} ℂ))) ▷ 𝟙_ (ModuleCat.{0} ℂ) ≫ (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom =
      (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom ≫ (c • 𝟙 (𝟙_ (ModuleCat.{0} ℂ))) := by
  simp

private theorem smul_natural_right (c : ℂ) :
    𝟙_ (ModuleCat.{0} ℂ) ◁ (c • 𝟙 (𝟙_ (ModuleCat.{0} ℂ))) ≫ (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom =
      (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom ≫ (c • 𝟙 (𝟙_ (ModuleCat.{0} ℂ))) := by
  simp



/-- The Euler characteristic theory with corners at a non-zero number `u`. -/
def eulerTheory (m : ℕ) (u : ℂˣ) : TQFTWithCorners.{0, 1} m where
  toPseudofunctor := eulerPseudofunctor m u
  restriction := Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => MonoidalCategory.leftUnitor _
      μIso_hom_natural_left := fun {X Y} N Z => by
        change ((weight u N • 𝟙 (𝟙_ (ModuleCat.{0} ℂ)))) ▷ 𝟙_ (ModuleCat.{0} ℂ) ≫ (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom =
          (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom ≫ (weight u (Bicategory.whiskerRight N Z) • 𝟙 (𝟙_ (ModuleCat.{0} ℂ)))
        rw [weight_whiskerRight]
        exact smul_natural_left _
      μIso_hom_natural_right := fun {X Y} Z N => by
        change 𝟙_ (ModuleCat.{0} ℂ) ◁ ((weight u N • 𝟙 (𝟙_ (ModuleCat.{0} ℂ)))) ≫ (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom =
          (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom ≫ (weight u (Bicategory.whiskerLeft Z N) • 𝟙 (𝟙_ (ModuleCat.{0} ℂ)))
        rw [weight_whiskerLeft]
        exact smul_natural_right _
      associativity := fun X Y Z => by
        change (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom ▷ _ ≫ (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom ≫ (weight u (Bicategory.associator X Y Z).hom • 𝟙 (𝟙_ (ModuleCat.{0} ℂ))) = _
        rw [weight_eq_one_of_defect u (by exact TwoBordism.Class.eulerDefect_ofDiffeo _), one_smul]
        exact unit_associativity (ModuleCat.{0} ℂ)
      left_unitality := fun X => by
        change _ = (Iso.refl (𝟙_ (ModuleCat.{0} ℂ))).hom ▷ _ ≫ (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom ≫ (weight u (Bicategory.leftUnitor X).hom • 𝟙 (𝟙_ (ModuleCat.{0} ℂ)))
        rw [weight_eq_one_of_defect u (by exact TwoBordism.Class.eulerDefect_ofDiffeo _), one_smul]
        exact unit_left_unitality (ModuleCat.{0} ℂ)
      right_unitality := fun X => by
        change _ = _ ◁ (Iso.refl (𝟙_ (ModuleCat.{0} ℂ))).hom ≫ (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom ≫ (weight u (Bicategory.rightUnitor X).hom • 𝟙 (𝟙_ (ModuleCat.{0} ℂ)))
        rw [weight_eq_one_of_defect u (by exact TwoBordism.Class.eulerDefect_ofDiffeo _), one_smul]
        exact unit_right_unitality (ModuleCat.{0} ℂ) }
  map_twist η hη := by
    have e : (weight u η • 𝟙 (𝟙_ (ModuleCat.{0} ℂ))) = 𝟙 _ := by
      rw [weight_isTwist u hη]
      exact one_smul ℂ _
    exact (congrArg ((λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom ≫ ·) e).trans
      (unit_braiding (ModuleCat.{0} ℂ))

/-- The value of the Euler theory on a cobordism between closed manifolds is the multiplication
by its weight. -/
theorem closedValues_eulerTheory (u : ℂˣ) {M M' : emptyObj m ⟶ emptyObj m} (N : M ⟶ M') :
  (closedValues (eulerTheory m u).toPseudofunctor).map N = (weight u N • 𝟙 (𝟙_ (ModuleCat.{0} ℂ))) := rfl


namespace Sphere
open Manifold
open scoped ContDiff

/-- `ℝ²` as `ℝ × ℝ`. -/
def splitTwo : EuclideanSpace ℝ (Fin 2) ≃L[ℝ]
    EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun p => (WithLp.toLp 2 ![p 0], WithLp.toLp 2 ![p 1])
      map_add' := fun p q => by
        refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i <;> simp
      map_smul' := fun c p => by
        refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i <;> simp
      invFun := fun p => WithLp.toLp 2 ![p.1 0, p.2 0]
      left_inv := fun p => PiLp.ext fun i => by fin_cases i <;> simp
      right_inv := fun p => by
        refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_) <;> fin_cases i <;> simp }

/-- The exponential chart of `[0, ∞) × [0, ∞)` by `ℝ²`. -/
def cornerChart : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2))
    (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (0 + 1))) :=
  splitTwo.toHomeomorph.toOpenPartialHomeomorph ≫ₕ
    (EuclideanHalfSpace.expChart 1).prod (EuclideanHalfSpace.expChart 1)

/-- The chart is defined on all of `ℝ²`. -/
theorem source_cornerChart : cornerChart.source = Set.univ :=
  Set.eq_univ_of_forall fun _ => ⟨trivial, Set.mem_univ _, Set.mem_univ _⟩

/-- The chart is smooth. -/
theorem contMDiffOn_cornerChart (k : WithTop ℕ∞) :
    ContMDiffOn (𝓡 2) ((𝓡∂ 1).prod (𝓡∂ (0 + 1))) k cornerChart cornerChart.source := by
  refine contMDiffOn_of_contDiffOn_model cornerChart.continuousOn ?_
  refine ContDiff.contDiffOn ?_
  have h : ContDiff ℝ k ((𝓡∂ 1) ∘ EuclideanHalfSpace.expChart 1 ∘ (𝓡 1).symm) := by
    rw [← contDiffOn_univ, ← ModelWithCorners.Boundaryless.range_eq_univ (I := 𝓡 1)]
    exact EuclideanHalfSpace.contDiffOn_expChart 1 k
  exact ((h.comp contDiff_fst).prodMk (h.comp contDiff_snd)).comp splitTwo.contDiff

/-- The inverse of the chart is smooth. -/
theorem contMDiffOn_cornerChart_symm (k : WithTop ℕ∞) :
    ContMDiffOn ((𝓡∂ 1).prod (𝓡∂ (0 + 1))) (𝓡 2) k cornerChart.symm cornerChart.target := by
  refine contMDiffOn_of_contDiffOn_model cornerChart.symm.continuousOn ?_
  refine splitTwo.symm.contDiff.comp_contDiffOn (ContDiffOn.prodMk
    ((EuclideanHalfSpace.contDiffOn_expChart_symm 1 k).comp contDiff_fst.contDiffOn ?_)
    ((EuclideanHalfSpace.contDiffOn_expChart_symm 1 k).comp contDiff_snd.contDiffOn ?_))
  · rintro z ⟨hz, w, rfl⟩
    exact ⟨hz.1.1, w.1, rfl⟩
  · rintro z ⟨hz, w, rfl⟩
    exact ⟨hz.1.2, w.2, rfl⟩

/-- The unit sphere of `ℝ³`. -/
abbrev UnitSphere : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 + 1))) 1

/-- The charts of the sphere land in the domain of the change of model. -/
theorem chartAt_mem_source (x : UnitSphere) :
    chartAt (EuclideanSpace ℝ (Fin 2)) x x ∈ cornerChart.source :=
  source_cornerChart.symm ▸ Set.mem_univ _

/-- The sphere `S²` charted over `[0, ∞) × [0, ∞)`. -/
abbrev CornerSphere : Type := ModelChange cornerChart UnitSphere chartAt_mem_source

instance {k : WithTop ℕ∞} [IsManifold (𝓡 2) k UnitSphere] :
    IsManifold ((𝓡∂ 1).prod (𝓡∂ (0 + 1))) k CornerSphere :=
  ModelChange.isManifold (𝓡 2) _ (contMDiffOn_cornerChart k) (contMDiffOn_cornerChart_symm k) _ _

instance : BoundarylessManifold ((𝓡∂ 1).prod (𝓡∂ (0 + 1))) CornerSphere where
  isInteriorPoint' x := by
    have h : chartAt (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace (0 + 1))) x x ∈
        cornerChart.target := cornerChart.map_source (chartAt_mem_source x)
    change extChartAt _ x x ∈ interior (Set.range ((𝓡∂ 1).prod (𝓡∂ (0 + 1))))
    rw [ModelWithCorners.range_prod, interior_prod_eq,
      interior_range_modelWithCornersEuclideanHalfSpace]
    exact h.1

end Sphere

open AlgebraicTopology

/-- The number of the sphere `S²` in the Euler theory at `u` is `u²`, the power of `u` by its
Euler characteristic. -/
theorem exists_closedNumber_eulerTheory (u : ℂˣ) :
    ∃ N : 𝟙 (emptyObj 0) ⟶ 𝟙 (emptyObj 0),
      closedNumber (eulerTheory 0 u) N = ((u : ℂ) ^ 2) • 𝟙 (𝟙_ (ModuleCat.{0} ℂ)) := by
  have h : IsEmpty (BordismB.cylinder (emptyObj 0).as).carrier := isEmpty_cylinder_carrier _
  refine ⟨TwoBordism.Class.mk (TwoBordism.ofClosed (BordismB.cylinder (emptyObj 0).as)
    (BordismB.cylinder (emptyObj 0).as) Sphere.CornerSphere
    (Manifold.ModelChange.orientation (Sphere.contMDiffOn_cornerChart 1)
      (Sphere.contMDiffOn_cornerChart_symm 1) (Manifold.sphereOrientation 2))), ?_⟩
  have hs := ((isHomologyFinite_of_contractibleSpace (X := PUnit.{1})).prod_sphere 2).2
  rw [eulerCharacteristic_eq_of_homeomorph (Homeomorph.punitProd _)] at hs
  have hc : eulerCharacteristic Sphere.CornerSphere = 2 := by
    refine (eulerCharacteristic_eq_of_homeomorph (Y := Sphere.UnitSphere) ?_).trans (hs.trans ?_)
    · exact Homeomorph.refl _
    · rw [eulerCharacteristic_eq_one_of_contractibleSpace PUnit.{1}]
      norm_num
  have h0 : eulerCharacteristic (BordismB.cylinder (emptyObj 0).as).carrier = 0 :=
    eulerCharacteristic_of_isEmpty
  simp only [closedNumber, closedValues_eulerTheory]
  change 𝟙 _ ≫ (weight u _ • 𝟙 _) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id]
  congr 1
  rw [weight, TwoBordism.Class.eulerDefect_mk]
  change ((u ^ (eulerCharacteristic Sphere.CornerSphere -
    eulerCharacteristic (BordismB.cylinder (emptyObj 0).as).carrier) : ℂˣ) : ℂ) = _
  rw [hc, h0]
  norm_cast

/-- The Euler theory at `2` is not constant: some closed manifold has a number different from
`1`. -/
theorem exists_closedNumber_ne_id :
    ∃ N : 𝟙 (emptyObj 0) ⟶ 𝟙 (emptyObj 0),
      closedNumber (eulerTheory 0 (Units.mk0 2 two_ne_zero)) N ≠ 𝟙 (𝟙_ (ModuleCat.{0} ℂ)) := by
  obtain ⟨N, hN⟩ := exists_closedNumber_eulerTheory (Units.mk0 2 two_ne_zero)
  refine ⟨N, fun h => ?_⟩
  have h' : ((2 : ℂ) ^ 2) • (1 : ℂ) = 1 :=
    congrArg (fun f : 𝟙_ (ModuleCat.{0} ℂ) ⟶ 𝟙_ (ModuleCat.{0} ℂ) => f.hom (1 : ℂ)) (hN.symm.trans h)
  norm_num at h'

end Euler

/-! ### Values on cobordisms -/

/-- The functor of a composite of two cobordisms is the composite of the two functors, up to
this isomorphism. -/
def compIso {a b c : (CobBicat m)} (f : a ⟶ b) (g : b ⟶ c) :
    (Z.toPseudofunctor.map (f ≫ g)).hom.toFunctor ≅
      (Z.toPseudofunctor.map f).hom.toFunctor ⋙ (Z.toPseudofunctor.map g).hom.toFunctor where
  hom := (Z.toPseudofunctor.mapComp f g).hom.hom.toNatTrans
  inv := (Z.toPseudofunctor.mapComp f g).inv.hom.toNatTrans
  hom_inv_id := congrArg (fun θ => θ.hom.toNatTrans) (Z.toPseudofunctor.mapComp f g).hom_inv_id
  inv_hom_id := congrArg (fun θ => θ.hom.toNatTrans) (Z.toPseudofunctor.mapComp f g).inv_hom_id

/-- The functor of the identity 1-cell of an object, whose cobordism is a cylinder, is the
identity functor, up to this isomorphism. -/
def idIso (a : (CobBicat m)) :
    (Z.toPseudofunctor.map (𝟙 a)).hom.toFunctor ≅ 𝟭 (Z.toPseudofunctor.obj a).carrier where
  hom := (Z.toPseudofunctor.mapId a).hom.hom.toNatTrans
  inv := (Z.toPseudofunctor.mapId a).inv.hom.toNatTrans
  hom_inv_id := congrArg (fun θ => θ.hom.toNatTrans) (Z.toPseudofunctor.mapId a).hom_inv_id
  inv_hom_id := congrArg (fun θ => θ.hom.toNatTrans) (Z.toPseudofunctor.mapId a).inv_hom_id

/-- The value of a theory on the closed manifold glued from `M` and `M'`, their disjoint union,
is the image of the value of `M` under the functor of `M'`; together with `μIso`, the functor
of a closed manifold `M'` sends the value of `M` to the tensor product of the values. -/
theorem nonempty_iso_map_closedValues (M M' : emptyObj m ⟶ emptyObj m) :
    Nonempty ((closedValues Z.toPseudofunctor).obj (M ≫ M') ≅
      (Z.toPseudofunctor.map M').hom.toFunctor.obj ((closedValues Z.toPseudofunctor).obj M)) ∧
    Nonempty ((Z.toPseudofunctor.map M').hom.toFunctor.obj
        ((closedValues Z.toPseudofunctor).obj M) ≅
      (closedValues Z.toPseudofunctor).obj M ⊗ (closedValues Z.toPseudofunctor).obj M') :=
  ⟨⟨(compIso Z M M').app _⟩,
    ⟨((compIso Z M M').app _).symm ≪≫
      (Functor.Monoidal.μIso (closedValues Z.toPseudofunctor) M M').symm⟩⟩

/-- A theory respects gluing of cobordisms with corners along a closed manifold of the lowest
dimension: through the isomorphisms `compIso`, the natural transformation of the horizontal
composite of two 2-cells is the horizontal composite of the two natural transformations. -/
theorem map₂_hcomp_compIso {a b c : (CobBicat m)} {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f')
    (θ : g ⟶ g') :
    (Z.toPseudofunctor.map₂ (η ▷ g ≫ f' ◁ θ)).hom.toNatTrans ≫ (compIso Z f' g').hom =
      (compIso Z f g).hom ≫
        ((Z.toPseudofunctor.map₂ η).hom.toNatTrans ◫ (Z.toPseudofunctor.map₂ θ).hom.toNatTrans) := by
  have h : Z.toPseudofunctor.map₂ (η ▷ g ≫ f' ◁ θ) ≫ (Z.toPseudofunctor.mapComp f' g').hom =
      (Z.toPseudofunctor.mapComp f g).hom ≫
        Z.toPseudofunctor.map₂ η ▷ Z.toPseudofunctor.map g ≫
          Z.toPseudofunctor.map f' ◁ Z.toPseudofunctor.map₂ θ := by
    simp
  ext X
  have e : (Z.toPseudofunctor.map₂ η ▷ Z.toPseudofunctor.map g ≫
        Z.toPseudofunctor.map f' ◁ Z.toPseudofunctor.map₂ θ).hom.toNatTrans.app X =
      (Z.toPseudofunctor.map g).hom.toFunctor.map
          ((Z.toPseudofunctor.map₂ η).hom.toNatTrans.app X) ≫
        (Z.toPseudofunctor.map₂ θ).hom.toNatTrans.app
          ((Z.toPseudofunctor.map f').hom.toFunctor.obj X) :=
    rfl
  have h' := congrArg (fun τ => τ.hom.toNatTrans.app X) h
  refine h'.trans ?_
  change (Z.toPseudofunctor.mapComp f g).hom.hom.toNatTrans.app X ≫ _ = _ ≫ _
  rw [e, NatTrans.hcomp_app]
  exact congrArg _ ((Z.toPseudofunctor.map₂ θ).hom.toNatTrans.naturality _)

/-- The functor of a cylinder fixes every object up to isomorphism. -/
theorem nonempty_iso_map_id_obj (a : (CobBicat m)) (X : (Z.toPseudofunctor.obj a).carrier) :
    Nonempty ((Z.toPseudofunctor.map (𝟙 a)).hom.toFunctor.obj X ≅ X) :=
  ⟨(idIso Z a).app X⟩

include Z in
/-- The functors of a theory are additive, and the tensor product of the category of the empty
manifold is additive in each variable. -/
theorem additive {a b : (CobBicat m)} (f : a ⟶ b) {X Y : (Z.toPseudofunctor.obj a).carrier}
    (φ ψ : X ⟶ Y) {U V : (Z.toPseudofunctor.obj (emptyObj m)).carrier} (α β : U ⟶ V)
    (W : (Z.toPseudofunctor.obj (emptyObj m)).carrier) :
    (Z.toPseudofunctor.map f).hom.toFunctor.map (φ + ψ) =
        (Z.toPseudofunctor.map f).hom.toFunctor.map φ +
          (Z.toPseudofunctor.map f).hom.toFunctor.map ψ ∧
      W ◁ (α + β) = W ◁ α + W ◁ β ∧ (α + β) ▷ W = α ▷ W + β ▷ W :=
  haveI : (Z.toPseudofunctor.map f).hom.toFunctor.Additive := (Z.toPseudofunctor.map f).mem
  ⟨Functor.map_add _, MonoidalPreadditive.whiskerLeft_add _ _, MonoidalPreadditive.add_whiskerRight _ _⟩

end

end BordismB.CornerTQFTSanity
