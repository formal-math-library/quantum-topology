/-
Tests of exact topological quantum field theories with corners.
-/
import Canon.Bordism.ExactCornerTQFT
import Canon.Bordism.CornerTQFT.Sanity
import Canon.Bordism.TwoDim
import Canon.Lemmas.Bordism.Category
import Canon.Lemmas.Bordism.CircleIsotopy
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.MappingCylinderIsotopy
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Tests of exact topological quantum field theories with corners

Mapping cylinders.  The cobordism of the 1-cell `C_φ` is the cylinder whose outgoing end is read
through `φ`.  The cobordism of `C_1` is that of the identity 1-cell, the cobordism of a
composite `C_φ ≫ C_ψ` is that of `C_(ψ φ)`, and the cobordism of `C_φ ≫ C_(φ⁻¹)` is that of the
identity, each up to an orientation-preserving diffeomorphism which respects the collars; so
the classes of the mapping cylinders in the oriented bordism category are isomorphisms, and
they compose as the diffeomorphisms.  The mapping cylinders of two diffeomorphisms are related by
such a diffeomorphism only if the two carry every point into the same connected component: a
diffeomorphism which exchanges two components has another mapping cylinder than the identity.
Over the circle, whose orientation-preserving diffeomorphisms are all isotopic to the identity,
every mapping cylinder is the cylinder.

Examples.  The constant theory at an additive symmetric tensor category is exact (`constExact`),
and so is the Euler characteristic theory (`eulerExact`), in which the sphere has the number `u²`.
In both the functors of the cobordisms are identities.  In a third exact theory (`conjExact`) a
cobordism from a manifold without points to a manifold with points, such as the disc from the
empty manifold to the circle, has complex conjugation of vector spaces as its functor, which is
not isomorphic to the identity.

Exactness.  The functor of a cobordism carries the kernel of a morphism to the kernel of its
image and the cokernel to the cokernel of its image, through the inclusion of the kernel and the
projection to the cokernel; so it preserves monomorphisms and epimorphisms, which an additive
functor need not do.  In a theory that is not assumed exact the functor of a cobordism has this
property as soon as the cobordism has a left and a right adjoint in the bicategory of manifolds
with corners; the functor of a mapping cylinder is even an equivalence of categories.

Mapping classes.  The functors of the mapping cylinders of two diffeomorphisms in the same
mapping class are isomorphic, by a natural isomorphism (`mapClassIso`); this holds for two
diffeomorphisms joined by a smooth isotopy through orientation-preserving diffeomorphisms; and
the isomorphism class of the functor of `C_φ` is a function of the mapping class of `φ`.  This part
of the definition holds for every theory with corners, as isotopic diffeomorphisms have isomorphic
mapping cylinders.

What fails.  A theory with corners is not exact if one of its functors does not preserve a
monomorphism or an epimorphism, or if the mapping cylinders of two isotopic diffeomorphisms have
functors that are not isomorphic.
-/

namespace BordismB.ExactCornerTQFTSanity

open CategoryTheory MonoidalCategory Limits

open Oriented (CobBicat)
open Oriented.CobBicat (emptyObj)
open CornerTQFTSanity (complexModules)

open scoped ComplexConjugate

noncomputable section

variable {m : ℕ}

/-! ### A theory with complex conjugation -/

/-- A vector space is the complex conjugate of its complex conjugate. -/
def conjTwice : 𝟭 (ModuleCat.{0} ℂ) ≅
    ModuleCat.restrictScalars.{0} (starRingEnd ℂ) ⋙ ModuleCat.restrictScalars.{0} (starRingEnd ℂ) :=
  NatIso.ofComponents (fun V =>
    { hom := ModuleCat.ofHom
        (Y := (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)).obj
          ((ModuleCat.restrictScalars.{0} (starRingEnd ℂ)).obj V))
        { toFun := fun x => x
          map_add' := fun _ _ => rfl
          map_smul' := fun c (x : V) => by
            change (c • x : V) = (conj (conj c) • x : V)
            rw [Complex.conj_conj] }
      inv := ModuleCat.ofHom
        (X := (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)).obj
          ((ModuleCat.restrictScalars.{0} (starRingEnd ℂ)).obj V))
        { toFun := fun x => x
          map_add' := fun _ _ => rfl
          map_smul' := fun c (x : V) => by
            change (conj (conj c) • x : V) = (c • x : V)
            rw [Complex.conj_conj] }
      hom_inv_id := rfl
      inv_hom_id := rfl }) fun _ => rfl

instance : (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)) _ conjTwice
    conjTwice.symm).isEquivalence_functor

/-- The identity functor of the complex vector spaces for equal values, complex conjugation for
different ones. -/
def conjStep : Bool → Bool → (complexModules ⟶ complexModules)
  | false, false => 𝟙 _
  | true, true => 𝟙 _
  | false, true => ⟨(ModuleCat.restrictScalars.{0} (starRingEnd ℂ)).toCatHom,
      inferInstanceAs (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)).Additive⟩
  | true, false => ⟨(ModuleCat.restrictScalars.{0} (starRingEnd ℂ)).toCatHom,
      inferInstanceAs (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)).Additive⟩

/-- The functor for equal values is the identity. -/
def conjStepId : ∀ x : Bool, conjStep x x ≅ 𝟙 complexModules
  | false => Iso.refl _
  | true => Iso.refl _

/-- The functors for the steps from `x` to `y` and from `y` to `z` compose to the functor for the
step from `x` to `z`. -/
def conjStepComp : ∀ x y z : Bool, conjStep x z ≅ conjStep x y ≫ conjStep y z
  | false, false, _ => (Bicategory.leftUnitor _).symm
  | true, true, _ => (Bicategory.leftUnitor _).symm
  | false, true, true => (Bicategory.rightUnitor _).symm
  | true, false, false => (Bicategory.rightUnitor _).symm
  | false, true, false => Bicategory.LocallyInduced.isoMk (Cat.Hom.isoMk conjTwice)
  | true, false, true => Bicategory.LocallyInduced.isoMk (Cat.Hom.isoMk conjTwice)

/-- Two 2-cells between functors of complex vector spaces with the same components are equal. -/
theorem conj_hom₂_ext {f g : complexModules ⟶ complexModules} {η θ : f ⟶ g}
    (h : ∀ X, η.hom.toNatTrans.app X = θ.hom.toNatTrans.app X) : η = θ :=
  Bicategory.LocallyInduced.Hom₂.ext (Cat.Hom₂.ext (NatTrans.ext (funext h)))

open Classical in
/-- The 2-functor which sends every object to the complex vector spaces and a cobordism to complex
conjugation if just one of its two ends is empty, to the identity functor otherwise. -/
def conjPseudofunctor (m : ℕ) : Pseudofunctor (CobBicat m) AdditiveCat.{0, 1} where
  obj _ := complexModules
  map {a b} _ := conjStep (decide (Nonempty a.as.carrier)) (decide (Nonempty b.as.carrier))
  map₂ _ := 𝟙 _
  mapId _ := conjStepId _
  mapComp _ _ := conjStepComp _ _ _
  map₂_id _ := rfl
  map₂_comp _ _ := (Category.comp_id _).symm
  map₂_whisker_left _ _ _ _ := by simp
  map₂_whisker_right _ _ := by simp
  map₂_associator {a b c d} f g h := by
    refine conj_hom₂_ext fun V => ?_
    cases decide (Nonempty a.as.carrier) <;> cases decide (Nonempty b.as.carrier) <;>
      cases decide (Nonempty c.as.carrier) <;> cases decide (Nonempty d.as.carrier) <;> rfl
  map₂_left_unitor {a b} f := by
    refine conj_hom₂_ext fun V => ?_
    cases decide (Nonempty a.as.carrier) <;> cases decide (Nonempty b.as.carrier) <;> rfl
  map₂_right_unitor {a b} f := by
    refine conj_hom₂_ext fun V => ?_
    cases decide (Nonempty a.as.carrier) <;> cases decide (Nonempty b.as.carrier) <;> rfl

/-- The value of every closed manifold, the image of the unit object. -/
abbrev conjValue (x : Bool) : ModuleCat.{0} ℂ :=
  (conjStep x x).hom.toFunctor.obj (𝟙_ (ModuleCat.{0} ℂ))

/-- The value of a closed manifold is the unit object. -/
def conjUnit : ∀ x : Bool, 𝟙_ (ModuleCat.{0} ℂ) ≅ conjValue x
  | false => Iso.refl (𝟙_ (ModuleCat.{0} ℂ))
  | true => Iso.refl (𝟙_ (ModuleCat.{0} ℂ))

/-- The tensor product of the values of two closed manifolds is the value of their union. -/
def conjMul : ∀ x : Bool, conjValue x ⊗ conjValue x ≅ conjValue x
  | false => MonoidalCategory.leftUnitor (𝟙_ (ModuleCat.{0} ℂ))
  | true => MonoidalCategory.leftUnitor (𝟙_ (ModuleCat.{0} ℂ))

private theorem conjMul_natural (x : Bool) :
    𝟙 (conjValue x) ▷ conjValue x ≫ (conjMul x).hom = (conjMul x).hom ≫ 𝟙 (conjValue x) ∧
      conjValue x ◁ 𝟙 (conjValue x) ≫ (conjMul x).hom = (conjMul x).hom ≫ 𝟙 (conjValue x) := by
  simp

private theorem conjMul_associativity (x : Bool) :
    (conjMul x).hom ▷ conjValue x ≫ (conjMul x).hom ≫ 𝟙 (conjValue x) =
      (α_ (conjValue x) (conjValue x) (conjValue x)).hom ≫
        conjValue x ◁ (conjMul x).hom ≫ (conjMul x).hom := by
  have key : (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom ▷ 𝟙_ (ModuleCat.{0} ℂ) ≫
      (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom ≫ 𝟙 (𝟙_ (ModuleCat.{0} ℂ)) =
        (α_ (𝟙_ (ModuleCat.{0} ℂ)) (𝟙_ (ModuleCat.{0} ℂ)) (𝟙_ (ModuleCat.{0} ℂ))).hom ≫
          𝟙_ (ModuleCat.{0} ℂ) ◁ (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom ≫
            (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom := by
    rw [Category.comp_id, unitors_equal, ← triangle_assoc, ← unitors_equal]
  cases x <;> exact key

private theorem conjMul_unitality (x : Bool) :
    (λ_ (conjValue x)).hom =
        (conjUnit x).hom ▷ conjValue x ≫ (conjMul x).hom ≫ 𝟙 (conjValue x) ∧
      (ρ_ (conjValue x)).hom =
        conjValue x ◁ (conjUnit x).hom ≫ (conjMul x).hom ≫ 𝟙 (conjValue x) := by
  have key : (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom =
        (Iso.refl (𝟙_ (ModuleCat.{0} ℂ))).hom ▷ 𝟙_ (ModuleCat.{0} ℂ) ≫
          (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom ≫ 𝟙 (𝟙_ (ModuleCat.{0} ℂ)) ∧
      (ρ_ (𝟙_ (ModuleCat.{0} ℂ))).hom =
        𝟙_ (ModuleCat.{0} ℂ) ◁ (Iso.refl (𝟙_ (ModuleCat.{0} ℂ))).hom ≫
          (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom ≫ 𝟙 (𝟙_ (ModuleCat.{0} ℂ)) := by
    simp [unitors_equal]
  cases x <;> exact key

private theorem conjMul_braiding (x : Bool) :
    (conjMul x).hom ≫ 𝟙 (conjValue x) =
      (β_ (conjValue x) (conjValue x)).hom ≫ (conjMul x).hom := by
  have key : (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom ≫ 𝟙 (𝟙_ (ModuleCat.{0} ℂ)) =
      (β_ (𝟙_ (ModuleCat.{0} ℂ)) (𝟙_ (ModuleCat.{0} ℂ))).hom ≫
        (λ_ (𝟙_ (ModuleCat.{0} ℂ))).hom := by
    rw [Category.comp_id, braiding_leftUnitor, unitors_equal]
  cases x <;> exact key

instance : MonoidalCategory ((conjPseudofunctor m).obj (emptyObj m)).carrier :=
  inferInstanceAs (MonoidalCategory (ModuleCat.{0} ℂ))

instance : SymmetricCategory ((conjPseudofunctor m).obj (emptyObj m)).carrier :=
  inferInstanceAs (SymmetricCategory (ModuleCat.{0} ℂ))

instance : MonoidalPreadditive ((conjPseudofunctor m).obj (emptyObj m)).carrier :=
  inferInstanceAs (MonoidalPreadditive (ModuleCat.{0} ℂ))

instance (x y : Bool) : (conjStep x y).hom.toFunctor.IsEquivalence := by
  cases x <;> cases y
  · exact inferInstanceAs (𝟭 (ModuleCat.{0} ℂ)).IsEquivalence
  · exact inferInstanceAs (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)).IsEquivalence
  · exact inferInstanceAs (ModuleCat.restrictScalars.{0} (starRingEnd ℂ)).IsEquivalence
  · exact inferInstanceAs (𝟭 (ModuleCat.{0} ℂ)).IsEquivalence

open Classical in
/-- The exact theory with complex conjugation: the functor of a cobordism just one of whose ends is
empty is the complex conjugation of vector spaces, and all other functors are the identity. -/
def conjExact (m : ℕ) : ExactTQFTWithCorners.{0, 1} m where
  toPseudofunctor := conjPseudofunctor m
  restriction := Functor.CoreMonoidal.toMonoidal
    { εIso := conjUnit (decide (Nonempty (emptyObj m).as.carrier))
      μIso := fun _ _ => conjMul (decide (Nonempty (emptyObj m).as.carrier))
      μIso_hom_natural_left := fun _ _ => (conjMul_natural _).1
      μIso_hom_natural_right := fun _ _ => (conjMul_natural _).2
      associativity := fun _ _ _ => conjMul_associativity _
      left_unitality := fun _ => (conjMul_unitality _).1
      right_unitality := fun _ => (conjMul_unitality _).2 }
  map_twist _ _ := conjMul_braiding _
  preservesFiniteLimits _ := inferInstanceAs (PreservesFiniteLimits (conjStep _ _).hom.toFunctor)
  preservesFiniteColimits _ :=
    inferInstanceAs (PreservesFiniteColimits (conjStep _ _).hom.toFunctor)
  nonempty_iso_map_mappingCylinder _ _ _ := ⟨Iso.refl _⟩

/-- In the exact theory with complex conjugation the functor of the disc from the empty manifold
to the circle is the complex conjugation of vector spaces, which is not isomorphic to the identity
functor. -/
theorem conjExact_map_disc :
    ((conjExact 1).toPseudofunctor.map (X := emptyObj 1) (Y := CobBicat.of circle)
        disc).hom.toFunctor = ModuleCat.restrictScalars.{0} (starRingEnd ℂ) ∧
      IsEmpty (ModuleCat.restrictScalars.{0} (starRingEnd ℂ) ≅ 𝟭 (ModuleCat.{0} ℂ)) := by
  classical
  refine ⟨?_, ⟨fun e => ?_⟩⟩
  · have h : decide (Nonempty (emptyObj 1).as.carrier) = false := by
      simp only [decide_eq_false_iff_not, not_nonempty_iff]
      infer_instance
    have h' : decide (Nonempty circle.carrier) = true :=
      decide_eq_true (inferInstanceAs (Nonempty Circle))
    change (conjStep (decide (Nonempty (emptyObj 1).as.carrier))
      (decide (Nonempty circle.carrier))).hom.toFunctor = _
    rw [h, h']
    rfl
  · let V : ModuleCat.{0} ℂ := ModuleCat.of ℂ ℂ
    let φ : ℂ → ℂ := fun x => (e.hom.app V).hom x
    let f : V ⟶ V := ModuleCat.ofHom (LinearMap.lsmul ℂ ℂ Complex.I)
    have h₁ : φ (Complex.I * 1) = Complex.I * φ 1 :=
      congrArg (fun g => g.hom (1 : ℂ)) (e.hom.naturality f)
    have h₂ : φ (conj Complex.I * 1) = Complex.I * φ 1 :=
      (e.hom.app V).hom.map_smul Complex.I (1 : ℂ)
    have h₃ : φ (conj Complex.I * 1) = - φ (Complex.I * 1) := by
      rw [Complex.conj_I, neg_mul]
      exact (e.hom.app V).hom.map_neg (Complex.I * 1 : ℂ)
    have h₄ : φ 1 = 0 := by
      rw [h₂, h₁] at h₃
      simpa using self_eq_neg.1 h₃
    have h₅ : (e.inv.app V).hom (φ 1) = (1 : ℂ) :=
      congrArg (fun g => g.hom (1 : ℂ)) (e.hom_inv_id_app V)
    rw [h₄] at h₅
    have h₆ : (1 : ℂ) = 0 := h₅.symm.trans (map_zero (e.inv.app V).hom)
    exact one_ne_zero h₆

end

end BordismB.ExactCornerTQFTSanity

namespace BordismB.ExactCornerTQFTSanity

open CategoryTheory Bicategory MonoidalCategory Limits

open Oriented (CobBicat)

open scoped Manifold ContDiff

universe v u

noncomputable section

variable {m : ℕ}

/-! ### Mapping cylinders -/

section MappingCylinder

variable {a : CobBicat m}

open ExactTQFTWithCorners (mappingCylinder)

/-- The cobordism of the 1-cell `C_φ` is the bordism attached to `φ`, read as a diffeomorphism:
the cylinder over the manifold of the object whose outgoing end is read through `φ`. -/
theorem hom_mappingCylinder (φ : Surface.diffeoGroup a.as.orientation ∅)
    (ψ : a.as.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ a.as.carrier)
    (hψ : a.as.orientation.Preserves a.as.orientation ψ)
    (h : ∀ x, ψ x = (φ : a.as.carrier ≃ₜ a.as.carrier) x) :
    mappingCylinder φ = ofDiffeo ψ hψ := by
  obtain rfl : ψ =
      { toEquiv := (φ : a.as.carrier ≃ₜ a.as.carrier).toEquiv
        contMDiff_toFun := Surface.contMDiff_of_mem_diffeoGroup φ.2
        contMDiff_invFun := Surface.contMDiff_symm_of_mem_diffeoGroup φ.2 } :=
    Diffeomorph.ext h
  rfl

/-- The mapping cylinder of the identity is the cylinder: the cobordism of `C_1` is related to
the cobordism of the identity 1-cell by an orientation-preserving diffeomorphism which respects
the collars. -/
theorem hom_mappingCylinder_one_equiv :
    BordismB.Equiv (M := a.as) (N := a.as)
      (mappingCylinder (1 : Surface.diffeoGroup a.as.orientation ∅)) (𝟙 a) := by
  rw [hom_mappingCylinder 1 (Diffeomorph.refl (𝓡 m) a.as.carrier ∞)
    (Manifold.Orientation.Preserves.id _) fun _ => rfl]
  exact BordismB.Equiv.refl _

/-- Mapping cylinders compose as the diffeomorphisms: the cobordism of the composite
`C_φ ≫ C_ψ` is related to the cobordism of `C_(ψ φ)` by an orientation-preserving diffeomorphism
which respects the collars. -/
theorem hom_mappingCylinder_comp_equiv (φ ψ : Surface.diffeoGroup a.as.orientation ∅) :
    BordismB.Equiv (M := a.as) (N := a.as)
      (mappingCylinder φ ≫ mappingCylinder ψ) (mappingCylinder (ψ * φ)) := by
  let φ' : a.as.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ a.as.carrier :=
    { toEquiv := (φ : a.as.carrier ≃ₜ a.as.carrier).toEquiv
      contMDiff_toFun := Surface.contMDiff_of_mem_diffeoGroup φ.2
      contMDiff_invFun := Surface.contMDiff_symm_of_mem_diffeoGroup φ.2 }
  let ψ' : a.as.carrier ≃ₘ^∞⟮𝓡 m, 𝓡 m⟯ a.as.carrier :=
    { toEquiv := (ψ : a.as.carrier ≃ₜ a.as.carrier).toEquiv
      contMDiff_toFun := Surface.contMDiff_of_mem_diffeoGroup ψ.2
      contMDiff_invFun := Surface.contMDiff_symm_of_mem_diffeoGroup ψ.2 }
  have hφ : a.as.orientation.Preserves a.as.orientation φ' := φ.2.1.1.2.2
  have hψ : a.as.orientation.Preserves a.as.orientation ψ' := ψ.2.1.1.2.2
  have hψφ : a.as.orientation.Preserves a.as.orientation (φ'.trans ψ') :=
    (ψ * φ).2.1.1.2.2
  obtain ⟨j₁, j₂, hj⟩ := exists_isGluing_ofDiffeo φ' hφ ψ' hψ hψφ
  rw [hom_mappingCylinder (ψ * φ) (φ'.trans ψ') hψφ fun _ => rfl]
  exact ((CornerBicatSanity.equiv_comp_iff _ _ _).2 ⟨j₁, j₂, hj⟩).symm

/-- The mapping cylinder of the inverse diffeomorphism is an inverse: the cobordism of the
composite `C_φ ≫ C_(φ⁻¹)` is related to the cobordism of the identity 1-cell by an
orientation-preserving diffeomorphism which respects the collars. -/
theorem hom_mappingCylinder_comp_inv_equiv (φ : Surface.diffeoGroup a.as.orientation ∅) :
    BordismB.Equiv (M := a.as) (N := a.as)
      (mappingCylinder φ ≫ mappingCylinder φ⁻¹) (𝟙 a) := by
  have h := hom_mappingCylinder_comp_equiv φ φ⁻¹
  rw [inv_mul_cancel] at h
  exact h.trans hom_mappingCylinder_one_equiv

/-- In the oriented bordism category the class of the cobordism of `C_φ` is an isomorphism, and
the classes compose as the diffeomorphisms. -/
theorem isIso_mk_hom_mappingCylinder (φ ψ : Surface.diffeoGroup a.as.orientation ∅) :
    IsIso (X := a.as) (Y := a.as) (Hom.mk (mappingCylinder φ)) ∧
      (Hom.mk (mappingCylinder φ) ≫ Hom.mk (mappingCylinder ψ) : a.as ⟶ a.as) =
        Hom.mk (M := a.as) (N := a.as) (mappingCylinder (ψ * φ)) :=
  ⟨isIso_mk_ofDiffeo _ _,
    ((Oriented.CobBicat.Sanity.mk_comp_and_mk_id (X := a) (Y := a) (Z := a)
      (mappingCylinder φ) (mappingCylinder ψ)).1.symm).trans
      (Hom.mk_eq_mk (hom_mappingCylinder_comp_equiv φ ψ))⟩

/-- Mapping cylinders tell diffeomorphisms apart: if the cobordisms of `C_φ` and of `C_ψ` are
related by an orientation-preserving diffeomorphism which respects the collars, then `φ` and
`ψ` carry every point into the same connected component. -/
theorem apply_mem_connectedComponent_of_equiv
    (φ ψ : Surface.diffeoGroup a.as.orientation ∅)
    (h : BordismB.Equiv (M := a.as) (N := a.as) (mappingCylinder φ) (mappingCylinder ψ))
    (x : a.as.carrier) :
    (φ : a.as.carrier ≃ₜ a.as.carrier) x ∈
      connectedComponent ((ψ : a.as.carrier ≃ₜ a.as.carrier) x) :=
  apply_mem_connectedComponent_of_ofDiffeo_equiv h x

/-- Over the circle every mapping cylinder is a cylinder: an orientation-preserving
diffeomorphism of the circle is isotopic to the identity, and the cobordism of `C_φ` is related
to the cobordism of the identity 1-cell by an orientation-preserving diffeomorphism which
respects the collars. -/
theorem hom_mappingCylinder_equiv_of_circle {a : CobBicat 1}
    (h : a.as = circle) (φ : Surface.diffeoGroup a.as.orientation ∅) :
    BordismB.Equiv (M := a.as) (N := a.as) (mappingCylinder φ) (𝟙 a) := by
  have key : ∀ (K : ClosedOrientedManifold 1) (d : K.carrier ≃ₘ^∞⟮𝓡 1, 𝓡 1⟯ K.carrier)
      (hd : K.orientation.Preserves K.orientation d), K = circle →
      (ofDiffeo d hd).Equiv (cylinder K) := by
    rintro K d hd rfl
    exact ofDiffeo_circle_equiv_cylinder d hd
  exact (key _ _ _ h).trans
    (BordismB.Equiv.refl _)

end MappingCylinder

/-! ### The constant theory -/

/-- The constant theory with corners at an additive symmetric tensor category `A` is exact: all its
functors are the identity functor of `A`. -/
def constExact (m : ℕ) (A : AdditiveCat.{v, u}) [MonoidalCategory A.carrier]
    [SymmetricCategory A.carrier] [MonoidalPreadditive A.carrier] :
    ExactTQFTWithCorners.{v, u} m where
  toTQFTWithCorners := CornerTQFTSanity.constTheory m A
  preservesFiniteLimits _ := inferInstanceAs (PreservesFiniteLimits (𝟭 A.carrier))
  preservesFiniteColimits _ := inferInstanceAs (PreservesFiniteColimits (𝟭 A.carrier))
  nonempty_iso_map_mappingCylinder _ _ _ := ⟨Iso.refl _⟩

/-- The functor of every cobordism in the constant exact theory at `A` is the identity functor
of `A`. -/
theorem constExact_map (m : ℕ) (A : AdditiveCat.{v, u}) [MonoidalCategory A.carrier]
    [SymmetricCategory A.carrier] [MonoidalPreadditive A.carrier] {a b : CobBicat m} (f : a ⟶ b) :
    ((constExact m A).toPseudofunctor.map f).hom.toFunctor = 𝟭 A.carrier :=
  rfl

/-- The Euler characteristic theory with corners at a non-zero complex number is exact: all its
functors are the identity functor of the vector spaces, whatever the values on the 2-cells. -/
def eulerExact (m : ℕ) (w : ℂˣ) : ExactTQFTWithCorners.{0, 1} m where
  toTQFTWithCorners := CornerTQFTSanity.eulerTheory m w
  preservesFiniteLimits _ :=
    inferInstanceAs (PreservesFiniteLimits (𝟭 CornerTQFTSanity.complexModules.carrier))
  preservesFiniteColimits _ :=
    inferInstanceAs (PreservesFiniteColimits (𝟭 CornerTQFTSanity.complexModules.carrier))
  nonempty_iso_map_mappingCylinder _ _ _ := ⟨Iso.refl _⟩

/-- The exact Euler theory is not constant: at `2` some closed manifold of dimension two has a
number different from `1`. -/
theorem exists_closedNumber_eulerExact_ne_id :
    ∃ N, CornerTQFTSanity.closedNumber (eulerExact 0 (Units.mk0 2 two_ne_zero)).toTQFTWithCorners N
      ≠ 𝟙 (𝟙_ (ModuleCat.{0} ℂ)) :=
  CornerTQFTSanity.exists_closedNumber_ne_id

variable (Z : ExactTQFTWithCorners.{v, u} m)

/-! ### Exactness -/

instance {a b : CobBicat m} (f : a ⟶ b) :
    (Z.toPseudofunctor.map f).hom.toFunctor.Additive :=
  (Z.toPseudofunctor.map f).mem

/-- The functor of a cobordism carries the kernel of a morphism to the kernel of its image: the
comparison isomorphism of an exact functor respects the inclusions of the kernels. -/
theorem preservesKernel_iso_hom_ι {a b : CobBicat m} (f : a ⟶ b)
    {X Y : (Z.toPseudofunctor.obj a).carrier} (g : X ⟶ Y) [HasKernel g]
    [HasKernel ((Z.toPseudofunctor.map f).hom.toFunctor.map g)] :
    (PreservesKernel.iso (Z.toPseudofunctor.map f).hom.toFunctor g).hom ≫
        kernel.ι ((Z.toPseudofunctor.map f).hom.toFunctor.map g) =
      (Z.toPseudofunctor.map f).hom.toFunctor.map (kernel.ι g) := by
  simp

/-- The functor of a cobordism carries the cokernel of a morphism to the cokernel of its image:
the comparison isomorphism of an exact functor respects the projections to the cokernels. -/
theorem map_π_preservesCokernel_iso_hom {a b : CobBicat m} (f : a ⟶ b)
    {X Y : (Z.toPseudofunctor.obj a).carrier} (g : X ⟶ Y) [HasCokernel g]
    [HasCokernel ((Z.toPseudofunctor.map f).hom.toFunctor.map g)] :
    (Z.toPseudofunctor.map f).hom.toFunctor.map (cokernel.π g) ≫
        (PreservesCokernel.iso (Z.toPseudofunctor.map f).hom.toFunctor g).hom =
      cokernel.π ((Z.toPseudofunctor.map f).hom.toFunctor.map g) := by
  simp

include Z in
/-- The functors of an exact theory preserve monomorphisms and epimorphisms. -/
theorem mono_map_epi_map {a b : CobBicat m} (f : a ⟶ b) {X Y : (Z.toPseudofunctor.obj a).carrier}
    (g : X ⟶ Y) :
    (Mono g → Mono ((Z.toPseudofunctor.map f).hom.toFunctor.map g)) ∧
      (Epi g → Epi ((Z.toPseudofunctor.map f).hom.toFunctor.map g)) :=
  ⟨fun _ => inferInstance, fun _ => inferInstance⟩

/-- The functor of a cobordism in a theory with corners, exact or not, preserves finite limits and
finite colimits as soon as the cobordism has a left and a right adjoint in the bicategory of
manifolds with corners. -/
theorem preserves_of_adjunction (Z₀ : TQFTWithCorners.{v, u} m) {a b : CobBicat m} {f : a ⟶ b}
    {l r : b ⟶ a} (h : Bicategory.Adjunction l f) (h' : Bicategory.Adjunction f r) :
    PreservesFiniteLimits (Z₀.toPseudofunctor.map f).hom.toFunctor ∧
      PreservesFiniteColimits (Z₀.toPseudofunctor.map f).hom.toFunctor := by
  have key : ∀ {A B : AdditiveCat.{v, u}} {F : A ⟶ B} {G : B ⟶ A}, Bicategory.Adjunction F G →
      Nonempty (F.hom.toFunctor ⊣ G.hom.toFunctor) := fun {A B F G} adj =>
    ⟨CategoryTheory.Adjunction.ofCat
      { unit := adj.unit.hom
        counit := adj.counit.hom
        left_triangle := congrArg (fun θ => θ.hom) adj.left_triangle
        right_triangle := congrArg (fun θ => θ.hom) adj.right_triangle }⟩
  obtain ⟨e⟩ := key (Z₀.toPseudofunctor.mapAdjunction h)
  obtain ⟨e'⟩ := key (Z₀.toPseudofunctor.mapAdjunction h')
  have := e.rightAdjoint_preservesLimits
  have := e'.leftAdjoint_preservesColimits
  exact ⟨inferInstance, inferInstance⟩

/-- In a theory with corners, exact or not, the functor of the mapping cylinder `C_φ` is an
equivalence of categories, with inverse the functor of `C_(φ⁻¹)`. -/
theorem isEquivalence_map_mappingCylinder (Z₀ : TQFTWithCorners.{v, u} m) {a : CobBicat m}
    (φ : Surface.diffeoGroup a.as.orientation ∅) :
    (Z₀.toPseudofunctor.map
      (ExactTQFTWithCorners.mappingCylinder φ)).hom.toFunctor.IsEquivalence := by
  have key : ∀ ψ : Surface.diffeoGroup a.as.orientation ∅, Nonempty
      ((Z₀.toPseudofunctor.map (ExactTQFTWithCorners.mappingCylinder ψ)).hom.toFunctor ⋙
        (Z₀.toPseudofunctor.map (ExactTQFTWithCorners.mappingCylinder ψ⁻¹)).hom.toFunctor ≅
          𝟭 (Z₀.toPseudofunctor.obj a).carrier) := fun ψ => by
    obtain ⟨e⟩ := Oriented.CobBicat.Sanity.nonempty_iso_of_equiv
      (hom_mappingCylinder_comp_inv_equiv ψ)
    let e' := Z₀.toPseudofunctor.map₂Iso e
    exact ⟨(CornerTQFTSanity.compIso Z₀ _ _).symm ≪≫
      { hom := e'.hom.hom.toNatTrans
        inv := e'.inv.hom.toNatTrans
        hom_inv_id := congrArg (fun θ => θ.hom.toNatTrans) e'.hom_inv_id
        inv_hom_id := congrArg (fun θ => θ.hom.toNatTrans) e'.inv_hom_id } ≪≫
      CornerTQFTSanity.idIso Z₀ a⟩
  obtain ⟨η⟩ := key φ
  obtain ⟨ε⟩ := key φ⁻¹
  rw [inv_inv] at ε
  exact (CategoryTheory.Equivalence.mk _ _ η.symm ε).isEquivalence_functor

/-! ### Mapping classes -/

/-- An isomorphism between the additive functors of the mapping cylinders of two diffeomorphisms
in the same mapping class, chosen among those which the theory provides. -/
def mapClassIso {a : CobBicat m} (φ ψ : Surface.diffeoGroup a.as.orientation ∅)
    (h : (QuotientGroup.mk φ : Surface.Mod a.as.orientation ∅) = QuotientGroup.mk ψ) :=
  (Z.nonempty_iso_map_mappingCylinder φ ψ h).some

/-- The functors of the mapping cylinders of two diffeomorphisms in the same mapping class agree
on objects up to the isomorphisms of `mapClassIso`, and on morphisms through them: the
isomorphism is natural. -/
theorem mapClassIso_naturality {a : CobBicat m}
    (φ ψ : Surface.diffeoGroup a.as.orientation ∅)
    (h : (QuotientGroup.mk φ : Surface.Mod a.as.orientation ∅) = QuotientGroup.mk ψ)
    {X Y : (Z.toPseudofunctor.obj a).carrier} (g : X ⟶ Y) :
    (Z.toPseudofunctor.map (ExactTQFTWithCorners.mappingCylinder φ)).hom.toFunctor.map g ≫
        (mapClassIso Z φ ψ h).hom.hom.toNatTrans.app Y =
      (mapClassIso Z φ ψ h).hom.hom.toNatTrans.app X ≫
        (Z.toPseudofunctor.map (ExactTQFTWithCorners.mappingCylinder ψ)).hom.toFunctor.map g :=
  (mapClassIso Z φ ψ h).hom.hom.toNatTrans.naturality g

/-- The components of the isomorphism of `mapClassIso` are isomorphisms: the two functors take
isomorphic values on every object. -/
theorem mapClassIso_hom_inv_app {a : CobBicat m}
    (φ ψ : Surface.diffeoGroup a.as.orientation ∅)
    (h : (QuotientGroup.mk φ : Surface.Mod a.as.orientation ∅) = QuotientGroup.mk ψ)
    (X : (Z.toPseudofunctor.obj a).carrier) :
    (mapClassIso Z φ ψ h).hom.hom.toNatTrans.app X ≫
        (mapClassIso Z φ ψ h).inv.hom.toNatTrans.app X = 𝟙 _ ∧
      (mapClassIso Z φ ψ h).inv.hom.toNatTrans.app X ≫
        (mapClassIso Z φ ψ h).hom.hom.toNatTrans.app X = 𝟙 _ :=
  ⟨congrArg (fun θ => θ.hom.toNatTrans.app X) (mapClassIso Z φ ψ h).hom_inv_id,
    congrArg (fun θ => θ.hom.toNatTrans.app X) (mapClassIso Z φ ψ h).inv_hom_id⟩

include Z in
/-- Two orientation-preserving diffeomorphisms joined by a smooth isotopy through
orientation-preserving diffeomorphisms have mapping cylinders with isomorphic functors. -/
theorem nonempty_iso_of_smoothIsotopicThrough {a : CobBicat m}
    (φ ψ : Surface.diffeoGroup a.as.orientation ∅)
    (h : Surface.SmoothIsotopicThrough (𝓡 m) (Surface.diffeoGroup a.as.orientation ∅)
      (φ : a.as.carrier ≃ₜ a.as.carrier) ψ) :
    Nonempty
      ((Z.toPseudofunctor.map (ExactTQFTWithCorners.mappingCylinder φ)).hom.toFunctor ≅
        (Z.toPseudofunctor.map (ExactTQFTWithCorners.mappingCylinder ψ)).hom.toFunctor) :=
  ⟨{  hom := (mapClassIso Z φ ψ (Surface.Mod.mk_eq_mk_iff.2 h)).hom.hom.toNatTrans
      inv := (mapClassIso Z φ ψ (Surface.Mod.mk_eq_mk_iff.2 h)).inv.hom.toNatTrans
      hom_inv_id := congrArg (fun θ => θ.hom.toNatTrans)
        (mapClassIso Z φ ψ (Surface.Mod.mk_eq_mk_iff.2 h)).hom_inv_id
      inv_hom_id := congrArg (fun θ => θ.hom.toNatTrans)
        (mapClassIso Z φ ψ (Surface.Mod.mk_eq_mk_iff.2 h)).inv_hom_id }⟩

include Z in
/-- The isomorphism class of the functor of the mapping cylinder of `φ` is a function of the
mapping class of `φ`. -/
theorem exists_mapClass_functor (a : CobBicat m) :
    ∃ ρ : Surface.Mod a.as.orientation ∅ →
        Quotient (isIsomorphicSetoid (Z.toPseudofunctor.obj a ⟶ Z.toPseudofunctor.obj a)),
      ∀ φ : Surface.diffeoGroup a.as.orientation ∅,
        ρ (QuotientGroup.mk φ) =
          Quotient.mk _ (Z.toPseudofunctor.map (ExactTQFTWithCorners.mappingCylinder φ)) := by
  classical
  refine ⟨fun c => Quotient.mk _ (Z.toPseudofunctor.map
    (ExactTQFTWithCorners.mappingCylinder (Quotient.out c))), fun φ => Quotient.sound ?_⟩
  exact Z.nonempty_iso_map_mappingCylinder _ _ (Quotient.out_eq _)

/-! ### The clause on mapping classes holds for every theory -/

/-- Isotopic diffeomorphisms have isomorphic mapping cylinders. -/
theorem nonempty_iso_mappingCylinder {a : CobBicat m}
    (φ ψ : Surface.diffeoGroup a.as.orientation ∅)
    (h : (QuotientGroup.mk φ : Surface.Mod a.as.orientation ∅) = QuotientGroup.mk ψ) :
    Nonempty (ExactTQFTWithCorners.mappingCylinder φ ≅ ExactTQFTWithCorners.mappingCylinder ψ) := by
  obtain ⟨F, hF, hs, h₀, h₁⟩ := Surface.Mod.mk_eq_mk_iff.1 h
  let G : ℝ → ClosedOrientedManifold.OrientedDiffeo a.as a.as := fun t =>
    ⟨{ toEquiv := (F t).toEquiv
       contMDiff_toFun := Surface.contMDiff_of_mem_diffeoGroup (hF t)
       contMDiff_invFun := Surface.contMDiff_symm_of_mem_diffeoGroup (hF t) }, (hF t).1.1.2.2⟩
  have hG : (G 0).Isotopic (G 1) := ⟨G, hs, rfl, rfl⟩
  have e₀ : G 0 = ⟨{ toEquiv := (φ : a.as.carrier ≃ₜ a.as.carrier).toEquiv
                     contMDiff_toFun := Surface.contMDiff_of_mem_diffeoGroup φ.2
                     contMDiff_invFun := Surface.contMDiff_symm_of_mem_diffeoGroup φ.2 },
      φ.2.1.1.2.2⟩ := Subtype.ext (Diffeomorph.ext fun x => congrArg (fun k => k x) h₀)
  have e₁ : G 1 = ⟨{ toEquiv := (ψ : a.as.carrier ≃ₜ a.as.carrier).toEquiv
                     contMDiff_toFun := Surface.contMDiff_of_mem_diffeoGroup ψ.2
                     contMDiff_invFun := Surface.contMDiff_symm_of_mem_diffeoGroup ψ.2 },
      ψ.2.1.1.2.2⟩ := Subtype.ext (Diffeomorph.ext fun x => congrArg (fun k => k x) h₁)
  rw [e₀, e₁] at hG
  exact Oriented.CobBicat.Sanity.nonempty_iso_of_equiv (Quotient.exact hG.ofDiffeo_eq)

/-- The functor of a mapping cylinder depends only on the mapping class for every theory with
corners, exact or not. -/
theorem nonempty_iso_map_mappingCylinder (Z₀ : TQFTWithCorners.{v, u} m) {a : CobBicat m}
    (φ ψ : Surface.diffeoGroup a.as.orientation ∅)
    (h : (QuotientGroup.mk φ : Surface.Mod a.as.orientation ∅) = QuotientGroup.mk ψ) :
    Nonempty (Z₀.toPseudofunctor.map (ExactTQFTWithCorners.mappingCylinder φ) ≅
      Z₀.toPseudofunctor.map (ExactTQFTWithCorners.mappingCylinder ψ)) :=
  (nonempty_iso_mappingCylinder φ ψ h).map Z₀.toPseudofunctor.map₂Iso

/-! ### What fails -/

/-- A theory with corners one of whose functors does not preserve a monomorphism, or does not
preserve an epimorphism, is not exact. -/
theorem not_exact_of_not_mono_or_not_epi (Z₀ : TQFTWithCorners.{v, u} m) {a b : CobBicat m}
    (f : a ⟶ b) {X Y : (Z₀.toPseudofunctor.obj a).carrier} (g : X ⟶ Y)
    (h : (Mono g ∧ ¬ Mono ((Z₀.toPseudofunctor.map f).hom.toFunctor.map g)) ∨
      (Epi g ∧ ¬ Epi ((Z₀.toPseudofunctor.map f).hom.toFunctor.map g))) :
    ¬ ∃ Z : ExactTQFTWithCorners.{v, u} m, Z.toTQFTWithCorners = Z₀ := by
  rintro ⟨Z, rfl⟩
  rcases h with ⟨hg, h⟩ | ⟨hg, h⟩
  · exact h ((mono_map_epi_map Z f g).1 hg)
  · exact h ((mono_map_epi_map Z f g).2 hg)

/-- A theory with corners which sends the mapping cylinders of two diffeomorphisms joined by a
smooth isotopy to functors that are not isomorphic is not exact. -/
theorem not_exact_of_not_nonempty_iso (Z₀ : TQFTWithCorners.{v, u} m) {a : CobBicat m}
    (φ ψ : Surface.diffeoGroup a.as.orientation ∅)
    (h : Surface.SmoothIsotopicThrough (𝓡 m) (Surface.diffeoGroup a.as.orientation ∅)
      (φ : a.as.carrier ≃ₜ a.as.carrier) ψ)
    (h' : ¬ Nonempty
      ((Z₀.toPseudofunctor.map (ExactTQFTWithCorners.mappingCylinder φ)).hom.toFunctor ≅
        (Z₀.toPseudofunctor.map (ExactTQFTWithCorners.mappingCylinder ψ)).hom.toFunctor)) :
    ¬ ∃ Z : ExactTQFTWithCorners.{v, u} m, Z.toTQFTWithCorners = Z₀ := by
  rintro ⟨Z, rfl⟩
  exact h' (nonempty_iso_of_smoothIsotopicThrough Z φ ψ h)

end

end BordismB.ExactCornerTQFTSanity
