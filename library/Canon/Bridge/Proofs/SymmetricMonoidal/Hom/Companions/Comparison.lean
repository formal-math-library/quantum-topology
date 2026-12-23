/-
Comparisons of tensor products and units given by tight morphisms and cores.
-/
import Canon.Bridge.Proofs.SymmetricMonoidal.Hom.Companions.Marking
import Canon.Other.Proofs.Category.SymmetricMonoidalBicategory.Homomorphism

/-!
# Comparisons of tensor products given by tight morphisms

Let `F` be a pseudofunctor into a symmetric monoidal bicategory of companions.  A comparison of
tensor products is a natural family of squares from `F a ⊗ F b` to `F (a ⊗ b)` with tight
inverses, together with a tight comparison of units.  It is coherent when the tight morphisms
satisfy the equations of a symmetric monoidal homomorphism, and the cores do too.

## Main definitions

* `CategoryTheory.Bicategory.Companions.equivalenceOfInverse`: the adjoint equivalence of two
  inverse tight morphisms.
* `Canon.Bridge.TensorComparison`, `Canon.Bridge.TensorComparison.IsCoherent`.
-/

universe t s w v u w' v' u'

open CategoryTheory Bicategory
open CategoryTheory.Bicategory.TensorCompanions
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

noncomputable section

namespace CategoryTheory.Bicategory.Companions

variable {B : Type u} [Bicategory.{w, v} B] (K : Companions.{t, s} B) {a b : B}

/-- The adjoint equivalence of the companions of two inverse tight morphisms. -/
def equivalenceOfInverse (φ : K.Tight a b) (ψ : K.Tight b a) (h : K.trans φ ψ = K.refl a)
    (h' : K.trans ψ φ = K.refl b) : a ≌ b where
  hom := K.companion φ
  inv := K.companion ψ
  unit := (K.cancelIso h).symm
  counit := K.cancelIso h'
  left_triangle := by
    ext
    exact IsCanonical.eq (K := K) _ _

variable (φ : K.Tight a b) (ψ : K.Tight b a) (h : K.trans φ ψ = K.refl a)
  (h' : K.trans ψ φ = K.refl b)

/-- The equivalence of inverse tight morphisms is marked. -/
instance markedEquivalenceHom : K.Marked (K.equivalenceOfInverse φ ψ h h').hom :=
  ⟨φ, Iso.refl _⟩

/-- The inverse of the equivalence of inverse tight morphisms is marked. -/
instance markedEquivalenceInv : K.Marked (K.equivalenceOfInverse φ ψ h h').inv :=
  ⟨ψ, Iso.refl _⟩

end CategoryTheory.Bicategory.Companions

namespace Canon.Bridge

open SymmetricMonoidalBicategoryData

variable {S : Type u'} [Bicategory.{w', v'} S] [SymmetricMonoidalBicategoryData S]
  {B : Type u} [Bicategory.{w, v} B] {K : TensorCompanions.{t, s} B}
  (M : SymMonCompanions K) (F : S ⥤ᵖ B)

/-- Comparisons of tensor products and units given by tight morphisms and cores. -/
structure TensorComparison where
  /-- The comparisons of tensor products, with their squares. -/
  chi : K.toCompanions.Natural ((F.prod F).comp K.tensor) (tensor.comp F)
  /-- The inverse comparison of a tensor product. -/
  chiInv (a b : S) : K.Tight (F.obj (tensorObj a b)) (K.tensor.obj (F.obj a, F.obj b))
  chi_inv (a b : S) : K.trans (chi.app (a, b)) (chiInv a b) = K.refl _
  inv_chi (a b : S) : K.trans (chiInv a b) (chi.app (a, b)) = K.refl _
  /-- The comparison of units. -/
  iota : K.Tight M.unit (F.obj unit)
  /-- The inverse comparison of units. -/
  iotaInv : K.Tight (F.obj unit) M.unit
  iota_inv : K.trans iota iotaInv = K.refl _
  inv_iota : K.trans iotaInv iota = K.refl _
  /-- The core of the square of the comparison of units at the identity. -/
  iotaCore : K.Core (𝟙 M.unit) (F.map (𝟙 unit))
  isSquare_iota : K.toCompanions.IsSquare (unitorSquare F (K.companion iota)) iotaCore

/-- The tight morphism of the image of a structure 1-morphism. -/
abbrev imageTight (K : TensorCompanions.{t, s} B) [ImageMarking K F] {a b : S} (f : a ⟶ b)
    [IsStructural f] : K.Tight (F.obj a) (F.obj b) :=
  (ImageMarking.marked (K := K) (F := F) f).tight

namespace TensorComparison

variable {M F} (T : TensorComparison M F)

/-- The equivalence `F a ⊗ F b ≌ F (a ⊗ b)`. -/
def chiEquiv (a b : S) :
    @tensorObj B _ (companionsData M) (F.obj a) (F.obj b) ≌ F.obj (tensorObj a b) :=
  K.toCompanions.equivalenceOfInverse (T.chi.app (a, b)) (T.chiInv a b) (T.chi_inv a b)
    (T.inv_chi a b)

/-- The equivalence `1 ≌ F 1`. -/
def iotaEquiv : @unit B _ (companionsData M) ≌ F.obj unit :=
  K.toCompanions.equivalenceOfInverse T.iota T.iotaInv T.iota_inv T.inv_iota

/-- The comparison of a tensor product is marked. -/
instance markedChi (a b : S) : K.toCompanions.Marked (T.chiEquiv a b).hom :=
  ⟨T.chi.app (a, b), Iso.refl _⟩

/-- The comparison of units is marked. -/
instance markedIota : K.toCompanions.Marked T.iotaEquiv.hom :=
  ⟨T.iota, Iso.refl _⟩

/-- The core of the square of the comparison at a pair of 1-morphisms. -/
abbrev chiCore {a a' b b' : S} (f : a ⟶ a') (g : b ⟶ b') :
    K.Core (K.tensor.map (F.map f ×ₘ F.map g)) (F.map (tensorHom f g)) :=
  T.chi.core (f ×ₘ g)

/-- The square of the comparison at a pair of 1-morphisms. -/
def chiNat {a a' b b' : S} (f : a ⟶ a') (g : b ⟶ b') :
    @tensorHom B _ (companionsData M) _ _ _ _ (F.map f) (F.map g) ≫ (T.chiEquiv a' b').hom ≅
      (T.chiEquiv a b).hom ≫ F.map (tensorHom f g) :=
  K.cell _ _ (T.chi.core (f ×ₘ g)) (T.chi.isOver (f ×ₘ g))

variable [ImageMarking K F]

/-- The equations of a symmetric monoidal homomorphism for tight morphisms and cores. -/
structure IsCoherent : Prop where
  chi_canonical {a a' b b' : S} (f : a ⟶ a') (g : b ⟶ b') [IsStructural f] [IsStructural g] :
    K.toCompanions.IsCanonical (T.chiNat f g).hom
  assoc_app (a b c : S) :
    K.trans (M.assoc.hom.app ((F.obj a, F.obj b), F.obj c))
        (K.trans (K.sumTight (K.refl (F.obj a)) (T.chi.app (b, c)))
          (T.chi.app (a, tensorObj b c))) =
      K.trans (K.sumTight (T.chi.app (a, b)) (K.refl (F.obj c)))
        (K.trans (T.chi.app (tensorObj a b, c)) (imageTight F K (associator a b c).hom))
  left_app (a : S) :
    K.trans (K.sumTight T.iota (K.refl (F.obj a)))
        (K.trans (T.chi.app (unit, a)) (imageTight F K (leftUnitor a).hom)) =
      M.left.hom.app (F.obj a)
  right_app (a : S) :
    imageTight F K (rightUnitor a).hom =
      K.trans (M.right.inv.app (F.obj a))
        (K.trans (K.sumTight (K.refl (F.obj a)) T.iota) (T.chi.app (a, unit)))
  braid_app (a b : S) :
    K.trans (T.chi.app (a, b)) (imageTight F K (braiding a b)) =
      K.trans (M.braid.hom.app (F.obj a, F.obj b)) (T.chi.app (b, a))
  assoc_core {a a' b b' c c' : S} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    ∃ p, K.toCompanions.IsSquare (BicatSquare.mapPseudofunctor F (associatorNat f g h)) p ∧
      K.transCore (M.assoc.hom.core ((F.map f ×ₘ F.map g) ×ₘ F.map h))
          (K.transCore (K.sumCore (K.idCore (F.map f)) (T.chiCore g h))
            (T.chiCore f (tensorHom g h))) =
        K.transCore (K.sumCore (T.chiCore f g) (K.idCore (F.map h)))
          (K.transCore (T.chiCore (tensorHom f g) h) p)
  left_core {a a' : S} (f : a ⟶ a') :
    ∃ p, K.toCompanions.IsSquare (BicatSquare.mapPseudofunctor F (leftUnitorNat f)) p ∧
      K.transCore (K.sumCore T.iotaCore (K.idCore (F.map f)))
          (K.transCore (T.chiCore (𝟙 unit) f) p) =
        M.left.hom.core (F.map f)
  right_core {a a' : S} (f : a ⟶ a') :
    ∃ p, K.toCompanions.IsSquare (BicatSquare.mapPseudofunctor F (rightUnitorNat f)) p ∧
      p = K.transCore (M.right.inv.core (F.map f))
        (K.transCore (K.sumCore (K.idCore (F.map f)) T.iotaCore) (T.chiCore f (𝟙 unit)))
  braid_core {a a' b b' : S} (f : a ⟶ a') (g : b ⟶ b') :
    ∃ p, K.toCompanions.IsSquare (BicatSquare.mapPseudofunctor F (braidingNat f g)) p ∧
      K.transCore (T.chiCore f g) p =
        K.transCore (M.braid.hom.core (F.map f ×ₘ F.map g)) (T.chiCore g f)

end TensorComparison

end Canon.Bridge
