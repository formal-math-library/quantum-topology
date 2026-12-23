/-
The frame of a product slides past the product.
-/
import Canon.Lemmas.BordismPresentation.Presentation.Planar.LeftNatural
import Canon.Lemmas.BordismPresentation.Presentation.Push.Proofs.Forest.Heads

/-!
# The frame slide

For a product `m : c ⊗ c → c` with an associator `α` and a pair `p : 1 → c ⊗ c`, the frame of `p`
is `r ≫ (1 ⊗ p) ≫ a⁻¹ ≫ (m ⊗ 1)`.  Its three steps carry the multiplications on the left: the
right unitor and the pair by structure cells, the last one by `α` and the pentagonator.  So the
frame slides past `m`.

## Main definitions

* `BordismPresentation.frame`, `BordismPresentation.frameSlide`.
-/

universe w v u

open CategoryTheory Bicategory
open Canon (BicatSquare WeakInverse SymmetricMonoidalBicategory)
open Canon.SymmetricMonoidalBicategoryData (tensorObj tensorHom tensorIso tensorId compTensorLeft
  compTensorRight comp₃TensorRight associator associatorNat rightUnitor rightUnitorNat
  pentagonator rightUnit unit)
open BordismPresentation.Push.Forest (pantsHead pantsHeadNat Carries)

noncomputable section

namespace BordismPresentation

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B] {c : B}
  (m : tensorObj c c ⟶ c) (p : (unit : B) ⟶ tensorObj c c)

/-- The product with a pair on the right. -/
abbrev frame : c ⟶ tensorObj c c :=
  (rightUnitor c).hom ≫ tensorHom (𝟙 c) p ≫ (associator c c c).inv ≫ tensorHom m (𝟙 c)

/-- The right unitor of a product before the inverse associator. -/
abbrev unitorShift :
    tensorHom (𝟙 c) (rightUnitor c).hom ≫ (associator c c unit).inv ≅
      (rightUnitor (tensorObj c c)).hom :=
  whiskerRightIso (rightUnit c c) _ ≪≫ α_ _ _ _ ≪≫
    whiskerLeftIso _ (associator c c unit).unit.symm ≪≫ ρ_ _

/-- The right unitor carries the product. -/
abbrev unitorCarries : Carries m (pantsHead m unit) (rightUnitor c).hom :=
  (α_ _ _ _).symm ≪≫ whiskerRightIso unitorShift _ ≪≫ (rightUnitorNat m).symm

variable (α : tensorHom m (𝟙 c) ≫ m ≅ (associator c c c).hom ≫ tensorHom (𝟙 c) m ≫ m)

/-- The product at the head carries the product, by `α`. -/
abbrev productCarries :
    Carries (pantsHead m (tensorObj c c)) (pantsHead m c) (pantsHead m c) :=
  (Planar.actTwice (associator c c c).unit (associator (tensorObj c c) c c).counit
      (associator c c (tensorObj c c)).counit
      (WeakInverse.tensorLeft c (WeakInverse.ofEquivalence (associator c c c))).unit
      (associatorNat m (𝟙 c) (𝟙 c))
      (compTensorRight (tensorHom m (𝟙 c)) m c ≪≫ tensorIso α (Iso.refl (𝟙 c)) ≪≫
        (comp₃TensorRight _ _ _ c).symm)
      (associatorNat (𝟙 c) m (𝟙 c)) (pentagonator c c c c) ≪≫
    whiskerRightIso (compTensorLeft c _ _) _).symm ≪≫
    whiskerRightIso (whiskerLeftIso _ (tensorIso (Iso.refl m) (tensorId c c))) _

/-- The frame slides past a product. -/
abbrev frameSlide :
    tensorHom (𝟙 c) (frame m p) ≫ (associator c c c).inv ≫ tensorHom m (𝟙 c) ≅ m ≫ frame m p :=
  (unitorCarries m).comp
    (Carries.comp (p' := pantsHead m (tensorObj c c)) (pantsHeadNat m p) (productCarries m α))

end BordismPresentation
