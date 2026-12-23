import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.Ring.Opposite
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Sheaf

/-!
# Opposite rings of presheaves of rings

Taking the opposite ring of the values of a presheaf of rings keeps sheaves and locally bijective
maps.
-/

noncomputable section

universe u

open CategoryTheory

namespace RingCat

/-- The functor `R ↦ Rᵐᵒᵖ` on rings. -/
def oppositeRing : RingCat.{u} ⥤ RingCat.{u} where
  obj R := RingCat.of Rᵐᵒᵖ
  map f := RingCat.ofHom (RingHom.op f.hom)

variable {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)

/-- The opposite ring of a sheaf of rings is a sheaf. -/
theorem isSheaf_oppositeRing {P : Cᵒᵖ ⥤ RingCat.{u}} (h : Presheaf.IsSheaf J P)
    [J.HasSheafCompose (forget RingCat.{u})] :
    Presheaf.IsSheaf J (P ⋙ oppositeRing) := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget J _ (forget RingCat.{u})]
  exact (Presheaf.isSheaf_of_iso_iff (NatIso.ofComponents
    (fun U => (MulOpposite.opEquiv (α := P.obj U)).toIso) fun _ => rfl)).1
      ((sheafCompose J (forget RingCat.{u})).obj ⟨P, h⟩).property

variable {P Q : Cᵒᵖ ⥤ RingCat.{u}} (η : P ⟶ Q)

instance [Presheaf.IsLocallyInjective J η] :
    Presheaf.IsLocallyInjective J (Functor.whiskerRight η oppositeRing) where
  equalizerSieve_mem {U} r r' h := by
    refine J.superset_covering (fun V f hf => congrArg MulOpposite.op hf)
      (Presheaf.equalizerSieve_mem J η (MulOpposite.unop r) (MulOpposite.unop r') ?_)
    exact congrArg MulOpposite.unop h

instance [Presheaf.IsLocallySurjective J η] :
    Presheaf.IsLocallySurjective J (Functor.whiskerRight η oppositeRing) where
  imageSieve_mem {U} s := by
    refine J.superset_covering ?_ (Presheaf.imageSieve_mem J η (MulOpposite.unop s))
    rintro V f ⟨t, ht⟩
    exact ⟨MulOpposite.op t, congrArg MulOpposite.op ht⟩

end RingCat
