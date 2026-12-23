import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.CobordismLow.Equivariant.FibreLiftEquivalence
import Canon.Lemmas.DerivedGeometry.MappingPrestack.FibreProductMaps
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Basic

/-!
# A weak equivalence onto a pullback of mapping spaces

A surjection with acyclic kernel onto a fibre product of algebras over a field gives a weak
equivalence from the mapping space to the pullback of mapping spaces.

## Main results

* `DerivedGeometry.isWeakEquivalence_pullback_lift_mapsPostcomp`: the weak equivalence.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory DirectSum TensorProduct
open CommDGAlgCat (fibreProduct fibreFst fibreSnd FibreCarrier fibreLift)

noncomputable section

namespace DerivedGeometry

variable {k : Type u} [Field k] {X Y Z : CommDGAlgCat.{u} k} (f : X ⟶ Z) (g : Y ⟶ Z)
  {R : CommDGAlgCat.{u} k}

variable [CharZero k]

/-- **A surjection onto the fibre product with acyclic kernel.** It induces a weak equivalence
from the mapping space to the pullback of the mapping spaces. -/
theorem isWeakEquivalence_pullback_lift_mapsPostcomp (hR : IsSemifree R)
    {S : CommDGAlgCat.{u} k} (a : S ⟶ X) (b : S ⟶ Y) (h : a ≫ f = b ≫ g)
    (hsurj : Function.Surjective (fibreLift a b h).hom.toAlgHom)
    (hker : ∀ x, (fibreLift a b h).hom.toAlgHom x = 0 → S.obj.d x = 0 →
      ∃ c, (fibreLift a b h).hom.toAlgHom c = 0 ∧ S.obj.d c = x) :
    HigherCat.IsWeakEquivalence (pullback.lift (mapsPostcomp R a) (mapsPostcomp R b)
      (by rw [← mapsPostcomp_comp, ← mapsPostcomp_comp, h]) :
        (mapsUnderForms R S : SSet.{u}) ⟶ pullback (mapsPostcomp R f) (mapsPostcomp R g)) := by
  let e := (isPullback_mapsPostcomp_fibre (R := R) f g).isoPullback
  have hab : pullback.lift (mapsPostcomp R a) (mapsPostcomp R b)
      (by rw [← mapsPostcomp_comp, ← mapsPostcomp_comp, h]) =
      mapsPostcomp R (fibreLift a b h) ≫ e.hom := by
    refine pullback.hom_ext ?_ ?_ <;>
      simp only [e, pullback.lift_fst, pullback.lift_snd, Category.assoc,
        IsPullback.isoPullback_hom_fst, IsPullback.isoPullback_hom_snd, ← mapsPostcomp_comp] <;>
      rfl
  rw [hab]
  obtain ⟨σ, hσ, ⟨H⟩⟩ := InfinityCat.exists_section_of_hasLiftingProperty_boundary
    (mapsPostcomp R (fibreLift a b h)) fun m ↦ hasLiftingProperty_mapsPostcomp _ hsurj hker hR m
  exact (HigherCat.isWeakEquivalence_of_homotopyInverse _ σ
    (HigherCat.HomotopyClass.mk_eq_of_homotopy H) (congrArg HigherCat.HomotopyClass.mk hσ)).comp
    ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.of_isIso e.hom))

end DerivedGeometry

end
