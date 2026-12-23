import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.Generation.ClosedShadow
import Canon.CobordismLow.FramedBicategory.Proofs.Geometry.StateFamily

/-!
# Framed circles as generation reads them

A framed bordism over the oriented standard circle is isomorphic to a standard circle over the
identification of the oriented circles, also when the oriented endomorphisms are read at an equal
object.

## Main results

* `CobordismLow.FramedModel.exists_circleTurn_orientedEnds`: every framed circle is standard.
-/

open CategoryTheory

noncomputable section

namespace CobordismLow

namespace FramedModel

/-- A functor sends an isomorphism over an identity to one whose inverse is over an identity. -/
theorem map_inv_eq_eqToHom {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {a b : C}
    (e : a ≅ b) {h : F.obj a = F.obj b} (he : F.map e.hom = eqToHom h) :
    F.map e.inv = eqToHom h.symm := by
  rw [← cancel_epi (F.map e.hom), ← F.map_comp, e.hom_inv_id, F.map_id, he, eqToHom_trans,
    eqToHom_refl]

/-- Every framed bordism over the oriented standard circle, read at an equal object, is isomorphic
to a standard circle over an identity. -/
theorem exists_circleTurn_orientedEnds {P : Canon.BordismPoints ℤˣ}
    (h : FramedPoints.empty.orientedPoints = P)
    (N : FramedBordism FramedPoints.empty FramedPoints.empty)
    (hN : (orientedEnds h).obj N = (orientedEnds h).obj (circleTurn 0)) :
    ∃ (k : ℤ) (e : N ≅ circleTurn k)
      (he : (orientedEnds h).obj N = (orientedEnds h).obj (circleTurn k)),
      (orientedEnds h).map e.hom = eqToHom he := by
  subst h
  obtain ⟨k, e, he, hom⟩ := exists_iso_circleTurn_eqToHom N
    (Eq.trans hN (oriented_circleTurn 0))
  exact ⟨k, e.symm, he.symm, map_inv_eq_eqToHom (orientedFunctor _ _) e hom⟩

end FramedModel

end CobordismLow
