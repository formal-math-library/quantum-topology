import Canon.Lemmas.ComplementaryLemmas.EllipticDeformation.Universal
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.OrdinaryDeformations
import Mathlib.RingTheory.AdicCompletion.Noetherian

/-!
# The ring of a universal preoriented deformation

Let `P` be the class of preoriented deformations of an elliptic curve `K` over complete Noetherian
ring spectra. The classical universal deformation of an elliptic curve in Weierstrass form over a
perfect field of characteristic `p` belongs to `P`. If `K` is a member of a family that is étale
over the moduli stack of elliptic curves, the functions on the base of the family map to `π₀` of a
universal deformation in `P`, and from there to their completion.

## Main results

* `ComplementaryLemmas.PreorientedCurve.exists_powerSeries`: the classical universal deformation.
* `ComplementaryLemmas.PreorientedCurve.exists_comp_eq_algebraMap`: the functions on the base.
* `ComplementaryLemmas.PreorientedCurve.exists_injective_parameterRing`: the family
  `y² + 3bxy + y = x³`.
-/

open CategoryTheory hiding Projective
open Limits DirectSum FurtherNotions FurtherTheory AlgebraicGeometry EllipticCurve
open FurtherNotions.WeierstrassScheme
open WeierstrassCurve (Projective)
open scoped WeierstrassCurve.Projective

noncomputable section

namespace ComplementaryLemmas.PreorientedCurve

open SpectralScheme EllipticModuli

section PowerSeries

open EllipticDeformation

/-- The universal deformation of an elliptic curve in Weierstrass form over a perfect field `k`
underlies a preoriented one, over a ring spectrum with `π₀` the power series over the Witt vectors
of `k`. -/
theorem exists_powerSeries (p : ℕ) [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectField k]
    (W : Projective k) [W.IsElliptic] :
    ∃ D : StructuredArrow (total W) classical,
      letI r : FurtherNotions.homotopyRing.obj (base.obj D.right).unop →+* k :=
        (Total.Hom.ring D.hom).hom
      (IsNoetherianRing (FurtherNotions.homotopyRing.obj (base.obj D.right).unop) ∧
        Function.Surjective r ∧
        IsAdicComplete (RingHom.ker r) (FurtherNotions.homotopyRing.obj (base.obj D.right).unop) ∧
        ∀ n, Module.Finite (HomotopyPiece (base.obj D.right).unop.obj 0)
          (HomotopyPiece (base.obj D.right).unop.obj n)) ∧
      Nonempty (FurtherNotions.homotopyRing.obj (base.obj D.right).unop ≃+*
        PowerSeries (WittVector p k)) := by
  have key (W' : Projective k) [W'.IsElliptic]
      (h : (universalCurve p W).map (residue p k) = W') :
      ∃ x : total W' ⟶ total (universalCurve p W), x.ring = CommRingCat.ofHom (residue p k) := by
    subst h
    let _ := (residue p k).toAlgebra
    exact ⟨totalBaseChange (universalCurve p W) k, rfl⟩
  obtain ⟨x, hx⟩ := key W (map_universalCurve p W)
  obtain ⟨Y, ⟨i⟩, hY⟩ := exists_iso_total (universalCurve p W)
  refine ⟨.mk (x ≫ i.inv), (isAdicComplete_homotopyRing_iff i hY x).2 ?_,
    ⟨(Iso.commRingCatIsoToRingEquiv ⟨Total.Hom.ring i.hom, Total.Hom.ring i.inv,
      congrArg Total.Hom.ring i.inv_hom_id, congrArg Total.Hom.ring i.hom_inv_id⟩).symm⟩⟩
  have hc := isAdicComplete_maximalIdeal (p := p) k
  rw [← IsLocalRing.ker_eq_maximalIdeal _ (residue_surjective p k)] at hc
  rw [hx]
  exact ⟨inferInstanceAs (IsNoetherianRing (PowerSeries (WittVector p k))),
    residue_surjective p k, hc⟩

end PowerSeries

variable {K : Total} {P : ObjectProperty (StructuredArrow K classical)} {T : P.FullSubcategory}
  (hP : ∀ D, P D ↔
    letI r : FurtherNotions.homotopyRing.obj (base.obj D.right).unop →+* K.R :=
      (Total.Hom.ring D.hom).hom
    IsNoetherianRing (FurtherNotions.homotopyRing.obj (base.obj D.right).unop) ∧
      Function.Surjective r ∧
      IsAdicComplete (RingHom.ker r) (FurtherNotions.homotopyRing.obj (base.obj D.right).unop) ∧
      ∀ n, Module.Finite (HomotopyPiece (base.obj D.right).unop.obj 0)
        (HomotopyPiece (base.obj D.right).unop.obj n))
  (hT : IsTerminal ((equivalences (P.ι ⋙ StructuredArrow.proj K classical)).Q.obj T))

include hP hT

/-- Let the elliptic curve `K` be a member of a family that is étale over the moduli stack of
elliptic curves. The functions on the base of the family map to `π₀` of the universal preoriented
deformation of `K`, and from there to their completion. -/
theorem exists_comp_eq_algebraMap
    {C : Type} [CommRing C] {W : Projective C} [W.IsElliptic] (hW : IsEtaleClassified (total W))
    (x : K ⟶ total W) (hx : Function.Surjective x.ring.hom) {I : Ideal C}
    (hI : RingHom.ker x.ring.hom = I) :
    ∃ (g : C →+* FurtherNotions.homotopyRing.obj (base.obj T.obj.right).unop)
      (f : FurtherNotions.homotopyRing.obj (base.obj T.obj.right).unop →+* AdicCompletion I C),
      f.comp g = algebraMap C (AdicCompletion I C) := by
  have : Algebra.FinitePresentation ℤ C := hW.1
  have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing ℤ C
  obtain ⟨hN, y, hyx, hy⟩ := exists_completion W x hx hI
  obtain ⟨Y, ⟨i⟩, hY⟩ := exists_iso_total (W.baseChange (AdicCompletion I C))
  have hD := (isAdicComplete_homotopyRing_iff i hY y).2 ⟨hN, hy⟩
  obtain ⟨b, hb⟩ := exists_hom_of_isTerminal hT ⟨.mk (y ≫ i.inv), (hP _).2 hD⟩
  obtain ⟨-, hs, hc, -⟩ := (hP _).1 T.property
  rw [← hb] at hs hc
  obtain ⟨g, hg⟩ := exists_comp_ring_eq hW (y ≫ i.inv) b
    (i.hom ≫ totalBaseChange W (AdicCompletion I C)) hs hc hD.2.2.1.toIsHausdorff
  refine ⟨g.hom, (Total.Hom.ring b ≫ Total.Hom.ring i.inv).hom, congrArg CommRingCat.Hom.hom
    (?_ : g ≫ Total.Hom.ring b ≫ Total.Hom.ring i.inv = CommRingCat.ofHom (algebraMap _ _))⟩
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hg).trans ?_)
  exact (Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (congrArg Total.Hom.ring i.inv_hom_id)).trans (Category.comp_id _))

open Deuring in
/-- If `K` is a member of the family `y² + 3bxy + y = x³`, then `π₀` of the universal preoriented
deformation of `K` contains the ring `ℤ[b][1 / 3(b³ - 1)]`. -/
theorem exists_injective_parameterRing [Nontrivial K.R] (x : K ⟶ total family)
    (hx : Function.Surjective x.ring.hom) :
    ∃ g : ParameterRing →+* FurtherNotions.homotopyRing.obj (base.obj T.obj.right).unop,
      Function.Injective g := by
  let r : ParameterRing →+* K.R := x.ring.hom
  obtain ⟨g, f, h⟩ :=
    exists_comp_eq_algebraMap hP hT isEtaleClassified_family x hx (I := RingHom.ker r) rfl
  have : IsNoetherianRing ParameterRing := IsLocalization.isNoetherianRing
    (.powers (3 * (Polynomial.X ^ 3 - 1) : Polynomial ℤ)) _ inferInstance
  have : IsHausdorff (RingHom.ker r) ParameterRing := .of_isDomain _ (RingHom.ker_ne_top r)
  refine ⟨g, .of_comp (f := f) ?_⟩
  rw [← RingHom.coe_comp, h]
  exact AdicCompletion.of_injective _ _

end ComplementaryLemmas.PreorientedCurve
