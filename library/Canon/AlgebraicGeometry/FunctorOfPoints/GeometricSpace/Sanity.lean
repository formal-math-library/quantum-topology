import Canon.AlgebraicGeometry.FunctorOfPoints.GeometricSpace
import Canon.Lemmas.ComplementaryLemmas.GeometricSpace.Adjunction
import Mathlib.AlgebraicGeometry.GammaSpecAdjunction

namespace AlgebraicGeometry.FunctorOfPoints.Sanity

universe t v u

open CategoryTheory Limits Opposite ComplementaryLemmas

variable {R : Type u} [CommRing R]

/-- The underlying space of `|X|` is the space of geometric points of `X`. -/
theorem toTopCat_geometricSpace (X : CommAlgCat.{v} R ⥤ Type t) :
    (geometricSpace X).toTopCat = TopCat.of (GeometricPoint X) :=
  rfl

/-- For `X = Spec B` the geometric space `|X|` is the locally ringed space `Spec B`. -/
theorem nonempty_geometricSpace_spec_iso (B : CommAlgCat.{v} R) :
    Nonempty (geometricSpace (coyoneda.obj (op B)) ≅
      Spec.toLocallyRingedSpace.obj (op (CommRingCat.of (ULift.{max u (v + 1)} B)))) :=
  ⟨(GeometricSpace.isoSpec (.coyoneda (op B))).symm⟩

/-- The structure sheaf counts: the geometric spaces of `Spec B` and `Spec C` are isomorphic exactly
if the rings `B` and `C` are, so the spectra of two different fields have different spaces. -/
theorem nonempty_geometricSpace_iso_iff (B C : CommAlgCat.{v} R) :
    Nonempty (geometricSpace (coyoneda.obj (op B)) ≅ geometricSpace (coyoneda.obj (op C))) ↔
      Nonempty (B ≃+* C) := by
  obtain ⟨eB⟩ := nonempty_geometricSpace_spec_iso B
  obtain ⟨eC⟩ := nonempty_geometricSpace_spec_iso C
  refine ⟨fun ⟨e⟩ ↦ ?_, fun ⟨e⟩ ↦ ?_⟩
  · have i := Spec.fullyFaithfulToLocallyRingedSpace.preimageIso (eB.symm ≪≫ e ≪≫ eC)
    exact ⟨ULift.ringEquiv.symm.trans (i.unop.commRingCatIsoToRingEquiv.symm.trans ULift.ringEquiv)⟩
  · have i : CommRingCat.of (ULift.{max u (v + 1)} B) ≅ CommRingCat.of (ULift.{max u (v + 1)} C) :=
      (ULift.ringEquiv.trans (e.trans ULift.ringEquiv.symm)).toCommRingCatIso
    exact ⟨eB ≪≫ Spec.toLocallyRingedSpace.mapIso i.symm.op ≪≫ eC.symm⟩

/-- `|-|` is a functor, left adjoint to `S(-)`. -/
theorem exists_adjunction_geometricRightAdjoint :
    ∃ F : (CommAlgCat.{v} R ⥤ Type (max u (v + 1))) ⥤ LocallyRingedSpace.{max u (v + 1)},
      (∀ X, F.obj X = geometricSpace X) ∧
        Nonempty (F ⊣ geometricRightAdjoint.{max u (v + 1), v} R) :=
  ⟨GeometricSpace.space R, GeometricSpace.space_obj R, ⟨GeometricSpace.adjunction R⟩⟩

/-- Agreement: the `B`-points of `S(Spec A)` are the ring maps `A → B`, so `S` sends the locally
ringed space `Spec A` to the functor `Spec A`. -/
theorem geometricRightAdjoint_spec (A : CommRingCat.{max v t}) (B : CommAlgCat.{v} R) :
    Nonempty (((geometricRightAdjoint.{t} R).obj (Spec.toLocallyRingedSpace.obj (op A))).obj B ≃
      (A →+* B)) :=
  ⟨((Spec.fullyFaithfulToLocallyRingedSpace.homEquiv
    (X := op (CommRingCat.of (ULift.{t} B))) (Y := op A)).symm.trans (opEquiv _ _)).trans
    { toFun f := ULift.ringEquiv.toRingHom.comp f.hom
      invFun f := CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp f)
      left_inv _ := rfl
      right_inv _ := rfl }⟩

/-- Degenerate case: `S(∅)` has no `B`-points for a nonzero `B`, since `Spec B` is nonempty. -/
theorem isEmpty_geometricRightAdjoint_empty (B : CommAlgCat.{v} R) [Nontrivial B] :
    IsEmpty (((geometricRightAdjoint.{t} R).obj
      Scheme.empty.{max v t}.toLocallyRingedSpace).obj B) := by
  refine ⟨fun g => ?_⟩
  obtain ⟨M, hM⟩ := Ideal.exists_maximal (ULift.{t} B)
  exact PEmpty.elim (g.base (⟨M, hM.isPrime⟩ : PrimeSpectrum (ULift.{t} B)))

end AlgebraicGeometry.FunctorOfPoints.Sanity
