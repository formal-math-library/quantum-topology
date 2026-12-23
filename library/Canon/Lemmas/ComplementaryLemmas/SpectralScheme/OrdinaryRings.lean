import Canon.AlgebraicGeometry.Spectral.EllipticCurve.Basic
import Canon.Lemmas.ComplementaryLemmas.SpectralScheme.FlatComposition
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Ordinary rings and schemes in spectral algebraic geometry

An Eilenberg–MacLane functor sends each commutative ring `R` to a ring spectrum `HR` with `π₀ = R`
and without other homotopy groups. It turns flat ring homomorphisms into flat maps of ring spectra
and each ordinary scheme into a derived scheme, with the same underlying scheme.

## Main definitions

* `ComplementaryLemmas.SpectralScheme.OrdinaryRings`: Eilenberg–MacLane functors.
* `ComplementaryLemmas.SpectralScheme.OrdinaryRings.ordinary`: ordinary schemes as derived schemes.
-/

open CategoryTheory DirectSum FurtherNotions FurtherTheory TensorProduct Opposite TopologicalSpace
  AlgebraicGeometry AlgebraicGeometry.Spectral

noncomputable section

namespace ComplementaryLemmas.SpectralScheme

open HomotopyPiece StableConjugation

/-- The two descriptions of the ring `π₀A`. -/
def pi0Equiv (A : CommutativeRingSpectrum) : HomotopyRing A ≃+* HomotopyPiece A.obj 0 where
  __ := homotopyGroupEquiv A 0
  map_mul' x y := of_injective (β := HomotopyPiece A.obj) 0
    ((HomotopyRing.incl_mul x y).trans (of_zero_mul _ _ _).symm)

theorem pi0Map_pi0Equiv {A B : CommutativeRingSpectrum} (φ : A ⟶ B) (x : HomotopyRing A) :
    pi0Map φ (pi0Equiv A x) = pi0Equiv B (HomotopyRing.map φ x) := by
  obtain ⟨⟨⟨n, hn⟩, p⟩, rfl⟩ := HomotopyRing.mk_surjective x
  refine (congrArg (pi0Map φ) (HomotopyRing.homotopyGroupEquiv_ofLoop hn p)).trans ?_
  refine (homotopyPieceMap_ofLoop φ _ _ _).trans ?_
  refine (HomotopyRing.homotopyGroupEquiv_ofLoop hn _).symm.trans ?_
  exact (congrArg (homotopyGroupEquiv B 0) (HomotopyRing.mapHom_mk φ ⟨⟨n, hn⟩, p⟩)).symm

/-- An Eilenberg–MacLane functor: it sends each commutative ring `R` to a ring spectrum `HR` with
`π₀(HR) = R` and without other homotopy groups. -/
structure OrdinaryRings where
  /-- The functor `R ↦ HR`. -/
  functor : CommRingCat.{0} ⥤ CommutativeRingSpectrum
  /-- The isomorphisms `π₀(HR) = R`. -/
  iso : functor ⋙ FurtherNotions.homotopyRing ≅ 𝟭 CommRingCat.{0}
  subsingleton (R : CommRingCat.{0}) {k : ℤ} (hk : k ≠ 0) :
    Subsingleton (HomotopyPiece (functor.obj R).obj k)

namespace OrdinaryRings

variable (H : OrdinaryRings)

/-- A flat homomorphism of rings gives a flat map of ring spectra. -/
theorem isFlatMap_map {R S : CommRingCat.{0}} (f : R ⟶ S) (hf : f.hom.Flat) :
    IsFlatMap (H.functor.map f) := by
  have h0 : (pi0Map (H.functor.map f)).Flat := by
    let a (R : CommRingCat.{0}) : R ≃+* HomotopyPiece (H.functor.obj R).obj 0 :=
      (H.iso.app R).symm.commRingCatIsoToRingEquiv.trans (pi0Equiv _)
    have h : pi0Map (H.functor.map f) =
        ((a S : S →+* _).comp f.hom).comp ((a R).symm : _ →+* R) := RingHom.ext fun x => by
      obtain ⟨y, rfl⟩ := (a R).surjective x
      refine (pi0Map_pi0Equiv _ _).trans ?_
      have h1 := congrArg (pi0Equiv _) (ConcreteCategory.congr_hom (H.iso.inv.naturality f) y)
      refine h1.symm.trans (congrArg (fun y => a S (f.hom y)) ((a R).symm_apply_apply y).symm)
    rw [h]
    exact (RingHom.Flat.of_bijective (a R).symm.bijective).comp
      (hf.comp (.of_bijective (a S).bijective))
  refine (isFlatMap_iff _).2 ⟨h0, fun k => ?_⟩
  obtain rfl | hk := eq_or_ne k 0
  · let _ := (pi0Map (H.functor.map f)).toAlgebra
    exact (isBaseChange_iff (Algebra.linearMap (HomotopyPiece (H.functor.obj R).obj 0)
      (HomotopyPiece (H.functor.obj S).obj 0))).1 (IsBaseChange.linearMap _ _)
  · have h1 := H.subsingleton R hk
    have h2 := H.subsingleton S hk
    let _ := (pi0Map (H.functor.map f)).toAlgebra
    exact ⟨⟨⟨fun _ => 0, fun _ => 0, fun _ => Subsingleton.elim _ _,
      fun _ => Subsingleton.elim _ _⟩, fun _ _ => (add_zero 0).symm⟩,
      fun _ _ => Subsingleton.elim _ _⟩

/-- An ordinary scheme as a derived scheme. -/
abbrev ordinaryObj (X : Scheme.{0}) : SpectralScheme where
  space := H.functor.mapPresheaf.obj (ringedSpace.obj X)
  shadow :=
    { scheme := X
      comparison :=
        { base := 𝟙 _
          c := { app U := H.iso.hom.app (X.presheaf.obj U)
                 naturality U V i := H.iso.hom.naturality (X.presheaf.map i) } }
      isBasis := Opens.isBasis_iff_nbhd.2 fun {V t} ht => by
        obtain ⟨W, hW, h, hV⟩ := Opens.isBasis_iff_nbhd.1 X.isBasis_affineOpens ht
        exact ⟨W, ⟨⟨t, h⟩, hW⟩, h, hV⟩
      isIso_app W _ := inferInstanceAs (IsIso (H.iso.hom.app _))
      isFlatMap_map {V W} i hV hW := H.isFlatMap_map _ (by
        have h := (𝟙 X : X ⟶ X).flat_appLE hW.2 hV.2 i.le
        exact (congrArg (fun f => f.hom.Flat) (Category.id_comp (X.presheaf.map i.op))).mp h) }

/-- Ordinary schemes as derived schemes. -/
def ordinary : Scheme.{0} ⥤ SpectralScheme where
  obj := H.ordinaryObj
  map f := InducedCategory.homMk
    { left := f
      right := H.functor.mapPresheaf.map (ringedSpace.map f)
      w := PresheafedSpace.hext _ _ rfl (heq_of_eq (NatTrans.ext (funext fun U =>
        (H.iso.hom.naturality (f.app U.unop)).symm))) }
  map_id X := InducedCategory.hom_ext (CommaMorphism.ext rfl
    ((ringedSpace ⋙ H.functor.mapPresheaf).map_id X))
  map_comp f g := InducedCategory.hom_ext (CommaMorphism.ext rfl
    ((ringedSpace ⋙ H.functor.mapPresheaf).map_comp f g))

end OrdinaryRings

end ComplementaryLemmas.SpectralScheme
