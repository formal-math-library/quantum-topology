import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.Intersection
import Mathlib.RingTheory.RingHom.Etale

/-!
# Affine opens inside affine opens are étale on `H₀`

An edge between strongly initial dg points of affine opens is locally on the target a localisation
on homology, so its map on `H₀` is étale.

## Main results

* `RingHom.etale_of_bijective_away`: maps bijective up to powers are étale.
* `DerivedGeometry.Prestack.etale_zeroHomologyMap_of_edge`: affine opens.
-/

universe u

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  InfinityCat

set_option synthInstance.maxHeartbeats 100000

noncomputable section

/-- A map bijective up to powers of elements whose images generate the unit ideal of the target
is étale. -/
theorem RingHom.etale_of_bijective_away {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)
    {ι : Type*} (a : ι → R) (hspan : Ideal.span (Set.range fun j => φ (a j)) = ⊤)
    (hker : ∀ j x, φ x = 0 → ∃ n, a j ^ n * x = 0)
    (hsurj : ∀ j y, ∃ n x, φ (a j) ^ n * y = φ x) : φ.Etale := by
  refine RingHom.Etale.ofLocalizationSpanTarget φ _ hspan ?_
  rintro ⟨_, j, rfl⟩
  let := ((algebraMap S (Localization.Away (φ (a j)))).comp φ).toAlgebra
  have := φ.isLocalizationAway_of_bijective_away (a j) (hker j) (hsurj j)
  exact RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (a j))

namespace DerivedGeometry.Prestack

open CommDGAlgCat

variable {k : Type u} [CommRing k] [Algebra ℚ k] {Y : Prestack k}
  {P Q : Set (Y.points _⦋0⦌)} (hP : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj P)
  (hQ : IsZariskiOpen (animatedAlgebras.piZero k) Y.proj Q)
  {y z : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
  {hyP : y ∈ (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
    {w | w.1.1 ∈ P}).obj (op ⦋0⦌)}
  (hy : InfinityCat.IsStronglyInitial (X := (InfinityCat.fullSubcomplex
    (dgPoints Y : SSet.{u + 1}) {w | w.1.1 ∈ P} : SSet.{u + 1})) ⟨y, hyP⟩)
  {hzQ : z ∈ (InfinityCat.fullSubcomplex (dgPoints Y : SSet.{u + 1})
    {w | w.1.1 ∈ Q}).obj (op ⦋0⦌)}
  (hz : InfinityCat.IsStronglyInitial (X := (InfinityCat.fullSubcomplex
    (dgPoints Y : SSet.{u + 1}) {w | w.1.1 ∈ Q} : SSet.{u + 1})) ⟨z, hzQ⟩)

include hP hQ hy hz

/-- **An affine open in a larger one is étale on `H₀`.** -/
theorem etale_zeroHomologyMap_of_edge {R S : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {φ : R.1 ⟶ S.1} (e : SSet.Edge y z)
    (he : (dgPoints.algebra Y).app _ e.edge = (algebraEdge φ).edge) :
    (zeroHomologyMap φ).toRingHom.Etale := by
  obtain ⟨n, a, ha, h⟩ := exists_zeroCycles_of_edge hP hQ hy hz e he
  have hφ : (homologyZeroMap φ).Etale := by
    refine RingHom.etale_of_bijective_away _ _ ha (fun j r hr => ?_) fun j s => ?_
    · obtain ⟨N, hN⟩ := (h j 0).1 ⟨r.1, r.2⟩ (Subtype.ext (congrArg Subtype.val hr))
      exact ⟨N, Subtype.ext (congrArg Subtype.val hN)⟩
    · obtain ⟨N, x, hx⟩ := (h j 0).2 ⟨s.1, s.2⟩
      exact ⟨N, ⟨x.1, x.2⟩, Subtype.ext (congrArg Subtype.val hx)⟩
  have h : (zeroHomologyMap φ).toRingHom =
      ((zeroClassEquiv S.1).symm.toRingHom.comp (homologyZeroMap φ)).comp
        (zeroClassEquiv R.1).toRingHom :=
    RingHom.ext fun r => ((zeroClassEquiv S.1).symm_apply_apply _).symm.trans
      (congrArg (zeroClassEquiv S.1).symm (zeroClassEquiv_zeroHomologyMap φ r))
  rw [h]
  exact RingHom.Etale.respectsIso.2 _ (zeroClassEquiv R.1)
    (RingHom.Etale.respectsIso.1 _ (zeroClassEquiv S.1).symm hφ)

end DerivedGeometry.Prestack

end
