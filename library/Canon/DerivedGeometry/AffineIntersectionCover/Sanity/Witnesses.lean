import Canon.DerivedGeometry.ZariskiOpen.Sanity
import Canon.Lemmas.InfinityCat.NerveFullSubcategory
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The punctured plane

The plane without its origin, as a prestack on algebras, for tests: the loci where a coordinate is
invertible are affine opens, and the punctured plane is not affine.
-/

namespace DerivedGeometry.AffineIntersectionCoverTests

universe u

open CategoryTheory Simplicial DerivedGeometry.ZariskiOpenTests MvPolynomial InfinityCat

/-- The coordinate ring of the affine plane over `ℚ`. -/
noncomputable abbrev plane : CommAlgCat.{0} ℚ := CommAlgCat.of ℚ (MvPolynomial (Fin 2) ℚ)

/-- The points of the plane at which the two coordinates generate the unit ideal. -/
def awayFromOrigin : ObjectProperty (Under plane) := fun A =>
  ∃ a b : A.right, a * A.hom.hom (X 0) + b * A.hom.hom (X 1) = 1

/-- The points of the punctured plane. -/
abbrev PlanePoint : Type 1 := awayFromOrigin.FullSubcategory

/-- The prestack of the punctured plane. -/
noncomputable def puncturedPlane : nerve PlanePoint ⟶ nerve (CommAlgCat.{0} ℚ) :=
  nerveMap (awayFromOrigin.ι ⋙ Under.forget plane)

/-- The points at which `r` is invertible. -/
def inverts (r : plane) : ObjectProperty PlanePoint := fun A => IsUnit (A.obj.hom.hom r)

/-- They form a Zariski open. -/
theorem isZariskiOpen_inverts (r : plane) :
    IsZariskiOpen (𝟙 _) puncturedPlane (nerveVertices (inverts r)) := fun x => by
  refine ⟨PrimeSpectrum.basicOpen ((nerveEquiv x).obj.hom.hom r), fun y e => ?_⟩
  obtain ⟨x, rfl⟩ := (nerveEquiv (C := PlanePoint)).symm.surjective x
  obtain ⟨y, rfl⟩ := (nerveEquiv (C := PlanePoint)).symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.homEquiv.symm.surjective e
  have h : pointMap (𝟙 _) puncturedPlane (nerve.homEquiv.symm f) = f.hom.right :=
    nerve.homEquiv_edgeMk_map_nerveMap (C := PlanePoint) f (awayFromOrigin.ι ⋙ Under.forget plane)
  rw [h]
  refine Iff.trans ?_ (isUnit_iff_range_subset f.hom.right.hom.toRingHom (x.obj.hom.hom r))
  exact Iff.of_eq (congrArg IsUnit
    (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (Under.w f.hom)) r).symm)

/-- A class of objects with an initial one spans an affine subprestack. -/
theorem isAffineSubprestack_nerveVertices {C : Type 1} [Category.{0} C] (P : ObjectProperty C)
    (I : P.FullSubcategory) (hI : Limits.IsInitial I) :
    IsAffineSubprestack (nerveVertices P) := by
  refine ⟨(nerveToFull P).app _ (nerveEquiv.symm I), fun n σ hσ => ?_⟩
  obtain ⟨τ, hτ⟩ := (StronglyInitialSanity.isStronglyInitial_nerve_iff I).2 ⟨hI⟩ n
    (σ ≫ fullToNerve P) ((congrArg ((fullToNerve P).app _) hσ).trans rfl)
  refine ⟨τ ≫ nerveToFull P, ?_⟩
  rw [← Category.assoc, hτ, Category.assoc, fullToNerve_nerveToFull, Category.comp_id]

theorem chartHom_ext (r : MvPolynomial (Fin 2) ℚ) {B : Type} [CommRing B] [Algebra ℚ B]
    {f g : Localization.Away r →ₐ[ℚ] B}
    (h : ∀ c : MvPolynomial (Fin 2) ℚ, f (algebraMap _ (Localization.Away r) c) =
      g (algebraMap _ (Localization.Away r) c)) : f = g :=
  IsLocalization.algHom_ext (Submonoid.powers r) (AlgHom.ext h)

/-- The plane localised at `r`, as a point of the punctured plane when inverting `r` keeps away
from the origin. -/
noncomputable def chart (r : MvPolynomial (Fin 2) ℚ)
    (hr : ∀ A : Under plane, IsUnit (A.hom.hom r) → awayFromOrigin A) :
    (inverts r).FullSubcategory :=
  ⟨⟨Under.mk (CommAlgCat.ofHom
      (IsScalarTower.toAlgHom ℚ plane (Localization.Away r)) :
        plane ⟶ CommAlgCat.of ℚ (Localization.Away r)),
      hr _ (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r)⟩,
    IsLocalization.Away.algebraMap_isUnit (S := Localization.Away r) r⟩

/-- It is initial among the points at which `r` is invertible. -/
noncomputable def isInitialChart (r : MvPolynomial (Fin 2) ℚ)
    (hr : ∀ A : Under plane, IsUnit (A.hom.hom r) → awayFromOrigin A) :
    Limits.IsInitial (chart r hr) :=
  Limits.IsInitial.ofUniqueHom
    (fun A => ObjectProperty.homMk (ObjectProperty.homMk (Under.homMk
      (CommAlgCat.ofHom (IsLocalization.liftAlgHom (M := Submonoid.powers r)
        (S := Localization.Away r)
        (f := A.obj.obj.hom.hom) fun ⟨_, n, hn⟩ => by
          subst hn
          rw [map_pow]
          exact A.property.pow n))
      (CommAlgCat.hom_ext (AlgHom.ext fun c =>
        IsLocalization.lift_eq (S := Localization.Away r) _ c)))))
    fun A f => ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _ (Under.UnderMorphism.ext
      (CommAlgCat.hom_ext (chartHom_ext r fun c =>
        (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (Under.w f.hom.hom)) c).trans
          (IsLocalization.lift_eq (S := Localization.Away r) _ c).symm))))

theorem awayFromOrigin_of_zero (A : Under plane) (h : IsUnit (A.hom.hom (X 0))) :
    awayFromOrigin A :=
  ⟨↑h.unit⁻¹, 0, by rw [zero_mul, add_zero]; exact h.val_inv_mul⟩

theorem awayFromOrigin_of_one (A : Under plane) (h : IsUnit (A.hom.hom (X 1))) :
    awayFromOrigin A :=
  ⟨0, ↑h.unit⁻¹, by rw [zero_mul, zero_add]; exact h.val_inv_mul⟩

theorem awayFromOrigin_of_mul (A : Under plane) (h : IsUnit (A.hom.hom (X 0 * X 1))) :
    awayFromOrigin A := by
  rw [map_mul] at h
  exact awayFromOrigin_of_zero A (isUnit_of_mul_isUnit_left h)

theorem inverts_inter :
    nerveVertices (inverts (X 0)) ∩ nerveVertices (inverts (X 1)) =
      nerveVertices (inverts (X 0 * X 1 : MvPolynomial (Fin 2) ℚ)) :=
  Set.ext fun x => by
    show IsUnit _ ∧ IsUnit _ ↔ IsUnit ((nerveEquiv x).obj.hom.hom (X 0 * X 1))
    rw [map_mul, IsUnit.mul_iff]

/-- The punctured plane is not affine, so one open does not serve. -/
theorem not_isAffineSubprestack_puncturedPlane :
    ¬ IsAffineSubprestack (Set.univ : Set ((nerve PlanePoint) _⦋0⦌)) := by
  rintro ⟨v, hv⟩
  obtain ⟨I, hI⟩ : ∃ I : PlanePoint, Nonempty (Limits.IsInitial I) := by
    refine ⟨nerveEquiv v.1, (StronglyInitialSanity.isStronglyInitial_nerve_iff _).1
      fun n σ hσ => ?_⟩
    replace hσ := hσ.trans (Equiv.symm_apply_apply _ _)
    obtain ⟨τ, hτ⟩ := hv n (SSet.Subcomplex.lift σ (fun _ _ _ _ => trivial)) (Subtype.ext hσ)
    exact ⟨τ ≫ SSet.Subcomplex.ι _,
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ SSet.Subcomplex.ι _) hτ)⟩
  obtain ⟨hI⟩ := hI
  let c0 := chart _ awayFromOrigin_of_zero
  let c1 := chart _ awayFromOrigin_of_one
  let c := chart _ awayFromOrigin_of_mul
  let i0 := (hI.to c0.obj).hom.right.hom
  let i1 := (hI.to c1.obj).hom.right.hom
  have hu0 : IsUnit (c.obj.obj.hom.hom (X 0)) := by
    have := c.property
    change IsUnit (c.obj.obj.hom.hom (X 0 * X 1)) at this
    rw [map_mul] at this
    exact isUnit_of_mul_isUnit_left this
  have hu1 : IsUnit (c.obj.obj.hom.hom (X 1)) := by
    have := c.property
    change IsUnit (c.obj.obj.hom.hom (X 0 * X 1)) at this
    rw [map_mul] at this
    exact isUnit_of_mul_isUnit_right this
  let g0 : c0 ⟶ ⟨c.obj, hu0⟩ := (isInitialChart _ awayFromOrigin_of_zero).to _
  let g1 : c1 ⟶ ⟨c.obj, hu1⟩ := (isInitialChart _ awayFromOrigin_of_one).to _
  have inj : Function.Injective (c.obj.obj.hom.hom : plane → c.obj.obj.right) :=
    IsLocalization.injective (Localization.Away (X 0 * X 1 : MvPolynomial (Fin 2) ℚ))
      (M := Submonoid.powers (X 0 * X 1 : MvPolynomial (Fin 2) ℚ))
      (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero (X_ne_zero _) (X_ne_zero _)))
  have hX : Prime (X 0 : MvPolynomial (Fin 2) ℚ) := MvPolynomial.X_prime
  have key : ∀ a : I.obj.right, ∃ p : MvPolynomial (Fin 2) ℚ,
      g0.hom.hom.right.hom (i0 a) = c.obj.obj.hom.hom p := fun a => by
    have e : g0.hom.hom.right.hom (i0 a) = g1.hom.hom.right.hom (i1 a) :=
      DFunLike.congr_fun (congrArg (fun f : I ⟶ c.obj => f.hom.right.hom)
        (hI.hom_ext (hI.to c0.obj ≫ g0.hom) (hI.to c1.obj ≫ g1.hom))) a
    obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj (R := MvPolynomial (Fin 2) ℚ)
      (S := Localization.Away (X 0 : MvPolynomial (Fin 2) ℚ)) (X 0) (i0 a)
    obtain ⟨m, q, hq⟩ := IsLocalization.Away.surj (R := MvPolynomial (Fin 2) ℚ)
      (S := Localization.Away (X 1 : MvPolynomial (Fin 2) ℚ)) (X 1) (i1 a)
    have w0 : ∀ d, g0.hom.hom.right.hom (c0.obj.obj.hom.hom d) = c.obj.obj.hom.hom d :=
      fun d => DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (Under.w g0.hom.hom)) d
    have w1 : ∀ d, g1.hom.hom.right.hom (c1.obj.obj.hom.hom d) = c.obj.obj.hom.hom d :=
      fun d => DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (Under.w g1.hom.hom)) d
    replace hp : g0.hom.hom.right.hom (i0 a) * c.obj.obj.hom.hom (X 0 ^ n) =
        c.obj.obj.hom.hom p := by
      rw [← w0, ← w0 p, ← map_mul]
      exact congrArg _ ((congrArg (i0 a * ·) (map_pow _ _ _)).trans hp)
    replace hq : g1.hom.hom.right.hom (i1 a) * c.obj.obj.hom.hom (X 1 ^ m) =
        c.obj.obj.hom.hom q := by
      rw [← w1, ← w1 q, ← map_mul]
      exact congrArg _ ((congrArg (i1 a * ·) (map_pow _ _ _)).trans hq)
    have hpq : (p : MvPolynomial (Fin 2) ℚ) * X 1 ^ m = q * X 0 ^ n := inj (by
      rw [map_mul, map_mul, ← hp, ← hq, e]; ring)
    obtain ⟨p', hp'⟩ := hX.pow_dvd_of_dvd_mul_right n (fun h => by
      obtain ⟨t, ht⟩ := hX.dvd_of_dvd_pow h
      exact one_ne_zero (α := ℚ) (by
        simpa using congrArg (MvPolynomial.eval ![(0 : ℚ), 1]) ht))
      (⟨q, by rw [hpq, mul_comm]⟩ : X 0 ^ n ∣ (p : MvPolynomial (Fin 2) ℚ) * X 1 ^ m)
    refine ⟨p', (hu0.pow n).mul_right_cancel ?_⟩
    exact ((congrArg (_ * ·) (map_pow _ _ _).symm).trans hp).trans
      ((congrArg _ (hp'.trans (mul_comm _ _))).trans ((map_mul _ _ _).trans
        (congrArg (_ * ·) (map_pow _ _ _))))
  obtain ⟨a, b, hab⟩ := I.property
  obtain ⟨p, hp⟩ := key a
  obtain ⟨q, hq⟩ := key b
  have w : ∀ d, g0.hom.hom.right.hom (i0 (I.obj.hom.hom d)) = c.obj.obj.hom.hom d := fun d =>
    DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom
      (Under.w ((hI.to c0.obj).hom ≫ g0.hom.hom))) d
  have h : c.obj.obj.hom.hom (p * X 0 + q * X 1) = c.obj.obj.hom.hom 1 := by
    rw [map_add, map_mul, map_mul, ← hp, ← hq, ← w, ← w, ← map_mul, ← map_mul, ← map_mul,
      ← map_mul, ← map_add, ← map_add, hab, map_one, map_one, map_one]
  exact zero_ne_one (α := ℚ) (by simpa using congrArg MvPolynomial.constantCoeff (inj h))

end DerivedGeometry.AffineIntersectionCoverTests
