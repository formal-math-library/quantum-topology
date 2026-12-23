import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Limits
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.DualNumber
import Mathlib.Analysis.Complex.Basic

/-!
# Regular functions on the punctured plane, and two further schemes

In the spectrum of a domain `R`, if `x` is prime and does not divide `y ≠ 0`, then every regular
function on the open set `D(x) ∪ D(y)` extends to all of `Spec R` in exactly one way.  For
`R = ℂ[x, y]` this open set is the complement of the origin in the affine plane: it is not an
affine scheme, and its regular functions are the polynomials.

The file also holds a scheme that is not quasi-compact, the disjoint union of countably many
copies of `Spec ℤ`, and the fact that the ring of dual numbers over `ℤ` is not reduced.
-/

universe u

open CategoryTheory Opposite TopologicalSpace

namespace AlgebraicGeometry

/-- The image of an element of `R` in the sections over an open `U` of `Spec R` restricts, on a
smaller open `V`, to the image of the same element. -/
theorem res_comp_algebraMap_spec (R : CommRingCat.{u}) {U V : (Spec R).Opens} (h : V ≤ U) :
    ((Spec R).presheaf.map (homOfLE h).op).hom.comp (algebraMap R Γ(Spec R, U)) =
      algebraMap R Γ(Spec R, V) := by
  rw [IsAffineOpen.algebraMap_Spec_obj, IsAffineOpen.algebraMap_Spec_obj, ← CommRingCat.hom_comp,
    Category.assoc, ← Functor.map_comp]
  rfl

/-- In the spectrum of a domain `R`, with `x` prime and not dividing `y ≠ 0`, every regular
function on `D(x) ∪ D(y)` comes from exactly one element of `R`. -/
theorem bijective_algebraMap_basicOpen_sup (R : CommRingCat.{u}) [IsDomain R] {x y : R}
    (hx : Prime x) (hxy : ¬ x ∣ y) (hy : y ≠ 0) :
    Function.Bijective (algebraMap R
      Γ(Spec R, PrimeSpectrum.basicOpen x ⊔ PrimeSpectrum.basicOpen y)) := by
  set Dx : (Spec R).Opens := PrimeSpectrum.basicOpen x
  set Dy : (Spec R).Opens := PrimeSpectrum.basicOpen y
  set W : (Spec R).Opens := PrimeSpectrum.basicOpen (x * y)
  have hWx : W ≤ Dx := PrimeSpectrum.basicOpen_mul_le_left x y
  have hWy : W ≤ Dy := PrimeSpectrum.basicOpen_mul_le_right x y
  have hxU : Dx ≤ Dx ⊔ Dy := le_sup_left
  have hyU : Dy ≤ Dx ⊔ Dy := le_sup_right
  let rx : Γ(Spec R, Dx ⊔ Dy) →+* Γ(Spec R, Dx) := ((Spec R).presheaf.map (homOfLE hxU).op).hom
  let ry : Γ(Spec R, Dx ⊔ Dy) →+* Γ(Spec R, Dy) := ((Spec R).presheaf.map (homOfLE hyU).op).hom
  let rWx : Γ(Spec R, Dx) →+* Γ(Spec R, W) := ((Spec R).presheaf.map (homOfLE hWx).op).hom
  let rWy : Γ(Spec R, Dy) →+* Γ(Spec R, W) := ((Spec R).presheaf.map (homOfLE hWy).op).hom
  have hrx : ∀ a : R, rx (algebraMap R _ a) = algebraMap R _ a := fun a =>
    RingHom.congr_fun (res_comp_algebraMap_spec R hxU) a
  have hry : ∀ a : R, ry (algebraMap R _ a) = algebraMap R _ a := fun a =>
    RingHom.congr_fun (res_comp_algebraMap_spec R hyU) a
  have hrWx : ∀ a : R, rWx (algebraMap R _ a) = algebraMap R _ a := fun a =>
    RingHom.congr_fun (res_comp_algebraMap_spec R hWx) a
  have hrWy : ∀ a : R, rWy (algebraMap R _ a) = algebraMap R _ a := fun a =>
    RingHom.congr_fun (res_comp_algebraMap_spec R hWy) a
  have hrW : ∀ s, rWx (rx s) = rWy (ry s) := by
    intro s
    have : rWx.comp rx = rWy.comp ry := by
      simp only [rWx, rx, rWy, ry, ← CommRingCat.hom_comp, ← Functor.map_comp]
      rfl
    exact RingHom.congr_fun this s
  have hx0 : x ≠ 0 := hx.ne_zero
  have hinjx : Function.Injective (algebraMap R Γ(Spec R, Dx)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors hx0)
  have hinjW : Function.Injective (algebraMap R Γ(Spec R, W)) :=
    IsLocalization.injective _
      (powers_le_nonZeroDivisors_of_noZeroDivisors (mul_ne_zero hx0 hy))
  have hux : IsUnit (algebraMap R Γ(Spec R, Dx) x) := IsLocalization.Away.algebraMap_isUnit x
  have huy : IsUnit (algebraMap R Γ(Spec R, Dy) y) := IsLocalization.Away.algebraMap_isUnit y
  refine ⟨fun a b hab => hinjx ?_, fun s => ?_⟩
  · rw [← hrx a, ← hrx b, hab]
  · -- write the section as `a / x ^ n` on `D(x)` and as `b / y ^ m` on `D(y)`
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj x (rx s)
    obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj y (ry s)
    -- the two fractions agree on `D(xy)`
    have hab : a * y ^ m = b * x ^ n := by
      apply hinjW
      have h1 := congrArg rWx ha
      have h2 := congrArg rWy hb
      rw [map_mul, map_pow, hrWx, hrWx] at h1
      rw [map_mul, map_pow, hrWy, hrWy, ← hrW] at h2
      rw [map_mul, map_mul, map_pow, map_pow, ← h1, ← h2]
      ring
    -- so `x ^ n` divides `a`
    have hxym : ¬ x ∣ y ^ m := fun h => hxy (hx.dvd_of_dvd_pow h)
    obtain ⟨c, rfl⟩ : x ^ n ∣ a := hx.pow_dvd_of_dvd_mul_right n hxym ⟨b, by rw [hab]; ring⟩
    have hb' : b = c * y ^ m := by
      have : x ^ n * (c * y ^ m) = x ^ n * b := by rw [← mul_assoc, hab]; ring
      exact (mul_left_cancel₀ (pow_ne_zero n hx0) this).symm
    refine ⟨c, ?_⟩
    refine (Spec R).sheaf.eq_of_locally_eq₂ (homOfLE hxU) (homOfLE hyU) le_rfl _ _ ?_ ?_
    · change rx _ = rx s
      rw [hrx]
      apply (hux.pow n).mul_right_cancel
      rw [ha, map_mul, map_pow]
      ring
    · change ry _ = ry s
      rw [hry]
      apply (huy.pow m).mul_right_cancel
      rw [hb, hb', map_mul, map_pow]

/-- In the spectrum of a domain `R`, with `x` prime and not dividing `y ≠ 0`, restriction of
regular functions from `Spec R` to `D(x) ∪ D(y)` is an isomorphism of rings. -/
theorem isIso_res_basicOpen_sup (R : CommRingCat.{u}) [IsDomain R] {x y : R}
    (hx : Prime x) (hxy : ¬ x ∣ y) (hy : y ≠ 0) :
    IsIso ((Spec R).presheaf.map (homOfLE (le_top :
      PrimeSpectrum.basicOpen x ⊔ PrimeSpectrum.basicOpen y ≤ (⊤ : (Spec R).Opens))).op) := by
  have h1 : IsIso ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE (le_top :
      PrimeSpectrum.basicOpen x ⊔ PrimeSpectrum.basicOpen y ≤ (⊤ : (Spec R).Opens))).op) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (bijective_algebraMap_basicOpen_sup R hx hxy hy)
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ (Scheme.ΓSpecIso R).inv _ _ h1

/-- The coordinate ring `ℂ[x, y]` of the complex affine plane. -/
noncomputable abbrev planeRing : CommRingCat.{0} :=
  CommRingCat.of (MvPolynomial (Fin 2) ℂ)

/-- The complement of the origin in the complex affine plane `Spec ℂ[x, y]`: the union of the
two open sets on which a coordinate does not vanish. -/
noncomputable def puncturedPlaneOpens : (Spec planeRing).Opens :=
  PrimeSpectrum.basicOpen (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℂ) ⊔
    PrimeSpectrum.basicOpen (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ)

/-- The punctured plane `ℂ² − {0}`, an open subscheme of the complex affine plane. -/
noncomputable def puncturedPlane : Scheme.{0} :=
  puncturedPlaneOpens.toScheme

/-- Every regular function on the punctured plane extends to the plane in exactly one way. -/
theorem isIso_res_puncturedPlane :
    IsIso ((Spec planeRing).presheaf.map (homOfLE (le_top : puncturedPlaneOpens ≤ ⊤)).op) :=
  isIso_res_basicOpen_sup planeRing MvPolynomial.X_prime
    (by rw [MvPolynomial.X_dvd_X]; decide) (MvPolynomial.X_ne_zero _)

/-- The inclusion of the punctured plane in the plane induces an isomorphism on rings of regular
functions. -/
theorem isIso_appTop_ι_puncturedPlane : IsIso puncturedPlaneOpens.ι.appTop := by
  rw [Scheme.Opens.ι_appTop]
  have h : homOfLE (le_top : puncturedPlaneOpens.ι ''ᵁ ⊤ ≤ ⊤) =
      eqToHom puncturedPlaneOpens.ι_image_top ≫ homOfLE (le_top : puncturedPlaneOpens ≤ ⊤) :=
    Subsingleton.elim _ _
  rw [h, op_comp, Functor.map_comp]
  have h2 : IsIso (eqToHom puncturedPlaneOpens.ι_image_top).op := inferInstance
  exact IsIso.comp_isIso' isIso_res_puncturedPlane (Functor.map_isIso _ _)

/-- The origin of the complex affine plane: the kernel of evaluation at `(0, 0)`. -/
noncomputable def planeOrigin : Spec planeRing :=
  ⟨RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℂ)), RingHom.ker_isPrime _⟩

/-- The origin does not lie in the punctured plane. -/
theorem planeOrigin_notMem_puncturedPlaneOpens : planeOrigin ∉ puncturedPlaneOpens := by
  intro h
  rcases h with h | h
  · exact h (by simp [planeOrigin, RingHom.mem_ker])
  · exact h (by simp [planeOrigin, RingHom.mem_ker])

/-- The inclusion of the punctured plane in the plane is not surjective, as it misses the
origin. -/
theorem not_surjective_ι_puncturedPlane : ¬ Function.Surjective puncturedPlaneOpens.ι := by
  intro hsurj
  have hrange := puncturedPlaneOpens.range_ι
  rw [hsurj.range_eq] at hrange
  exact planeOrigin_notMem_puncturedPlaneOpens
    (show planeOrigin ∈ (puncturedPlaneOpens : Set _) from hrange ▸ Set.mem_univ _)

/-- The spectrum of the integers has a point. -/
theorem nonempty_spec_int : Nonempty ↥(Spec (CommRingCat.of ℤ)) :=
  (inferInstance : Nonempty (PrimeSpectrum ℤ))

/-- The disjoint union of countably many copies of `Spec ℤ`. -/
noncomputable def countableCopiesSpecInt : Scheme.{0} :=
  ∐ fun _ : ℕ => Spec (CommRingCat.of ℤ)

/-- The disjoint union of countably many copies of `Spec ℤ` is not quasi-compact. -/
theorem not_compactSpace_countableCopiesSpecInt : ¬ CompactSpace countableCopiesSpecInt := by
  intro h
  have h' : CompactSpace ↥(∐ fun _ : ℕ => Spec (CommRingCat.of ℤ)) := h
  have e := sigmaMk (fun _ : ℕ => Spec (CommRingCat.of ℤ))
  have h1 : CompactSpace (Σ _ : ℕ, Spec (CommRingCat.of ℤ)) := e.symm.compactSpace
  have hc : Continuous (Sigma.fst : (Σ _ : ℕ, Spec (CommRingCat.of ℤ)) → ℕ) :=
    continuous_sigma fun i => continuous_const
  have hs : Function.Surjective (Sigma.fst : (Σ _ : ℕ, Spec (CommRingCat.of ℤ)) → ℕ) :=
    fun n => nonempty_spec_int.elim fun x => ⟨⟨n, x⟩, rfl⟩
  have : CompactSpace ℕ := hs.compactSpace hc
  exact not_compactSpace_iff.mpr inferInstance this

/-- The disjoint union of countably many copies of `Spec ℤ` is not an affine scheme. -/
theorem not_isAffine_countableCopiesSpecInt : ¬ IsAffine countableCopiesSpecInt := fun _ =>
  not_compactSpace_countableCopiesSpecInt inferInstance

/-- The ring `ℤ[ε]` of dual numbers is not reduced: `ε ≠ 0` and `ε ^ 2 = 0`. -/
theorem not_isReduced_dualNumber_int : ¬ _root_.IsReduced (DualNumber ℤ) := by
  intro h
  have h1 : IsNilpotent (DualNumber.eps : DualNumber ℤ) := ⟨2, DualNumber.eps_pow_two⟩
  have h2 := congrArg TrivSqZeroExt.snd (h.eq_zero _ h1)
  simp at h2

end AlgebraicGeometry
