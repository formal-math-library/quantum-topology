/-
Tests for the Euler characteristic theory.
-/
import Canon.AlgebraicTopology.TQFT.Defect.Functor
import Canon.Bordism.Bend
import Canon.Bordism.EulerTheory
import Canon.Lemmas.Bordism.EulerCharExamples
import Canon.Lemmas.SingularHomology.IntToRat

/-!
# Tests for `Canon.Bordism.EulerTheory`

Values of the theory `Z_(κ,ℓ)`: every manifold goes to the complex line and the class of a
bordism `W` from `M` to `N` to the multiplication by the exponential of
`κ * (χ(W) - ℓ * χ(M) - (1 - ℓ) * χ(N))`.  In dimension one, the interval from the point to the
point goes to the identity, the interval with both ends incoming to the multiplication by
`exp (κ * (1 - 2 * ℓ))` and the interval with both ends outgoing to the multiplication by
`exp (κ * (2 * ℓ - 1))`; the same holds for the bent cylinders over any manifold, with the Euler
characteristic of the manifold in the exponent.  In dimension two, the two discs go to the
multiplication by `exp κ` and the sphere to the multiplication by `exp (2 * κ)`.  A closed
bordism `X` goes to the multiplication by `exp (κ * χ(X))`.

Properties: the value on a gluing is the composite of the values; for `κ = 0` every value is the
identity; the values of the theories with parameters `κ` and `-κ` are inverse to each other, so
that every value is an isomorphism, and the values for `κ + κ'` are the composites of the values
for `κ` and for `κ'`; for `ℓ = 1 / 2` the exponent is `κ * (2 * χ(W) - χ(∂W)) / 2`.  The unit
comparison is the identity of the complex line and the tensor comparisons are the
multiplication.

The category of theories: the theories with the same `κ` are isomorphic for all `ℓ`, through the
multiplications by `exp (κ * (ℓ' - ℓ) * χ(M))`; a morphism between two theories of dimension two
forces the values on the sphere to agree, so that there is no morphism from the theory with
`κ = 1` to a theory with `κ = 0`.  The boundary terms matter: the value on the interval is not
the exponential of `κ * χ(W)` alone.
-/

namespace BordismB.EulerTheorySanity

open CategoryTheory MonoidalCategory AlgebraicTopology BordismB.ClosedOrientedManifold
open Functor.LaxMonoidal
open scoped TensorProduct

variable {m : ℕ} {M N P : ClosedOrientedManifold m} (κ ℓ : ℂ)

/-! ### Values -/

/-- The Euler characteristic theory sends every manifold to the complex line. -/
theorem eulerTQFT_obj (M : ClosedOrientedManifold m) :
    (eulerTQFT m κ ℓ).obj M = ModuleCat.of ℂ ℂ :=
  rfl

/-- The Euler characteristic theory on the class of a bordism `W` from `M` to `N`: the
multiplication by the exponential of `κ * (χ(W) - ℓ * χ(M) - (1 - ℓ) * χ(N))`. -/
theorem eulerTQFT_map_mk_apply (W : BordismB M N) (z : ℂ) :
    ((eulerTQFT m κ ℓ).map (Hom.mk W : M ⟶ N)).hom z =
      Complex.exp (κ * (eulerCharacteristic W.carrier - ℓ * eulerCharacteristic M.carrier -
        (1 - ℓ) * eulerCharacteristic N.carrier)) * z :=
  rfl

/-- In dimension one, the interval with both ends incoming, a bordism from two points to the
empty manifold, goes to the multiplication by `exp (κ * (1 - 2 * ℓ))`: the interval has Euler
characteristic `1` and its incoming boundary, two points, Euler characteristic `2`. -/
theorem eulerTQFT_map_bendOut_interval (z : ℂ) :
    ((eulerTQFT 0 κ ℓ).map
      (Hom.mk (bendOut interval) : point.reverse.sum point ⟶ empty 0)).hom z =
      Complex.exp (κ * (1 - 2 * ℓ)) * z := by
  rw [eulerTQFT_map_mk_apply, ClosedOrientedManifold.eulerCharacteristic_sum,
    eulerCharacteristic_empty]
  have h1 : eulerCharacteristic (bendOut interval).carrier = 1 := eulerCharacteristic_interval
  have h2 : eulerCharacteristic point.reverse.carrier = 1 := eulerCharacteristic_point
  rw [h1, h2, eulerCharacteristic_point]
  congr 2
  push_cast
  ring

/-- In dimension one, the interval with both ends outgoing, a bordism from the empty manifold
to two points, goes to the multiplication by `exp (κ * (2 * ℓ - 1))`. -/
theorem eulerTQFT_map_bendIn_interval (z : ℂ) :
    ((eulerTQFT 0 κ ℓ).map
      (Hom.mk (bendIn interval) : empty 0 ⟶ point.sum point.reverse)).hom z =
      Complex.exp (κ * (2 * ℓ - 1)) * z := by
  rw [eulerTQFT_map_mk_apply, ClosedOrientedManifold.eulerCharacteristic_sum,
    eulerCharacteristic_empty]
  have h1 : eulerCharacteristic (bendIn interval).carrier = 1 := eulerCharacteristic_interval
  have h2 : eulerCharacteristic point.reverse.carrier = 1 := eulerCharacteristic_point
  rw [h1, h2, eulerCharacteristic_point]
  congr 2
  push_cast
  ring

/-- In dimension one, the interval from the point to the point goes to the identity. -/
theorem eulerTQFT_map_interval (z : ℂ) :
    ((eulerTQFT 0 κ ℓ).map (Hom.mk interval : point ⟶ point)).hom z = z := by
  have h0 : κ * (((1 : ℤ) : ℂ) - ℓ * ((1 : ℤ) : ℂ) - (1 - ℓ) * ((1 : ℤ) : ℂ)) = 0 := by
    push_cast
    ring
  rw [eulerTQFT_map_mk_apply, eulerCharacteristic_interval, eulerCharacteristic_point, h0,
    Complex.exp_zero, one_mul]

/-- The cylinder over `M` with both ends incoming, a bordism from two copies of `M` to the
empty manifold, goes to the multiplication by `exp (κ * (1 - 2 * ℓ) * χ(M))`. -/
theorem eulerTQFT_map_bendOut_cylinder (M : ClosedOrientedManifold m) (z : ℂ) :
    ((eulerTQFT m κ ℓ).map
      (Hom.mk (bendOut (cylinder M)) : M.reverse.sum M ⟶ empty m)).hom z =
      Complex.exp (κ * (1 - 2 * ℓ) * eulerCharacteristic M.carrier) * z := by
  rw [eulerTQFT_map_mk_apply, ClosedOrientedManifold.eulerCharacteristic_sum,
    eulerCharacteristic_empty]
  have h1 : eulerCharacteristic (bendOut (cylinder M)).carrier = eulerCharacteristic M.carrier :=
    eulerCharacteristic_cylinder M
  have h2 : eulerCharacteristic M.reverse.carrier = eulerCharacteristic M.carrier := rfl
  rw [h1, h2]
  congr 2
  push_cast
  ring

/-- The cylinder over `M` with both ends outgoing, a bordism from the empty manifold to two
copies of `M`, goes to the multiplication by `exp (κ * (2 * ℓ - 1) * χ(M))`. -/
theorem eulerTQFT_map_bendIn_cylinder (M : ClosedOrientedManifold m) (z : ℂ) :
    ((eulerTQFT m κ ℓ).map
      (Hom.mk (bendIn (cylinder M)) : empty m ⟶ M.sum M.reverse)).hom z =
      Complex.exp (κ * (2 * ℓ - 1) * eulerCharacteristic M.carrier) * z := by
  rw [eulerTQFT_map_mk_apply, ClosedOrientedManifold.eulerCharacteristic_sum,
    eulerCharacteristic_empty]
  have h1 : eulerCharacteristic (bendIn (cylinder M)).carrier = eulerCharacteristic M.carrier :=
    eulerCharacteristic_cylinder M
  have h2 : eulerCharacteristic M.reverse.carrier = eulerCharacteristic M.carrier := rfl
  rw [h1, h2]
  congr 2
  push_cast
  ring

/-- In dimension two, the disc from the empty manifold to the circle goes to the multiplication
by `exp κ`: the disc has Euler characteristic `1` and the circle Euler characteristic `0`. -/
theorem eulerTQFT_map_disc (z : ℂ) :
    ((eulerTQFT 1 κ ℓ).map (Hom.mk disc : empty 1 ⟶ circle)).hom z = Complex.exp κ * z := by
  rw [eulerTQFT_map_mk_apply, eulerCharacteristic_disc, eulerCharacteristic_circle,
    eulerCharacteristic_empty]
  congr 2
  push_cast
  ring

/-- In dimension two, the disc from the circle to the empty manifold goes to the multiplication
by `exp κ`. -/
theorem eulerTQFT_map_cap (z : ℂ) :
    ((eulerTQFT 1 κ ℓ).map (Hom.mk cap : circle ⟶ empty 1)).hom z = Complex.exp κ * z := by
  have h1 : eulerCharacteristic cap.carrier = 1 := eulerCharacteristic_disc
  rw [eulerTQFT_map_mk_apply, h1, eulerCharacteristic_circle, eulerCharacteristic_empty]
  congr 2
  push_cast
  ring

/-- In dimension two, the sphere, made of the two discs, goes to the multiplication by
`exp (2 * κ)`: the sphere has Euler characteristic `2`. -/
theorem eulerTQFT_map_sphere (z : ℂ) :
    ((eulerTQFT 1 κ ℓ).map ((Hom.mk disc : empty 1 ⟶ circle) ≫
      (Hom.mk cap : circle ⟶ empty 1))).hom z = Complex.exp (2 * κ) * z := by
  rw [Functor.map_comp]
  change ((eulerTQFT 1 κ ℓ).map (Hom.mk cap : circle ⟶ empty 1)).hom
    (((eulerTQFT 1 κ ℓ).map (Hom.mk disc : empty 1 ⟶ circle)).hom z) = _
  rw [eulerTQFT_map_disc, eulerTQFT_map_cap, ← mul_assoc, ← Complex.exp_add, two_mul]

/-- A closed bordism `X`, from the empty manifold to the empty manifold, goes to the
multiplication by `exp (κ * χ(X))`. -/
theorem eulerTQFT_map_mk_closed (X : BordismB (empty m) (empty m)) (z : ℂ) :
    ((eulerTQFT m κ ℓ).map (Hom.mk X : empty m ⟶ empty m)).hom z =
      Complex.exp (κ * eulerCharacteristic X.carrier) * z := by
  rw [eulerTQFT_map_mk_apply, eulerCharacteristic_empty]
  congr 2
  push_cast
  ring

/-! ### Properties -/

/-- The value on a gluing of `W₁` and `W₂` is the composite of the values on `W₁` and on
`W₂`. -/
theorem eulerTQFT_map_mk_of_isGluing {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂)
    (z : ℂ) :
    ((eulerTQFT m κ ℓ).map (Hom.mk X : M ⟶ P)).hom z =
      ((eulerTQFT m κ ℓ).map (Hom.mk W₂ : N ⟶ P)).hom
        (((eulerTQFT m κ ℓ).map (Hom.mk W₁ : M ⟶ N)).hom z) := by
  have hX : ((Hom.mk W₁ : M ⟶ N) ≫ (Hom.mk W₂ : N ⟶ P) : M ⟶ P) = (Hom.mk X : M ⟶ P) :=
    Hom.mk_comp_mk_eq_of_isGluing h
  rw [← hX, Functor.map_comp]
  rfl

/-- For `κ = 0` every class of bordisms goes to the identity. -/
theorem eulerTQFT_zero_map_apply (f : M ⟶ N) (z : ℂ) : ((eulerTQFT m 0 ℓ).map f).hom z = z := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  refine (eulerTQFT_map_mk_apply 0 ℓ W z).trans ?_
  rw [zero_mul, Complex.exp_zero, one_mul]

/-- The values of the theories with parameters `κ` and `-κ` are inverse to each other. -/
theorem eulerTQFT_neg_map_apply (f : M ⟶ N) (z : ℂ) :
    ((eulerTQFT m (-κ) ℓ).map f).hom (((eulerTQFT m κ ℓ).map f).hom z) = z := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  rw [eulerTQFT_map_mk_apply κ ℓ W z]
  refine (eulerTQFT_map_mk_apply (-κ) ℓ W _).trans ?_
  rw [← mul_assoc, ← Complex.exp_add, neg_mul, neg_add_cancel, Complex.exp_zero, one_mul]

/-- The values of the theory with parameter `κ + κ'` are the composites of the values of the
theories with parameters `κ` and `κ'`. -/
theorem eulerTQFT_add_map_apply (κ' : ℂ) (f : M ⟶ N) (z : ℂ) :
    ((eulerTQFT m (κ + κ') ℓ).map f).hom z =
      ((eulerTQFT m κ ℓ).map f).hom (((eulerTQFT m κ' ℓ).map f).hom z) := by
  obtain ⟨W, rfl⟩ := Hom.exists_rep f
  rw [eulerTQFT_map_mk_apply κ' ℓ W z, eulerTQFT_map_mk_apply (κ + κ') ℓ W z]
  refine Eq.trans ?_ (eulerTQFT_map_mk_apply κ ℓ W _).symm
  rw [← mul_assoc, ← Complex.exp_add, add_mul]

/-- Every value of the Euler characteristic theory on a class of bordisms is an isomorphism. -/
theorem isIso_eulerTQFT_map (f : M ⟶ N) : IsIso ((eulerTQFT m κ ℓ).map f) :=
  ⟨⟨(eulerTQFT m (-κ) ℓ).map f,
    ModuleCat.hom_ext (LinearMap.ext fun z => eulerTQFT_neg_map_apply κ ℓ f z),
    ModuleCat.hom_ext (LinearMap.ext fun z => by
      have h := eulerTQFT_neg_map_apply (-κ) ℓ f z
      rw [neg_neg] at h
      exact h)⟩⟩

/-- The symmetric choice `ℓ = 1 / 2`: the exponent is `κ * (2 * χ(W) - χ(∂W)) / 2`, the
boundary of `W` being the disjoint union of `M` and `N`. -/
theorem eulerTQFT_half_map_mk_apply (W : BordismB M N) (z : ℂ) :
    ((eulerTQFT m κ (1 / 2)).map (Hom.mk W : M ⟶ N)).hom z =
      Complex.exp (κ * (2 * eulerCharacteristic W.carrier -
        (eulerCharacteristic M.carrier + eulerCharacteristic N.carrier)) / 2) * z := by
  rw [eulerTQFT_map_mk_apply]
  congr 2
  ring

/-- The unit comparison of the Euler characteristic theory is the identity of the complex
line. -/
theorem eulerTQFT_ε_apply (z : ℂ) : (ε (eulerTQFT m κ ℓ).toFunctor).hom z = z :=
  rfl

/-- The tensor comparisons of the Euler characteristic theory are the multiplication of the
complex line. -/
theorem eulerTQFT_μ_apply (M N : ClosedOrientedManifold m) (z w : ℂ) :
    (μ (eulerTQFT m κ ℓ).toFunctor M N).hom (z ⊗ₜ[ℂ] w) = z * w :=
  rfl

/-! ### The category of theories -/

/-- The theories with the same `κ` are related by a morphism of theories for all `ℓ` and `ℓ'`:
the multiplications by `exp (κ * (ℓ' - ℓ) * χ(M))` form a monoidal natural transformation. -/
theorem exists_hom_eulerTQFT (ℓ' : ℂ) :
    ∃ f : eulerTQFT m κ ℓ ⟶ eulerTQFT m κ ℓ', ∀ (M : ClosedOrientedManifold m) (z : ℂ),
      (f.hom.hom.app M).hom z = Complex.exp (κ * (ℓ' - ℓ) * eulerCharacteristic M.carrier) * z := by
  let τ : (eulerTQFT m κ ℓ).toFunctor ⟶ (eulerTQFT m κ ℓ').toFunctor :=
    { app := fun M => ModuleCat.ofHom
        (Complex.exp (κ * (ℓ' - ℓ) * eulerCharacteristic M.carrier) • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
      naturality := fun {M N} f => by
        obtain ⟨W, rfl⟩ := Hom.exists_rep f
        refine ModuleCat.hom_ext (LinearMap.ext fun (z : ℂ) => ?_)
        change Complex.exp (κ * (ℓ' - ℓ) * eulerCharacteristic N.carrier) *
            (Complex.exp (κ * (eulerCharacteristic W.carrier - ℓ * eulerCharacteristic M.carrier -
              (1 - ℓ) * eulerCharacteristic N.carrier)) * z) =
          Complex.exp (κ * (eulerCharacteristic W.carrier - ℓ' * eulerCharacteristic M.carrier -
              (1 - ℓ') * eulerCharacteristic N.carrier)) *
            (Complex.exp (κ * (ℓ' - ℓ) * eulerCharacteristic M.carrier) * z)
        rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
        congr 2
        ring }
  have hτ : NatTrans.IsMonoidal τ :=
    { unit := by
        refine ModuleCat.hom_ext (LinearMap.ext fun (z : ℂ) => ?_)
        change Complex.exp (κ * (ℓ' - ℓ) * eulerCharacteristic (empty m).carrier) * z = z
        rw [eulerCharacteristic_empty, Int.cast_zero, mul_zero, Complex.exp_zero, one_mul]
      tensor := fun M N => by
        refine ModuleCat.hom_ext (TensorProduct.ext' fun (z w : ℂ) => ?_)
        change Complex.exp (κ * (ℓ' - ℓ) * eulerCharacteristic (M.sum N).carrier) * (z * w) =
          Complex.exp (κ * (ℓ' - ℓ) * eulerCharacteristic M.carrier) * z *
            (Complex.exp (κ * (ℓ' - ℓ) * eulerCharacteristic N.carrier) * w)
        rw [ClosedOrientedManifold.eulerCharacteristic_sum, Int.cast_add, mul_add, Complex.exp_add]
        ring }
  exact ⟨InducedCategory.homMk ⟨τ, hτ⟩, fun M z => rfl⟩

/-- The theories with the same `κ` are isomorphic for all `ℓ` and `ℓ'`. -/
theorem nonempty_iso_eulerTQFT (ℓ' : ℂ) : Nonempty (eulerTQFT m κ ℓ ≅ eulerTQFT m κ ℓ') := by
  obtain ⟨f, hf⟩ := exists_hom_eulerTQFT (m := m) κ ℓ ℓ'
  obtain ⟨g, hg⟩ := exists_hom_eulerTQFT (m := m) κ ℓ' ℓ
  have key : ∀ (a b : ℂ) (M : ClosedOrientedManifold m) (z : ℂ),
      Complex.exp (κ * (a - b) * eulerCharacteristic M.carrier) *
        (Complex.exp (κ * (b - a) * eulerCharacteristic M.carrier) * z) = z := by
    intro a b M z
    have h0 : κ * (a - b) * (eulerCharacteristic M.carrier : ℂ) +
        κ * (b - a) * eulerCharacteristic M.carrier = 0 := by
      ring
    rw [← mul_assoc, ← Complex.exp_add, h0, Complex.exp_zero, one_mul]
  refine ⟨⟨f, g, ?_, ?_⟩⟩
  · refine InducedCategory.hom_ext (LaxMonoidalFunctor.hom_ext (NatTrans.ext (funext fun M =>
      ModuleCat.hom_ext (LinearMap.ext fun (z : ℂ) => ?_))))
    exact ((hg M _).trans (congrArg
      (fun w : ℂ => Complex.exp (κ * (ℓ - ℓ') * eulerCharacteristic M.carrier) * w) (hf M z))).trans
      (key ℓ ℓ' M z)
  · refine InducedCategory.hom_ext (LaxMonoidalFunctor.hom_ext (NatTrans.ext (funext fun M =>
      ModuleCat.hom_ext (LinearMap.ext fun (z : ℂ) => ?_))))
    exact ((hf M _).trans (congrArg
      (fun w : ℂ => Complex.exp (κ * (ℓ' - ℓ) * eulerCharacteristic M.carrier) * w) (hg M z))).trans
      (key ℓ' ℓ M z)

/-- A morphism between two Euler characteristic theories of dimension two forces their values
on the sphere to agree. -/
theorem exp_two_mul_eq_of_hom {κ' ℓ' : ℂ} (f : eulerTQFT 1 κ ℓ ⟶ eulerTQFT 1 κ' ℓ') :
    Complex.exp (2 * κ) = Complex.exp (2 * κ') := by
  have hunit : ∀ z : ℂ, (f.hom.hom.app (empty 1)).hom z = z := fun z =>
    congrArg (fun φ : 𝟙_ (ModuleCat.{0} ℂ) ⟶ (eulerTQFT 1 κ' ℓ').obj (empty 1) => φ.hom z)
      f.hom.isMonoidal.unit
  have hnat := f.hom.hom.naturality ((Hom.mk disc : empty 1 ⟶ circle) ≫
      (Hom.mk cap : circle ⟶ empty 1))
  have h1 : (f.hom.hom.app (empty 1)).hom (((eulerTQFT 1 κ ℓ).map
      ((Hom.mk disc : empty 1 ⟶ circle) ≫ (Hom.mk cap : circle ⟶ empty 1))).hom (1 : ℂ)) =
    ((eulerTQFT 1 κ' ℓ').map ((Hom.mk disc : empty 1 ⟶ circle) ≫
      (Hom.mk cap : circle ⟶ empty 1))).hom ((f.hom.hom.app (empty 1)).hom (1 : ℂ)) :=
    congrArg (fun φ : (eulerTQFT 1 κ ℓ).obj (empty 1) ⟶
      (eulerTQFT 1 κ' ℓ').obj (empty 1) => φ.hom (1 : ℂ)) hnat
  have h2 := ((hunit _).symm.trans h1).trans (congrArg (fun w : ℂ => ((eulerTQFT 1 κ' ℓ').map
    ((Hom.mk disc : empty 1 ⟶ circle) ≫ (Hom.mk cap : circle ⟶ empty 1))).hom w) (hunit 1))
  have h3 := ((eulerTQFT_map_sphere κ ℓ 1).symm.trans h2).trans (eulerTQFT_map_sphere κ' ℓ' 1)
  rwa [mul_one, mul_one] at h3

/-- There is no morphism from an Euler characteristic theory of dimension two with `κ = 1` to
one with `κ = 0`: the first takes the sphere to `exp 2` and the second to `1`. -/
theorem isEmpty_hom_eulerTQFT_one_zero (ℓ ℓ' : ℂ) :
    IsEmpty (eulerTQFT 1 1 ℓ ⟶ eulerTQFT 1 0 ℓ') := by
  refine ⟨fun f => ?_⟩
  have h := exp_two_mul_eq_of_hom 1 ℓ f
  rw [mul_zero, Complex.exp_zero] at h
  have h3 := congrArg norm h
  rw [Complex.norm_exp, norm_one] at h3
  have h4 := (Real.exp_eq_one_iff _).1 h3
  norm_num at h4

/-- The boundary terms matter: for `κ = 1` the value on the interval from the point to the
point, the identity, is not the multiplication by the exponential of `κ * χ(W)` alone. -/
theorem eulerTQFT_one_map_interval_ne (ℓ : ℂ) :
    ((eulerTQFT 0 1 ℓ).map (Hom.mk interval : point ⟶ point)).hom (1 : ℂ) ≠
      Complex.exp (1 * eulerCharacteristic interval.carrier) * 1 := by
  intro h
  have h' : (1 : ℂ) = Complex.exp (1 * (eulerCharacteristic interval.carrier : ℂ)) * 1 :=
    (eulerTQFT_map_interval 1 ℓ 1).symm.trans h
  rw [eulerCharacteristic_interval, mul_one] at h'
  have h3 := congrArg norm h'
  rw [Complex.norm_exp, norm_one] at h3
  have h4 := (Real.exp_eq_one_iff _).1 h3.symm
  norm_num at h4

/-! ### The Euler characteristic through rational homology -/

/-- The Euler characteristic in an earlier form of the definition, the alternating sum of the dimensions of
the rational singular homology groups, is the Euler characteristic
`AlgebraicTopology.eulerCharacteristic`, the alternating sum of the Betti numbers: the dimension
of `H_k(X; ℚ)` is the rank of `H_k(X; ℤ)`. -/
theorem singularEulerChar_eq (X : Type) [TopologicalSpace X] :
    singularEulerChar X = eulerCharacteristic X := by
  unfold singularEulerChar eulerCharacteristic GradedObject.eulerChar
  refine finsum_congr fun k => ?_
  rw [← finrank_homology_rat_eq_bettiNumber X k, ← (singularHomologyEquivB X k ℚ).finrank_eq]
  simp

end BordismB.EulerTheorySanity
