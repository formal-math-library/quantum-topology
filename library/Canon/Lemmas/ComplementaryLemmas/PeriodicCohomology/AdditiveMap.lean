/-
The action of additive maps of the coefficients on the cohomology ring.
-/
import Canon.Lemmas.SingularCohomology.CoefficientMap

/-!
# Additive maps of the coefficients on the cohomology ring

An additive map `f : R → R` acts on singular cochains with values in `R`, and so on the cohomology
ring of a space.  The action commutes with products with integral classes.

## Main definitions and results

* `ComplementaryLemmas.PeriodicCohomology.additiveMap`: the action.
* `ComplementaryLemmas.PeriodicCohomology.additiveMap_mul_coefficientMap`,
  `ComplementaryLemmas.PeriodicCohomology.additiveMap_smul_coefficientMap`: products with integral
  classes.
-/

universe u

open DirectSum AlgebraicTopology

noncomputable section

namespace ComplementaryLemmas.PeriodicCohomology

variable {R : Type} [CommRing R] (f : R →+ R) {X : Type u} [TopologicalSpace X]

/-- The coboundary commutes with an additive map of the values. -/
theorem singularCoboundary_comp (n : ℕ) (φ : singularCochain X R n) :
    singularCoboundary R X R n (fun s => f (φ s)) =
      fun s => f (singularCoboundary R X R n φ s) := by
  funext s
  simp only [singularCoboundary, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_zsmul]

/-- The action on cocycles. -/
def additiveCocycleMap (n : ℕ) : singularCocyclesB R X R n →+ singularCocyclesB R X R n where
  toFun φ := ⟨fun s => f (φ.1 s), LinearMap.mem_ker.2 (by
    rw [singularCoboundary_comp, LinearMap.mem_ker.1 φ.2]
    exact funext fun _ => map_zero f)⟩
  map_zero' := Subtype.ext (funext fun _ => map_zero f)
  map_add' φ ψ := Subtype.ext (funext fun s => map_add f (φ.1 s) (ψ.1 s))

/-- The action on cohomology classes of one degree. -/
def additiveClassMap (n : ℕ) : singularCohomologyB R X R n →+ singularCohomologyB R X R n :=
  QuotientAddGroup.map _ _ (additiveCocycleMap f n) fun φ hφ => by
    match n with
    | 0 =>
      have h : φ.1 = 0 := hφ
      exact (Submodule.mem_bot R).2 (funext fun s =>
        (congrArg f (congrFun h s)).trans (map_zero f))
    | m + 1 =>
      obtain ⟨ψ, hψ⟩ := LinearMap.mem_range.1 hφ
      refine LinearMap.mem_range.2 ⟨fun s => f (ψ s), ?_⟩
      rw [singularCoboundary_comp, hψ]
      rfl

/-- An idempotent map acts by an idempotent map. -/
theorem additiveClassMap_idem (h : ∀ s, f (f s) = f s) (n : ℕ) (a : singularCohomologyB R X R n) :
    additiveClassMap f n (additiveClassMap f n a) = additiveClassMap f n a := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun s => h (φ.1 s)))

/-- The action on a multiple of a class. -/
theorem additiveClassMap_smul_of {f g : R →+ R} {r : R} (h : ∀ s, f (r * s) = r * g s) (n : ℕ)
    (a : singularCohomologyB R X R n) :
    additiveClassMap f n (r • a) = r • additiveClassMap g n a := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun s => h (φ.1 s)))

/-- The action commutes with the product with an integral class. -/
theorem additiveClassMap_cup {k l : ℕ} (a : singularCohomologyB R X R k)
    (b : singularCohomologyB ℤ X ℤ l) :
    additiveClassMap f (k + l) (cupProductB (LinearMap.mul R R) a
        (coefficientClassMap (Int.castRingHom R) l b)) =
      cupProductB (LinearMap.mul R R) (additiveClassMap f k a)
        (coefficientClassMap (Int.castRingHom R) l b) := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  refine congrArg Submodule.Quotient.mk (Subtype.ext (funext fun s => ?_))
  change f (_ * ((_ : ℤ) : R)) = f _ * ((_ : ℤ) : R)
  rw [← zsmul_eq_mul', ← zsmul_eq_mul', map_zsmul]

/-- The action on the cohomology ring. -/
def additiveMap :
    (⨁ n, singularCohomologyB R X R n) →+ ⨁ n, singularCohomologyB R X R n :=
  DirectSum.map (additiveClassMap f)

/-- The action on a homogeneous class. -/
theorem additiveMap_of (n : ℕ) (a : singularCohomologyB R X R n) :
    additiveMap f (DirectSum.of (fun k => singularCohomologyB R X R k) n a) =
      DirectSum.of (fun k => singularCohomologyB R X R k) n (additiveClassMap f n a) :=
  DirectSum.map_of _ _ _

/-- The action commutes with the product with an integral element. -/
theorem additiveMap_mul_coefficientMap (y : ⨁ n, singularCohomologyB R X R n)
    (z : ⨁ n, singularCohomologyB ℤ X ℤ n) :
    additiveMap f (y * coefficientMap (Int.castRingHom R) z) =
      additiveMap f y * coefficientMap (Int.castRingHom R) z := by
  induction y using DirectSum.induction_on with
  | zero => simp only [zero_mul, map_zero]
  | add y y' h h' => simp only [add_mul, map_add, h, h']
  | of k a =>
    induction z using DirectSum.induction_on with
    | zero => simp only [mul_zero, map_zero]
    | add z z' h h' => simp only [mul_add, map_add, h, h']
    | of l b =>
      rw [coefficientMap_of, DirectSum.of_mul_of, additiveMap_of, additiveMap_of,
        DirectSum.of_mul_of]
      exact congrArg _ (additiveClassMap_cup f a b)

/-- The action on a multiple of an integral element. -/
theorem additiveMap_smul_coefficientMap (r : R) (z : ⨁ n, singularCohomologyB ℤ X ℤ n) :
    additiveMap f (r • coefficientMap (Int.castRingHom R) z) =
      f r • coefficientMap (Int.castRingHom R) z := by
  have h : additiveMap f (r • (1 : ⨁ n, singularCohomologyB R X R n)) = f r • 1 := by
    have e (s : R) : s • (1 : ⨁ n, singularCohomologyB R X R n) =
        DirectSum.of (fun k => singularCohomologyB R X R k) 0
          (s • (GradedMonoid.GOne.one : singularCohomologyB R X R 0)) :=
      (DirectSum.of_smul R 0 s _).symm
    rw [e, e, additiveMap_of]
    exact congrArg _ (congrArg Submodule.Quotient.mk (Subtype.ext (funext fun _ =>
      (congrArg f (mul_one r)).trans (mul_one (f r)).symm)))
  rw [← one_mul (coefficientMap (Int.castRingHom R) z), ← smul_mul_assoc,
    additiveMap_mul_coefficientMap, h, smul_mul_assoc]

/-- The action on a multiple of an integral class. -/
theorem additiveClassMap_smul (n : ℕ) (r : R) (c : singularCohomologyB ℤ X ℤ n) :
    additiveClassMap f n (r • coefficientClassMap (Int.castRingHom R) n c) =
      f r • coefficientClassMap (Int.castRingHom R) n c := by
  apply DirectSum.of_injective (β := fun n => singularCohomologyB R X R n) n
  have h := additiveMap_smul_coefficientMap f r
    (DirectSum.of (fun n => singularCohomologyB ℤ X ℤ n) n c)
  have e (s : R) := DirectSum.of_smul R (M := fun n => singularCohomologyB R X R n) n s
    (coefficientClassMap (Int.castRingHom R) n c)
  rwa [coefficientMap_of, ← e, ← e, additiveMap_of] at h

end ComplementaryLemmas.PeriodicCohomology
