/-
Tests for tropical semifields.
-/
import Canon.Cluster.TropicalSemifield

/-!
# Tests for tropical semifields

* The exponent vectors of finite support, and for finitely many generators the functions into the
  tropical integers, are tropical semifields on their standard generators.
* In a tropical semifield a sum of powers of one generator has the smaller exponent, different
  generators add to `1`, sums are idempotent, and two semifields on one family are isomorphic.
* The inverses of the generators, a proper subfamily and a repeated generator do not give one.
-/

namespace Cluster.TropicalSemifieldSanity

open ClusterAlgebra

/-- The exponent vectors of finite support. -/
theorem free_isTropical (J : Type*) :
    IsTropicalSemifield (P := FreeTropicalSemifield J) FreeTropicalSemifield.generator :=
  ⟨MulEquiv.refl _, fun _ => rfl, fun _ _ => rfl⟩

/-- For finitely many generators, the functions into the tropical integers. -/
theorem pi_isTropical (I : Type*) [DecidableEq I] [Fintype I] :
    IsTropicalSemifield (P := TropicalSemifield I) TropicalSemifield.gen := by
  refine ⟨{ toFun := fun f => Multiplicative.ofAdd
              (Finsupp.equivFunOnFinite.symm fun i => Tropical.untrop (f i))
            invFun := fun a i => Tropical.trop (a.toAdd i)
            left_inv := fun f => funext fun i => by simp
            right_inv := fun a => by ext i; simp
            map_mul' := fun f g => by ext i; simp }, fun j => ?_, fun a b => ?_⟩
  · refine congrArg Multiplicative.ofAdd (Finsupp.ext fun i => ?_)
    change Tropical.untrop ((TropicalSemifield.gen j : TropicalSemifield I) i) = _
    rcases eq_or_ne i j with rfl | h
    · simp [TropicalSemifield.gen]
    · simp [TropicalSemifield.gen, h]
  · refine Finsupp.ext fun i => ?_
    simp

variable {J P : Type*} [CoefficientSemifield P] {gen : J → P}

/-- A sum of two powers of a generator has the smaller exponent. -/
theorem zpow_add_zpow (h : IsTropicalSemifield gen) (j : J) (a b : ℤ) :
    gen j ^ a + gen j ^ b = gen j ^ min a b := by
  obtain ⟨e, he, ha⟩ := h
  refine e.injective (Multiplicative.toAdd.injective ?_)
  rw [ha]
  simp only [map_zpow, he, toAdd_zpow, toAdd_ofAdd]
  ext i
  rcases eq_or_ne i j with rfl | hij
  · simp
  · simp [hij]

/-- A sum is idempotent. -/
theorem add_self (h : IsTropicalSemifield gen) (a : P) : a + a = a := by
  obtain ⟨e, _, ha⟩ := h
  refine e.injective (Multiplicative.toAdd.injective ?_)
  rw [ha, inf_idem]

/-- Two different generators add to `1`. -/
theorem gen_add_gen (h : IsTropicalSemifield gen) {i j : J} (hij : i ≠ j) :
    gen i + gen j = 1 := by
  obtain ⟨e, he, ha⟩ := h
  refine e.injective (Multiplicative.toAdd.injective ?_)
  rw [ha, he, he, map_one]
  ext l
  rcases eq_or_ne l i with rfl | hl
  · simp [hij]
  · rcases eq_or_ne l j with rfl | hl' <;> simp_all

/-- A generator is listed once. -/
theorem gen_injective (h : IsTropicalSemifield gen) : Function.Injective gen := by
  obtain ⟨e, he, _⟩ := h
  intro i j hij
  have h' := congrArg e hij
  rw [he, he] at h'
  exact Finsupp.single_left_injective one_ne_zero (Multiplicative.ofAdd.injective h')

/-- The tropical semifield on a family is unique up to isomorphism. -/
theorem unique {Q : Type*} [CoefficientSemifield Q] {gen' : J → Q} (h : IsTropicalSemifield gen)
    (h' : IsTropicalSemifield gen') :
    ∃ f : P ≃* Q, (∀ j, f (gen j) = gen' j) ∧ ∀ a b, f (a + b) = f a + f b := by
  obtain ⟨e, he, ha⟩ := h
  obtain ⟨e', he', ha'⟩ := h'
  refine ⟨e.trans e'.symm, fun j => by simp [he, ← he'], fun a b => ?_⟩
  refine e'.injective (Multiplicative.toAdd.injective ?_)
  rw [ha']
  simp [ha]

/-- Non-example: with the inverse of the generator the sum takes the larger exponent. -/
theorem inverse_not_isTropical :
    ¬ IsTropicalSemifield (P := FreeTropicalSemifield (Fin 1))
      fun j => (FreeTropicalSemifield.generator j)⁻¹ := by
  intro h
  have h' := zpow_add_zpow h 0 1 0
  rw [zpow_one, zpow_zero, min_eq_right (zero_le_one' ℤ), zpow_zero] at h'
  have h'' := DFunLike.congr_fun (congrArg Multiplicative.toAdd h') (0 : Fin 1)
  change min (-(Finsupp.single (0 : Fin 1) (1 : ℤ)) 0) 0 = _ at h''
  simp at h''

/-- Non-example: one of two generators does not generate. -/
theorem subfamily_not_isTropical :
    ¬ IsTropicalSemifield (P := FreeTropicalSemifield (Fin 2))
      fun _ : Fin 1 => FreeTropicalSemifield.generator 0 := by
  rintro ⟨e, he, -⟩
  set x : FreeTropicalSemifield (Fin 2) := FreeTropicalSemifield.generator 1
  have hx : x = FreeTropicalSemifield.generator 0 ^ (e x).toAdd 0 := by
    refine e.injective (Multiplicative.toAdd.injective (Finsupp.ext fun i => ?_))
    rw [map_zpow, he 0]
    simp [Subsingleton.elim i 0]
  have h1 := DFunLike.congr_fun (congrArg Multiplicative.toAdd hx) (1 : Fin 2)
  simp [x, FreeTropicalSemifield.generator] at h1

/-- Non-example: a repeated generator. -/
theorem repeated_not_isTropical :
    ¬ IsTropicalSemifield (P := FreeTropicalSemifield (Fin 1))
      fun _ : Fin 2 => FreeTropicalSemifield.generator 0 :=
  fun h => Fin.zero_ne_one (gen_injective h rfl)

end Cluster.TropicalSemifieldSanity
