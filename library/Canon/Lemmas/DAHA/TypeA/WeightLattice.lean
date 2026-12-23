/-
The monomials and the powers of π in the algebra of the weight lattice.
-/
import Canon.DAHA.TypeA.Polynomial
import Canon.Lemmas.DAHA.TypeA.Stable.Faithful

/-!
# The weight lattice of `A_n`

The weights are the exponents modulo the multiples of `(1, …, 1)`, and the classes modulo that
line are told apart by the differences `a_(j+1) - a_1`.  The monomials of distinct weights are
independent on the polynomial representation, so the algebra of the weight lattice contains the
group algebra of the weights, and `π` has order exactly `N = n + 1` in it.

## Main results

* `DAHA.TypeA.weightLaurentEquiv`: the quotient is the group algebra of the weights.
* `DAHA.TypeA.toWeight_mon_eq_iff`: `X^a = X^b` exactly for equal weights.
* `DAHA.TypeA.toWeight_normalForm_surjective`: the products `f(X) Y^b T_w` span.
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {u v : Kˣ}

/-- The differences `a_(j+1) - a_1` of an exponent, which determine its weight. -/
def weightCoords (n : ℕ) : Exponent n →+ (Fin n → ℤ) where
  toFun a j := a j.succ - a 0
  map_zero' := funext fun _ => sub_zero _
  map_add' _ _ := funext fun _ => add_sub_add_comm _ _ _ _

/-- The exponent with first entry `0` and the given differences. -/
def weightLift (n : ℕ) : (Fin n → ℤ) →+ Exponent n where
  toFun c := Fin.cons 0 c
  map_zero' := funext fun j => Fin.cases rfl (fun _ => rfl) j
  map_add' _ _ := funext fun j => Fin.cases (zero_add 0).symm (fun _ => rfl) j

/-- Exponents have the same differences exactly when they differ by a multiple of `(1, …, 1)`. -/
theorem weightCoords_eq_iff {a b : Exponent n} :
    weightCoords n a = weightCoords n b ↔ ∃ m : ℤ, b = a + fun _ => m := by
  refine ⟨fun h => ⟨b 0 - a 0, funext fun j => ?_⟩, fun ⟨m, hm⟩ => ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) j
    · simp
    · have := congrFun h i
      simp only [weightCoords, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply] at this ⊢
      linear_combination -this
  · subst hm
    funext i
    simp [weightCoords]

/-- The map to the group algebra of the weights. -/
def weightProject : Laurent K n →ₐ[K] AddMonoidAlgebra K (Fin n → ℤ) :=
  AddMonoidAlgebra.mapDomainAlgHom K K (weightCoords n)

/-- The monomials of the weights are a basis of the Laurent polynomials modulo
`X_1 ⋯ X_N - 1`, which are the group algebra of the weights. -/
def weightLaurentEquiv : WeightLaurent K n ≃ₐ[K] AddMonoidAlgebra K (Fin n → ℤ) :=
  AlgEquiv.ofAlgHom
    (Ideal.Quotient.liftₐ (weightIdeal K n) weightProject fun f hf => by
      obtain ⟨g, rfl⟩ := hf
      have h : weightProject (mon (fun _ => 1) : Laurent K n) = 1 := by
        simp [weightProject, mon, weightCoords, AddMonoidAlgebra.one_def, Pi.zero_def]
      simp [h])
    ((Ideal.Quotient.mkₐ K (weightIdeal K n)).comp
      (AddMonoidAlgebra.mapDomainAlgHom K K (weightLift n)))
    (AddMonoidAlgebra.algHom_ext (fun c => by
      rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      refine (Ideal.Quotient.lift_mk _ _ _).trans ?_
      simp [weightProject, weightCoords, weightLift]) (Subsingleton.elim _ _))
    (Ideal.Quotient.algHom_ext _ (AddMonoidAlgebra.algHom_ext (fun a => by
      have h1 : ∀ m : ℤ, Ideal.Quotient.mkₐ K (weightIdeal K n) (mon fun _ => m) = 1 := by
        intro m
        have hone : Ideal.Quotient.mkₐ K (weightIdeal K n) (mon fun _ => (1 : ℤ)) = 1 := by
          rw [← map_one (Ideal.Quotient.mkₐ K (weightIdeal K n))]
          exact Ideal.Quotient.eq.2 ⟨1, by simp⟩
        induction m using Int.induction_on with
        | zero => rw [← Pi.zero_def, mon_zero, map_one]
        | succ i ih =>
          rw [show (fun _ : Fin (n + 1) => (i : ℤ) + 1) =
            (fun _ => (i : ℤ)) + fun _ => 1 from rfl, ← mon_mul, map_mul, ih, hone, one_mul]
        | pred i ih =>
          rw [← ih, show (fun _ : Fin (n + 1) => -(i : ℤ)) =
            (fun _ => -(i : ℤ) - 1) + fun _ => 1 by funext j; simp [Pi.add_apply],
            ← mon_mul, map_mul, hone, mul_one]
      have hm : weightLift n (weightCoords n a) + (fun _ => a 0) = a :=
        funext fun j => Fin.cases (by simp [weightLift]) (fun i => by
          simp [weightLift, weightCoords]) j
      show Ideal.Quotient.mkₐ K (weightIdeal K n)
          (AddMonoidAlgebra.mapDomainAlgHom K K (weightLift n)
            (weightProject (AddMonoidAlgebra.single a 1))) =
        Ideal.Quotient.mkₐ K (weightIdeal K n) (mon a)
      conv_rhs => rw [← hm, ← mon_mul, map_mul, h1, mul_one]
      simp [weightProject, mon]) (Subsingleton.elim _ _)))

/-- The value of the basis at a monomial. -/
theorem weightLaurentEquiv_mon (a : Exponent n) :
    weightLaurentEquiv (Submodule.Quotient.mk (mon a) : WeightLaurent K n) =
      AddMonoidAlgebra.single (weightCoords n a) 1 := by
  show weightProject (mon a) = _
  simp [weightProject, mon]

/-- The product `X_1 ⋯ X_k` as the value of `f ↦ f(X)`. -/
theorem ofLaurent_indicator {q e : Kˣ} {k : ℕ} (hk : k ≤ n + 1) :
    (scaledOfLaurent (mon fun j : Fin (n + 1) => if (j : ℕ) < k then 1 else 0) : ScaledAlgebra n q e v) =
      ((Words.liftProd tUnit xUnit k : (ScaledAlgebra n q e v)ˣ) : ScaledAlgebra n q e v) := by
  induction k with
  | zero => simp [Words.liftProd, ← Pi.zero_def, mon_zero]
  | succ k ih =>
    have he : (fun j : Fin (n + 1) => if (j : ℕ) < k + 1 then (1 : ℤ) else 0) =
        (fun j : Fin (n + 1) => if (j : ℕ) < k then 1 else 0) + eps ⟨k, by omega⟩ := by
      funext j
      simp only [Pi.add_apply, eps, Pi.single_apply, Fin.ext_iff]
      split_ifs <;> omega
    rw [he, ← mon_mul, map_mul, ih (by omega), ofLaurent_mon_eps, Words.liftProd, Units.val_mul]
    rfl

/-- On the algebra of the weight lattice `X^a = X^b` exactly when `a` and `b` have the same
weight. -/
theorem toWeight_mon_eq_iff {a b : Exponent n} :
    toWeight n u v (scaledOfLaurent (mon a)) = toWeight n u v (scaledOfLaurent (mon b)) ↔
      ∃ m : ℤ, b = a + fun _ => m := by
  constructor
  · intro h
    have h1 : ∀ c : Exponent n, weightPolynomialRep n u v (toWeight n u v (scaledOfLaurent (mon c)))
        (Submodule.Quotient.mk 1) = Submodule.Quotient.mk (mon c) := fun c => by
      rw [show weightPolynomialRep n u v (toWeight n u v (scaledOfLaurent (mon c))) =
        preWeightRep n u v (scaledOfLaurent (mon c)) from RingQuot.liftAlgHom_mkAlgHom_apply K _ _ _]
      show Submodule.Quotient.mk (scaledRep n _ _ v (scaledOfLaurent (mon c)) 1) = _
      rw [polynomialRep_ofLaurent, mul_one]
      rfl
    have h2 := congrArg (fun z => weightLaurentEquiv (weightPolynomialRep n u v z
      (Submodule.Quotient.mk 1 : WeightLaurent K n))) h
    simp only [h1, weightLaurentEquiv_mon] at h2
    exact weightCoords_eq_iff.1 (AddMonoidAlgebra.single_left_injective one_ne_zero h2)
  · rintro ⟨m, rfl⟩
    have h1 : toWeight n u v (scaledOfLaurent (mon fun _ => 1)) = 1 := by
      have hfun : (fun _ : Fin (n + 1) => (1 : ℤ)) =
          fun j : Fin (n + 1) => if (j : ℕ) < n + 1 then (1 : ℤ) else 0 :=
        funext fun j => (if_pos j.2).symm
      rw [hfun, ofLaurent_indicator le_rfl]
      exact congrArg Units.val (toWeight_one n u v).1
    set Φ : Exponent n → WeightAlgebra n u v := fun c => toWeight n u v (scaledOfLaurent (mon c))
    have hmul : ∀ c d, Φ (c + d) = Φ c * Φ d := fun c d => by
      simp only [Φ, ← mon_mul, map_mul]
    have hm : ∀ c : Exponent n, Φ (c + fun _ => m) = Φ c := by
      induction m using Int.induction_on with
      | zero => simp [← Pi.zero_def]
      | succ i ih =>
        intro c
        rw [show (c + fun _ => (i : ℤ) + 1) = (c + fun _ => (i : ℤ)) + fun _ => 1 by
          funext j; simp only [Pi.add_apply]; ring, hmul, ih, show Φ (fun _ => 1) = 1 from h1,
          mul_one]
      | pred i ih =>
        intro c
        rw [← ih c, show (c + fun _ => -(i : ℤ)) = (c + fun _ => -(i : ℤ) - 1) + fun _ => 1 by
          funext j; simp only [Pi.add_apply]; ring, hmul _ fun _ => 1,
          show Φ (fun _ => 1) = 1 from h1, mul_one]
    exact (hm a).symm

/-- The products `f(X) Y^b T_w` span the algebra of the weight lattice. -/
theorem toWeight_normalForm_surjective :
    Function.Surjective fun z => toWeight n u v (normalForm n _ _ v z) :=
  (RingQuot.mkAlgHom_surjective K (WeightRelation n u v)).comp normalForm_surjective

end DAHA.TypeA
