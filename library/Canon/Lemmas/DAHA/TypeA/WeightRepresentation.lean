/-
The polynomial representation on the weight lattice is fixed by the operators of the generators.
-/
import Canon.Lemmas.DAHA.TypeA.Stable.Representation

/-!
# The polynomial representation on the weight lattice

Cherednik defines the polynomial representation by the operators of the `X_b`, of the `T_i` and of
`π`.  There is one homomorphism of algebras with these values, and it is
`DAHA.TypeA.weightPolynomialRep`.

## Main results

* `DAHA.TypeA.eq_weightPolynomialRep_iff`
-/

noncomputable section

namespace DAHA.TypeA

variable {K : Type*} [Field K] {n : ℕ} {u v : Kˣ}

/-- The representation on the weight lattice is induced by the one on all Laurent polynomials. -/
private theorem weightPolynomialRep_toWeight (a : ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v)
    (f : Laurent K n) :
    weightPolynomialRep n u v (toWeight n u v a) (Ideal.Quotient.mk (weightIdeal K n) f) =
      Ideal.Quotient.mk (weightIdeal K n) (scaledRep n _ _ v a f) :=
  LinearMap.congr_fun (RingQuot.liftAlgHom_mkAlgHom_apply K _ _ a) _

/-- **The polynomial representation of Cherednik.**  A homomorphism `σ` from the algebra on the
weight lattice to the endomorphisms of the polynomials is the polynomial representation exactly when
`f(X)` acts by multiplication by `f`, the `T_i` act by the Demazure–Lusztig operators, and `π` sends
`X_b` to `q^((ω_n, b))` times the monomial with the rotated exponents. -/
theorem eq_weightPolynomialRep_iff
    {σ : WeightAlgebra n u v →ₐ[K] Module.End K (WeightLaurent K n)} :
    let A := ScaledAlgebra n (u ^ (2 * (n + 1))) (u ^ 2) v
    let mk := Ideal.Quotient.mk (weightIdeal K n)
    σ = weightPolynomialRep n u v ↔
      (∀ f g : Laurent K n, σ (toWeight n u v (scaledOfLaurent f)) (mk g) = mk (f * g)) ∧
      (∀ (i : Fin n) (g : Laurent K n),
        σ (toWeight n u v (tUnit i : Aˣ)) (mk g) = mk (demazureLusztig v i g)) ∧
      ∀ b : Exponent n, σ (toWeight n u v (piUnit : Aˣ)) (mk (mon b)) =
        ((u ^ (2 * (∑ j, b j - (n + 1) * b (Fin.last n))) : Kˣ) : K) • mk (mon (rotate n b)) := by
  intro A mk
  obtain ⟨-, hp, ht⟩ := polynomialRep_units n (u ^ (2 * (n + 1))) (u ^ 2) v
  have hX : ∀ f g : Laurent K n,
      weightPolynomialRep n u v (toWeight n u v (scaledOfLaurent f)) (mk g) = mk (f * g) :=
    fun f g => by rw [weightPolynomialRep_toWeight, polynomialRep_ofLaurent]
  have hT : ∀ (i : Fin n) (g : Laurent K n),
      weightPolynomialRep n u v (toWeight n u v (tUnit i : Aˣ)) (mk g) =
        mk (demazureLusztig v i g) := fun i g => by
    rw [weightPolynomialRep_toWeight]
    exact congrArg mk ((LinearMap.congr_fun (congrArg Units.val (ht i)) g).trans
      (heckeUnit_apply v i.2 g))
  have hπ : ∀ b : Exponent n,
      weightPolynomialRep n u v (toWeight n u v (piUnit : Aˣ)) (mk (mon b)) =
        ((u ^ (2 * (∑ j, b j - (n + 1) * b (Fin.last n))) : Kˣ) : K) • mk (mon (rotate n b)) :=
    fun b => by
    rw [weightPolynomialRep_toWeight]
    refine (congrArg mk ((LinearMap.congr_fun (congrArg Units.val hp) (mon b)).trans
      (shift_mon _ _ b))).trans ?_
    rw [shiftScalar, ← zpow_natCast u 2, ← zpow_natCast u (2 * (n + 1)), ← zpow_mul, ← zpow_mul,
      ← zpow_add]
    push_cast
    rw [show 2 * ∑ j, b j + 2 * ((n : ℤ) + 1) * -b (Fin.last n) =
      2 * (∑ j, b j - ((n : ℤ) + 1) * b (Fin.last n)) by ring]
    rfl
  refine ⟨by rintro rfl; exact ⟨hX, hT, hπ⟩, fun ⟨hX', hT', hπ'⟩ => ?_⟩
  have ext_mon : ∀ F G : Module.End K (WeightLaurent K n),
      (∀ b, F (mk (mon b)) = G (mk (mon b))) → F = G := fun F G h => by
    refine LinearMap.ext fun x => ?_
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp only [map_zero]
    | add f g hf hg => simp only [map_add, hf, hg]
    | single a c =>
      rw [show (AddMonoidAlgebra.single a c : Laurent K n) = c • mon a by
        simp [mon, AddMonoidAlgebra.smul_single]]
      exact (map_smul F c (mk (mon a))).trans ((congrArg (c • ·) (h a)).trans
        (map_smul G c (mk (mon a))).symm)
  have hx : (xUnit : Aˣ).val = scaledOfLaurent (mon (eps 0)) := by
    rw [ofLaurent_mon_eps]
    simp [x, Words.lift_zero]
  refine RingQuot.ringQuot_ext' K _ _ (hom_ext (ext_mon _ _ fun b => ?_) (ext_mon _ _ fun b => ?_)
    fun i hi => ext_mon _ _ fun b => ?_)
  · change σ (toWeight n u v (xUnit : Aˣ).val) _ = weightPolynomialRep n u v (toWeight n u v _) _
    rw [hx, hX', hX]
  · exact (hπ' b).trans (hπ b).symm
  · exact (hT' ⟨i, hi⟩ (mon b)).trans (hT ⟨i, hi⟩ (mon b)).symm

end DAHA.TypeA
