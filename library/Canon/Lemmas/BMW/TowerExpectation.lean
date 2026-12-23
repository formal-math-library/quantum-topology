import Canon.Lemmas.BMW.BasicConstruction
import Canon.Lemmas.BMW.TowerInjective

/-!
# The conditional expectations of the tower of Birman–Murakami–Wenzl algebras

Over a commutative ring in which the loop value `δ` is invertible there is, for every `n`, a linear
map `ε` from the algebra on `n + 1` strands to the algebra on `n` strands with
`e x e = δ ε(x) e`, where `e` is the last cup–cap generator on `n + 2` strands.  It is linear over
the algebra on `n` strands on both sides and fixes it
(`BMWAlgebraB.exists_conditionalExpectation`), and every Markov family takes the same value at `x`
and at `ε(x)` (`BMWAlgebraB.IsMarkovFamily.apply_conditionalExpectation`).
-/

namespace BMWAlgebraB

section Injective

variable {R : Type*} [CommRing R] (a z : Rˣ)

/-- Multiplying an element of the algebra on `n + 1` strands by the last cup–cap generator of the
algebra on `n + 2` strands is injective: normal words go to normal words. -/
theorem eLast_mul_incl_injective (n : ℕ) :
    Function.Injective fun y : BMWAlgebraB R a z (n + 1) =>
      eLast a z n * incl a z (Nat.le_succ (n + 1)) y := by
  refine injective_of_linearIndependent_basis (normalBasis a z (n + 1))
    (LinearMap.mulLeft R (eLast a z n) ∘ₗ (incl a z (Nat.le_succ (n + 1))).toLinearMap) ?_
  have h := (linearIndependent_normalWord a z (n + 1 + 1)).comp
    (fun v : NormalIndex n => (Sum.inr (Fin.last n, v) : NormalIndex (n + 1)))
    fun u v huv => (Prod.mk.inj (Sum.inr.inj huv)).2
  have hE : eSeq a z (n + 1 + 1) n = eLast a z n := dif_pos (by omega : n < n + 1 + 1 - 1)
  have e : (fun v : NormalIndex n => (LinearMap.mulLeft R (eLast a z n) ∘ₗ
      (incl a z (Nat.le_succ (n + 1))).toLinearMap) (normalBasis a z (n + 1) v)) =
      normalWord (gSeq a z (n + 1 + 1)) (gInvSeq a z (n + 1 + 1)) (eSeq a z (n + 1 + 1)) (n + 1) ∘
        fun v : NormalIndex n => (Sum.inr (Fin.last n, v) : NormalIndex (n + 1)) :=
    funext fun v => by
      have hv := normalWord_inr (gSeq a z (n + 1 + 1)) (gInvSeq a z (n + 1 + 1))
        (eSeq a z (n + 1 + 1)) n (Fin.last n) v
      rw [Fin.val_last, Nat.sub_self, ascProd_zero, one_mul, hE] at hv
      rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
        normalBasis_apply, incl_normalWord]
      exact hv.symm
  exact e ▸ h

/-- The map `y ↦ y e` from the algebra on `n` strands to the algebra on `n + 2` strands, with `e`
the last cup–cap generator, is injective. -/
theorem incl_mul_eLast_injective (n : ℕ) :
    Function.Injective fun y : BMWAlgebraB R a z n =>
      incl a z (Nat.le_succ (n + 1)) (incl a z (Nat.le_succ n) y) * eLast a z n := by
  have h : (fun y : BMWAlgebraB R a z n =>
      incl a z (Nat.le_succ (n + 1)) (incl a z (Nat.le_succ n) y) * eLast a z n) =
      (fun y : BMWAlgebraB R a z (n + 1) => eLast a z n * incl a z (Nat.le_succ (n + 1)) y) ∘
        incl a z (Nat.le_succ n) :=
    funext fun y => (eLast_mul_incl_incl a z n y).symm
  rw [h]
  exact (eLast_mul_incl_injective a z n).comp (incl_succ_injective a z n)

end Injective

variable {R : Type*} [CommRing R] {a z δ : Rˣ} (hδ : (δ : R) = delta a z)
include hδ

/-- **The conditional expectations of the tower.**  If the loop value is a unit `δ`, there is a
linear map `ε` from the algebra on `n + 1` strands to the algebra on `n` strands with
`e x e = δ ε(x) e` for the last cup–cap generator `e` on `n + 2` strands; it is a map of bimodules
over the algebra on `n` strands, and the identity on it. -/
theorem exists_conditionalExpectation (n : ℕ) :
    ∃ ε : BMWAlgebraB R a z (n + 1) →ₗ[R] BMWAlgebraB R a z n,
      (∀ x, eLast a z n * incl a z (Nat.le_succ (n + 1)) x * eLast a z n =
        (δ : R) • (incl a z (Nat.le_add_right n 2) (ε x) * eLast a z n)) ∧
      (∀ u v x, ε (incl a z (Nat.le_succ n) u * x * incl a z (Nat.le_succ n) v) = u * ε x * v) ∧
      ∀ u, ε (incl a z (Nat.le_succ n) u) = u := by
  have hcomm := eLast_mul_incl_incl a z n
  have hinj := incl_mul_eLast_injective a z n
  choose ε hε using exists_eLast_mul_incl_mul_eLast a z n
  have heq : ∀ {x : BMWAlgebraB R a z (n + 1)} {y : BMWAlgebraB R a z n},
      eLast a z n * incl a z (Nat.le_succ (n + 1)) x * eLast a z n =
        incl a z (Nat.le_succ (n + 1)) (incl a z (Nat.le_succ n) y) * eLast a z n → ε x = y :=
    fun h => hinj ((hε _).symm.trans h)
  let E : BMWAlgebraB R a z (n + 1) →ₗ[R] BMWAlgebraB R a z n :=
    { toFun := ε
      map_add' := fun x y => heq (by simp only [map_add, mul_add, add_mul, hε])
      map_smul' := fun c x => heq (by
        simp only [map_smul, mul_smul_comm, smul_mul_assoc, hε, RingHom.id_apply]) }
  refine ⟨((δ⁻¹ : Rˣ) : R) • E, fun x => ?_, fun u v x => ?_, fun u => ?_⟩
  · rw [hε x, LinearMap.smul_apply, map_smul, smul_mul_assoc, smul_smul, Units.mul_inv, one_smul,
      ← incl_incl a z (Nat.le_succ n) (Nat.le_succ (n + 1))]
    rfl
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, mul_smul_comm, smul_mul_assoc]
    congr 1
    refine heq ?_
    have hx := hε x
    calc eLast a z n * incl a z (Nat.le_succ (n + 1))
            (incl a z (Nat.le_succ n) u * x * incl a z (Nat.le_succ n) v) * eLast a z n
        = incl a z (Nat.le_succ (n + 1)) (incl a z (Nat.le_succ n) u) *
            (eLast a z n * incl a z (Nat.le_succ (n + 1)) x * eLast a z n) *
            incl a z (Nat.le_succ (n + 1)) (incl a z (Nat.le_succ n) v) := by
          rw [map_mul, map_mul]
          simp only [mul_assoc]
          rw [← mul_assoc (eLast a z n), hcomm u, ← hcomm v]
          simp only [mul_assoc]
      _ = _ := by
          rw [hx, map_mul, map_mul, map_mul, map_mul]
          simp only [mul_assoc]
          rw [hcomm v]
          rfl
  · have hu : ε (incl a z (Nat.le_succ n) u) = (δ : R) • u := heq (by
      rw [hcomm, mul_assoc, eLast, e_mul_e, ← hδ, map_smul, map_smul, smul_mul_assoc,
        mul_smul_comm])
    change ((δ⁻¹ : Rˣ) : R) • ε (incl a z (Nat.le_succ n) u) = u
    rw [hu, smul_smul, Units.inv_mul, one_smul]

/-- A Markov family takes the same value at `x` and at the conditional expectation of `x`. -/
theorem IsMarkovFamily.apply_conditionalExpectation {M : Type*} [CommRing M] [Algebra R M]
    {τ : ∀ n, BMWAlgebraB R a z n →ₗ[R] M} (hτ : IsMarkovFamily a z τ) {n : ℕ}
    {x : BMWAlgebraB R a z (n + 1)} {y : BMWAlgebraB R a z n}
    (h : eLast a z n * incl a z (Nat.le_succ (n + 1)) x * eLast a z n =
      (δ : R) • (incl a z (Nat.le_add_right n 2) y * eLast a z n)) : τ n y = τ (n + 1) x := by
  have h1 := congrArg (τ (n + 2)) h
  rw [hτ.comm, ← mul_assoc, eLast, e_mul_e, smul_mul_assoc, map_smul, map_smul, hτ.comm,
    hτ.mul_e, hδ, ← incl_incl a z (Nat.le_succ n) (Nat.le_succ (n + 1)), hτ.mul_e, hτ.tower] at h1
  exact h1.symm

end BMWAlgebraB
