import Canon.Lemmas.ComplementaryLemmas.HarishChandra.TrivialAction
import Canon.Lemmas.ComplementaryLemmas.RegularFunctions.Congruence
import Canon.RepresentationTheory.Lie.HarishChandraPair.Restriction
import Mathlib.RingTheory.LaurentSeries

/-!
# The Harish-Chandra pair of the Laurent series and the invertible power series

The Laurent series over an infinite field `k` form a commutative Lie algebra, and the power series
in it are the Lie algebra of the group of invertible power series.  The congruence subgroups have
the Lie algebras `Xⁱ k⟦X⟧`; for them the Laurent series are a Tate Lie algebra that is not
profinite-dimensional.

## Main definitions

* `ComplementaryLemmas.LoopLie`: the Laurent series as a commutative Lie algebra.
* `ComplementaryLemmas.loopPair`: the Harish-Chandra pair.
-/

noncomputable section

open HopfAlgebra LieAlgebra PowerSeries

attribute [local instance 100] LieRing.ofAssociativeRing

namespace ComplementaryLemmas

variable (k : Type*) [Field k]

/-- The Laurent series over `k`, as a commutative Lie algebra over `k`. -/
def LoopLie : Type _ := LaurentSeries k

namespace LoopLie

instance : AddCommGroup (LoopLie k) := inferInstanceAs (AddCommGroup (LaurentSeries k))

instance : Module k (LoopLie k) := inferInstanceAs (Module k (LaurentSeries k))

instance : LieRing (LoopLie k) :=
  { (inferInstance : AddCommGroup (LoopLie k)) with
    bracket := fun _ _ => 0
    add_lie := fun _ _ _ => (add_zero 0).symm
    lie_add := fun _ _ _ => (add_zero 0).symm
    lie_self := fun _ => rfl
    leibniz_lie := fun _ _ _ => (add_zero 0).symm }

instance : LieAlgebra k (LoopLie k) :=
  { (inferInstance : Module k (LoopLie k)) with lie_smul := fun t _ _ => (smul_zero t).symm }

variable {k} in
/-- The bracket is zero. -/
theorem lie_eq_zero (x y : LoopLie k) : ⁅x, y⁆ = 0 := rfl

/-- The coefficient of `Xⁿ`. -/
def coefficient (n : ℤ) : LoopLie k →ₗ[k] k where
  toFun x := HahnSeries.coeff (x : LaurentSeries k) n
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The inclusion of the power series. -/
def ofPowerSeries : k⟦X⟧ →ₗ⁅k⁆ LoopLie k where
  toFun p := HahnSeries.ofPowerSeries ℤ k p
  map_add' := map_add (HahnSeries.ofPowerSeries ℤ k)
  map_smul' c p := by
    change HahnSeries.ofPowerSeries ℤ k (c • p) = (c • HahnSeries.ofPowerSeries ℤ k p :)
    simp
  map_lie' {x y} := by
    rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self, map_zero]
    rfl

theorem ofPowerSeries_injective : Function.Injective (ofPowerSeries k) :=
  HahnSeries.ofPowerSeries_injective

variable {k}

/-- The coefficients of a power series. -/
theorem coefficient_ofPowerSeries (p : k⟦X⟧) (n : ℕ) :
    coefficient k n (ofPowerSeries k p) = coeff n p :=
  HahnSeries.ofPowerSeries_apply_coeff p n

/-- The coefficients of a power series at negative powers are zero. -/
theorem coefficient_ofPowerSeries_of_neg (p : k⟦X⟧) {n : ℤ} (hn : n < 0) :
    coefficient k n (ofPowerSeries k p) = 0 := by
  change HahnSeries.coeff (HahnSeries.ofPowerSeries ℤ k p) n = 0
  rw [HahnSeries.ofPowerSeries_apply]
  refine HahnSeries.embDomain_of_notMem_range ?_
  rintro ⟨m, hm⟩
  simp only [Nat.castOrderEmbedding_apply] at hm
  omega

/-- The Laurent series are complete for the subspaces `Xⁱ k⟦X⟧`. -/
theorem exists_forall_dvd_sub {f : ℕ → LoopLie k}
    (hf : ∀ i j, i ≤ j → ∃ p, X ^ i ∣ p ∧ ofPowerSeries k p = f j - f i) :
    ∃ x, ∀ i, ∃ p, X ^ i ∣ p ∧ ofPowerSeries k p = x - f i := by
  choose p _ hp using fun j => hf 0 j (Nat.zero_le j)
  have hc (i j : ℕ) (hij : i ≤ j) : X ^ i ∣ p j - p i := by
    obtain ⟨q, hq, hqe⟩ := hf i j hij
    have e : q = p j - p i := ofPowerSeries_injective k (by rw [hqe, map_sub, hp, hp]; abel)
    exact e ▸ hq
  refine ⟨f 0 + ofPowerSeries k (PowerSeries.mk fun m => coeff m (p (m + 1))), fun i =>
    ⟨PowerSeries.mk (fun m => coeff m (p (m + 1))) - p i, X_pow_dvd_iff.2 fun m hm => ?_, ?_⟩⟩
  · have := X_pow_dvd_iff.1 (hc (m + 1) i hm) m m.lt_succ_self
    rw [map_sub] at this
    rw [map_sub, coeff_mk]
    linear_combination -this
  · rw [map_sub, hp]
    abel

end LoopLie

open LoopLie

variable [Infinite k]

/-- The Harish-Chandra pair of the Laurent series and the group of invertible power series, whose
Lie algebra consists of the power series. -/
def loopPair : HarishChandraPair k (LoopLie k) k⟦X⟧ˣ :=
  centralPair (RegularFunctions.powerSeriesUnits k)
    (RegularFunctions.powerSeriesUnitsLieEquiv.trans
      (LieEquiv.ofInjective (ofPowerSeries k) (ofPowerSeries_injective k))) fun _ _ _ => rfl

namespace loopPair

variable {k}

/-- The Lie algebra of the group consists of the power series. -/
theorem mem_lieAlgebra {x : LoopLie k} :
    x ∈ (loopPair k).lieAlgebra ↔ ∃ p, ofPowerSeries k p = x :=
  Iff.rfl

/-- The Lie algebra of the `i`-th congruence subgroup is `Xⁱ k⟦X⟧`. -/
theorem mem_lieAlgebra_ofSubgroup {i : ℕ} {x : LoopLie k} :
    x ∈ (HarishChandraPair.ofSubgroup (loopPair k)
      (RegularFunctions.congruenceSubgroup i)).lieAlgebra ↔
      ∃ p, X ^ i ∣ p ∧ ofPowerSeries k p = x := by
  rw [HarishChandraPair.mem_lieAlgebra_ofSubgroup]
  constructor
  · rintro ⟨ξ, rfl, hξ⟩
    exact ⟨_, (RegularFunctions.forall_toForm_eq_zero_iff_dvd i ξ).1 hξ, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨ξ, rfl⟩ := RegularFunctions.powerSeriesUnitsLieEquiv.surjective p
    exact ⟨ξ, rfl, (RegularFunctions.forall_toForm_eq_zero_iff_dvd i ξ).2 hp⟩

/-- The quotients `k⟦X⟧ / Xⁱ k⟦X⟧` are finite-dimensional. -/
theorem finiteDimensional_quotient (i : ℕ) :
    FiniteDimensional k ((loopPair k).lieAlgebra.toSubmodule ⧸
      (HarishChandraPair.ofSubgroup (loopPair k)
        (RegularFunctions.congruenceSubgroup i)).lieAlgebra.toSubmodule.comap
          (loopPair k).lieAlgebra.toSubmodule.subtype) := by
  let f : (loopPair k).lieAlgebra.toSubmodule →ₗ[k] Fin i → k :=
    (LinearMap.pi fun n : Fin i => coefficient k (n : ℕ)) ∘ₗ
      (loopPair k).lieAlgebra.toSubmodule.subtype
  have hf : LinearMap.ker f = (HarishChandraPair.ofSubgroup (loopPair k)
      (RegularFunctions.congruenceSubgroup i)).lieAlgebra.toSubmodule.comap
        (loopPair k).lieAlgebra.toSubmodule.subtype := by
    ext ⟨x, hx⟩
    obtain ⟨p, rfl⟩ := mem_lieAlgebra.1 hx
    rw [Submodule.mem_comap, LieSubalgebra.mem_toSubmodule, Submodule.subtype_apply,
      mem_lieAlgebra_ofSubgroup, LinearMap.mem_ker, funext_iff]
    have h (n : Fin i) : f ⟨ofPowerSeries k p, hx⟩ n = coeff n p :=
      coefficient_ofPowerSeries p n
    simp only [h]
    refine ⟨fun hp => ⟨p, X_pow_dvd_iff.2 fun n hn => hp ⟨n, hn⟩, rfl⟩, fun ⟨q, hq, hqp⟩ n => ?_⟩
    rw [← ofPowerSeries_injective k hqp]
    exact X_pow_dvd_iff.1 hq n n.2
  exact LinearEquiv.finiteDimensional
    ((Submodule.quotEquivOfEq _ _ hf).symm.trans f.quotKerEquivRange).symm

/-- The quotient of the Laurent series by the power series is not finite-dimensional: the classes
of the negative powers of `X` are linearly independent. -/
theorem not_finiteDimensional_quotient :
    ¬ FiniteDimensional k (LoopLie k ⧸ (loopPair k).lieAlgebra.toSubmodule) := by
  intro h
  let s (n : ℕ) : LoopLie k := HahnSeries.single (-(n : ℤ) - 1) (1 : k)
  have hs (m n : ℕ) : coefficient k (-(m : ℤ) - 1) (s n) = if n = m then 1 else 0 := by
    change HahnSeries.coeff (HahnSeries.single (-(n : ℤ) - 1) (1 : k)) (-(m : ℤ) - 1) = _
    rcases eq_or_ne n m with rfl | h
    · rw [HahnSeries.coeff_single_same, if_pos rfl]
    · rw [HahnSeries.coeff_single_of_ne (by omega), if_neg h]
  refine Module.Finite.not_linearIndependent_of_infinite (R := k)
    (fun n => (loopPair k).lieAlgebra.toSubmodule.mkQ (s n)) (linearIndependent_iff'.2 ?_)
  intro t g hg j hj
  simp only [← map_smul, ← map_sum] at hg
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hg
  obtain ⟨p, hp⟩ := mem_lieAlgebra.1 hg
  have h0 := coefficient_ofPowerSeries_of_neg p (n := -(j : ℤ) - 1) (by omega)
  simpa [hp, hs, hj] using h0

end loopPair

end ComplementaryLemmas
