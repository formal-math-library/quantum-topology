import Canon.Models.QuantumSl2.SmallCasimir
import Canon.Bridge.Proofs.HenningsSmall.SmallWeights
import Canon.QuantumGroup.SmallSlTwo.Witnesses.Rep

/-!
# The simple modules of `u_ζ(sl₂)` and the weight idempotents

The simple module `V_n` of `u_ζ(sl₂)`, read on the quotient of `U_q(sl₂)`: the weights, the
traces of the basis elements `F^a π_h E^a` and the scalar by which a central element acts.
-/

noncomputable section

open UqSl2 (toSmall gen Gen SmallU)
open QuantumGroup

namespace HenningsSmall

/-- The trace of an endomorphism of `ι → k` is the sum of its diagonal entries. -/
theorem trace_eq_sum_single {k ι : Type*} [Field k] [Fintype ι] [DecidableEq ι]
    (f : Module.End k (ι → k)) : LinearMap.trace k (ι → k) f = ∑ i, f (Pi.single i 1) i := by
  rw [LinearMap.trace_eq_matrix_trace k (Pi.basisFun k ι), Matrix.trace]
  simp

variable {k : Type*} [Field k]

/-- `[x] (q^(nx) + q^((n-2)x) + ⋯ + q^(-nx)) = [(n+1)x]`. -/
theorem quantumNumber_mul_sum {q : kˣ} {ℓ : ℕ} [NeZero ℓ] (hq : (q : k) ^ ℓ = 1) (n : ℕ)
    (x : ZMod ℓ) :
    quantumNumber q x *
        ∑ r ∈ Finset.range (n + 1), rootExp q (((n : ZMod ℓ) - 2 * (r : ZMod ℓ)) * x) =
      quantumNumber q (((n : ZMod ℓ) + 1) * x) := by
  set f : ℕ → k := fun r => rootExp q (((n : ZMod ℓ) + 1 - 2 * (r : ZMod ℓ)) * x)
  rw [quantumNumber, quantumNumber, div_mul_eq_mul_div, Finset.mul_sum]
  congr 1
  refine (Finset.sum_congr rfl fun r _ => show _ = f r - f (r + 1) from ?_).trans
    ((Finset.sum_range_sub' f (n + 1)).trans ?_)
  · rw [sub_mul, ← rootExp_add hq, ← rootExp_add hq]
    congr 2 <;> push_cast <;> ring
  · simp only [f]
    congr 2 <;> push_cast <;> ring

variable (ζ : kˣ) (ℓ : ℕ) [NeZero ℓ] [Fact (Odd ℓ)] [Fact (IsPrimitiveRoot (ζ : k) ℓ)]

attribute [local instance] QuantumGroup.SmallSlTwo.isSmallRoot

/-- The simple module `V_n`, read on the quotient of `U_q(sl₂)`. -/
def smallSimple (n : ℕ) (hn : n < ℓ) :
    SmallU ζ ℓ →ₐ[k] Module.End k (Fin (n + 1) → k) :=
  (SmallSlTwo.simpleRep ζ ℓ n hn).comp (SmallSlTwo.ofQuotient ζ ℓ)

/-- The weight `n - 2i` of the `i`-th basis vector of `V_n`. -/
theorem smallSimple_K_single (n : ℕ) (hn : n < ℓ) (i : Fin (n + 1)) :
    smallSimple ζ ℓ n hn (toSmall ζ ℓ (gen Gen.K)) (Pi.single i 1) =
      rootExp ζ ((n : ZMod ℓ) - 2 * ((i : ℕ) : ZMod ℓ)) • Pi.single i 1 := by
  rw [smallSimple, AlgHom.comp_apply, SmallSlTwo.ofQuotient_gen]
  show SmallSlTwo.simpleRep ζ ℓ n hn (SmallSlTwo.K ζ ℓ) _ = _
  rw [SmallSlTwo.simpleRep_K_single]
  congr 1
  rw [Units.val_zpow_eq_zpow_val,
    ← UqSl2.TruncU.rootExp_intCast (ℓ := ℓ) (Fact.out : IsPrimitiveRoot (ζ : k) ℓ).pow_eq_one]
  push_cast
  rfl

/-- A weight idempotent is the projection on the basis vectors of that weight. -/
theorem smallSimple_weightIdem_single (n : ℕ) (hn : n < ℓ) (h : ZMod ℓ) (i : Fin (n + 1)) :
    smallSimple ζ ℓ n hn (weightIdem ζ h) (Pi.single i 1) =
      if (n : ZMod ℓ) - 2 * ((i : ℕ) : ZMod ℓ) = h then Pi.single i 1 else 0 := by
  have hζ : IsPrimitiveRoot (ζ : k) ℓ := Fact.out
  have hne : ∀ g : ZMod ℓ, g ≠ (n : ZMod ℓ) - 2 * ((i : ℕ) : ZMod ℓ) →
      smallSimple ζ ℓ n hn (weightIdem ζ g) (Pi.single i 1) = 0 := fun g hg => by
    have e := congrArg (fun T : Module.End k (Fin (n + 1) → k) => T (Pi.single i 1))
      (congrArg (smallSimple ζ ℓ n hn) (weightIdem_mul_K hζ.pow_eq_one g))
    simp only [map_mul, map_smul, Module.End.mul_apply, LinearMap.smul_apply,
      smallSimple_K_single] at e
    rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at e
    refine e.resolve_left (sub_ne_zero.2 fun e' => hg ?_)
    have e2 : rootExp ζ ((n : ZMod ℓ) - 2 * ((i : ℕ) : ZMod ℓ) - g) = 1 := by
      rw [rootExp_sub hζ.pow_eq_one, e', mul_inv_cancel₀ (rootExp_ne_zero _)]
    exact (sub_eq_zero.1 ((rootExp_eq_one_iff hζ).1 e2)).symm
  split_ifs with hh
  · have e := congrArg (fun T : Module.End k (Fin (n + 1) → k) => T (Pi.single i 1))
      (congrArg (smallSimple ζ ℓ n hn) (sum_weightIdem (q := ζ) (ℓ := ℓ) hζ))
    simp only [map_sum, map_one, LinearMap.sum_apply, Module.End.one_apply] at e
    rwa [Fintype.sum_eq_single h (fun g hg => hne g (fun e' => hg (e'.trans hh)))] at e
  · exact hne h (fun e => hh e.symm)

omit [NeZero ℓ] in
/-- The powers of `E` lower the index of a basis vector. -/
theorem exists_smallSimple_E_pow_single (n : ℕ) (hn : n < ℓ) :
    ∀ (a : ℕ) (i : Fin (n + 1)), ∃ c : k, (c ≠ 0 → a ≤ (i : ℕ)) ∧
      smallSimple ζ ℓ n hn (toSmall ζ ℓ (gen Gen.E) ^ a) (Pi.single i 1) =
        c • Pi.single ⟨(i : ℕ) - a, by omega⟩ 1
  | 0, i => ⟨1, fun _ => Nat.zero_le _, by simp⟩
  | a + 1, i => by
    obtain ⟨c, hc, he⟩ := exists_smallSimple_E_pow_single n hn a i
    have hE : smallSimple ζ ℓ n hn (toSmall ζ ℓ (gen Gen.E)) =
        SmallSlTwo.simpleRep ζ ℓ n hn (SmallSlTwo.E ζ ℓ) := by
      rw [smallSimple, AlgHom.comp_apply, SmallSlTwo.ofQuotient_gen]
      rfl
    by_cases hlt : a < (i : ℕ)
    · refine ⟨c * SmallSlTwo.eWeight ζ n ((i : ℕ) - a), fun _ => hlt, ?_⟩
      have e := SmallSlTwo.simpleRep_E_single_succ ζ ℓ n hn ((i : ℕ) - (a + 1)) (by omega)
      have hidx : (⟨(i : ℕ) - (a + 1) + 1, by omega⟩ : Fin (n + 1)) = ⟨(i : ℕ) - a, by omega⟩ :=
        Fin.ext (show (i : ℕ) - (a + 1) + 1 = (i : ℕ) - a by omega)
      rw [hidx] at e
      simp only [show (i : ℕ) - (a + 1) + 1 = (i : ℕ) - a by omega] at e
      rw [pow_succ', map_mul, Module.End.mul_apply, he, map_smul, hE, e, smul_smul]
    · refine ⟨0, fun h => absurd rfl h, ?_⟩
      rw [pow_succ', map_mul, Module.End.mul_apply, he, map_smul, hE, zero_smul]
      have hidx : (⟨(i : ℕ) - a, by omega⟩ : Fin (n + 1)) = ⟨0, by omega⟩ :=
        Fin.ext (show (i : ℕ) - a = 0 by omega)
      rw [hidx, SmallSlTwo.simpleRep_E_single_zero, smul_zero]

/-- The trace of a function of `K` on `V_n`. -/
theorem sum_trace_smallSimple_weightIdem (n : ℕ) (hn : n < ℓ) (f : ZMod ℓ → k) :
    ∑ h, f h * LinearMap.trace k _ (smallSimple ζ ℓ n hn (weightIdem ζ h)) =
      ∑ r ∈ Finset.range (n + 1), f ((n : ZMod ℓ) - 2 * (r : ZMod ℓ)) := by
  simp only [trace_eq_sum_single, smallSimple_weightIdem_single, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single ((n : ZMod ℓ) - 2 * ((i : ℕ) : ZMod ℓ))
    (fun h hh => by simp [Ne.symm hh])]
  simp

/-- The basis elements `F^a π_h E^a` with non-zero trace on `V_n`. -/
theorem trace_smallSimple_weightMon_support (n : ℕ) (hn : n < ℓ) (a : ℕ) (h : ZMod ℓ)
    (hne : LinearMap.trace k _ (smallSimple ζ ℓ n hn (weightMon ζ a h a)) ≠ 0) :
    a ≤ n ∧ ∃ r ≤ n - a, h = (n : ZMod ℓ) - 2 * (r : ZMod ℓ) := by
  rw [trace_eq_sum_single] at hne
  obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨c, hc, he⟩ := exists_smallSimple_E_pow_single ζ ℓ n hn a i
  simp only [weightMon, map_mul, Module.End.mul_apply, he, map_smul,
    smallSimple_weightIdem_single] at hi
  have hc0 : c ≠ 0 := fun e => hi (by simp [e])
  have hw : (n : ZMod ℓ) - 2 * (((i : ℕ) - a : ℕ) : ZMod ℓ) = h := by
    by_contra e
    exact hi (by rw [if_neg e]; simp)
  have hia := hc hc0
  have := i.isLt
  exact ⟨by omega, (i : ℕ) - a, by omega, hw.symm⟩

/-- An element of weight zero that commutes with everything acts on `V_n` by its leading
coefficient at `n`. -/
theorem smallSimple_weightZeroElt (n : ℕ) (hn : n < ℓ) {p : ℕ → ZMod ℓ → k}
    (hc : ∀ x, Commute (weightZeroElt ζ p) x) :
    smallSimple ζ ℓ n hn (weightZeroElt ζ p) = p 0 (n : ZMod ℓ) • 1 := by
  set ρ := smallSimple ζ ℓ n hn
  have h0 : ρ (weightZeroElt ζ p) (Pi.single (0 : Fin (n + 1)) 1) =
      p 0 (n : ZMod ℓ) • Pi.single (0 : Fin (n + 1)) 1 := by
    simp only [weightZeroElt, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    rw [Finset.sum_eq_single 0]
    · rw [Fintype.sum_eq_single (n : ZMod ℓ)]
      · simp [weightMon, ρ, smallSimple_weightIdem_single]
      · intro g hg
        simp [weightMon, ρ, smallSimple_weightIdem_single, Ne.symm hg]
    · intro a _ ha
      obtain ⟨c, hc', he⟩ := exists_smallSimple_E_pow_single ζ ℓ n hn a 0
      have hc0 : c = 0 := by_contra fun e => ha (Nat.le_zero.1 (hc' e))
      refine Finset.sum_eq_zero fun g _ => ?_
      rw [weightMon, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, he, hc0]
      simp
    · intro h; exact absurd (Finset.mem_range.2 (NeZero.pos ℓ)) h
  have hall : ∀ (i : ℕ) (hi : i < n + 1), ρ (weightZeroElt ζ p) (Pi.single ⟨i, hi⟩ 1) =
      p 0 (n : ZMod ℓ) • Pi.single ⟨i, hi⟩ 1 := by
    intro i
    induction i with
    | zero => exact fun _ => h0
    | succ i ih =>
      intro hi
      have hF : ρ (toSmall ζ ℓ (gen Gen.F)) (Pi.single ⟨i, by omega⟩ 1) =
          Pi.single ⟨i + 1, hi⟩ 1 := by
        simp only [ρ, smallSimple, AlgHom.comp_apply, SmallSlTwo.ofQuotient_gen]
        exact SmallSlTwo.simpleRep_F_single ζ ℓ n hn i hi
      rw [← hF, ← Module.End.mul_apply, ← map_mul, (hc _).eq, map_mul, Module.End.mul_apply,
        ih (by omega), map_smul]
  refine LinearMap.pi_ext fun i x => ?_
  rw [show (Pi.single i x : Fin (n + 1) → k) = x • Pi.single i 1 by
    rw [← Pi.single_smul, smul_eq_mul, mul_one], map_smul, map_smul, hall i i.isLt]
  rfl

end HenningsSmall

end
