/-
Twisted cochains at roots of unity.
-/
import Canon.Lemmas.CassonGordon.Twisted.Nondegenerate
import Canon.Lemmas.CassonGordon.Twisted.Specialisation
import Canon.Lemmas.Knot.AveragedSignature
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Twisted cochains at roots of unity

At the root of unity `ζ = exp (2πi/N)` the multipliers of a cocycle with values in `ℤ/m × ℤ` are
the values of a character of the finite group `ℤ/m × ℤ/N` on the reduced cocycle, and the twisted
intersection numbers evaluate to those of the values.  Where the twisted homology in degrees zero
and one is torsion, the twisted cohomology of degree one vanishes at all but finitely many points.

## Main definitions

* `Knot.CassonGordon.reduceCocycle N a`, `Knot.CassonGordon.rootCharacter m N`.

## Main results

* `Knot.CassonGordon.exists_evalUnit_root_ne_zero`: generic roots of unity exist.
* `Knot.CassonGordon.exists_forall_twistedDifferential_eq`: generic vanishing in degree one.
* `Knot.CassonGordon.evalUnit_twistedPairing`: evaluation of intersection numbers.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology SingularSimplex
open scoped LaurentPolynomial ComplexConjugate

noncomputable section

namespace Knot.CassonGordon

open IsTwistedIntersectionMatrix (monomial twistedPairing eval_conjugate)

/-- The unit complex number `exp (2πi/N)`. -/
def rootUnit (N : ℕ) [NeZero N] : ℂˣ :=
  Circle.toUnits (ZMod.toCircle (1 : ZMod N))

/-- The power of the root is the standard character. -/
theorem rootUnit_zpow (N : ℕ) [NeZero N] (k : ℤ) :
    ((rootUnit N : ℂˣ) : ℂ) ^ k = ZMod.stdAddChar (k : ZMod N) := by
  rw [← zsmul_one k, AddChar.map_zsmul_eq_zpow]
  rfl

/-- Off any finite set there is a root of unity. -/
theorem exists_evalUnit_root_ne_zero {s : ℂ[T;T⁻¹]} (hs : s ≠ 0) :
    ∃ M : ℕ, evalUnit (rootUnit (M + 1)) s ≠ 0 := by
  by_contra h
  push Not at h
  have hdvd : ∀ M M' : ℕ, rootUnit (M + 1) = rootUnit (M' + 1) → M + 1 ∣ M' + 1 := fun M M' hMM' => by
    have h1 := rootUnit_zpow (M + 1) ((M' + 1 : ℕ) : ℤ)
    rw [hMM', rootUnit_zpow (M' + 1), Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self,
      AddChar.map_zero_eq_one, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := M + 1)),
      ZMod.injective_stdAddChar.eq_iff, eq_comm, ZMod.natCast_eq_zero_iff] at h1
    exact h1
  have hinj : Function.Injective fun M : ℕ => rootUnit (M + 1) := fun M M' hMM' =>
    Nat.succ_injective (Nat.dvd_antisymm (hdvd M M' hMM') (hdvd M' M hMM'.symm))
  exact Set.infinite_range_of_injective hinj
    ((finite_setOf_evalUnit_eq_zero hs).subset (Set.range_subset_iff.2 h))

variable {X : Type} [TopologicalSpace X] {m : ℕ}

/-- The cocycle reduced modulo `N` in the infinite factor. -/
abbrev reduceCocycle (N : ℕ) (a : singularCochain X (ZMod m × ℤ) 1) :
    singularCochain X (ZMod m × ZMod N) 1 :=
  fun e => ((a e).1, ((a e).2 : ZMod N))

/-- The character `(x, k) ↦ exp (2πi x/m) exp (2πi k/N)`. -/
def rootCharacter (m N : ℕ) [NeZero m] [NeZero N] : AddChar (ZMod m × ZMod N) ℂ :=
  ZMod.stdAddChar.compAddMonoidHom (AddMonoidHom.fst _ _) *
    ZMod.stdAddChar.compAddMonoidHom (AddMonoidHom.snd _ _)

/-- At the root of unity the multipliers are the character on the reduced cocycle. -/
theorem evalMultiplier_rootUnit [NeZero m] (N : ℕ) [NeZero N]
    (a : singularCochain X (ZMod m × ℤ) 1) :
    evalMultiplier a (rootUnit N) = charMultiplier (rootCharacter m N) (reduceCocycle N a) := by
  funext e
  show evalUnit (rootUnit N) (monomial (a e)) = _
  rw [monomial_eq, LaurentPolynomial.smul_eq_C_mul, map_mul, evalUnit_C, evalUnit,
    LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val, rootUnit_zpow]
  rfl

/-- The value of an intersection number at a unit complex number is that of the values. -/
theorem evalUnit_twistedPairing_circle (ζ : Circle) (a : singularCochain X (ZMod m × ℤ) 1)
    (z : singularChain X 4) (φ ψ : singularCochain X ℂ[T;T⁻¹] 2) :
    evalUnit (Circle.toUnits ζ) (twistedPairing a z φ ψ) =
      twistedCupValue (evalMultiplier a (Circle.toUnits ζ)) z (evalCochain (Circle.toUnits ζ) φ)
        (evalCochain (Circle.toUnits ζ) ψ) := by
  induction z using Finsupp.induction_linear with
  | zero => simp [twistedPairing, twistedCupValue]
  | add f g hf hg =>
    simp only [twistedPairing, twistedCupValue, map_add] at hf hg ⊢
    rw [hf, hg]
  | single σ j =>
    simp only [twistedPairing, twistedCupValue, Finsupp.linearCombination_single, map_zsmul,
      map_mul]
    rw [show evalUnit (Circle.toUnits ζ) = LaurentPolynomial.eval₂ (RingHom.id ℂ)
        (Circle.toUnits ζ) from rfl, eval_conjugate, map_mul, map_mul]

/-- The value of an intersection number at a root of unity is that of the values. -/
theorem evalUnit_twistedPairing (N : ℕ) [NeZero N] (a : singularCochain X (ZMod m × ℤ) 1)
    (z : singularChain X 4) (φ ψ : singularCochain X ℂ[T;T⁻¹] 2) :
    evalUnit (rootUnit N) (twistedPairing a z φ ψ) =
      twistedCupValue (evalMultiplier a (rootUnit N)) z (evalCochain (rootUnit N) φ)
        (evalCochain (rootUnit N) ψ) :=
  evalUnit_twistedPairing_circle _ a z φ ψ

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [T2Space X] [CompactSpace X]
  [NeZero m] {a : singularCochain X (ZMod m × ℤ) 1}
  (hX : ∀ x : X, ∃ (C : Set F), Convex ℝ C ∧ ∃ Φ : OpenPartialHomeomorph X C, x ∈ Φ.source)
  (ha : a ∈ singularCocyclesB ℤ X (ZMod m × ℤ) 1)
  (htor : ∀ n ≤ 1, ∀ c ∈ LinearMap.ker (twistedBoundary (multiplier a) n),
    ∃ s : ℂ[T;T⁻¹], s ≠ 0 ∧ s • c ∈ LinearMap.range (twistedBoundary (multiplier a) (n + 1)))
include hX ha htor

/-- Torsion twisted homology of degree at most one has a common nonzero multiplier. -/
theorem exists_smul_mem_range_twistedBoundary {n : ℕ} (hn : n ≤ 1) :
    ∃ s : ℂ[T;T⁻¹], s ≠ 0 ∧ ∀ c ∈ LinearMap.ker (twistedBoundary (multiplier a) n),
      s • c ∈ LinearMap.range (twistedBoundary (multiplier a) (n + 1)) := by
  obtain ⟨G, hG, hGk, hle⟩ := exists_fg_twisted_cycles hX ha n
  obtain ⟨s, hs, hsG⟩ := exists_ne_zero_smul_mem hG fun g hg => htor n hn g (hGk hg)
  refine ⟨s, hs, fun c hc => ?_⟩
  obtain ⟨g, hg, y, hy, rfl⟩ := Submodule.mem_sup.1 (hle hc)
  rw [smul_add]
  exact add_mem (hsG g hg) (Submodule.smul_mem _ s hy)

/-- **Generic vanishing of twisted cohomology of degree one.** -/
theorem exists_forall_twistedDifferential_eq :
    ∃ s : ℂ[T;T⁻¹], s ≠ 0 ∧ ∀ ζ : ℂˣ, evalUnit ζ s ≠ 0 → ∀ ν : singularCochain X ℂ 1,
      twistedDifferential (evalMultiplier a ζ) 1 ν = 0 →
      ∃ κ, twistedDifferential (evalMultiplier a ζ) 0 κ = ν := by
  classical
  obtain ⟨s₀, hs₀, h₀⟩ := exists_smul_mem_range_twistedBoundary hX ha htor (Nat.zero_le 1)
  obtain ⟨s₁, hs₁, h₁⟩ := exists_smul_mem_range_twistedBoundary hX ha htor le_rfl
  refine ⟨s₀ * s₁, mul_ne_zero hs₀ hs₁, fun ζ hζ ν hν => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hζ
  let ev : ∀ {k : ℕ}, ((TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌ →₀ ℂ[T;T⁻¹]) →+
      ((TopCat.toSSet.obj (TopCat.of X)) _⦋k⦌ →₀ ℂ) :=
    fun {k} => Finsupp.mapRange.addMonoidHom (evalUnit ζ).toAddMonoidHom
  have hev : ∀ {k : ℕ} (x : ℂ[T;T⁻¹]) c, ev (k := k) (x • c) = evalUnit ζ x • ev c :=
    fun x c => Finsupp.ext fun σ => by simp [ev]
  have hevd : ∀ {k : ℕ} c, ev (twistedBoundary (multiplier a) (k + 1) c) =
      twistedBoundary (evalMultiplier a ζ) (k + 1) (ev c) := fun {k} c => by
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg => rw [map_add, map_add, hf, hg, map_add, map_add]
    | single σ r =>
      rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, hev, hev, map_smul]
      refine congrArg _ ?_
      simp only [twistedBoundary, Finsupp.linearCombination_single, one_smul, map_add, map_sum,
        map_zsmul]
      simp [ev]
  -- `ν` is zero on the cycles twisted at `ζ`
  have hcyc : LinearMap.ker (twistedBoundary (evalMultiplier a ζ) 1) ≤
      LinearMap.ker (Finsupp.linearCombination ℂ ν) := fun c hc => by
    set C : (TopCat.toSSet.obj (TopCat.of X)) _⦋1⦌ →₀ ℂ[T;T⁻¹] :=
      c.mapRange LaurentPolynomial.C (map_zero _)
    have hC : ev C = c := Finsupp.ext fun σ => by simp [ev, C]
    set l : ℂ[T;T⁻¹] := LaurentPolynomial.T 1 - LaurentPolynomial.C (ζ : ℂ)
    have hdiv : ∀ τ, ∃ θ, twistedBoundary (multiplier a) 1 C τ = l * θ := fun τ =>
      exists_eq_mul_of_evalUnit_eq_zero <| by
        have h := DFunLike.congr_fun (hevd (k := 0) C) τ
        rw [hC, LinearMap.mem_ker.1 hc] at h
        simpa [ev] using h
    choose θ hθ using hdiv
    set Θ : (TopCat.toSSet.obj (TopCat.of X)) _⦋0⦌ →₀ ℂ[T;T⁻¹] :=
      Finsupp.onFinset (twistedBoundary (multiplier a) 1 C).support
        (fun τ => if twistedBoundary (multiplier a) 1 C τ = 0 then 0 else θ τ) (fun τ hτ => by
          rw [Finsupp.mem_support_iff]
          intro h
          exact hτ (if_pos h))
    have hΘ : l • Θ = twistedBoundary (multiplier a) 1 C := Finsupp.ext fun τ => by
      simp only [Θ, Finsupp.smul_apply, Finsupp.onFinset_apply, smul_eq_mul]
      split_ifs with h
      · rw [h, mul_zero]
      · exact (hθ τ).symm
    obtain ⟨w, hw⟩ := h₀ Θ (LinearMap.mem_ker.2 rfl)
    obtain ⟨v, hv⟩ := h₁ (s₀ • C - l • w) (by
      rw [LinearMap.mem_ker, map_sub, map_smul, map_smul, hw, smul_comm l, hΘ, sub_self])
    have h := congrArg ev hv
    rw [hevd, hev, map_sub, hev, hev, hC,
      show evalUnit ζ l = 0 by simp [l, evalUnit, LaurentPolynomial.eval₂_T], zero_smul,
      sub_zero] at h
    have h2 := congrArg (Finsupp.linearCombination ℂ ν) h
    rw [← linearCombination_twistedDifferential, hν, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, Finsupp.linearCombination_apply, Finsupp.sum] at h2
    simp only [Pi.zero_apply, smul_zero, Finset.sum_const_zero, zero_eq_mul, mul_eq_zero] at h2
    exact LinearMap.mem_ker.2 (h2.resolve_left fun h3 => h3.elim hζ.2 hζ.1)
  obtain ⟨e, he⟩ := ((LinearMap.ker (twistedBoundary (evalMultiplier a ζ) 1)).liftQ _ hcyc ∘ₗ
    (twistedBoundary (evalMultiplier a ζ) 1).quotKerEquivRange.symm.toLinearMap).exists_extend
  refine ⟨fun σ => e (Finsupp.single σ 1), funext fun τ => ?_⟩
  have hlc : Finsupp.linearCombination ℂ (fun σ => e (Finsupp.single σ (1 : ℂ))) = e :=
    Finsupp.lhom_ext' fun σ => LinearMap.ext_ring (by simp)
  have h := linearCombination_twistedDifferential (evalMultiplier a ζ) 0
    (fun σ => e (Finsupp.single σ 1)) (Finsupp.single τ 1)
  rw [Finsupp.linearCombination_single, one_smul, hlc] at h
  have h2 := LinearMap.congr_fun he
    ⟨_, LinearMap.mem_range_self (twistedBoundary (evalMultiplier a ζ) 1) (Finsupp.single τ 1)⟩
  rw [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearMap.quotKerEquivRange_symm_apply_image, Submodule.mkQ_apply, Submodule.liftQ_apply,
    Finsupp.linearCombination_single, one_smul] at h2
  exact h.trans h2

end Knot.CassonGordon
