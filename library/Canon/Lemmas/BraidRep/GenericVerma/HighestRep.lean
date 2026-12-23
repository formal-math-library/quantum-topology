import Canon.Lemmas.BraidRep.GenericVerma.WeightTwo
import Canon.Lemmas.LawrenceKrammer.HomologicalEquiv
import Canon.Lemmas.LawrenceKrammer.QuantumParameters
import Canon.Lemmas.YangBaxter.GenericVermaPower
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Flat.Basic

/-!
# The braid group on the highest weight vectors and its Krammer vector

The braid group acts on the highest weight space `W_{n,2}` by restriction
(`QuantumGroup.GenericVerma.exists_highestRep`) and the extension of scalars of `W_{n,2}` to a
field contains a non-zero Krammer vector with parameters `s⁻²` and `-q²`
(`QuantumGroup.GenericVerma.exists_krammerVector_baseChange`).
-/

open scoped TensorProduct

namespace QuantumGroup

namespace GenericVerma

noncomputable section

variable {k : Type*} [Field k] {q s : kˣ}

/-- The tensor powers of `V` as additive groups, over the monoid structure of Mathlib. -/
local instance highestRepAddCommGroup {ι : Type} : AddCommGroup (⨂[k] _ : ι, (ℕ →₀ k)) :=
  Module.addCommMonoidToAddCommGroup k

/-- The braid group acts on the highest weight vectors two steps below the top by restriction of
the braidings of neighbouring factors. -/
theorem exists_highestRep (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    (hs : ∀ j : ℕ, lowerCoeff q s j ≠ 0) {n : ℕ}
    (hW : FiniteDimensional k (highestBaseChange q s n 2)) :
    ∃ ρW : Braid.BraidGroup n →* (Module.End k (highestBaseChange q s n 2))ˣ,
      ∀ (i : Fin (n - 1)) (w : highestBaseChange q s n 2),
        ((ρW (Braid.BraidGroup.σ i)).val w : ⨂[k]^n (ℕ →₀ k)) =
          TensorPower.adjacentOperator k (ℕ →₀ k) n i (braiding q s) w := by
  obtain ⟨ρ, hρ, -⟩ := exists_braidGroup hq hs n
  let T : Fin (n - 1) → Module.End k (highestBaseChange q s n 2) := fun i =>
    (TensorPower.adjacentOperator k (ℕ →₀ k) n i (braiding q s)).restrict
      fun _ hx => adjacentOperator_mem_highest hq hs i hx
  have hT : ∀ i w, ((T i w : highestBaseChange q s n 2) : ⨂[k]^n (ℕ →₀ k)) =
      (ρ (Braid.BraidGroup.σ i)).val w := fun i w => by rw [hρ]; rfl
  have hu : ∀ i, IsUnit (T i) := fun i => by
    rw [Module.End.isUnit_iff]
    have hinj : Function.Injective (T i) := by
      intro x y h
      have h' := congrArg (fun w : highestBaseChange q s n 2 => (w : ⨂[k]^n (ℕ →₀ k))) h
      simp only [hT] at h'
      exact Subtype.ext (((Module.End.isUnit_iff _).1 (ρ (Braid.BraidGroup.σ i)).isUnit).1 h')
    exact ⟨hinj, (T i).injective_iff_surjective.1 hinj⟩
  refine ⟨Braid.BraidGroup.lift (fun i => (hu i).unit) (fun i j h => ?_) (fun i j h => ?_),
    fun i w => ?_⟩
  · refine Units.ext (LinearMap.ext fun w => Subtype.ext ?_)
    simp only [Units.val_mul, IsUnit.unit_spec, Module.End.mul_apply, hT]
    simp only [← Module.End.mul_apply, ← Units.val_mul, ← map_mul, Braid.BraidGroup.σ_comm h]
  · refine Units.ext (LinearMap.ext fun w => Subtype.ext ?_)
    simp only [Units.val_mul, IsUnit.unit_spec, Module.End.mul_apply, hT]
    simp only [← Module.End.mul_apply, ← Units.val_mul, ← map_mul, ← mul_assoc,
      Braid.BraidGroup.σ_braid h]
  · simp only [Braid.BraidGroup.lift_σ, IsUnit.unit_spec]
    rfl

/-- **The Krammer vector over a larger field.** The extension of scalars of the highest weight
space contains a non-zero Krammer vector for the braidings, with parameters `s⁻²` and `-q²`. -/
theorem exists_krammerVector_baseChange (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)
    (hs : ∀ j : ℕ, lowerCoeff q s j ≠ 0)
    (h2 : LawrenceKrammer.raiseTwoCoeff q s ≠ (0 : k)) {n : ℕ} (hn : 2 ≤ n)
    (ρW : Braid.BraidGroup n →* (Module.End k (highestBaseChange q s n 2))ˣ)
    (hρW : ∀ (i : Fin (n - 1)) (w : highestBaseChange q s n 2),
      ((ρW (Braid.BraidGroup.σ i)).val w : ⨂[k]^n (ℕ →₀ k)) =
        TensorPower.adjacentOperator k (ℕ →₀ k) n i (braiding q s) w)
    (F : Type*) [Field F] [Algebra k F] :
    ∃ y : F ⊗[k] highestBaseChange q s n 2, y ≠ 0 ∧
      LawrenceKrammer.KrammerVector (A := Module.End F (F ⊗[k] highestBaseChange q s n 2))
        (algebraMap k F (((s⁻¹ : kˣ) : k) ^ 2))
        (algebraMap k F (-(q : k) ^ 2))
        (fun i => Units.map (Module.End.baseChangeHom k F (highestBaseChange q s n 2)).toMonoidHom
          (ρW (Braid.BraidGroup.σNat n i))) y n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨γ, hγ₀, hγ, hB⟩ := braiding_vermaBasis hs hq
  obtain ⟨ρ, hρ, -⟩ := exists_braidGroup hq hs (m + 2)
  have hK := LawrenceKrammer.WeightTwoFrame.krammerVector_highest
    (YangBaxter.weightTwoFrame_genericVerma hγ₀ (vermaBasis hs) (braiding q s)
      hB hq hγ (m + 2) ρ hρ)
  have hy0 := highestVector_ne_zero h2 hs m
  let y : highestBaseChange q s (m + 2) 2 := ⟨_, highestVector_mem_highest hq hs m⟩
  refine ⟨(1 : F) ⊗ₜ[k] y, fun h => hy0 ?_, ?_⟩
  · rw [← map_zero (TensorProduct.mk k F (highestBaseChange q s (m + 2) 2) 1)] at h
    have hinj : Function.Injective (TensorProduct.mk k F (highestBaseChange q s (m + 2) 2) 1) :=
      Module.Flat.tensorProduct_mk_injective k (highestBaseChange q s (m + 2) 2) F
    exact congrArg Subtype.val (hinj h)
  have hS : ∀ i, i + 1 < m + 2 → ∀ w : highestBaseChange q s (m + 2) 2,
      ((ρW (Braid.BraidGroup.σNat (m + 2) i)).val w : ⨂[k]^(m + 2) (ℕ →₀ k)) =
        ρ (Braid.BraidGroup.σNat (m + 2) i) • (w : ⨂[k]^(m + 2) (ℕ →₀ k)) := fun i hi w => by
    rw [Braid.BraidGroup.σNat_of_lt (by omega), hρW, Units.smul_def, hρ]
    rfl
  have hbc : ∀ (i : ℕ) (w : highestBaseChange q s (m + 2) 2),
      Units.map (Module.End.baseChangeHom k F (highestBaseChange q s (m + 2) 2)).toMonoidHom
          (ρW (Braid.BraidGroup.σNat (m + 2) i)) • ((1 : F) ⊗ₜ[k] w) =
        (1 : F) ⊗ₜ[k] ((ρW (Braid.BraidGroup.σNat (m + 2) i)).val w) := fun i w => rfl
  have hsm : ∀ (c : k) (w : highestBaseChange q s (m + 2) 2),
      (1 : F) ⊗ₜ[k] (c • w) = algebraMap k F c • ((1 : F) ⊗ₜ[k] w) := fun c w => by
    rw [TensorProduct.tmul_smul, algebraMap_smul]
  refine ⟨?_, fun h1 => ?_, fun i hi hiK => ?_, fun h1 => ?_, fun h1 => ?_⟩
  · exact ⟨fun i j hij hj => by
      simp only [← map_mul, (Braid.BraidGroup.σNat_rel (m + 2)).comm i j hij hj], fun i hi => by
      simp only [← map_mul, (Braid.BraidGroup.σNat_rel (m + 2)).braid i hi]⟩
  · have e : (ρW (Braid.BraidGroup.σNat (m + 2) 0)).val y =
        (-(-(q : k) ^ 2 * (((s⁻¹ : kˣ) : k) ^ 2) ^ 2)) • y :=
      Subtype.ext (by rw [hS 0 h1, Submodule.coe_smul]; exact hK.eigen h1)
    rw [hbc, e, hsm, map_neg, map_mul, map_pow]
  · have e : (ρW (Braid.BraidGroup.σNat (m + 2) i)).val y = y :=
      Subtype.ext (by rw [hS i hiK]; exact hK.fix i hi hiK)
    rw [hbc, e]
  · have e : (ρW (Braid.BraidGroup.σNat (m + 2) 0)).val
          ((ρW (Braid.BraidGroup.σNat (m + 2) 0)).val
            ((ρW (Braid.BraidGroup.σNat (m + 2) 1)).val y)) =
        (((s⁻¹ : kˣ) : k) ^ 2) • (ρW (Braid.BraidGroup.σNat (m + 2) 1)).val y +
          ((((s⁻¹ : kˣ) : k) ^ 2) ^ 2 - ((s⁻¹ : kˣ) : k) ^ 2) • y +
          (1 - ((s⁻¹ : kˣ) : k) ^ 2) • (ρW (Braid.BraidGroup.σNat (m + 2) 0)).val
            ((ρW (Braid.BraidGroup.σNat (m + 2) 1)).val y) := Subtype.ext (by
      simp only [hS 0 (by omega), hS 1 (by omega), Submodule.coe_add, Submodule.coe_smul]
      exact hK.two h1)
    simp only [hbc]
    rw [e]
    simp only [TensorProduct.tmul_add, hsm, map_sub, map_pow, map_one]
  · have e : (ρW (Braid.BraidGroup.σNat (m + 2) 1)).val
          ((ρW (Braid.BraidGroup.σNat (m + 2) 1)).val y) =
        (((s⁻¹ : kˣ) : k) ^ 2) • y +
          (1 - ((s⁻¹ : kˣ) : k) ^ 2) • (ρW (Braid.BraidGroup.σNat (m + 2) 1)).val y -
          (((((s⁻¹ : kˣ) : k) ^ 2) ^ 2 - ((s⁻¹ : kˣ) : k) ^ 2) * -(q : k) ^ 2) •
            (ρW (Braid.BraidGroup.σNat (m + 2) 0)).val
              ((ρW (Braid.BraidGroup.σNat (m + 2) 1)).val y) := Subtype.ext (by
      simp only [hS 0 (by omega), hS 1 (by omega), Submodule.coe_add, Submodule.coe_sub,
        Submodule.coe_smul]
      exact hK.four h1)
    simp only [hbc]
    rw [e]
    simp only [TensorProduct.tmul_add, TensorProduct.tmul_sub, hsm, map_sub, map_mul, map_pow,
      map_one]

end

end GenericVerma

end QuantumGroup

namespace LawrenceKrammer

/-- The images of the two variables under an injective evaluation of Laurent polynomials are
algebraically independent over `ℚ`. -/
theorem algebraicIndependent_of_laurentEval {K : Type*} [Field K] [CharZero K] {a b : Kˣ}
    {x y : K} (hx : x = a) (hy : y = b) (h : Function.Injective (laurentEval a b)) :
    AlgebraicIndependent ℚ ![x, y] := by
  subst hx hy
  have hZ : Function.Injective
      (MvPolynomial.eval₂Hom (Int.castRingHom K) ![(a : K), (b : K)]) := by
    have e : MvPolynomial.eval₂Hom (Int.castRingHom K) ![(a : K), (b : K)] =
        (laurentEval a b).comp (MvPolynomial.eval₂Hom (Int.castRingHom _)
          ![MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (1, 0)),
            MonoidAlgebra.of ℤ (Multiplicative (ℤ × ℤ)) (Multiplicative.ofAdd (0, 1))]) := by
      apply MvPolynomial.ringHom_ext
      · intro r
        simp
      · intro i
        fin_cases i <;> simp [laurentEval_single, MonoidAlgebra.of_apply]
    rw [e]
    exact h.comp eval₂Hom_of_injective
  rw [algebraicIndependent_iff]
  intro p hp
  have hclear : ∀ p : MvPolynomial (Fin 2) ℚ, ∃ (N : ℤ) (p' : MvPolynomial (Fin 2) ℤ),
      N ≠ 0 ∧ MvPolynomial.C (N : ℚ) * p = MvPolynomial.map (Int.castRingHom ℚ) p' := by
    intro p
    induction p using MvPolynomial.induction_on' with
    | monomial u c =>
      refine ⟨c.den, MvPolynomial.monomial u c.num, by exact_mod_cast c.den_ne_zero, ?_⟩
      rw [MvPolynomial.C_mul_monomial, MvPolynomial.map_monomial]
      congr 1
      simp
    | add p p' hp hp' =>
      obtain ⟨N, P, hN, hP⟩ := hp
      obtain ⟨N', P', hN', hP'⟩ := hp'
      refine ⟨N * N', MvPolynomial.C N' * P + MvPolynomial.C N * P', mul_ne_zero hN hN', ?_⟩
      rw [map_add, map_mul, map_mul, ← hP, ← hP']
      simp only [eq_intCast, map_intCast, Int.cast_mul, map_mul]
      ring
  obtain ⟨N, P, hN, hP⟩ := hclear p
  have hP0 : P = 0 := by
    refine hZ ?_
    rw [map_zero]
    have h' := congrArg (MvPolynomial.aeval ![(a : K), (b : K)]) hP
    rw [map_mul, hp, mul_zero, MvPolynomial.aeval_def, MvPolynomial.eval₂_map] at h'
    rw [h', MvPolynomial.coe_eval₂Hom]
    congr 1
    exact Subsingleton.elim _ _
  rw [hP0, map_zero, mul_eq_zero] at hP
  exact hP.resolve_left (by simpa using hN)

end LawrenceKrammer
