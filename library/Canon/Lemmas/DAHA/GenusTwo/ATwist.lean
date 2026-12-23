/-
The twists of the A loops as conjugations by Gaussian diagonal operators.
-/
import Canon.Lemmas.DAHA.GenusTwo.Model
import Canon.Lemmas.GenusTwoDAHA.RestrictAdjoin
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.LinearAlgebra.Basis.SMul

/-!
# The twists of the A loops

For each `k` the Gaussian operator multiplies the eigenvector of label `j` in the place `k` by
`u ^ (j²) w ^ (2 j)`. Conjugation by it fixes the operators of the A loops and of `B k` and sends
the operator of each other B loop to its q-commutator with that of `A k`, so it restricts to an
automorphism of the spherical DAHA.
-/

noncomputable section

namespace GenusTwoDAHA

variable {K : Type*} [Field K] [CharZero K] {u w : Kˣ}

/-- The Gaussian weight `u ^ (j²) w ^ (2 j)`. -/
def gaussianWeight (u w : Kˣ) (j : ℤ) : Kˣ := u ^ (j * j) * w ^ (2 * j)

omit [CharZero K] in
/-- The Gaussian weight grows by `u` times the monomial of the label. -/
theorem gaussianWeight_succ (u w : Kˣ) (j : ℤ) :
    (gaussianWeight u w (j + 1) : K) =
      (u : K) * labelMonomial ((u : K) ^ 2) ((w : K) ^ 2) j * (gaussianWeight u w j : K) := by
  have e₁ : ((u : K) ^ 2) ^ j = (u : K) ^ (2 * j) := by rw [zpow_mul, zpow_ofNat]
  simp only [gaussianWeight, labelMonomial, Units.val_mul, Units.val_zpow_eq_zpow_val, e₁]
  rw [show (j + 1) * (j + 1) = j * j + 2 * j + 1 by ring, show 2 * (j + 1) = 2 * j + 2 by ring,
    zpow_add₀ u.ne_zero, zpow_add₀ u.ne_zero, zpow_add₀ w.ne_zero, zpow_one, zpow_ofNat]
  ring

/-- The Gaussian operator of the `k`-th label. -/
def gaussianOperator (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) (k : Fin 3) :
    symmetricPolynomials K ≃ₗ[K] symmetricPolynomials K :=
  (eigenBasis h).equiv
    ((eigenBasis h).unitsSMul fun d => gaussianWeight u w (excessLabel k d.1 d.2.1 d.2.2))
    (Equiv.refl _)

/-- The Gaussian operator multiplies an eigenvector by its weight. -/
theorem gaussianOperator_apply (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) (k : Fin 3)
    (a b c : ℤ) : gaussianOperator h k (eigenElement u w a b c) =
      (gaussianWeight u w (excessLabel k a b c) : K) • eigenElement u w a b c := by
  by_cases hd : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c
  · obtain ⟨ha, hb, hc⟩ := hd
    lift a to ℕ using ha; lift b to ℕ using hb; lift c to ℕ using hc
    rw [← eigenBasis_apply h (a, b, c), gaussianOperator, Module.Basis.equiv_apply,
      Equiv.refl_apply, Module.Basis.unitsSMul_apply, eigenBasis_apply, Units.smul_def]
  · have e : eigenElement u w a b c = 0 :=
      Subtype.ext (by simp [eigenElement, eigenVector, eigenPoly, if_neg hd])
    simp [e]

/-- The Gaussian operator commutes with the operators of the A loops. -/
theorem commute_gaussian_A (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) (i k : Fin 3) :
    Commute ((gaussianOperator h k).toLinearMap : Module.End K (symmetricPolynomials K))
      (restrictedOperator h (.A i)) := by
  obtain ⟨G, m, hG⟩ := exists_isPieriModel h i
  refine m.ext fun x y z _ _ _ => ?_
  obtain ⟨a, b, c, he, -⟩ := hG x y z
  have ev := m.eigen₁ x y z
  rw [he] at ev
  simp only [Module.End.mul_apply, he, ev, map_smul, LinearEquiv.coe_coe,
    gaussianOperator_apply]
  exact smul_comm _ _ _

/-- The Gaussian operator commutes with the operator of the B loop that keeps its label. -/
theorem commute_gaussian_B (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) (k : Fin 3) :
    Commute ((gaussianOperator h k).toLinearMap : Module.End K (symmetricPolynomials K))
      (restrictedOperator h (.B k)) := by
  obtain ⟨G, m, hG⟩ := exists_isPieriModel h k
  refine m.gauge_one (g := fun j => (gaussianWeight u w j : K)) fun x y z => ?_
  obtain ⟨a, b, c, he, hl⟩ := hG x y z
  rw [he, ← hl, LinearEquiv.coe_coe, gaussianOperator_apply]

/-- The Gaussian operator carries a q-commutator to the operator of a B loop that crosses. -/
theorem gaussian_B (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) {i k : Fin 3} (hik : i ≠ k) :
    restrictedOperator h (.B i) * (gaussianOperator h k).toLinearMap =
      (gaussianOperator h k).toLinearMap *
        qBracket (u : K) (restrictedOperator h (.B i)) (restrictedOperator h (.A k)) := by
  obtain ⟨j, hij, hkj⟩ : ∃ j, i ≠ j ∧ k ≠ j := by revert i k hik; decide
  obtain ⟨G, m, hG⟩ := exists_isPieriModel_pair h hkj hik.symm hij.symm
  refine m.gauge_three_one (g := fun n => (gaussianWeight u w n : K))
    (gaussianWeight_succ u w) fun x y z => ?_
  obtain ⟨a, b, c, he, hl⟩ := hG x y z
  rw [he, ← hl, LinearEquiv.coe_coe, gaussianOperator_apply]

/-- Conjugation of the endomorphisms by the inverse of a Gaussian operator. -/
def gaussianConj (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) (k : Fin 3) :
    Module.End K (symmetricPolynomials K) ≃ₐ[K] Module.End K (symmetricPolynomials K) :=
  (gaussianOperator h k).symm.conjAlgEquiv K

/-- An operator intertwined by the Gaussian operator is the image under the conjugation. -/
theorem gaussianConj_eq (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) (k : Fin 3)
    {f g : Module.End K (symmetricPolynomials K)}
    (hfg : f * (gaussianOperator h k).toLinearMap = (gaussianOperator h k).toLinearMap * g) :
    gaussianConj h k f = g := by
  refine LinearMap.ext fun v => ?_
  have e := DFunLike.congr_fun hfg v
  simp only [Module.End.mul_apply, LinearEquiv.coe_coe] at e
  simp [gaussianConj, LinearEquiv.conjAlgEquiv_apply, e]

/-- The image of a restricted operator under the Gaussian conjugation. -/
theorem gaussianConj_restricted (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) (k : Fin 3) :
    (∀ i, gaussianConj h k (restrictedOperator h (.A i)) = restrictedOperator h (.A i)) ∧
      gaussianConj h k (restrictedOperator h (.B k)) = restrictedOperator h (.B k) ∧
      ∀ i, i ≠ k → gaussianConj h k (restrictedOperator h (.B i)) =
        qBracket (u : K) (restrictedOperator h (.B i)) (restrictedOperator h (.A k)) :=
  ⟨fun i => gaussianConj_eq h k (commute_gaussian_A h i k).eq.symm,
    gaussianConj_eq h k (commute_gaussian_B h k).eq.symm,
    fun _ hi => gaussianConj_eq h k (gaussian_B h hi)⟩

omit [CharZero K] in
/-- A q-commutator of two elements of a subalgebra lies in it. -/
theorem qBracket_mem {R : Type*} [Ring R] [Algebra K R] {S : Subalgebra K R} {r : K} {x y : R}
    (hx : x ∈ S) (hy : y ∈ S) : qBracket r x y ∈ S :=
  S.smul_mem (S.sub_mem (S.smul_mem (S.mul_mem hx hy) _) (S.smul_mem (S.mul_mem hy hx) _)) _

/-- The restricted operators lie in the spherical DAHA. -/
theorem restrictedOperator_mem (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) (l : Loop) :
    restrictedOperator h l ∈ sphericalDAHA u w :=
  Algebra.subset_adjoin ⟨l, isRestriction_restrictedOperator h l⟩

/-- The Gaussian conjugation preserves the spherical DAHA. -/
theorem map_gaussianConj (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) (k : Fin 3) :
    (sphericalDAHA u w).map (gaussianConj h k : Module.End K (symmetricPolynomials K) →ₐ[K] _) =
      sphericalDAHA u w := by
  obtain ⟨hA, hB, hC⟩ := gaussianConj_restricted h k
  have mem := restrictedOperator_mem h
  have brMem : ∀ l l', qBracket (u : K) (restrictedOperator h l) (restrictedOperator h l') ∈
      sphericalDAHA u w := fun l l' =>
    qBracket_mem (R := Module.End K (symmetricPolynomials K)) (S := sphericalDAHA u w)
      (mem l) (mem l')
  refine map_eq_of_adjoin _ (sphericalDAHA_eq_adjoin h) ?_ ?_ <;> rintro _ ⟨l | i, rfl⟩
  · rw [hA]; exact mem _
  · rcases eq_or_ne i k with rfl | hi
    · rw [hB]; exact mem _
    · rw [hC i hi]; exact brMem _ _
  · exact ⟨_, mem _, hA l⟩
  · rcases eq_or_ne i k with rfl | hi
    · exact ⟨_, mem _, hB⟩
    · refine ⟨qBracket (u : K) (restrictedOperator h (.A k)) (restrictedOperator h (.B i)),
        brMem _ _, ?_⟩
      rw [map_qBracket, hA, hC i hi, serre_restricted_A h hi.symm]

/-- The twist of the loop `A k`. -/
def twistA (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) (k : Fin 3) :
    sphericalDAHA u w ≃ₐ[K] sphericalDAHA u w :=
  restrictAlgEquiv (gaussianConj h k) (map_gaussianConj h k)

/-- The twist of `A k` is the conjugation by the Gaussian operator. -/
theorem twistA_eq_conj (h : IsGeneric ((u : K) ^ 2) ((w : K) ^ 2)) (k : Fin 3)
    (a : sphericalDAHA u w) :
    (twistA h k a : Module.End K (symmetricPolynomials K)) =
      (gaussianOperator h k).symm.toLinearMap ∘ₗ
        (a : Module.End K (symmetricPolynomials K)) ∘ₗ (gaussianOperator h k).toLinearMap := by
  refine LinearMap.ext fun v => ?_
  simp [twistA, gaussianConj, LinearEquiv.conjAlgEquiv_apply]

end GenusTwoDAHA
