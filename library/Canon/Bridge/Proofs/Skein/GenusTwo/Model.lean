/-
The skein algebra of the standard surface of genus two as the spherical DAHA.
-/
import Canon.Bridge.Proofs.Skein.GenusTwo.Faithful
import Canon.Bridge.Proofs.Skein.GenusTwo.KappaValue
import Canon.Lemmas.DAHA.GenusTwo.SkeinTwist
import Canon.Lemmas.GenusTwoDAHA.Realisation
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Thickening
import Canon.Other.Proofs.Lemmas.Skein.Threading.TwistPolynomial
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.Cyclic
import Canon.Other.Proofs.TQFT.BHMV.Representation

/-!
# The skein algebra of the standard surface of genus two

If the six curves of the standard surface generate its skein algebra over `ℚ(A)`, the
representation on the vectors of the standard handlebody maps it onto the spherical DAHA at
`q = t = A⁴`, each curve going to minus its operator.  The map commutes with the twists round the
three rings and the matching automorphisms of the DAHA, so faithfulness after the twists makes it
injective.

## Main definitions

* `Canon.StandardSurface.modelLoop`: the six curves, indexed by the six loops.

## Main results

* `Canon.StandardSurface.exists_algEquiv_sphericalDAHA`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Canon.Skein.Encircling (loopEigen)

namespace Canon.StandardSurface

open HandlebodyProfile RegularFunction
open GenusTwoDAHA (Loop IsGeneric qBracket restrictedOperator sphericalDAHA symmetricPolynomials)

/-- The six curves of the standard surface, indexed by the loops. -/
def modelLoop : Loop → SimpleClosedCurve (𝓡 2) (Surface 2)
  | .A k => meridian k
  | .B k => upperCircle k

/-- The skein of one of the six curves. -/
private abbrev gen (l : Loop) : ModelSkein :=
  modelClass (modelLoop l).flatLift

/-- The variable is generic. -/
theorem isGeneric_variable : IsGeneric ((ratVariable : RatFunc ℚ) ^ 2) ((ratVariable : RatFunc ℚ) ^
    2) := by
  refine ⟨pow_ne_zero _ (ratVariable).ne_zero, pow_ne_zero _ (ratVariable).ne_zero, fun n m hn hm
      hnm h => ?_⟩
  lift n to ℕ using hn
  lift m to ℕ using hm
  set p : (RatFunc ℚ) := ((ratVariable : RatFunc ℚ) ^ 2) ^ n * ((ratVariable : RatFunc ℚ) ^ 2) ^ m
  have hp : p ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ (ratVariable).ne_zero))
      (pow_ne_zero _ (pow_ne_zero _ (ratVariable).ne_zero))
  simp only [GenusTwoDAHA.qtBracket, zpow_natCast, sub_eq_zero] at h
  have h2 : p * p = 1 := by
    conv_lhs => arg 1; rw [show p = p⁻¹ from h]
    exact inv_mul_cancel₀ hp
  simp only [p, Units.val_mk0, ← RatFunc.algebraMap_X, ← map_pow, ← map_mul] at h2
  rw [← (algebraMap (Polynomial ℚ) (RatFunc ℚ)).map_one] at h2
  have := congrArg (Polynomial.eval (2 : ℚ))
    (FaithfulSMul.algebraMap_injective (Polynomial ℚ) (RatFunc ℚ) h2)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    ← pow_mul, ← pow_add] at this
  have hlt : (1 : ℚ) < 2 ^ (2 * n + 2 * m + (2 * n + 2 * m)) :=
    one_lt_pow₀ (by norm_num) (by omega)
  exact hlt.ne' this

/-- The representation maps the algebra onto the spherical DAHA. -/
private theorem exists_algHom (hgen : Algebra.adjoin (RatFunc ℚ) (range gen) = ⊤) :
    ∃ Φ : ModelSkein →ₐ[RatFunc ℚ] sphericalDAHA ratVariable ratVariable, Surjective Φ ∧
      (∀ l, (Φ (gen l) : Module.End (RatFunc ℚ) (symmetricPolynomials (RatFunc ℚ))) =
        -restrictedOperator isGeneric_variable l) ∧
      ∀ x, Φ x = 0 → bhmvRepresentation (RatFunc ℚ) ratVariable (StandardCollar.isBoundaryCollar 2)
          x = 0 := by
  obtain ⟨hv, h0, h1, h2⟩ := meridian_values
  have hinv : ∀ m : ℕ, (↑ratVariable⁻¹ : RatFunc ℚ) ^ m = ((ratVariable : RatFunc ℚ) ^ m)⁻¹ := fun
      m => by
    rw [Units.val_inv_eq_inv_val, inv_pow]
  refine GenusTwoDAHA.exists_algHom_sphericalDAHA isGeneric_variable gen hgen
    (bhmvRepresentation (RatFunc ℚ) ratVariable (StandardCollar.isBoundaryCollar 2))
    (bhmvStateSpace.vector (RatFunc ℚ) ratVariable (FramedLink.emptyLink (𝓡 3)
        (standardHandlebodyUnion [2]))) hv
    (exists_apply_vector_empty_eq (isTQFTOperator_bhmvRepresentation (RatFunc ℚ) ratVariable
        (StandardCollar.isBoundaryCollar 2)))
    (fun i j => ?_) (fun k => commute_mk_flatLift (StandardCollar.orientation 2) (RatFunc ℚ)
        ratVariable (crossing_meridians_upperCircle k).1)
    (fun k i hi => ?_) (fun k => ?_) (fun k i hi => ?_) fun k => ?_
  · rcases eq_or_ne i j with rfl | h
    exacts [Commute.refl _, commute_mk_flatLift (StandardCollar.orientation 2) (RatFunc ℚ)
        ratVariable (disjoint_upperCircle h)]
  · obtain ⟨ht, hn⟩ := (crossing_meridians_upperCircle k).2 i hi
    have h := SimpleClosedCurve.qSerre_of_crossing (StandardCollar.orientation 2) (RatFunc ℚ)
        ratVariable ht hn
    rw [hinv, neg_smul] at h
    simp only [← mul_assoc]
    exact h
  · refine (h0 k).trans ?_
    rw [Skein.loopEigen_eq, neg_smul]
  · refine (h1 k i hi).trans ?_
    rw [Skein.loopEigen_eq, neg_smul]
    rfl
  · refine (h2 k).trans ?_
    rw [Skein.loopEigen_eq, neg_smul, hinv]
    rfl

/-- The twist of a ring as a map of the skein algebra. -/
private abbrev ringTwist {i j : ℕ} (h : i < j) (hj : j ≤ 2) (n : ℤ) :
    ModelSkein →ₐ[RatFunc ℚ] ModelSkein :=
  SkeinAlgebra.inducedMap (RatFunc ℚ) ratVariable (twist 2 h hj n).contMDiff (twist 2 h hj
      n).injective
    (isOrientationPreserving_of_eventuallyEq_id (StandardCollar.orientation 2) _
        (twist_eventuallyEq_id h hj n))

/-- A twist of a ring on the six curves. -/
private theorem exists_ringTwist_gen {i j : ℕ} (h : i < j) (hj : j ≤ 2) {n : ℤ}
    (hn : n = 1 ∨ n = -1) :
    ∃ k : Fin 3, (∀ i', ringTwist h hj n (gen (.B i')) = gen (.B i')) ∧
      ringTwist h hj n (gen (.A k)) = gen (.A k) ∧
      ((∀ i', k ≠ i' → ringTwist h hj n (gen (.A i')) =
          qBracket (ratVariable : RatFunc ℚ) (gen (.A i')) (gen (.B k))) ∨
        ∀ i', k ≠ i' → ringTwist h hj n (gen (.A i')) =
          qBracket (ratVariable : RatFunc ℚ) (gen (.B k)) (gen (.A i'))) := by
  obtain ⟨k, hk, hfix, hcross⟩ : ∃ k : Fin 3,
      modelClass ((isAnnularBand_twistRing h hj).parallel 0).flatLift = gen (.B k) ∧
        (∀ t, twist 2 h hj n (meridian k t) = meridian k t) ∧
        ∀ i', k ≠ i' →
          ((isAnnularBand_twistRing h hj).parallel 0).IsTransverse (meridian i') ∧
            (((isAnnularBand_twistRing h hj).parallel 0).range ∩ (meridian i').range).ncard = 1 :=
                by
    have hcore : ∀ s, modelClass
        ((isAnnularBand_twistRing h hj).parallel 0).flatLift =
          modelClass ((isAnnularBand_twistRing h hj).parallel s).flatLift := fun s =>
      SkeinAlgebra.mk_eq_of_isIsotopic _ _ _
        ((isAnnularBand_twistRing h hj).isIsotopic_flatLift_parallel 0 s)
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
        (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 0 ∧ j = 2) := by omega
    · refine ⟨2, hcore _, fun t => (twist_meridian n t).2.2, fun i' hi' => ?_⟩
      fin_cases i'
      · exact crossing_parallel_arcCurve h hj 0 le_rfl one_pos
      · exact crossing_parallel_gapCurve h hj 0 (.inr rfl) range_middleMeridian
      · exact absurd rfl hi'
    · refine ⟨0, hcore _, fun t => (twist_meridian n t).1, fun i' hi' => ?_⟩
      fin_cases i'
      · exact absurd rfl hi'
      · exact crossing_parallel_gapCurve h hj 0 (.inl rfl) range_middleMeridian
      · exact crossing_parallel_arcCurve h hj 0 le_rfl one_lt_two
    · refine ⟨1, hcore _, fun t => (twist_meridian n t).2.1, fun i' hi' => ?_⟩
      fin_cases i'
      · exact crossing_parallel_arcCurve h hj 0 le_rfl two_pos
      · exact absurd rfl hi'
      · exact crossing_parallel_arcCurve h hj 0 zero_le_one one_lt_two
  have hfixed : ∀ γ : SimpleClosedCurve (𝓡 2) (Surface 2), (∀ t, twist 2 h hj n (γ t) = γ t) →
      ringTwist h hj n (modelClass γ.flatLift) =
        modelClass γ.flatLift := fun γ hγ => by
    refine SkeinAlgebra.map_mk_flatLift_of_range_eq ratVariable _ _ _ _ _ ?_
    rw [SimpleClosedCurve.range, ← range_comp]
    exact congrArg range (funext hγ)
  obtain ⟨n₀, -, hact⟩ := exists_twist_action h hj (StandardCollar.orientation 2) (RatFunc ℚ)
      ratVariable
  have hd : (ratVariable : RatFunc ℚ) ^ 2 - (↑ratVariable⁻¹ : RatFunc ℚ) ^ 2 ≠ 0 := fun e => by
    refine isGeneric_variable.bracket_ne_zero 1 0 zero_le_one le_rfl one_pos ?_
    simp only [GenusTwoDAHA.qtBracket, zpow_one, zpow_zero, mul_one]
    rw [← e, Units.val_inv_eq_inv_val, inv_pow]
  obtain ⟨hr, -⟩ := hact n hn
  have hmove : ∀ i', k ≠ i' → ringTwist h hj n (gen (.A i')) =
      if n = n₀ then qBracket (ratVariable : RatFunc ℚ) (gen (.B k)) (gen (.A i'))
      else qBracket (ratVariable : RatFunc ℚ) (gen (.A i')) (gen (.B k)) := by
    intro i' hi'
    obtain ⟨ht, h1⟩ := hcross i' hi'
    have hy := (hact n hn).2 (meridian i') ht h1
    rw [show SkeinAlgebra.mk _ _ _ ((isAnnularBand_twistRing h hj).parallel 0).flatLift = gen (.B k)
      from hk] at hy
    refine smul_right_injective _ hd (hy.trans ?_)
    dsimp only
    split_ifs <;>
      rw [qBracket, ← Units.val_inv_eq_inv_val, smul_smul, mul_inv_cancel₀ hd, one_smul] <;> rfl
  refine ⟨k, fun i' => hfixed _ fun t => twist_upperCircle h hj n i' t, hfixed _ hfix, ?_⟩
  by_cases hn' : n = n₀
  · exact .inr fun i' hi' => (hmove i' hi').trans (if_pos hn')
  · exact .inl fun i' hi' => (hmove i' hi').trans (if_neg hn')

/-- An endomorphism that q-commutes two of the generators with a fifth is matched by one of the
two automorphisms of the image that do the same. -/
private theorem exists_algEquiv_of_bracket {F R S : Type*} [Field F] [Ring R] [Algebra F R]
    [Ring S] [Algebra F S] {r : F} (Φ : R →ₐ[F] S) (T : R →ₐ[F] R) (g : Loop → R) (k : Fin 3)
    (hB : ∀ i, T (g (.B i)) = g (.B i)) (hA : T (g (.A k)) = g (.A k))
    (hmove : (∀ i, k ≠ i → T (g (.A i)) = qBracket r (g (.A i)) (g (.B k))) ∨
      ∀ i, k ≠ i → T (g (.A i)) = qBracket r (g (.B k)) (g (.A i)))
    (hτ : (∃ τ : S ≃ₐ[F] S, (∀ i, τ (Φ (g (.B i))) = Φ (g (.B i))) ∧
        τ (Φ (g (.A k))) = Φ (g (.A k)) ∧
        ∀ i, k ≠ i → τ (Φ (g (.A i))) = qBracket r (Φ (g (.A i))) (Φ (g (.B k)))) ∧
      ∃ τ : S ≃ₐ[F] S, (∀ i, τ (Φ (g (.B i))) = Φ (g (.B i))) ∧
        τ (Φ (g (.A k))) = Φ (g (.A k)) ∧
        ∀ i, k ≠ i → τ (Φ (g (.A i))) = qBracket r (Φ (g (.B k))) (Φ (g (.A i)))) :
    ∃ τ : S ≃ₐ[F] S, ∀ l, Φ (T (g l)) = τ (Φ (g l)) := by
  obtain ⟨τ, hτB, hτA, hτ⟩ : ∃ τ : S ≃ₐ[F] S, (∀ i, τ (Φ (g (.B i))) = Φ (g (.B i))) ∧
      τ (Φ (g (.A k))) = Φ (g (.A k)) ∧ ∀ i, k ≠ i → τ (Φ (g (.A i))) = Φ (T (g (.A i))) := by
    rcases hmove with hm | hm
    · obtain ⟨⟨τ, hB', hA', hτ⟩, -⟩ := hτ
      exact ⟨τ, hB', hA', fun i hi => by rw [hm i hi, GenusTwoDAHA.map_qBracket, hτ i hi]⟩
    · obtain ⟨-, τ, hB', hA', hτ⟩ := hτ
      exact ⟨τ, hB', hA', fun i hi => by rw [hm i hi, GenusTwoDAHA.map_qBracket, hτ i hi]⟩
  refine ⟨τ, fun l => ?_⟩
  cases l with
  | B i => rw [hB, hτB]
  | A i =>
    rcases eq_or_ne k i with rfl | hi
    · rw [hA, hτA]
    · exact (hτ i hi).symm

/-- A twist of a ring is matched by an automorphism of the DAHA. -/
private theorem exists_algEquiv_ringTwist
    {Φ : ModelSkein →ₐ[RatFunc ℚ] sphericalDAHA ratVariable ratVariable}
    (hΦ : ∀ l, (Φ (gen l) : Module.End (RatFunc ℚ) (symmetricPolynomials (RatFunc ℚ))) =
      -restrictedOperator isGeneric_variable l)
    {i j : ℕ} (h : i < j) (hj : j ≤ 2) {n : ℤ} (hn : n = 1 ∨ n = -1) :
    ∃ τ : sphericalDAHA ratVariable ratVariable ≃ₐ[RatFunc ℚ] sphericalDAHA ratVariable ratVariable,
      ∀ l, Φ (ringTwist h hj n (gen l)) = τ (Φ (gen l)) := by
  obtain ⟨k, hB, hA, hmove⟩ := exists_ringTwist_gen h hj hn
  exact exists_algEquiv_of_bracket Φ (ringTwist h hj n) gen k hB hA hmove
    (GenusTwoDAHA.exists_algEquiv_negOperator_twist isGeneric_variable k
      (t := fun l => Φ (gen l)) hΦ)

/-- **The standard surface.**  If the six curves generate, the skein algebra over `ℚ(A)` is the
spherical DAHA at `q = t = A⁴`, each curve going to minus its operator. -/
theorem exists_algEquiv_sphericalDAHA
    (hgen : Algebra.adjoin (RatFunc ℚ) (range fun l => modelClass (modelLoop l).flatLift) = ⊤) :
    ∃ Φ : ModelSkein ≃ₐ[RatFunc ℚ] sphericalDAHA ratVariable ratVariable, ∀ l,
      (Φ (modelClass (modelLoop l).flatLift) :
          Module.End (RatFunc ℚ) (symmetricPolynomials (RatFunc ℚ))) = -restrictedOperator
              isGeneric_variable l := by
  obtain ⟨Φ, hsur, hΦ, hker⟩ := exists_algHom hgen
  have hstep : ∀ {i j : ℕ} (h : i < j) (hj : j ≤ 2) {n : ℤ}, (n = 1 ∨ n = -1) →
      ∀ x, Φ x = 0 → Φ (ringTwist h hj n x) = 0 := by
    intro i j h hj n hn x hx
    obtain ⟨τ, hτ⟩ := exists_algEquiv_ringTwist hΦ h hj hn
    have he : Φ.comp (ringTwist h hj n) = τ.toAlgHom.comp Φ :=
      AlgHom.ext_of_adjoin_eq_top hgen (by rintro _ ⟨l, rfl⟩; exact hτ l)
    exact (AlgHom.congr_fun he x).trans ((congrArg τ hx).trans (map_zero τ))
  let P : (Surface 2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ Surface 2) → Prop := fun φ =>
    ∃ hφ : IsOrientationPreserving (StandardCollar.orientation 2) (StandardCollar.orientation 2) φ,
        ∀ x, Φ x = 0 →
      Φ (SkeinAlgebra.inducedMap (RatFunc ℚ) ratVariable φ.contMDiff φ.injective hφ x) = 0
  have hinj : Injective Φ := (injective_iff_map_eq_zero Φ).2 fun x hx => by
    refine eq_zero_of_forall_apply_empty_twists P ⟨isOrientationPreserving_id
        (StandardCollar.orientation 2), fun y hy => ?_⟩
      ?_ fun φ hP hφ => ?_
    · exact (congrArg Φ (SkeinAlgebra.map_id_apply y)).trans hy
    · intro i j h hj n hn φ ⟨hφ, hφ'⟩
      refine ⟨hφ.comp (isOrientationPreserving_of_eventuallyEq_id (StandardCollar.orientation 2) _
        (twist_eventuallyEq_id h hj n)) (φ.contMDiff.mdifferentiable (by simp))
          ((twist 2 h hj n).contMDiff.mdifferentiable (by simp)), fun y hy => ?_⟩
      exact (congrArg Φ (SkeinAlgebra.map_comp_apply φ.contMDiff φ.injective hφ
        (twist 2 h hj n).contMDiff (twist 2 h hj n).injective _ y)).trans
          (hφ' _ (hstep h hj hn y hy))
    · obtain ⟨_, hP'⟩ := hP
      rw [hker _ (hP' x hx)]
      rfl
  exact ⟨AlgEquiv.ofBijective Φ ⟨hinj, hsur⟩, hΦ⟩

end Canon.StandardSurface

end
