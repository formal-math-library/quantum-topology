import Canon.FrobeniusSchur.Generalized.Statements
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.FrobeniusSchur.EuclidDescent
import Canon.Lemmas.FrobeniusSchur.GenAdditive
import Canon.Lemmas.FrobeniusSchur.GenExponent
import Canon.Lemmas.FrobeniusSchur.GenRotation
import Canon.Lemmas.FrobeniusSchur.GenSRule
import Canon.Lemmas.FrobeniusSchur.LoopConj
import Canon.Lemmas.FrobeniusSchur.LoopIntegral
import Canon.Lemmas.TensorCat.AxisLoopCongruence
import Canon.Lemmas.TensorCat.ModularLift
import Canon.Lemmas.TensorCat.PivotalRigid
import Canon.Lemmas.TensorCat.SphericalDimNeZero

/-!
# Generalized Frobenius–Schur indicators are cyclotomic integers: proof

The generalized Frobenius–Schur indicators `ν^X_{m,l}(V)` of a spherical fusion category over
the complex numbers, with Frobenius–Schur exponent `N`, lie in `ℤ[ζ_N]`, and the automorphism
`ζ_N ↦ ζ_N ^ a` of `ℚ(ζ_N)` sends `ν^X_{m,l}(V)` to `ν^X_{m,al}(V)` when `a` is prime to `N` and
to `m`.

The indicators of the simple objects of the centre satisfy two rules: the rule for `𝔰`,
`∑ a, s_{b,a} ν^a_{m,-l}(V) = dim C · ν^{bᘁ}_{l,m}(V)`, and the rule for `𝔱`, which says that
for `m ≥ 1` the indicator `ν^X_{m,l}(V)` is the trace of the `l`-th power of an invertible
operator whose `m`-th power is the inverse of the twist of `X`.  The Euclidean algorithm on
`(m, l)` then expresses every indicator through dimensions of spaces of morphisms, the S-matrix
and the twists of the centre, which lie in `ℚ(ζ_N)`; traces of powers of an operator of finite
order are algebraic integers on which the automorphisms act through the exponent.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe v u

open CategoryTheory MonoidalCategory TensorCat BraidRep IntermediateField ComplexConjugate

namespace FrobeniusSchur

attribute [local instance 100000] SubsemiringClass.instCharZero

/-- The generalized Frobenius–Schur indicators of a spherical fusion category over `ℂ` are
cyclotomic integers of level the Frobenius–Schur exponent `N`, with the Galois action
`σ_a ν^X_{m,l}(V) = ν^X_{m,al}(V)` for `a` prime to `N` and to `m` (Ng and Schauenburg,
Congruence subgroups and generalized Frobenius-Schur indicators, Section 5).

Route: the published proof rests on the equivariance of the indicators under the modular group,
here its two generators, `FrobeniusSchur.finsum_sMatrix_mul_genIndicator` for `𝔰` and
`FrobeniusSchur.genIndicator.rotation_pow_self` for `𝔱`; on the Frobenius–Schur exponent being
the order of the twist of the centre, `FrobeniusSchur.exponent_eq_orderOf_twistMatrix`; on
Müger's theorem that the centre is modular, `TensorCat.DrinfeldCenter.isModular_pivotalTwist`, with
`dim C ≠ 0`, `CategoryTheory.PivotalCategoryB.categoryDim_out_ne_zero`; and on the S-matrix of the
centre having its entries in `ℚ(ζ_N)`, `TensorCat.IsModular.sMatrix_mem_adjoin`, where `dim C` is
the Gauss sum of the centre, `TensorCat.DrinfeldCenter.gaussSum_pivotalTwist_one` and
`TensorCat.IsModular.gaussSum_mem_adjoin`.  Departures: the action of a general element of the
modular group on the pairs `(m, l)` is not formalised; the Euclidean algorithm is run on the pair
`(m, l)` with the two rules, down to the dimensions `ν^X_{g,0}(V)`, in
`FrobeniusSchur.mem_adjoin_and_galois_of_descent`, which also gives integrality and the Galois
action for `m ≠ 0` from `ν^X_{m,l}(V)` being the trace of the `l`-th power of an operator of
finite order; for `m = 0`, where only `a = ±1` occur, integrality is
`FrobeniusSchur.isIntegral_genIndicator_zero` and complex conjugation is
`FrobeniusSchur.conj_genIndicator_zero`.  An object of the centre is a sum of simple objects,
`FrobeniusSchur.genIndicator_eq_finsum`; negative `m` is the case of the dual of `V` by
definition; the left duals of the category are those of
`CategoryTheory.PivotalCategoryB.rigidCategory`. -/
theorem genIndicator_mem_adjoin_and_galois_proved {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
    [RightRigidCategory C] [PivotalCategoryB C] [TensorCat.IsSphericalFusion ℂ C] :
    (∀ (X : Center C) (V : C) (m l : ℤ),
        genIndicator ℂ X V m l ∈
          Algebra.adjoin ℤ {Complex.exp (2 * Real.pi * Complex.I / (exponent ℂ C : ℂ))}) ∧
      ∀ a : ℤ, IsCoprime a (exponent ℂ C : ℤ) →
        ∃ σ : IntermediateField.adjoin ℚ
              {Complex.exp (2 * Real.pi * Complex.I / (exponent ℂ C : ℂ))} ≃ₐ[ℚ]
            IntermediateField.adjoin ℚ
              {Complex.exp (2 * Real.pi * Complex.I / (exponent ℂ C : ℂ))},
          σ (IntermediateField.AdjoinSimple.gen ℚ
              (Complex.exp (2 * Real.pi * Complex.I / (exponent ℂ C : ℂ)))) =
            IntermediateField.AdjoinSimple.gen ℚ
              (Complex.exp (2 * Real.pi * Complex.I / (exponent ℂ C : ℂ))) ^ a ∧
          ∀ (X : Center C) (V : C) (m l : ℤ), IsCoprime a m →
            ∃ x : IntermediateField.adjoin ℚ
                {Complex.exp (2 * Real.pi * Complex.I / (exponent ℂ C : ℂ))},
              (x : ℂ) = genIndicator ℂ X V m l ∧ (σ x : ℂ) = genIndicator ℂ X V m (a * l) := by
  classical
  let _ : RigidCategory C := PivotalCategoryB.rigidCategory C
  have hC : IsFusion ℂ C := inferInstance
  have hdim : PivotalCategoryB.categoryDim ℂ (fun a : SimpleClass C => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero ℂ
  have hZ : IsFusion ℂ (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion ℂ hC hdim
  have hfinC : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) :=
    SimpleClass.finite_of_isFiniteAbelian ℂ (DrinfeldCenter C)
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  have hmod : IsModular ℂ (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
    DrinfeldCenter.isModular_pivotalTwist ℂ hC hdim
  have hN : exponent ℂ C = orderOf (twistMatrix ℂ (pivotalTwist (DrinfeldCenter C)
    pivotalIso pivotalIso_naturality)) :=
    exponent_eq_orderOf_twistMatrix hC
  have hNpos : 0 < exponent ℂ C := by
    rw [hN]
    exact (hmod.isOfFinOrder_diagonal_twistScalar ℂ).orderOf_pos
  have hζ := Complex.isPrimitiveRoot_exp (exponent ℂ C) hNpos.ne'
  have hfin : ∀ A B : C, Module.Finite ℂ (A ⟶ B) := fun A B => IsLocallyFinite.finite_hom A B
  -- the hypotheses of the descent
  have hθ : ∀ X : SimpleClass (DrinfeldCenter C),
      twistScalar ℂ (pivotalTwist (DrinfeldCenter C)
        pivotalIso pivotalIso_naturality) X.out ^ exponent ℂ C = 1 := by
    rw [hN]
    exact (twistMatrix_pow_eq_one_iff ℂ _ _).mp (pow_orderOf_eq_one _)
  have hle : IntermediateField.adjoin ℚ {x : ℂ | x ^
      orderOf (twistMatrix ℂ (pivotalTwist (DrinfeldCenter C)
        pivotalIso pivotalIso_naturality)) = 1} ≤
        ℚ⟮Complex.exp (2 * Real.pi * Complex.I / (exponent ℂ C : ℂ))⟯ := by
    rw [← hN, IntermediateField.adjoin_le_iff]
    intro x hx
    have : NeZero (exponent ℂ C) := ⟨hNpos.ne'⟩
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
    exact pow_mem (mem_adjoin_simple_self ℚ _) i
  have hdK : PivotalCategoryB.categoryDim ℂ (fun a : SimpleClass C => a.out) ∈
      ℚ⟮Complex.exp (2 * Real.pi * Complex.I / (exponent ℂ C : ℂ))⟯ := by
    rw [← DrinfeldCenter.gaussSum_pivotalTwist_one ℂ hC hdim]
    exact hle (hmod.gaussSum_mem_adjoin ℂ 1)
  -- the full turn at a simple object of the centre
  have hturn : ∀ (X : SimpleClass (DrinfeldCenter C)) (V : C) (m : ℕ),
      genIndicator.rotation ℂ (show Center C from X.out) V m ^ m =
        (twistScalar ℂ (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) X.out)⁻¹ •
          (1 : Module.End ℂ ((show Center C from X.out).1 ⟶ tensorPow V m)) := by
    intro X V m
    have hB : Function.Bijective (algebraMap ℂ (End X.out)) :=
      IsLocallyFinite.bijective_algebraMap_end ℂ X.out
    refine (genIndicator.rotation_pow_self ℂ X.out V m).trans ?_
    rw [inv_app_eq_inv_twistScalar_smul_id ℂ _ hB, DrinfeldCenter.forget_map_smul]
    ext f
    have h : (DrinfeldCenter.forget C).map (𝟙 X.out) ≫ f = f :=
      (congrArg (· ≫ f) ((DrinfeldCenter.forget C).map_id X.out)).trans (Category.id_comp f)
    change ((twistScalar ℂ (pivotalTwist (DrinfeldCenter C)
      pivotalIso pivotalIso_naturality) X.out)⁻¹ •
      (DrinfeldCenter.forget C).map (𝟙 X.out)) ≫ f = _
    rw [Linear.smul_comp, h]
    rfl
  -- the simple objects of the centre, `m ≥ 0`
  have key := fun V : C => mem_adjoin_and_galois_of_descent hNpos hζ
    (s := sMatrix ℂ (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality))
    (d := PivotalCategoryB.categoryDim ℂ (fun a : SimpleClass C => a.out))
    (θ := fun X => twistScalar ℂ (pivotalTwist (DrinfeldCenter C)
      pivotalIso pivotalIso_naturality) X.out)
    (ν := fun m l X => genIndicator ℂ (show Center C from X.out) V m l)
    (star := SimpleClass.dual ℂ) (SimpleClass.dual_involutive ℂ).surjective
    (fun X Y => hle (hmod.sMatrix_mem_adjoin ℂ X Y)) hdim hdK hθ
    (fun m l X => by
      obtain ⟨e⟩ := SimpleClass.nonempty_dual_out_iso ℂ X (X.outᘁ : DrinfeldCenter C)
      have h := finsum_sMatrix_mul_genIndicator ℂ hC X V m l
      rw [finsum_eq_sum_of_fintype] at h
      rw [h]
      exact congrArg _ (genIndicator_congr_iso ℂ
        (X := (show Center C from (X.outᘁ : DrinfeldCenter C)))
        (Y := (show Center C from (SimpleClass.dual ℂ X).out)) e.symm V l m))
    (fun m hm X => by
      have := hfin
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
      refine ⟨(show Center C from X.out).1 ⟶ tensorPow V (n + 1), inferInstance, inferInstance,
        inferInstance, genIndicator.rotation ℂ (show Center C from X.out) V (n + 1),
        genIndicator.rotationInv ℂ (show Center C from X.out) V (n + 1),
        genIndicator.rotation_mul_rotationInv_succ ℂ _ V n, hturn X V (n + 1),
        fun l => ⟨?_, ?_⟩⟩
      · change LinearMap.trace ℂ _ (genIndicator.rotationPow ℂ _ V (n + 1) (l : ℤ)) = _
        simp [genIndicator.rotationPow]
      · change LinearMap.trace ℂ _ (genIndicator.rotationPow ℂ _ V (n + 1) (-(l : ℤ))) = _
        rcases l with _ | l
        · simp [genIndicator.rotationPow]
        · have h : ¬ (0 : ℤ) ≤ -((l + 1 : ℕ) : ℤ) := by omega
          rw [genIndicator.rotationPow, if_neg h, neg_neg, Int.toNat_natCast])
    (fun X => by
      change LinearMap.trace ℂ _ (genIndicator.rotationPow ℂ _ V 0 0) ∈ _
      have h1 : genIndicator.rotationPow ℂ (show Center C from X.out) V 0 0 = 1 := by
        simp [genIndicator.rotationPow]
      have := hfin
      rw [h1, LinearMap.trace_one]
      exact _root_.natCast_mem _ _)
    (fun l X => isIntegral_genIndicator_zero ℂ _ V l)
    (fun l X => conj_genIndicator_zero hC _ V l)
  -- every object of the centre is a direct sum of simple objects
  have hdec : ∀ (X : Center C) (V : C) (m l : ℤ), genIndicator ℂ X V m l =
      ∑ Y : SimpleClass (DrinfeldCenter C),
        ((Module.finrank ℂ (Y.out ⟶ (show DrinfeldCenter C from X)) : ℕ) : ℂ) *
          genIndicator ℂ (show Center C from Y.out) V m l := by
    intro X V m l
    rw [← finsum_eq_sum_of_fintype]
    exact genIndicator_eq_finsum ℂ hC (show DrinfeldCenter C from X) V m l
  refine ⟨fun X V m l => ?_, fun a ha => ?_⟩
  · rw [hdec X V m l]
    refine sum_mem fun Y _ => mul_mem (natCast_mem _ _) ?_
    cases m with
    | ofNat m => exact (key V).1 m l Y
    | negSucc m => exact (key (Vᘁ : C)).1 (m + 1) (-l) Y
  · obtain ⟨σ, hσ⟩ := exists_algEquiv_gen_zpow hNpos hζ ha
    refine ⟨σ, hσ, fun X V m l ham => ?_⟩
    rw [hdec X V m l, hdec X V m (a * l)]
    refine exists_coe_eq_sum_natCast_mul σ _ fun Y => ?_
    cases m with
    | ofNat m => exact (key V).2 a σ ha hσ m l Y ham
    | negSucc m =>
      have ham' : IsCoprime a ((m + 1 : ℕ) : ℤ) := by
        have h := ham.neg_right
        rwa [Int.neg_negSucc] at h
      have h := (key (Vᘁ : C)).2 a σ ha hσ (m + 1) (-l) Y ham'
      rw [mul_neg] at h
      exact h

end FrobeniusSchur
