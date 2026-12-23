import Canon.Algebra.Lie.Bialgebra.DualGroup
import Canon.Lemmas.ComplementaryLemmas.DualPoissonGL2
import Canon.Lemmas.ComplementaryLemmas.DualPoissonTorus
import Canon.Lemmas.ComplementaryLemmas.FactorizableTensor

/-!
# Tests for dual Poisson–Lie groups
-/

namespace ComplementaryLemmas.DualGroupSanity

noncomputable section

universe u

open TensorProduct HopfAlgebra LaurentPolynomial HopfAlgebra.LogTorus ComplementaryLemmas.DualPoissonTorus

section General

variable {R : Type u} [CommRing R] {G : CategoryTheory.Grp (CommAlgCat.{u} R)ᵒᵖ}
  {r : TangentLieAlgebra R G ⊗[R] TangentLieAlgebra R G} (D : DualPoissonLieGroup G r)

include D

/-- The Lie algebra of `G*` is a copy of the dual of the Lie algebra of `G`: the map
`ξ ↦ (r₊ξ, r₋ξ)` is injective. -/
theorem injective_dressingEmbedding : Function.Injective (dressingEmbedding r) := fun ξ η h => by
  refine D.isInvariantPairing.2.2.1 ?_
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [dressingEmbedding_apply, neg_inj, rid_lTensor_eq_lid_rTensor_comm] at h1 h2
  simp only [map_add, h1, h2]

/-- The map `ξ ↦ (r₊ξ, r₋ξ)` is a homomorphism of Lie algebras for the bracket `ζ = [ξ, η]` of
linear forms that is dual to the cobracket `x ↦ ⁅x, r⁆` of `G`. -/
theorem lie_dressingEmbedding (ξ η ζ : Module.Dual R (TangentLieAlgebra R G))
    (h : ∀ x, ζ x = TensorProduct.lift ((LinearMap.mul R R).compl₁₂ ξ η) ⁅x, r⁆) :
    ⁅(dressingEmbedding r ξ).1, (dressingEmbedding r η).1⁆ = (dressingEmbedding r ζ).1 ∧
      ⁅(dressingEmbedding r ξ).2, (dressingEmbedding r η).2⁆ = (dressingEmbedding r ζ).2 := by
  have h' : ζ = ξ ∘ₗ LieAlgebra.ad R _ (dressingEmbedding r η).2 -
      η ∘ₗ LieAlgebra.ad R _ (dressingEmbedding r ξ).1 :=
    LinearMap.ext fun x => (h x).trans (lift_lie r ξ η x)
  have h1 := Published.Lie.lie_dressingEmbedding_fst D.isClassicalYangBaxter ξ η
  rw [← h'] at h1
  refine ⟨h1, ?_⟩
  have hs : ∀ θ : Module.Dual R (TangentLieAlgebra R G), (dressingEmbedding r θ).2 =
      (dressingEmbedding r θ).1 -
        TensorProduct.lid R _ (θ.rTensor _ (r + TensorProduct.comm R _ _ r)) := fun θ => by
    simp only [dressingEmbedding_apply, rid_lTensor_eq_lid_rTensor_comm, map_add]
    abel
  have hc := lie_lid_rTensor D.isInvariantPairing.2.1
  have hζ : TensorProduct.lid R _ (ζ.rTensor _ (r + TensorProduct.comm R _ _ r)) =
      ⁅(dressingEmbedding r ξ).1,
        TensorProduct.lid R _ (η.rTensor _ (r + TensorProduct.comm R _ _ r))⁆ -
      ⁅(dressingEmbedding r η).2,
        TensorProduct.lid R _ (ξ.rTensor _ (r + TensorProduct.comm R _ _ r))⁆ := by
    rw [hc, hc, h', LinearMap.rTensor_sub, LinearMap.sub_apply, map_sub]
    abel
  rw [hs ζ, hζ, ← h1, hs ξ, hs η]
  generalize TensorProduct.lid R _ (ξ.rTensor _ (r + TensorProduct.comm R _ _ r)) = c,
    TensorProduct.lid R _ (η.rTensor _ (r + TensorProduct.comm R _ _ r)) = d
  rw [sub_lie, lie_sub, lie_sub, sub_lie, ← lie_skew _ c, ← lie_skew d c]
  abel

/-- `G*` contains the unit. -/
theorem ideal_ne_top [Nontrivial R] : D.ideal ≠ ⊤ := fun h => by
  have := D.isHopfIdeal
  have h1 := Submodule.IsCoideal.counit_eq_zero (R := R) (I := D.ideal.restrictScalars R)
    (x := 1) (by rw [h]; exact Submodule.mem_top)
  exact one_ne_zero (Bialgebra.counit_one.symm.trans h1)

end General

section Torus

/-- The dual Poisson–Lie group of `𝔾_m` with `r = -½ x ⊗ x` (Ganev–Jordan–Safronov, Example 2.4, for
`GL₁`): the subgroup `{(p, p⁻¹)}` with the zero Poisson bracket. -/
def dualGm : DualPoissonLieGroup Gm rGm :=
  have := isHopfIdeal_antidiagonal
  { isClassicalYangBaxter := isClassicalYangBaxter_rGm
    isInvariantPairing := isInvariantPairing_rGm
    isAdInvariant := isAdInvariant_Gm _
    ideal := Ideal.span {antidiagonal}
    lie_iff := tangentPair_antidiagonal_iff
    poisson := zeroPoisson ℚ _
    linearPart := by
      refine ⟨(tangentPair Gm ((-(1 / 2) : ℚ) • x) ((1 / 2 : ℚ) • x)).smulRight x, tangentPair_rGm,
        fun f g h hh => ?_⟩
      have hh' : h ∈ Ideal.span {antidiagonal} := Ideal.Quotient.eq_zero_iff_mem.mp hh.symm
      have h0 := (tangentPair_antidiagonal_iff ((-(1 / 2) : ℚ) • x) ((1 / 2 : ℚ) • x)).2
        ⟨evT, by rw [rplus, evT_x, mul_one], by rw [rminus, evT_x, mul_one, ← neg_smul, neg_neg]⟩
        h hh'
      rw [lie_tangent_Gm, LinearMap.smulRight_apply]
      exact (congrArg (· • x) h0).trans (zero_smul _ _) }

/-- `{(p, p⁻¹)}` is a dual Poisson–Lie group of `𝔾_m`. -/
theorem exists_dualPoissonLieGroup_antidiagonal :
    ∃ D : DualPoissonLieGroup Gm rGm, D.ideal = Ideal.span {antidiagonal} :=
  ⟨dualGm, rfl⟩

/-- The diagonal `{(p, p)}` is none: its Lie algebra is `{(s x, s x)}`. -/
theorem not_exists_dualPoissonLieGroup_diagonal :
    ¬ ∃ D : DualPoissonLieGroup Gm rGm, D.ideal = Ideal.span {T 1 ⊗ₜ 1 - 1 ⊗ₜ T 1} := by
  rintro ⟨D, hD⟩
  have hv : ∀ g : O ⊗[ℚ] O, tangentPair Gm x x (g * (T 1 ⊗ₜ 1 - 1 ⊗ₜ T 1)) = 0 := fun g => by
    induction g using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => rw [add_mul, map_add, hp, hq, add_zero]
    | tmul a b =>
      simp only [mul_sub, Algebra.TensorProduct.tmul_mul_tmul, mul_one, map_sub, tangentPair,
        TensorProduct.lift.tmul, LinearMap.add_apply, LinearMap.compl₁₂_apply,
        LinearMap.mul_apply']
      rw [toDual_mul, toDual_mul, Bialgebra.counit_mul, Bialgebra.counit_mul, counit_T']
      ring
  obtain ⟨ξ, h1, h2⟩ := (D.lie_iff x x).1 fun f hf => by
    rw [hD] at hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton'.mp hf
    exact hv g
  rw [rplus] at h1
  rw [rminus] at h2
  have e1 := congrArg evT h1
  have e2 := congrArg evT h2
  simp only [map_smul, map_neg, evT_x, smul_eq_mul, mul_one] at e1 e2
  linarith

/-- The whole of `𝔾_m × 𝔾_m` is none. -/
theorem not_exists_dualPoissonLieGroup_bot : ¬ ∃ D : DualPoissonLieGroup Gm rGm, D.ideal = ⊥ := by
  rintro ⟨D, hD⟩
  obtain ⟨ξ, h1, h2⟩ := (D.lie_iff x x).1 fun f hf => by
    rw [hD, Ideal.mem_bot] at hf
    rw [hf, map_zero]
  have e1 := congrArg evT (h1.trans (rplus ξ))
  have e2 := congrArg evT (h2.trans (congrArg _ (rminus ξ)))
  simp only [map_smul, map_neg, evT_x, smul_eq_mul, mul_one] at e1 e2
  linarith

/-- The trivial subgroup is none. -/
theorem not_exists_dualPoissonLieGroup_trivial : ¬ ∃ D : DualPoissonLieGroup Gm rGm,
    D.ideal = RingHom.ker (Bialgebra.counitAlgHom ℚ (O ⊗[ℚ] O)) := by
  rintro ⟨D, hD⟩
  have h := (D.lie_iff _ _).2 ⟨evT, rfl, rfl⟩
  rw [hD] at h
  have h1 := congrArg evT ((rplus evT).symm.trans ((tangentPair_ker_counit_iff _ _).1 h).1)
  simp [evT_x] at h1

/-- The tensor `r = 0` gives no factorizable structure on `𝔾_m`, so it has no dual group here: the
group dual to the zero Poisson structure is the dual of the Lie algebra under addition. -/
theorem isEmpty_dualPoissonLieGroup_zero : IsEmpty (DualPoissonLieGroup Gm 0) := by
  refine ⟨fun D => ?_⟩
  have hD := injective_dressingEmbedding D
  have h := @hD evT 0 (by simp [dressingEmbedding_apply])
  have h1 := LinearMap.congr_fun h x
  rw [evT_x, LinearMap.zero_apply] at h1
  exact one_ne_zero h1

/-- The map `(p, q) ↦ p q⁻¹` takes `(p, p⁻¹)` to `p²`. -/
theorem orbitComorphism_dualGm :
    dualGm.orbitComorphism (T 1) = Ideal.Quotient.mk (Ideal.span {antidiagonal}) (T 2 ⊗ₜ 1) := by
  have h : dualGm.orbitComorphism (T 1) =
      Ideal.Quotient.mk (Ideal.span {antidiagonal}) (T 1 ⊗ₜ T (-1)) := by
    simp only [DualPoissonLieGroup.orbitComorphism, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply]
    rw [comul_T', Algebra.TensorProduct.map_tmul]
    exact congrArg _ (congrArg _ (antipode_T' 1))
  refine h.trans (Eq.symm (Ideal.Quotient.eq.mpr ?_))
  refine Ideal.mem_span_singleton'.mpr ⟨T 1 ⊗ₜ T (-1), ?_⟩
  rw [antidiagonal, mul_sub, mul_one, Algebra.TensorProduct.tmul_mul_tmul, ← T_add, ← T_add]
  norm_num

/-- The action of the Lie algebra on `{(p, p⁻¹)}` for which `(p, q) ↦ p q⁻¹` is equivariant is zero,
as conjugation in `𝔾_m` is trivial. -/
def zeroActionGm : DualPoissonLieGroup.EquivariantAction dualGm where
  act := 0
  act_lie X Y f := by simp
  intertwine X h := by
    have h1 : TangentLieAlgebra.toDual ℚ Gm X (T 0) = 0 := by
      rw [tangent_T]; simp
    have h0 : coactionField conjCoaction (TangentLieAlgebra.toDual ℚ Gm X) = (0 : O →ₗ[ℚ] O) :=
      O_lhom_ext fun n => by
        rw [LinearMap.zero_apply]
        change TensorProduct.lid ℚ O ((TangentLieAlgebra.toDual ℚ Gm X).rTensor O
          (conjCoaction (T n))) = 0
        rw [conjCoaction_Gm, LinearMap.rTensor_tmul, ← T_zero, h1, TensorProduct.zero_tmul,
          map_zero]
    rw [h0]
    simp

end Torus

section GL2

open GLTwoExample DualPoissonGL2

/-- The dual Poisson–Lie group of `GL₂` for the standard r-matrix (Ganev–Jordan–Safronov,
Example 2.4): the pairs of an upper and a lower triangular matrix with inverse diagonals. -/
def dualGL2 : DualPoissonLieGroup GL2 rStd where
  isClassicalYangBaxter := isClassicalYangBaxter_rStd
  isInvariantPairing := isInvariantPairing_rStd
  isAdInvariant := isAdInvariant_rStd
  ideal := DualPoissonGL2.ideal
  lie_iff := DualPoissonGL2.lie_iff
  poisson := exists_bracket.choose
  linearPart := ⟨differential, dual_differential, fun f g h hfg => by
    have h1 := quotientDifferential_bracket exists_bracket.choose_spec (Ideal.Quotient.mk _ f)
      (Ideal.Quotient.mk _ g)
    rw [hfg] at h1
    exact h1⟩

/-- The pairs of an upper and a lower triangular matrix with inverse diagonals are a dual
Poisson–Lie group of `GL₂`.  Its Poisson bracket is not zero: for the entries `a`, `b` of the first
row of the upper triangular matrix, `{a, b} = -½ a b`. -/
theorem exists_dualPoissonLieGroup_triangular : ∃ D : DualPoissonLieGroup GL2 rStd,
    D.ideal = Ideal.span (IsGLTwo.equations u) ∧
      D.poisson.bracket (Ideal.Quotient.mk D.ideal (u 0 0 ⊗ₜ 1))
        (Ideal.Quotient.mk D.ideal (u 0 1 ⊗ₜ 1)) =
          Ideal.Quotient.mk D.ideal (-(1 / 2 : ℚ) • (u 0 0 * u 0 1) ⊗ₜ 1) := by
  let q := Ideal.Quotient.mkₐ ℚ DualPoissonGL2.ideal
  have h : q (-(1 / 2 : ℚ) • (u 0 0 * u 0 1) ⊗ₜ 1) =
      -(algebraMap ℚ _ (1 / 2) * (q (u 0 0 ⊗ₜ 1) * q (u 0 1 ⊗ₜ 1))) := by
    rw [← q.commutes, ← map_mul, ← map_mul, ← map_neg, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, neg_smul, Algebra.smul_def]
  exact ⟨dualGL2, rfl, exists_bracket.choose_spec.a_b.trans h.symm⟩

end GL2

end

end ComplementaryLemmas.DualGroupSanity
