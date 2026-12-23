import Mathlib.RingTheory.PowerSeries.Inverse
import Canon.DrinfeldCategory.Associator
import Canon.Lemmas.Associator.DegreeTwo
import Canon.Lemmas.DrinfeldCategory.AssociatorBridge
import Canon.Lemmas.DrinfeldCategory.AssociatorDescent
import Canon.Lemmas.DrinfeldCategory.AssociatorEval
import Canon.Lemmas.DrinfeldCategory.AssociatorTwistBetween
import Canon.Lemmas.DrinfeldCategory.Braided
import Canon.Lemmas.DrinfeldCategory.ConstantTwist
import Canon.Lemmas.Lie.TensorPower
import Canon.Lemmas.StrandChord.AssociatorDegreeOne
import Canon.Lemmas.StrandChord.LieWeight.Braid
import Canon.Lemmas.StrandChord.TwistInduction
import Canon.Lie.InvariantTensor.Sanity
import Canon.Lie.KZAssociator

/-!
# Tests for `LieAlgebra.IsDrinfeldAssociator`

* Consequences of the definition: a Drinfeld associator is invertible, the associativity
  constraint of its structure is the action of the series itself (the default of
  `TopologicallyFreeLieModule.drinfeldStruct` is not used), the braiding is the exchange of
  factors composed with the action of `exp(ℏ t / 2)` for the tensor `t` itself (the default of
  `TopologicallyFreeLieModule.braidHom` is not used), and the coefficient of `ℏ²` vanishes
  when the Lie algebra is abelian.
* Examples: for the tensor `t = 0` the series `1` is a Drinfeld associator; so it is for every
  symmetric tensor of an abelian Lie algebra, where the braiding `exp(ℏ t / 2)` is not the
  exchange of factors.
* Non-examples: the series `0` and `1 + ℏ` are never Drinfeld associators; a tensor that is not
  symmetric has no Drinfeld associator, even over an abelian Lie algebra; and for the Casimir
  tensor of `𝔤𝔩₂` the series `1` is not one, because `t₁₂` and `t₂₃` do not commute.
* The Knizhnik–Zamolodchikov associator: for a complex Lie algebra with a symmetric invariant
  tensor `t` the series `Φ_KZ(ℏ t₁₂, ℏ t₂₃)` is a Drinfeld associator; over a commutative
  `ℚ`-algebra every symmetric invariant tensor has a Drinfeld associator, and for the Casimir
  tensor of `𝔤𝔩₂` there is one and none is `1` modulo `ℏ³`.
* The relations in the tensor powers of `U(g)`, when `U(g)` is free over the ground ring and `t`
  is symmetric and invariant: the counit applied in any factor sends a Drinfeld associator to `1`,
  its inverse is `Φ^{321}`, and it satisfies the hexagon relation
  `Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂` with `R = exp(ℏ t / 2)`.
* Twisting: the twist of a Drinfeld associator by an invertible symmetric invariant series of
  `U(g)^{⊗ 2}` that is `1` modulo `ℏ³` and is sent to `1` by the counits is a Drinfeld associator.
* Links: an associator in two free variables gives a Drinfeld associator for every symmetric
  invariant tensor, and so do the weights of an associator of chord diagrams.
-/

namespace LieAlgebra

open CategoryTheory MonoidalCategory
open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing

section Consequences

variable {k : Type} [CommRing k] [Algebra ℚ k] {g : Type} [LieRing g] [LieAlgebra k g]

/-- A Drinfeld associator is an invertible series. -/
theorem IsDrinfeldAssociator.isUnit {t : g ⊗[k] g}
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : IsDrinfeldAssociator k g t Φ) : IsUnit Φ := by
  rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    h.coeff_zero]
  exact isUnit_one

/-- For a Drinfeld associator `Φ` the series used for the associativity constraint is `Φ`
itself. -/
theorem IsDrinfeldAssociator.assocUnit_eq {t : g ⊗[k] g}
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : IsDrinfeldAssociator k g t Φ) :
    (TopologicallyFreeLieModule.assocUnit Φ :
      PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) = Φ :=
  TopologicallyFreeLieModule.assocUnit_of_isUnit h.isUnit h.invariant

/-- A Drinfeld associator makes the category of topologically free modules a monoidal category
in which the associativity constraint `(U ⊗ V) ⊗ W → U ⊗ (V ⊗ W)` is the reassociation followed by
the action of `Φ`, and the braiding is the exchange of factors composed with the action of
`exp(ℏ t / 2)`. -/
theorem IsDrinfeldAssociator.exists_associator_hom_eq {t : g ⊗[k] g}
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : IsDrinfeldAssociator k g t Φ) :
    ∃ (M : MonoidalCategory (TopologicallyFreeLieModule k g))
      (B : @BraidedCategory (TopologicallyFreeLieModule k g) _ M),
      (∀ X Y Z : TopologicallyFreeLieModule k g,
        HEq (@MonoidalCategoryStruct.associator _ _ M.toMonoidalCategoryStruct X Y Z).hom.1
          (FormalHom.comp
            (FormalHom.ofSeries (TopologicallyFreeLieModule.actSeries₃ X Y Z Φ))
            (FormalHom.const (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap))) ∧
      ∀ X Y : TopologicallyFreeLieModule k g,
        HEq (@BraidedCategory.braiding (TopologicallyFreeLieModule k g) _ M B X Y).hom
          (TopologicallyFreeLieModule.braidHom k g t X Y) := by
  obtain ⟨M, B, hM, hB⟩ := h.braided
  replace hM := hM.struct
  refine ⟨M, B, fun X Y Z => ?_, hB⟩
  obtain ⟨toStruct, _⟩ := M
  subst hM
  change HEq (TopologicallyFreeLieModule.assocSeries Φ X Y Z) _
  rw [TopologicallyFreeLieModule.assocSeries, h.assocUnit_eq]

/-- The braiding of a Drinfeld associator of `(g, t)` is the exchange of the two factors composed
with the action of `exp(ℏ t / 2)`, for the tensor `t` itself: as `t` is invariant, no default
enters. -/
theorem IsDrinfeldAssociator.exists_braiding_hom_val_eq {t : g ⊗[k] g}
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : IsDrinfeldAssociator k g t Φ) :
    ∃ (M : MonoidalCategory (TopologicallyFreeLieModule k g))
      (B : @BraidedCategory (TopologicallyFreeLieModule k g) _ M),
      M.toMonoidalCategoryStruct = TopologicallyFreeLieModule.drinfeldStruct k g Φ ∧
      ∀ X Y : TopologicallyFreeLieModule k g,
        HEq (@BraidedCategory.braiding (TopologicallyFreeLieModule k g) _ M B X Y).hom.1
          (FormalHom.comp (FormalHom.const (TensorProduct.comm k X.V Y.V).toLinearMap)
            (FormalHom.ofSeries (TopologicallyFreeLieModule.actSeries₂ X Y
              (UniversalEnvelopingAlgebra.expHalf k g t)))) := by
  obtain ⟨M, B, hM, hB⟩ := h.braided
  replace hM := hM.struct
  refine ⟨M, B, hM, fun X Y => ?_⟩
  obtain ⟨toStruct, _⟩ := M
  subst hM
  have h1 := eq_of_heq (hB X Y)
  rw [h1]
  change HEq (TopologicallyFreeLieModule.braidHom k g t X Y).1 _
  rw [TopologicallyFreeLieModule.braidHom_val, TopologicallyFreeLieModule.braidSeries,
    TopologicallyFreeLieModule.braidTensor_of_invariant h.symmInvariant.2]
  exact HEq.rfl

/-- When the Lie algebra is abelian, the coefficient of `ℏ²` in a Drinfeld associator is `0`. -/
theorem IsDrinfeldAssociator.coeff_two_eq_zero_of_isLieAbelian [IsLieAbelian g] {t : g ⊗[k] g}
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : IsDrinfeldAssociator k g t Φ) : PowerSeries.coeff 2 Φ = 0 := by
  rw [h.coeff_two, (UniversalEnvelopingAlgebra.commute_of_isLieAbelian _ _).eq, sub_self,
    smul_zero]

end Consequences

section Examples

variable {k : Type} [CommRing k] [Algebra ℚ k] {g : Type} [LieRing g] [LieAlgebra k g]

/-- For the tensor `t = 0`, the series `1` is a Drinfeld associator: the braided monoidal
category is the one of topologically free modules with the reassociation as associativity
constraint and the exchange of factors as braiding. -/
theorem isDrinfeldAssociator_zero_one :
    IsDrinfeldAssociator k g 0
      (1 : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) := by
  refine ⟨isSymmInvariantTensor_zero, fun n => ?_, by simp, by simp, by simp, by simp,
    let ⟨M, B, hM, hB⟩ := TopologicallyFreeLieModule.exists_braidedCategory_one_zero (k := k)
      (g := g)
    ⟨M, B, TopologicallyFreeLieModule.IsDrinfeldMonoidal.of_struct isUnit_one
      TopologicallyFreeLieModule.coeff_one_mem_invariants (by simp) (by simp) hM, hB⟩⟩
  rw [PowerSeries.coeff_one]
  split_ifs
  · exact Subalgebra.one_mem _
  · exact Subalgebra.zero_mem _

/-- For an abelian Lie algebra and any symmetric tensor `t`, the series `1` is a Drinfeld
associator: the legs of `t` commute, so that `[t₁₂, t₂₃] = 0`, and the exchange of factors
composed with the action of `exp(ℏ t / 2)` satisfies the two hexagon identities for the
reassociation, because `(id ⊗ Δ)(R) = R₁₃ R₁₂` and `(Δ ⊗ id)(R) = R₁₃ R₂₃` for
`R = exp(ℏ t / 2)`. -/
theorem isDrinfeldAssociator_one_of_isLieAbelian [IsLieAbelian g] {t : g ⊗[k] g}
    (ht : TensorProduct.comm k g g t = t) :
    IsDrinfeldAssociator k g t
      (1 : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) := by
  refine ⟨(isSymmInvariantTensor_iff_of_isLieAbelian t).2 ht, fun n => ?_, by simp, by simp, ?_,
    by simp,
    let ⟨M, B, hM, hB⟩ := TopologicallyFreeLieModule.exists_braidedCategory_one_of_isLieAbelian t
    ⟨M, B, TopologicallyFreeLieModule.IsDrinfeldMonoidal.of_struct isUnit_one
      TopologicallyFreeLieModule.coeff_one_mem_invariants (by simp) (by simp) hM, hB⟩⟩
  · rw [PowerSeries.coeff_one]
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _
  · rw [PowerSeries.coeff_one, if_neg (by decide),
      (UniversalEnvelopingAlgebra.commute_of_isLieAbelian _ _).eq, sub_self, smul_zero]

/-- A Drinfeld associator with a braiding that is not the exchange of factors: for the
one-dimensional Lie algebra `ℚ` and the tensor `1 ⊗ 1`, the series `1` is a Drinfeld
associator. -/
theorem isDrinfeldAssociator_rat_tmul_one :
    IsDrinfeldAssociator ℚ ℚ ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ))
      (1 : PowerSeries (⨂[ℚ] (_ : Fin 3), UniversalEnvelopingAlgebra ℚ ℚ)) :=
  have : IsLieAbelian ℚ := isMulCommutative_iff_isLieAbelian.1 inferInstance
  isDrinfeldAssociator_one_of_isLieAbelian (TensorProduct.comm_tmul ℚ ℚ ℚ 1 1)

/-- A tensor that is not symmetric has no Drinfeld associator: in the abelian Lie algebra
`ℚ × ℚ` the tensor `e₁ ⊗ e₂` is invariant and the series `1` satisfies every condition on the
series, but no series is a Drinfeld associator of `e₁ ⊗ e₂`. -/
theorem not_isDrinfeldAssociator_of_not_symm
    (Φ : PowerSeries (⨂[ℚ] (_ : Fin 3), UniversalEnvelopingAlgebra ℚ (ℚ × ℚ))) :
    ¬ IsDrinfeldAssociator ℚ (ℚ × ℚ) (((1 : ℚ), (0 : ℚ)) ⊗ₜ[ℚ] ((0 : ℚ), (1 : ℚ))) Φ := by
  intro h
  have h1 := congrArg (TensorProduct.lift
    ((LinearMap.mul ℚ ℚ).compl₁₂ (LinearMap.fst ℚ ℚ ℚ) (LinearMap.snd ℚ ℚ ℚ))) h.symmInvariant.1
  simp at h1

omit [Algebra ℚ k] in
/-- The third tensor power of the enveloping algebra is not the zero ring when `k` is not. -/
theorem nontrivial_tensorPower_three [Nontrivial k] :
    Nontrivial (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have h2 := congrArg (UniversalEnvelopingAlgebra.tensorChar 3
    (fun _ => (0 : g →ₗ[k] k)) (fun _ _ _ => rfl)) h
  rw [map_one, map_zero] at h2
  exact one_ne_zero h2

/-- The series `0` is not a Drinfeld associator, whatever the tensor. -/
theorem not_isDrinfeldAssociator_zero [Nontrivial k] (t : g ⊗[k] g) :
    ¬ IsDrinfeldAssociator k g t
      (0 : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) := by
  intro h
  have : Nontrivial (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :=
    nontrivial_tensorPower_three
  have h0 := h.coeff_zero
  rw [map_zero] at h0
  exact zero_ne_one h0

/-- The series `1 + ℏ` is not a Drinfeld associator, whatever the tensor: the coefficient of
`ℏ` in a Drinfeld associator vanishes. -/
theorem not_isDrinfeldAssociator_one_add_X [Nontrivial k] (t : g ⊗[k] g) :
    ¬ IsDrinfeldAssociator k g t
      (1 + PowerSeries.X : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) := by
  intro h
  have : Nontrivial (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g) :=
    nontrivial_tensorPower_three
  have h1 := h.coeff_one
  rw [map_add, PowerSeries.coeff_one_X, PowerSeries.coeff_one, if_neg one_ne_zero, zero_add] at h1
  exact one_ne_zero h1

/-- For the Casimir tensor `t = ∑ E_{ij} ⊗ E_{ji}` of `𝔤𝔩₂` the elements `t₁₂` and `t₂₃` of
`U(𝔤𝔩₂)^{⊗ 3}` do not commute, as one sees on the tensor cube of the defining representation,
where they act as the exchange of the first two, respectively the last two, factors. -/
theorem legPair_mul_legPair_sub_ne_zero_gl_two :
    UniversalEnvelopingAlgebra.legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 0 1
          (∑ i : Fin 2, ∑ j : Fin 2,
            Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ)) *
        UniversalEnvelopingAlgebra.legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 1 2
          (∑ i : Fin 2, ∑ j : Fin 2,
            Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ)) -
      UniversalEnvelopingAlgebra.legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 1 2
          (∑ i : Fin 2, ∑ j : Fin 2,
            Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ)) *
        UniversalEnvelopingAlgebra.legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 0 1
          (∑ i : Fin 2, ∑ j : Fin 2,
            Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ)) ≠ 0 := by
  intro h3
  have h01 : ∀ a b : Matrix (Fin 2) (Fin 2) ℚ,
      UniversalEnvelopingAlgebra.tensorRep₃ (UniversalEnvelopingAlgebra.lift ℚ
          (LieHom.id : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) ℚ))
        (UniversalEnvelopingAlgebra.legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 0 1 (a ⊗ₜ[ℚ] b)) =
        a ⊗ₜ[ℚ] (b ⊗ₜ[ℚ] 1) := by
    intro a b
    simp [UniversalEnvelopingAlgebra.legPair, UniversalEnvelopingAlgebra.tensorRep₃_legι_zero,
      UniversalEnvelopingAlgebra.tensorRep₃_legι_one, Algebra.TensorProduct.tmul_mul_tmul]
  have h12 : ∀ a b : Matrix (Fin 2) (Fin 2) ℚ,
      UniversalEnvelopingAlgebra.tensorRep₃ (UniversalEnvelopingAlgebra.lift ℚ
          (LieHom.id : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) ℚ))
        (UniversalEnvelopingAlgebra.legPair ℚ (Matrix (Fin 2) (Fin 2) ℚ) 3 1 2 (a ⊗ₜ[ℚ] b)) =
        1 ⊗ₜ[ℚ] (a ⊗ₜ[ℚ] b) := by
    intro a b
    simp [UniversalEnvelopingAlgebra.legPair, UniversalEnvelopingAlgebra.tensorRep₃_legι_one,
      UniversalEnvelopingAlgebra.tensorRep₃_legι_two, Algebra.TensorProduct.tmul_mul_tmul]
  have h4 := congrArg
    (fun z => (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℚ ℚ 0 1)
      (LinearMap.mul' ℚ ℚ ∘ₗ TensorProduct.map (Matrix.entryLinearMap ℚ ℚ 1 1)
        (Matrix.entryLinearMap ℚ ℚ 1 0)))
      (UniversalEnvelopingAlgebra.tensorRep₃ (UniversalEnvelopingAlgebra.lift ℚ
        (LieHom.id : Matrix (Fin 2) (Fin 2) ℚ →ₗ⁅ℚ⁆ Matrix (Fin 2) (Fin 2) ℚ)) z)) h3
  simp only [Fin.sum_univ_two, map_add, map_sub, map_mul, h01, h12, add_mul, mul_add,
    Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, LinearMap.comp_apply,
    TensorProduct.map_tmul, LinearMap.mul'_apply, Matrix.entryLinearMap_apply, map_zero] at h4
  simp [Matrix.mul_apply, Matrix.single_apply] at h4

/-- The coefficient of `ℏ²` of a Drinfeld associator of `𝔤𝔩₂` with its Casimir tensor
`∑ E_{ij} ⊗ E_{ji}` is not `0`. -/
theorem IsDrinfeldAssociator.coeff_two_ne_zero_gl_two
    {Φ : PowerSeries (⨂[ℚ] (_ : Fin 3), UniversalEnvelopingAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ))}
    (h : IsDrinfeldAssociator ℚ (Matrix (Fin 2) (Fin 2) ℚ)
      (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ)) Φ) :
    PowerSeries.coeff 2 Φ ≠ 0 := by
  intro h2
  have h3 := h.coeff_two
  rw [h2, eq_comm, smul_eq_zero] at h3
  exact legPair_mul_legPair_sub_ne_zero_gl_two (h3.resolve_left (by norm_num))

/-- For the Casimir tensor `∑ E_{ij} ⊗ E_{ji}` of `𝔤𝔩₂` the series `1` is not a Drinfeld
associator: its coefficient of `ℏ²` is `0`, whereas `t₁₂` and `t₂₃` do not commute. -/
theorem not_isDrinfeldAssociator_gl_two_one :
    ¬ IsDrinfeldAssociator ℚ (Matrix (Fin 2) (Fin 2) ℚ)
      (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ))
      (1 : PowerSeries (⨂[ℚ] (_ : Fin 3),
        UniversalEnvelopingAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ))) := fun h =>
  h.coeff_two_ne_zero_gl_two (by rw [PowerSeries.coeff_one, if_neg (by decide)])

end Examples

section ConstantTwist

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- A non-example that is braided: over the dual numbers, the twist of the series `1` by a
constant symmetric twist of the one-dimensional Lie algebra satisfies the pentagon relation and
gives, with the exchange of factors, a braided monoidal category, and its coefficients of `ℏ`
and `ℏ²` are `0`; it is not a Drinfeld associator of the tensor `0`, as it is not `1` modulo
`ℏ`. -/
theorem not_isDrinfeldAssociator_constantTwistAssociator :
    ¬ IsDrinfeldAssociator (DualNumber ℚ) (DualNumber ℚ) 0
      (UniversalEnvelopingAlgebra.constantTwistAssociator (DualNumber ℚ) (DualNumber ℚ)
        (DualNumber.eps_mul_eps (R := ℚ)) 1) := fun h =>
  UniversalEnvelopingAlgebra.coeff_zero_constantTwistAssociator_ne_one h.coeff_zero

end ConstantTwist

section KnizhnikZamolodchikov

open UniversalEnvelopingAlgebra

/-- Over a commutative `ℂ`-algebra `K`, the series `Φ_KZ(ℏ t₁₂, ℏ t₂₃)` of a Lie algebra with a
symmetric invariant tensor `t` is a Drinfeld associator of `(g, t)`. -/
theorem isDrinfeldAssociator_kzSeries {K : Type} [CommRing K] [Algebra ℂ K] [Algebra ℚ K]
    {g : Type} [LieRing g] [LieAlgebra K g] {t : g ⊗[K] g} (ht : IsSymmInvariantTensor K t) :
    IsDrinfeldAssociator K g t (kzSeries K g t) :=
  (isAlgAssociator_kzSeries K g ht).isDrinfeldAssociator ht (coeff_one_kzSeries K g t)
    (coeff_two_kzSeries K g t)

/-- The Knizhnik–Zamolodchikov associator `Φ_KZ(ℏ t₁₂, ℏ t₂₃)` of a complex Lie algebra with a
symmetric invariant tensor `t` is a Drinfeld associator of `(g, t)`. -/
theorem isDrinfeldAssociator_kzAssociator {g : Type} [LieRing g] [LieAlgebra ℂ g]
    {t : g ⊗[ℂ] g} (ht : IsSymmInvariantTensor ℂ t) :
    IsDrinfeldAssociator ℂ g t (kzAssociator g t) :=
  isDrinfeldAssociator_kzSeries ht

variable {k : Type} [CommRing k] [Algebra ℚ k] {g : Type} [LieRing g] [LieAlgebra k g]

/-- A Lie algebra over a commutative `ℚ`-algebra with a symmetric invariant tensor `t` has a
Drinfeld associator: the descent to `k` of the Knizhnik–Zamolodchikov associator of the
extension of scalars to `k ⊗ ℂ`. -/
theorem isDrinfeldAssociator_ratAssociator {t : g ⊗[k] g} (ht : IsSymmInvariantTensor k t) :
    IsDrinfeldAssociator k g t (ratAssociator k g t) :=
  (isAlgAssociator_ratAssociator k g ht).isDrinfeldAssociator ht (coeff_one_ratAssociator k g t)
    (coeff_two_ratAssociator k g t)

/-- The Lie algebra `𝔤𝔩₂` over `ℚ` with its Casimir tensor `∑ E_{ij} ⊗ E_{ji}` has a Drinfeld
associator, and its coefficient of `ℏ²` is not `0`: the associativity constraint is not the
reassociation of the tensor factors. -/
theorem exists_isDrinfeldAssociator_gl_two :
    ∃ Φ : PowerSeries (⨂[ℚ] (_ : Fin 3), UniversalEnvelopingAlgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ)),
      IsDrinfeldAssociator ℚ (Matrix (Fin 2) (Fin 2) ℚ)
        (∑ i : Fin 2, ∑ j : Fin 2, Matrix.single i j (1 : ℚ) ⊗ₜ[ℚ] Matrix.single j i (1 : ℚ)) Φ ∧
      PowerSeries.coeff 2 Φ ≠ 0 :=
  have h := isDrinfeldAssociator_ratAssociator
    (isSymmInvariantTensor_sum_single_tmul_single (Fin 2) ℚ)
  ⟨_, h, h.coeff_two_ne_zero_gl_two⟩

end KnizhnikZamolodchikov

section Relations

open UniversalEnvelopingAlgebra

variable {k : Type} [CommRing k] [Algebra ℚ k] {g : Type} [LieRing g] [LieAlgebra k g]
  [Module.Free k (UniversalEnvelopingAlgebra k g)]

/-- The counit applied in any of the three factors sends a Drinfeld associator of a symmetric
invariant tensor to `1`, when `U(g)` is free over `k`. -/
theorem IsDrinfeldAssociator.map_counitAt {t : g ⊗[k] g} (ht : IsSymmInvariantTensor k t)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : IsDrinfeldAssociator k g t Φ) (i : Fin 3) :
    PowerSeries.map (counitAt k g i).toRingHom Φ = 1 :=
  (h.isAlgAssociator ht).counit i

/-- The inverse of a Drinfeld associator `Φ` of a symmetric invariant tensor is `Φ^{321}`, the
series `Φ` with its three tensor factors in the opposite order, when `U(g)` is free over `k`. -/
theorem IsDrinfeldAssociator.mul_map_legs_rev {t : g ⊗[k] g} (ht : IsSymmInvariantTensor k t)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : IsDrinfeldAssociator k g t Φ) :
    Φ * PowerSeries.map (legs k g (Fin.revPerm : Equiv.Perm (Fin 3)).toEmbedding).toRingHom Φ =
      1 := by
  have e : legs k g (Fin.revPerm : Equiv.Perm (Fin 3)).toEmbedding =
      tensorPowerMap k g (![some 2, some 1, some 0] : Fin 3 → Option (Fin 3)) :=
    legs_eq_pull k g _ _ (by decide)
  rw [e]
  exact (h.isAlgAssociator ht).mul_swap

/-- A Drinfeld associator `Φ` of a symmetric invariant tensor `t` satisfies the hexagon relation
`Φ^{231} · (id ⊗ Δ)(R) · Φ = R₁₃ · Φ^{213} · R₁₂` in `U(g)^{⊗ 3}[[ℏ]]`, with `R = exp(ℏ t / 2)`,
when `U(g)` is free over `k`; here `Φ^{231}` has the first factor of `Φ` in the second place, the
second in the third place and the third in the first place, and `Φ^{213}` is `Φ` with its first
two factors exchanged. -/
theorem IsDrinfeldAssociator.hexagon {t : g ⊗[k] g} (ht : IsSymmInvariantTensor k t)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : IsDrinfeldAssociator k g t Φ) :
    PowerSeries.map (legs k g (finRotate 3).toEmbedding).toRingHom Φ *
        PowerSeries.map (comulAt k g 1).toRingHom (expHalf k g t) * Φ =
      PowerSeries.map (legs k g (Fin.succAboveEmb 1)).toRingHom (expHalf k g t) *
        PowerSeries.map (legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding).toRingHom Φ *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom (expHalf k g t) := by
  have e₁ : legs k g (finRotate 3).toEmbedding =
      tensorPowerMap k g (![some 2, some 0, some 1] : Fin 3 → Option (Fin 3)) :=
    legs_eq_pull k g _ _ (by decide)
  have e₂ : legs k g (Equiv.swap (0 : Fin 3) 1).toEmbedding =
      tensorPowerMap k g (![some 1, some 0, some 2] : Fin 3 → Option (Fin 3)) :=
    legs_eq_pull k g _ _ (by decide)
  rw [e₁, e₂]
  exact (h.isAlgAssociator ht).hexagon

/-- The twist of a Drinfeld associator of a symmetric invariant tensor by the inverse of an
invertible series `F` of `U(g)^{⊗ 2}` is a Drinfeld associator of the same tensor, when `F` has
invariant coefficients, is `1` modulo `ℏ³`, is unchanged by the exchange of its two factors, and
is sent to `1` by the counit applied in either factor, and `U(g)` is free over `k`. -/
theorem IsDrinfeldAssociator.twistedAssociator {t : g ⊗[k] g} (ht : IsSymmInvariantTensor k t)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (h : IsDrinfeldAssociator k g t Φ)
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hinv : ∀ n, PowerSeries.coeff n
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2)
    (h0 : PowerSeries.coeff 0
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1)
    (h1 : PowerSeries.coeff 1
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 0)
    (h2 : PowerSeries.coeff 2
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 0)
    (hsym : PowerSeries.map (legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding).toRingHom
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = F)
    (hcounit : ∀ i : Fin 2, PowerSeries.map (counitAt k g i).toRingHom
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1) :
    IsDrinfeldAssociator k g t (UniversalEnvelopingAlgebra.twistedAssociator k g F⁻¹ Φ) := by
  have e : legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding =
      tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) :=
    legs_eq_pull k g _ _ (by decide)
  rw [e] at hsym
  have hF : PowerSeries.EqBelow 3
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
      ((1 : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
    intro d hd
    rw [Units.val_one, PowerSeries.coeff_one]
    interval_cases d
    · rw [h0, if_pos rfl]
    · rw [h1, if_neg one_ne_zero]
    · rw [h2, if_neg (by decide)]
  have hΦ := eqBelow_twistedAssociator k g hF Φ
  rw [inv_one, twistedAssociator_one] at hΦ
  refine ((h.isAlgAssociator ht).twistedAssociator k g ht F hinv h0 hsym
      hcounit).isDrinfeldAssociator ht ?_ ?_
  · rw [hΦ 1 (by norm_num), h.coeff_one]
  · rw [hΦ 2 (by norm_num), h.coeff_two]

end Relations

section Links

open UniversalEnvelopingAlgebra StrandChord

/-- Link. Over a field of characteristic zero every Drinfeld associator `Φ(A, B)` in two free
variables, with parameter `1`, gives a Drinfeld associator `Φ(ℏ t₁₂, ℏ t₂₃)` of every Lie algebra
with a symmetric invariant tensor `t`. -/
theorem isDrinfeldAssociator_eval {K : Type} [Field K] [Algebra ℚ K] {g : Type} [LieRing g]
    [LieAlgebra K g] {Φ : GradedCompletion (FreeAlgebra.gradedPart K (Fin 2))}
    (hΦ : Associator.IsDrinfeldAssociator (1 : K) Φ) {t : g ⊗[K] g}
    (ht : IsSymmInvariantTensor K t) :
    IsDrinfeldAssociator K g t
      (Associator.eval Φ (legPair K g 3 0 1 t) (legPair K g 3 1 2 t)) := by
  refine (hΦ.isAlgAssociator_eval ht).isDrinfeldAssociator ht ?_ ?_
  · rw [Associator.coeff_eval, hΦ.component_one, map_zero]
  · rw [Associator.coeff_eval, hΦ.component_two]
    simp

/-- Link. The weights of an associator of chord diagrams whose term of degree two is
`[t₁₂, t₂₃] / 24` are a Drinfeld associator, if they are invariant: the chord `t_ij` becomes the
tensor `∑ b_a ⊗ b_a` in the factors `i` and `j`. -/
theorem isDrinfeldAssociator_lieWeightSeries {K : Type} [CommRing K] [Algebra ℚ K] {g : Type}
    [LieRing g] [LieAlgebra K g] {n : ℕ} {b : Fin n → g}
    (hb : Raw.IsInvariantFamily K fun a => UniversalEnvelopingAlgebra.ι K (b a))
    (ht : IsSymmInvariantTensor K (∑ a, b a ⊗ₜ[K] b a))
    {Φ : CompletedChordAlgebra K (Fin 3)} (hΦ : IsAssociator K Φ)
    (hΦ₂ : GradedCompletion.component (ChordAlgebra.degreePart K (Fin 3)) 2 Φ =
      algebraMap ℚ K (1 / 24) •
        (ChordAlgebra.of K (Fin 3) (Diagram.chord 0 1) *
            ChordAlgebra.of K (Fin 3) (Diagram.chord 1 2) -
          ChordAlgebra.of K (Fin 3) (Diagram.chord 1 2) *
            ChordAlgebra.of K (Fin 3) (Diagram.chord 0 1)))
    (hinv : ∀ d, PowerSeries.coeff d (CompletedChordAlgebra.lieWeightSeries K hb Φ) ∈
      invariants K g 3) :
    IsDrinfeldAssociator K g (∑ a, b a ⊗ₜ[K] b a)
      (CompletedChordAlgebra.lieWeightSeries K hb Φ) := by
  have hchord {i j : Fin 3} (hij : i ≠ j) : ChordAlgebra.lieWeight K hb
      (ChordAlgebra.of K (Fin 3) (Diagram.chord i j)) = legPair K g 3 i j (∑ a, b a ⊗ₜ[K] b a) := by
    rw [ChordAlgebra.lieWeight_chord hb hij, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [legPair_tmul, ← legAt_fin, ← legAt_fin, legAt_apply, legAt_apply,
      PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
      MonoidHom.mulSingle_apply, MonoidHom.mulSingle_apply, PiTensorProduct.tprod_mul_tprod]
    refine congrArg _ (funext fun s => ?_)
    simp only [Function.update_apply, Pi.mul_apply, Pi.mulSingle_apply]
    split_ifs with h1 h2 <;> simp_all
  have hR {i j : Fin 3} (hij : i ≠ j) : CompletedChordAlgebra.lieWeightSeries K hb
      (CompletedChordAlgebra.rMatrix K i j).val =
        PowerSeries.halfExp K (legPair K g 3 i j (∑ a, b a ⊗ₜ[K] b a)) := by
    rw [← hchord hij]
    exact (congrArg (PowerSeries.map (ChordAlgebra.lieWeight K hb).toRingHom)
      (CompletedChordAlgebra.coe_rMatrix (R := K) i j)).trans (PowerSeries.map_halfExp K _ _)
  have hW {m : ℕ} (f : Fin m → Option (Fin 3)) :
      PowerSeries.map (UniversalEnvelopingAlgebra.pull K g f).toRingHom
        (CompletedChordAlgebra.lieWeightSeries K hb Φ) =
          CompletedChordAlgebra.lieWeightSeries K hb (CompletedChordAlgebra.pull K f Φ) :=
    (CompletedChordAlgebra.lieWeightSeries_pull hb f Φ).symm
  have hσ (σ : Equiv.Perm (Fin 3)) {f : Fin 3 → Option (Fin 3)} (hf : ∀ a, f a = some (σ.symm a)) :
      PowerSeries.map (tensorPowerMap K g f).toRingHom
        (CompletedChordAlgebra.lieWeightSeries K hb Φ) =
          CompletedChordAlgebra.lieWeightSeries K hb (CompletedChordAlgebra.permute K σ Φ) := by
    rw [← pull_fin, hW, funext hf, CompletedChordAlgebra.permute]
  have h0 : PowerSeries.coeff 0 (CompletedChordAlgebra.lieWeightSeries K hb Φ) = 1 := by
    rw [CompletedChordAlgebra.coeff_lieWeightSeries, hΦ.component_zero, map_one]
  refine IsAlgAssociator.isDrinfeldAssociator ht ⟨hinv, h0, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_
  · intro i
    refine (hW _).trans ((congrArg (CompletedChordAlgebra.lieWeightSeries K hb) ?_).trans
      (map_one _))
    fin_cases i
    exacts [hΦ.delete_zero, hΦ.delete_one, hΦ.delete_two]
  · rw [hσ (Equiv.swap 0 2) (by decide), ← map_mul, hΦ.mul_permute, map_one]
  · rw [hσ (Equiv.swap 0 2) (by decide), ← map_mul, hΦ.permute_mul, map_one]
  · rw [legs_eq_pull K g (Fin.succEmb 3) (Fin.insertNth 0 none some) (by decide),
      legs_eq_pull K g Fin.castSuccEmb (Fin.insertNth 3 none some) (by decide), comulAt_eq_pull,
      comulAt_eq_pull, comulAt_eq_pull, hW, hW, hW, hW, hW, ← map_mul, ← map_mul, ← map_mul]
    exact congrArg _ hΦ.pentagon
  · rw [hσ (finRotate 3) (by decide), hσ (Equiv.swap 0 1) (by decide), map_legs_expHalf,
      map_legs_expHalf]
    have h := congrArg (CompletedChordAlgebra.lieWeightSeries K hb) hΦ.hexagon
    rw [map_mul, map_mul, map_mul, map_mul, hR (by decide), hR (by decide),
      CompletedChordAlgebra.double, CompletedChordAlgebra.lieWeightSeries_pull,
      CompletedChordAlgebra.lieWeightSeries_rMatrix] at h
    exact h
  · rw [CompletedChordAlgebra.coeff_lieWeightSeries, hΦ.component_one_eq_zero, map_zero]
  · rw [CompletedChordAlgebra.coeff_lieWeightSeries, hΦ₂, map_smul, map_sub, map_mul, map_mul,
      hchord (by decide), hchord (by decide)]

end Links

end LieAlgebra
