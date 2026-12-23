import Canon.AlgebraicTopology.TQFT.FiniteGauge.StandardCoalgebra
import Canon.Lemmas.FiniteGauge.CircleCoalgebra

/-!
# The standard coalgebra of the circle is a unitary coalgebra

The structure maps of `DijkgraafWitten.lineBundleCoalgebra Γ K` are the coproduct, the counit and
the conjugation of the sections of the multiplicative line bundle `K`, carried to the space
`K.L2Sections`.  The laws proved for sections in `Canon.Lemmas.FiniteGauge.CircleCoalgebra` give
the laws of a coalgebra (`DijkgraafWitten.lineBundleCoalgebra.coalgebra`) and of a unitary
coalgebra with antiinvolution (`DijkgraafWitten.lineBundleCoalgebra.unitaryStructure`).  For the
circle line bundle of a cocycle these are the laws of the standard coalgebra
(`DijkgraafWitten.standardCoalgebra.coalgebra`,
`DijkgraafWitten.standardCoalgebra.unitaryStructure`).
-/

universe u w

noncomputable section

namespace DijkgraafWitten

open CategoryTheory
open scoped TensorProduct

variable (Γ : Type u) [Group Γ] (K : Groupoid.MultiplicativeLineBundle.{u, u, w} (ConjGroupoid Γ))

section Maps

variable [Fintype Γ] [DecidableEq Γ]

/-- On a section `a`, seen in the space of sections with its `L²` inner product, the coproduct
`standardComul Γ K` is `K.comulTotal a` with both tensor factors carried to that space. -/
theorem standardComul_toLp (a : K.Sections) :
    standardComul Γ K (WithLp.toLp 2 a) =
      TensorProduct.map (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap
        (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap (K.comulTotal a) :=
  rfl

/-- The coproduct of the standard coalgebra is coassociative. -/
theorem standardComul_coassoc :
    (TensorProduct.assoc ℂ K.L2Sections K.L2Sections K.L2Sections).toLinearMap ∘ₗ
        (standardComul Γ K).rTensor K.L2Sections ∘ₗ standardComul Γ K =
      (standardComul Γ K).lTensor K.L2Sections ∘ₗ standardComul Γ K := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨a, rfl⟩ := (WithLp.linearEquiv 2 ℂ K.Sections).symm.surjective a
  have hr : ∀ t : K.Sections ⊗[ℂ] K.Sections,
      (standardComul Γ K).rTensor K.L2Sections
        (TensorProduct.map (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap
          (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap t) =
      TensorProduct.map (TensorProduct.map (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap
          (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap)
        (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap (K.comulTotal.rTensor _ t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x y => rfl
  have hl : ∀ t : K.Sections ⊗[ℂ] K.Sections,
      (standardComul Γ K).lTensor K.L2Sections
        (TensorProduct.map (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap
          (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap t) =
      TensorProduct.map (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap
        (TensorProduct.map (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap
          (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap) (K.comulTotal.lTensor _ t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x y => rfl
  change TensorProduct.assoc ℂ _ _ _
      ((standardComul Γ K).rTensor _ (standardComul Γ K (WithLp.toLp 2 a))) =
    (standardComul Γ K).lTensor _ (standardComul Γ K (WithLp.toLp 2 a))
  rw [standardComul_toLp, hr, hl, ← K.comulTotal_coassoc a, TensorProduct.map_map_assoc]

/-- The counit of the standard coalgebra is a left counit of its coproduct. -/
theorem rTensor_standardCounit_comp_standardComul :
    (standardCounit Γ K).rTensor K.L2Sections ∘ₗ standardComul Γ K =
      TensorProduct.mk ℂ ℂ K.L2Sections 1 := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨a, rfl⟩ := (WithLp.linearEquiv 2 ℂ K.Sections).symm.surjective a
  have hr : ∀ t : K.Sections ⊗[ℂ] K.Sections,
      (standardCounit Γ K).rTensor K.L2Sections
        (TensorProduct.map (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap
          (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap t) =
      (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap.lTensor ℂ
        (K.counit.rTensor _ t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x y => rfl
  change (standardCounit Γ K).rTensor _ (standardComul Γ K (WithLp.toLp 2 a)) =
    (1 : ℂ) ⊗ₜ[ℂ] WithLp.toLp 2 a
  rw [standardComul_toLp, hr, K.rTensor_counit_comulTotal a]
  rfl

/-- The counit of the standard coalgebra is a right counit of its coproduct. -/
theorem lTensor_standardCounit_comp_standardComul :
    (standardCounit Γ K).lTensor K.L2Sections ∘ₗ standardComul Γ K =
      (TensorProduct.mk ℂ K.L2Sections ℂ).flip 1 := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨a, rfl⟩ := (WithLp.linearEquiv 2 ℂ K.Sections).symm.surjective a
  have hl : ∀ t : K.Sections ⊗[ℂ] K.Sections,
      (standardCounit Γ K).lTensor K.L2Sections
        (TensorProduct.map (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap
          (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap t) =
      (WithLp.linearEquiv 2 ℂ K.Sections).symm.toLinearMap.rTensor ℂ
        (K.counit.lTensor _ t) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul x y => rfl
  change (standardCounit Γ K).lTensor _ (standardComul Γ K (WithLp.toLp 2 a)) =
    WithLp.toLp 2 a ⊗ₜ[ℂ] (1 : ℂ)
  rw [standardComul_toLp, hl, K.lTensor_counit_comulTotal a]
  rfl

omit [Fintype Γ] [DecidableEq Γ] in
/-- The antiinvolution of the standard coalgebra is an involution. -/
theorem standardBar_standardBar (a : K.L2Sections) : standardBar Γ K (standardBar Γ K a) = a :=
  congrArg (WithLp.toLp 2) (K.conj_conj (WithLp.ofLp a))

/-- The antiinvolution of the standard coalgebra reverses its coproduct. -/
theorem standardComul_standardBar (a : K.L2Sections) (n : ℕ) (x y : Fin n → K.L2Sections)
    (h : standardComul Γ K a = ∑ i, x i ⊗ₜ[ℂ] y i) :
    standardComul Γ K (standardBar Γ K a) =
      ∑ i, standardBar Γ K (y i) ⊗ₜ[ℂ] standardBar Γ K (x i) := by
  have h' : K.comulTotal (WithLp.ofLp a) = ∑ i, WithLp.ofLp (x i) ⊗ₜ[ℂ] WithLp.ofLp (y i) := by
    have h2 := congrArg (TensorProduct.map (WithLp.linearEquiv 2 ℂ K.Sections).toLinearMap
      (WithLp.linearEquiv 2 ℂ K.Sections).toLinearMap) h
    rw [map_sum] at h2
    refine Eq.trans ?_ h2
    change _ = TensorProduct.map _ _ (TensorProduct.map _ _ (K.comulTotal (WithLp.ofLp a)))
    rw [TensorProduct.map_map, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, TensorProduct.map_id, LinearMap.id_apply]
  change TensorProduct.map _ _ (K.comulTotal (K.conj (WithLp.ofLp a))) = _
  rw [K.comulTotal_conj, h', map_sum, map_sum, map_sum]
  rfl

/-- The first unitarity identity of the standard coalgebra: `(Δa, b ⊗ c) = (a ⊗ c̄, Δb)`. -/
theorem inner_standardComul_left (a b c : K.L2Sections) :
    inner ℂ (standardComul Γ K a) (b ⊗ₜ[ℂ] c) =
      inner ℂ (a ⊗ₜ[ℂ] standardBar Γ K c) (standardComul Γ K b) :=
  K.inner_comulTotal_left (WithLp.ofLp a) (WithLp.ofLp b) (WithLp.ofLp c)

/-- The second unitarity identity of the standard coalgebra: `(Δa, b ⊗ c) = (b̄ ⊗ a, Δc)`. -/
theorem inner_standardComul_right (a b c : K.L2Sections) :
    inner ℂ (standardComul Γ K a) (b ⊗ₜ[ℂ] c) =
      inner ℂ (standardBar Γ K b ⊗ₜ[ℂ] a) (standardComul Γ K c) :=
  K.inner_comulTotal_right (WithLp.ofLp a) (WithLp.ofLp b) (WithLp.ofLp c)

end Maps

namespace lineBundleCoalgebra

variable [Fintype Γ] [DecidableEq Γ]

/-- The coproduct and the counit of `lineBundleCoalgebra Γ K` satisfy the laws of a coalgebra.
Not an instance, since its space is a space of Mathlib. -/
abbrev coalgebra : Coalgebra ℂ K.L2Sections where
  toCoalgebraStruct := (lineBundleCoalgebra Γ K).1
  coassoc := standardComul_coassoc Γ K
  rTensor_counit_comp_comul := rTensor_standardCounit_comp_standardComul Γ K
  lTensor_counit_comp_comul := lTensor_standardCounit_comp_standardComul Γ K

/-- The pair `lineBundleCoalgebra Γ K` is a unitary coalgebra with antiinvolution: its second
component is an antilinear involution which reverses the coproduct, and the coproduct satisfies
`(Δa, b ⊗ c) = (a ⊗ c̄, Δb) = (b̄ ⊗ a, Δc)` for the inner product of `K.L2Sections` and of its
tensor square. -/
def unitaryStructure : @Coalgebra.UnitaryStructure K.L2Sections _ _ (coalgebra Γ K) :=
  letI := coalgebra Γ K
  { bar := (lineBundleCoalgebra Γ K).2
    bar_bar := standardBar_standardBar Γ K
    comul_bar := standardComul_standardBar Γ K
    inner_comul_left := inner_standardComul_left Γ K
    inner_comul_right := inner_standardComul_right Γ K }

end lineBundleCoalgebra

namespace standardCoalgebra

variable [Fintype Γ] [DecidableEq Γ] (ω : Γ → Γ → Γ → AddCircle (1 : ℝ))
  (hω : ∀ p q r s, ω q r s - ω (p * q) r s + ω p (q * r) s - ω p q (r * s) + ω p q r = 0)

/-- The standard coalgebra of a cocycle is a coalgebra: the coproduct and the counit of
`standardCoalgebra Γ ω hω` satisfy the laws.  Not an instance, since its space is a space of
Mathlib. -/
abbrev coalgebra : Coalgebra ℂ (circleLineBundle ω hω).L2Sections :=
  lineBundleCoalgebra.coalgebra Γ (circleLineBundle ω hω)

/-- The standard coalgebra of a cocycle is a unitary coalgebra with antiinvolution: the second
component of `standardCoalgebra Γ ω hω` is an antilinear involution which reverses the
coproduct, and the coproduct satisfies `(Δa, b ⊗ c) = (a ⊗ c̄, Δb) = (b̄ ⊗ a, Δc)` for the inner
product of `A` and of `A ⊗ A`. -/
def unitaryStructure :
    @Coalgebra.UnitaryStructure (circleLineBundle ω hω).L2Sections _ _ (coalgebra Γ ω hω) :=
  lineBundleCoalgebra.unitaryStructure Γ (circleLineBundle ω hω)

end standardCoalgebra

end DijkgraafWitten
