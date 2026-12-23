import Canon.AlgebraicGeometry.DModule.TwistedFlag
import Canon.Lemmas.ComplementaryLemmas.TwistedDiffOp.AffineLineAction
import Canon.Lemmas.InvariantTheory.Comodule.Construction
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

noncomputable section

open scoped TensorProduct

namespace LieAlgebra

section Flag

variable {k A L : Type*} [CommRing k] [CommRing A] [Algebra k A] [LieRing L] [LieAlgebra k L]
  (α : L →ₗ⁅k⁆ Derivation k A A)

open ActionEnveloping

/-- `τ` is a homomorphism of brackets on pure tensors: `τ[f ⊗ ξ, g ⊗ η] = [fτ(ξ), gτ(η)]`.
Catalogue: rt-con-sheaf-lie-algebras-g-o-x-k-g-map-g-t-x. -/
theorem actionAnchor_actionBracket_tmul (f g : A) (ξ η : L) :
    actionAnchor α (actionBracket α (f ⊗ₜ ξ) (g ⊗ₜ η)) = ⁅f • α ξ, g • α η⁆ := by
  ext b
  simp only [actionBracket, actionAnchor, ExtendScalars.bracket_tmul, LinearMap.rTensor_tmul,
    LinearMap.liftBaseChange_tmul, LieHom.coe_toLinearMap, map_add, map_sub, LieHom.map_lie,
    Derivation.coeFn_coe, Derivation.smul_apply, smul_eq_mul, Derivation.add_apply,
    Derivation.sub_apply, Derivation.commutator_apply, Derivation.leibniz]
  ring

/-- The bracket of `g°` is alternating: `[s, s] = 0`.
Catalogue: rt-con-sheaf-lie-algebras-g-o-x-k-g-map-g-t-x. -/
theorem actionBracket_self (s : A ⊗[k] L) : actionBracket α s s = 0 := by
  simp only [actionBracket, lie_self, zero_add, sub_self]

/-- Additivity of the bracket in the first variable. -/
theorem actionBracket_add_left (s₁ s₂ t : A ⊗[k] L) :
    actionBracket α (s₁ + s₂) t = actionBracket α s₁ t + actionBracket α s₂ t := by
  simp only [actionBracket, add_lie, map_add, Derivation.coe_add_linearMap, LinearMap.rTensor_add,
    LinearMap.add_apply]
  abel

/-- Additivity of the bracket in the second variable. -/
theorem actionBracket_add_right (s t₁ t₂ : A ⊗[k] L) :
    actionBracket α s (t₁ + t₂) = actionBracket α s t₁ + actionBracket α s t₂ := by
  simp only [actionBracket, lie_add, map_add, Derivation.coe_add_linearMap, LinearMap.rTensor_add,
    LinearMap.add_apply]
  abel

/-- `τ : g° → T_X` is a homomorphism of brackets (helper, from the pure-tensor case). -/
theorem actionAnchor_actionBracket (s t : A ⊗[k] L) :
    actionAnchor α (actionBracket α s t) = ⁅actionAnchor α s, actionAnchor α t⁆ := by
  induction s using TensorProduct.induction_on with
  | zero => simp [actionBracket]
  | tmul f ξ =>
    induction t using TensorProduct.induction_on with
    | zero => simp [actionBracket]
    | tmul g η => exact actionAnchor_actionBracket_tmul α f g ξ η
    | add t₁ t₂ h₁ h₂ => rw [actionBracket_add_right, map_add, h₁, h₂, map_add, lie_add]
  | add s₁ s₂ h₁ h₂ => rw [actionBracket_add_left, map_add, h₁, h₂, map_add, add_lie]

/-- `n° ⊆ b°`: the sections of `N` lie in the stabilising sections `b° = ker τ`.
Catalogue: rt-con-sheaf-g-local-sections-x-g-lie-bracket-subsheaves-b-n. -/
theorem actionIsotropyDerived_le : actionIsotropyDerived α ≤ actionIsotropy α := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨s, hs, t, ht, rfl⟩
  simp only [SetLike.mem_coe, actionIsotropy, LinearMap.mem_ker] at hs ht ⊢
  have h := actionAnchor_actionBracket α s t
  simp only [actionBracket, hs, ht, Derivation.coe_zero_linearMap, LinearMap.rTensor_zero,
    LinearMap.zero_apply, add_zero, sub_zero, lie_zero] at h
  exact h

/-- For an abelian `𝔤`, `n° = 0` (`[b, b] = 0`).
Catalogue: rt-con-sheaf-g-local-sections-x-g-lie-bracket-subsheaves-b-n. -/
theorem actionIsotropyDerived_eq_bot [IsLieAbelian L] : actionIsotropyDerived α = ⊥ := by
  refine Submodule.span_eq_bot.2 ?_
  rintro _ ⟨s, -, t, -, rfl⟩
  induction s using TensorProduct.induction_on with
  | zero => exact zero_lie t
  | tmul f ξ =>
    induction t using TensorProduct.induction_on with
    | zero => exact lie_zero _
    | tmul g η => rw [ExtendScalars.bracket_tmul, trivial_lie_zero, TensorProduct.tmul_zero]
    | add t₁ t₂ h₁ h₂ => rw [lie_add, h₁, h₂, add_zero]
  | add s₁ s₂ h₁ h₂ => rw [add_lie, h₁, h₂, add_zero]

/-- For the trivial action (`X` a point, `B = G`) every section stabilises: `b° = g°`.
Catalogue: rt-con-kernel-b-g-t-x-two-sided-ideal-j0-b-u. -/
theorem actionIsotropy_zero : actionIsotropy (0 : L →ₗ⁅k⁆ Derivation k A A) = ⊤ := by
  refine eq_top_iff.2 ?_
  rintro s -
  simp only [actionIsotropy, LinearMap.mem_ker]
  induction s using TensorProduct.induction_on with
  | zero => exact map_zero _
  | tmul f ξ => simp [actionAnchor]
  | add x y hx hy => rw [map_add, hx, hy, add_zero]

/-- Degenerate case: for the trivial action (`α = 0`, `X` a point) the bracket of `g°` is the
`O_X`-bilinear base-change bracket `⁅s, t⁆`.
Catalogue: rt-con-sheaf-lie-algebras-g-o-x-k-g-map-g-t-x. -/
theorem actionBracket_zero (s t : A ⊗[k] L) :
    actionBracket (0 : L →ₗ⁅k⁆ Derivation k A A) s t = ⁅s, t⁆ := by
  have h (u : A ⊗[k] L) : actionAnchor (0 : L →ₗ⁅k⁆ Derivation k A A) u = 0 := by
    have hu : u ∈ actionIsotropy (0 : L →ₗ⁅k⁆ Derivation k A A) := by
      rw [actionIsotropy_zero]
      exact Submodule.mem_top
    exact LinearMap.mem_ker.1 hu
  simp only [actionBracket, h, Derivation.coe_zero_linearMap, LinearMap.rTensor_zero,
    LinearMap.zero_apply, add_zero, sub_zero]

/-- The source's multiplication formula `(f ⊗ ξ)(g ⊗ η) = f τ(ξ)g ⊗ η + fg ⊗ ξη` in `U°`.
Catalogue: rt-con-sheaf-u-o-x-c-u-associative-algebras. -/
theorem ofSection_mul_ofSection (f g : A) (ξ η : L) :
    ofSection α (f ⊗ₜ ξ) * ofSection α (g ⊗ₜ η) =
      ofSection α ((f * α ξ g) ⊗ₜ η) + ofFun α (f * g) * (ofLie α ξ * ofLie α η) := by
  have h := RingQuot.mkAlgHom_rel k (Rel.anchor (α := α) ξ g)
  simp only [map_mul, map_add] at h
  change ofLie α ξ * ofFun α g = ofFun α g * ofLie α ξ + ofFun α (α ξ g) at h
  change ofFun α f * ofLie α ξ * (ofFun α g * ofLie α η) =
    ofFun α (f * α ξ g) * ofLie α η + ofFun α (f * g) * (ofLie α ξ * ofLie α η)
  rw [mul_assoc, ← mul_assoc (ofLie α ξ), h]
  simp only [map_mul, mul_add, add_mul, mul_assoc]
  abel

/-- The commutator of `U°` induces the bracket of `g°` (on pure tensors).
Catalogue: rt-con-sheaf-u-o-x-c-u-associative-algebras. -/
theorem ofSection_actionBracket (f g : A) (ξ η : L) :
    ofSection α (actionBracket α (f ⊗ₜ ξ) (g ⊗ₜ η)) =
      ofSection α (f ⊗ₜ ξ) * ofSection α (g ⊗ₜ η) -
        ofSection α (g ⊗ₜ η) * ofSection α (f ⊗ₜ ξ) := by
  have hl := RingQuot.mkAlgHom_rel k (Rel.lie (α := α) ξ η)
  simp only [map_mul, map_add] at hl
  change ofLie α ξ * ofLie α η = ofLie α η * ofLie α ξ + ofLie α ⁅ξ, η⁆ at hl
  rw [ofSection_mul_ofSection, ofSection_mul_ofSection, hl, mul_comm g f]
  simp only [actionBracket, actionAnchor, ExtendScalars.bracket_tmul, LinearMap.rTensor_tmul,
    LinearMap.liftBaseChange_tmul, LieHom.coe_toLinearMap, Derivation.coeFn_coe,
    Derivation.smul_apply, smul_eq_mul, map_add, map_sub]
  change ofFun α (f * g) * ofLie α ⁅ξ, η⁆ + ofFun α (f * α ξ g) * ofLie α η -
      ofFun α (g * α η f) * ofLie α ξ = _
  change _ = ofFun α (f * α ξ g) * ofLie α η + _ - (ofFun α (g * α η f) * ofLie α ξ + _)
  simp only [mul_add]
  abel

/-- The linear map `Der_k(A) → End_k(A)`. -/
def derivToEnd : Derivation k A A →ₗ[k] Module.End k A where
  toFun D := D
  map_add' := Derivation.coe_add_linearMap
  map_smul' c D := Derivation.coe_smul_linearMap c D

/-- The action of `U°` on `O_X`: `f ↦ f·`, `ξ ↦ τ(ξ)`. -/
def act : ActionEnveloping α →ₐ[k] Module.End k A :=
  RingQuot.liftAlgHom k ⟨TensorAlgebra.lift k
    ((LinearMap.mul k A).coprod (derivToEnd ∘ₗ (α : L →ₗ[k] Derivation k A A))), fun x y h => by
    induction h with
    | mul a b => ext c; simp [derivToEnd, mul_assoc]
    | one => ext c; simp [derivToEnd]
    | lie ξ η =>
      ext c
      simp [derivToEnd, LieRing.of_associative_ring_bracket]
    | anchor ξ a =>
      ext c
      simp [derivToEnd, Derivation.leibniz]
      ring⟩

/-- `act` on functions. -/
theorem act_ofFun (a : A) : act α (ofFun α a) = LinearMap.mul k A a := by
  change act α (RingQuot.mkAlgHom k (Rel α) (TensorAlgebra.ι k (a, 0))) = _
  simp [act, derivToEnd]

/-- `act` on `𝔤`. -/
theorem act_ofLie (ξ : L) : act α (ofLie α ξ) = (α ξ : A →ₗ[k] A) := by
  change act α (RingQuot.mkAlgHom k (Rel α) (TensorAlgebra.ι k (0, ξ))) = _
  simp [act, derivToEnd]

/-- `act` on `g°` is `τ`. -/
theorem act_ofSection (s : A ⊗[k] L) : act α (ofSection α s) = (actionAnchor α s : A →ₗ[k] A) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul f ξ =>
    change act α (ofFun α f * ofLie α ξ) = _
    rw [map_mul, act_ofFun, act_ofLie]
    ext c
    simp [actionAnchor]
  | add x y hx hy => simp only [map_add, hx, hy, Derivation.coe_add_linearMap]

/-- Non-collapse: `O_X → U°` is injective (the relations of `U°` do not collapse `O_X`).
Catalogue: rt-con-sheaf-u-o-x-c-u-associative-algebras. -/
theorem ofFun_injective : Function.Injective (ofFun α) := fun f g h => by
  simpa [act_ofFun] using congrArg (fun u => act α u 1) h

/-- `J°` acts by zero on `O_X`: the map `U° → D_X`, `f ↦ f`, `ξ ↦ τ(ξ)` kills `J° = b°U°`.
Catalogue: rt-con-kernel-b-g-t-x-two-sided-ideal-j0-b-u. -/
theorem act_eq_zero_of_mem_isotropyIdeal {x : ActionEnveloping α} (hx : x ∈ isotropyIdeal α) :
    act α x = 0 := by
  have hle : isotropyIdeal α ≤ TwoSidedIdeal.ker (act α) := by
    refine TwoSidedIdeal.span_le.2 ?_
    rintro _ ⟨s, hs, rfl⟩
    simp only [SetLike.mem_coe, actionIsotropy, LinearMap.mem_ker] at hs
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, act_ofSection, hs, Derivation.coe_zero_linearMap]
  exact (TwoSidedIdeal.mem_ker _).1 (hle hx)

/-- The map `D_𝔥 → D_X`. -/
def actH : CartanDiffOp α →ₐ[k] Module.End k A :=
  RingQuot.liftAlgHom k ⟨act α, fun x y h => by
    rw [← sub_eq_zero, ← map_sub]
    refine act_eq_zero_of_mem_isotropyIdeal α ((TwoSidedIdeal.span_le.2 ?_) h)
    rintro _ ⟨s, hs, rfl⟩
    exact TwoSidedIdeal.subset_span ⟨s, actionIsotropyDerived_le α hs, rfl⟩⟩

/-- `D_𝔥` acts on `O_X` with `f ↦ f`, `ξ ↦ τ(ξ)` (the natural morphism `D_𝔥 → D_X`).
Catalogue: rt-def-sheaf-dh-u-n-u. -/
theorem exists_cartanDiffOp_toEnd : ∃ φ : CartanDiffOp α →ₐ[k] Module.End k A,
    (∀ a, φ (RingQuot.mkAlgHom k _ (ofFun α a)) = LinearMap.mul k A a) ∧
      ∀ ξ, φ (RingQuot.mkAlgHom k _ (ofLie α ξ)) = (α ξ : A →ₗ[k] A) :=
  ⟨actH α, fun a => by simp [actH, act_ofFun], fun ξ => by simp [actH, act_ofLie]⟩

/-- The character `f ↦ f`, `ξ ↦ c(ξ)` of `U°` for the trivial action of an abelian `𝔤`. -/
def charOf [IsLieAbelian L] (c : L →ₗ[k] k) :
    ActionEnveloping (0 : L →ₗ⁅k⁆ Derivation k A A) →ₐ[k] A :=
  RingQuot.liftAlgHom k ⟨TensorAlgebra.lift k
    (LinearMap.id.coprod (Algebra.linearMap k A ∘ₗ c)), fun x y h => by
    induction h with
    | mul a b => simp
    | one => simp
    | lie ξ η => simp [trivial_lie_zero, mul_comm]
    | anchor ξ a => simp [mul_comm]⟩

/-- On a point (`α = 0`, `B = G` abelian, `N = 1`) `D_𝔥 = O_X ⊗ U(𝔥)` has every character
`ξ ↦ c(ξ)` of `𝔤`: `D_𝔥` does not kill `b°`.
Catalogue: rt-def-sheaf-dh-u-n-u. -/
theorem exists_cartanDiffOp_character [IsLieAbelian L] (c : L →ₗ[k] k) :
    ∃ φ : CartanDiffOp (0 : L →ₗ⁅k⁆ Derivation k A A) →ₐ[k] A,
      (∀ a, φ (RingQuot.mkAlgHom k _ (ofFun _ a)) = a) ∧
        ∀ ξ, φ (RingQuot.mkAlgHom k _ (ofLie _ ξ)) = algebraMap k A (c ξ) := by
  refine ⟨RingQuot.liftAlgHom k ⟨charOf c, fun x y h => ?_⟩, fun a => ?_, fun ξ => ?_⟩
  · rw [← sub_eq_zero, ← map_sub]
    have hle : derivedIsotropyIdeal (0 : L →ₗ⁅k⁆ Derivation k A A) ≤
        TwoSidedIdeal.ker (charOf c) := by
      refine TwoSidedIdeal.span_le.2 ?_
      rintro _ ⟨s, hs, rfl⟩
      rw [SetLike.mem_coe, actionIsotropyDerived_eq_bot, Submodule.mem_bot] at hs
      rw [hs, map_zero]
      exact TwoSidedIdeal.zero_mem _
    exact (TwoSidedIdeal.mem_ker _).1 (hle h)
  · rw [RingQuot.liftAlgHom_mkAlgHom_apply]
    change charOf c (RingQuot.mkAlgHom k _ (TensorAlgebra.ι k (a, 0))) = a
    simp [charOf]
  · rw [RingQuot.liftAlgHom_mkAlgHom_apply]
    change charOf c (RingQuot.mkAlgHom k _ (TensorAlgebra.ι k (0, ξ))) = _
    simp [charOf]

end Flag

section Weight

variable {k A L : Type*} [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [Algebra k A]
  [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] (α : L →ₗ⁅k⁆ Derivation k A A)
  (η : abstractCartan k L →ₗ[k] A ⊗[k] L)

open ActionEnveloping

/-- In `D_{-ρ}` the Cartan `𝔥` acts by zero, as on `D_X` (where `b°/n°` acts by `0`).
Catalogue: rt-def-twisted-sheaf-differential-operators-d. -/
theorem twistedDiffOpAt_neg_rho_cartan (h : abstractCartan k L) :
    (RingQuot.mkAlgHom k _ (RingQuot.mkAlgHom k _ (ofSection α (η h))) :
      TwistedDiffOpAt α η (-abstractRho k L)) = 0 := by
  refine (RingQuot.mkAlgHom_rel k ⟨h, rfl, rfl⟩).trans ?_
  simp

/-- The map `D_{-ρ} → D_X`, `f ↦ f`, `ξ ↦ τ(ξ)`, for `η` with values in `b°`.
Catalogue: rt-def-twisted-sheaf-differential-operators-d. -/
theorem exists_twistedDiffOpAt_neg_rho_toEnd (hη : ∀ h, η h ∈ actionIsotropy α) :
    ∃ φ : TwistedDiffOpAt α η (-abstractRho k L) →ₐ[k] Module.End k A,
      (∀ a, φ (RingQuot.mkAlgHom k _ (RingQuot.mkAlgHom k _ (ofFun α a))) =
        LinearMap.mul k A a) ∧
      ∀ ξ, φ (RingQuot.mkAlgHom k _ (RingQuot.mkAlgHom k _ (ofLie α ξ))) =
        (α ξ : A →ₗ[k] A) := by
  refine ⟨RingQuot.liftAlgHom k ⟨actH α, ?_⟩, fun a => by simp [actH, act_ofFun],
    fun ξ => by simp [actH, act_ofLie]⟩
  rintro _ _ ⟨h, rfl, rfl⟩
  have h0 : actionAnchor α (η h) = 0 := LinearMap.mem_ker.1 (hη h)
  simp [actH, act_ofSection, h0, Derivation.coe_zero_linearMap]

/-- For `η` with values in `b°` and `O_X ≠ 0`, `D_{-ρ} ≠ 0` (it maps onto its action on `O_X`).
Catalogue: rt-def-twisted-sheaf-differential-operators-d. -/
theorem nontrivial_twistedDiffOpAt_neg_rho [Nontrivial A] (hη : ∀ h, η h ∈ actionIsotropy α) :
    Nontrivial (TwistedDiffOpAt α η (-abstractRho k L)) := by
  obtain ⟨φ, -, -⟩ := exists_twistedDiffOpAt_neg_rho_toEnd α η hη
  exact RingHom.domain_nontrivial φ.toRingHom

/-- `D_λ` depends on the lift `η` only modulo `n°`.
Catalogue: rt-def-twisted-sheaf-differential-operators-d. -/
theorem twistedDiffOpAt_congr (η' : abstractCartan k L →ₗ[k] A ⊗[k] L)
    (l : Module.Dual k (abstractCartan k L)) (hη : ∀ h, η h - η' h ∈ actionIsotropyDerived α) :
    Nonempty (TwistedDiffOpAt α η l ≃ₐ[k] TwistedDiffOpAt α η' l) := by
  have key : ∀ h, RingQuot.mkAlgHom k (fun x y => x - y ∈ derivedIsotropyIdeal α)
      (ofSection α (η h)) =
      RingQuot.mkAlgHom k (fun x y => x - y ∈ derivedIsotropyIdeal α) (ofSection α (η' h)) :=
    fun h => RingQuot.mkAlgHom_rel k (by
      rw [← map_sub]
      exact TwoSidedIdeal.subset_span ⟨_, hη h, rfl⟩)
  unfold TwistedDiffOpAt
  refine ⟨AlgEquiv.ofAlgHom
    (RingQuot.liftAlgHom k ⟨RingQuot.mkAlgHom k _, ?_⟩)
    (RingQuot.liftAlgHom k ⟨RingQuot.mkAlgHom k _, ?_⟩) ?_ ?_⟩
  · rintro _ _ ⟨h, rfl, rfl⟩
    rw [key]
    exact RingQuot.mkAlgHom_rel k ⟨h, rfl, rfl⟩
  · rintro _ _ ⟨h, rfl, rfl⟩
    rw [← key]
    exact RingQuot.mkAlgHom_rel k ⟨h, rfl, rfl⟩
  · exact RingQuot.ringQuot_ext' _ _ _
      (AlgHom.ext fun _ => by simp [RingQuot.liftAlgHom_mkAlgHom_apply])
  · exact RingQuot.ringQuot_ext' _ _ _
      (AlgHom.ext fun _ => by simp [RingQuot.liftAlgHom_mkAlgHom_apply])

/-- Degenerate case: for the zero lift `η = 0` the relations read `0 = (λ + ρ)(h)`, so `D_λ = 0`
unless `λ = -ρ`.
Catalogue: rt-def-twisted-sheaf-differential-operators-d. -/
theorem subsingleton_twistedDiffOpAt_zero (l : Module.Dual k (abstractCartan k L))
    (hl : l ≠ -abstractRho k L) : Subsingleton (TwistedDiffOpAt α 0 l) := by
  obtain ⟨h, hh⟩ : ∃ h, (l + abstractRho k L) h ≠ 0 := by
    by_contra! H
    exact hl (eq_neg_of_add_eq_zero_left (LinearMap.ext H))
  have h0 : (RingQuot.mkAlgHom k _ (RingQuot.mkAlgHom k _
      (ofSection α ((0 : abstractCartan k L →ₗ[k] A ⊗[k] L) h))) : TwistedDiffOpAt α 0 l) =
        RingQuot.mkAlgHom k _ (algebraMap k _ ((l + abstractRho k L) h)) :=
    RingQuot.mkAlgHom_rel k ⟨h, rfl, rfl⟩
  simp only [LinearMap.zero_apply, map_zero, AlgHom.commutes] at h0
  replace h0 : (0 : TwistedDiffOpAt α 0 l) = algebraMap k _ ((l + abstractRho k L) h) := h0
  refine subsingleton_of_zero_eq_one ?_
  calc (0 : TwistedDiffOpAt α 0 l)
      = algebraMap k _ ((l + abstractRho k L) h)⁻¹ *
          algebraMap k _ ((l + abstractRho k L) h) := by rw [← h0, mul_zero]
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hh, map_one]

end Weight

end LieAlgebra

namespace Algebra

universe u

/-- A polynomial `Λ` is commutative (as `Gr Λ = Sym_A M` is): `D_X` is never polynomial.
Catalogue: rt-def-polynomial-sheaf-rings-differential-operators. -/
theorem AlmostPolynomial.IsPolynomial.mul_comm {R A Λ M : Type*} [CommRing R] [CommRing A]
    [Algebra R A] [Ring Λ] [Algebra R Λ] [AddCommGroup M] [Module A M] [Module.Projective A M]
    [Module.Finite A M] {P : AlmostPolynomial R A Λ M} (hP : P.IsPolynomial) (x y : Λ) :
    x * y = y * x := by
  obtain ⟨e, -, -⟩ := hP
  exact e.injective (by rw [map_mul, map_mul, _root_.mul_comm])

section Homogeneous

open HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [FiniteType k H] {A Λ : Type*}
  [CommRing A] [Algebra k A] [Ring Λ] [Algebra k Λ] [Module.Projective A (Derivation k A A)]
  [Module.Finite A (Derivation k A A)] {ρ : RightComodule k H A}

/-- `O_X → D` is injective (helper: `σ_0 ∘ ι` is the unit of `Sym_A Θ_X`). -/
theorem HomogeneousTwistedDiffOp.ι_injective (D : HomogeneousTwistedDiffOp Λ ρ) :
    Function.Injective D.ι := by
  intro a b h
  rw [← SymmetricAlgebra.algebraMap_inj (M := Derivation k A A), ← D.symbol_ι a,
    ← D.symbol_ι b]
  exact congrArg (D.symbol 0) (Subtype.ext h)

/-- `G` acts on the variety `X`: its action on the functions is by automorphisms. -/
theorem HomogeneousTwistedDiffOp.isAlgebraCoaction (D : HomogeneousTwistedDiffOp Λ ρ) :
    ρ.IsAlgebraCoaction := by
  have hι (a : A) : Algebra.TensorProduct.map D.ι (AlgHom.id k H) (ρ.coact a) =
      D.γ.coact (D.ι a) := D.isEquivariant_ι.apply a
  have hinj : Function.Injective (Algebra.TensorProduct.map D.ι (AlgHom.id k H)) :=
    Module.Flat.rTensor_preserves_injective_linearMap D.ι.toLinearMap D.ι_injective
  refine ⟨hinj ?_, fun a b => hinj ?_⟩
  · rw [hι, map_one D.ι, D.isAlgebraCoaction_γ.coact_one, map_one]
  · rw [hι, map_mul D.ι, D.isAlgebraCoaction_γ.coact_mul, map_mul, hι, hι]

/-- On functions the commutator with `α ξ` is the vector field of `ξ`, the derivative of the action
of `G` on `X`. -/
theorem HomogeneousTwistedDiffOp.lie_ι (D : HomogeneousTwistedDiffOp Λ ρ)
    (ξ : PointDerivation k H) (a : A) :
    ⁅D.α (UniversalEnvelopingAlgebra.ι k ξ), D.ι a⁆ = D.ι (ρ.lieAction ξ a) := by
  rw [← D.lieAction_γ]
  exact (D.isEquivariant_ι.convAction_apply _ a).symm

/-- Non-example: a commutative `Λ` (such as `O_X` itself) is a homogeneous tdo only if `𝔤` acts
on `X` by zero.
Catalogue: rt-def-homogeneous-twisted-sheaf-differential-operators. -/
theorem HomogeneousTwistedDiffOp.lieAction_eq_zero_of_comm (D : HomogeneousTwistedDiffOp Λ ρ)
    (hc : ∀ x y : Λ, x * y = y * x) : ρ.lieAction = 0 := by
  ext ξ a
  have h := D.lie_ι ξ a
  rw [Ring.lie_def, hc, sub_self, eq_comm, ← map_zero D.ι] at h
  simpa using D.ι_injective h

end Homogeneous

section Point

open HopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable (k : Type*) [Field k]

/-- On a point there are no vector fields. -/
instance : Subsingleton (Derivation k k k) :=
  ⟨fun D D' => Derivation.ext fun x => by
    rw [show x = algebraMap k k x from rfl, D.map_algebraMap, D'.map_algebraMap]⟩

/-- The symbol of `O_X = k` on a point. -/
def pointSymbol (n : ℕ) : (⊤ : AddSubgroup k) →+ SymmetricAlgebra k (Derivation k k k) :=
  if n = 0 then (algebraMap k _).toAddMonoidHom.comp (⊤ : AddSubgroup k).subtype else 0

/-- `O_X = k` on a point, almost polynomial with `Gr = Sym(Θ) = k`. -/
def pointAlmostPolynomial : AlmostPolynomial k k k (Derivation k k k) where
  ι := AlgHom.id k k
  F _ := ⊤
  mono _ _ _ := le_rfl
  mul_mem _ _ := AddSubgroup.mem_top _
  exhaustive _ := ⟨0, AddSubgroup.mem_top _⟩
  mem_zero_iff x := ⟨fun _ => ⟨x, rfl⟩, fun _ => AddSubgroup.mem_top _⟩
  symbol := pointSymbol k
  symbol_ι _ := by simp [pointSymbol]
  symbol_mul := fun {m n} x y => by
    cases m <;> cases n <;> simp [pointSymbol]
  symbol_eq_zero_iff n x := by
    cases n with
    | zero => simp [pointSymbol]
    | succ n =>
      exact iff_of_true (by simp [pointSymbol])
        (Or.inr ⟨0, Nat.succ_pos n, AddSubgroup.mem_top _⟩)
  mem_pow_iff n s := by
    cases n with
    | zero => simp [pointSymbol, Submodule.mem_one]
    | succ n =>
      have h0 : SymmetricAlgebra.ι k (Derivation k k k) = 0 :=
        LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
      rw [h0, LinearMap.range_zero, pow_succ, Submodule.mul_bot, Submodule.mem_bot]
      exact ⟨fun h => ⟨0, by simp [pointSymbol, h]⟩,
        fun ⟨_, h⟩ => by simpa [pointSymbol] using h.symm⟩

/-- On a point, `O_X = k` is a polynomial ring of differential operators (`k ≅ Sym(0)`).
Catalogue: rt-def-polynomial-sheaf-rings-differential-operators. -/
theorem pointAlmostPolynomial_isPolynomial : (pointAlmostPolynomial k).IsPolynomial := by
  have hs : Function.Surjective (algebraMap k (SymmetricAlgebra k (Derivation k k k))) := by
    intro s
    induction s using SymmetricAlgebra.induction with
    | algebraMap r => exact ⟨r, rfl⟩
    | ι x => exact ⟨0, by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
    | mul a b ha hb =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact ⟨x * y, map_mul _ _ _⟩
    | add a b ha hb =>
      obtain ⟨x, rfl⟩ := ha
      obtain ⟨y, rfl⟩ := hb
      exact ⟨x + y, map_add _ _ _⟩
  refine ⟨RingEquiv.ofBijective (algebraMap k _)
    ⟨(SymmetricAlgebra.algebraMap_leftInverse (Derivation k k k)).injective, hs⟩, fun a => rfl,
    fun n x => ⟨fun _ => ?_, fun _ => AddSubgroup.mem_top _⟩⟩
  exact Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem (Nat.zero_le n)
    (by rw [pow_zero]; exact Submodule.algebraMap_mem x))

/-- On a point `X = G/G`, `(k, 1, augmentation of U(𝔤))` is a homogeneous tdo.
Catalogue: rt-def-homogeneous-twisted-sheaf-differential-operators. -/
theorem nonempty_homogeneousTwistedDiffOp_point (k H : Type u) [Field k] [CommRing H]
    [HopfAlgebra k H] [FiniteType k H] :
    Nonempty (HomogeneousTwistedDiffOp k (RightComodule.trivialAlgebra k H k)) :=
  ⟨{ pointAlmostPolynomial k with
      commutator_ι := fun x ξ a _ => by
        rw [Subsingleton.elim ξ 0, _root_.mul_comm]
        simp
      γ := RightComodule.trivialAlgebra k H k
      isAlgebraCoaction_γ := RightComodule.isAlgebraCoaction_trivialAlgebra
      isEquivariant_ι := LinearMap.ext fun a => rfl
      α := UniversalEnvelopingAlgebra.lift k 0
      lieAction_γ := fun ξ a => by
        rw [UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.zero_apply, zero_lie]
        change _root_.TensorProduct.rid k k ((PointDerivation.toForm k H ξ).lTensor k (a ⊗ₜ 1)) = 0
        rw [LinearMap.lTensor_tmul, PointDerivation.toForm_one, _root_.TensorProduct.tmul_zero,
          map_zero]
      coact_α := fun ξ => by
        have h : (UniversalEnvelopingAlgebra.lift k (0 : PointDerivation k H →ₗ⁅k⁆ k)).toLinearMap
          ∘ₗ (UniversalEnvelopingAlgebra.ι k).toLinearMap = 0 := LinearMap.ext fun η => by simp
        rw [h, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.zero_apply, map_zero,
          LinearMap.rTensor_zero]
        rfl }⟩

end Point

section AffineLine

open ComplementaryLemmas.AdditiveGroupAction ComplementaryLemmas.AffineLine HopfAlgebra Polynomial

attribute [local instance] HopfPoint.AdditiveGroup.bialgebra HopfPoint.AdditiveGroup.hopfAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type} [Field k] [CharZero k] {A Λ : Type*} [CommRing A] [Algebra k A] [Ring Λ]
  [Algebra k Λ] [Module.Projective A (Derivation k A A)] [Module.Finite A (Derivation k A A)]

/-- If the commutator with an element `a` of a tdo is locally nilpotent and equal to `d` on the
functions, then the additive group acts by `exp (t d)` on the variety and by the conjugation with
`exp (t a)` on the tdo, and this is a homogeneous tdo with `α ξ = ξ(t) a`. -/
def exponentialTwisted (T : TwistedDiffOp k A Λ) (a : Λ) (ha : ∀ x, ∃ n, (inner k a ^ n) x = 0)
    (d : Module.End k A) (hd : ∀ f, ∃ n, (d ^ n) f = 0) (h : ∀ f, T.ι (d f) = inner k a (T.ι f)) :
    HomogeneousTwistedDiffOp Λ (expComodule d hd) where
  toTwistedDiffOp := T
  γ := conjugation k a ha
  isAlgebraCoaction_γ := isAlgebraCoaction_expComodule _ ha (inner_mul k a)
  isEquivariant_ι := isEquivariant_expComodule d hd ha T.ι.toLinearMap h
  α := UniversalEnvelopingAlgebra.lift k (moment k a)
  lieAction_γ ξ x := by
    rw [conjugation, lieAction_expComodule, UniversalEnvelopingAlgebra.lift_ι_apply, inner_apply, smul_sub]
    simp [moment, Ring.lie_def]
  coact_α ξ := by
    have := HopfPoint.AdditiveGroup.isCocomm k
    have h1 : (adjointComodule k k[X]).coact ξ = ξ ⊗ₜ 1 := coact_adjointComodule ξ
    have h2 : (inner k a ^ 1) (moment k a ξ) = 0 := by simp [moment, inner_apply]
    refine Eq.trans ?_ (congrArg _ h1.symm)
    change expCoact (inner k a) ha (UniversalEnvelopingAlgebra.lift k (moment k a)
      (UniversalEnvelopingAlgebra.ι k ξ)) = UniversalEnvelopingAlgebra.lift k (moment k a)
        (UniversalEnvelopingAlgebra.ι k ξ) ⊗ₜ 1
    rw [UniversalEnvelopingAlgebra.lift_ι_apply, expCoact_apply (inner k a) ha h2]
    simp

/-- The example on the affine line `X = 𝔸¹_ℚ`, homogeneous under `G = 𝔾_a` acting by translation:
`D_X` (Grothendieck's `diffOp ℚ ℚ[X]`, the Weyl algebra, with its order filtration), the conjugation
by translations and `α(ξ) = ξ(t) d/dX`, where `t` is the coordinate of `G`, form a homogeneous tdo.
Catalogue: rt-def-homogeneous-twisted-sheaf-differential-operators. -/
theorem nonempty_homogeneousTwistedDiffOp_affineLine :
    Nonempty (HomogeneousTwistedDiffOp (diffOp ℚ ℚ[X]) translation) :=
  ⟨exponentialTwisted twistedDiffOp δ exists_inner_δ_pow _ _ fun p => (inner_δ_ι p).symm⟩

/-- For the translations of the affine line `α (d/dt)` is a vector field with derivative `1` of the
coordinate, such as `d/dX`, and not its opposite.
Catalogue: rt-def-homogeneous-twisted-sheaf-differential-operators. -/
theorem lie_α_translation (D : HomogeneousTwistedDiffOp (diffOp ℚ ℚ[X]) translation)
    (ξ : PointDerivation ℚ ℚ[X]) (hξ : PointDerivation.toForm ℚ ℚ[X] ξ X = 1) :
    ⁅D.α (UniversalEnvelopingAlgebra.ι ℚ ξ), D.ι X⁆ = D.ι 1 := by
  have h : translation.lieAction ξ X = 1 := by
    rw [translation, lieAction_expComodule, hξ, one_smul, derivative_X]
  rw [D.lie_ι, h]

/-- If `𝔾_a` fixes the affine line and acts on `D_X` by conjugation with `exp (t X)`, so that
`d/dX` goes to `d/dX - t`, then this is a homogeneous tdo with `α(ξ) = ξ(t) X`: the group may move
operators even if it fixes all functions.
Catalogue: rt-def-homogeneous-twisted-sheaf-differential-operators. -/
theorem exists_homogeneousTwistedDiffOp_phaseAction :
    ∃ D : HomogeneousTwistedDiffOp (diffOp ℚ ℚ[X]) trivialAction, D.γ = phaseAction :=
  ⟨exponentialTwisted twistedDiffOp (ιDX X) exists_inner_X_pow _ _ fun p =>
    (map_zero ιDX).trans (inner_X_ι p).symm, rfl⟩

/-- That action of `𝔾_a` is not a homogeneous tdo with `α = 0` on `𝔤`.
Catalogue: rt-def-homogeneous-twisted-sheaf-differential-operators. -/
theorem α_ne_zero_of_phaseAction (D : HomogeneousTwistedDiffOp (diffOp ℚ ℚ[X]) trivialAction)
    (hD : D.γ = phaseAction) : ∃ ξ, D.α (UniversalEnvelopingAlgebra.ι ℚ ξ) ≠ 0 := by
  obtain ⟨ξ, hξ⟩ := exists_toForm_X_eq_one ℚ
  refine ⟨ξ, fun h => ?_⟩
  have h1 := D.lieAction_γ ξ δ
  rw [hD, phaseAction, conjugation, lieAction_expComodule, hξ, one_smul, inner_X_δ, h] at h1
  have h2 : (-1 : DX) = 0 := h1.trans (zero_lie (L := DX) (M := DX) δ)
  have h3 : -(1 : ℚ[X]) = 0 := LinearMap.congr_fun (congrArg Subtype.val h2) 1
  exact one_ne_zero (neg_eq_zero.1 h3)

end AffineLine

end Algebra
