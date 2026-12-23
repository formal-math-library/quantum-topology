import Canon.AlgebraicGeometry.DModule.TwistedFlag.Parametrization
import Canon.RepresentationTheory.Lie.Localization.FlagDModule

noncomputable section

open scoped TensorProduct

namespace ParametrizationSanity

open LieAlgebra

section General

variable {k A L : Type*} [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [Algebra k A]
  [LieRing L] [LieAlgebra k L] [FiniteDimensional k L] (α : L →ₗ⁅k⁆ Derivation k A A)

omit [IsAlgClosed k] [CharZero k] [FiniteDimensional k L] in
/-- `J_0 = b°U°`: for `σ = 0` the ideal `J_σ` is the standing `J°`, so `D_{X,0} = U°/b°U°`
(Ch. 1, §2, p. 12). The twisted ideal `twistIdeal α 0` coincides with the isotropy ideal.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, Ch. 1, §2,
unnumbered, p. 12, prose.
Catalogue: rt-not-identification-d-d-x-ch-1-s-parametrization. -/
theorem twistIdeal_zero :
    ActionEnveloping.twistIdeal α 0 = ActionEnveloping.isotropyIdeal α := by
  unfold ActionEnveloping.twistIdeal ActionEnveloping.isotropyIdeal
  congr 1
  ext u
  simp only [LinearMap.zero_apply, map_zero, sub_zero, Set.mem_range, Set.mem_image,
    SetLike.mem_coe, Subtype.exists]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact ⟨s, hs, rfl⟩

/-- On p. 20 the source identifies `D_{-ρ}` with the ring of differential operators on the flag
variety; here this is an isomorphism `TwistedDiffOpAt α η (-ρ) ≃ₐ[k] FlagDiffOp α`.
Read through the parametrization: `D_{-ρ} = D_{X,-ρ+ρ} = D_{X,0} = U°/b°U°`. A shift by `-ρ`
(or none) would ask `σ(η(h)) = -2ρ(h)` (or `-ρ(h)`), which `σ = 0` does not meet when `ρ ≠ 0`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, Ch. 2, §1,
unnumbered, p. 20, prose.
Catalogue: rt-not-identification-d-d-x-ch-1-s-parametrization. -/
theorem twistedDiffOpAt_neg_rho_equiv_flagDiffOp (η : abstractCartan k L →ₗ[k] A ⊗[k] L)
    (hη : ∀ h, η h ∈ actionIsotropy α) (hn : actionIsotropyDerived α ≤ actionIsotropy α)
    (hspan : actionIsotropy α ≤ actionIsotropyDerived α ⊔ Submodule.span A (Set.range η)) :
    Nonempty (TwistedDiffOpAt α η (-abstractRho k L) ≃ₐ[k] FlagDiffOp α) := by
  have e := twistedDiffOpAtEquiv (l := -abstractRho k L) (0 : actionIsotropy α →ₗ[A] A)
    hη hn hspan (fun _ _ => LinearMap.zero_apply _) (fun h => by
      rw [neg_add_cancel, LinearMap.zero_apply, LinearMap.zero_apply, map_zero])
  unfold FlagDiffOp
  rw [← twistIdeal_zero]
  exact ⟨e⟩

variable {α} {η : abstractCartan k L →ₗ[k] A ⊗[k] L} {l : Module.Dual k (abstractCartan k L)}

/-- The identification sends the class of `η(h)` in `D_λ` to the class of the function
`σ(η(h))` in `D_{X,σ}`, which is the scalar `(λ + ρ)(h)`.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, Ch. 2, §1,
unnumbered, p. 20 (pdf p. 24), prose.
Catalogue: rt-not-identification-d-d-x-ch-1-s-parametrization. -/
theorem twistedDiffOpAtEquiv_eta (σ : actionIsotropy α →ₗ[A] A)
    (hη : ∀ h, η h ∈ actionIsotropy α) (hn : actionIsotropyDerived α ≤ actionIsotropy α)
    (hspan : actionIsotropy α ≤ actionIsotropyDerived α ⊔ Submodule.span A (Set.range η))
    (hσn : ∀ s (hs : s ∈ actionIsotropyDerived α), σ ⟨s, hn hs⟩ = 0)
    (hση : ∀ h, σ ⟨η h, hη h⟩ = algebraMap k A ((l + abstractRho k L) h))
    (h : abstractCartan k L) :
    twistedDiffOpAtEquiv σ hη hn hspan hσn hση
        (TwistedDiffOpAt.mk α η l (ActionEnveloping.ofSection α (η h))) =
      TwistedDiffOpOfCharacter.mk α σ (ActionEnveloping.ofFun α (σ ⟨η h, hη h⟩)) ∧
    twistedDiffOpAtEquiv σ hη hn hspan hσn hση
        (TwistedDiffOpAt.mk α η l (ActionEnveloping.ofSection α (η h))) =
      algebraMap k _ ((l + abstractRho k L) h) := by
  rw [twistedDiffOpAtEquiv_mk, TwistedDiffOpOfCharacter.mk_ofSection α σ ⟨η h, hη h⟩]
  refine ⟨rfl, ?_⟩
  rw [hση, AlgHom.commutes, AlgHom.commutes]

/-- The morphism `σ` that reads `λ + ρ` is unique on `b°`: two morphisms that kill `n°` and take
the values `(λ + ρ)(h)` on `η(h)` agree, when `b° = n° + O_X·η(𝔥)`. So `D_{X,λ+ρ}` is a
function of `λ` alone, as the notation says.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, Ch. 2, §1,
unnumbered, p. 20 (pdf p. 24), prose.
Catalogue: rt-not-identification-d-d-x-ch-1-s-parametrization. -/
theorem character_unique (σ σ' : actionIsotropy α →ₗ[A] A)
    (hη : ∀ h, η h ∈ actionIsotropy α) (hn : actionIsotropyDerived α ≤ actionIsotropy α)
    (hspan : actionIsotropy α ≤ actionIsotropyDerived α ⊔ Submodule.span A (Set.range η))
    (hσn : ∀ s (hs : s ∈ actionIsotropyDerived α), σ ⟨s, hn hs⟩ = 0)
    (hση : ∀ h, σ ⟨η h, hη h⟩ = algebraMap k A ((l + abstractRho k L) h))
    (hσn' : ∀ s (hs : s ∈ actionIsotropyDerived α), σ' ⟨s, hn hs⟩ = 0)
    (hση' : ∀ h, σ' ⟨η h, hη h⟩ = algebraMap k A ((l + abstractRho k L) h)) : σ = σ' := by
  have hle : Submodule.span A (Set.range η) ≤ actionIsotropy α :=
    Submodule.span_le.mpr (by rintro _ ⟨h, rfl⟩; exact hη h)
  have hz (z : A ⊗[k] L) (hz : z ∈ Submodule.span A (Set.range η)) :
      σ ⟨z, hle hz⟩ = σ' ⟨z, hle hz⟩ := by
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h, rfl⟩ := hx
      exact (hση h).trans (hση' h).symm
    | zero => exact (map_zero σ).trans (map_zero σ').symm
    | add x y hx hy ihx ihy =>
      have e1 : σ ⟨x + y, hle (add_mem hx hy)⟩ = σ ⟨x, hle hx⟩ + σ ⟨y, hle hy⟩ :=
        σ.map_add ⟨x, hle hx⟩ ⟨y, hle hy⟩
      have e2 : σ' ⟨x + y, hle (add_mem hx hy)⟩ = σ' ⟨x, hle hx⟩ + σ' ⟨y, hle hy⟩ :=
        σ'.map_add ⟨x, hle hx⟩ ⟨y, hle hy⟩
      rw [e1, e2, ihx, ihy]
    | smul a x hx ih =>
      have e1 : σ ⟨a • x, hle (Submodule.smul_mem _ a hx)⟩ = a • σ ⟨x, hle hx⟩ :=
        σ.map_smul a ⟨x, hle hx⟩
      have e2 : σ' ⟨a • x, hle (Submodule.smul_mem _ a hx)⟩ = a • σ' ⟨x, hle hx⟩ :=
        σ'.map_smul a ⟨x, hle hx⟩
      rw [e1, e2, ih]
  ext ⟨s, hs⟩
  obtain ⟨y, hy, z, hzs, rfl⟩ := Submodule.mem_sup.mp (hspan hs)
  have e1 : σ ⟨y + z, hs⟩ = σ ⟨y, hn hy⟩ + σ ⟨z, hle hzs⟩ := σ.map_add ⟨y, hn hy⟩ ⟨z, hle hzs⟩
  have e2 : σ' ⟨y + z, hs⟩ = σ' ⟨y, hn hy⟩ + σ' ⟨z, hle hzs⟩ :=
    σ'.map_add ⟨y, hn hy⟩ ⟨z, hle hzs⟩
  rw [e1, e2, hσn y hy, hσn' y hy, hz z hzs]

end General

section PointChart

attribute [local instance] LieRing.ofAssociativeRing

/-- On the point chart `Spec ℚ` with the zero action `α` of the abelian Lie algebra `𝔤 = ℚ`
(so `b° = g°`), and `σ : b° → O_X`, `f ⊗ ξ ↦ 2fξ`: in `D_{X,σ}` the class of `ξ = 1 ∈ 𝔤` is the
scalar `2`, and `D_{X,σ}` is not the zero ring: the evaluation `f ⊗ ξ ↦ 2fξ` is a morphism
`D_{X,σ} → ℚ` that takes the class of `ξ = 1` to `2`. A reading `J_σ = ⟨s + σ(s)⟩` would give
`-2`, and admits no such morphism.
See more: Miličić, *Localization and representation theory of reductive Lie groups*, Ch. 1, §2,
unnumbered, p. 12 (pdf p. 16), prose.
Catalogue: rt-not-identification-d-d-x-ch-1-s-parametrization. -/
theorem pointChart_value :
    let α : ℚ →ₗ⁅ℚ⁆ Derivation ℚ ℚ ℚ := 0
    let σ : actionIsotropy α →ₗ[ℚ] ℚ :=
      (2 : ℚ) • ((TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ (actionIsotropy α).subtype)
    TwistedDiffOpOfCharacter.mk α σ (ActionEnveloping.ofLie α 1) = algebraMap ℚ _ 2 ∧
      ∃ ev : TwistedDiffOpOfCharacter α σ →ₐ[ℚ] ℚ,
        ev (TwistedDiffOpOfCharacter.mk α σ (ActionEnveloping.ofLie α 1)) = 2 ∧
        Nontrivial (TwistedDiffOpOfCharacter α σ) := by
  intro α σ
  have h11 : (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) ∈ actionIsotropy α := by
    simp only [α, actionIsotropy, LinearMap.mem_ker, actionAnchor,
      LinearMap.liftBaseChange_tmul, LieHom.coe_toLinearMap, LieHom.zero_apply, smul_zero]
  have hval : σ ⟨_, h11⟩ = 2 := by
    simp only [σ, LinearMap.smul_apply, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, LinearEquiv.coe_coe, TensorProduct.lid_tmul, smul_eq_mul, mul_one]
  have hsec : ActionEnveloping.ofSection α ((1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ)) =
      ActionEnveloping.ofLie α 1 := by
    simp only [ActionEnveloping.ofSection, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
      LinearMap.mul_apply', AlgHom.toLinearMap_apply, map_one, one_mul]
  have hmk := TwistedDiffOpOfCharacter.mk_ofSection α σ ⟨_, h11⟩
  simp only [hsec, hval] at hmk
  rw [show ActionEnveloping.ofFun α 2 = algebraMap ℚ _ 2 from AlgHom.commutes _ 2,
    AlgHom.commutes] at hmk
  refine ⟨hmk, ?_⟩
  let f : ℚ × ℚ →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ ℚ + (2 : ℚ) • LinearMap.snd ℚ ℚ ℚ
  let ev0 : ActionEnveloping α →ₐ[ℚ] ℚ :=
    RingQuot.liftAlgHom ℚ ⟨TensorAlgebra.lift ℚ f, fun x y hxy => by
      cases hxy with
      | mul a b => simp [f]
      | one => simp [f]
      | lie x y => simp [f, LieRing.of_associative_ring_bracket, mul_comm]
      | anchor x a => simp [f, α, mul_comm]⟩
  have hev0f (a : ℚ) : ev0 (ActionEnveloping.ofFun α a) = a := by
    show ev0 (RingQuot.mkAlgHom ℚ _ (TensorAlgebra.ι ℚ (a, 0))) = a
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply]
    simp [f]
  have hev0l (x : ℚ) : ev0 (ActionEnveloping.ofLie α x) = 2 * x := by
    show ev0 (RingQuot.mkAlgHom ℚ _ (TensorAlgebra.ι ℚ (0, x))) = 2 * x
    rw [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply]
    simp [f]
  have hev0 (s : ℚ ⊗[ℚ] ℚ) :
      ev0 (ActionEnveloping.ofSection α s) = 2 * TensorProduct.lid ℚ ℚ s := by
    induction s using TensorProduct.induction_on with
    | zero => simp only [map_zero, mul_zero]
    | tmul a x =>
      simp only [ActionEnveloping.ofSection, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
        LinearMap.mul_apply', AlgHom.toLinearMap_apply, map_mul, hev0f, hev0l,
        TensorProduct.lid_tmul, smul_eq_mul]
      ring
    | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, mul_add]
  let ev : TwistedDiffOpOfCharacter α σ →ₐ[ℚ] ℚ :=
    RingQuot.liftAlgHom ℚ ⟨ev0, fun x y hxy => by
      have hle : ActionEnveloping.twistIdeal α σ ≤ TwoSidedIdeal.ker ev0 := by
        refine TwoSidedIdeal.span_le.mpr ?_
        rintro _ ⟨s, rfl⟩
        rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, map_sub, hev0, hev0f, sub_eq_zero]
        simp only [σ, LinearMap.smul_apply, LinearMap.coe_comp,
          Function.comp_apply, Submodule.coe_subtype, LinearEquiv.coe_coe, smul_eq_mul]
      have hk := (TwoSidedIdeal.mem_ker ev0).mp (hle hxy)
      rwa [map_sub, sub_eq_zero] at hk⟩
  have hev (u : ActionEnveloping α) :
      ev (TwistedDiffOpOfCharacter.mk α σ u) = ev0 u :=
    RingQuot.liftAlgHom_mkAlgHom_apply ℚ _ _ u
  have h2 : ev (TwistedDiffOpOfCharacter.mk α σ (ActionEnveloping.ofLie α 1)) = 2 := by
    rw [hev, ← hsec, hev0, TensorProduct.lid_tmul, smul_eq_mul]
    norm_num
  refine ⟨ev, h2, ⟨0, 1, fun h01 => ?_⟩⟩
  have := congrArg ev h01
  rw [map_zero, map_one] at this
  exact zero_ne_one this

end PointChart

end ParametrizationSanity
