import Canon.ClassicalLanglands.DModule.Transfer
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.RingIso
import Canon.Lemmas.ClassicalLanglands.ExponentialTwist.Operators

/-!
# Conjugation of the transfer bimodule by the exponential of a function

For a map `f : Y ⟶ Y'` and a function `F` on `Y'` the operators `f⁻¹O → O` have a bracket with `F`
and the inverse image of `F`. Its exponential is semilinear over the conjugations of the operators
of `Y` and of `Y'` by the exponentials of the two functions.

## Main definitions

* `ClassicalLanglands.transferConjugation`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory DerivedGeometry TopologicalSpace

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] {Y Y' : Over (Spec (CommRingCat.of k))} (f : Y ⟶ Y')

attribute [local instance] OperatorSetting.operatorsModule

/-- The inverse image of a function. -/
abbrev inverseFunction (F : Γ(Y'.left, ⊤)) : Γ(Y.left, ⊤) :=
  pullbackSections f (U := ⊤) (V := ⊤) le_rfl F

variable (F : Γ(Y'.left, ⊤))

theorem restrictSections_inverseFunction {U : Y.left.Opens} {V : Y'.left.Opens}
    (h : U ≤ f.left ⁻¹ᵁ V) : restrictSections Y le_top (inverseFunction f F) =
      pullbackSections f h (restrictSections Y' le_top F) :=
  (restrict_pullbackSections f _ _ F).trans (pullbackSections_restrict f h le_top F)

/-- The bracket of operators along a map with a function and its inverse image. -/
abbrev transferBracket (U : Y.left.Opens) : Module.End k ((functionSetting f).operators U) :=
  (functionSetting f).bracket F U

/-- The Leibniz rule for operators of the source. -/
theorem transferBracket_postcompose {U : Y.left.Opens} (Q : differentialOperatorsOn Y U)
    (φ : (functionSetting f).operators U) :
    transferBracket f F U (transferPostcompose f Q φ) = transferPostcompose f
        (Module.End.rightBracket k (globalOperator (inverseFunction f F) U) Q) φ +
      transferPostcompose f Q (transferBracket f F U φ) := by
  refine OperatorSetting.operators_ext fun p m => ?_
  have key : ∀ x y : Γ(Y.left, p.1.2), Q.1 ⟨p.1.2, p.2.1⟩ y -
      mulHom Y p.1.2 (pullbackSections f p.2.2 (restrictSections Y' le_top F))
        (Q.1 ⟨p.1.2, p.2.1⟩ x) =
      (Module.End.rightBracket k (globalOperator (inverseFunction f F) U) Q).1 ⟨p.1.2, p.2.1⟩ x +
        Q.1 ⟨p.1.2, p.2.1⟩ (y -
          mulHom Y p.1.2 (pullbackSections f p.2.2 (restrictSections Y' le_top F)) x) := by
    intro x y
    rw [rightBracket_globalOperator_apply, restrictSections_inverseFunction f F p.2.2,
      LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_sub]
    abel
  exact key (φ.1 p m) (φ.1 p ((functionSetting f).qM p.1.1 (restrictSections Y' le_top F) m))

/-- The Leibniz rule for operators of the target. -/
theorem transferBracket_precompose {U : Y.left.Opens} {V : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)
    (P : differentialOperatorsOn Y' V) (φ : (functionSetting f).operators U) :
    transferBracket f F U (transferPrecompose f h P φ) = transferPrecompose f h
        (Module.End.rightBracket k (globalOperator F V) P) φ +
      transferPrecompose f h P (transferBracket f F U φ) := by
  refine OperatorSetting.operators_ext fun p m => ?_
  let q := OperatorSetting.shrink h p
  have key : ∀ (ψ : Γ(Y'.left, p.1.1 ⊓ V) →ₗ[k] Γ(Y.left, p.1.2)) (m : Γ(Y'.left, p.1.1)),
      ψ (P.1 ⟨p.1.1 ⊓ V, inf_le_right⟩ (restrictSections Y' inf_le_left
          (mulHom Y' p.1.1 (restrictSections Y' le_top F) m))) -
        mulHom Y p.1.2 (pullbackSections f p.2.2 (restrictSections Y' le_top F))
          (ψ (P.1 ⟨p.1.1 ⊓ V, inf_le_right⟩ (restrictSections Y' inf_le_left m))) =
      ψ ((Module.End.rightBracket k (globalOperator F V) P).1 ⟨p.1.1 ⊓ V, inf_le_right⟩
          (restrictSections Y' inf_le_left m)) +
        (ψ (mulHom Y' (p.1.1 ⊓ V) (restrictSections Y' le_top F)
            (P.1 ⟨p.1.1 ⊓ V, inf_le_right⟩ (restrictSections Y' inf_le_left m))) -
          mulHom Y p.1.2 (pullbackSections f q.2.2 (restrictSections Y' le_top F))
            (ψ (P.1 ⟨p.1.1 ⊓ V, inf_le_right⟩ (restrictSections Y' inf_le_left m)))) := by
    intro ψ m
    have h₁ : restrictSections Y' (inf_le_left : p.1.1 ⊓ V ≤ p.1.1)
        (mulHom Y' p.1.1 (restrictSections Y' le_top F) m) =
          mulHom Y' (p.1.1 ⊓ V) (restrictSections Y' le_top F)
            (restrictSections Y' inf_le_left m) := by
      refine (map_mul (restrictSections Y' inf_le_left) _ m).trans ?_
      rw [restrictSections_restrictSections]
      rfl
    rw [h₁, ← restrictSections_inverseFunction f F p.2.2,
      ← restrictSections_inverseFunction f F q.2.2, rightBracket_globalOperator_apply,
      LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.comp_apply, map_sub]
    abel
  exact key (φ.1 q) m

theorem exists_transferBracket_pow_eq_zero [NoetherianSpace Y.left] (U : Y.left.Opens)
    (φ : (functionSetting f).operators U) : ∃ n, (transferBracket f F U ^ n) φ = 0 :=
  (functionSetting f).exists_bracket_pow_eq_zero
    (fun h => sections_ext_nhds Y fun x hx => by
      obtain ⟨W, hW, hxW, e⟩ := h x hx
      exact ⟨W, hW, hxW, e.trans (map_zero (restrictSections Y hW)).symm⟩) F φ

variable [CharZero k] [NoetherianSpace Y.left] [NoetherianSpace Y'.left]

/-- Conjugation of the transfer bimodule by the exponential of a function. -/
def transferConjugation : RelativeBimodule.SemilinearIso (transferBimodule f) (transferBimodule f)
    (presheafIso (expAutomorphism (inverseFunction f F))) (presheafIso (expAutomorphism F)) where
  app U := (Module.End.locExpEquiv (transferBracket f F U)
    (exists_transferBracket_pow_eq_zero f F U)).toAddEquiv
  app_res {U U'} i t := by
    have := Module.End.map_locExp (exists_transferBracket_pow_eq_zero f F U)
      (exists_transferBracket_pow_eq_zero f F U')
      { (functionSetting f).restrict i.le with map_smul' := fun c φ => rfl } (fun φ => rfl) t
    exact this
  app_smul {U} s t := by
    have := Module.End.bilin_locExp (exists_rightBracket_pow_eq_zero (inverseFunction f F) U)
      (exists_transferBracket_pow_eq_zero f F U) (exists_transferBracket_pow_eq_zero f F U)
      (LinearMap.mk₂ k (fun Q φ => transferPostcompose f Q φ)
        (fun _ _ _ => OperatorSetting.operators_ext fun _ _ => rfl)
        (fun _ _ _ => OperatorSetting.operators_ext fun _ _ => rfl)
        (fun Q φ ψ => map_add (transferPostcompose f Q) φ ψ)
        fun c Q φ => OperatorSetting.operators_ext fun p m =>
          map_smul (Q.1 ⟨p.1.2, p.2.1⟩) c (φ.1 p m))
      (transferBracket_postcompose f F) s t
    exact this
  app_act {U V} h r t := by
    have := Module.End.bilin_locExp (exists_rightBracket_pow_eq_zero F V)
      (exists_transferBracket_pow_eq_zero f F U) (exists_transferBracket_pow_eq_zero f F U)
      (LinearMap.mk₂ k (fun P φ => transferPrecompose f h P φ)
        (fun P P' φ => OperatorSetting.operators_ext fun p m =>
          map_add (φ.1 (OperatorSetting.shrink h p)) _ _)
        (fun c P φ => OperatorSetting.operators_ext fun p m =>
          map_smul (φ.1 (OperatorSetting.shrink h p)) c _)
        (fun P φ ψ => map_add (transferPrecompose f h P) φ ψ)
        fun c P φ => OperatorSetting.operators_ext fun _ _ => rfl)
      (transferBracket_precompose f F h) r t
    exact this

end ClassicalLanglands

end
