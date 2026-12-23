import Canon.Lemmas.DrinfeldCategory.AssociatorEval
import Canon.Lemmas.DrinfeldCategory.Structures
import Canon.Lemmas.DrinfeldCategory.FormalAction

/-!
# The constraints on modules with a constant action

When the Lie algebra acts on topologically free modules by series that are constant in `ℏ`, by
endomorphisms of the spaces of constant terms, an element of `g ⊗ g` acts on tensor products by
constant series, and the action of the value `Φ(t₁₂, t₂₃)` of a series in two variables is the
value of the series on the two endomorphisms by which `t₁₂` and `t₂₃` act.

## Main results

* `TopologicallyFreeLieModule.assocSeries_eval_of_constant`: the associativity constraint.
* `TopologicallyFreeLieModule.assocInvSeries_eval_of_constant`: its inverse.
* `TopologicallyFreeLieModule.braidSeries_of_constant`: the braiding.
-/

universe u

open scoped TensorProduct
open UniversalEnvelopingAlgebra

attribute [local instance] LieRing.ofAssociativeRing

namespace TopologicallyFreeLieModule

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]

/-- The endomorphism of `V ⊗ W` of a tensor in `g ⊗ g`, for linear actions `a`, `b` of `g` on `V`
and `W`. -/
noncomputable def pairEnd {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (a : g →ₗ[k] Module.End k V) (b : g →ₗ[k] Module.End k W) :
    g ⊗[k] g →ₗ[k] Module.End k (V ⊗[k] W) :=
  TensorProduct.lift ((TensorProduct.mapBilinear (RingHom.id k) V W V W).compl₁₂ a b)

section

variable {X Y Z : TopologicallyFreeLieModule k g} {a : g →ₗ[k] Module.End k X.V}
  {b : g →ₗ[k] Module.End k Y.V} {c : g →ₗ[k] Module.End k Z.V}

theorem act₂_legPair_of_constant (hX : ∀ x, X.ρ x = PowerSeries.C (a x))
    (hY : ∀ x, Y.ρ x = PowerSeries.C (b x)) (t : g ⊗[k] g) :
    act₂ X Y (legPair k g 2 0 1 t) = PowerSeries.C (pairEnd a b t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' h h' => simp only [map_add, h, h']
  | tmul x y =>
    rw [legPair_tmul, map_mul, act₂_legι_zero, act₂_legι_one, hX, hY,
      PowerSeries.mapAlgHom_apply, PowerSeries.mapAlgHom_apply, PowerSeries.map_C,
      PowerSeries.map_C, ← map_mul]
    exact congrArg _ (TensorProduct.ext' fun v w => rfl)

theorem act₃_legPair_zero_one_of_constant (hX : ∀ x, X.ρ x = PowerSeries.C (a x))
    (hY : ∀ x, Y.ρ x = PowerSeries.C (b x)) (t : g ⊗[k] g) :
    act₃ X Y Z (legPair k g 3 0 1 t) = PowerSeries.C
      ((TensorProduct.assoc k X.V Y.V Z.V).conj ((pairEnd a b t).rTensor Z.V)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' h h' => simp only [map_add, h, h', LinearMap.rTensor_add]
  | tmul x y =>
    rw [legPair_tmul, map_mul, act₃_legι_zero, act₃_legι_one, hX, hY,
      PowerSeries.mapAlgHom_apply, PowerSeries.mapAlgHom_apply, PowerSeries.mapAlgHom_apply,
      PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_C, ← map_mul]
    refine congrArg _ (TensorProduct.ext_threefold' fun v w z => ?_)
    rfl

theorem act₃_legPair_one_two_of_constant (hY : ∀ x, Y.ρ x = PowerSeries.C (b x))
    (hZ : ∀ x, Z.ρ x = PowerSeries.C (c x)) (t : g ⊗[k] g) :
    act₃ X Y Z (legPair k g 3 1 2 t) = PowerSeries.C ((pairEnd b c t).lTensor X.V) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add t t' h h' => simp only [map_add, h, h', LinearMap.lTensor_add]
  | tmul x y =>
    rw [legPair_tmul, map_mul, act₃_legι_one, act₃_legι_two, hY, hZ,
      PowerSeries.mapAlgHom_apply, PowerSeries.mapAlgHom_apply, PowerSeries.mapAlgHom_apply,
      PowerSeries.mapAlgHom_apply, PowerSeries.map_C, PowerSeries.map_C, PowerSeries.map_C,
      PowerSeries.map_C, ← map_mul]
    refine congrArg _ (TensorProduct.ext_threefold' fun v w z => ?_)
    rfl

end

section Eval

variable {A B : Type*} [Ring A] [Algebra k A] [Ring B] [Algebra k B]

/-- A homomorphism into series that sends two elements to constants sends the value of a series
in two variables on them to its value on the constants. -/
theorem extend_eval_of_C (θ : A →ₐ[k] PowerSeries B)
    (Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))) {p q : A} {P Q : B}
    (hp : θ p = PowerSeries.C P) (hq : θ q = PowerSeries.C Q) :
    PowerSeries.extend θ.toRingHom (Associator.eval Φ p q) = Associator.eval Φ P Q := by
  have hC : ∀ w, θ (FreeAlgebra.lift k ![p, q] w) =
      PowerSeries.C (FreeAlgebra.lift k ![P, Q] w) := by
    intro w
    induction w using FreeAlgebra.induction with
    | grade0 r =>
      rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, PowerSeries.algebraMap_apply]
    | grade1 i =>
      rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply]
      fin_cases i
      exacts [hp, hq]
    | mul x y hx hy => simp only [map_mul, hx, hy]
    | add x y hx hy => simp only [map_add, hx, hy]
  ext N
  rw [PowerSeries.coeff_extend, Finset.sum_eq_single (N, 0)]
  · rw [Associator.coeff_eval, Associator.coeff_eval]
    change PowerSeries.coeff 0 (θ _) = _
    rw [hC, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_C]
  · rintro ⟨i, j⟩ h hne
    have hj : j ≠ 0 := by
      rintro rfl
      simp only [Finset.mem_antidiagonal, add_zero] at h
      exact hne (by rw [h])
    rw [Associator.coeff_eval]
    change PowerSeries.coeff j (θ _) = _
    rw [hC, PowerSeries.coeff_C, if_neg hj]
  · intro h
    simp at h

/-- A homomorphism into series that sends an element to a constant sends the exponential series
of the element to that of the constant. -/
theorem extend_halfExp_of_C [Algebra ℚ k] (θ : A →ₐ[k] PowerSeries B) {p : A} {P : B}
    (hp : θ p = PowerSeries.C P) :
    PowerSeries.extend θ.toRingHom (PowerSeries.halfExp k p) = PowerSeries.halfExp k P := by
  ext N
  rw [PowerSeries.coeff_extend, Finset.sum_eq_single (N, 0)]
  · rw [PowerSeries.coeff_halfExp, PowerSeries.coeff_halfExp]
    change PowerSeries.coeff 0 (θ _) = _
    rw [map_smul, map_pow, hp, ← map_pow, PowerSeries.coeff_smul, PowerSeries.coeff_C, if_pos rfl]
  · rintro ⟨i, j⟩ h hne
    have hj : j ≠ 0 := by
      rintro rfl
      simp only [Finset.mem_antidiagonal, add_zero] at h
      exact hne (by rw [h])
    rw [PowerSeries.coeff_halfExp]
    change PowerSeries.coeff j (θ _) = _
    rw [map_smul, map_pow, hp, ← map_pow, PowerSeries.coeff_smul, PowerSeries.coeff_C, if_neg hj,
      smul_zero]
  · intro h
    simp at h

end Eval

section Constraints

variable {X Y Z : TopologicallyFreeLieModule k g} {a : g →ₗ[k] Module.End k X.V}
  {b : g →ₗ[k] Module.End k Y.V} {c : g →ₗ[k] Module.End k Z.V}

/-- The associativity constraint of `Φ(t₁₂, t₂₃)` on three modules with constant actions. -/
theorem assocSeries_eval_of_constant (hX : ∀ x, X.ρ x = PowerSeries.C (a x))
    (hY : ∀ x, Y.ρ x = PowerSeries.C (b x)) (hZ : ∀ x, Z.ρ x = PowerSeries.C (c x))
    {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))} {t : g ⊗[k] g}
    (hu : IsUnit (Associator.eval Φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t)))
    (hi : ∀ n, PowerSeries.coeff n
      (Associator.eval Φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t)) ∈
        UniversalEnvelopingAlgebra.invariants k g 3) :
    assocSeries (Associator.eval Φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t)) X Y Z =
      fun n => PowerSeries.coeff n (Associator.eval Φ
          ((TensorProduct.assoc k X.V Y.V Z.V).conj ((pairEnd a b t).rTensor Z.V))
          ((pairEnd b c t).lTensor X.V)) ∘ₗ
        (TensorProduct.assoc k X.V Y.V Z.V).toLinearMap := by
  rw [assocSeries_of_isUnit hu hi, FormalHom.comp_const, actSeries₃,
    extend_eval_of_C (act₃ X Y Z) Φ (act₃_legPair_zero_one_of_constant hX hY t)
      (act₃_legPair_one_two_of_constant hY hZ t)]
  rfl

/-- The inverse of the associativity constraint of `Φ(t₁₂, t₂₃)` on three modules with constant
actions, for `Ψ` the series with the variables exchanged. -/
theorem assocInvSeries_eval_of_constant (hX : ∀ x, X.ρ x = PowerSeries.C (a x))
    (hY : ∀ x, Y.ρ x = PowerSeries.C (b x)) (hZ : ∀ x, Z.ρ x = PowerSeries.C (c x))
    {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))} {t : g ⊗[k] g}
    (hi : ∀ n, PowerSeries.coeff n
      (Associator.eval Φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t)) ∈
        UniversalEnvelopingAlgebra.invariants k g 3)
    (h₁ : Associator.eval Φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t) *
      Associator.eval Φ (legPair k g 3 1 2 t) (legPair k g 3 0 1 t) = 1)
    (h₂ : Associator.eval Φ (legPair k g 3 1 2 t) (legPair k g 3 0 1 t) *
      Associator.eval Φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t) = 1) :
    assocInvSeries (Associator.eval Φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t)) X Y Z =
      fun n => (TensorProduct.assoc k X.V Y.V Z.V).symm.toLinearMap ∘ₗ
        PowerSeries.coeff n (Associator.eval Φ
          ((pairEnd b c t).lTensor X.V)
          ((TensorProduct.assoc k X.V Y.V Z.V).conj ((pairEnd a b t).rTensor Z.V))) := by
  rw [assocInvSeries_of_mul_eq_one hi h₁ h₂, FormalHom.const_comp, actSeries₃,
    extend_eval_of_C (act₃ X Y Z) Φ (act₃_legPair_one_two_of_constant hY hZ t)
      (act₃_legPair_zero_one_of_constant hX hY t)]
  rfl

/-- The braiding of an invariant tensor on two modules with constant actions. -/
theorem braidSeries_of_constant [Algebra ℚ k] (hX : ∀ x, X.ρ x = PowerSeries.C (a x))
    (hY : ∀ x, Y.ρ x = PowerSeries.C (b x)) {t : g ⊗[k] g} (ht : ∀ x : g, ⁅x, t⁆ = 0) :
    braidSeries t X Y = fun n => (TensorProduct.comm k X.V Y.V).toLinearMap ∘ₗ
      (algebraMap ℚ k ((2 ^ n * (n.factorial : ℚ))⁻¹) • pairEnd a b t ^ n) := by
  rw [braidSeries, FormalHom.const_comp, braidTensor_of_invariant ht, actSeries₂,
    expHalf_eq_halfExp, extend_halfExp_of_C (act₂ X Y) (act₂_legPair_of_constant hX hY t)]
  funext n
  rw [FormalHom.ofSeries_apply, PowerSeries.coeff_halfExp]

end Constraints

section ConstModule

variable {V W Z : Type u} [AddCommGroup V] [Module k V] [Module.Free k V] [AddCommGroup W]
  [Module k W] [Module.Free k W] [AddCommGroup Z] [Module k Z] [Module.Free k Z]
  (ρ : g →ₗ⁅k⁆ Module.End k V) (σ : g →ₗ⁅k⁆ Module.End k W) (τ : g →ₗ⁅k⁆ Module.End k Z)

/-- The Lie algebra homomorphism to constant series of an action of `g` on `V`. -/
noncomputable def constAction (V : Type u) [AddCommGroup V] [Module k V]
    (ρ : g →ₗ⁅k⁆ Module.End k V) : g →ₗ⁅k⁆ PowerSeries (Module.End k V) where
  toFun := fun x => PowerSeries.C (ρ x)
  map_add' := fun x y => by rw [map_add, map_add]
  map_smul' := fun c x => by
    rw [map_smul, RingHom.id_apply]
    ext n : 1
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_C, PowerSeries.coeff_C]
    split_ifs <;> simp
  map_lie' := fun {x y} => by
    rw [LieHom.map_lie, Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul]

/-- The topologically free module `V[[ℏ]]` of an action of `g` on `V`, the action being constant
in `ℏ`. -/
noncomputable abbrev constModule (U : Type u) [hU : AddCommGroup U] [hm : Module k U]
    [hf : Module.Free k U] (ρ : g →ₗ⁅k⁆ Module.End k U) : TopologicallyFreeLieModule k g :=
  @TopologicallyFreeLieModule.mk k _ g _ _ U hU hm hf (ofFormalAction U (constAction U ρ)).toEnd
    (ofFormalAction U (constAction U ρ)).toEnd_smul (ofFormalAction U (constAction U ρ)).toEnd_lie

theorem constModule_ρ (x : g) : (constModule V ρ).ρ x = PowerSeries.C (ρ x) :=
  ρ_ofFormalAction_apply _ _ x

/-- Series that commute with the actions term by term are equivariant. -/
theorem isEquivariant_constModule {f : ℕ → (V →ₗ[k] W)}
    (h : ∀ x n, f n ∘ₗ ρ x = σ x ∘ₗ f n) :
    IsEquivariant (constModule V ρ) (constModule W σ) f := fun x => by
  have hC : ∀ {U : Type u} [AddCommGroup U] [Module k U] (a : Module.End k U),
      FormalHom.ofSeries (PowerSeries.C a) = FormalHom.const a := fun a => funext fun m => by
    rw [FormalHom.ofSeries_apply, PowerSeries.coeff_C]
    cases m <;> rfl
  rw [constModule_ρ, constModule_ρ]
  change FormalHom.comp f (FormalHom.ofSeries (PowerSeries.C (ρ x : Module.End k V))) =
    FormalHom.comp (FormalHom.ofSeries (PowerSeries.C (σ x : Module.End k W))) f
  rw [hC, hC, FormalHom.comp_const, FormalHom.const_comp]
  exact funext (h x)

/-- The tensor product of modules with constant actions is the module of the tensor product of
the actions. -/
theorem tensorObj_constModule (μ : g →ₗ⁅k⁆ Module.End k (V ⊗[k] W))
    (h : ∀ x, μ x = (ρ x).rTensor W + (σ x).lTensor V) :
    tensorObj (constModule V ρ) (constModule W σ) = constModule (V ⊗[k] W) μ := by
  refine congrArg (ofFormalAction (k := k) (g := g) (V ⊗[k] W)) (LieHom.ext fun x => ?_)
  refine ((LieHom.congr_fun (tensorObj_ρ (constModule V ρ) (constModule W σ)) x).symm.trans
    ((tensorObj_ρ_apply (constModule V ρ) (constModule W σ) x).trans ?_))
  rw [constModule_ρ, constModule_ρ]
  change PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k V W) (PowerSeries.C (ρ x)) +
    PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k W V) (PowerSeries.C (σ x)) =
      PowerSeries.C (μ x)
  rw [PowerSeries.mapAlgHom_apply, PowerSeries.mapAlgHom_apply, PowerSeries.map_C,
    PowerSeries.map_C, ← map_add, h]
  rfl

/-- The unit is the module of the zero action on `k`. -/
theorem unit_eq_constModule (μ : g →ₗ⁅k⁆ Module.End k k) (h : ∀ x, μ x = 0) :
    unit k g = constModule k μ := by
  refine congrArg (ofFormalAction (k := k) (g := g) k) (LieHom.ext fun x => ?_)
  change (0 : PowerSeries (Module.End k k)) = PowerSeries.C (μ x)
  rw [h, map_zero]

/-- The associativity constraint of `Φ(t₁₂, t₂₃)` on modules of constant actions. -/
theorem assocSeries_eval_constModule {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
    {t : g ⊗[k] g}
    (hu : IsUnit (Associator.eval Φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t)))
    (hi : ∀ n, PowerSeries.coeff n
      (Associator.eval Φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t)) ∈
        UniversalEnvelopingAlgebra.invariants k g 3) :
    assocSeries (Associator.eval Φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t))
        (constModule V ρ) (constModule W σ) (constModule Z τ) =
      fun n => PowerSeries.coeff n (Associator.eval Φ
          ((TensorProduct.assoc k V W Z).conj
            ((pairEnd ρ.toLinearMap σ.toLinearMap t).rTensor Z))
          ((pairEnd σ.toLinearMap τ.toLinearMap t).lTensor V)) ∘ₗ
        (TensorProduct.assoc k V W Z).toLinearMap :=
  assocSeries_eval_of_constant (X := constModule V ρ) (Y := constModule W σ)
    (Z := constModule Z τ) (a := ρ.toLinearMap) (b := σ.toLinearMap) (c := τ.toLinearMap)
    (constModule_ρ ρ) (constModule_ρ σ) (constModule_ρ τ) hu hi

/-- The inverse constraint of `Φ(t₁₂, t₂₃)` on modules of constant actions. -/
theorem assocInvSeries_eval_constModule {Φ : GradedCompletion (FreeAlgebra.gradedPart k (Fin 2))}
    {t : g ⊗[k] g}
    (hi : ∀ n, PowerSeries.coeff n
      (Associator.eval Φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t)) ∈
        UniversalEnvelopingAlgebra.invariants k g 3)
    (h₁ : Associator.eval Φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t) *
      Associator.eval Φ (legPair k g 3 1 2 t) (legPair k g 3 0 1 t) = 1)
    (h₂ : Associator.eval Φ (legPair k g 3 1 2 t) (legPair k g 3 0 1 t) *
      Associator.eval Φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t) = 1) :
    assocInvSeries (Associator.eval Φ (legPair k g 3 0 1 t) (legPair k g 3 1 2 t))
        (constModule V ρ) (constModule W σ) (constModule Z τ) =
      fun n => (TensorProduct.assoc k V W Z).symm.toLinearMap ∘ₗ
        PowerSeries.coeff n (Associator.eval Φ
          ((pairEnd σ.toLinearMap τ.toLinearMap t).lTensor V)
          ((TensorProduct.assoc k V W Z).conj
            ((pairEnd ρ.toLinearMap σ.toLinearMap t).rTensor Z))) :=
  assocInvSeries_eval_of_constant (X := constModule V ρ) (Y := constModule W σ)
    (Z := constModule Z τ) (a := ρ.toLinearMap) (b := σ.toLinearMap) (c := τ.toLinearMap)
    (constModule_ρ ρ) (constModule_ρ σ) (constModule_ρ τ) hi h₁ h₂

/-- The braiding of an invariant tensor on modules of constant actions. -/
theorem braidSeries_constModule [Algebra ℚ k] {t : g ⊗[k] g} (ht : ∀ x : g, ⁅x, t⁆ = 0) :
    braidSeries t (constModule V ρ) (constModule W σ) =
      fun n => (TensorProduct.comm k V W).toLinearMap ∘ₗ
        (algebraMap ℚ k ((2 ^ n * (n.factorial : ℚ))⁻¹) •
          pairEnd ρ.toLinearMap σ.toLinearMap t ^ n) :=
  braidSeries_of_constant (X := constModule V ρ) (Y := constModule W σ)
    (a := ρ.toLinearMap) (b := σ.toLinearMap) (constModule_ρ ρ) (constModule_ρ σ) ht

end ConstModule

end TopologicallyFreeLieModule
