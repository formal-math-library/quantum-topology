import Canon.Lemmas.DrinfeldCategory.Action
import Canon.Lemmas.DrinfeldCategory.Pentagon

/-!
# The regular module of a Lie algebra and the faithfulness of its tensor powers

The enveloping algebra `U(g)` of a Lie algebra `g` over a commutative ring `k`, when it is free
over `k`, gives the topologically free module `U(g)[[ℏ]]` on which `g` acts by left
multiplication.  The actions of the series in `U(g)^{⊗ 2}` and `U(g)^{⊗ 3}` on its tensor square
and its tensor cube are faithful: a series is determined by its action, since it is the image of
`1 ⊗ 1` or `1 ⊗ (1 ⊗ 1)`.

## Main definitions

* `TopologicallyFreeLieModule.regular k g`: the regular module.

## Main results

* `TopologicallyFreeLieModule.act₂_tprod`, `TopologicallyFreeLieModule.act₃_tprod`: a pure tensor
  of `U(g)^{⊗ 2}` or `U(g)^{⊗ 3}` acts on a tensor product of modules factor by factor.
* `TopologicallyFreeLieModule.regular_act`: the enveloping algebra acts on the regular module by
  left multiplication, without higher terms in `ℏ`.
* `TopologicallyFreeLieModule.actSeries₂_regular_injective`,
  `TopologicallyFreeLieModule.actSeries₃_regular_injective`: faithfulness.
-/

universe u

open scoped TensorProduct

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace PowerSeries

/-- A scalar multiple of a constant series is the constant series of the scalar multiple. -/
private theorem smul_C {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (r : R) (a : A) :
    r • (C a : PowerSeries A) = C (r • a) := by
  rw [Algebra.smul_def, algebraMap_apply, ← map_mul, ← Algebra.smul_def]

variable {A B : Type*} [Semiring A] [Semiring B]

/-- The extension to series of a ring homomorphism into the constant series is injective as soon
as the homomorphism has a retraction. -/
private theorem extend_injective_of_forall_eq_C (θ : A →+* PowerSeries B) (E : B → A)
    (h : ∀ a, ∃ b, θ a = C b ∧ E b = a) : Function.Injective (extend θ) := by
  have key : ∀ (Φ : PowerSeries A) (N : ℕ) (b : B), θ (coeff N Φ) = C b →
      coeff N (extend θ Φ) = b := fun Φ N b hb => by
    rw [coeff_extend, Finset.sum_eq_single (N, 0)]
    · rw [hb, coeff_zero_C]
    · rintro ⟨p, q⟩ hpq hne
      obtain ⟨c, hc, -⟩ := h (coeff p Φ)
      have hq : q ≠ 0 := by
        rintro rfl
        rw [Finset.mem_antidiagonal, add_zero] at hpq
        exact hne (Prod.ext hpq rfl)
      rw [hc, coeff_C, if_neg hq]
    · intro hN
      exact absurd (by rw [Finset.mem_antidiagonal, add_zero]) hN
  intro Ψ Ψ' hΨ
  ext N
  obtain ⟨b, hb, hE⟩ := h (coeff N Ψ)
  obtain ⟨b', hb', hE'⟩ := h (coeff N Ψ')
  rw [← hE, ← hE', ← key Ψ N b hb, ← key Ψ' N b' hb', hΨ]

end PowerSeries

namespace TopologicallyFreeLieModule

open UniversalEnvelopingAlgebra

section Constant

variable {k : Type u} [CommRing k] {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- Tensoring a constant series of endomorphisms with an identity on the right, coefficient by
coefficient, gives a constant series. -/
private theorem mapAlgHom_rTensorAlgHom_C (b : Module.End k V) :
    PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k V W) (PowerSeries.C b) =
      PowerSeries.C (b.rTensor W) := by
  rw [PowerSeries.mapAlgHom_apply, PowerSeries.map_C]
  rfl

/-- Tensoring a constant series of endomorphisms with an identity on the left, coefficient by
coefficient, gives a constant series. -/
private theorem mapAlgHom_lTensorAlgHom_C (b : Module.End k V) :
    PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k V W) (PowerSeries.C b) =
      PowerSeries.C (b.lTensor W) := by
  rw [PowerSeries.mapAlgHom_apply, PowerSeries.map_C]
  rfl

end Constant

section Pure

variable {k : Type u} [CommRing k] {g : Type u} [LieRing g] [LieAlgebra k g]
  (X Y Z : TopologicallyFreeLieModule k g)

/-- The action of a pure tensor of `U(g) ⊗ U(g)`: the first factor acts on the first module and
the second factor on the second module. -/
theorem act₂_tprod (f : Fin 2 → UniversalEnvelopingAlgebra k g) :
    act₂ X Y (PiTensorProduct.tprod k f) =
      PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V Y.V) (X.act (f 0)) *
        PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Y.V X.V) (Y.act (f 1)) := by
  have hf : PiTensorProduct.tprod k f =
      PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0 (f 0) *
        PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1 (f 1) := by
    rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
      PiTensorProduct.tprod_mul_tprod]
    congr 1
    funext i
    fin_cases i <;> simp
  rw [hf, map_mul, act₂, PiTensorProduct.liftCommute_single, PiTensorProduct.liftCommute_single]
  rfl

/-- The action of a pure tensor of `U(g) ⊗ U(g) ⊗ U(g)`, factor by factor. -/
theorem act₃_tprod (f : Fin 3 → UniversalEnvelopingAlgebra k g) :
    act₃ X Y Z (PiTensorProduct.tprod k f) =
      PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k X.V (Y.V ⊗[k] Z.V)) (X.act (f 0)) *
        (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V)
            (PowerSeries.mapAlgHom (Module.End.rTensorAlgHom k Y.V Z.V) (Y.act (f 1))) *
          PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (Y.V ⊗[k] Z.V) X.V)
            (PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k Z.V Y.V) (Z.act (f 2)))) := by
  have hf : PiTensorProduct.tprod k f =
      PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 0 (f 0) *
        (PiTensorProduct.singleAlgHom (R := k)
            (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 1 (f 1) *
          PiTensorProduct.singleAlgHom (R := k)
            (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 2 (f 2)) := by
    rw [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
      PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod,
      PiTensorProduct.tprod_mul_tprod]
    congr 1
    funext i
    fin_cases i <;> simp
  rw [hf, map_mul, map_mul, act₃, PiTensorProduct.liftCommute_single,
    PiTensorProduct.liftCommute_single, PiTensorProduct.liftCommute_single]
  rfl

variable {X Y Z}

/-- If the enveloping algebra acts on two modules by constant series, then a pure tensor of
`U(g) ⊗ U(g)` acts on their tensor product by a constant series. -/
theorem act₂_tprod_of_act_eq_C {LX : UniversalEnvelopingAlgebra k g → Module.End k X.V}
    {LY : UniversalEnvelopingAlgebra k g → Module.End k Y.V}
    (hX : ∀ a, X.act a = PowerSeries.C (LX a)) (hY : ∀ a, Y.act a = PowerSeries.C (LY a))
    (f : Fin 2 → UniversalEnvelopingAlgebra k g) :
    act₂ X Y (PiTensorProduct.tprod k f) =
      PowerSeries.C ((LX (f 0)).rTensor Y.V * (LY (f 1)).lTensor X.V) := by
  rw [act₂_tprod, hX, hY, mapAlgHom_rTensorAlgHom_C, mapAlgHom_lTensorAlgHom_C, ← map_mul]

/-- If the enveloping algebra acts on three modules by constant series, then a pure tensor of
`U(g) ⊗ U(g) ⊗ U(g)` acts on their tensor product by a constant series. -/
theorem act₃_tprod_of_act_eq_C {LX : UniversalEnvelopingAlgebra k g → Module.End k X.V}
    {LY : UniversalEnvelopingAlgebra k g → Module.End k Y.V}
    {LZ : UniversalEnvelopingAlgebra k g → Module.End k Z.V}
    (hX : ∀ a, X.act a = PowerSeries.C (LX a)) (hY : ∀ a, Y.act a = PowerSeries.C (LY a))
    (hZ : ∀ a, Z.act a = PowerSeries.C (LZ a)) (f : Fin 3 → UniversalEnvelopingAlgebra k g) :
    act₃ X Y Z (PiTensorProduct.tprod k f) =
      PowerSeries.C ((LX (f 0)).rTensor (Y.V ⊗[k] Z.V) *
        (((LY (f 1)).rTensor Z.V).lTensor X.V * ((LZ (f 2)).lTensor Y.V).lTensor X.V)) := by
  rw [act₃_tprod, hX, hY, hZ, mapAlgHom_rTensorAlgHom_C, mapAlgHom_rTensorAlgHom_C,
    mapAlgHom_lTensorAlgHom_C, mapAlgHom_lTensorAlgHom_C, mapAlgHom_lTensorAlgHom_C, ← map_mul,
    ← map_mul]

end Pure

variable (k : Type u) [CommRing k] (g : Type u) [LieRing g] [LieAlgebra k g]

/-- The homomorphism of algebras from `U(g)` to the series of endomorphisms of `U(g)` that sends
an element to the constant series of the left multiplication by it. -/
noncomputable def regularHom :
    UniversalEnvelopingAlgebra k g →ₐ[k]
      PowerSeries (Module.End k (UniversalEnvelopingAlgebra k g)) :=
  { (PowerSeries.C : Module.End k (UniversalEnvelopingAlgebra k g) →+* _).comp
      (Algebra.lmul k (UniversalEnvelopingAlgebra k g)).toRingHom with
    commutes' := fun c => by
      change PowerSeries.C (Algebra.lmul k (UniversalEnvelopingAlgebra k g) (algebraMap k _ c)) = _
      rw [AlgHom.commutes, PowerSeries.algebraMap_apply] }

variable [Module.Free k (UniversalEnvelopingAlgebra k g)]

/-- The regular module of a Lie algebra `g` whose enveloping algebra is free over `k`: the
module `U(g)[[ℏ]]` on which `g` acts by left multiplication. -/
noncomputable def regular : TopologicallyFreeLieModule k g :=
  ofFormalAction (UniversalEnvelopingAlgebra k g)
    ((regularHom k g).toLieHom.comp (UniversalEnvelopingAlgebra.ι k))

theorem regular_ρ (x : g) :
    (regular k g).ρ x = PowerSeries.C (LinearMap.mulLeft k (UniversalEnvelopingAlgebra.ι k x)) :=
  ρ_ofFormalAction_apply _ _ x

/-- The enveloping algebra acts on the regular module by left multiplication. -/
theorem regular_act (a : UniversalEnvelopingAlgebra k g) :
    (regular k g).act a = PowerSeries.C (LinearMap.mulLeft k a) := by
  have h : (regular k g).act = regularHom k g := by
    refine hom_ext (R := k) (L := g) (LieHom.ext fun x => ?_)
    change (regular k g).act (ι k x) = regularHom k g (ι k x)
    rw [act_ι, regular_ρ]
    rfl
  rw [h]
  rfl

/-- A series in `U(g)^{⊗ 2}` is determined by its action on the tensor square of the regular
module. -/
theorem actSeries₂_regular_injective :
    Function.Injective (actSeries₂ (regular k g) (regular k g)) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g →ₗ[k]
      ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g,
      ∀ f : Fin 2 → UniversalEnvelopingAlgebra k g,
        m (f 0 ⊗ₜ[k] f 1) = PiTensorProduct.tprod k f := by
    refine ⟨TensorProduct.lift ((LinearMap.mul k _).compl₁₂
      (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 0).toLinearMap
      (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 2 => UniversalEnvelopingAlgebra k g) 1).toLinearMap), fun f => ?_⟩
    rw [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, PiTensorProduct.singleAlgHom_apply,
      PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
    congr 1
    funext i
    fin_cases i <;> simp
  have claim : ∀ a : ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g,
      ∃ b : Module.End k (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g),
        act₂ (regular k g) (regular k g) a = PowerSeries.C b ∧ m (b (1 ⊗ₜ[k] 1)) = a := by
    intro a
    induction a using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      refine ⟨r • ((LinearMap.mulLeft k (f 0)).rTensor (UniversalEnvelopingAlgebra k g) *
        (LinearMap.mulLeft k (f 1)).lTensor (UniversalEnvelopingAlgebra k g)), ?_, ?_⟩
      · rw [map_smul, act₂_tprod_of_act_eq_C (regular_act k g) (regular_act k g) f,
          PowerSeries.smul_C]
        rfl
      · rw [LinearMap.smul_apply, map_smul, Module.End.mul_apply, LinearMap.lTensor_tmul,
          LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, LinearMap.mulLeft_apply, mul_one,
          mul_one, hm]
    | add x y hx hy =>
      obtain ⟨b₁, h₁, e₁⟩ := hx
      obtain ⟨b₂, h₂, e₂⟩ := hy
      exact ⟨b₁ + b₂, by rw [map_add, h₁, h₂]; exact (map_add PowerSeries.C b₁ b₂).symm,
        by rw [LinearMap.add_apply, map_add, e₁, e₂]⟩
  exact PowerSeries.extend_injective_of_forall_eq_C _
    (fun b : Module.End k (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) =>
      m (b (1 ⊗ₜ[k] 1))) claim

/-- A series in `U(g)^{⊗ 3}` is determined by its action on the tensor cube of the regular
module. -/
theorem actSeries₃_regular_injective :
    Function.Injective (actSeries₃ (regular k g) (regular k g) (regular k g)) := by
  classical
  obtain ⟨m, hm⟩ : ∃ m : UniversalEnvelopingAlgebra k g ⊗[k]
        (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) →ₗ[k]
      ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g,
      ∀ f : Fin 3 → UniversalEnvelopingAlgebra k g,
        m (f 0 ⊗ₜ[k] (f 1 ⊗ₜ[k] f 2)) = PiTensorProduct.tprod k f := by
    refine ⟨TensorProduct.lift ((LinearMap.mul k _).compl₁₂
      (PiTensorProduct.singleAlgHom (R := k)
        (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 0).toLinearMap
      (TensorProduct.lift ((LinearMap.mul k _).compl₁₂
        (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 1).toLinearMap
        (PiTensorProduct.singleAlgHom (R := k)
          (A := fun _ : Fin 3 => UniversalEnvelopingAlgebra k g) 2).toLinearMap))),
      fun f => ?_⟩
    rw [TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, TensorProduct.lift.tmul,
      LinearMap.compl₁₂_apply, LinearMap.mul_apply', LinearMap.mul_apply',
      AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply, AlgHom.toLinearMap_apply,
      PiTensorProduct.singleAlgHom_apply, PiTensorProduct.singleAlgHom_apply,
      PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod,
      PiTensorProduct.tprod_mul_tprod]
    congr 1
    funext i
    fin_cases i <;> simp
  have claim : ∀ a : ⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g,
      ∃ b : Module.End k (UniversalEnvelopingAlgebra k g ⊗[k]
          (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)),
        act₃ (regular k g) (regular k g) (regular k g) a = PowerSeries.C b ∧
          m (b (1 ⊗ₜ[k] (1 ⊗ₜ[k] 1))) = a := by
    intro a
    induction a using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      refine ⟨r • ((LinearMap.mulLeft k (f 0)).rTensor
          (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g) *
        (((LinearMap.mulLeft k (f 1)).rTensor (UniversalEnvelopingAlgebra k g)).lTensor
            (UniversalEnvelopingAlgebra k g) *
          ((LinearMap.mulLeft k (f 2)).lTensor (UniversalEnvelopingAlgebra k g)).lTensor
            (UniversalEnvelopingAlgebra k g))), ?_, ?_⟩
      · rw [map_smul, act₃_tprod_of_act_eq_C (regular_act k g) (regular_act k g)
          (regular_act k g) f, PowerSeries.smul_C]
        rfl
      · simp only [LinearMap.smul_apply, map_smul, Module.End.mul_apply, LinearMap.lTensor_tmul,
          LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, mul_one, hm]
    | add x y hx hy =>
      obtain ⟨b₁, h₁, e₁⟩ := hx
      obtain ⟨b₂, h₂, e₂⟩ := hy
      exact ⟨b₁ + b₂, by rw [map_add, h₁, h₂]; exact (map_add PowerSeries.C b₁ b₂).symm,
        by rw [LinearMap.add_apply, map_add, e₁, e₂]⟩
  exact PowerSeries.extend_injective_of_forall_eq_C _
    (fun b : Module.End k (UniversalEnvelopingAlgebra k g ⊗[k]
        (UniversalEnvelopingAlgebra k g ⊗[k] UniversalEnvelopingAlgebra k g)) =>
      m (b (1 ⊗ₜ[k] (1 ⊗ₜ[k] 1)))) claim

set_option maxSynthPendingDepth 3 in
/-- A series in `U(g)^{⊗ 4}` is determined by its action on the fourfold tensor power of the
regular module. -/
theorem actSeries₄_regular_injective :
    Function.Injective (actSeries₄ (regular k g) (regular k g) (regular k g) (regular k g)) := by
  classical
  let U := UniversalEnvelopingAlgebra k g
  let s : Fin 4 → (U →ₐ[k] ⨂[k] (_ : Fin 4), U) := fun i =>
    PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 4 => U) i
  let m : U ⊗[k] (U ⊗[k] (U ⊗[k] U)) →ₗ[k] ⨂[k] (_ : Fin 4), U :=
    LinearMap.mul' k _ ∘ₗ TensorProduct.map (s 0).toLinearMap
      (LinearMap.mul' k _ ∘ₗ TensorProduct.map (s 1).toLinearMap
        (LinearMap.mul' k _ ∘ₗ TensorProduct.map (s 2).toLinearMap (s 3).toLinearMap))
  have hm : ∀ f : Fin 4 → U, m (f 0 ⊗ₜ[k] (f 1 ⊗ₜ[k] (f 2 ⊗ₜ[k] f 3))) =
      PiTensorProduct.tprod k f := fun f => by
    simp only [m, s, U, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
      AlgHom.toLinearMap_apply, PiTensorProduct.singleAlgHom_apply,
      PiTensorProduct.tprod_mul_tprod]
    congr 1
    funext i
    fin_cases i <;> simp
  have hsplit : ∀ f : Fin 4 → U, PiTensorProduct.tprod k f =
      s 0 (f 0) * legs k g (Fin.succEmb 3) (PiTensorProduct.tprod k (Fin.tail f)) := fun f => by
    have e₃ : PiTensorProduct.tprod k (Fin.tail f) =
        PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 0 (f 1) *
          (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 1 (f 2) *
            PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 3 => U) 2 (f 3)) := by
      simp only [PiTensorProduct.singleAlgHom_apply, PiTensorProduct.tprod_mul_tprod]
      congr 1
      funext i
      fin_cases i <;> simp [Fin.tail]
    rw [← hm, e₃, map_mul, map_mul, legs_singleAlgHom, legs_singleAlgHom, legs_singleAlgHom]
    simp only [m, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.mul'_apply,
      AlgHom.toLinearMap_apply]
    rfl
  have claim : ∀ a : ⨂[k] (_ : Fin 4), U,
      ∃ b : Module.End k (U ⊗[k] (U ⊗[k] (U ⊗[k] U))),
        act₄ (regular k g) (regular k g) (regular k g) (regular k g) a = PowerSeries.C b ∧
          m (b (1 ⊗ₜ[k] (1 ⊗ₜ[k] (1 ⊗ₜ[k] 1)))) = a := by
    intro a
    induction a using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      refine ⟨r • ((LinearMap.mulLeft k (f 0)).rTensor (U ⊗[k] (U ⊗[k] U)) *
        ((LinearMap.mulLeft k (f 1)).rTensor (U ⊗[k] U) *
          (((LinearMap.mulLeft k (f 2)).rTensor U).lTensor U *
            ((LinearMap.mulLeft k (f 3)).lTensor U).lTensor U)).lTensor U), ?_, ?_⟩
      · rw [hsplit, map_smul, map_mul]
        have h₀ : act₄ (regular k g) (regular k g) (regular k g) (regular k g) (s 0 (f 0)) =
            PowerSeries.C ((LinearMap.mulLeft k (f 0)).rTensor (U ⊗[k] (U ⊗[k] U))) := by
          rw [act₄, PiTensorProduct.liftCommute_single, actLeg₄_zero, AlgHom.comp_apply,
            regular_act]
          exact mapAlgHom_rTensorAlgHom_C _
        have h₁ := AlgHom.congr_fun (mapAlgHom_lTensor_comp_act₃ (regular k g) (regular k g)
          (regular k g) (regular k g)) (PiTensorProduct.tprod k (Fin.tail f))
        rw [AlgHom.comp_apply, AlgHom.comp_apply, act₃_tprod_of_act_eq_C (regular_act k g)
          (regular_act k g) (regular_act k g)] at h₁
        rw [h₀, ← h₁]
        have h₂ : ∀ b : Module.End k (U ⊗[k] (U ⊗[k] U)),
            PowerSeries.mapAlgHom (Module.End.lTensorAlgHom k (U ⊗[k] (U ⊗[k] U)) U)
              (PowerSeries.C b) = PowerSeries.C (b.lTensor U) := mapAlgHom_lTensorAlgHom_C
        refine (congrArg (fun q => r • (PowerSeries.C _ * q)) (h₂ _)).trans ?_
        exact ((congrArg (r • ·) (map_mul PowerSeries.C _ _).symm).trans
          (PowerSeries.smul_C r _))
      · simp only [LinearMap.smul_apply, map_smul, Module.End.mul_apply, LinearMap.lTensor_tmul,
          LinearMap.rTensor_tmul, LinearMap.mulLeft_apply, mul_one, hm, U]
    | add x y hx hy =>
      obtain ⟨b₁, h₁, e₁⟩ := hx
      obtain ⟨b₂, h₂, e₂⟩ := hy
      exact ⟨b₁ + b₂, by rw [map_add, h₁, h₂]; exact (map_add PowerSeries.C b₁ b₂).symm,
        by rw [LinearMap.add_apply, map_add, e₁, e₂]⟩
  exact PowerSeries.extend_injective_of_forall_eq_C _
    (fun b : Module.End k (U ⊗[k] (U ⊗[k] (U ⊗[k] U))) =>
      m (b (1 ⊗ₜ[k] (1 ⊗ₜ[k] (1 ⊗ₜ[k] 1))))) claim

end TopologicallyFreeLieModule
