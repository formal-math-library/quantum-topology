/-
Tests for Jordan's action of the elliptic braid group.
-/
import Canon.FurtherTheory.QuantumDModule.JordanAction
import Canon.Lemmas.FurtherTheory.QuantumDModule.CyclicThreeStrands
import Canon.Lemmas.FurtherTheorems.QuantumDModule.Functor
import Canon.QuantumGroup.QuantumDModule.RibbonCompletion.Sanity
import Canon.Topology.EllipticBraid.Presentation.Sanity

/-!
# Tests for Jordan's action

* Every module over `D_U` has exactly one, and it is a functor.
* The operators on two and three strands, and `Y_1` as the double braiding of two modules.
* The functions on `ℤ/3` with a non-degenerate bicharacter: there `X_1` and `Y_1` do not commute.
-/

noncomputable section

namespace FurtherTheory.IsJordanAction

universe u v w

open TensorProduct Hopf Hopf.RibbonCompletion EllipticBraid EllipticBraid.PresentationSanity
  FurtherTheorems.QuantumDModule

variable {k : Type u} {U : Type v} [Field k] [Ring U] [HopfAlgebra k U]

section General

variable {𝓡 : RibbonCompletion k U} [𝓡.LOperators] {V : Hopf.FDRep k U} (hV : 𝓡.category V)
  {M : Type w} [AddCommGroup M] [Module k M] (α : 𝓡.DiffOp →ₐ[k] Module.End k M)

/-- **Existence and uniqueness.** The invariants of every module over `D_U` have exactly one such
action. -/
theorem existsUnique (n : ℕ) :
    let I := momentInvariants (α.comp (DiffOp.adjoint 𝓡)) (tensorPower V (n + 1))
    ∃! ρ : TorusBraidGroup (n + 1) →* (I ≃ₗ[k] I), IsJordanAction 𝓡 hV α ρ := by
  intro I
  obtain ⟨ρ, hρ⟩ := exists_isJordanAction hV α n
  refine ⟨ρ, hρ, fun ρ' h => MonoidHom.eq_of_eqOn_dense (closure_generators n) ?_⟩
  rintro _ (⟨i, rfl⟩ | rfl | rfl)
  · exact LinearEquiv.ext fun z => Subtype.ext ((h.T_apply i z).trans (hρ.T_apply i z).symm)
  · exact LinearEquiv.ext fun z => Subtype.ext ((h.X_apply z).trans (hρ.X_apply z).symm)
  · exact LinearEquiv.ext fun z => Subtype.ext ((h.Y_apply z).trans (hρ.Y_apply z).symm)

variable {hV α}

/-- Value. On three strands `T_1` braids the two factors next to `M` and `T_2` the two others. -/
theorem T_apply_three {ρ} (h : IsJordanAction 𝓡 hV α (n := 2) ρ) (z) :
    (ρ (TorusBraidGroup.T 0) z : (tensorPower V 3).V ⊗[k] M) =
        ((TensorProduct.assoc k (tensorPower V 1).V V.V V.V).symm.conj
          ((𝓡.braiding V V hV hV).lTensor (tensorPower V 1).V)).rTensor M z.1 ∧
      (ρ (TorusBraidGroup.T 1) z : (tensorPower V 3).V ⊗[k] M) =
        (((TensorProduct.assoc k k V.V V.V).symm.conj
          ((𝓡.braiding V V hV hV).lTensor k)).rTensor V.V).rTensor M z.1 :=
  ⟨h.T_apply 0 z, h.T_apply 1 z⟩

/-- Value. The loops of the second point are `X_2 = T_1 X_1 T_1` and `Y_2 = T_1 Y_1 T_1`. -/
theorem X_apply_two {ρ} (h : IsJordanAction 𝓡 hV α (n := 1) ρ) (z) :
    (ρ (TorusBraidGroup.X 1) z : (tensorPower V 2).V ⊗[k] M) =
        𝓡.braidOperator M V hV 2 0 (lastFactorOperator α V 1 (DiffOp.matA 𝓡 V hV)
          (𝓡.braidOperator M V hV 2 0 z)) ∧
      (ρ (TorusBraidGroup.Y 1) z : (tensorPower V 2).V ⊗[k] M) =
        𝓡.braidOperator M V hV 2 0 (lastFactorOperator α V 1 (DiffOp.matB 𝓡 V hV)
          (𝓡.braidOperator M V hV 2 0 z)) := by
  have e : ∀ z, (ρ (TorusBraidGroup.T 0) z : (tensorPower V 2).V ⊗[k] M) =
    𝓡.braidOperator M V hV 2 0 z := fun z => h.T_apply 0 z
  constructor
  · rw [← e, ← h.X_apply, ← e, show (TorusBraidGroup.X 1 : TorusBraidGroup 2) = _ from
      (t_mul_x_mul_t (n := 2) 0 0 1 rfl rfl).symm, map_mul, map_mul]
    rfl
  · rw [← e, ← h.Y_apply, ← e, show (TorusBraidGroup.Y 1 : TorusBraidGroup 2) = _ from
      (t_mul_y_mul_t (n := 2) 0 0 1 rfl rfl).symm, map_mul, map_mul]
    rfl

/-- Value. Where `M` is over `U` a module of the class, `Y_1` is its double braiding with the factor
`V` next to it. -/
theorem Y_apply_doubleBraiding {N : Hopf.FDRep k U} (hN : 𝓡.category N)
    {β : 𝓡.DiffOp →ₐ[k] Module.End k N.V} (hβ : ∀ x, β (DiffOp.ofU 𝓡 x) = N.ρ x) {n : ℕ} {ρ}
    (h : IsJordanAction 𝓡 hV β (n := n) ρ) (z) :
    (ρ (TorusBraidGroup.Y 0) z : (tensorPower V (n + 1)).V ⊗[k] N.V) =
      (TensorProduct.assoc k (tensorPower V n).V V.V N.V).symm.conj
        ((𝓡.braiding N V hN hV ∘ₗ 𝓡.braiding V N hV hN).lTensor (tensorPower V n).V) z.1 := by
  have e : ∀ t : Module.End k V.V ⊗[k] U, actOn k V.V 𝓡.DiffOp β
      (((DiffOp.proj 𝓡).toLinearMap ∘ₗ DiffOp.generatorU 𝓡).lTensor _ t) =
        actOn k V.V U N.ρ t := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add s t hs ht => simp only [map_add, hs, ht]
    | tmul f x => exact congrArg (fun T => Module.endTensorEndAlgHom (R := k) (S := k) (A := k)
        (f ⊗ₜ[k] T)) (hβ x)
  refine (h.Y_apply z).trans (LinearMap.congr_fun (congrArg (fun T : Module.End k (V.V ⊗[k] N.V) =>
    (TensorProduct.assoc k (tensorPower V n).V V.V N.V).symm.conj
      (T.lTensor (tensorPower V n).V)) ?_) z.1)
  exact (e _).trans (Sanity.actOn_monodromy 𝓡 V N hV hN)

/-- **A functor.** A map of modules over `D_U` carries invariants to invariants and commutes with
the two actions. -/
theorem map_apply {M' : Type w} [AddCommGroup M'] [Module k M']
    {α' : 𝓡.DiffOp →ₐ[k] Module.End k M'} {f : M →ₗ[k] M'} (hf : ∀ d m, f (α d m) = α' d (f m))
    {n : ℕ} {ρ ρ'} (h : IsJordanAction 𝓡 hV α (n := n) ρ) (h' : IsJordanAction 𝓡 hV α' (n := n) ρ')
    (g : TorusBraidGroup (n + 1)) (z) :
    ∃ hz, (ρ' g ⟨f.lTensor (tensorPower V (n + 1)).V z.1, hz⟩ :
      (tensorPower V (n + 1)).V ⊗[k] M') = f.lTensor _ (ρ g z).1 :=
  ⟨_, lTensor_apply h h' (fun d => LinearMap.ext (hf d)) g z⟩

end General

section Examples

open CyclicThreeStrands

/-- Example. The group algebra of `ℤ/3` has an R-matrix from a non-degenerate bicharacter. Take for
`V` the sum of its characters `χ^c`, with basis vectors `e_c`, and for `M` the functions on `ℤ/3`.
On `e_a ⊗ e_b ⊗ e_c ⊗ ψ` with `a + b + c = 0` the elements `T_1` and `T_2` exchange two indices and
multiply by a power of `ζ`, `X_1` multiplies `ψ` by `χ^c` and `Y_1` translates it by `c`. -/
theorem exists_cyclicThree {k : Type} [Field k] [Invertible (3 : k)] {ζ : k}
    (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ∃ α : (CyclicThree.completion hζ).DiffOp →ₐ[k] Module.End k (Multiplicative (ZMod 3) → k),
      (∀ g ψ p, α (DiffOp.ofU _ (MonoidAlgebra.of k _ g)) ψ p = ψ (g⁻¹ * p)) ∧
      (∀ W hW ω ψ p, α (entry _ ω (DiffOp.matA _ W hW)) ψ p =
        ω (W.ρ (MonoidAlgebra.of k _ p)) * ψ p) ∧
      ∃ ρ, IsJordanAction _ (category_strand hζ) α (n := 2) ρ ∧
        ∀ a b c, a + b + c = 0 → ∀ ψ, ∃ z, z.1 = vec hζ a b c ψ ∧
          (ρ (TorusBraidGroup.T 0) z).1 = vec hζ a c b (ζ ^ (b.val * c.val) • ψ) ∧
          (ρ (TorusBraidGroup.T 1) z).1 = vec hζ b a c (ζ ^ (a.val * b.val) • ψ) ∧
          (ρ (TorusBraidGroup.X 0) z).1 =
            vec hζ a b c (fun p => CyclicThree.character hζ p ^ c.val * ψ p) ∧
          (ρ (TorusBraidGroup.Y 0) z).1 =
            vec hζ a b c (fun p => ψ (Multiplicative.ofAdd c * p)) := by
  refine (exists_functionRep hζ).imp fun α h => ⟨h.1, h.2.1, ?_⟩
  refine (exists_isJordanAction (category_strand hζ) α 2).imp fun ρ hρ => ⟨hρ, fun a b c h0 ψ => ?_⟩
  refine ⟨⟨_, h.2.2 a b c h0 ψ⟩, rfl, ?_, ?_, ?_, ?_⟩
  · exact (hρ.T_apply 0 _).trans (braidOperator_vec hζ a b c ψ).1
  · exact (hρ.T_apply 1 _).trans (braidOperator_vec hζ a b c ψ).2
  · exact (hρ.X_apply _).trans (lastFactorOperator_matA h.2.1 a b c ψ)
  · exact (hρ.Y_apply _).trans (lastFactorOperator_matB h.1 a b c ψ)

/-- Non-example. There the trivial action is not Jordan's, as `T_1` takes `e_0 ⊗ e_1 ⊗ e_2 ⊗ ψ` to
another vector. -/
theorem not_one {k : Type} [Field k] [Invertible (3 : k)] {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0) :
    ∃ α : (CyclicThree.completion hζ).DiffOp →ₐ[k] Module.End k (Multiplicative (ZMod 3) → k),
      ¬ IsJordanAction _ (category_strand hζ) α (n := 2) 1 := by
  obtain ⟨α, -, -, hmem⟩ := exists_functionRep hζ
  refine ⟨α, fun h => ?_⟩
  have e := (h.T_apply 0 ⟨_, hmem 0 1 2 rfl 1⟩).trans (braidOperator_vec hζ 0 1 2 1).1
  exact absurd (vec_inj hζ one_ne_zero e).1.2.1 (by decide)

end Examples

end FurtherTheory.IsJordanAction

end
