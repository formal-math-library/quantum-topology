/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.BimoduleTransport
import Canon.Lemmas.FurtherNotions.TransferBimodule

/-!
# The tensor product `O_Y ⊗ f⁻¹D_{Y'}` as a bimodule over differential operators

For a morphism `f : Y ⟶ Y'` with `Y'` smooth over a field of characteristic zero, `D_{Y→Y'}` is
the tensor product `O_Y ⊗_{f⁻¹O_{Y'}} f⁻¹D_{Y'}`. Functions of `Y` multiply the first factor,
operators of `Y'` multiply the second one from the right, and a vector field `v` of `Y` acts by the
chain rule, `v (a ⊗ P) = v a ⊗ P + ∑ⱼ a v(f^*yⱼ) ⊗ ∂ⱼ P` for coordinates `yⱼ` of `Y'`.

## Main definitions

* `ClassicalLanglands.pullbackTransfer f`: the tensor product as a bimodule.

## Main results

* `ClassicalLanglands.nonempty_pullbackTransfer_isoOn`: it is isomorphic to `D_{Y→Y'}`.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite DerivedGeometry FurtherNotions

namespace ClassicalLanglands

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {Y Y' : Over (Spec (CommRingCat.of k))}
  [Smooth Y'.hom] (f : Y ⟶ Y')

/-- The `(D_Y, f⁻¹D_{Y'})`-bimodule `O_Y ⊗_{f⁻¹O_{Y'}} f⁻¹D_{Y'}`. -/
def pullbackTransfer : RelativeBimodule f.left.base (differentialOperatorSheaf Y).obj
    (differentialOperatorSheaf Y').obj :=
  (transferBimodule f).transport (P := (pullbackOperators f).carrier.presheaf)
    (fun U => (transferIsoOn f).app U le_top) fun i x => (transferIsoOn f).app_res i le_top x

/-- **The transfer bimodule `D_{Y→Y'}` is `O_Y ⊗_{f⁻¹O_{Y'}} f⁻¹D_{Y'}`** as a bimodule over the
differential operators of `Y` and `Y'`. -/
def pullbackTransferIso : (pullbackTransfer f).IsoOn (transferBimodule f) ⊤ :=
  (transferBimodule f).transportIso (P := (pullbackOperators f).carrier.presheaf)
    (fun U => (transferIsoOn f).app U le_top) fun i x => (transferIsoOn f).app_res i le_top x

/-- The left action of the operators of `Y`. -/
def pullbackLeftAction (U : Y.left.Opens) :
    differentialOperatorsOn Y U →+* AddMonoid.End ((pullbackTransfer f).carrier.obj (op U)) :=
  Module.toAddMonoidEnd ((differentialOperatorSheaf Y).obj.obj (op U)) _

variable {f} {U : Y.left.Opens} {V : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V)

/-- The section `a ⊗ P`. -/
def pullbackTransferTmul (a : Γ(Y.left, U)) (P : differentialOperatorsOn Y' V) :
    (pullbackTransfer f).carrier.obj (op U) :=
  extendTmul (structureBimodule f) (structureToDifferentialOperatorSheaf Y') ⟨V, h⟩ a P

/-- The isomorphism takes `a ⊗ P` to `P` followed by the pullback of functions and multiplication by
`a`. -/
theorem pullbackTransferIso_tmul (a : Γ(Y.left, U)) (P : differentialOperatorsOn Y' V) :
    (pullbackTransferIso f).app U le_top (pullbackTransferTmul h a P) =
      operatorPairing f ⟨V, h⟩ a P :=
  transferIsoOn_app_extendTmul f ⟨V, h⟩ a P

/-- The isomorphism is linear over the operators of `Y`. -/
theorem pullbackTransferIso_leftAction (Q : differentialOperatorsOn Y U)
    (t : (pullbackTransfer f).carrier.obj (op U)) :
    (pullbackTransferIso f).app U le_top (pullbackLeftAction f U Q t) =
      transferLeftAction f U Q ((pullbackTransferIso f).app U le_top t) :=
  (pullbackTransferIso f).app_smul le_top Q t

/-- Functions of `Y` multiply the first factor. -/
theorem pullbackLeftAction_mulOn (b a : Γ(Y.left, U)) (P : differentialOperatorsOn Y' V) :
    pullbackLeftAction f U (mulOn Y U b) (pullbackTransferTmul h a P) =
      pullbackTransferTmul h (b * a) P := by
  refine ((pullbackTransferIso f).app U le_top).injective
    ((pullbackTransferIso_leftAction _ _).trans ?_)
  refine Eq.trans ?_ (pullbackTransferIso_tmul h (b * a) P).symm
  exact (congrArg _ (pullbackTransferIso_tmul h a P)).trans
    (operatorPairing_mul f ⟨V, h⟩ b a P).symm

/-- Vector fields of `Y` act by the Leibniz rule and the chain rule. -/
theorem pullbackLeftAction_vectorField (hV : IsAffineOpen V) {n : ℕ}
    (c : CoordinateSystem k Γ(Y'.left, V) (Fin n)) {v : differentialOperatorsOn Y U}
    (hv : IsVectorField v) (a : Γ(Y.left, U)) (P : differentialOperatorsOn Y' V) :
    pullbackLeftAction f U v (pullbackTransferTmul h a P) =
      pullbackTransferTmul h (v.1 ⟨U, le_rfl⟩ a) P +
        ∑ j, pullbackTransferTmul h (a * v.1 ⟨U, le_rfl⟩ (pullbackSections f h (c.coord j)))
          ((differentialFrameOn Y' hV c).op j * P) := by
  refine ((pullbackTransferIso f).app U le_top).injective ?_
  rw [pullbackTransferIso_leftAction, map_add, map_sum]
  simp_rw [pullbackTransferIso_tmul]
  exact transferLeftAction_operatorPairing f hV c h hv a P

/-- Operators of `Y'` multiply the second factor from the right. -/
theorem pullbackTransfer_act_tmul (a : Γ(Y.left, U)) (P Q : differentialOperatorsOn Y' V) :
    (pullbackTransfer f).act h (MulOpposite.op Q) (pullbackTransferTmul h a P) =
      pullbackTransferTmul h a (P * Q) := by
  refine ((pullbackTransferIso f).app U le_top).injective
    (((pullbackTransferIso f).app_act le_top h Q _).trans ?_)
  refine Eq.trans ?_ (pullbackTransferIso_tmul h a (P * Q)).symm
  refine (congrArg (transferPrecompose f h Q) (pullbackTransferIso_tmul h a P)).trans ?_
  refine (transferPrecompose_transferLeftAction h Q _ _).trans ?_
  exact congrArg _ (transferPrecompose_mul f h P Q _).symm

variable (f) in
/-- **The transfer bimodule `D_{Y→Y'}` is isomorphic, as a `(D_Y, f⁻¹D_{Y'})`-bimodule, to
`O_Y ⊗_{f⁻¹O_{Y'}} f⁻¹D_{Y'}`.** On the tensor product functions of `Y` multiply the first factor,
operators of `Y'` multiply the second one from the right, and vector fields of `Y` act by the
Leibniz rule and the chain rule. -/
theorem nonempty_pullbackTransfer_isoOn :
    Nonempty ((pullbackTransfer f).IsoOn (transferBimodule f) ⊤) ∧
      ∀ {U : Y.left.Opens} {V : Y'.left.Opens} (h : U ≤ f.left ⁻¹ᵁ V) (a : Γ(Y.left, U))
        (P : differentialOperatorsOn Y' V),
        (∀ b, pullbackLeftAction f U (mulOn Y U b) (pullbackTransferTmul h a P) =
            pullbackTransferTmul h (b * a) P) ∧
          (∀ Q : differentialOperatorsOn Y' V,
            (pullbackTransfer f).act h (MulOpposite.op Q) (pullbackTransferTmul h a P) =
              pullbackTransferTmul h a (P * Q)) ∧
          ∀ (hV : IsAffineOpen V) {n : ℕ} (c : CoordinateSystem k Γ(Y'.left, V) (Fin n))
            {v : differentialOperatorsOn Y U}, IsVectorField v →
            pullbackLeftAction f U v (pullbackTransferTmul h a P) =
              pullbackTransferTmul h (v.1 ⟨U, le_rfl⟩ a) P +
                ∑ j, pullbackTransferTmul h
                  (a * v.1 ⟨U, le_rfl⟩ (pullbackSections f h (c.coord j)))
                    ((differentialFrameOn Y' hV c).op j * P) :=
  ⟨⟨pullbackTransferIso f⟩, fun h a P =>
    ⟨fun b => pullbackLeftAction_mulOn h b a P, pullbackTransfer_act_tmul h a P,
      fun hV _ c _ hv => pullbackLeftAction_vectorField h hV c hv a P⟩⟩

end ClassicalLanglands
