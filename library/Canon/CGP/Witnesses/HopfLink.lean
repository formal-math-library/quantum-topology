import Canon.CGP.ModifiedDim
import Canon.Lemmas.QuantumGroup.UnrolledHopfLink
import Canon.QuantumGroup.UnrolledTwist
import Canon.RibbonDiagram.Renormalized
import Canon.RibbonDiagram.Witnesses.Links

/-!
# The renormalised invariant of the Hopf link coloured by typical modules

For the weight modules of the unrolled quantum group of `sl(2)` at `q = exp (π i / r)`, the
renormalised invariant `F'` of the Hopf link with linking number `1` and framings `0` whose
components are coloured by the modules `V_α` and `V_β` is `(-1) ^ (r - 1) r q ^ (α β)`: the
modified dimension `d(α)` times the scalar `∑_{j < r} q ^ (α (β + r - 1 - 2 j))` of the open
Hopf link of `V_β` around `V_α`.  The value is symmetric in `α` and `β`, which is the reason
why the modified dimension makes `F'` independent of the component that is cut.

## Main results

* `RibbonDiagramB.Links.eval_closeSecond`: closing the second of two strands is the right
  partial trace.
* `QuantumGroup.UnrolledSl2.WeightModuleB.isRenormalizedValueAt_hopf_typicalModule`: the value
  of `F'` on the Hopf link.
-/

universe v u

open CategoryTheory MonoidalCategory

namespace RibbonDiagramB

namespace Links

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C]

/-- The evaluation of a diagram with two strands whose second strand is closed by an arc on the
right is the right partial trace of the evaluation of the diagram. -/
theorem eval_closeSecond (θ : 𝟭 C ≅ 𝟭 C) {V W : C}
    (B : RibbonDiagramB C ((pos V).tensor (pos W)) ((pos V).tensor (pos W))) :
    eval θ (closeSecond B) = ModifiedTrace.rightPartialTrace θ W (eval θ B) := by
  have h1 : eval θ ((RibbonDiagramB.id (pos V)).tensor (RibbonDiagramB.cup W)) = V ◁ η_ W Wᘁ :=
    MonoidalCategory.id_tensorHom _ _
  have h2 : eval θ (B.tensor (RibbonDiagramB.id (neg W))) = eval θ B ▷ Wᘁ :=
    MonoidalCategory.tensorHom_id _ _
  have h3 : eval θ ((RibbonDiagramB.id (pos V)).tensor (capRight W)) =
      V ◁ (θ.hom.app W ▷ Wᘁ ≫ (β_ W Wᘁ).hom ≫ ε_ W Wᘁ) := by
    refine (MonoidalCategory.id_tensorHom _ _).trans ?_
    congr 1
    exact congrArg (· ≫ (β_ W Wᘁ).hom ≫ ε_ W Wᘁ) (MonoidalCategory.tensorHom_id _ _)
  have key : ∀ g : V ⊗ W ⟶ V ⊗ W,
      (ρ_ V).inv ≫ (V ◁ η_ W Wᘁ ≫ (α_ V W Wᘁ).inv) ≫ (g ▷ Wᘁ ≫ (α_ V W Wᘁ).hom) ≫
        V ◁ (θ.hom.app W ▷ Wᘁ ≫ (β_ W Wᘁ).hom ≫ ε_ W Wᘁ) ≫ (ρ_ V).hom =
      ModifiedTrace.rightPartialTrace θ W g := by
    intro g
    rw [Category.assoc, Category.assoc]
    rfl
  change _ ≫ (eval θ ((RibbonDiagramB.id (pos V)).tensor (RibbonDiagramB.cup W)) ≫ _) ≫
    (eval θ (B.tensor (RibbonDiagramB.id (neg W))) ≫ _) ≫
    eval θ ((RibbonDiagramB.id (pos V)).tensor (capRight W)) ≫ _ = _
  rw [h1, h2, h3]
  exact key (eval θ B)

end Links

end RibbonDiagramB

namespace QuantumGroup

namespace UnrolledSl2

namespace WeightModuleB

open RibbonDiagramB

variable {r : ℕ} [NeZero r]

/-- The renormalised invariant of the Hopf link with linking number `1` and framings `0` whose
components are coloured by the modules `V_α` and `V_β`, cut on the component coloured `V_α` with
`α` not an integer or an integer multiple of `r`, has the value `(-1) ^ (r - 1) r q ^ (α β)`. -/
theorem isRenormalizedValueAt_hopf_typicalModule {α : ℂ}
    (hα : (∀ a : ℤ, α ≠ a) ∨ ∃ a : ℤ, α = a * r) (β : ℂ) :
    IsRenormalizedValueAt (twist r) (typicalModule r α) (CGP.modifiedDim r α)
      (Links.hopf (typicalModule r α) (typicalModule r β))
      ((-1) ^ (r - 1) * r * CGP.qPow r (α * β)) := by
  have hθ : ∀ (W : WeightModuleB r) (w : W.obj.V),
      ribbonSum W (((twist r).hom.app W).hom.1 w) = w :=
    fun V v => (ribbonOperatorEquiv V).apply_symm_apply v
  refine ⟨isRibbon_of_ribbonSum _ hθ, typicalModule_smul_id_bijective (NeZero.pos r) α, _, _,
    IsotopicB.refl _,
    (Links.eval_closeSecond (twist r) _).trans
      (rightPartialTrace_monodromy_typicalModule (twist r) hθ α β), ?_⟩
  have h1 : ∑ j : Fin r, CGP.qPow r (α * (β + r - 1 - 2 * (j : ℕ))) =
      CGP.qPow r (α * β) * ∑ j ∈ Finset.range r, CGP.qPow r (α * (r - 1 - 2 * j)) := by
    rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
      (fun j => CGP.qPow r (α * β) * CGP.qPow r (α * (r - 1 - 2 * j)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← CGP.QPow.add]
    apply CGP.QPow.congr
    ring
  have h2 := modifiedDim_mul_sum_qPow (NeZero.ne r) hα
  rw [h1]
  unfold CGP.modifiedDim
  linear_combination (-CGP.qPow r (α * β)) * h2

end WeightModuleB

end UnrolledSl2

end QuantumGroup
