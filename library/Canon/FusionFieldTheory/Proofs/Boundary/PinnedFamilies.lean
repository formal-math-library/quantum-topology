/-
Families of pinned edges with constant ends.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.ConstantPins
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Base.ChainLifts
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PathHomotopy
import Canon.CobordismLow.DimensionOne.Proofs.Pairing.DualSpace.Evaluation

/-!
# Families of pinned edges with constant ends

A family of edges of a bisimplicial space whose two ends do not depend on the parameter lifts to
the pinned edges with constant pins at the ends. When such families are joined by a homotopy whose
ends only move with time, each lift of the one is homotopic to one of the other, with pins in the
components of its own.

## Main results

* `FusionFieldTheory.Boundary.exists_isHomotopic_pinned_family`: lifts along homotopies.
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.Bridge CobordismLow.DimensionTwo.DualPart HomotopicalAlgebra
  SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.Boundary

universe u

variable {Y : SimplicialObject (SimplicialObject SSet.{u})} {S : SSet.{u}}

/-- **Lifts along homotopies.** If a homotopy of families of edges has ends which only move with
time, a lift of one of its two ends is homotopic to a lift of the other with constant pins at the
ends, in the components of its own. -/
theorem exists_isHomotopic_pinned_family [SSet.KanComplex ((Y _⦋0⦌) _⦋0⦌)] (i j : Fin 2)
    (H : S ⊗ Δ[1] ⟶ (Y _⦋1⦌) _⦋0⦌) (γ : Fin 2 → (Δ[1] ⟶ (Y _⦋0⦌) _⦋0⦌))
    (hH : ∀ v : Fin 2, H ≫ vertexApp Y (op ⦋1⦌) (op ⦋0⦌) v = snd _ _ ≫ γ v)
    {φ : S ⟶ ((pinned Y) _⦋1⦌) _⦋0⦌} {y : Fin 2 → levelPoint (pinned Y) 0}
    (hφ : φ ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌) =
      lift (𝟙 S) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H)
    (hy : ∀ v : Fin 2, φ ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y v))
    (hγ : ∀ v : Fin 2, intervalVertex i ≫ γ v = SSet.const (mapPoint (pinnedι Y) (y v))) :
    ∃ (ψ : S ⟶ ((pinned Y) _⦋1⦌) _⦋0⦌) (y' : Fin 2 → levelPoint (pinned Y) 0),
      ψ ≫ ((pinnedι Y).app (op ⦋1⦌)).app (op ⦋0⦌) =
          lift (𝟙 S) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm j)) ≫ H ∧
      (∀ v : Fin 2, ψ ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (y' v)) ∧
      (∀ v, SSet.π₀.mk (y' v) = SSet.π₀.mk (y v)) ∧ Canon.IsHomotopic φ ψ := by
  have := kanComplex_vertexPower (op ⦋0⦌) ((Y _⦋0⦌) _⦋0⦌)
  have : Fibration (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌)) :=
    @fibration_hoPullback_fst _ _ _ (((vertexLeg Y).app (op ⦋0⦌)).app (op ⦋0⦌))
      (((markLeg Y).app (op ⦋0⦌)).app (op ⦋0⦌))
      (@kanComplex_vertexPower _ _ (discrete_kanComplex (levelPoint Y 0))) this
  choose Γ hΓ₀ hΓ using fun v => exists_path_lift_at (((pinnedι Y).app (op ⦋0⦌)).app (op ⦋0⦌)) i
    (SSet.const (y v)) (γ v) ((hγ v).trans (SSet.const_comp _ _).symm)
  obtain ⟨K, hK, hKv⟩ := exists_pinned_lift H (fun v => snd _ _ ≫ Γ v) fun v => by
    rw [Category.assoc, hΓ, hH]
  let at' : Fin 2 → (S ⟶ S ⊗ Δ[1]) := fun l =>
    lift (𝟙 S) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm l))
  have hι : ∀ (l v : Fin 2),
      (at' l ≫ K) ≫ vertexApp (pinned Y) (op ⦋1⦌) (op ⦋0⦌) v = SSet.const (pathEnd (Γ v) l) := by
    intro l v
    rw [Category.assoc, hKv v, lift_snd_assoc, SSet.const_comp, pathEnd, intervalVertex,
      SSet.const_comp, SSet.yonedaEquiv_const]
  refine ⟨at' j ≫ K, fun v => pathEnd (Γ v) j, by rw [Category.assoc, hK], fun v => hι j v,
    fun v => ?_, ?_⟩
  · refine (π₀_mk_intervalVertex_comp (Γ v) j i).trans ?_
    rw [hΓ₀, SSet.yonedaEquiv_const]
  · have e : at' i ≫ K = φ := pinned_hom_ext (by rw [Category.assoc, hK, hφ]) fun v =>
      ((hι i v).trans (congrArg SSet.const ((congrArg SSet.yonedaEquiv
        (hΓ₀ v)).trans (SSet.yonedaEquiv_const _)))).trans (hy v).symm
    have h₀₁ : Canon.IsHomotopic (at' 0 ≫ K) (at' 1 ≫ K) :=
      Canon.IsHomotopic.of_homotopy K rfl rfl
    rw [← e]
    fin_cases i <;> fin_cases j
    exacts [.of_eq rfl, h₀₁, h₀₁.symm, .of_eq rfl]

end FusionFieldTheory.Boundary
