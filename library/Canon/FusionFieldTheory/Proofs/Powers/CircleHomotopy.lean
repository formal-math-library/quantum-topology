/-
Homotopies of maps out of the circle from squares.
-/
import Canon.FusionFieldTheory.Proofs.Powers.CircleLoop
import Canon.Lemmas.HigherCat.WeakEquivalence

/-!
# Homotopies of loops

A square whose two sides over the ends of the interval agree is a homotopy of maps out of the
circle.

## Main results

* `FusionFieldTheory.homotopyClass_mk_eq_of_square`: **loops at the ends of a square.**
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite HigherCat

noncomputable section

namespace FusionFieldTheory

/-- Maps out of the circle are determined on the interval. -/
theorem circleProj_hom_ext {K : SSet.{0}} {a b : circle ⟶ K}
    (h : circleProj ≫ a = circleProj ≫ b) : a = b := by
  refine pushout.hom_ext h ?_
  rw [inr_eq_vertex_circleProj]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h).trans (Category.assoc _ _ _).symm)

/-- **Loops at the ends of a square** with equal sides are homotopic. -/
theorem homotopyClass_mk_eq_of_square {K : SSet.{0}} {a b : circle ⟶ K}
    (s : (Δ[1] : SSet.{0}) ⊗ Δ[1] ⟶ K)
    (hs : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 _) ≫ s =
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫ s)
    (h₀ : SSet.ι₀ ≫ s = circleProj ≫ a) (h₁ : SSet.ι₁ ≫ s = circleProj ≫ b) :
    HomotopyClass.mk a = HomotopyClass.mk b := by
  have hp := (IsPushout.of_hasPushout (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι
    (SSet.stdSimplex.isTerminalObj₀.from (∂Δ[1] : SSet.{0}))).map (tensorRight (Δ[1] : SSet.{0}))
  have hw : (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι ▷ (Δ[1] : SSet.{0}) ≫ s =
      SSet.stdSimplex.isTerminalObj₀.from (∂Δ[1] : SSet.{0}) ▷ (Δ[1] : SSet.{0}) ≫
        (snd _ _ ≫
          lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 _) ≫ s) := by
    have hs' : pathSpace.incl (Δ[1] : SSet.{0}) 1 ≫ s =
        pathSpace.incl (Δ[1] : SSet.{0}) 0 ≫ s := hs.symm
    rw [boundary_ι_whiskerRight_comp, hs', whiskerRight_snd_assoc]
    ext n z
    change (if _ then _ else _) = _
    rw [ite_self]
    rfl
  let h : circle ⊗ (Δ[1] : SSet.{0}) ⟶ K := hp.desc s _ hw
  have hend : ∀ (ι : circle ⟶ circle ⊗ (Δ[1] : SSet.{0}))
      (ι' : (Δ[1] : SSet.{0}) ⟶ (Δ[1] : SSet.{0}) ⊗ Δ[1]) (c : circle ⟶ K),
      circleProj ≫ ι = ι' ≫ circleProj ▷ (Δ[1] : SSet.{0}) → ι' ≫ s = circleProj ≫ c →
        ι ≫ h = c := fun ι ι' c e ec ↦ circleProj_hom_ext <| by
    rw [← ec, ← Category.assoc, e, Category.assoc]
    exact congrArg (ι' ≫ ·) (hp.inl_desc _ _ hw)
  exact HomotopyClass.mk_eq_of_homotopy
    { h := h, h₀ := hend _ _ a rfl h₀, h₁ := hend _ _ b rfl h₁,
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

end FusionFieldTheory
