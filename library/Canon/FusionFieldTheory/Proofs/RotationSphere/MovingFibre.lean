/-
Cells with paths from their boundaries, made strict.
-/
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.HoPullbackLift
import Canon.Lemmas.HigherCat.PathSpaceRetract
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Lifting
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence

/-!
# Cells with a moving end, made strict

Along a Kan fibration `g : E ⟶ B` a cell with a path from its boundary to a free end moves to a
cell with exactly that boundary. Over each end this is a weak homotopy equivalence from the
homotopy fibre to the fibre.

## Main results

* `FusionFieldTheory.RotationSphere.exists_strictify`: the map, over the ends.
* `FusionFieldTheory.RotationSphere.exists_strictify_fibre`: it on each fibre.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace FusionFieldTheory.RotationSphere

open HigherCat

variable {E B : SSet.{u}} (g : E ⟶ B) [Fibration g] [SSet.KanComplex B]

/-- **Free ends are made strict**, fixing the cells which are strict. -/
theorem exists_strictify :
    ∃ T : hoPullback g (𝟙 B) ⟶ E, T ≫ g = hoPullback.snd g (𝟙 B) ∧
      hoPullback.lift (a := 𝟙 E) (b := g) (f := g) (g := 𝟙 B) (by simp) ≫ T = 𝟙 E := by
  let i := hoPullback.lift (a := 𝟙 E) (b := g) (f := g) (g := 𝟙 B) (by simp)
  have : Mono i := ⟨fun a b h ↦ by simpa [i] using h =≫ hoPullback.fst g (𝟙 B)⟩
  have := isFibrant_of_fibration g
  obtain ⟨T, hT, hTg⟩ := Canon.exists_lift_of_isWeakEquivalence g i
    ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_hoPullback_lift_id g))
    (𝟙 _) (hoPullback.snd g (𝟙 B)) (by simp [i])
  exact ⟨T, hTg, hT⟩

omit [SSet.KanComplex B] in
/-- **On each fibre, making strict is a weak homotopy equivalence.** -/
theorem exists_strictify_fibre {T : hoPullback g (𝟙 B) ⟶ E}
    (hT : T ≫ g = hoPullback.snd g (𝟙 B))
    (hi : hoPullback.lift (a := 𝟙 E) (b := g) (f := g) (g := 𝟙 B) (by simp) ≫ T = 𝟙 E)
    (b : B _⦋0⦌) :
    ∃ σ : hoPullback g (SSet.const b : Δ[0] ⟶ B) ⟶ pullback g (SSet.const b : Δ[0] ⟶ B),
      σ ≫ pullback.fst g (SSet.const b) =
          hoPullback.map (𝟙 E) (SSet.const b) (𝟙 B) (by simp) rfl ≫ T ∧
        hoPullback.lift (pullback.condition (f := g)
            (g := (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))) ≫ σ = 𝟙 _ ∧
          HigherCat.IsWeakEquivalence σ := by
  let M := hoPullback.map (f := g) (g := (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B)) (f' := g)
    (g' := 𝟙 B) (𝟙 E) (SSet.const b) (𝟙 B) (by simp) rfl
  have w : (M ≫ T) ≫ g = hoPullback.snd g (SSet.const b) ≫ SSet.const b := by
    rw [Category.assoc, hT]
    exact hoPullback.map_snd _ _ _ _ _
  let σ := pullback.lift (M ≫ T) (hoPullback.snd g (SSet.const b)) w
  have key : hoPullback.lift (pullback.condition (f := g)
      (g := (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))) ≫ M =
      pullback.fst g (SSet.const b) ≫
        hoPullback.lift (a := 𝟙 E) (b := g) (f := g) (g := 𝟙 B) (by simp) :=
    (hoPullback.lift_map _ _ _ _ _ _).trans
      ((hoPullback.lift_congr _ rfl pullback.condition.symm).trans
        (hoPullback.comp_lift _ _).symm)
  have e : hoPullback.lift (pullback.condition (f := g)
      (g := (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))) ≫ σ = 𝟙 _ := by
    refine pullback.hom_ext ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, pullback.lift_fst, Category.id_comp]
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ T) key)).trans
      ((Category.assoc _ _ _).trans ((congrArg (pullback.fst g _ ≫ ·) hi).trans
        (Category.comp_id _)))
  refine ⟨σ, pullback.lift_fst _ _ _, e, ?_⟩
  refine IsWeakEquivalence.of_comp_left
    (f := hoPullback.lift
      (pullback.condition (f := g) (g := (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))))
    (isWeakEquivalence_hoPullback_lift_of_fibration_fst (IsPullback.of_hasPullback g
      (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))) ?_
  rw [e]
  exact isWeakEquivalence_id _

end FusionFieldTheory.RotationSphere
