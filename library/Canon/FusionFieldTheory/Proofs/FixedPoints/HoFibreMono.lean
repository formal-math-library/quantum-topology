/-
Homotopy fibres of squares between maps which are weak equivalences onto components.
-/
import Canon.FusionFieldTheory.Proofs.FixedPoints.RetractFibres
import Canon.Lemmas.FusionFieldTheory.FixedPoints.RelativeLift
import Canon.Lemmas.FusionFieldTheory.Powers.HoPullbackFibration
import Canon.Lemmas.HigherCat.CospanInvariance

/-!
# The map of homotopy fibres of a square of maps onto components

When two parallel maps of a square have homotopy fibres filling boundaries of positive dimension,
so has the map of the homotopy fibres of the other two, at every point.

## Main results

* `FusionFieldTheory.liftsFrom_hoPullback_snd_hoFibreMap`: the map of homotopy fibres.
* `FusionFieldTheory.hoFibreMap_comp_map`: composites of maps of homotopy fibres.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HomotopicalAlgebra
open scoped SSet.modelCategoryQuillen

namespace FusionFieldTheory

variable {E₂ B₂ E₁ B₁ : SSet.{u}}

/-- **The map of homotopy fibres.** For a square of Kan complexes whose two vertical maps have
homotopy fibres filling boundaries of positive dimension, so has the map of homotopy fibres of the
horizontal ones. -/
theorem liftsFrom_hoPullback_snd_hoFibreMap [SSet.KanComplex E₂] [SSet.KanComplex B₂]
    [SSet.KanComplex E₁] [SSet.KanComplex B₁] {p₂ : E₂ ⟶ B₂} {p₁ : E₁ ⟶ B₁} {P : E₂ ⟶ E₁}
    {Q : B₂ ⟶ B₁} (hsq : P ≫ p₁ = p₂ ≫ Q) (h₂ : LiftsFrom (hoPullback.snd p₂ (𝟙 B₂)) 1)
    (h₁ : LiftsFrom (hoPullback.snd p₁ (𝟙 B₁)) 1) (v₁ : E₁ _⦋0⦌) :
    LiftsFrom (hoPullback.snd (hoFibreMap hsq v₁) (𝟙 _)) 1 := by
  have := kanComplex_stdSimplex_zero.{u}
  let R₂ := hoPullback p₂ (𝟙 B₂)
  let R₁ := hoPullback p₁ (𝟙 B₁)
  have : SSet.KanComplex R₂ := kanComplex_hoPullback _ _
  have : SSet.KanComplex R₁ := kanComplex_hoPullback _ _
  have : Fibration (hoPullback.snd p₂ (𝟙 B₂)) := fibration_hoPullback_snd _ _
  have : Fibration (hoPullback.snd p₁ (𝟙 B₁)) := fibration_hoPullback_snd _ _
  let l₂ : E₂ ⟶ R₂ := hoPullback.lift (a := 𝟙 E₂) (b := p₂) (by simp)
  let l₁ : E₁ ⟶ R₁ := hoPullback.lift (a := 𝟙 E₁) (b := p₁) (by simp)
  let P' : R₂ ⟶ R₁ := hoPullback.map P Q Q hsq.symm (by simp)
  have hP' : P' ≫ hoPullback.snd p₁ (𝟙 B₁) = hoPullback.snd p₂ (𝟙 B₂) ≫ Q :=
    hoPullback.map_snd _ _ _ _ _
  have hl : l₂ ≫ P' = P ≫ l₁ := by
    refine hoPullback.hom_ext ?_ ?_ ?_
    · simp [l₁, l₂, P']
    · simp [l₁, l₂, P', hsq]
    · simp [l₁, l₂, P', hoPullback.lift_eq_mk, pathSpace.const_map, reassoc_of% hsq]
  let w₁ := l₁.app (op ⦋0⦌) v₁
  have hw : (hoPullback.snd p₁ (𝟙 B₁)).app (op ⦋0⦌) w₁ = p₁.app (op ⦋0⦌) v₁ :=
    congrArg (fun t => t.app (op ⦋0⦌) v₁) (hoPullback.lift_snd _ : l₁ ≫ hoPullback.snd _ _ = p₁)
  have : SSet.KanComplex (hoPullback P (SSet.const v₁ : Δ[0] ⟶ E₁)) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (hoPullback P' (SSet.const w₁ : Δ[0] ⟶ R₁)) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (hoPullback Q (SSet.const (p₁.app (op ⦋0⦌) v₁) : Δ[0] ⟶ B₁)) :=
    kanComplex_hoPullback _ _
  have : SSet.KanComplex (hoPullback Q
      (SSet.const ((hoPullback.snd p₁ (𝟙 B₁)).app (op ⦋0⦌) w₁) : Δ[0] ⟶ B₁)) :=
    kanComplex_hoPullback _ _
  have : Fibration (hoFibreMap hP' w₁) := fibration_hoPullback_map _ _ _ _ _
  let α : hoPullback P (SSet.const v₁ : Δ[0] ⟶ E₁) ⟶ hoPullback P' (SSet.const w₁ : Δ[0] ⟶ R₁) :=
    hoPullback.map l₂ (𝟙 _) l₁ hl.symm (by rw [SSet.const_comp, Category.id_comp])
  let κ : hoPullback Q (SSet.const (p₁.app (op ⦋0⦌) v₁) : Δ[0] ⟶ B₁) ⟶
      hoPullback Q (SSet.const ((hoPullback.snd p₁ (𝟙 B₁)).app (op ⦋0⦌) w₁) : Δ[0] ⟶ B₁) :=
    hoPullback.map (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by rw [hw]; simp)
  refine (liftsFrom_hoPullback_snd_iff (f' := hoFibreMap hP' w₁) (α := α) (k := κ) ?_
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_hoPullback_lift_id p₂)
      (isWeakEquivalence_of_isIso _) (isWeakEquivalence_hoPullback_lift_id p₁) _ _)
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_of_isIso _)
      (isWeakEquivalence_of_isIso _) (isWeakEquivalence_of_isIso _) _ _)).2
    ((liftsFrom_hoPullback_snd_iff_liftsFrom _).2 (liftsFrom_hoFibreMap_one hP' w₁ h₁ h₂))
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simp [α, κ, hoFibreMap, l₂]
  · simp [α, κ, hoFibreMap]
  · simp [α, κ, hoFibreMap, l₁, ← Functor.map_comp]

/-- A map of homotopy fibres followed by a map over a further square is the map over the outer
square. -/
theorem hoFibreMap_comp_map {A₂ A₁ : SSet.{u}} {p₂ : E₂ ⟶ B₂} {p₁ : E₁ ⟶ B₁} {P : E₂ ⟶ E₁}
    {Q : B₂ ⟶ B₁} (hsq : P ≫ p₁ = p₂ ≫ Q) (v : E₁ _⦋0⦌) {R : A₂ ⟶ A₁} {r₂ : B₂ ⟶ A₂}
    {r₁ : B₁ ⟶ A₁} {s₂ : E₂ ⟶ A₂} {s₁ : E₁ ⟶ A₁} {w : A₁ _⦋0⦌} (h : Q ≫ r₁ = r₂ ≫ R)
    (h' : SSet.const (p₁.app (op ⦋0⦌) v) ≫ r₁ = 𝟙 Δ[0] ≫ SSet.const w)
    (k : P ≫ s₁ = s₂ ≫ R) (k' : SSet.const v ≫ s₁ = 𝟙 Δ[0] ≫ SSet.const w)
    (e₂ : p₂ ≫ r₂ = s₂) (e₁ : p₁ ≫ r₁ = s₁) :
    hoFibreMap hsq v ≫ hoPullback.map r₂ (𝟙 _) r₁ h h' =
      hoPullback.map s₂ (𝟙 _) s₁ k k' := by
  subst e₂ e₁
  refine hoPullback.hom_ext ?_ ?_ ?_
  · simp [hoFibreMap]
  · simp [hoFibreMap]
  · simp [hoFibreMap, ← Functor.map_comp]

end FusionFieldTheory
