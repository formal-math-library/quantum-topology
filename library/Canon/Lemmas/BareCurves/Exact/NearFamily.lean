/-
Perturbations that are near given almost complex structures, together with labels.
-/
import Canon.Lemmas.BareCurves.Chain.Basic
import Canon.Lemmas.BareCurves.Exact.BranchLimits
import Canon.Lemmas.BareCurves.Exact.MixedStructure

/-!
# Small perturbations with labels

## Main definitions

* `BareCurves.Family.IsNear`: small perturbations with small labels.
* `BareCurves.Family.correctionAt`: what the labels do not describe.
* `BareCurves.IsSmallTemplate`: templates with small coefficients.
-/

open Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : ℝ → EndoField E X} {L : Set X} {m₀ : ℕ}

/-- The structures `J₀` and the branches of `Λ` are **near** the structures `J`, and the fields that
the labels `D` give are small. -/
structure Family.IsNear (Λ : Family σ J J₀ L) (R₀ : Fin m₀ → EndoField E X)
    (D : Labels σ J L Λ.number (Fin m₀ → ℝ)) (δ : ℝ) : Prop where
  isTemplate : IsTemplate L R₀
  isLabelledBy : Λ.IsLabelledBy D
  isSmoothFamily : ∀ t, IsSmoothFamily J₀ t
  isWithin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, IsWithin (σ t) (J t) δ x (J₀ t x) (J t x)
  isWithin_branch : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x,
    IsWithin (σ t) (J t) δ x (Λ.branch t u k p x) (J t x)
  isWithin_label : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u k p x,
    IsWithin (σ t) (J t) δ x (∑ j, D.label t u k p j • R₀ j x) 0

/-- The branch `k` of `Λ` is `J₀`, conjugated by the labels and **this field**. -/
def Family.correctionAt (Λ : Family σ J J₀ L) (R₀ : Fin m₀ → EndoField E X)
    (D : Labels σ J L Λ.number (Fin m₀ → ℝ)) (t : ℝ) (u : BareMap L) (k : Fin Λ.number)
    (p : u.carrier) : EndoField E X := fun x =>
  correction (E := E) (structureAt (J₀ t) x) (∑ j, D.label t u k p j • structureAt (R₀ j) x)
    (structureAt (Λ.branch t u k p) x)

variable (σ J L) in
/-- Templates `R` whose combinations with coefficients up to `B` are **small**. -/
structure IsSmallTemplate {m : ℕ} (R : Fin m → EndoField E X) (B δ : ℝ) : Prop
    extends IsTemplate L R where
  isWithin : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y : Fin m → ℝ, (∀ j, |y j| ≤ B) → ∀ x,
    IsWithin (σ t) (J t) δ x (∑ j, y j • R j x) 0

end BareCurves
