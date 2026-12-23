import Canon.Bridge.Proofs.HigherBord.Smoothing.DefectMap
import Canon.Bridge.Proofs.HigherBord.Smoothing.Hyperplanes
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.Banded
import Canon.CobordismSingularities.Structured.Proofs.Smoothing.FibreDouble
import Canon.CobordismSingularities.Structured.Smoothing

/-!
# Moves of the doubles of the fibres

A smoothing moves the strata of the fibres along a family of labels of the greatest codimension
into the coordinates left free by a bordism.  A move is what is left of it when the moved fibres
are not asked to be a smooth family: in one `ℝ^N`, on the doubles of the strata, injective and
immersed, symmetric, and compatible with the bands about the hyperplanes of the radial
coordinates.  A move whose images form smooth families gives back a smoothing.

## Main definitions

* `CobordismSingularities.StrataSmoothing.coordinateProjections`: the projections of `ℝ^N` to the
  coordinates of the strata outside a set of coordinates.
* `CobordismSingularities.StrataSmoothing.doublePoints`: the doubles of the strata of a fibre of
  the greatest codimension, in `ℝ^∞`.
* `CobordismSingularities.StrataSmoothing.IsMove`: moves over a set of parameters.
* `CobordismSingularities.StrataSmoothing.moveGraph`, `moveImage`: the graphs and the images.
-/

open Set Filter HigherBord Canon.Bordism
open scoped ContDiff Topology

namespace CobordismSingularities.StrataSmoothing

variable {n k l : ℕ}

/-- The slots left to a bordism multiplied by the fibres. -/
def freeSlots (k : ℕ) : Set ℕ := Set.range (bodySlot k)

open scoped Classical in
/-- The projection of `ℝ^N` to the coordinates of the stratum `j` of length `k` outside `T`. -/
noncomputable def coordinateProjections (N k : ℕ) (T : Set ℕ) (j : Fin (k + 1)) :
    (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) :=
  ContinuousLinearMap.pi fun p ↦ if (p : ℕ) ∈ stratumCoords k (j : ℕ) \ T then
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) p else 0

variable (X : StructuredSingularityDatum n (k + 1))

/-- The double in `ℝ^∞` of the stratum `j` of the fibre over a label of the greatest
codimension. -/
def doublePoints (j : Fin (k + 1)) (x : X.topBundle.Base) : Set (ℕ → ℝ) :=
  {e | (x, (foldSeq (k - (j : ℕ)) e, (0 : ℕ → ℝ))) ∈
    X.toStructuredShape.linkVectors (Fin.last k) j}

/-- A move of the doubles of the fibres over the labels `u` on the parameters in `C`, in the
coordinates below `N`: locally a smooth family of maps with injective derivatives on the tangent
spaces, injective, off the slots, symmetric, keeping the signs of radial coordinates, and within
a width commuting with the moves along the radial lines and with the projections to the deeper
strata. -/
structure IsMove (u : ExtSimplex l → X.topBundle.Base) (C : Set (ExtSimplex l)) (N : ℕ)
    (σ : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ) : Prop where
  le : k ≤ N
  smooth : ∀ j, ∀ s₀ ∈ C, ∃ U : Set (ExtSimplex l), IsOpen U ∧ s₀ ∈ U ∧
    ∃ (M : ℕ) (Ψ : ExtSimplex l → (Fin M → ℝ) → (Fin N → ℝ)), k ≤ M ∧ IsSmoothFamily (U ∩ C) Ψ ∧
      ∀ s ∈ U ∩ C, (∀ e ∈ doublePoints X j (u s), ∃ e', e = extendZero M e') ∧
        ∀ e, extendZero M e ∈ doublePoints X j (u s) →
          σ j s (extendZero M e) = extendZero N (Ψ s e) ∧
            ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ
              {e' | extendZero M e' ∈ doublePoints X j (u s)} e),
              fderiv ℝ (Ψ s) e v = 0 → v = 0
  injOn : ∀ j, ∀ s ∈ C, InjOn (σ j s) (doublePoints X j (u s))
  support : ∀ j, ∀ s ∈ C, ∀ e ∈ doublePoints X j (u s), ∀ p,
    p ∉ stratumCoords k (j : ℕ) \ freeSlots k ∨ N ≤ p → σ j s e p = 0
  bounded : ∃ R, ∀ j, ∀ s ∈ C, ∀ e ∈ doublePoints X j (u s), ∀ p, |σ j s e p| ≤ R
  flip : ∀ j, ∀ s ∈ C, ∀ e ∈ doublePoints X j (u s), ∀ p < k - (j : ℕ),
    σ j s (Function.update e p (-(e p))) = Function.update (σ j s e) p (-(σ j s e p))
  sign : ∀ j, ∀ s ∈ C, ∀ e ∈ doublePoints X j (u s), ∀ p < k - (j : ℕ),
    0 ≤ e p → 0 ≤ σ j s e p
  bands : ∃ ε : ExtSimplex l → ℝ, ContinuousOn ε C ∧ (∀ s ∈ C, 0 < ε s) ∧
    ∀ s ∈ C, ∀ (i : Fin k) (j : Fin (k + 1)), j ≤ i.castSucc → ∀ e ∈ doublePoints X j (u s),
      (|e (radialCoord k i)| < ε s →
        ((stratumCoords k ((i : ℕ) + 1)).indicator e ∈ doublePoints X i.succ (u s) ∧
          σ i.succ s ((stratumCoords k ((i : ℕ) + 1)).indicator e) =
            (stratumCoords k ((i : ℕ) + 1)).indicator (σ j s e)) ∧
        ∀ a, |a| < ε s → Function.update e (radialCoord k i) a ∈ doublePoints X j (u s) ∧
          σ j s (Function.update e (radialCoord k i) a) =
            Function.update (σ j s e) (radialCoord k i) a) ∧
      (ε s ≤ |e (radialCoord k i)| → ε s ≤ |σ j s e (radialCoord k i)|)

/-- The graph of a move on the vectors of the strata of the fibres: a vector goes to its image
under the derivative. -/
def moveGraph (u : ExtSimplex l → X.topBundle.Base) (N : ℕ)
    (σ : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ) : SmoothingGraph k l :=
  fun j ↦ {w | (u w.1.1, w.1.2) ∈ X.toStructuredShape.linkVectors (Fin.last k) j ∧
    ∃ (M : ℕ) (Ψ : (Fin M → ℝ) → (Fin N → ℝ)) (e v : Fin M → ℝ), ContDiff ℝ ∞ Ψ ∧
      (∀ e' ∈ doublePoints X j (u w.1.1), ∃ f, e' = extendZero M f) ∧
      (∀ f, extendZero M f ∈ doublePoints X j (u w.1.1) →
        σ j w.1.1 (extendZero M f) = extendZero N (Ψ f)) ∧
      w.1.2 = (extendZero M e, extendZero M v) ∧
      w.2 = (extendZero N (Ψ e), extendZero N (fderiv ℝ Ψ e v))}

/-- The images of a move, a family over the coordinates of the extended simplex. -/
def moveImage (u : ExtSimplex l → X.topBundle.Base) (N : ℕ)
    (σ : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ) (j : Fin (k + 1)) :
    Set ((Fin N → ℝ) × (Fin l → ℝ)) :=
  {q | ∃ e ∈ doublePoints X j (u ((ExtSimplex.chart l).symm q.2)),
    σ j ((ExtSimplex.chart l).symm q.2) e = extendZero N q.1}

/-- The images of a move are smooth along a map into the extended simplex. -/
def IsImageSmoothAlong (u : ExtSimplex l → X.topBundle.Base) (N : ℕ)
    (σ : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ) (γ : (Fin l → ℝ) → ExtSimplex l) : Prop :=
  ∀ j : Fin (k + 1), IsSmoothFamilyOn (k - (j : ℕ)) ((fun x : (Fin N → ℝ) × (Fin l → ℝ) ↦
    (x.1, ExtSimplex.chart l (γ x.2))) ⁻¹' moveImage X u N σ j) univ

/-- A move over all parameters whose images form smooth families. -/
structure IsSmoothMove (u : ExtSimplex l → X.topBundle.Base) (N : ℕ)
    (σ : Fin (k + 1) → ExtSimplex l → (ℕ → ℝ) → ℕ → ℝ) : Prop extends
    IsMove X u univ N σ where
  image_smooth : ∀ j : Fin (k + 1), IsSmoothFamilyOn (k - (j : ℕ)) (moveImage X u N σ j) univ

end CobordismSingularities.StrataSmoothing
