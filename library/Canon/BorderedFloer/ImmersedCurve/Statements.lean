/-
The immersed curve invariant of manifolds with torus boundary.
-/
import Canon.BorderedFloer.CurveInvariant
import Canon.BorderedFloer.CurveSum
import Canon.BorderedFloer.IntersectionFloer
import Canon.BorderedFloer.TorusBoundary
import Canon.HeegaardFloer.Hat
import Canon.Manifold.Orientation
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The immersed curve invariant

The theorem of Hanselman, Rasmussen and Watson that bordered Floer homology of a manifold with
torus boundary is a reduced collection of decorated immersed curves, unique up to regular
homotopy and isomorphism of local systems, and their theorem that the hat Heegaard Floer homology
of a glued manifold is the intersection Floer homology of the curves.
-/

open scoped Manifold ContDiff

namespace BorderedFloer

/-- For a compact connected orientable three-manifold `M` with a single torus boundary, with a
base point `z = φ₀ 0` and a reference parametrisation `φ₀`, there is a reduced collection of
pulled tight decorated curves in the punctured torus `T_M`, the invariant read from `φ₀`, such that
for every parametrisation `φ₀ ∘ H` of the same orientation and base point `CFD` exists and is the
type D structure of the same collection; a reduced collection of pulled tight curves, each a pulled
tight position of itself, with this property for one parametrisation is equivalent to it.  Also,
any finite collection of primitive curves can be reduced to pulled tight ones, each set of
parallel components giving one curve with the direct sum of their local systems, without changing
its type D structures.  The orientation of `M` is the one whose boundary orientation `φ₀` respects;
either one occurs as `φ₀` varies.

Convention: a bordered structure is `φ₀ ∘ H`, `H` a lift of an orientation and base point preserving homeomorphism; curves live in the plane modulo the lattice, that is in `T_M` by `φ₀`; a reduced collection matching CFD for one of them is regularly homotopic to the invariant with isomorphic local systems.
Catalogue: qt-thm-w-hanselmanrasmussenwatson-immersed-curve-invarian
First proved or stated (we believe): Hanselman, Rasmussen, Watson (2017), Bordered Floer homology for manifolds with torus boundary via immersed curves [revised version of October 2017]. -/
theorem exists_immersedCurveInvariant {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M]
    [ConnectedSpace M] (_ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M))
    (φ₀ : ℝ × ℝ → M) (hφ₀ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ₀) :
    (∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H →
      ∃ (n : ℕ) (N : TypeD (Fin n)), IsTorusCFD (φ₀ ∘ H) N) ∧
    (∃ (r : ℕ) (C : Fin r → DecoratedCurve), IsCurveInvariant φ₀ C ∧
      (∀ c t, φ₀ ((C c).curve t) ∈ puncturedTorus (φ₀ 0)) ∧
      IsReducedCollection C ∧ (∀ c, (C c).IsImage id (C c)) ∧
      (∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H → ∀ (n : ℕ) (N : TypeD (Fin n)),
        IsTorusCFD (φ₀ ∘ H) N → IsTypeDOfCurves N C H) ∧
      ∀ H : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange H → ∀ (r' : ℕ) (C' : Fin r' → DecoratedCurve),
        IsReducedCollection C' → (∀ c, (C' c).IsImage id (C' c)) → ∀ (n : ℕ) (N : TypeD (Fin n)),
          IsTorusCFD (φ₀ ∘ H) N → IsTypeDOfCurves N C' H →
            ∃ e : Fin r ≃ Fin r', ∀ c, DecoratedCurve.IsEquivalent {C c} {C' (e c)}) ∧
    ∀ (r₁ : ℕ) (C₁ : Fin r₁ → DecoratedCurve),
      (∀ c, IsReducedCollection fun _ : Fin 1 => C₁ c) → (∀ c, (C₁ c).IsImage id (C₁ c)) →
      ∃ (r₂ : ℕ) (C₂ : Fin r₂ → DecoratedCurve) (f : Fin r₁ → Fin r₂),
        IsReducedCollection C₂ ∧ (∀ b, (C₂ b).IsImage id (C₂ b)) ∧ Function.Surjective f ∧
        (∀ b, DecoratedCurve.IsDirectSum (fun c : {c // f c = b} => C₁ c) (C₂ b)) ∧
        ∀ (H : ℝ × ℝ ≃ₜ ℝ × ℝ), IsTorusChange H → ∀ (n : ℕ) (N : TypeD (Fin n)),
          (IsTypeDOfCurves N C₁ H ↔ IsTypeDOfCurves N C₂ H) := by
  sorry

/-- Let two such manifolds `M₁`, `M₂` have bordered structures `φ₁`, `φ₂`, and let `Y` be the closed
manifold glued from them by the orientation reversing homeomorphism `h` of boundaries that preserves
base points, whose lift is `w ↦ H (w.swap)`.  Each has a reduced curve invariant in its punctured
torus, unique up to equivalence curve by curve, that gives CFD in every parametrisation; for all
reduced invariants `C₁`, `C₂` we take pulled tight positions `D₁` of `C₁` and `D₂` of the image of
`C₂` under `h ∘ ι`, with `ι` the elliptic involution `w ↦ -w`. Admissible ones exist, and for each
the intersection Floer homology of `D₁` and `D₂` is the hat Heegaard Floer homology of `Y`.  An
admissible position is one without immersed annuli, so homotopic components meet.  For any two
collections of primitive curves the intersection Floer homology does not depend on the pulled tight
admissible position; they have such a position, and when no components of them are homotopic some
position has no bigon, so no differential.

Convention: V ⊗ W has both local systems read along parallel orientations, from the first corner of a bigon to the second (HRW p.52); positions are pulled tight, as monogons make it false; no bigons needs primitive curves (not a, a²); w ↦ H (-w).swap lifts h̄; h̄ reverses orientation, so where the complex is written with Hom(V, W), h̄ is read as sending W to W* (CFD of −M is dual): Hom(V, W) is then (V ⊗ W)*, with the homology of V ⊗ W, HRW p.52.
Catalogue: qt-thm-w-hanselmanrasmussenwatson-pairing-theorem-via-lag
First proved or stated (we believe): Hanselman, Rasmussen, Watson (2017), Bordered Floer homology for manifolds with torus boundary via immersed curves [revised version of October 2017]. -/
theorem exists_isAdmissiblePair_and_isHatHomology
    {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace (EuclideanHalfSpace 3) M₁]
    [IsManifold (𝓡∂ 3) ∞ M₁] [T2Space M₁] [CompactSpace M₁] [ConnectedSpace M₁]
    (_ho₁ : Nonempty (Manifold.Orientation (𝓡∂ 3) M₁))
    {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace (EuclideanHalfSpace 3) M₂]
    [IsManifold (𝓡∂ 3) ∞ M₂] [T2Space M₂] [CompactSpace M₂] [ConnectedSpace M₂]
    (_ho₂ : Nonempty (Manifold.Orientation (𝓡∂ 3) M₂))
    (φ₁ : ℝ × ℝ → M₁) (hφ₁ : IsBorderedStructure ((𝓡∂ 3).boundary M₁) φ₁)
    (φ₂ : ℝ × ℝ → M₂) (hφ₂ : IsBorderedStructure ((𝓡∂ 3).boundary M₂) φ₂)
    {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    (i₁ : M₁ → Y) (i₂ : M₂ → Y) (hi₁ : Topology.IsEmbedding i₁) (hi₂ : Topology.IsEmbedding i₂)
    (hY : Set.range i₁ ∪ Set.range i₂ = Set.univ)
    (H : ℝ × ℝ ≃ₜ ℝ × ℝ) (hH : IsTorusChange H)
    (hglue : ∀ x y, i₁ x = i₂ y ↔ ∃ w, x = φ₁ (H w.swap) ∧ y = φ₂ w) :
    (∃ (r₁ : ℕ) (C₁ : Fin r₁ → DecoratedCurve), IsCurveInvariant φ₁ C₁ ∧
      (∀ c t, φ₁ ((C₁ c).curve t) ∈ puncturedTorus (φ₁ 0)) ∧
      IsReducedCollection C₁ ∧ (∀ c, (C₁ c).IsImage id (C₁ c)) ∧
      (∀ K : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange K → ∀ (n : ℕ) (N : TypeD (Fin n)),
        IsTorusCFD (φ₁ ∘ K) N → IsTypeDOfCurves N C₁ K) ∧
      ∀ (r : ℕ) (C : Fin r → DecoratedCurve), IsCurveInvariant φ₁ C → IsReducedCollection C →
        ∃ e : Fin r₁ ≃ Fin r, ∀ c, DecoratedCurve.IsEquivalent {C₁ c} {C (e c)}) ∧
    (∃ (r₂ : ℕ) (C₂ : Fin r₂ → DecoratedCurve), IsCurveInvariant φ₂ C₂ ∧
      (∀ c t, φ₂ ((C₂ c).curve t) ∈ puncturedTorus (φ₂ 0)) ∧
      IsReducedCollection C₂ ∧ (∀ c, (C₂ c).IsImage id (C₂ c)) ∧
      (∀ K : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange K → ∀ (n : ℕ) (N : TypeD (Fin n)),
        IsTorusCFD (φ₂ ∘ K) N → IsTypeDOfCurves N C₂ K) ∧
      ∀ (r : ℕ) (C : Fin r → DecoratedCurve), IsCurveInvariant φ₂ C → IsReducedCollection C →
        ∃ e : Fin r₂ ≃ Fin r, ∀ c, DecoratedCurve.IsEquivalent {C₂ c} {C (e c)}) ∧
    (∀ (r₁ r₂ : ℕ) (C₁ : Fin r₁ → DecoratedCurve) (C₂ : Fin r₂ → DecoratedCurve),
      IsCurveInvariant φ₁ C₁ → IsReducedCollection C₁ →
      IsCurveInvariant φ₂ C₂ → IsReducedCollection C₂ →
        (∃ (D₁ : Fin r₁ → DecoratedCurve) (D₂ : Fin r₂ → DecoratedCurve),
          (∀ c, (C₁ c).IsImage id (D₁ c)) ∧ (∀ c, (C₂ c).IsImage (fun w => H (-w).swap) (D₂ c)) ∧
            IsAdmissiblePair D₁ D₂) ∧
        ∀ (D₁ : Fin r₁ → DecoratedCurve) (D₂ : Fin r₂ → DecoratedCurve),
          ∀ (hD₁ : ∀ c, (C₁ c).IsImage id (D₁ c))
            (hD₂ : ∀ c, (C₂ c).IsImage (fun w => H (-w).swap) (D₂ c)) (h : IsAdmissiblePair D₁ D₂),
              HeegaardFloer.IsHatHomology Y (floerHomology D₁ D₂ h hD₁ hD₂)) ∧
    ∀ (r r' : ℕ) (C : Fin r → DecoratedCurve) (C' : Fin r' → DecoratedCurve),
      (∀ c, ∃ E, (C c).IsImage id E ∧ IsReducedCollection fun _ : Fin 1 => E) →
      (∀ d, ∃ E, (C' d).IsImage id E ∧ IsReducedCollection fun _ : Fin 1 => E) →
      (∀ (D E : Fin r → DecoratedCurve) (D' E' : Fin r' → DecoratedCurve)
        (hD : ∀ c, (C c).IsImage id (D c)) (hD' : ∀ c, (C' c).IsImage id (D' c))
        (hE : ∀ c, (C c).IsImage id (E c)) (hE' : ∀ c, (C' c).IsImage id (E' c))
        (h : IsAdmissiblePair D D') (h' : IsAdmissiblePair E E'),
          Nonempty (floerHomology D D' h hD hD' ≃ₗ[ZMod 2] floerHomology E E' h' hE hE')) ∧
      (∃ (D : Fin r → DecoratedCurve) (D' : Fin r' → DecoratedCurve),
        IsAdmissiblePair D D' ∧ (∀ c, (C c).IsImage id (D c)) ∧ ∀ c, (C' c).IsImage id (D' c)) ∧
      ((∀ c d, ¬ IsFreelyHomotopic (C c).curve (C' d).curve ∧
          ¬ IsFreelyHomotopic (C c).curve fun t => (C' d).curve (-t)) →
        ∃ (D : Fin r → DecoratedCurve) (D' : Fin r' → DecoratedCurve),
          IsAdmissiblePair D D' ∧
          (∀ c, (C c).IsImage id (D c)) ∧ (∀ c, (C' c).IsImage id (D' c)) ∧
          ∀ c d s s' t t', ¬ IsBigon (D c).curve (D' d).curve s s' t t') := by
  sorry

end BorderedFloer
