/-
Statement of the convergence of the volumes of hyperbolic Dehn fillings along long slopes.
-/
import Canon.Hyperbolic.Cusp
import Canon.Hyperbolic.GeometricLimit
import Canon.Manifold.Orientation
import Canon.Manifold3.BoundarySlope
import Canon.Manifold3.BoundaryTori
import Canon.Manifold3.DehnFilling
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.RingTheory.Coprime.Basic

/-!
# Volumes of Dehn fillings along long slopes: statement

A cusped hyperbolic 3-manifold enters as the interior of a compact 3-manifold `M` with boundary
whose boundary tori, with a meridian `mᵢ` and a longitude `lᵢ` on each, are given by
`T : Manifold3.BoundaryTori M k`; the complete hyperbolic structure `S` lives on the manifold
interior. The slope `a mᵢ + b lᵢ` on the `i`-th torus, for coprime `a` and `b`, is the curve
`T.curve i a b` of `Manifold3.BoundaryTori.curve`, and its length is measured on the boundary of a
horoball neighbourhood `C i` of the `i`-th cusp by `Hyperbolic.CompleteStructure.IsSlopeLength`,
through the inclusion of the interior into `M`.

* `Hyperbolic.volume_dehnFilling_near_of_slopeLength`: the Dehn fillings along slopes that are
  long in a fixed family of disjoint cusp neighbourhoods are hyperbolic, their volumes are close
  to the volume of the cusped manifold, and they converge geometrically to the cusped manifold
  as the lengths of the slopes tend to infinity; in general, the volumes of complete hyperbolic
  3-manifolds that converge geometrically to one of finite volume converge to its volume.
-/

open scoped Manifold ContDiff

namespace Hyperbolic

universe u

/-- **Volumes of Dehn fillings converge.** Let `M` be a compact orientable 3-manifold with
`k ≥ 1` boundary tori `T`, whose interior carries a complete hyperbolic structure `S` of finite
volume; let `C i` be pairwise disjoint horoball neighbourhoods of its cusps.

* For every `ε > 0` there is `L > 0` such that, for every nonempty set `J` of cusps and coprime
  pairs `d j`, `j ∈ J`, for which the slope `T.curve j (d j).1 (d j).2` has length greater than
  `L` on the boundary of `C j`, every 3-manifold with boundary `X` obtained from `M` by attaching
  solid tori along the tori `T.torus j`, `j ∈ J`, with these slopes as meridians, has a complete
  hyperbolic structure on its interior, and every such structure has volume within `ε` of the
  volume of `S`.
* Let `X n` be a sequence of such fillings, of the cusps in `J n` along the coprime pairs `d n j`,
  in which the lengths of the filled slopes tend to infinity: for every `L` the slopes filled in
  `X n` are longer than `L` for all large `n`. Then there is `N` such that the interiors of the
  `X n` with `n ≥ N` have complete hyperbolic structures and, with any such structures `S' n`,
  converge geometrically to the interior of `M` with the structure `S`: for every base point `x`
  of the interior of `M` there are base points `x' n` for which the convergence holds.
* If complete hyperbolic 3-manifolds `X n`, with structures `S' n` and any base points `x' n`,
  converge geometrically to a complete hyperbolic 3-manifold `Y` of finite volume, then their
  volumes converge to the volume of `Y`.

Catalogue: qt-thm-volumes-of-dehn-fillings-converge
First proved or stated (we believe): Thurston (1980), The Geometry and Topology of Three-Manifolds.
See more: purcell-hyperbolic-knot-theory p.133
Convention: M's cusps are boundary tori T, slopes coprime pairs measured at their own cusp; the geometric convergence and the continuity of volume are the theorem and the display of p.133, for a limit of finite volume; any complete structure gives a filling's volume; base points of fillings are chosen. -/
theorem volume_dehnFilling_near_of_slopeLength
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {k : ℕ} (hk : 1 ≤ k) (T : Manifold3.BoundaryTori M k)
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (S : CompleteStructure ((𝓡∂ 3).interior M)) (hvol : S.volume < ⊤)
    (C : Fin k → Set ((𝓡∂ 3).interior M)) (hC : ∀ i, S.IsCuspNeighbourhood (C i))
    (hCdisj : Pairwise (Function.onFun Disjoint C)) :
    (∀ ε : ℝ, 0 < ε → ∃ L : ℝ, 0 < L ∧
      ∀ (J : Set (Fin k)) (d : Fin k → ℤ × ℤ), J.Nonempty →
        (∀ j ∈ J, IsCoprime (d j).1 (d j).2 ∧ ∃ ℓ : ℝ, L < ℓ ∧
          S.IsSlopeLength (C j) Subtype.val (T.curve j (d j).1 (d j).2) ℓ) →
        ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
          [ChartedSpace (EuclideanHalfSpace 3) X] [IsManifold (𝓡∂ 3) ∞ X],
          Manifold3.IsDehnFilling M (fun i : J => Set.range (T.torus i))
            (fun i : J => T.curve i (d i).1 (d i).2) X →
          Nonempty (CompleteStructure ((𝓡∂ 3).interior X)) ∧
            ∀ S' : CompleteStructure ((𝓡∂ 3).interior X),
              S'.volume < S.volume + ENNReal.ofReal ε ∧
                S.volume < S'.volume + ENNReal.ofReal ε) ∧
      (∀ (J : ℕ → Set (Fin k)) (d : ℕ → Fin k → ℤ × ℤ),
        (∀ n, (J n).Nonempty ∧ ∀ j ∈ J n, IsCoprime (d n j).1 (d n j).2) →
        (∀ L : ℝ, ∃ N : ℕ, ∀ n, N ≤ n → ∀ j ∈ J n, ∃ ℓ : ℝ, L < ℓ ∧
          S.IsSlopeLength (C j) Subtype.val (T.curve j (d n j).1 (d n j).2) ℓ) →
        ∀ (X : ℕ → Type u) [∀ n, TopologicalSpace (X n)] [∀ n, T2Space (X n)]
          [∀ n, SecondCountableTopology (X n)] [∀ n, ChartedSpace (EuclideanHalfSpace 3) (X n)]
          [∀ n, IsManifold (𝓡∂ 3) ∞ (X n)],
          (∀ n, Manifold3.IsDehnFilling M (fun i : J n => Set.range (T.torus i))
            (fun i : J n => T.curve i (d n i).1 (d n i).2) (X n)) →
          ∃ N : ℕ, (∀ n, Nonempty (CompleteStructure ((𝓡∂ 3).interior (X (N + n))))) ∧
            ∀ (S' : ∀ n, CompleteStructure ((𝓡∂ 3).interior (X (N + n))))
              (x : (𝓡∂ 3).interior M), ∃ x' : ∀ n, (𝓡∂ 3).interior (X (N + n)),
                CompleteStructure.ConvergesGeometrically S' x' S x) ∧
      ∀ (X : ℕ → Type u) [∀ n, TopologicalSpace (X n)] (Y : Type u) [TopologicalSpace Y]
        (S' : ∀ n, CompleteStructure (X n)) (x' : ∀ n, X n) (S₀ : CompleteStructure Y) (y : Y),
        S₀.volume < ⊤ → CompleteStructure.ConvergesGeometrically S' x' S₀ y →
          Filter.Tendsto (fun n => (S' n).volume) Filter.atTop (nhds S₀.volume) :=
  sorry

end Hyperbolic
