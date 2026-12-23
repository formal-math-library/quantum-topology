/-
Statements of the hyperbolic Dehn surgery theorems for closed fillings and their volumes.
-/
import Canon.Hyperbolic.Manifold
import Canon.Manifold.Orientation
import Canon.Manifold3.BoundarySlope
import Canon.Manifold3.BoundaryTorus
import Canon.Manifold3.DehnFilling
import Canon.TopManifold.Boundary
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.RingTheory.Coprime.Basic

/-!
# Hyperbolic Dehn surgery: statements

A cusped hyperbolic 3-manifold enters these statements as the interior of a compact 3-manifold
`M` with boundary whose boundary tori, with a meridian `mᵢ` and a longitude `lᵢ` on each, are
given by `T : Manifold3.BoundaryTori M k`; the complete hyperbolic structure lives on the
manifold interior. The slope `a mᵢ + b lᵢ` on the `i`-th torus is represented by the curve
`T.curve i a b` (`Manifold3.BoundaryTori.curve`), and filled manifolds are the spaces related to
`M` by `Manifold3.IsDehnFilling` along such curves. Where some cusps are left unfilled, their
tori stay as boundary of the filling, and the filled manifold is the complement of the boundary
`TopManifold.boundary`. In the comparison of volumes the boundary of the compact manifold is
arbitrary, and only the tori of the cusps that are replaced are named, as boundary tori in the
sense of `Manifold3.IsBoundaryTorus`.

* `Hyperbolic.dehnFilling_oneCusp`: all but finitely many fillings of a one-cusped manifold are
  hyperbolic, with volume below and converging to that of the cusped manifold.
* `Hyperbolic.volume_lt_of_isDehnFilling`: filling cusps strictly decreases the volume.
* `Hyperbolic.exists_finite_exceptional_slopes`: with finitely many slopes excluded on each cusp,
  every filling of a manifold with several cusps is hyperbolic.
-/

open scoped Manifold ContDiff

namespace Hyperbolic

universe u

/-- **Hyperbolic Dehn surgery on a one-cusped manifold.** Let `M` be a compact orientable
3-manifold with a single boundary torus `T`, with its meridian and longitude, whose interior
carries a complete hyperbolic structure `S` of finite volume. Then (1) for all coprime `(p, q)`
outside a finite set, every space obtained from `M` by attaching a solid torus along the boundary
with meridian the curve `T.curve 0 p q` of the slope `p m + q l` has a complete hyperbolic
structure; (2) every complete hyperbolic structure on such a filling, for any coprime `(p, q)`,
has volume less than that of `S`; (3) these volumes tend to the volume of `S` as `p ^ 2 + q ^ 2`
tends to infinity.

Catalogue: qt-thm-thurston-s-hyperbolic-dehn-surgery-theorem
Convention: the cusped manifold is the interior of a compact manifold M with one boundary torus T, which carries the meridian m and the longitude l; the slope with coefficients (p, q) is p m + q l, with its curve T.curve 0 p q; the volume of a filling is that of any complete hyperbolic structure on it.
First proved or stated (we believe): Thurston (1980), The Geometry and Topology of Three-Manifolds. -/
theorem dehnFilling_oneCusp
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    (T : Manifold3.BoundaryTori M 1) (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (S : CompleteStructure ((𝓡∂ 3).interior M)) (hvol : S.volume < ⊤) :
    (∃ F : Finset (ℤ × ℤ), ∀ p q : ℤ, IsCoprime p q → (p, q) ∉ F →
      ∀ (X : Type u) [TopologicalSpace X],
        Manifold3.IsDehnFilling M (fun _ : Unit => Set.range (T.torus 0))
          (fun _ => T.curve 0 p q) X →
        Nonempty (CompleteStructure X)) ∧
    (∀ p q : ℤ, IsCoprime p q → ∀ (X : Type u) [TopologicalSpace X],
      Manifold3.IsDehnFilling M (fun _ : Unit => Set.range (T.torus 0))
        (fun _ => T.curve 0 p q) X →
      ∀ S' : CompleteStructure X, S'.volume < S.volume) ∧
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ p q : ℤ, IsCoprime p q → R < (p : ℝ) ^ 2 + (q : ℝ) ^ 2 →
      ∀ (X : Type u) [TopologicalSpace X],
        Manifold3.IsDehnFilling M (fun _ : Unit => Set.range (T.torus 0))
          (fun _ => T.curve 0 p q) X →
        ∀ S' : CompleteStructure X, S'.volume < S.volume + ENNReal.ofReal ε ∧
          S.volume < S'.volume + ENNReal.ofReal ε) := sorry

/-- **Volume decreases under Dehn filling.** Let `M₁` be a compact 3-manifold with boundary and
`M₂` a 3-manifold with boundary, whose interiors carry complete hyperbolic structures `S₁` and
`S₂` of finite volume; the cusps of the interiors are at the boundary components. If `M₂` is
obtained from `M₁` by attaching solid tori along the boundary tori `T i` of `M₁`, for `i` in a
nonempty finite index type, that is by replacing the cusps at these tori, then the volume of `S₂`
is less than the volume of `S₁`.

Catalogue: qt-thm-volume-monotonicity-under-hyperbolic-dehn-surgery
Convention: the manifolds are the interiors of M₁, compact, and M₂, their cusps at the boundary components; the cusps replaced are at the boundary tori T i, a non-empty finite family, so the manifolds differ; the cusps kept are at any other components, tori or Klein bottles; the curves c are arbitrary.
First proved or stated (we believe): Thurston (1980), The Geometry and Topology of Three-Manifolds. -/
theorem volume_lt_of_isDehnFilling
    {M₁ : Type u} [TopologicalSpace M₁] [T2Space M₁] [SecondCountableTopology M₁] [CompactSpace M₁]
    [ChartedSpace (EuclideanHalfSpace 3) M₁] [IsManifold (𝓡∂ 3) ∞ M₁]
    {M₂ : Type u} [TopologicalSpace M₂] [T2Space M₂] [SecondCountableTopology M₂]
    [ChartedSpace (EuclideanHalfSpace 3) M₂] [IsManifold (𝓡∂ 3) ∞ M₂]
    {ι : Type*} [Finite ι] [Nonempty ι] (T : ι → Set M₁)
    (hT : ∀ i, Manifold3.IsBoundaryTorus M₁ (T i)) (c : ι → Circle → M₁)
    (hfill : Manifold3.IsDehnFilling M₁ T c M₂)
    (S₁ : CompleteStructure ((𝓡∂ 3).interior M₁)) (h₁ : S₁.volume < ⊤)
    (S₂ : CompleteStructure ((𝓡∂ 3).interior M₂)) (h₂ : S₂.volume < ⊤) :
    S₂.volume < S₁.volume := sorry

/-- **Finiteness of exceptional fillings.** Let `M` be a compact orientable 3-manifold with
`k ≥ 1` boundary tori `T`, each with its meridian and longitude, whose interior carries a
complete hyperbolic structure of finite volume. Then there are finite sets `E i` of integer
pairs such that, for every set `J` of cusps and coprime pairs `d i ∉ E i` for `i ∈ J`, every
space `X` obtained from `M` by attaching solid tori along the tori `T.torus i`, `i ∈ J`, with
meridians the curves `T.curve i (d i).1 (d i).2` of the slopes `(d i).1 mᵢ + (d i).2 lᵢ`, has a
complete hyperbolic structure of finite volume on its interior, the complement of its boundary as a
3-manifold. So the unfilled tori are cusps again. Nothing is assumed of the space `X` beyond its
being such a filling.

Catalogue: qt-cor-finiteness-of-exceptional-surgeries-thurston
Convention: M is compact with boundary tori T, one for each cusp; a tuple of coefficients is the set J of cusps with coefficient other than ∞ and the pairs d i for i in J; unfilled tori stay as boundary of the filling X, whose interior, the set of its non-boundary points, is the filled manifold.
First proved or stated (we believe): Thurston (1980), The Geometry and Topology of Three-Manifolds. -/
theorem exists_finite_exceptional_slopes
    {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
    {k : ℕ} (hk : 1 ≤ k) (T : Manifold3.BoundaryTori M k)
    (hor : Manifold.IsOrientableB (𝓡∂ 3) M)
    (S : CompleteStructure ((𝓡∂ 3).interior M)) (hvol : S.volume < ⊤) :
    ∃ E : Fin k → Finset (ℤ × ℤ),
      ∀ (J : Set (Fin k)) (d : Fin k → ℤ × ℤ),
        (∀ i ∈ J, IsCoprime (d i).1 (d i).2 ∧ d i ∉ E i) →
        ∀ (X : Type u) [TopologicalSpace X],
          Manifold3.IsDehnFilling M (fun i : J => Set.range (T.torus i))
            (fun i => T.curve i (d i).1 (d i).2) X →
          ∃ S' : CompleteStructure ↥(TopManifold.boundary 3 X)ᶜ, S'.volume < ⊤ := sorry

end Hyperbolic
