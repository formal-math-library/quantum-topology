/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.ClosedSubfunctor
import Canon.ClassicalLanglands.GrassmannianOrbit
import Canon.ClassicalLanglands.IndScheme
import Canon.ClassicalLanglands.PointsDimension
import Canon.RingTheory.HopfAlgebra.Radical
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Schubert cells and semi-infinite orbits in the affine Grassmannian

For a connected reductive group the dominant cocharacters index the orbits of `L⁺G` on the
`k`-points of the affine Grassmannian. This file states this decomposition, the closure relations
of these orbits and of the semi-infinite orbits, and the dimensions of the intersections.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace HopfAlgebra.BorelTorus

/-- Let `G = Spec H` be a connected reductive group over an algebraically closed field `k` of
characteristic zero, `P` a Borel subgroup with a maximal torus and unipotent radical, and give the
`k`-points of `Gr = LG/L⁺G` their Zariski topology.

* Each `k`-point lies in the orbit `Gr^m` of exactly one dominant cocharacter `m`.
* For dominant `m` the reduced closure of `Gr^m` is a projective `k`-scheme in which `Gr^m` is an
  open subscheme, smooth of dimension `⟨2ρ, m⟩`; its points are those of the `Gr^n` with `n`
  dominant and `n ≤ m`.
* Each semi-infinite orbit `S_l` is locally closed, and its closure is the union of the `S_n` with
  `n ≤ l`.
* `S_l` meets the closure of `Gr^m` exactly when `t^l` lies in that closure, and then every
  irreducible component of the intersection has dimension `⟨ρ, l + m⟩`.

Catalogue: qt-thm-w-gl-schubert-and-semi-infinite-orbits
First proved or stated (we believe): Lusztig (1983), Singularities, character formulas, and a q-analog of weight multiplicities; Mirković, Vilonen (2000), Perverse sheaves on affine Grassmannians and Langlands duality [announcement]; Mirković, Vilonen (2007), Geometric Langlands duality and representations of algebraic groups over commutative rings [proof]. -/
theorem schubertCells_semiInfiniteOrbits {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] (hG : IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : BorelTorus k H X) :
    letI := zariskiTopologyPoints (loopQuotient k H)
    (∀ x : (loopQuotient k H).obj (CommAlgCat.of k k),
      ∃! m : X →+ ℤ, P.IsDominant m ∧ x ∈ P.arcOrbit m) ∧
    (∀ m : X →+ ℤ, P.IsDominant m →
      (∃ (Y : Over (Spec (CommRingCat.of k)))
          (e : (Scheme.schemePoints (CommRingCat.of k)).obj Y ⋙ uliftFunctor.{u + 1} ≅
            (pointsClosure (loopQuotient k H) (P.arcOrbit m)).toFunctor)
          (U : Y.left.Opens) (d : ℕ),
        IsProjectiveOver (Over.homMk Y.hom : Y ⟶ Over.mk (𝟙 _)) ∧
        (∀ z : ((Scheme.schemePoints (CommRingCat.of k)).obj Y).obj (CommAlgCat.of k k),
          Set.range z.left ⊆ U ↔
            (e.hom.app (CommAlgCat.of k k) (ULift.up z)).1 ∈ P.arcOrbit m) ∧
        (d : ℤ) = m P.twoRho ∧ SmoothOfRelativeDimension d (U.ι ≫ Y.hom)) ∧
      closure (P.arcOrbit m) = ⋃ n ∈ {n | P.IsDominant n ∧ P.DominanceLE n m}, P.arcOrbit n) ∧
    (∀ l : X →+ ℤ, IsLocallyClosed (P.semiInfiniteOrbit l) ∧
      closure (P.semiInfiniteOrbit l) = ⋃ n ∈ {n | P.DominanceLE n l}, P.semiInfiniteOrbit n) ∧
    (∀ l m : X →+ ℤ, P.IsDominant m →
      ((P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)).Nonempty ↔
        P.grassmannianPoint l ∈ closure (P.arcOrbit m)) ∧
      (P.grassmannianPoint l ∈ closure (P.arcOrbit m) →
        ∃ d : ℕ, (2 * d : ℤ) = (l + m) P.twoRho ∧
          ∀ C ∈ irreducibleComponents ↥(P.semiInfiniteOrbit l ∩ closure (P.arcOrbit m)),
            pointsDimension (loopQuotient k H) (Subtype.val '' C) = d)) :=
  sorry

end HopfAlgebra.BorelTorus
