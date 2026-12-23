/-
The difference of two systems of orientations as a homomorphism on the first cohomology.
-/
import Canon.HeegaardFloer.IntegralHomology
import Canon.HeegaardFloer.SpinAdmissible

/-!
# The difference of two systems of orientations

A class in `H¹(Y; ℤ)` is a homotopy class of maps `Y → S¹`, so a homomorphism `H¹(Y; ℤ) → ℤ/2` is
a homomorphism from the group of maps `Y → S¹` to `{1, -1}`: such a one is constant on homotopy
classes, as a null homotopic map is a square.  A periodic class of disks gives the class of
`H¹(Y; ℤ)` that is dual to its domain closed by the attaching discs.  On a diagram of genus one
of `S¹ × S²` with the basepoint in a bigon only the constant class is periodic, though `H¹` is
`ℤ`; there a class with any multiplicity at the basepoint does the same, as a dual map sees a
domain only up to a multiple of the surface, and no class with the surface as domain exists.

## Main definitions

* `HeegaardFloer.AnalyticDiagram.HasOrientationDifference or or' G δ`: `δ(or, or') = δ`.
-/

open scoped Manifold ContDiff

namespace HeegaardFloer.AnalyticDiagram

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- The homomorphism `δ` is the *difference* of the systems of orientations `or`, `or'` on the
generators in `G`: for each periodic class at one of them, representing the class of `H¹(Y; ℤ)`
of a map `θ` to the circle, which is dual to its domain `P` closed by the attaching discs, the
section of the second system over that class is the one of the first times `δ θ`, for every
nearly symmetric path and every operator over the class; in genus one every class from the
generator to itself is taken.

See more: ozsvath-szabo-holomorphic-disks p.40 ; ozsvath-szabo-holomorphic-disks p.13
Convention: Hom(H¹(Y), ℤ/2) is Hom(C(Y, S¹), {±1}), the same group as a square goes to one; G is the generators of one Spin^c structure; in genus one, outside Proposition 2.15 (g > 1), π₂(x,x) embeds in H¹(Y; ℤ) (Remark 2.16), so all classes are taken, each representing its class. -/
def HasOrientationDifference {D : AnalyticDiagram o} (or or' : D.Orientations)
    (G : Set D.Generator) (δ : C(M, Circle) →* ℤˣ) : Prop :=
  ∀ x ∈ G, ∀ (φ : WhitneyClass (torus (Set.range ∘ D.lower)) (torus (Set.range ∘ D.upper))
      (x : D.SymProduct) x) (P : M → ℤ) (θ : C(M, Circle)),
    D.IsComparedClass x φ →
    (∀ p : D.Surface, p ∉ (⋃ i, Set.range (D.lower i)) ∪ ⋃ i, Set.range (D.upper i) →
      HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ D.lower) (Set.range ∘ D.upper)
        p φ (P (D.inclusion p))) →
    HasChernPairing.IsDual D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) P (fun y => (θ y : ℂ)) →
    ∀ J : D.StructurePath,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J →
      ∀ r : StripRep (D.genus + 1 - 1) D.SymProduct, r.IsOver φ →
      ∀ b : StripBorder (D.genus + 1 - 1),
        b.IsFraming (r.operator J) (stripSections (D.genus + 1 - 1))
          (stripTargets (D.genus + 1 - 1)) (stripForms (D.genus + 1 - 1)) →
        CoherentOrientation.sign or' φ J r b = (δ θ : ℤ) * CoherentOrientation.sign or φ J r b

end HeegaardFloer.AnalyticDiagram
