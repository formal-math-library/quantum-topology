/-
Statement of the theorem of Ozsváth and Szabó, as recalled by Sarkar and Wang: the homology of the
hat Heegaard Floer complex of a pointed Heegaard diagram is an invariant of the three-manifold.
-/
import Canon.AlgebraicTopology.BettiNumber
import Canon.AlgebraicTopology.HomologySphere
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.HeegaardFloer.Holomorphic.HatComplex
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple
import Canon.Manifold.Orientation
import Canon.Manifold3.PointedHeegaardDiagram
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Invariance of the hat Heegaard Floer homology: statement

* `HeegaardFloer.exists_hatFloerHomology_linearEquiv`: a closed connected oriented
  three-manifold has an admissible pointed Heegaard diagram with one basepoint and a complex
  structure on its Heegaard surface, and a vector space `ĤF` over the field with two elements
  which is the homology of the hat complex of each of its pointed Heegaard diagrams with one
  basepoint, for every complex structure of the Heegaard surface, every triple for nearly
  symmetric almost complex structures on the symmetric product of the surface and a generic
  path of such structures; and for a rational homology sphere, the homology of the hat complex
  of a diagram with `k` basepoints, admissible if `k > 1`, is the tensor product of `ĤF` with
  the homology of the torus of dimension `k - 1`.
-/

open scoped Manifold ContDiff TensorProduct DirectSum

namespace HeegaardFloer

/-- **Invariance of the hat Heegaard Floer homology** (Ozsváth–Szabó; Theorem 2.1 of Sarkar and
Wang).  Let `M` be a closed, connected, oriented 3-manifold.  Then `M` has an admissible pointed
Heegaard diagram with one basepoint and a complex structure on its Heegaard surface (a Riemann
surface smoothly embedded onto it); and there is a vector space `V` over the field with two
elements, the hat Heegaard Floer homology of `M`, such that:

(1) For every pointed Heegaard diagram of `M` with one basepoint, of any genus, which is
admissible if the first Betti number of `M` is positive, and for every complex structure on its
Heegaard surface in which the circles are smooth and cross transversally, there are triples
`(j, η, V')` for nearly symmetric almost complex structures on the symmetric product of the
surface, of as many factors as the diagram has circles of each kind, with a marked point in
every region of the diagram and with the closure of `V'` away from the two tori; and for every
such triple and a generic path `J` of `(j, η, V')`-nearly symmetric almost complex structures,
the homology of the hat complex of the diagram, defined by counting the `J`-holomorphic Whitney
disks in the symmetric product that avoid the basepoint, is isomorphic to `V`.

(2) If `M` is a rational homology sphere, then for every pointed Heegaard diagram of `M` with
`k` basepoints, of any genus, which is admissible if `k > 1`, and for every such complex
structure there are such triples, and for every one of them and a generic path `J` the homology
of the hat complex of the diagram is isomorphic to the tensor product of `V` with the singular
homology of the torus of dimension `k - 1` with coefficients in the field with two elements,
the direct sum of its homology groups of all degrees.

With one basepoint a diagram of a rational homology sphere has no non-zero periodic domain, so
it is admissible by itself.  With several basepoints it need not be: on the sphere, one lower
circle and one upper circle that are disjoint, with a basepoint in each of the two discs that
they bound away from each other, are a diagram of the three-sphere with two basepoints, the
annulus between the circles is a periodic domain, and there are no generators, so the homology
is zero, where (2) would give dimension two.  This is why (2) asks for admissibility for
`k > 1`.

Catalogue: qt-thm-invariance-of-hf-hat-from-nice-diagrams

Convention: admissibility for k > 1 is needed: S³ has a genus-0 diagram with 2 basepoints, 2 disjoint circles, no generator, so homology 0, not F₂ ⊕ F₂; generic: on a dense countable intersection of open sets of nearly symmetric paths, for triples marked in each region, open set's closure off tori.
First proved or stated (we believe): Ozsváth–Szabó (2004), Holomorphic disks and topological invariants for closed three-manifolds; Ozsváth–Szabó (2008), Holomorphic disks, link invariants and the multi-variable Alexander polynomial. -/
theorem exists_hatFloerHomology_linearEquiv
    (M : Type*) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    (o : Manifold.Orientation (𝓡 3) M) :
    (∃ (g : ℕ) (H₁ H₂ : Set M) (α β : Fin (g + 1 - 1) → Circle → M) (w : Fin 1 → M),
      Manifold3.IsPointedHeegaardDiagram g 1 H₁ H₂ α β w ∧
      Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (Set.range w) ∧
      ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S) (_ : IsManifold 𝓘(ℂ) ω S)
        (ι : S → M), IsComplexHeegaardDiagram o g 1 H₁ H₂ α β w ι) ∧
    ∃ (V : Type) (_ : AddCommGroup V) (_ : Module (ZMod 2) V),
      (∀ (g : ℕ) (H₁ H₂ : Set M) (α β : Fin (g + 1 - 1) → Circle → M) (w : Fin 1 → M),
        Manifold3.IsPointedHeegaardDiagram g 1 H₁ H₂ α β w →
        (0 < AlgebraicTopology.bettiNumber 1 M →
          Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (Set.range w)) →
        ∀ (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
          (ι : S → M) (a b : Fin (g + 1 - 1) → Circle → S) (w' : Fin 1 → S),
          IsComplexHeegaardDiagram o g 1 H₁ H₂ α β w ι → (∀ i, ι (w' i) = w i) →
          (∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u) →
          (∃ (B : Set S) (V' : Set (SymmetricProductSpace S (g + 1 - 1)))
            (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
              fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
            (∃ J₀, IsNearlySymmetric (Set.range ∘ a) (Set.range ∘ b) B V' η J₀) ∧
            MeetsEveryRegion (Set.range ∘ a) (Set.range ∘ b) B ∧
            Disjoint (closure V') (torus (Set.range ∘ a) ∪ torus (Set.range ∘ b))) ∧
          ∀ (B : Set S) (V' : Set (SymmetricProductSpace S (g + 1 - 1)))
            (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
              fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
            ∀ hT : (∃ J₀, IsNearlySymmetric (Set.range ∘ a) (Set.range ∘ b) B V' η J₀),
            MeetsEveryRegion (Set.range ∘ a) (Set.range ∘ b) B →
            Disjoint (closure V') (torus (Set.range ∘ a) ∪ torus (Set.range ∘ b)) →
            HoldsForGenericPath hT fun J =>
              Nonempty (hatFloerHomology (Set.range ∘ a) (Set.range ∘ b) w' J ≃ₗ[ZMod 2] V)) ∧
      (AlgebraicTopology.HasHomologyOfSphere ℚ 3 M →
        ∀ (g k : ℕ) (H₁ H₂ : Set M) (α β : Fin (g + k - 1) → Circle → M) (w : Fin k → M),
        Manifold3.IsPointedHeegaardDiagram g k H₁ H₂ α β w →
        (1 < k → Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (Set.range w)) →
        ∀ (S : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
          (ι : S → M) (a b : Fin (g + k - 1) → Circle → S) (w' : Fin k → S),
          IsComplexHeegaardDiagram o g k H₁ H₂ α β w ι → (∀ i, ι (w' i) = w i) →
          (∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u) →
          (∃ (B : Set S) (V' : Set (SymmetricProductSpace S (g + k - 1)))
            (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
              fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
            (∃ J₀, IsNearlySymmetric (Set.range ∘ a) (Set.range ∘ b) B V' η J₀) ∧
            MeetsEveryRegion (Set.range ∘ a) (Set.range ∘ b) B ∧
            Disjoint (closure V') (torus (Set.range ∘ a) ∪ torus (Set.range ∘ b))) ∧
          ∀ (B : Set S) (V' : Set (SymmetricProductSpace S (g + k - 1)))
            (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
              fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
            ∀ hT : (∃ J₀, IsNearlySymmetric (Set.range ∘ a) (Set.range ∘ b) B V' η J₀),
            MeetsEveryRegion (Set.range ∘ a) (Set.range ∘ b) B →
            Disjoint (closure V') (torus (Set.range ∘ a) ∪ torus (Set.range ∘ b)) →
            HoldsForGenericPath hT fun J =>
              Nonempty (hatFloerHomology (Set.range ∘ a) (Set.range ∘ b) w' J ≃ₗ[ZMod 2]
                V ⊗[ZMod 2] ⨁ n : ℕ,
                  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) n).obj
                    (ModuleCat.of (ZMod 2) (ZMod 2))).obj (TopCat.of (Fin (k - 1) → Circle)))) :=
  sorry

end HeegaardFloer
