/-
Statement of the theorem of Manolescu, Ozsváth and Sarkar: grid homology computes knot Floer
homology.
-/
import Canon.Algebra.Module.GradedModule.GradedTensor
import Canon.Grid.Complex
import Canon.Grid.Filtered
import Canon.Grid.Homology
import Canon.Grid.Link
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Canon.HeegaardFloer.Holomorphic.HeegaardSurface
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.HeegaardFloer.Holomorphic.NearlySymmetricTriple
import Canon.Manifold.Orientation.Sphere
import Canon.Manifold3.LinkDiagram
import Mathlib.Data.ZMod.Basic

open scoped Manifold ContDiff

namespace HeegaardFloer

/-- Grid homology computes knot Floer homology (Theorem 1.1 of Manolescu, Ozsváth and Sarkar;
Theorem 1.1 of Manolescu, Ozsváth, Szabó and Thurston).

Let `L` be an oriented link in the 3-sphere with `l ≥ 1` components and `G` a grid diagram of
grid number `n` presenting `L`, the `O` of the column `start i` lying on the component `i`; a
knot `K` is the case `l = 1`.  The link has an admissible Heegaard diagram of the sphere
compatible with it, with one pair of basepoints `w i`, `z i` on every component `i`, and a
complex structure on its Heegaard surface (a Riemann surface `S` smoothly embedded onto it).
For every such diagram whose circles cross transversally and every complex structure on its
Heegaard surface there is a triple `(j, η, W)` for nearly symmetric almost complex structures,
of the complex structure `j` of `S`,
a Kähler form `η` on `S` and an open subset `W` of the symmetric product `X` of `S`, of as many
factors as the diagram has circles of each kind, whose marked points meet every region of the
diagram and whose closure does not meet the two tori; and whatever such a triple, the following
holds for a generic path `J` of `(j, η, W)`-nearly symmetric almost complex structures on `X`,
that is, on a dense countable intersection of open sets of the space of these paths with the
`C^∞` topology: there are the Maslov and Alexander gradings
`M`, `A` of the points of `T_α ∩ T_β`, for which

(1) if `L` is a knot and `n ≥ 2`, then in every bidegree the tilde grid homology of `G` is
isomorphic to the part of that bidegree of the hat knot Floer homology, defined by counting
`J`-holomorphic Whitney disks in `X`, tensored with `n - 1` copies of the two-dimensional
bigraded space `V`, the Alexander degree of the component of `G` being that of the knot;

(2) the grid complex of `G`, with its Maslov grading and its Alexander filtration, is
quasi-isomorphic as a filtered complex over the polynomial ring in `l` variables to the Heegaard
Floer complex `CF⁻`, defined by counting `J`-holomorphic Whitney disks, with its Maslov grading
and its Alexander filtration.  The variable number `i` acts on the grid complex as the variable
of the column `start i` and on `CF⁻` as the variable of the basepoint `w i`.  The levels of both
filtrations are indexed by the rational functions `s` on the components of `G`: the component of
the column `start i` is the component `i` of `L`, and the level `s` of `CF⁻` is its Alexander
level `i ↦ s (comp (start i))`.  For `l = 1` this is the statement for a knot with its Alexander
filtration.

The complex structure of the Heegaard surface of a diagram is a Riemann surface smoothly
embedded onto it.

Catalogue: qt-thm-grid-homology-computes-knot-floer-homology

Convention: `K` is `L` with `l = 1`; Floer groups are those of every admissible compatible diagram with transverse circles, complex structure and triple marked in every region whose open set has closure off the tori; generic: on a dense countable intersection of open sets of paths of nearly symmetric structures.
First proved or stated (we believe): Manolescu, Ozsváth, Sarkar (2006), A combinatorial description of knot Floer homology. -/
theorem gridHomology_equiv_hatHomologyTensorV_and_filteredQuasiIsomorphic {n l : ℕ}
    (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) l) (hl : 1 ≤ l)
    (G : Grid.Diagram n) (start : Fin l → Fin n) (hG : G.PresentsAt start L) :
    (∃ (g : ℕ) (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (α β : Fin (g + l - 1) → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (w z : Fin l → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsLinkDiagram g l H₁ H₂ α β w z L ∧
        (∀ i, w i ∈ Set.range (L i) ∧ z i ∈ Set.range (L i)) ∧
        Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (Set.range w) ∧
        ∃ (S : Type) (_ : TopologicalSpace S) (_ : ChartedSpace ℂ S)
          (_ : IsManifold 𝓘(ℂ) ω S) (ι : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
          IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) g l H₁ H₂ α β w ι) ∧
      ∀ (g : ℕ) (H₁ H₂ : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
        (α β : Fin (g + l - 1) → Circle → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
        (w z : Fin l → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1),
        Manifold3.IsLinkDiagram g l H₁ H₂ α β w z L →
        (∀ i, w i ∈ Set.range (L i) ∧ z i ∈ Set.range (L i)) →
        Manifold3.IsAdmissibleDiagram (H₁ ∩ H₂) α β (Set.range w) →
        (∀ i j s t, α i s = β j t → ∃ ε, Manifold3.IsHeegaardCrossing
          (Manifold.sphereOrientation 3) H₁ H₂ (α i) (β j) s t ε) →
        ∀ (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
          (ι : S → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
          (a b : Fin (g + l - 1) → Circle → S) (w' z' : Fin l → S),
          IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) g l H₁ H₂ α β w ι →
          (∀ i u, ι (a i u) = α i u ∧ ι (b i u) = β i u) →
          (∀ i, ι (w' i) = w i ∧ ι (z' i) = z i) →
          (∃ (B : Set S) (W : Set (SymmetricProductSpace S (g + l - 1)))
            (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
              fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
            (∃ J₀, IsNearlySymmetric (Set.range ∘ a) (Set.range ∘ b) B W η J₀) ∧
            MeetsEveryRegion (Set.range ∘ a) (Set.range ∘ b) B ∧
            Disjoint (closure W) (torus (Set.range ∘ a) ∪ torus (Set.range ∘ b))) ∧
          ∀ (B : Set S) (W : Set (SymmetricProductSpace S (g + l - 1)))
            (η : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
              fun p : S => TangentSpace 𝓘(ℝ, ℂ) p),
            ∀ hT : (∃ J₀, IsNearlySymmetric (Set.range ∘ a) (Set.range ∘ b) B W η J₀),
            MeetsEveryRegion (Set.range ∘ a) (Set.range ∘ b) B →
            Disjoint (closure W) (torus (Set.range ∘ a) ∪ torus (Set.range ∘ b)) →
            HoldsForGenericPath hT fun J =>
              ∃ (M : ↥(torus (Set.range ∘ a) ∩ torus (Set.range ∘ b)) → ℤ)
                (A : ↥(torus (Set.range ∘ a) ∩ torus (Set.range ∘ b)) → Fin l → ℚ),
                ∃ hMA : IsGrading (Set.range ∘ a) (Set.range ∘ b) w' z' J id M A,
                (l = 1 → 2 ≤ n → ∀ (d : ℤ) (s : G.Component → ℚ),
                  Nonempty (G.gridHomology (ZMod 2) (fun _ => 1) Finset.univ d s ≃ₗ[ZMod 2]
                    GradedModule.GradedTensor (ZMod 2)
                      (fun p : ℤ × (Fin l → ℚ) =>
                        hatLinkHomology (Set.range ∘ a) (Set.range ∘ b) w' z' J hMA p.1 p.2)
                      (fun p : ℤ × (Fin l → ℚ) => vSpacePower (fun _ : Fin l => n - 1) p.1 p.2)
                      (d, fun i => s (G.comp (start i))))) ∧
                letI := (MvPolynomial.rename start : MvPolynomial (Fin l) (ZMod 2) →ₐ[ZMod 2]
                  MvPolynomial (Fin n) (ZMod 2)).toRingHom.toAlgebra
                Grid.FilteredQuasiIsomorphic
                  (fun i : Fin l => Pi.single (G.comp (start i)) (1 : ℚ))
                  (fun d => (G.maslovPiece (ZMod 2) d).toAddSubgroup)
                  (fun s => (G.alexanderFiltration (ZMod 2) s).restrictScalars
                    (MvPolynomial (Fin l) (ZMod 2)))
                  ((G.gridDifferential (ZMod 2) (fun _ => 1)).restrictScalars
                    (MvPolynomial (Fin l) (ZMod 2)))
                  (maslovPiece M)
                  (fun s => alexanderLevel id A fun i => s (G.comp (start i)))
                  (minusDifferential (Set.range ∘ a) (Set.range ∘ b) w' J) :=
  sorry

end HeegaardFloer
