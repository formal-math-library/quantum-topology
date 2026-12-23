/-
The topological invariance of Heegaard Floer homology.
-/
import Canon.HeegaardFloer.IntegralHomology
import Canon.HeegaardFloer.Invariance
import Canon.HeegaardFloer.OrientationClass
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Topological invariance of Heegaard Floer homology

For a pointed Heegaard diagram with analytic data and a `Spin^c` structure `s`, the complex of a
flavour is spanned by the pairs `[x, i]` with `x` a generator of class `s`.

## Main statement

* `HeegaardFloer.exists_linearEquiv_homology_of_diffeomorph`: two admissible diagrams of
  diffeomorphic oriented manifolds, with the structures carried along, have isomorphic Floer
  homology in each of the four flavours.
-/

open scoped Manifold ContDiff Polynomial

namespace HeegaardFloer

/-- **Topological invariance of Heegaard Floer homology.**  Let `Y` and `Y'` be closed connected
oriented three-manifolds, `Φ : Y → Y'` an orientation preserving diffeomorphism, and `s`, `s'`
`Spin^c` structures that `Φ` carries to each other.  Every pointed Heegaard diagram of `Y'` in
general position, whatever the complex structure on its surface, carries analytic data on the same
handlebodies, circles and basepoint.  Take pointed Heegaard diagrams of genus at
least one of the two manifolds with analytic data, and a flavour: both diagrams weakly admissible
for the structures in the flavours hat and `+`, strongly admissible in the flavours `-` and `∞`.
The first diagram has one generic set of paths of almost complex structures, independent of the
second diagram, the second one generic set, independent of the path on the first, and neither set
is empty; the generators are those of the two structures.  For all paths of these sets:
over the field with two elements the homology groups are isomorphic over `F₂[U]`; over the
integers both diagrams have coherent systems of orientations, and, if the first has a generator of
`s`, equivalence classes of its systems form a torsor over `Hom(H¹(Y; ℤ), ℤ/2)` by their
differences.  The systems of the first diagram correspond to systems of the second, equivariantly
for the isomorphism `Φ^*` of first cohomology, so that each has homology isomorphic over `ℤ[U]` to
that of the corresponding one; equivalent systems on the first give isomorphic homology, and with
the system fixed any two paths of the generic set give the same homology up to isomorphism.

Catalogue: qt-thm-w-topological-invariance-of-the-heegaard-floer-gro
Convention: analytic data: OS §4.1's (p.33), every diagram has such; `V` contains the diagonal; j generic: no Sym^g(j)-sphere meets a generator. `U` is 0 on hat (linear = additive). `Hom(H¹(Y;ℤ),ℤ/2)` is `Hom(C(Y,S¹),{±1})`. The torsor needs a generator of `s`: else all systems are equivalent, each complex 0.
First proved or stated (we believe): Ozsváth–Szabó (2001), Holomorphic disks and topological invariants for closed three-manifolds. -/
theorem exists_linearEquiv_homology_of_diffeomorph
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (Y' : Type) [TopologicalSpace Y'] [T2Space Y'] [CompactSpace Y'] [ConnectedSpace Y']
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    (o : Manifold.Orientation (𝓡 3) Y) (o' : Manifold.Orientation (𝓡 3) Y')
    (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ)
    (u : ∀ q : Y, TangentSpace (𝓡 3) q)
    (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (u' : ∀ q : Y', TangentSpace (𝓡 3) q)
    (hu' : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u')
    (huu' : ∀ q, u' (Φ q) = mfderiv (𝓡 3) (𝓡 3) Φ q (u q))
    (s : SmoothEulerStructure (𝓡 3) Y) (hs : SmoothEulerStructure.mk u hu = s)
    (s' : SmoothEulerStructure (𝓡 3) Y') (hs' : SmoothEulerStructure.mk u' hu' = s')
    (f : Flavour) :
    (∀ (g : ℕ) (H₁ H₂ : Set Y') (S : Type) [TopologicalSpace S] [ChartedSpace ℂ S]
      [RiemannSurface S] (ι : S → Y') (α β : Fin (g + 1 - 1) → Circle → Y') (z : Y'),
      IsComplexHeegaardDiagram o' g 1 H₁ H₂ α β (fun _ => z) ι →
      ∃ E : AnalyticDiagram o', E.genus = g ∧ E.lowerBody = H₁ ∧ E.upperBody = H₂ ∧
        E.inclusion E.basepoint = z ∧ (fun i => E.inclusion ∘ E.lower i) ≍ α ∧
        (fun i => E.inclusion ∘ E.upper i) ≍ β) ∧
    ∀ (D : AnalyticDiagram o), 0 < D.genus → D.IsAdmissibleFor f s →
      Nonempty D.Orientations ∧
      (Set.Nonempty (α := ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)))
          (D.spinGenerators s) →
        (∀ or or₂ : D.Orientations, ∃! δ : C(Y, Circle) →* ℤˣ,
          AnalyticDiagram.HasOrientationDifference or or₂ (D.spinGenerators s) δ) ∧
        (∀ (or : D.Orientations) (δ : C(Y, Circle) →* ℤˣ), ∃ or₂ : D.Orientations,
          AnalyticDiagram.HasOrientationDifference or or₂ (D.spinGenerators s) δ) ∧
        ∀ or or₂ : D.Orientations, D.AreEquivalent or or₂ (D.spinGenerators s) ↔
          AnalyticDiagram.HasOrientationDifference or or₂ (D.spinGenerators s) 1) ∧
      ∃ P : (ℝ → SymmetricProductSpace D.Surface (D.genus + 1 - 1) →
          (Fin (D.genus + 1 - 1) → ℂ) →L[ℝ] Fin (D.genus + 1 - 1) → ℂ) → Prop,
        D.HoldsForGenericPath P ∧ Exists P ∧
        ∀ (D' : AnalyticDiagram o'), 0 < D'.genus → D'.IsAdmissibleFor f s' →
          ∃ match' : D.Orientations → D'.Orientations,
            (Set.Nonempty (α := ↥(torus (Set.range ∘ D.lower) ∩ torus (Set.range ∘ D.upper)))
              (D.spinGenerators s) →
              ∀ (or or₂ : D.Orientations) (δ : C(Y, Circle) →* ℤˣ),
                AnalyticDiagram.HasOrientationDifference or or₂ (D.spinGenerators s) δ →
                AnalyticDiagram.HasOrientationDifference (match' or) (match' or₂)
                  (D'.spinGenerators s')
                  (δ.comp (ContinuousMap.compMonoidHom' ⟨Φ, Φ.continuous⟩))) ∧
            ∃ P' : (ℝ → SymmetricProductSpace D'.Surface (D'.genus + 1 - 1) →
                (Fin (D'.genus + 1 - 1) → ℂ) →L[ℝ] Fin (D'.genus + 1 - 1) → ℂ) → Prop,
              D'.HoldsForGenericPath P' ∧ Exists P' ∧
              ∀ J J₂, P J → P J₂ →
                (∀ or or₂ : D.Orientations, D.AreEquivalent or or₂ (D.spinGenerators s) →
                  Nonempty (D.integralHomology or J f (D.spinGenerators s) ≃ₗ[ℤ[X]]
                    D.integralHomology or₂ J₂ f (D.spinGenerators s))) ∧
                ∀ J', P' J' →
                  Nonempty (D.homology J f (D.spinGenerators s) ≃ₗ[(ZMod 2)[X]]
                    D'.homology J' f (D'.spinGenerators s')) ∧
                  ∀ or : D.Orientations,
                    Nonempty (D.integralHomology or J f (D.spinGenerators s) ≃ₗ[ℤ[X]]
                      D'.integralHomology (match' or) J' f (D'.spinGenerators s')) :=
  sorry

end HeegaardFloer
