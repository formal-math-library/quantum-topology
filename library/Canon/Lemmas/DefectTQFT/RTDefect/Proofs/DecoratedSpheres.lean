/-
The spheres around points of theories with surface defects are the decorated spheres.
-/
import Canon.Lemmas.DefectTQFT.RTDefect.SphereObjects
import Canon.Lemmas.DefectTQFT.SmoothBord.Proofs.SphereBordisms

/-!
# Decorated spheres with smooth strata

The elements of `DefectTQFT.RTDefect.defectSpheres` are the classes of decorated bordisms of
regions, walls and lines with smooth strata, from nothing to nothing, whose underlying manifold is
the sphere.

## Main result

* `DefectTQFT.RTDefect.existsUnique_equiv_defectSpheres`

## See more

* N. Carqueville, I. Runkel, G. Schaumann, *Orbifolds of n-dimensional defect TQFTs*, (2.16)
-/

open CategoryTheory MonoidalCategory OrientedStratified TensorCat

universe v

namespace DefectTQFT.RTDefect

open StratifiedComplex FurtherTheory.PointDefects FurtherTheory.RTDefect

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  (P : ∀ i j, FoldedProduct k (θ i) (θ j))
  (E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a))

/-- **The elements of `DefectTQFT.RTDefect.defectSpheres` are exactly the decorated spheres**: the
classes of decorated bordisms of regions, walls and lines with smooth strata, from nothing to
nothing, whose underlying manifold is the sphere.  One bijection alone takes the class of a complex
to that of the bordism that it triangulates.  The strata around the walls and lines of these
bordisms are those which the complexes around walls and lines triangulate. -/
theorem existsUnique_equiv_defectSpheres :
    ∃! F : (adjacencyLevel.{v + 1} 2).Maps (tail (higherData P E)).Label,
      (tail (higherData P E)).IsTriangulationOf F ∧
        ∃! e : defectSpheres P E ≃ {f : 𝟙_ (DecoratedClosed F) ⟶ 𝟙_ (DecoratedClosed F) //
            ∃ M : DecoratedBord (𝟙_ (DecoratedClosed F)) (𝟙_ (DecoratedClosed F)),
              M.toHom = f ∧ Nonempty (M.carrier ≃ₜ UnitSphere 2)},
          ∀ c f, e c = f ↔ ∃ (S : StratifiedComplex (HigherLabel P E) 1)
            (M : DecoratedBord (𝟙_ (DecoratedClosed F)) (𝟙_ (DecoratedClosed F)))
            (h : S.Space ≃ₜ M.carrier), Class.mk S = c.1 ∧ M.toHom = f.1 ∧
              S.IsLabelledTriangulation M.strat (Decorated.raise ∘ M.label) h :=
  existsUnique_equiv_sphereBordisms (by norm_num) (higherData P E)

end DefectTQFT.RTDefect
