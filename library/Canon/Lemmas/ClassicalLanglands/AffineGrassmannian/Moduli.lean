/-
The torsor Grassmannian from its description by lattices.
-/
import Canon.ClassicalLanglands.AffineGrassmannian
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.QuotientIso

/-!
# Sheaf property and ind-projectivity of the torsor Grassmannian

Let the classes of trivialised torsors on the disc be identified, naturally in the algebra and
compatibly with the classes of loops, with the admissible lattices of a matrix model. Then they form
the sheaf quotient `LG/L⁺G` and are a union of a sequence of projective schemes.

## Main results

* `HopfAlgebra.MatrixModel.isSheaf_torsorGrassmannian`
* `HopfAlgebra.MatrixModel.isIso_sheafifyLift_cosetToTorsorGrassmannian`
* `HopfAlgebra.MatrixModel.exists_isIndPresentation_torsorGrassmannian`
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory

namespace HopfAlgebra.MatrixModel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (M : MatrixModel k H)
  (Θ : M.latticeFunctor ⋙ uliftFunctor.{u + 1} ≅
    torsorGrassmannian ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))

include Θ

/-- The torsor Grassmannian is an fppf sheaf. -/
theorem isSheaf_torsorGrassmannian :
    Presheaf.IsSheaf (affineFppfTopology (CommRingCat.of k))
      (unopUnop (CommAlgCat.{u} k) ⋙
        torsorGrassmannian ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))) :=
  (Presheaf.isSheaf_of_iso_iff (Functor.isoWhiskerLeft (unopUnop (CommAlgCat.{u} k)) Θ)).1
    ((isSheaf_iff_isSheaf_of_type _ _).2 M.isSheaf_latticeFunctor)

/-- A sequence of projective schemes presents the torsor Grassmannian. -/
theorem exists_isIndPresentation_torsorGrassmannian :
    ∃ (Z : ULift.{u} ℕ ⥤ Over (Spec (CommRingCat.of k)))
      (ι : ∀ n, (Scheme.schemePoints (CommRingCat.of k)).obj (Z.obj n) ⋙ uliftFunctor.{u + 1} ⟶
        torsorGrassmannian ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))),
      IsIndPresentation Z ι ∧ ∀ n, IsProjectiveOver (toUnit (Z.obj n)) := by
  obtain ⟨Z, ι, hι, hq⟩ := M.exists_isIndPresentation_latticeFunctor.{u, u + 1}
    (toGroundPoints (CommRingCat.of k) _)
  refine ⟨Z, fun n ↦ ι n ≫ Θ.hom, hι.comp_iso Θ, fun n ↦ ?_⟩
  obtain ⟨q, hq, -⟩ := hq n
  exact toUnit_unique q (toUnit (Z.obj n)) ▸ hq

variable [Algebra.FinitePresentation k H] [Algebra.Smooth k H]
  (hΘ : Functor.whiskerRight M.cosetToLattice uliftFunctor.{u + 1} ≫ Θ.hom =
    cosetToTorsorGrassmannian k H)

include hΘ

/-- The map of cosets exhibits the torsor Grassmannian as the associated sheaf. -/
theorem isIso_sheafifyLift_cosetToTorsorGrassmannian :
    IsIso (sheafifyLift (affineFppfTopology (CommRingCat.of k))
      (Functor.whiskerLeft (unopUnop (CommAlgCat.{u} k)) (cosetToTorsorGrassmannian k H))
      (M.isSheaf_torsorGrassmannian Θ)) := by
  have := M.isLocallyInjective_cosetToLattice
  have := M.isLocallySurjective_cosetToLattice
  simp only [← hΘ, Functor.whiskerLeft_comp]
  exact isIso_sheafifyLift _ _ _

end HopfAlgebra.MatrixModel

end
