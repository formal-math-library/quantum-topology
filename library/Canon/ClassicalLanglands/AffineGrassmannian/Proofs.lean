/-
The affine Grassmannian is ind-projective and is computed by any curve: proof.
-/
import Canon.ClassicalLanglands.AffineGrassmannian.Statements
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.BeauvilleLaszlo
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.DiscModuli
import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.Moduli
import Canon.Lemmas.ClassicalLanglands.BeilinsonDrinfeld.ReductiveModel

/-!
# The affine Grassmannian is ind-projective and is computed by any curve: proof

Torsors on the disc trivialised on the punctured disc are the admissible lattices of a matrix
model of the group.  These form an fppf sheaf, the union of the bands, which are projective; a
lattice comes fppf locally from a loop; and on a curve a uniformiser is a parameter near its
point, where lattices are those of the disc.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

namespace AlgebraicGeometry

-- The statement finds finite presentation through this instance; the imports here offer a second.
attribute [local instance 2000] locallyOfFinitePresentation_asOver_of_finitePresentation

/-- For a connected reductive group in characteristic zero the affine Grassmannian of torsors on
the disc is the fppf quotient `LG/L⁺G`, is ind-projective and is computed by any curve.

Route: lattices instead of affine homogeneous spaces. A comatrix generating `H` and a normalised
integral (`HopfAlgebra.IsReductive.nonempty_matrixModel`) turn trivialised torsors into admissible
lattices (`HopfAlgebra.MatrixModel.torsorGrassmannianIso`). Quotient: cosets have distinct lattices
and a lattice comes from a loop after an fppf extension of the coefficients, the torsor having a
point there that lifts through the powers of `t` by smoothness
(`HopfAlgebra.exists_fppf_pointLattice`,
`HopfAlgebra.MatrixModel.isIso_sheafifyLift_cosetToTorsorGrassmannian`). Ind-projectivity: the
lattices between two powers of `t` form closed subschemes of Grassmannians
(`HopfAlgebra.MatrixModel.exists_bandScheme`,
`HopfAlgebra.MatrixModel.exists_isIndPresentation_torsorGrassmannian`). Beauville–Laszlo:
`AlgebraicGeometry.IsUniformizerAt.restrictToDisc_bijective`, by gluing with the trivial
torsor away from the point and comparing lattices along a parameter. Departures: no closed
embedding into the Grassmannian of `GLₙ` through an affine quotient `GLₙ/G` and no descent theorem
of Beauville and Laszlo is used; admissibility is a closed condition on lattices by the Reynolds
operator, and lattices for a parameter are modules over the quotients by its powers. -/
theorem torsorGrassmannian_indProjective_beauvilleLaszlo_proved
    (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
    [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H) :
    let G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))
    (∃ hGr : Presheaf.IsSheaf (affineFppfTopology (CommRingCat.of k))
        (unopUnop (CommAlgCat.{u} k) ⋙ torsorGrassmannian G),
      IsIso (sheafifyLift (affineFppfTopology (CommRingCat.of k))
        (Functor.whiskerLeft (unopUnop (CommAlgCat.{u} k)) (cosetToTorsorGrassmannian k H))
        hGr)) ∧
    (∃ (Z : ULift.{u} ℕ ⥤ Over (Spec (CommRingCat.of k)))
      (ι : ∀ n, (Scheme.schemePoints (CommRingCat.of k)).obj (Z.obj n) ⋙ uliftFunctor.{u + 1} ⟶
        torsorGrassmannian G),
      IsIndPresentation Z ι ∧ ∀ n, IsProjectiveOver (toUnit (Z.obj n))) ∧
    ∀ (X : Over (Spec (CommRingCat.of k))) [SmoothOfRelativeDimension 1 X.hom]
      [IsSeparated X.hom] [QuasiCompact X.hom] [ConnectedSpace X.left]
      (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X)
      (t : X.left.presheaf.stalk (x.left (IsLocalRing.closedPoint k))) (ht : IsUniformizerAt x t)
      (R : CommAlgCat.{u} k),
      Function.Bijective ((restrictToDisc G ht).app R) := by
  intro G
  have : Algebra.Smooth k H := hG.1
  obtain ⟨M⟩ := hG.nonempty_matrixModel
  have hΘ : Functor.whiskerRight M.cosetToLattice uliftFunctor.{u + 1} ≫
      M.torsorGrassmannianIso.inv = cosetToTorsorGrassmannian k H :=
    (Iso.comp_inv_eq _).2 M.cosetToTorsorGrassmannian_comp_iso.symm
  refine ⟨⟨M.isSheaf_torsorGrassmannian M.torsorGrassmannianIso.symm,
      M.isIso_sheafifyLift_cosetToTorsorGrassmannian M.torsorGrassmannianIso.symm hΘ⟩,
    M.exists_isIndPresentation_torsorGrassmannian M.torsorGrassmannianIso.symm,
    fun X _ _ _ _ x t ht R => ?_⟩
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  exact ht.restrictToDisc_bijective M R

end AlgebraicGeometry
