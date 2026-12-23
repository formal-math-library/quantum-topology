/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.ClassicalLanglands.AffineFppf
import Canon.ClassicalLanglands.AffineGrassmannian
import Canon.ClassicalLanglands.IndScheme
import Canon.RingTheory.HopfAlgebra.Radical
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Sites.Sheafification
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Types.Basic

/-!
# The affine Grassmannian is ind-projective and is computed by any curve
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite

namespace AlgebraicGeometry

/-- Let `k` be an algebraically closed field of characteristic zero, `G = Spec H` a connected
reductive group over `k` and `Gr` its affine Grassmannian of torsors on the disc trivialised on
the punctured disc. Then `Gr` is an fppf sheaf and the map of cosets `g L⁺G ↦ (E₀, g)` exhibits it
as the sheaf associated with `R ↦ LG(R)/L⁺G(R)`; it is the union of a sequence of projective
`k`-schemes along closed immersions; and for every smooth connected curve `X` over `k`, point
`x ∈ X(k)` and uniformiser `t` at `x`, restriction to the disc is, for every `R`, a bijection from
the classes of torsors on `X × Spec R` trivialised away from `x × Spec R` to `Gr(R)`.

Catalogue: qt-thm-w-gl-affine-grassmannian-ind-projective
First proved or stated (we believe): Beauville, Laszlo (1994), Conformal blocks and generalized theta functions [SL_r]; Beauville, Laszlo (1995), Un lemme de descente [gluing]; Beilinson, Drinfeld (1990s), Quantization of Hitchin's integrable system and Hecke eigensheaves [general G]. -/
theorem torsorGrassmannian_indProjective_beauvilleLaszlo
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
      Function.Bijective ((restrictToDisc G ht).app R) := sorry

end AlgebraicGeometry
