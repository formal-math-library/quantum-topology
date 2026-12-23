import Canon.DefectTQFT.Orbifold.Theory
import Canon.DefectTQFT.TrivialRT
import Canon.DefectTQFT.TuraevViro
import Canon.DefectTQFT.TuraevViroOrbifold
import Canon.TensorCat.SphericalFusion
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Turaev–Viro theory as an orbifold of the trivial Reshetikhin–Turaev theory: statement
-/

open CategoryTheory MonoidalCategory TensorCat

universe u v₁ u₁

noncomputable section

namespace DefectTQFT

/-- **Turaev–Viro theory is an orbifold of the trivial Reshetikhin–Turaev defect theory.**  Let
`k` be algebraically closed and `C` a spherical fusion category over `k` with representatives
`S` of the classes of simple objects and non-zero dimension.  The Euler-completed trivial
Reshetikhin–Turaev defect theory `Z` exists, and the labels that `C` gives are the labels of an
orbifold datum for `Z`; for each such datum its orbifold theory exists, as does the Turaev–Viro
theory of `C`, and every orbifold theory of the datum is isomorphic to every Turaev–Viro theory
of `C` by a monoidal natural isomorphism.  The labels of the uncompleted theory, whose regions
carry nothing, are those whose insertions are all one.

First proved or stated (we believe): Carqueville, Runkel, Schaumann (2020), Orbifolds of Reshetikhin–Turaev TQFTs.
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.49
Convention: the trivial theory is Euler completed, as the insertions on surfaces and regions are needed for the weights of edges and vertices of a triangulation (crs-orbifolds-reshetikhin-turaev p.69); bordisms are smooth with C¹ triangulations, decorated bordisms piecewise linear.
Catalogue: qt-thm-w-turaevviro-theory-as-an-orbifold-of-trivial-resh -/
theorem turaevViro_iso_orbifold_trivialRT {k : Type u} [Field k] [IsAlgClosed k] {C : Type u₁}
    [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsAdditiveSpherical k C] [IsSphericalFusion k C] {N : ℕ} (S : Fin N → C)
    (hS : ∀ i, IsSimpleObject k (S i)) (hS_ne : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hS_all : ∀ X : C, IsSimpleObject k X → ∃ i, Nonempty (X ≅ S i))
    (hdim : IsAdditiveSpherical.categoryDim k C ≠ 0) :
    ∃ (Z : DefectObj (trivialRTData k) ⥤ ModuleCat.{u} k) (_ : Z.Braided),
      IsTrivialRTTheory Z ∧
      (∃ A : OrbifoldDatum Z, IsSphericalOrbifoldDatum S hS A.toOrbifoldLabels) ∧
      ∀ A : OrbifoldDatum Z, IsSphericalOrbifoldDatum S hS A.toOrbifoldLabels →
        (∃ T : BordismB.TQFT 2 (ModuleCat.{u} k), IsOrbifoldTheory A T) ∧
        (∃ T : BordismB.TQFT 2 (ModuleCat.{u} k), IsTuraevViroTQFT (fun i => ⟨S i, hS i⟩) T) ∧
        ∀ T T' : BordismB.TQFT 2 (ModuleCat.{u} k),
          IsOrbifoldTheory A T → IsTuraevViroTQFT (fun i => ⟨S i, hS i⟩) T' →
            Nonempty (T ≅ T') :=
  sorry

end DefectTQFT
