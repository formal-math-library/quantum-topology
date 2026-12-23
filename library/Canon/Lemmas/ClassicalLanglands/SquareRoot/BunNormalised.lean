import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunRepFamily
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunTrivial
import Canon.Lemmas.ClassicalLanglands.SquareRoot.StackConstFamily

/-!
# Normalised determinant bundles as classes

The normalised determinant bundle of a representation is a line bundle, with class that of
`P ↦ D(V_P ⊗ L)` divided by the constant class of `D(V ⊗ L)`. Inverse images of classes along
composites agree, and equal classes of inverse images give isomorphisms.

## Main results

* `ClassicalLanglands.Bun.isLineBundle_normalisedDet`.
* `ClassicalLanglands.Bun.class_normalisedDet`.
* `AlgebraicGeometry.StackModule.nonempty_pullback_of_class_eq`.
-/

noncomputable section

universe u v v' v'' w w' w''

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry

namespace AlgebraicGeometry.StackModule

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B}
  {Y' : Type w'} [Category.{v'} Y'] {Z : Type w''} [Category.{v''} Z]

/-- Inverse images of classes along a composite. -/
theorem IsoClass.pullback_pullback (Φ : Y' ⥤ Y) (Ψ : Z ⥤ Y') (c : IsoClass π) :
    IsoClass.pullback (π := Φ ⋙ π) Ψ (IsoClass.pullback Φ c) =
      IsoClass.pullback (π := π) (Ψ ⋙ Φ) c := by
  rcases c with ⟨L⟩
  exact mk_eq_mk_iff.2 ⟨isoOfSquare (fun _ => Iso.refl _)
    fun _ => Scheme.Modules.isPullbackSquare_id _ _⟩

/-- An equality of classes of an inverse image along a composite gives an isomorphism. -/
theorem nonempty_pullback_of_class_eq {L : StackModule π} (hL : L.IsLineBundle) (Ψ : Z ⥤ Y')
    (Φ : Y' ⥤ Y) {M : StackModule (Ψ ⋙ Φ ⋙ π)} (hM : M.IsLineBundle)
    (h : Units.map (IsoClass.pullback (π := Φ ⋙ π) Ψ)
      (Units.map (IsoClass.pullback (π := π) Φ) hL.class) = hM.class) :
    Nonempty (L.pullback (Ψ ⋙ Φ) ≅ M) :=
  mk_eq_mk_iff.1 ((IsoClass.pullback_pullback Φ Ψ _).symm.trans (Units.ext_iff.1 h))

end AlgebraicGeometry.StackModule

namespace ClassicalLanglands.Bun

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom] (V : FDComod.{u, u} k H)
  {L : C.left.Modules} (hL : L.IsVectorBundle)

include hL in
/-- The fixed line `D(V ⊗ L)` is a line bundle on the point. -/
theorem isLocallyFreeOfRank_trivialDet :
    Scheme.Modules.IsLocallyFreeOfRank 1 (trivialDet C V L) :=
  (DetCohomology.detBaseChangeData C.hom).isLocallyFree
    ((Scheme.Modules.isVectorBundle_freeModule _ _).tensorObj (hL.pullback _))

include hL in
/-- The normalised determinant bundle is a line bundle. -/
theorem isLineBundle_normalisedDet : (normalisedDet V L).IsLineBundle := by
  rw [(isPerfectTwist_curve hL).normalisedDet_eq, detCohomologyModule_eq V hL]
  exact ((repFamily V hL).isLineBundle_detModule _).tensor
    (StackModule.isLineBundle_const _
      (Scheme.Modules.isLocallyFreeOfRank_one_dual (isLocallyFreeOfRank_trivialDet V hL)))

/-- The class of the normalised determinant bundle. -/
theorem class_normalisedDet :
    (isLineBundle_normalisedDet V hL).class =
      repClass C hL V * (StackModule.constClass _ (isLocallyFreeOfRank_trivialDet V hL))⁻¹ := by
  refine Eq.trans ?_ (StackModule.class_tensor_const_dual
    ((repFamily V hL).isLineBundle_detModule _) (isLocallyFreeOfRank_trivialDet V hL))
  congr 1
  rw [(isPerfectTwist_curve hL).normalisedDet_eq, detCohomologyModule_eq V hL]

end ClassicalLanglands.Bun

end
