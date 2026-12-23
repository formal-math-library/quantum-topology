import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.TensorPowClass
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunNormalised
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunTrivialClass

/-!
# The normalised determinant of a trivial representation

On a curve the determinants of cohomology of the bundles of a trivial representation form the
constant line bundle of the fixed line, so the normalised determinant is trivial.

## Main results

* `ClassicalLanglands.Bun.class_normalisedDet_of_trivial`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
  TensorProduct

namespace ClassicalLanglands.Bun

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {C : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve C.hom] (V : FDComod.{u, u} k H)
  {L : C.left.Modules}

/-- The class of the determinants of a trivial representation is that of the fixed line. -/
theorem repClass_of_trivial (htriv : ∀ v : V, V.coact v = v ⊗ₜ[k] (1 : H))
    (hL : L.IsVectorBundle) :
    repClass C hL V = StackModule.constClass _ (isLocallyFreeOfRank_trivialDet V hL) :=
  repClass_trivial hL V V htriv rfl

/-- The normalised determinant of a trivial representation has the trivial class. -/
theorem class_normalisedDet_of_trivial (htriv : ∀ v : V, V.coact v = v ⊗ₜ[k] (1 : H))
    (hL : L.IsVectorBundle) : (isLineBundle_normalisedDet V hL).class = 1 := by
  rw [class_normalisedDet V hL, repClass_of_trivial V htriv hL, mul_inv_cancel]

/-- A tensor power times the normalised determinant of a trivial representation is trivial exactly
when the class of the power is. -/
theorem nonempty_tensor_normalisedDet_iff (htriv : ∀ v : V, V.coact v = v ⊗ₜ[k] (1 : H))
    (hL : L.IsVectorBundle)
    {M : StackModule (Bun.toBase (C := C)
      (G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))} (hM : M.IsLineBundle) :
    Nonempty (M.tensor (normalisedDet V L) ≅
        StackModule.const _ (Scheme.Modules.structureModule (Spec (CommRingCat.of k)))) ↔
      hM.class = 1 := by
  have hD := isLineBundle_normalisedDet V hL
  have hT := hM.tensor hD
  rw [← hT.class_eq_iff (StackModule.isLineBundle_const _
    (StackModule.isLocallyFreeOfRank_one_structureModule _)),
    StackModule.IsLineBundle.class_eq_mul hT hM hD (Iso.refl _),
    class_normalisedDet_of_trivial V htriv hL, mul_one]
  exact ⟨fun h => h.trans (StackModule.constClass_structureModule _),
    fun h => h.trans (StackModule.constClass_structureModule _).symm⟩

end ClassicalLanglands.Bun

end
