import Canon.Lemmas.Algebra.Homology.TotalisationDerived
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Augmentation
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.Descent

/-!
# The derived tensor product as a triangulated functor

Over a field acting centrally, `K ↦ T ⊗^L K` induces a triangulated functor of derived categories.

## Main results

* `ClassicalLanglands.RelativeBimodule.derivedTensor`, with its triangulated structure.
-/

noncomputable section

open CategoryTheory Limits TopologicalSpace Opposite HomologicalComplex₂

universe w w' u

namespace ClassicalLanglands.RelativeBimodule

variable {X Y : TopCat.{u}} {k : Type u} [Field k] {f : X ⟶ Y}
  {S : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {R : Sheaf (Opens.grothendieckTopology Y) RingCat.{u}} (α : constRing Y k ⟶ R.obj)
  (T : RelativeBimodule f S.obj R.obj)

/-- A functor of complexes preserving quasi-isomorphisms inverts them in the derived category. -/
lemma isInvertedBy_comp_Q {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory.{w} B] (F : CochainComplex A ℤ ⥤ CochainComplex B ℤ)
    (h : ∀ {K L : CochainComplex A ℤ} (φ : K ⟶ L) [QuasiIso φ], QuasiIso (F.map φ)) :
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).IsInvertedBy (F ⋙ DerivedCategory.Q) :=
  fun _ _ φ hφ =>
    have : QuasiIso φ := (HomologicalComplex.mem_quasiIso_iff φ).1 hφ
    have := h φ
    inferInstanceAs (IsIso (DerivedCategory.Q.map (F.map φ)))

instance : (tensorResolution α T).Additive := by
  have : (inducedResolution α).chainComplexFunctor.Additive := inferInstance
  infer_instance

variable [HasDerivedCategory.{w'} (SheafOfModules.{u} R)]
  [HasDerivedCategory.{w} (SheafOfModules.{u} S)]

lemma tensorComplex_inverts :
    (HomologicalComplex.quasiIso (SheafOfModules.{u} R) (ComplexShape.up ℤ)).IsInvertedBy
      (totalisation (tensorResolution α T) ⋙ DerivedCategory.Q) := by
  rw [show totalisation (tensorResolution α T) = tensorComplex α T from rfl]
  refine isInvertedBy_comp_Q (A := SheafOfModules.{u} R) (B := SheafOfModules.{u} S)
    (tensorComplex α T) ?_
  intro K L φ hφ
  exact DerivedTensor.quasiIso_tensorComplex_map (R := R) (S := S) α T φ

/-- The derived tensor product with `T` on derived categories. -/
abbrev derivedTensor :
    DerivedCategory (SheafOfModules.{u} R) ⥤ DerivedCategory (SheafOfModules.{u} S) :=
  derivedTotalisation.{w, w'} (A := SheafOfModules.{u} R) (B := SheafOfModules.{u} S)
    (tensorResolution α T) (tensorComplex_inverts α T)

/-- On complexes, the derived tensor product is `tensorComplex`. -/
abbrev derivedTensorFactors :
    DerivedCategory.Q ⋙ derivedTensor α T ≅ tensorComplex α T ⋙ DerivedCategory.Q :=
  derivedTotalisationFactors.{w, w'} (A := SheafOfModules.{u} R) (B := SheafOfModules.{u} S)
    (tensorResolution α T) (tensorComplex_inverts α T)

end ClassicalLanglands.RelativeBimodule
