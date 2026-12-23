/-
Tests for the associativity and unit relations between monoidal functors of two variables.
-/
import Canon.BraidedDualizability.Product
import Canon.Lemmas.BraidedDualizability.TwistedProjection
import Canon.TensorCat.TC.Product

/-!
# Tests for coherent presentations of products

On Deligne products of finite tensor categories the three relations are those of
`TensorCat.FinTensorCat.Product`.

Each of them fails for monoidal functors that agree with a constraint on objects: when the
functor twists morphisms, so that no family of isomorphisms is natural, and when its tensorator
is a bilinear form that is no coboundary, so that no family respects the tensor products.
-/

namespace BraidedDualizability

open CategoryTheory MonoidalCategory TensorCat

open GradedScalar (twistFst twistSnd twistFstMonoidal twistSndMonoidal)

open Functor.LaxMonoidal

universe w v u

variable {k : Type w} [Field k]

/-- For presentations of Deligne products of finite tensor categories an associated product
is one identified by the associativity constraint of the Deligne product. -/
theorem isAssociatedProduct_iff_isAssociative {C₁ C₂ C₃ E₁₂ E₂₃ W : FinTensorCat.{w, v, u} k}
    (T₁₂ : FinTensorCat.Product C₁ C₂ E₁₂) (T₂₃ : FinTensorCat.Product C₂ C₃ E₂₃)
    (T : FinTensorCat.Product C₁ E₂₃ W) (T' : FinTensorCat.Product E₁₂ C₃ W) :
    IsAssociatedProduct T₁₂.functor T₂₃.functor T.functor T'.functor ↔
      FinTensorCat.Product.IsAssociative T₁₂ T₂₃ T T' :=
  Iff.rfl

/-- For a presentation `C ⊠ Vect = C` of finite tensor categories the right unit relation is
that of the Deligne product. -/
theorem isRightUnitProduct_iff_isRightUnit {C : FinTensorCat.{w, w, w + 1} k}
    (T : FinTensorCat.Product C (FinTensorCat.vect k) C) :
    IsRightUnitProduct T.functor ↔ T.IsRightUnit :=
  Iff.rfl

/-- For a presentation `Vect ⊠ C = C` of finite tensor categories the left unit relation is
that of the Deligne product. -/
theorem isLeftUnitProduct_iff_isLeftUnit {C : FinTensorCat.{w, w, w + 1} k}
    (T : FinTensorCat.Product (FinTensorCat.vect k) C C) :
    IsLeftUnitProduct T.functor ↔ T.IsLeftUnit :=
  Iff.rfl

section Failures

/-- The multiplication of integers modulo two, as a bilinear form. -/
def parityForm : ZMod 2 →+ ZMod 2 →+ ZMod 2 :=
  AddMonoidHom.mul

/-- The projection of pairs is a right and a left unit constraint when nothing is twisted. -/
theorem isUnitProduct_twist_id :
    letI := twistFstMonoidal (AddMonoidHom.id (ZMod 2)) (0 : ZMod 2 →+ ZMod 2 →+ ZMod 2)
    letI := twistSndMonoidal (AddMonoidHom.id (ZMod 2)) (0 : ZMod 2 →+ ZMod 2 →+ ZMod 2)
    IsRightUnitProduct (twistFst (G := ZMod 2) (AddMonoidHom.id (ZMod 2))) ∧
      IsLeftUnitProduct (twistSnd (G := ZMod 2) (AddMonoidHom.id (ZMod 2))) := by
  constructor
  · refine ⟨fun c => Iso.refl _, fun f => CategoryTheory.GradedScalar.Hom.ext ?_,
      fun c c' => CategoryTheory.GradedScalar.Hom.ext ?_, CategoryTheory.GradedScalar.Hom.ext ?_⟩
    · exact add_comm (f.val) 0
    · rfl
    · rfl
  · refine ⟨fun c => Iso.refl _, fun f => CategoryTheory.GradedScalar.Hom.ext ?_,
      fun c c' => CategoryTheory.GradedScalar.Hom.ext ?_, CategoryTheory.GradedScalar.Hom.ext ?_⟩
    · exact add_comm (f.val) 0
    · rfl
    · rfl

/-- Naturality is used: the projection that negates the values is no right unit constraint. -/
theorem not_isRightUnitProduct_neg :
    letI := twistFstMonoidal (-AddMonoidHom.id ℤ) (0 : ℤ →+ ℤ →+ ℤ)
    ¬ IsRightUnitProduct (twistFst (G := ℤ) (-AddMonoidHom.id ℤ)) := by
  rintro ⟨ψ, h, -, -⟩
  have e := congrArg CategoryTheory.GradedScalar.Hom.val
    (h (c := ⟨0⟩) (c' := ⟨0⟩) ⟨(1 : ℤ), rfl⟩)
  change -(1 : ℤ) + (ψ ⟨0⟩).hom.val = (ψ ⟨0⟩).hom.val + 1 at e
  omega

/-- Naturality is used: the projection that negates the values is no left unit constraint. -/
theorem not_isLeftUnitProduct_neg :
    letI := twistSndMonoidal (-AddMonoidHom.id ℤ) (0 : ℤ →+ ℤ →+ ℤ)
    ¬ IsLeftUnitProduct (twistSnd (G := ℤ) (-AddMonoidHom.id ℤ)) := by
  rintro ⟨ψ, h, -, -⟩
  have e := congrArg CategoryTheory.GradedScalar.Hom.val
    (h (c := ⟨0⟩) (c' := ⟨0⟩) ⟨(1 : ℤ), rfl⟩)
  change -(1 : ℤ) + (ψ ⟨0⟩).hom.val = (ψ ⟨0⟩).hom.val + 1 at e
  omega

/-- The tensorator is used: a projection with the parity form as tensorator is no right unit
constraint. -/
theorem not_isRightUnitProduct_parityForm :
    letI := twistFstMonoidal (AddMonoidHom.id (ZMod 2)) parityForm
    ¬ IsRightUnitProduct (twistFst (G := ZMod 2) (AddMonoidHom.id (ZMod 2))) := by
  rintro ⟨ψ, -, h, -⟩
  have h₀ := congrArg CategoryTheory.GradedScalar.Hom.val (h ⟨0⟩ ⟨0⟩)
  have h₁ := congrArg CategoryTheory.GradedScalar.Hom.val (h ⟨1⟩ ⟨1⟩)
  change (0 : ZMod 2) * 0 + (0 + (ψ ⟨0⟩).hom.val) = (ψ ⟨0⟩).hom.val + (ψ ⟨0⟩).hom.val at h₀
  change (1 : ZMod 2) * 1 + (0 + (ψ ⟨0⟩).hom.val) = (ψ ⟨1⟩).hom.val + (ψ ⟨1⟩).hom.val at h₁
  generalize (ψ ⟨0⟩).hom.val = a at h₀ h₁
  generalize (ψ ⟨1⟩).hom.val = b at h₁
  revert a b
  decide

/-- The tensorator is used: a projection with the parity form as tensorator is no left unit
constraint. -/
theorem not_isLeftUnitProduct_parityForm :
    letI := twistSndMonoidal (AddMonoidHom.id (ZMod 2)) parityForm
    ¬ IsLeftUnitProduct (twistSnd (G := ZMod 2) (AddMonoidHom.id (ZMod 2))) := by
  rintro ⟨ψ, -, h, -⟩
  have h₀ := congrArg CategoryTheory.GradedScalar.Hom.val (h ⟨0⟩ ⟨0⟩)
  have h₁ := congrArg CategoryTheory.GradedScalar.Hom.val (h ⟨1⟩ ⟨1⟩)
  change (0 : ZMod 2) * 0 + (0 + (ψ ⟨0⟩).hom.val) = (ψ ⟨0⟩).hom.val + (ψ ⟨0⟩).hom.val at h₀
  change (1 : ZMod 2) * 1 + (0 + (ψ ⟨0⟩).hom.val) = (ψ ⟨1⟩).hom.val + (ψ ⟨1⟩).hom.val at h₁
  generalize (ψ ⟨0⟩).hom.val = a at h₀ h₁
  generalize (ψ ⟨1⟩).hom.val = b at h₁
  revert a b
  decide

/-- Associativity uses naturality: replacing one of two equal bracketings by its negation on
values leaves no associativity constraint, although the objects agree. -/
theorem not_isAssociatedProduct_neg :
    letI := twistFstMonoidal (AddMonoidHom.id ℤ) (0 : ℤ →+ ℤ →+ ℤ)
    letI := twistFstMonoidal (-AddMonoidHom.id ℤ) (0 : ℤ →+ ℤ →+ ℤ)
    ¬ IsAssociatedProduct (twistFst (G := ℤ) (AddMonoidHom.id ℤ))
      (twistFst (G := ℤ) (AddMonoidHom.id ℤ)) (twistFst (G := ℤ) (-AddMonoidHom.id ℤ))
      (twistFst (G := ℤ) (AddMonoidHom.id ℤ)) := by
  rintro ⟨φ, h, -, -⟩
  have e := congrArg CategoryTheory.GradedScalar.Hom.val
    (h (c₁ := ⟨0⟩) (c₁' := ⟨0⟩) (c₂ := ⟨0⟩) (c₂' := ⟨0⟩) (c₃ := ⟨0⟩) (c₃' := ⟨0⟩)
      ⟨(1 : ℤ), rfl⟩ ⟨(0 : ℤ), rfl⟩ ⟨(0 : ℤ), rfl⟩)
  change -(1 : ℤ) + (φ ⟨0⟩ ⟨0⟩ ⟨0⟩).hom.val = (φ ⟨0⟩ ⟨0⟩ ⟨0⟩).hom.val + 1 at e
  omega

/-- Associativity uses the tensorators: giving one of two equal bracketings the parity form as
tensorator leaves no associativity constraint. -/
theorem not_isAssociatedProduct_parityForm :
    letI m₀ := twistFstMonoidal (AddMonoidHom.id (ZMod 2)) (0 : ZMod 2 →+ ZMod 2 →+ ZMod 2)
    letI m₁ := twistFstMonoidal (AddMonoidHom.id (ZMod 2)) parityForm
    ¬ @IsAssociatedProduct _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (twistFst (G := ZMod 2) (AddMonoidHom.id (ZMod 2)))
      (twistFst (G := ZMod 2) (AddMonoidHom.id (ZMod 2)))
      (twistFst (G := ZMod 2) (AddMonoidHom.id (ZMod 2)))
      (twistFst (G := ZMod 2) (AddMonoidHom.id (ZMod 2))) m₀ m₀ m₁ m₀ := by
  rintro ⟨φ, hn, h, -⟩
  have h₀ := congrArg CategoryTheory.GradedScalar.Hom.val (h ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩)
  have h₁ := congrArg CategoryTheory.GradedScalar.Hom.val (h ⟨1⟩ ⟨1⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩ ⟨0⟩)
  change (0 : ZMod 2) * 0 + (0 + (φ ⟨0⟩ ⟨0⟩ ⟨0⟩).hom.val) =
    (φ ⟨0⟩ ⟨0⟩ ⟨0⟩).hom.val + (φ ⟨0⟩ ⟨0⟩ ⟨0⟩).hom.val + ((0 : ZMod 2) + 0) at h₀
  change (1 : ZMod 2) * 1 + (0 + (φ ⟨0⟩ ⟨0⟩ ⟨0⟩).hom.val) =
    (φ ⟨1⟩ ⟨0⟩ ⟨0⟩).hom.val + (φ ⟨1⟩ ⟨0⟩ ⟨0⟩).hom.val + ((0 : ZMod 2) + 0) at h₁
  generalize (φ ⟨0⟩ ⟨0⟩ ⟨0⟩).hom.val = a at h₀ h₁
  generalize (φ ⟨1⟩ ⟨0⟩ ⟨0⟩).hom.val = b at h₁
  revert a b
  decide

end Failures

end BraidedDualizability
