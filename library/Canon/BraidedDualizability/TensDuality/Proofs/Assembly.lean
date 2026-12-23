/-
Every tensor category in the presentable setting has its multiplication opposite as a dual.
-/
import Canon.BraidedDualizability.TensDuality
import Canon.BraidedDualizability.Base.Proofs.ExternalProduct
import Canon.BraidedDualizability.Base.Proofs.TripleProduct
import Canon.BraidedDualizability.TensDuality.Proofs.MopExternalProduct
import Canon.BraidedDualizability.TensDuality.Proofs.Zigzag
import Canon.BraidedDualizability.TensDuality.Proofs.ZigzagMirror

/-!
# The multiplication opposite is a dual

The products, the evaluation, the coevaluation and both zigzags are built for the monoidal
opposite `TensDual.mop C`, where Mathlib's lemmas on opposites apply, and are then carried
over to `C.mulOpposite`, the same category with the same tensor product.
-/

namespace BraidedDualizability.TensDual

open CategoryTheory PrTensor

universe u

variable {k : Type u} [Field k]

/-- Every tensor category in the presentable setting has its multiplication opposite as a
dual. -/
theorem nonempty_tensDuality_mulOpposite (C : TensCat k) :
    Nonempty (TensDuality C C.mulOpposite) := by
  obtain ⟨E, ⟨P⟩⟩ := exists_tensProduct C (mop C)
  obtain ⟨E', ⟨P'⟩⟩ := exists_tensProduct (mop C) C
  obtain ⟨W, ⟨T⟩⟩ := exists_tensProduct C E'
  obtain ⟨T', hT⟩ := exists_isAssociatedProduct P P' T
  obtain ⟨U, hU⟩ := exists_rightUnitProduct C
  obtain ⟨U', hU'⟩ := exists_leftUnitProduct C
  obtain ⟨I, ⟨eI⟩⟩ := exists_externalProduct (BimodCatB.regular C) (coevaluation P') U T
  obtain ⟨J, ⟨eJ⟩⟩ := exists_externalProduct (evaluation P) (BimodCatB.regular C) T' U'
  obtain ⟨W₂, ⟨S⟩⟩ := exists_tensProduct (mop C) E
  obtain ⟨S', hS⟩ := exists_isAssociatedProduct P' P S
  obtain ⟨V, hV⟩ := exists_rightUnitProduct (mop C)
  obtain ⟨V', hV'⟩ := exists_leftUnitProduct (mop C)
  obtain ⟨I₂, ⟨eI₂⟩⟩ := exists_externalProduct (coevaluation P') (BimodCatB.regular (mop C)) V' S'
  obtain ⟨J₂, ⟨eJ₂⟩⟩ := exists_externalProduct (BimodCatB.regular (mop C)) (evaluation P) S V
  obtain ⟨c₂⟩ := nonempty_composite_zigzagMirror hS hV hV' eI₂ eJ₂
  exact ⟨{
    prod := E
    prodPresentation := rightMopProduct P
    prod' := E'
    prodPresentation' := leftMopProduct P'
    ev := evaluation P
    coev := coevaluation P'
    zigzag := ⟨W, T, T', U, U', I, J, BimodCatB.regular C, isAssociatedProduct_mop₂ hT, hU, hU',
      ⟨eI⟩, ⟨eJ⟩, nonempty_composite_zigzag hT hU hU' eI eJ, ⟨Bicategory.Equivalence.id _⟩⟩
    zigzag' := ⟨W₂, leftMopProduct S, rightMopProduct S', targetMopProduct (leftMopProduct V),
      targetMopProduct (rightMopProduct V'), restrictLeft I₂, restrictRight J₂,
      restrictRight (restrictLeft (BimodCatB.regular (mop C))),
      isAssociatedProduct_mop₁₃ hS, isRightUnitProduct_mop hV, isLeftUnitProduct_mop hV',
      nonempty_externalProduct_restrictLeft eI₂, nonempty_externalProduct_restrictRight eJ₂,
      nonempty_composite_restrict c₂, nonempty_equivalence_restrict_regular C⟩ }⟩

end BraidedDualizability.TensDual
