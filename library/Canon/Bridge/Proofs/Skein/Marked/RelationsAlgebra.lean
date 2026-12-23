/-
The relations of the bracket under a correspondence of classes of links.
-/
import Canon.Bridge.Proofs.Skein.Marked.Assembly

/-!
# Relations of the bracket under a correspondence of classes

When a correspondence of classes takes the links of every skein triple of a marked surface to the
tangles of a Kauffman triple, it respects the relation of the bracket at a crossing.

## Main definitions and results

* `Skein.MarkedBridge.CorrespondsTo`.
* `Skein.MarkedBridge.tangleSkein_of_isSkeinTriple`.
-/

noncomputable section

open Set Canon Canon.Skein
open scoped Manifold ContDiff

namespace Skein.MarkedBridge

variable {S : Canon.MarkedSurface} {B : Set S.carrier}
  {o : Manifold.Orientation (𝓡∂ 2) S.carrier} (R : Type*) [CommRing R] (A : Rˣ)
  (e : MarkedLinkClass (𝓡∂ 2) B ≃* (S.linkClasses)ᵐᵒᵖ)

/-- The link `L` goes to the class of the link `α` of the other part of the library. -/
def CorrespondsTo (L : MarkedLink (𝓡∂ 2) B) (α : Canon.Skein.StatedTangle S.punctured) : Prop :=
  S.IsLink α ∧ (e (MarkedLinkClass.mk L)).unop.1 = TangleClass.mk α

variable {e} in
/-- The class in the skein algebra of tangles of a link is that of its tangle. -/
theorem CorrespondsTo.tangleSkein_eq {L : MarkedLink (𝓡∂ 2) B}
    {α : Canon.Skein.StatedTangle S.punctured} (h : CorrespondsTo e L α) :
    tangleSkein R A e (MarkedLinkClass.mk L) =
      RingQuot.mkAlgHom R (S.skeinRelation R A) (S.linkVector R α h.1) := by
  show RingQuot.mkAlgHom R (S.skeinRelation R A)
    (MonoidAlgebra.single (e (MarkedLinkClass.mk L)) 1) = _
  congr 2
  exact MulOpposite.unop_injective (Subtype.ext h.2)

variable {e} in
/-- The class in the skein algebra of links of the tangle of a link is that of the link. -/
theorem CorrespondsTo.lift_linkVector {L : MarkedLink (𝓡∂ 2) B}
    {α : Canon.Skein.StatedTangle S.punctured} (h : CorrespondsTo e L α) :
    MonoidAlgebra.lift R (MarkedSkeinModule o B R A) _ (linkSkein o R A e)
      (S.linkVector R α h.1) = MarkedSkeinModule.mk o R A L := by
  refine ((MonoidAlgebra.lift_single _ _ _).trans (one_smul R _)).trans ?_
  rw [← linkSkein_apply o R A e L]
  exact congrArg _ (MulOpposite.unop_injective (Subtype.ext h.2.symm))

/-- **Crossings**, from links to tangles. -/
theorem tangleSkein_of_isSkeinTriple
    (h : ∀ Lp L0 Li : MarkedLink (𝓡∂ 2) B, MarkedLink.IsSkeinTriple o Lp L0 Li →
      ∃ α αA αB, CorrespondsTo e Lp α ∧ CorrespondsTo e L0 αA ∧ CorrespondsTo e Li αB ∧
        IsStatedKauffmanTriple S.puncturedOrientation α αA αB)
    (Lp L0 Li : MarkedLink (𝓡∂ 2) B) (hT : MarkedLink.IsSkeinTriple o Lp L0 Li) :
    tangleSkein R A e (MarkedLinkClass.mk Lp) =
      (A : R) • tangleSkein R A e (MarkedLinkClass.mk L0) +
        (↑A⁻¹ : R) • tangleSkein R A e (MarkedLinkClass.mk Li) := by
  obtain ⟨α, αA, αB, hp, h0, hi, hK⟩ := h Lp L0 Li hT
  rw [hp.tangleSkein_eq R A, h0.tangleSkein_eq R A, hi.tangleSkein_eq R A]
  refine (RingQuot.mkAlgHom_rel R (s := S.skeinRelation R A)
    (.inl ⟨α, αA, αB, hp.1, h0.1, hi.1, hK, rfl, rfl⟩)).trans ?_
  exact (map_add _ _ _).trans (congrArg₂ _ (map_smul _ _ _) (map_smul _ _ _))

end Skein.MarkedBridge
