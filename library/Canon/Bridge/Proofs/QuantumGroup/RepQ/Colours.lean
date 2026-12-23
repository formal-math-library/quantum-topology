/-
Colours for counting in the ribbon category `Rep_q^fd(G)` over `ℤ[T, T⁻¹]`.
-/
import Canon.Bridge.Proofs.QuantumGroup.RepQ.Braided
import Canon.Bridge.Proofs.Skein.ColoursTransfer
import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Lemmas.TensorCat.Equivalence.Ribbon
import Canon.Other.Proofs.Lemmas.Skein.GFiniteness.RepresentationColours
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.StandardExistence
import Canon.QuantumGroup.LusztigRepRibbon

/-!
# Colours for counting in `Rep_q^fd(G)`

`Rep_q^fd(G)` over `ℤ[T, T⁻¹]` is equivalent, semilinearly along the automorphism of the scalars
that makes the denominator positive, to the category of integral representations of the root
datum of `G` with its standard braiding.  The colours for counting of the latter come back along
this equivalence.

## Main statement

* `QuantumGroup.RibbonDatum.nonempty_skeinColours_laurentRibbon`
-/

open CategoryTheory MonoidalCategory
open scoped LaurentPolynomial

noncomputable section

namespace QuantumGroup

namespace RibbonDatum

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℤ[T;T⁻¹]ˣ}
  (D : RibbonDatum G ℤ[T;T⁻¹] q)

/-- A ribbon category on `Rep_q^fd(G)` whose braiding has the values of `q^B` on highest weight
vectors has colours for counting when `B` has no kernel. -/
theorem nonempty_skeinColours (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hB : ∀ x : Λ, (∀ y : Λ, D.form x y = 0) → x = 0)
    [BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q)] (hR : FreeLusztigRep.IsRMatrixBraiding D)
    (θ : 𝟭 (FreeLusztigRep G ℤ[T;T⁻¹] q) ≅ 𝟭 _) (hθ : TensorCat.IsRibbon θ) :
    letI := TensorCat.toOtherRibbonCategory θ hθ
    Nonempty (Canon.Skein.SkeinColours (FreeLusztigRep G ℤ[T;T⁻¹] q) ℤ[T;T⁻¹]) := by
  let σ : ℤ[T;T⁻¹] →+* ℤ[T;T⁻¹] := D.scalarFlip.toRingHom
  have : RingHomInvPair σ σ :=
    ⟨RingHom.ext D.scalarFlip_scalarFlip, RingHom.ext D.scalarFlip_scalarFlip⟩
  let eI : Fin (Fintype.card I) ≃ I := (Fintype.equivFin I).symm
  let eX : (Fin (Module.finrank ℤ Λ) → ℤ) ≃+ Λ :=
    (Module.finBasis ℤ Λ).equivFun.symm.toAddEquiv
  have hd : 0 < D.otherDenom := Int.natAbs_pos.2 D.denom_ne_zero
  have hq : Units.map (σ : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) q = Canon.rootVariable ^ D.otherDenom :=
    D.map_scalarFlip_q hD
  let Φ := FreeLusztigRep.toRepQFd (G := G) hq eI eX
  have hred := G.isReductive_otherRootDatum eI eX
  have hform := D.isBraidingForm_otherForm eI eX
  obtain ⟨_, hW, -⟩ := Canon.RepQFd.exists_braided_isStandardBraiding hred hform
  have hb : ∀ x y, Units.map (σ : ℤ[T;T⁻¹] →* ℤ[T;T⁻¹]) (D.bicharacter (eX x) (eX y)) =
      Canon.rootVariable ^ D.otherForm eX x y := fun x y =>
    D.map_scalarFlip_qRoot_zpow hD _
  let : Φ.Braided := FreeLusztigRep.toRepQFd.braided hq hd eI eX hb hR hW
  have : Φ.IsEquivalence := FreeLusztigRep.toRepQFd.isEquivalence hq hd eI eX
  obtain ⟨θ', hθ'⟩ := TensorCat.exists_preservesTwist_of_isEquivalence Φ θ
  let := TensorCat.toOtherRibbonCategory θ hθ
  let := TensorCat.toOtherRibbonCategory θ' (TensorCat.IsRibbon.map_of_essSurj Φ hθ' hθ)
  obtain ⟨C⟩ := Canon.Skein.nonempty_skeinColours_repQFd hred hform (D.otherForm_injective eX hB) hW
  exact Canon.Skein.SkeinColours.nonempty_of_equivalence Φ D.scalarFlip
    (fun c f => FreeLusztigRep.toRepQFd_map_smul hq eI eX c f) hθ' C

/-- The ribbon category `Rep_q^fd(G)` over `ℤ[T, T⁻¹]` has colours for counting when the form
has no kernel. -/
theorem nonempty_skeinColours_laurentRibbon (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1)
    (hB : ∀ x : Λ, (∀ y : Λ, D.form x y = 0) → x = 0) :
    letI := TensorCat.toOtherRibbonCategory (D.laurentRibbon hD).twist
      (D.laurentRibbon hD).isRibbon
    Nonempty (Canon.Skein.SkeinColours (D.laurentRibbon hD).Obj ℤ[T;T⁻¹]) :=
  letI : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q) := (D.laurentRibbon hD).braided
  D.nonempty_skeinColours hD hB
    (D.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent hD).exists.choose_spec.1
    (D.laurentRibbon hD).twist (D.laurentRibbon hD).isRibbon

end RibbonDatum

end QuantumGroup

end
