/-
The associativity equivalence of composites of centered bimodule categories.
-/
import Canon.BraidedDualizability.Base.Proofs.CenteredEquivalence
import Canon.Lemmas.BraidedDualizability.Associator
import Canon.Lemmas.BraidedDualizability.Associator.Centered

/-!
# Associators of centered bimodule categories

* `BraidedDualizability.exists_centeredAssociator`: four composites that present
  `(M ⊠ N) ⊠ K` and `M ⊠ (N ⊠ K)` are related by an equivalence of centered
  bimodule categories in the relation `TensorCat.IsAssociator`.
-/

universe u

namespace BraidedDualizability

open CategoryTheory PrTensor

variable {k : Type u} [Field k] {A B : BrTensCat k}

/-- Composition of centered bimodule categories is associative up to an equivalence in the
relation `TensorCat.IsAssociator` to the four presentations. -/
theorem exists_centeredAssociator {C D E F : CentralAlg A B} {M : CenteredBimod C D}
    {N : CenteredBimod D E} {K : CenteredBimod E F} {P : CenteredBimod C E}
    {X : CenteredBimod C F} {Q : CenteredBimod D F} {Y : CenteredBimod C F}
    (cP : CenteredBimod.Composite M N P) (cX : CenteredBimod.Composite P K X)
    (cQ : CenteredBimod.Composite N K Q) (cY : CenteredBimod.Composite M Q Y) :
    ∃ a : Bicategory.Equivalence X Y, TensorCat.IsAssociator cP.toComposite.functor
      cX.toComposite.functor cQ.toComposite.functor cY.toComposite.functor
      a.hom.toHom.toBimoduleFunctor := by
  obtain ⟨a, ha, hassoc, heq⟩ := Associator.exists_isAssociator_isEquivalence
    cP.toComposite.isRelativeDeligneKellyProduct cX.toComposite.isRelativeDeligneKellyProduct
    cQ.toComposite.isRelativeDeligneKellyProduct cY.toComposite.isRelativeDeligneKellyProduct
    cP.toComposite.bimoduleStructure.2 cX.toComposite.bimoduleStructure.2
    cQ.toComposite.bimoduleStructure.2 cY.toComposite.bimoduleStructure.2
    P.toBimodCatB.leftAction_bilinear.1 P.toBimodCatB.rightAction_bilinear.1
    Q.toBimodCatB.leftAction_bilinear.1
    X.toBimodCatB.leftAction_bilinear.1 X.toBimodCatB.rightAction_bilinear.1
    Y.toBimodCatB.leftAction_bilinear.1 Y.toBimodCatB.rightAction_bilinear.1
  let H : X.toBimodCatB ⟶ Y.toBimodCatB :=
    { toBimoduleFunctor := a
      preservesColimits := ha.2.2 }
  let G : X ⟶ Y := ⟨H, Associator.centering_comm_of_isAssociator cP cX cQ cY H hassoc⟩
  have : G.toHom.toBimoduleFunctor.toFunctor.IsEquivalence := heq
  obtain ⟨e, he⟩ := exists_centeredEquivalence_hom_eq G
  exact ⟨e, he ▸ hassoc⟩

end BraidedDualizability
