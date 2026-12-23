/-
The frames of the two zigzags of the duality with the braiding reverse.
-/
import Canon.Lemmas.BraidedDualizability.UnitProduct
import Canon.Lemmas.BraidedDualizability.BopDual.FrameIsos
import Canon.Lemmas.BraidedDualizability.BopDual.Generators
import Canon.Lemmas.BraidedDualizability.BopDual.OuterSlots
import Canon.Lemmas.BraidedDualizability.BopDual.ProductSections

/-!
# The frames of the two zigzags

For products `P = A ⊠ A.bop` and `Q = A.bop ⊠ A`, with the evaluation and the coevaluation
given by the tensor category of `A`, products of central algebras present the two factors of
either zigzag on `A × A`:

* `BraidedDualizability.BrDual.nonempty_zigzagFrame`: the frame over `A` of
  `(ev ⊠ A) ∘ (A ⊠ coev)`;
* `BraidedDualizability.BrDual.nonempty_zigzagFrame'`: the frame over `A.bop` of
  `(A.bop ⊠ ev) ∘ (coev ⊠ A.bop)`, with both factors exchanged.
-/

namespace BraidedDualizability.BrDual

open CategoryTheory MonoidalCategory PrTensor

universe u

attribute [local instance] PrTensor.sectLMonoidal PrTensor.sectRMonoidal regularPairMonoidal
  regularPairsMonoidal PrTensorLemmas.constUnitMonoidalB
  TensorCat.prodFstMonoidal TensorCat.prodSndMonoidal TensorCat.monoidalProdSwap

variable {k : Type u} [Field k]

/-- A dense functor after an equivalence of the generators is dense. -/
theorem isCocontDense_equivalence_comp {X Y : Type*} [Category X] [Category Y]
    {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] {U : Y ⥤ M}
    (hU : TensDual.IsCocontDense k U) (K : X ⥤ Y) [K.IsEquivalence] :
    TensDual.IsCocontDense k (K ⋙ U) := by
  intro L _ _ _ _ F G hF hG
  refine ⟨fun γ γ' h => (hU L F G hF hG).1 ?_, fun τ => ?_⟩
  · exact ((Functor.whiskeringLeft X Y L).obj K).map_injective h
  · obtain ⟨δ, hδ⟩ := ((Functor.whiskeringLeft X Y L).obj K).map_surjective
      (X := U ⋙ F) (Y := U ⋙ G) τ
    obtain ⟨γ, hγ⟩ := (hU L F G hF hG).2 δ
    subst hγ
    exact ⟨γ, hδ⟩

variable {A P Q : BrTensCat k} (π : BrTensCat.Product A A.bop P)
  (ρ : BrTensCat.Product A.bop A Q)

/-- The coevaluation on a pair of monoidal functors is the regular central functor on it. -/
noncomputable def coevaluationPairIso {Z : Type*} [Category Z] [MonoidalCategory Z]
    (a b : Z ⥤ A.carrier) [a.Monoidal] [b.Monoidal] :
    MonoidalNatIso (a.prod' b ⋙ regularPairs A)
      (((a.prod' b ⋙ ρ.functor) : Z ⥤ Q.bop.carrier) ⋙ (coevaluation ρ).right) :=
  (MonoidalNatIso.whiskerLeft (a.prod' b)
      (⟨coevaluationIso ρ, isMonoidal_coevaluationIso ρ⟩ :
        MonoidalNatIso ((productBop ρ).functor ⋙ (coevaluation ρ).right)
          (regularPairs A)).symm).trans
    (MonoidalNatIso.assoc (a.prod' b) (productBop ρ).functor (coevaluation ρ).right).symm

/-- The evaluation on a pair of monoidal functors is the regular central functor on it. -/
noncomputable def evaluationPairIso {Z : Type*} [Category Z] [MonoidalCategory Z]
    (a b : Z ⥤ A.carrier) [a.Monoidal] [b.Monoidal] :
    MonoidalNatIso (a.prod' b ⋙ regularPairs A)
      ((a.prod' b ⋙ π.functor) ⋙ (evaluation π).left) :=
  (MonoidalNatIso.whiskerLeft (a.prod' b)
      (⟨evaluationIso π, isMonoidal_evaluationIso π⟩ :
        MonoidalNatIso (π.functor ⋙ (evaluation π).left) (regularPairs A)).symm).trans
    (MonoidalNatIso.assoc (a.prod' b) π.functor (evaluation π).left).symm

/-- The regular central functor of the braiding reverse on a pair is that of `A` on the
exchanged pair. -/
noncomputable def regularPairSwapIso {Z : Type*} [Category Z] [MonoidalCategory Z]
    (a b : Z ⥤ A.carrier) [a.Monoidal] [b.Monoidal] :
    MonoidalNatIso ((a : Z ⥤ A.bop.carrier).prod' (b : Z ⥤ A.bop.carrier) ⋙ regularPair A.bop)
      (b.prod' a ⋙ regularPair A) :=
  ((MonoidalNatIso.whiskerRight (pairSwapIso b a) (regularPair A)).trans
    ((MonoidalNatIso.assoc (a.prod' b) (CategoryTheory.Prod.swap A.carrier A.carrier)
      (regularPair A)).trans
      (MonoidalNatIso.whiskerLeft (a.prod' b)
        (⟨regularSwapIso A, isMonoidal_regularSwapIso A⟩ : MonoidalNatIso
          (CategoryTheory.Prod.swap A.carrier A.carrier ⋙ regularPair A)
          (regularPair A.bop))))).symm

/-- The frame over `A` of the first zigzag. -/
theorem nonempty_zigzagFrame {W : BrTensCat k} (T : BrTensCat.Product A Q W)
    (T' : BrTensCat.Product P A W) (U : BrTensCat.Product A (BrTensCat.vect k) A)
    (U' : BrTensCat.Product (BrTensCat.vect k) A A) {I : CentralAlg A W} {J : CentralAlg W A}
    (hT : IsAssociatedProduct π.functor ρ.functor T.functor T'.functor)
    (hU : IsRightUnitProduct U.functor) (hU' : IsLeftUnitProduct U'.functor)
    (pI : CentralAlg.Product (CentralAlg.regular A) (coevaluation ρ) U T I)
    (pJ : CentralAlg.Product (evaluation π) (CentralAlg.regular A) T' U' J) :
    Nonempty (ZigzagFrame A W I J) := by
  let x := CategoryTheory.Prod.fst A.carrier (A.carrier × A.carrier)
  let y := CategoryTheory.Prod.snd A.carrier (A.carrier × A.carrier) ⋙
    CategoryTheory.Prod.fst A.carrier A.carrier
  let z := CategoryTheory.Prod.snd A.carrier (A.carrier × A.carrier) ⋙
    CategoryTheory.Prod.snd A.carrier A.carrier
  let middle : A.carrier × (A.carrier × A.carrier) ⥤ W.carrier :=
    x.prod' (y.prod' z ⋙ ρ.functor) ⋙ T.functor
  let first : A.carrier × A.carrier ⥤ I.carrier := pI.toProduct.functor
  let second : A.carrier × A.carrier ⥤ J.carrier := pJ.toProduct.functor
  let _ : first.Monoidal := pI.toProduct.monoidal
  let _ : second.Monoidal := pJ.toProduct.monoidal
  obtain ⟨eT⟩ := associatedIso hT x y z
  obtain ⟨eU⟩ := rightUnitIso hU
  obtain ⟨eU'⟩ := leftUnitIso hU'
  have dense : TensDual.IsCocontDense k middle :=
    (isCocontDense_prod_right ρ.isDeligneKellyProduct T.isDeligneKellyProduct).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  let aI := MonoidalNatIso.whiskerLeft x (regularRightIso A).symm
  let bI := (MonoidalNatIso.whiskerRight (pairEtaIso
      (CategoryTheory.Prod.snd A.carrier (A.carrier × A.carrier))) (regularPair A)).symm.trans
    (coevaluationPairIso ρ y z)
  let p₁ : PairIso first (x ⋙ Center.ofBraided A.bop.carrier)
      (CategoryTheory.Prod.snd _ _ ⋙ regularPair A)
      (middle ⋙ (I.right : W.carrier ⥤ Center I.carrier)) :=
    (PairIso.rightSection pI x (y.prod' z ⋙ ρ.functor) middle (Iso.refl _)
      NatTrans.IsMonoidal.id).congr aI.iso bI.iso (Iso.refl _)
      (by exact aI.isMonoidal) (by exact bI.isMonoidal)
      NatTrans.IsMonoidal.id
  let aJ := evaluationPairIso π x y
  let bJ := (MonoidalNatIso.assoc (CategoryTheory.Prod.snd A.carrier (A.carrier × A.carrier))
      (CategoryTheory.Prod.snd A.carrier A.carrier) (Center.ofBraided A.carrier)).symm.trans
    (MonoidalNatIso.whiskerLeft z (regularLeftIso A).symm)
  let p₂ : PairIso second (x.prod' y ⋙ regularPair A)
      (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _ ⋙
        Center.ofBraided A.carrier)
      (middle ⋙ J.left) :=
    (PairIso.leftSection pJ (x.prod' y ⋙ π.functor) z middle
    eT.symm.iso eT.symm.isMonoidal).congr aJ.iso bJ.iso (Iso.refl _)
      (by exact aJ.isMonoidal) (by exact bJ.isMonoidal)
      NatTrans.IsMonoidal.id
  let aL := (MonoidalNatIso.idComp (Center.ofBraided A.carrier)).symm.trans
    (MonoidalNatIso.whiskerLeft (𝟭 A.carrier) (regularLeftIso A).symm)
  let bL := (constUnitIso (Z := A.carrier) (coevaluation ρ).left).symm
  let cL := MonoidalNatIso.idComp I.left
  let p₃ : PairIso first (Center.ofBraided A.carrier)
      ((Functor.const A.carrier).obj (𝟙_ (Center A.carrier))) I.left :=
    (PairIso.leftSection pI (𝟭 A.carrier) ((Functor.const A.carrier).obj
    (𝟙_ (BrTensCat.vect k).carrier)) (𝟭 A.carrier) eU.iso eU.isMonoidal).congr aL.iso bL.iso
      cL.iso
      (by exact aL.isMonoidal) (by exact bL.isMonoidal)
      (by exact cL.isMonoidal)
  let aR := (constUnitIso (Z := A.carrier) (evaluation π).right).symm
  let bR := (MonoidalNatIso.idComp (Center.ofBraided A.bop.carrier)).symm.trans
    (MonoidalNatIso.whiskerLeft (𝟭 A.carrier) (regularRightIso A).symm)
  let cR := MonoidalNatIso.idComp J.right
  let p₄ : PairIso second ((Functor.const A.carrier).obj (𝟙_ (Center A.carrier)))
      (Center.ofBraided A.bop.carrier) (J.right : A.carrier ⥤ Center J.carrier) :=
    (PairIso.rightSection pJ ((Functor.const A.carrier).obj
    (𝟙_ (BrTensCat.vect k).carrier)) (𝟭 A.carrier) (𝟭 A.carrier) eU'.iso
      eU'.isMonoidal).congr aR.iso bR.iso cR.iso
      (by exact aR.isMonoidal) (by exact bR.isMonoidal)
      (by exact cR.isMonoidal)
  exact ⟨{
    first := first
    first_universal := pI.toProduct.isDeligneKellyProduct
    second := second
    second_universal := pJ.toProduct.isDeligneKellyProduct
    middle := middle
    middle_dense := dense
    middle_outer := isCocontinuousBilinear_outer ρ.isDeligneKellyProduct.isCocontinuousBilinear
      T.isDeligneKellyProduct.isCocontinuousBilinear (𝟙_ A.bop.carrier)
      (NatIso.ofComponents (fun _ => Iso.refl _)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    firstMiddle := p₁
    secondMiddle := p₂
    outerLeft := p₃
    outerRight := p₄ }⟩

/-- The frame over `A.bop` of the second zigzag, with both factors exchanged. -/
theorem nonempty_zigzagFrame' {W : BrTensCat k} (T : BrTensCat.Product A.bop P W)
    (T' : BrTensCat.Product Q A.bop W)
    (U : BrTensCat.Product A.bop (BrTensCat.vect k) A.bop)
    (U' : BrTensCat.Product (BrTensCat.vect k) A.bop A.bop) {I : CentralAlg A.bop W}
    {J : CentralAlg W A.bop}
    (hT : IsAssociatedProduct ρ.functor π.functor T.functor T'.functor)
    (hU : IsRightUnitProduct U.functor) (hU' : IsLeftUnitProduct U'.functor)
    (pI : CentralAlg.Product (coevaluation ρ) (CentralAlg.regular A.bop) U' T' I)
    (pJ : CentralAlg.Product (CentralAlg.regular A.bop) (evaluation π) T U J) :
    Nonempty (ZigzagFrame A.bop W I J) := by
  let x := CategoryTheory.Prod.fst A.bop.carrier (A.bop.carrier × A.bop.carrier)
  let y := CategoryTheory.Prod.snd A.bop.carrier (A.bop.carrier × A.bop.carrier) ⋙
    CategoryTheory.Prod.fst A.bop.carrier A.bop.carrier
  let z := CategoryTheory.Prod.snd A.bop.carrier (A.bop.carrier × A.bop.carrier) ⋙
    CategoryTheory.Prod.snd A.bop.carrier A.bop.carrier
  let middle : A.bop.carrier × (A.bop.carrier × A.bop.carrier) ⥤ W.carrier :=
    (z.prod' y ⋙ ρ.functor).prod' x ⋙ T'.functor
  let first : A.bop.carrier × A.bop.carrier ⥤ I.carrier :=
    CategoryTheory.Prod.swap _ _ ⋙ pI.toProduct.functor
  let second : A.bop.carrier × A.bop.carrier ⥤ J.carrier :=
    CategoryTheory.Prod.swap _ _ ⋙ pJ.toProduct.functor
  let _ : first.Monoidal :=
    (inferInstance : (CategoryTheory.Prod.swap _ _ ⋙ pI.toProduct.functor).Monoidal)
  let _ : second.Monoidal :=
    (inferInstance : (CategoryTheory.Prod.swap _ _ ⋙ pJ.toProduct.functor).Monoidal)
  obtain ⟨eT⟩ := associatedIso hT z y x
  obtain ⟨eU⟩ := rightUnitIso hU
  obtain ⟨eU'⟩ := leftUnitIso hU'
  have dense : TensDual.IsCocontDense k middle :=
    (isCocontDense_equivalence_comp
      (isCocontDense_prod_left ρ.isDeligneKellyProduct T'.isDeligneKellyProduct)
      ((CategoryTheory.Prod.braiding A.bop.carrier (A.bop.carrier × A.bop.carrier)).trans
        ((CategoryTheory.Prod.braiding A.bop.carrier A.bop.carrier).prod
          CategoryTheory.Equivalence.refl)).functor).of_iso
      (NatIso.ofComponents (fun _ => Iso.refl _)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
  let aI := MonoidalNatIso.whiskerLeft x (regularRightIso A.bop).symm
  let bI := (MonoidalNatIso.whiskerRight (pairEtaIso
      (CategoryTheory.Prod.snd A.bop.carrier (A.bop.carrier × A.bop.carrier)))
      (regularPair A.bop)).symm.trans
    ((regularPairSwapIso (A := A) y z).trans (coevaluationPairIso ρ z y))
  let p₁ : PairIso first (x ⋙ Center.ofBraided A.bop.bop.carrier)
      (CategoryTheory.Prod.snd _ _ ⋙ regularPair A.bop)
      (middle ⋙ (I.right : W.carrier ⥤ Center I.carrier)) :=
    ((PairIso.rightSection pI (z.prod' y ⋙ ρ.functor) x middle (Iso.refl _)
      NatTrans.IsMonoidal.id).congr bI.iso aI.iso (Iso.refl _)
      (by exact bI.isMonoidal) (by exact aI.isMonoidal)
      NatTrans.IsMonoidal.id).swap
  let aJ := (regularPairSwapIso (A := A) x y).trans (evaluationPairIso π y x)
  let bJ := (MonoidalNatIso.assoc
      (CategoryTheory.Prod.snd A.bop.carrier (A.bop.carrier × A.bop.carrier))
      (CategoryTheory.Prod.snd A.bop.carrier A.bop.carrier)
      (Center.ofBraided A.bop.carrier)).symm.trans
    (MonoidalNatIso.whiskerLeft z (regularLeftIso A.bop).symm)
  let p₂ : PairIso second (x.prod' y ⋙ regularPair A.bop)
      (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _ ⋙
        Center.ofBraided A.bop.carrier)
      (middle ⋙ J.left) :=
    ((PairIso.leftSection pJ z (y.prod' x ⋙ π.functor) middle
    eT.iso eT.isMonoidal).congr bJ.iso aJ.iso (Iso.refl _)
      (by exact bJ.isMonoidal) (by exact aJ.isMonoidal)
      NatTrans.IsMonoidal.id).swap
  let aL := (MonoidalNatIso.idComp (Center.ofBraided A.bop.carrier)).symm.trans
    (MonoidalNatIso.whiskerLeft (𝟭 A.bop.carrier) (regularLeftIso A.bop).symm)
  let bL := (constUnitIso (Z := A.bop.carrier) (coevaluation ρ).left).symm
  let cL := MonoidalNatIso.idComp I.left
  let p₃ : PairIso first (Center.ofBraided A.bop.carrier)
      ((Functor.const A.bop.carrier).obj (𝟙_ (Center A.bop.carrier))) I.left :=
    ((PairIso.leftSection pI ((Functor.const A.bop.carrier).obj
    (𝟙_ (BrTensCat.vect k).carrier)) (𝟭 A.bop.carrier) (𝟭 A.bop.carrier) eU'.iso
      eU'.isMonoidal).congr bL.iso aL.iso cL.iso
      (by exact bL.isMonoidal) (by exact aL.isMonoidal)
      (by exact cL.isMonoidal)).swap
  let aR := (constUnitIso (Z := A.bop.carrier) (evaluation π).right).symm
  let bR := (MonoidalNatIso.idComp (Center.ofBraided A.bop.bop.carrier)).symm.trans
    (MonoidalNatIso.whiskerLeft (𝟭 A.bop.carrier) (regularRightIso A.bop).symm)
  let cR := MonoidalNatIso.idComp J.right
  let p₄ : PairIso second ((Functor.const A.bop.carrier).obj (𝟙_ (Center A.bop.carrier)))
      (Center.ofBraided A.bop.bop.carrier) (J.right : A.bop.carrier ⥤ Center J.carrier) :=
    ((PairIso.rightSection pJ (𝟭 A.bop.carrier)
    ((Functor.const A.bop.carrier).obj (𝟙_ (BrTensCat.vect k).carrier)) (𝟭 A.bop.carrier) eU.iso
      eU.isMonoidal).congr bR.iso aR.iso cR.iso
      (by exact bR.isMonoidal) (by exact aR.isMonoidal)
      (by exact cR.isMonoidal)).swap
  exact ⟨{
    first := first
    first_universal := isDeligneKellyProduct_flip pI.toProduct.isDeligneKellyProduct
    second := second
    second_universal := isDeligneKellyProduct_flip pJ.toProduct.isDeligneKellyProduct
    middle := middle
    middle_dense := dense
    middle_outer := isCocontinuousBilinear_outer' ρ.isDeligneKellyProduct.isCocontinuousBilinear
      T'.isDeligneKellyProduct.isCocontinuousBilinear (𝟙_ A.bop.carrier)
      (NatIso.ofComponents (fun _ => Iso.refl _)
        fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)
    firstMiddle := p₁
    secondMiddle := p₂
    outerLeft := p₃
    outerRight := p₄ }⟩

end BraidedDualizability.BrDual
