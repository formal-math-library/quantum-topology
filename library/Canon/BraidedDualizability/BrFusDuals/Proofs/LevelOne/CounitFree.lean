/-
A counit preceded by a whiskered cell free of rank one on the left.
-/
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.BasePoint.CounitSnd
import Canon.BraidedDualizability.BrFusDuals.Proofs.LevelOne.PairedAdjunction
import Canon.BraidedDualizability.Base.Proofs.Bimodule

/-!
# Counits preceded by free cells

Along the vector spaces, a counit free along one factor of its source and preceded by a
whiskering of a 2-morphism free of rank one on the left at that factor is again free along it.

* `BraidedDualizability.exists_generator_fst`, `exists_generator_snd`: on bimodule categories.
* `BraidedDualizability.LevelOne.freeOutOfFst_whiskerRight_comp`,
  `freeOutOfSnd_whiskerLeft_comp`: on 2-morphisms of labels.
-/

noncomputable section

universe v u w w' u'

open CategoryTheory Bicategory MonoidalCategory HigherCat HigherCat.NUpleSimplicialSpace PrTensor

open scoped MonoidalLeftAction MonoidalRightAction

attribute [local instance] CentralAlg.leftAction CentralAlg.rightAction CenteredBimod.leftAction
  CenteredBimod.rightAction CentralAlg.Composite.monoidal

namespace BraidedDualizability

variable {k : Type u} [Field k]

/-- A left generator is pulled back along an equivalence of bimodule categories. -/
theorem exists_generator_of_hom {A B : TensCat k} {R W : BimodCatB A B} (H : R ⟶ W)
    [H.toBimoduleFunctor.toFunctor.IsEquivalence] (w : W.carrier)
    [((MonoidalLeftAction.curriedAction A.carrier W.carrier).flip.obj w).IsEquivalence] :
    ∃ r : R.carrier,
      ((MonoidalLeftAction.curriedAction A.carrier R.carrier).flip.obj r).IsEquivalence := by
  let L := H.toBimoduleFunctor.toFunctor
  let i : (MonoidalLeftAction.curriedAction A.carrier R.carrier).flip.obj (L.objPreimage w) ⋙ L ≅
      (MonoidalLeftAction.curriedAction A.carrier W.carrier).flip.obj w :=
    actionRightCompIso L _ ≪≫
      (MonoidalLeftAction.curriedAction A.carrier W.carrier).flip.mapIso (L.objObjPreimageIso w)
  have := Functor.isEquivalence_of_iso i.symm
  exact ⟨L.objPreimage w, Functor.isEquivalence_of_comp_right
    ((MonoidalLeftAction.curriedAction A.carrier R.carrier).flip.obj (L.objPreimage w)) L⟩

variable {A₁ A₂ A₃ : BrTensCat k}

/-- The inclusion of the first factor is pairing with the tensor unit. -/
def fstInclusionIso {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃} {E : CentralAlg A₁ A₃}
    (c : CentralAlg.Composite C D E) :
    fstInclusion c ≅ c.balanced.functor.flip.obj (𝟙_ D.carrier) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {x y} f => by
    change ((c.balanced.functor.map f).app _ ≫ (c.balanced.functor.obj y).map (𝟙 _)) ≫ 𝟙 _ =
      𝟙 _ ≫ (c.balanced.functor.map f).app _
    simp

/-- The inclusion of the second factor is pairing with the tensor unit. -/
def sndInclusionIso {C : CentralAlg A₁ A₂} {D : CentralAlg A₂ A₃} {E : CentralAlg A₁ A₃}
    (c : CentralAlg.Composite C D E) :
    sndInclusion c ≅ c.balanced.functor.obj (𝟙_ C.carrier) :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {x y} f => by
    change ((c.balanced.functor.map (𝟙 _)).app x ≫ (c.balanced.functor.obj _).map f) ≫ 𝟙 _ =
      𝟙 _ ≫ (c.balanced.functor.obj _).map f
    simp

variable
  {C₁ D₁ : CentralAlg A₁ (BrTensCat.vect k)} {C₂ D₂ : CentralAlg (BrTensCat.vect k) A₃}
  {CC DD : CentralAlg A₁ A₃} {M : CenteredBimod C₁ D₁} {N : CenteredBimod C₂ D₂}
  {cC : CentralAlg.Composite C₁ C₂ CC} {cD : CentralAlg.Composite D₁ D₂ DD}
  {Q : CenteredBimod CC DD} {F : TensCat k} {V : BimodCatB DD.toTensCat F}
  {R : BimodCatB CC.toTensCat F}

/-- If `V` is free of rank one on the left along the first factor, `M` on the left and `N` on the
right, a composite of `M ⊠ N` and `V` is free of rank one along the first factor. -/
theorem exists_generator_fst (h : CenteredBimod.HComposite M N cC cD Q) (m : M.carrier)
    [((MonoidalLeftAction.curriedAction C₁.carrier M.carrier).flip.obj m).IsEquivalence]
    (n : N.carrier)
    [((MonoidalRightAction.curriedAction D₂.carrier N.carrier).flip.obj n).IsEquivalence]
    (cR : BimodCatB.Composite Q.toBimodCatB V R) (v : V.carrier)
    [(cD.balanced.functor.flip.obj (𝟙_ D₂.carrier) ⋙
      (MonoidalLeftAction.curriedAction DD.carrier V.carrier).flip.obj v).IsEquivalence] :
    ∃ r : R.carrier, (cC.balanced.functor.flip.obj (𝟙_ C₂.carrier) ⋙
      (MonoidalLeftAction.curriedAction CC.carrier R.carrier).flip.obj r).IsEquivalence := by
  let V' := TensBridge.restrictLeft (fstInclusion cD) (isCocontinuousLinear_fstInclusion cD) V
  obtain ⟨W, ⟨cW⟩⟩ := exists_bimodComposite M.toBimodCatB V'
  obtain ⟨H, hH⟩ := exists_hom_composite_restrict h n cR cW
  have hV : ((MonoidalLeftAction.curriedAction D₁.carrier V'.carrier).flip.obj v).IsEquivalence :=
    Functor.isEquivalence_of_iso (F := cD.balanced.functor.flip.obj (𝟙_ D₂.carrier) ⋙
      (MonoidalLeftAction.curriedAction DD.carrier V.carrier).flip.obj v)
      (Functor.isoWhiskerRight (fstInclusionIso cD).symm _ ≪≫ Iso.refl _)
  have := @composite_left_generator_of_generator _ _ _ _ _ M.toBimodCatB V' W cW m ‹_› v hV
  obtain ⟨r, hr⟩ := exists_generator_of_hom H ((cW.functor.functor.obj m).obj v)
  exact ⟨r, @Functor.isEquivalence_of_iso _ _ _ _ _ _
    (Iso.refl _ ≪≫ Functor.isoWhiskerRight (fstInclusionIso cC) _) hr⟩

/-- If `V` is free of rank one on the left along the second factor, `N` on the left and `M` on the
right, a composite of `M ⊠ N` and `V` is free of rank one along the second factor. -/
theorem exists_generator_snd (h : CenteredBimod.HComposite M N cC cD Q) (m : M.carrier)
    [((MonoidalRightAction.curriedAction D₁.carrier M.carrier).flip.obj m).IsEquivalence]
    (n : N.carrier)
    [((MonoidalLeftAction.curriedAction C₂.carrier N.carrier).flip.obj n).IsEquivalence]
    (cR : BimodCatB.Composite Q.toBimodCatB V R) (v : V.carrier)
    [(cD.balanced.functor.obj (𝟙_ D₁.carrier) ⋙
      (MonoidalLeftAction.curriedAction DD.carrier V.carrier).flip.obj v).IsEquivalence] :
    ∃ r : R.carrier, (cC.balanced.functor.obj (𝟙_ C₁.carrier) ⋙
      (MonoidalLeftAction.curriedAction CC.carrier R.carrier).flip.obj r).IsEquivalence := by
  let V' := TensBridge.restrictLeft (sndInclusion cD) (isCocontinuousLinear_sndInclusion cD) V
  obtain ⟨W, ⟨cW⟩⟩ := exists_bimodComposite N.toBimodCatB V'
  obtain ⟨H, hH⟩ := exists_hom_composite_restrict_snd h m cR cW
  have hV : ((MonoidalLeftAction.curriedAction D₂.carrier V'.carrier).flip.obj v).IsEquivalence :=
    Functor.isEquivalence_of_iso (F := cD.balanced.functor.obj (𝟙_ D₁.carrier) ⋙
      (MonoidalLeftAction.curriedAction DD.carrier V.carrier).flip.obj v)
      (Functor.isoWhiskerRight (sndInclusionIso cD).symm _ ≪≫ Iso.refl _)
  have := @composite_left_generator_of_generator _ _ _ _ _ N.toBimodCatB V' W cW n ‹_› v hV
  obtain ⟨r, hr⟩ := exists_generator_of_hom H ((cW.functor.functor.obj n).obj v)
  exact ⟨r, @Functor.isEquivalence_of_iso _ _ _ _ _ _
    (Iso.refl _ ≪≫ Functor.isoWhiskerRight (sndInclusionIso cC) _) hr⟩

namespace LevelOne

open Reading

variable {S : SubBrTens k} {A : SegalGamma ⥤ NUpleSimplicialSpace.{v} 4}
  {P : BrTensPresentation S A} {B : Type u'} [Bicategory.{w, w'} B]
  {C₀ : Comparison P.complete B} {i j : (oneLabels P).Bicat C₀}

/-- A counit free along the first factor, preceded by a whiskered cell with a left generator. -/
theorem freeOutOfFst_whiskerRight_comp {g g' : j ⟶ vectObj P C₀} {p : vectObj P C₀ ⟶ i}
    {r : j ⟶ i} {ε : g' ≫ p ⟶ r} (hε : FreeOutOfFst ε) {d : g ⟶ g'}
    (hd : HasLeftGenerator P d) : FreeOutOfFst (d ▷ p ≫ ε) := by
  obtain ⟨E, v, rfl, hv⟩ := hε
  obtain ⟨M, rfl, m, hm⟩ := hd
  obtain ⟨Q, ⟨c⟩, e⟩ := exists_whiskerRight P C₀ M p
  obtain ⟨z, hz⟩ := @exists_generator_fst _ _ _ _ _ _ _ _ _ _ M.1 (regularTwo P C₀ p).1
    (labelComposite g p) (labelComposite g' p) Q.1 _ _ _ c m hm
    (𝟙_ ((oneLabels P).label C₀ p).1.carrier)
    (isFreeOfType_regular ((oneLabels P).label C₀ p).1.toTensCat).generator
    (twoComposite Q E).2.toComposite v hv
  exact ⟨_, z, (e ▸ twoMor_comp P (twoComposite Q E).2).symm, hz⟩

/-- A counit free along the second factor, preceded by a whiskered cell with a left generator. -/
theorem freeOutOfSnd_whiskerLeft_comp {p : i ⟶ vectObj P C₀} {f f' : vectObj P C₀ ⟶ j}
    {r : i ⟶ j} {ε : p ≫ f' ⟶ r} (hε : FreeOutOfSnd ε) {w : f ⟶ f'}
    (hw : HasLeftGenerator P w) : FreeOutOfSnd (p ◁ w ≫ ε) := by
  obtain ⟨E, v, rfl, hv⟩ := hε
  obtain ⟨N, rfl, n, hn⟩ := hw
  obtain ⟨Q, ⟨c⟩, e⟩ := exists_whiskerLeft P C₀ p N
  obtain ⟨z, hz⟩ := @exists_generator_snd _ _ _ _ _ _ _ _ _ _ (regularTwo P C₀ p).1 N.1
    (labelComposite p f) (labelComposite p f') Q.1 _ _ _ c
    (𝟙_ ((oneLabels P).label C₀ p).1.carrier)
    (isFreeOfType_regular ((oneLabels P).label C₀ p).1.toTensCat).generator n hn
    (twoComposite Q E).2.toComposite v hv
  exact ⟨_, z, (e ▸ twoMor_comp P (twoComposite Q E).2).symm, hz⟩

end LevelOne

end BraidedDualizability

end
