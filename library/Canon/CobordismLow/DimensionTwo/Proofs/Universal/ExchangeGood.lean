import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualityTransport
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.ExchangeUnit

/-!
# Elbows which are evaluations are good

In the data of the exchange, when the elbows are evaluations and the strand of the first object is
invertible, an elbow of the first pair and one of the last pair whose composites with some
1-morphisms bend to those of the two elbows are evaluations too: they differ from them by
endomorphisms of the middle object which have an inverse beside another object, hence alone.  So
all the bendings are equivalences.

## Main results

* `CobordismLow.DimensionTwo.DualPart.TripleObj.Bracketing.reverse`
* `CobordismLow.DimensionTwo.DualPart.TensorObj.isInvertible_of_tensor`: invertibility alone from
  invertibility beside the other object of an evaluation.
* `CobordismLow.DimensionTwo.DualPart.ExchangeData.isGood_of_isEvaluation`,
  `ExchangeData.isGood_of_bent_iso`
-/

universe u

open CategoryTheory HigherCat
open scoped Bicategory

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {x y z P Q T e o a : LabelBicat hC oneLabel}

/-- Three objects in the opposite order. -/
def TripleObj.reverse (d : TripleObj hC x y z) : TripleObj hC z y x where
  triple := (labelMap hC (SegalGamma.ofFun ![3, 2, 1] : threeLabel ⟶ threeLabel)).obj d.triple
  head_eq := (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) _).symm.trans d.last_eq
  mid_eq := (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) _).symm.trans d.mid_eq
  last_eq := (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) _).symm.trans d.head_eq

/-- The bracketings in the opposite order. -/
theorem TripleObj.Bracketing.reverse {d : TripleObj hC x y z} {l : TensorObj hC x y P}
    {ol : TensorObj hC P z T} {r : TensorObj hC y z Q} {or' : TensorObj hC x Q T}
    (h : TripleObj.Bracketing d l ol r or') :
    TripleObj.Bracketing d.reverse r.swap or'.swap l.swap ol.swap := by
  have key : ∀ {f : threeLabel ⟶ twoLabel} {g : threeLabel ⟶ twoLabel},
      SegalGamma.ofFun ![3, 2, 1] ≫ f = g ≫ TensorObj.swapLabel → ∀ {v : LabelBicat hC twoLabel},
      (labelMap hC g).obj d.triple = v →
      (labelMap hC f).obj d.reverse.triple = (labelMap hC TensorObj.swapLabel).obj v :=
    fun e _ hv => (labelMap_obj_comp hC e _).symm.trans
      ((labelMap_obj_comp hC rfl _).trans (congrArg _ hv))
  exact ⟨key (SegalGamma.hom_ext (by decide +revert)) h.right,
    key (SegalGamma.hom_ext (by decide +revert)) h.outerRight,
    key (SegalGamma.hom_ext (by decide +revert)) h.left,
    key (SegalGamma.hom_ext (by decide +revert)) h.outerLeft⟩

/-- An endomorphism with an inverse beside the other object of a pairing which bends by an
equivalence is invertible. -/
theorem TensorObj.isInvertible_of_tensor {w : TensorObj hC y x P} {ev : P ⟶ a}
    [(TensorObj.bendBefore w w ev).IsEquivalence] {θ : y ⟶ y}
    (h : IsInvertible ((TensorObj.tensor w w).obj (θ, 𝟙 x))) : IsInvertible θ := by
  obtain ⟨ψ, ⟨s⟩, ⟨t⟩⟩ := h
  let B := TensorObj.bendBefore w w ev
  let T : (y ⟶ y) → (P ⟶ P) := fun f => (TensorObj.tensor w w).obj (f, 𝟙 x)
  let comp : ∀ f f' : y ⟶ y, T (f ≫ f') ≅ T f ≫ T f' := fun f f' =>
    TensorObj.tensorConstCongr (Iso.refl _) (Bicategory.leftUnitor _).symm ≪≫
      (TensorObj.interchangeApp w w w f (𝟙 x) f' (𝟙 x)).symm
  let unit : B.obj (𝟙 y) ≅ ev :=
    Bicategory.whiskerRightIso (TensorObj.idIso w) ev ≪≫ Bicategory.leftUnitor ev
  obtain ⟨θ', ⟨i⟩⟩ := (inferInstance : B.EssSurj).mem_essImage (ψ ≫ ev)
  have h₁ : B.obj (θ ≫ θ') ≅ B.obj (𝟙 y) :=
    Bicategory.whiskerRightIso (comp θ θ') ev ≪≫ Bicategory.associator _ _ _ ≪≫
      Bicategory.whiskerLeftIso _ i ≪≫ (Bicategory.associator _ _ _).symm ≪≫
      Bicategory.whiskerRightIso s.symm ev ≪≫ Bicategory.leftUnitor ev ≪≫ unit.symm
  let r : 𝟙 y ≅ θ ≫ θ' := ((Functor.FullyFaithful.ofFullyFaithful B).preimageIso h₁).symm
  have hψ : T θ' ≅ ψ :=
    (Bicategory.leftUnitor _).symm ≪≫ Bicategory.whiskerRightIso t.symm _ ≪≫
      Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso ψ ((comp θ θ').symm ≪≫
        TensorObj.tensorConstCongr r.symm (Iso.refl _) ≪≫ TensorObj.idIso w) ≪≫
      Bicategory.rightUnitor ψ
  have h₂ : B.obj (θ' ≫ θ) ≅ B.obj (𝟙 y) :=
    Bicategory.whiskerRightIso (comp θ' θ ≪≫ Bicategory.whiskerRightIso hψ _ ≪≫ t) ev ≪≫
      Bicategory.leftUnitor ev ≪≫ unit.symm
  exact ⟨θ', ⟨r⟩, ⟨(Functor.FullyFaithful.ofFullyFaithful B).preimageIso h₂⟩⟩

/-- Endomorphisms of the two objects of a pair commute. -/
def TensorObj.tensorComm (w : TensorObj hC x y P) (μ : x ⟶ x) (θ : y ⟶ y) :
    (TensorObj.tensor w w).obj (μ, 𝟙 y) ≫ (TensorObj.tensor w w).obj (𝟙 x, θ) ≅
      (TensorObj.tensor w w).obj (𝟙 x, θ) ≫ (TensorObj.tensor w w).obj (μ, 𝟙 y) :=
  TensorObj.interchangeApp w w w _ _ _ _ ≪≫
    TensorObj.tensorConstCongr (Bicategory.rightUnitor μ ≪≫ (Bicategory.leftUnitor μ).symm)
      (Bicategory.leftUnitor θ ≪≫ (Bicategory.rightUnitor θ).symm) ≪≫
    (TensorObj.interchangeApp w w w _ _ _ _).symm

namespace ExchangeData

variable {D : ExchangeData x y z P Q T e o}

/-- Bending by an evaluation of the first pair is an equivalence on the endomorphisms of the
last. -/
theorem isEquivalence_bendRightPair (hp : IsEvaluation D.left.swap D.leftElbow) :
    D.bendRightPair.IsEquivalence :=
  have := hp.isEquivalence_bendBefore D.outerRight.swap D.outerRight.swap
    (pbo := D.unitEnd.swap) D.bracketing.reverse D.isInvertible_thirdStrand
    (k := (TensorObj.tensor D.outerLeft D.unitEnd).obj (D.leftElbow, D.thirdStrand))
    ((TensorObj.swapIso D.outerLeft D.unitEnd).app (D.leftElbow, D.thirdStrand))
  Functor.isEquivalence_of_iso
    (F := TensorObj.bendBefore D.outerRight.swap D.outerRight.swap
      ((TensorObj.tensor D.outerLeft D.unitEnd).obj (D.leftElbow, D.thirdStrand)))
    (Bicategory.composeCongr (TensorObj.tensorSwap D.outerRight D.outerRight
      ((Functor.const _).obj (𝟙 x)) (𝟭 _)).symm (Iso.refl _))

/-- **Evaluations are good elbows.** -/
theorem isGood_of_isEvaluation (hx : IsInvertible D.firstStrand) {f' : P ⟶ e} {g : Q ⟶ a}
    (hp : IsEvaluation D.left.swap D.leftElbow) (hf : IsEvaluation D.left.swap f')
    (hq : IsEvaluation D.right D.rightElbow) (hg : IsEvaluation D.right.swap g) :
    D.IsGood f' g where
  rightPair := isEquivalence_bendRightPair hp
  leftPair := hq.isEquivalence_bendBefore _ _ D.bracketing hx (Iso.refl _)
  line := hq.isEquivalence_bendBefore _ _ D.bracketing hx (Iso.refl _)
  elbow := hp.isEquivalence_bendBefore_self
  other := hf.isEquivalence_bendBefore_self
  counit := hg.isEquivalence_bendBefore_self

/-- An elbow of the first pair which with some 1-morphism bends to the first elbow is an
evaluation. -/
theorem isEvaluation_of_bentLeft (hp : IsEvaluation D.left.swap D.leftElbow)
    (hq : IsEvaluation D.right D.rightElbow) {f' : P ⟶ e} {g' : e ⟶ P}
    (j : D.bendLeftPair.obj (f' ≫ g') ≅ D.bendRightPair.obj (𝟙 Q)) :
    IsEvaluation D.left.swap f' := by
  have := hq.isEquivalence_bendBefore_self
  have hl := hp.isEquivalence_bendBefore_self
  have hR := isEquivalence_bendRightPair hp
  obtain ⟨θ, ⟨iw⟩⟩ := hl.essSurj.mem_essImage f'
  have iθ : (TensorObj.tensor D.left D.left).obj (𝟙 x, θ) ≫ D.leftElbow ≅ f' :=
    Bicategory.whiskerRightIso ((TensorObj.swapIso D.left D.left).app (𝟙 x, θ)) _ ≪≫ iw
  obtain ⟨e', ⟨s⟩, ⟨t⟩⟩ := D.isInvertible_thirdStrand
  let m : z ⟶ z := D.line.obj g' ≫ e'
  let one : (TensorObj.tensor D.right D.right).obj (θ, m) ≅ 𝟙 Q :=
    (Functor.FullyFaithful.ofFullyFaithful D.bendRightPair).preimageIso
      ((D.familyRightIso iθ t ≪≫ (D.familyLeftIso f').symm).app g' ≪≫ j)
  have hθ : IsInvertible θ :=
    TensorObj.isInvertible_of_tensor (w := D.right) (ev := D.rightElbow)
      ⟨(TensorObj.tensor D.right D.right).obj (𝟙 y, m),
      ⟨one.symm ≪≫ TensorObj.tensorConstCongr (Bicategory.rightUnitor θ).symm
          (Bicategory.leftUnitor m).symm ≪≫
        (TensorObj.interchangeApp D.right D.right D.right θ (𝟙 z) (𝟙 y) m).symm⟩,
      ⟨TensorObj.interchangeApp D.right D.right D.right (𝟙 y) m θ (𝟙 z) ≪≫
        TensorObj.tensorConstCongr (Bicategory.leftUnitor θ) (Bicategory.rightUnitor m) ≪≫ one⟩⟩
  obtain ⟨θ', ⟨u⟩, ⟨v⟩⟩ := hθ
  refine hp.of_iso D.left.swap (ev₁ := f') (fy := θ') (fx := 𝟙 x) (j := 𝟙 e)
    ⟨θ, ⟨v.symm⟩, ⟨u.symm⟩⟩ (isInvertible_id _) (isInvertible_id _) ?_
  exact (Bicategory.leftUnitor _).symm ≪≫
    Bicategory.whiskerRightIso ((TensorObj.idIso D.left.swap).symm ≪≫
      TensorObj.tensorConstCongr v.symm (Bicategory.leftUnitor _).symm ≪≫
      (TensorObj.interchangeApp D.left.swap D.left.swap D.left.swap θ' (𝟙 x) θ (𝟙 x)).symm) _ ≪≫
    Bicategory.associator _ _ _ ≪≫
    Bicategory.whiskerLeftIso _ (iw ≪≫ (Bicategory.rightUnitor f').symm)

/-- Bent by the second elbow, an endomorphism of the first object which the first strand carries to
one of the common end is that endomorphism after the elbow. -/
def bendLeftPairFirst
    (endIso : TensorObj.tensorAt D.endUnit D.endUnit (𝟭 (o ⟶ o))
      ((Functor.const _).obj (𝟙 e)) ≅ 𝟭 _)
    {μ : x ⟶ x} {m : o ⟶ o} (μe : μ ≫ D.firstStrand ≅ D.firstStrand ≫ m) :
    D.bendLeftPair.obj ((TensorObj.tensor D.left D.left).obj (μ, 𝟙 y)) ≅ D.rightSide ≫ m :=
  Bicategory.whiskerRightIso ((TripleObj.assocIso D.bracketing D.bracketing).app
      (μ, (𝟙 y, 𝟙 z)) ≪≫
    TensorObj.tensorConstCongr (Iso.refl μ) (TensorObj.idIso D.right)) _ ≪≫
  TensorObj.interchangeApp D.outerRight D.outerRight D.endUnit _ _ _ _ ≪≫
  TensorObj.tensorConstCongr μe (Bicategory.leftUnitor _ ≪≫
    (Bicategory.rightUnitor _).symm) ≪≫
  (TensorObj.interchangeApp D.outerRight D.endUnit D.endUnit _ _ _ _).symm ≪≫
  Bicategory.whiskerLeftIso _ (endIso.app m)

/-- An elbow of the last pair which with some 1-morphism bends to the second elbow is an
evaluation in the opposite order. -/
theorem isEvaluation_of_bentRight (hx : IsInvertible D.firstStrand)
    (endIso : TensorObj.tensorAt D.endUnit D.endUnit (𝟭 (o ⟶ o))
      ((Functor.const _).obj (𝟙 e)) ≅ 𝟭 _)
    (hp : IsEvaluation D.left.swap D.leftElbow) (hq : IsEvaluation D.right D.rightElbow)
    (hqs : IsEvaluation D.right.swap D.rightElbow) {f : a ⟶ Q} {g : Q ⟶ a} {ja : a ⟶ e}
    (hja : IsInvertible ja) (i : D.bendLeftPair.obj (𝟙 P) ≅ D.bendRightPair.obj (g ≫ f)) :
    IsEvaluation D.right.swap g := by
  have hr := hq.isEquivalence_bendBefore_self
  have hpS := hp.isEquivalence_bendBefore_self
  have hL : D.bendLeftPair.IsEquivalence :=
    hq.isEquivalence_bendBefore _ _ D.bracketing hx (Iso.refl _)
  obtain ⟨a', ⟨sa⟩, ⟨ta⟩⟩ := hx
  obtain ⟨ja', ⟨sj⟩, ⟨tj⟩⟩ := hja
  obtain ⟨θ, ⟨iθ⟩⟩ := hr.essSurj.mem_essImage (g ≫ ja)
  let m : o ⟶ o := (TensorObj.tensor D.endUnit D.outerRight).obj (a', ja' ≫ f) ≫
    (TensorObj.tensor D.outerLeft D.unitEnd).obj (D.leftElbow, D.thirdStrand)
  let μ : x ⟶ x := D.firstStrand ≫ m ≫ a'
  let A : P ⟶ P := (TensorObj.tensor D.left D.left).obj (𝟙 x, θ)
  let M : P ⟶ P := (TensorObj.tensor D.left D.left).obj (μ, 𝟙 y)
  have μe : μ ≫ D.firstStrand ≅ D.firstStrand ≫ m :=
    Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _
      (Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso m ta ≪≫
        Bicategory.rightUnitor m)
  have LM := bendLeftPairFirst endIso μe
  have bend : D.bendLeftPair.obj (A ≫ M) ≅
      (TensorObj.tensor D.outerLeft D.outerLeft).obj (A, 𝟙 z) ≫ D.rightSide ≫ m :=
    Bicategory.whiskerRightIso (TensorObj.tensorConstCongr (Iso.refl _)
        (Bicategory.leftUnitor _).symm ≪≫
      (TensorObj.interchangeApp D.outerLeft D.outerLeft D.outerLeft A (𝟙 z) M (𝟙 z)).symm) _ ≪≫
    Bicategory.associator _ _ _ ≪≫ Bicategory.whiskerLeftIso _ LM
  have side : (TensorObj.tensor D.outerLeft D.outerLeft).obj (A, 𝟙 z) ≫ D.rightSide ≅
      (TensorObj.tensor D.outerRight D.endUnit).obj (D.firstStrand, g ≫ ja) :=
    Bicategory.whiskerRightIso ((TripleObj.assocIso D.bracketing D.bracketing).app
        (𝟙 x, (θ, 𝟙 z))) _ ≪≫
      TensorObj.interchangeApp D.outerRight D.outerRight D.endUnit _ _ _ _ ≪≫
      TensorObj.tensorConstCongr (Bicategory.leftUnitor _) iθ
  have bend' : D.bendRightPair.obj (g ≫ f) ≅
      (TensorObj.tensor D.outerRight D.endUnit).obj (D.firstStrand, g ≫ ja) ≫ m :=
    Bicategory.whiskerRightIso
      (TensorObj.tensorConstCongr sa
          (Bicategory.whiskerLeftIso g ((Bicategory.leftUnitor f).symm ≪≫
              Bicategory.whiskerRightIso sj f ≪≫ Bicategory.associator _ _ _) ≪≫
            (Bicategory.associator _ _ _).symm) ≪≫
        (TensorObj.interchangeApp D.outerRight D.endUnit D.outerRight _ _ _ _).symm) _ ≪≫
      Bicategory.associator _ _ _
  let one : A ≫ M ≅ 𝟙 P := (Functor.FullyFaithful.ofFullyFaithful D.bendLeftPair).preimageIso
    (bend ≪≫ (Bicategory.associator _ _ _).symm ≪≫ Bicategory.whiskerRightIso side _ ≪≫
      bend'.symm ≪≫ i.symm)
  have swap : M ≫ A ≅ A ≫ M := TensorObj.tensorComm D.left μ θ
  have hθ : IsInvertible θ :=
    TensorObj.isInvertible_of_tensor (w := D.left.swap) (ev := D.leftElbow)
      (IsInvertible.of_iso ⟨M, ⟨one.symm⟩, ⟨swap ≪≫ one⟩⟩
        ((TensorObj.swapIso D.left D.left).app (𝟙 x, θ)))
  obtain ⟨θ', ⟨u⟩, ⟨v⟩⟩ := hθ
  refine hqs.of_iso D.right.swap (ev₁ := g) (fy := 𝟙 z) (fx := θ') (j := ja)
    (isInvertible_id _) ⟨θ, ⟨v.symm⟩, ⟨u.symm⟩⟩ ⟨ja', ⟨sj⟩, ⟨tj⟩⟩ ?_
  exact (Bicategory.leftUnitor _).symm ≪≫
    Bicategory.whiskerRightIso ((TensorObj.idIso D.right.swap).symm ≪≫
      TensorObj.tensorConstCongr (Bicategory.leftUnitor _).symm v.symm ≪≫
      (TensorObj.interchangeApp D.right.swap D.right.swap D.right.swap (𝟙 z) θ' (𝟙 z) θ).symm) _ ≪≫
    Bicategory.associator _ _ _ ≪≫
    Bicategory.whiskerLeftIso _ (Bicategory.whiskerRightIso
      ((TensorObj.swapIso D.right D.right).app (θ, 𝟙 z)).symm _ ≪≫ iθ)

/-- **The elbows of the two bent composites are good when the two elbows are evaluations.** -/
theorem isGood_of_bent_iso (hx : IsInvertible D.firstStrand)
    (endIso : TensorObj.tensorAt D.endUnit D.endUnit (𝟭 (o ⟶ o))
      ((Functor.const _).obj (𝟙 e)) ≅ 𝟭 _)
    (hp : IsEvaluation D.left.swap D.leftElbow) (hq : IsEvaluation D.right D.rightElbow)
    (hqs : IsEvaluation D.right.swap D.rightElbow) {f : a ⟶ Q} {g : Q ⟶ a} {ja : a ⟶ e}
    (hja : IsInvertible ja) {f' : P ⟶ e} {g' : e ⟶ P}
    (i : D.bendLeftPair.obj (𝟙 P) ≅ D.bendRightPair.obj (g ≫ f))
    (j : D.bendLeftPair.obj (f' ≫ g') ≅ D.bendRightPair.obj (𝟙 Q)) : D.IsGood f' g :=
  isGood_of_isEvaluation hx hp (isEvaluation_of_bentLeft hp hq j) hq
    (isEvaluation_of_bentRight hx endIso hp hq hqs hja i)

end ExchangeData

end CobordismLow.DimensionTwo.DualPart
