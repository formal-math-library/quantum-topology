import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.BendTransport
import Canon.Lemmas.CobordismLow.DimensionTwo.Bend

/-!
# A saddle bent by a quarter turn is a unit

Let three objects `A`, `B`, `C` be given with elbows out of `A ⊗ B` and `B ⊗ C`.  Suppose that a
2-morphism `g ≫ f ⟶ 𝟙` on `B ⊗ C`, the counit of an adjunction, and a 2-morphism
`𝟙 ⟶ f' ≫ g'` on `A ⊗ B` become equal on `A ⊗ B ⊗ C`, bent by an elbow on the other side, up to
invertible 2-morphisms at the ends.  If the bendings by the elbows are equivalences, the second
2-morphism is the unit of an adjunction between `f'` and `g'`.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.ExchangeData`: the objects, elbows and bendings.
* `CobordismLow.DimensionTwo.DualPart.ExchangeData.exists_unit_eq`: the exchange.
-/

universe u

open CategoryTheory HigherCat
open scoped Bicategory

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}

/-- Three objects `x`, `y`, `z`, their two bracketed tensor products, an elbow on each of the two
pairs and the strands of the outer objects onto a common one. -/
structure ExchangeData (x y z P Q T e o : LabelBicat hC oneLabel) where
  /-- The first two objects. -/
  left : TensorObj hC x y P
  /-- The first two beside the third. -/
  outerLeft : TensorObj hC P z T
  /-- The last two objects. -/
  right : TensorObj hC y z Q
  /-- The first beside the last two. -/
  outerRight : TensorObj hC x Q T
  /-- The unit beside the last object. -/
  unitThird : TensorObj hC e z z
  /-- The unit beside the common end. -/
  unitEnd : TensorObj hC e o o
  /-- The common end beside the unit. -/
  endUnit : TensorObj hC o e o
  /-- The three objects. -/
  triple : TripleObj hC x y z
  bracketing : TripleObj.Bracketing triple left outerLeft right outerRight
  /-- Tensoring with the unit changes nothing. -/
  unitIso : TensorObj.tensorAt unitThird unitEnd ((Functor.const (z ⟶ o)).obj (𝟙 e)) (𝟭 _) ≅ 𝟭 _
  /-- The elbow on the first two objects. -/
  leftElbow : P ⟶ e
  /-- The elbow on the last two objects. -/
  rightElbow : Q ⟶ e
  /-- The strand of the first object. -/
  firstStrand : x ⟶ o
  /-- The strand of the third object. -/
  thirdStrand : z ⟶ o
  isInvertible_thirdStrand : IsInvertible thirdStrand

namespace ExchangeData

variable {x y z P Q T e o : LabelBicat hC oneLabel} (D : ExchangeData x y z P Q T e o)

/-- Bending endomorphisms of the last two objects by the elbow of the first two. -/
def bendRightPair : (Q ⟶ Q) ⥤ (T ⟶ o) :=
  Bicategory.compose
    (TensorObj.tensorAt D.outerRight D.outerRight ((Functor.const _).obj (𝟙 x)) (𝟭 _))
    ((Functor.const _).obj ((TensorObj.tensor D.outerLeft D.unitEnd).obj
      (D.leftElbow, D.thirdStrand)))

/-- Bending endomorphisms of the first two objects by the elbow of the last two. -/
def bendLeftPair : (P ⟶ P) ⥤ (T ⟶ o) :=
  TensorObj.bendBefore D.outerLeft D.outerLeft
    ((TensorObj.tensor D.outerRight D.endUnit).obj (D.firstStrand, D.rightElbow))

/-- The bendings are equivalences: those by the two elbows on either side, and those of a single
object by the elbow of the first pair, another elbow `f'` of that pair and an elbow `g` of the
last pair. -/
structure IsGood (f' : P ⟶ e) {a : LabelBicat hC oneLabel} (g : Q ⟶ a) : Prop where
  rightPair : D.bendRightPair.IsEquivalence
  leftPair : D.bendLeftPair.IsEquivalence
  line : (TensorObj.bendBefore D.unitThird D.outerLeft
    ((TensorObj.tensor D.outerRight D.endUnit).obj (D.firstStrand, D.rightElbow))).IsEquivalence
  elbow : (TensorObj.bendBefore D.left.swap D.left.swap D.leftElbow).IsEquivalence
  other : (TensorObj.bendBefore D.left.swap D.left.swap f').IsEquivalence
  counit : (TensorObj.bendBefore D.right.swap D.right.swap g).IsEquivalence

variable {D}

/-- Two good elbows of one pair differ by an invertible endomorphism of the second object. -/
theorem exists_invertible_of_elbows {f' : P ⟶ e}
    (hp : (TensorObj.bendBefore D.left.swap D.left.swap D.leftElbow).IsEquivalence)
    (hf : (TensorObj.bendBefore D.left.swap D.left.swap f').IsEquivalence) :
    ∃ θ : y ⟶ y, IsInvertible θ ∧
      Nonempty ((TensorObj.tensor D.left D.left).obj (𝟙 x, θ) ≫ D.leftElbow ≅ f') := by
  let w := D.left.swap
  let c : ∀ (θ : y ⟶ y) (k : P ⟶ e),
      (TensorObj.tensor D.left D.left).obj (𝟙 x, θ) ≫ k ≅ (TensorObj.bendBefore w w k).obj θ :=
    fun θ k => Bicategory.whiskerRightIso ((TensorObj.swapIso D.left D.left).app (𝟙 x, θ)) k
  let idc : ∀ k : P ⟶ e, (TensorObj.bendBefore w w k).obj (𝟙 y) ≅ k := fun k =>
    Bicategory.whiskerRightIso (TensorObj.idIso w) k ≪≫ Bicategory.leftUnitor k
  let comp : ∀ (θ θ' : y ⟶ y) (k : P ⟶ e), (TensorObj.bendBefore w w k).obj (θ ≫ θ') ≅
      (TensorObj.tensor w w).obj (θ, 𝟙 x) ≫ (TensorObj.bendBefore w w k).obj θ' := fun θ θ' k =>
    Bicategory.whiskerRightIso
        (TensorObj.tensorConstCongr (Iso.refl _) (Bicategory.leftUnitor _).symm ≪≫
          (TensorObj.interchangeApp w w w θ (𝟙 x) θ' (𝟙 x)).symm) k ≪≫
      Bicategory.associator _ _ _
  obtain ⟨θ, ⟨i⟩⟩ := hp.essSurj.mem_essImage f'
  obtain ⟨θ', ⟨j⟩⟩ := hf.essSurj.mem_essImage D.leftElbow
  have h₁ : (TensorObj.bendBefore w w f').obj (θ ≫ θ') ≅
      (TensorObj.bendBefore w w f').obj (𝟙 y) :=
    comp θ θ' f' ≪≫ Bicategory.whiskerLeftIso _ j ≪≫ i ≪≫ (idc f').symm
  have h₂ : (TensorObj.bendBefore w w D.leftElbow).obj (θ' ≫ θ) ≅
      (TensorObj.bendBefore w w D.leftElbow).obj (𝟙 y) :=
    comp θ' θ D.leftElbow ≪≫ Bicategory.whiskerLeftIso _ i ≪≫ j ≪≫ (idc D.leftElbow).symm
  exact ⟨θ, ⟨θ', ⟨((Functor.FullyFaithful.ofFullyFaithful _).preimageIso h₁).symm⟩,
    ⟨(Functor.FullyFaithful.ofFullyFaithful _).preimageIso h₂⟩⟩, ⟨c θ D.leftElbow ≪≫ i⟩⟩

variable (D)

/-- The elbow of the last two objects beside the strand of the first. -/
abbrev rightSide : T ⟶ o :=
  (TensorObj.tensor D.outerRight D.endUnit).obj (D.firstStrand, D.rightElbow)

/-- A 1-morphism into the first two objects, bent by the elbow of the last two: a strand. -/
abbrev line : (e ⟶ P) ⥤ (z ⟶ o) :=
  TensorObj.bendBefore D.unitThird D.outerLeft D.rightSide

/-- The endomorphisms of the last two objects compared with 1-morphisms into the first two. -/
def family (θ : y ⟶ y) (e' : o ⟶ z) : (e ⟶ P) ⥤ (Q ⟶ Q) :=
  TensorObj.tensorAt D.right D.right ((Functor.const _).obj θ)
    (Bicategory.compose D.line ((Functor.const _).obj e'))

/-- An elbow of the first two objects beside the third. -/
abbrev sideLine (f' : P ⟶ e) : T ⟶ z :=
  (TensorObj.tensor D.outerLeft D.unitThird).obj (f', 𝟙 z)

/-- The family bent by the elbow of the first two objects is the line bent by another. -/
def familyRightIso {θ : y ⟶ y} {e' : o ⟶ z} {f' : P ⟶ e}
    (iθ : (TensorObj.tensor D.left D.left).obj (𝟙 x, θ) ≫ D.leftElbow ≅ f')
    (t : e' ≫ D.thirdStrand ≅ 𝟙 o) :
    D.family θ e' ⋙ D.bendRightPair ≅
      Bicategory.compose ((Functor.const _).obj (D.sideLine f')) D.line :=
  NatIso.ofComponents (F := D.family θ e' ⋙ D.bendRightPair)
      (G := Bicategory.compose
        (TensorObj.tensorAt D.outerRight D.outerRight ((Functor.const _).obj (𝟙 x)) (D.family θ e'))
        ((Functor.const _).obj
          ((TensorObj.tensor D.outerLeft D.unitEnd).obj (D.leftElbow, D.thirdStrand))))
      (fun _ => Iso.refl _) (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) ≪≫
    Bicategory.composeCongr (TensorObj.tensorAssoc D.bracketing D.bracketing _ _ _).symm
      (TensorObj.tensorConst _ _).symm ≪≫
    TensorObj.tensorCompose _ _ _ _ ≪≫
    TensorObj.tensorCongr
      (Bicategory.composeCongr (TensorObj.tensorConst _ _) (Iso.refl _) ≪≫
        Bicategory.composeConst _ _ ≪≫ (Functor.const _).mapIso iθ ≪≫
        (Bicategory.composeIdRight _).symm)
      (Bicategory.composeAssoc _ _ _ ≪≫
        Bicategory.composeCongr (Iso.refl _)
          (Bicategory.composeConst e' D.thirdStrand ≪≫ (Functor.const _).mapIso t) ≪≫
        Bicategory.composeIdRight _ ≪≫ (Bicategory.composeIdLeft D.line).symm) ≪≫
    (TensorObj.tensorCompose (w' := D.unitThird) _ _ _ _).symm ≪≫
    Bicategory.composeCongr (TensorObj.tensorConst _ _) (Functor.isoWhiskerLeft D.line D.unitIso)

/-- An elbow followed by 1-morphisms, bent by the elbow of the last two objects, is the line bent
by it. -/
def familyLeftIso (f' : P ⟶ e) : (Bicategory.precomposing P e P).obj f' ⋙ D.bendLeftPair ≅
    Bicategory.compose ((Functor.const _).obj (D.sideLine f')) D.line :=
  NatIso.ofComponents (F := (Bicategory.precomposing P e P).obj f' ⋙ D.bendLeftPair)
      (G := Bicategory.compose (TensorObj.tensorAt D.outerLeft D.outerLeft
        ((Bicategory.precomposing P e P).obj f') ((Functor.const _).obj (𝟙 z)))
        ((Functor.const _).obj D.rightSide))
      (fun _ => Iso.refl _) (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) ≪≫
    Bicategory.composeCongr
      (TensorObj.tensorCongr
          ((Functor.leftUnitor _).symm ≪≫ (Bicategory.composeConstLeft f' (𝟭 _)).symm)
          (Bicategory.composeIdLeft _).symm ≪≫
        (TensorObj.tensorCompose (w' := D.unitThird) _ _ _ _).symm ≪≫
        Bicategory.composeCongr (TensorObj.tensorConst _ _) (Iso.refl _))
      (Iso.refl _) ≪≫
    Bicategory.composeAssoc _ _ _

variable {D}

/-- Whiskering the family by a good elbow of the last two objects is fully faithful. -/
theorem bijective_family_whiskerRight {θ : y ⟶ y} {e' : o ⟶ z} (hθ : IsInvertible θ)
    (s : 𝟙 z ≅ D.thirdStrand ≫ e') (t : e' ≫ D.thirdStrand ≅ 𝟙 o) (hn : D.line.IsEquivalence)
    {a : LabelBicat hC oneLabel} {g : Q ⟶ a}
    (hg : (TensorObj.bendBefore D.right.swap D.right.swap g).IsEquivalence) (m₀ m : e ⟶ P) :
    Function.Bijective fun ψ : m₀ ⟶ m => ((D.family θ e').map ψ) ▷ g := by
  obtain ⟨θ', ⟨s'⟩, ⟨t'⟩⟩ := TensorObj.isInvertible_tensor (w := D.right) (w' := D.right) hθ
    (isInvertible_id z)
  have := (Bicategory.precompEquivalenceOfIso s' t' a).isEquivalence_functor
  let back : (e ⟶ P) ⥤ (z ⟶ z) := Bicategory.compose D.line ((Functor.const _).obj e')
  have : back.IsEquivalence := by
    have := (Bicategory.postcompEquivalenceOfIso t.symm s.symm z).isEquivalence_functor
    exact Functor.isEquivalence_of_iso
      (F := D.line ⋙ (Bicategory.postcompEquivalenceOfIso t.symm s.symm z).functor)
      (Bicategory.composeConstRight D.line e').symm
  let G := (back ⋙ TensorObj.bendBefore D.right.swap D.right.swap g) ⋙
    (Bicategory.precompEquivalenceOfIso s' t' a).functor
  have split : D.family θ e' ⋙ (Bicategory.postcomposing Q Q a).obj g ≅ G :=
    Functor.isoWhiskerRight
        (TensorObj.tensorCongr (Bicategory.composeIdRight _).symm
            (Bicategory.composeIdLeft _).symm ≪≫
          (TensorObj.tensorCompose (w' := D.right) _ _ _ _).symm ≪≫
          Bicategory.composeCongr (TensorObj.tensorConst _ _)
            (TensorObj.tensorSwap D.right D.right ((Functor.const _).obj (𝟙 y)) back)) _ ≪≫
      (Bicategory.composeConstRight _ g).symm ≪≫
      Bicategory.composeAssoc _ _ _ ≪≫
      Bicategory.composeCongr (Iso.refl _)
        (NatIso.ofComponents (G := back ⋙ TensorObj.bendBefore D.right.swap D.right.swap g)
          (fun _ => Iso.refl _)
          (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)) ≪≫
      Bicategory.composeConstLeft _ _
  have : (D.family θ e' ⋙ (Bicategory.postcomposing Q Q a).obj g).IsEquivalence :=
    Functor.isEquivalence_of_iso split.symm
  exact (Functor.FullyFaithful.ofFullyFaithful
    (D.family θ e' ⋙ (Bicategory.postcomposing Q Q a).obj g)).homEquiv.bijective

/-- **Exchange.** A 2-morphism which on three objects is a counit bent is the unit of an
adjunction. -/
theorem exists_unit_eq {a : LabelBicat hC oneLabel} {f : a ⟶ Q} {g : Q ⟶ a}
    (adj : Bicategory.Adjunction f g) {f' : P ⟶ e} {g' g'' : e ⟶ P}
    (adj' : Bicategory.Adjunction f' g'') (hD : D.IsGood f' g) {u : 𝟙 P ⟶ f' ≫ g'}
    (i : D.bendLeftPair.obj (𝟙 P) ≅ D.bendRightPair.obj (g ≫ f))
    (j : D.bendLeftPair.obj (f' ≫ g') ≅ D.bendRightPair.obj (𝟙 Q))
    (hu : D.bendLeftPair.map u = i.hom ≫ D.bendRightPair.map adj.counit ≫ j.inv) :
    ∃ adj'' : Bicategory.Adjunction f' g', adj''.unit = u := by
  obtain ⟨θ, hθ, ⟨iθ⟩⟩ := exists_invertible_of_elbows hD.elbow hD.other
  obtain ⟨e', ⟨s⟩, ⟨t⟩⟩ := D.isInvertible_thirdStrand
  have := hD.rightPair
  have := hD.leftPair
  let ν : D.family θ e' ⋙ D.bendRightPair ≅ 𝟭 (e ⟶ P) ⋙
      (Bicategory.precomposing P e P).obj f' ⋙ D.bendLeftPair :=
    D.familyRightIso iθ t ≪≫ (D.familyLeftIso f').symm ≪≫ (Functor.leftUnitor _).symm
  obtain ⟨α, hα⟩ : ∃ α : (D.family θ e').obj g' ≅ 𝟙 Q,
      D.bendRightPair.map α.inv ≫ ν.hom.app g' = j.inv := by
    refine ⟨(Functor.FullyFaithful.ofFullyFaithful D.bendRightPair).preimageIso
      (ν.app g' ≪≫ j), ?_⟩
    show D.bendRightPair.map ((Functor.FullyFaithful.ofFullyFaithful D.bendRightPair).preimage
      (j.inv ≫ ν.inv.app g')) ≫ ν.hom.app g' = j.inv
    rw [Functor.FullyFaithful.map_preimage]
    exact (Category.assoc _ _ _).trans
      ((congrArg (j.inv ≫ ·) (ν.inv_hom_id_app g')).trans (Category.comp_id _))
  have key := @Bicategory.Adjunction.exists_unit_eq_of_bent_counit _ _ a Q f g adj P e f' g' g''
    adj' (e ⟶ P) _ (T ⟶ o) _ (D.family θ e') g' α
    (bijective_family_whiskerRight hθ s t hD.line hD.counit g') (𝟭 (e ⟶ P)) inferInstance
    (fun _ => Function.bijective_id) (Iso.refl g') D.bendRightPair inferInstance inferInstance
    D.bendLeftPair inferInstance inferInstance ν i u
  apply key
  have e₁ : D.bendLeftPair.map (f' ◁ (Iso.refl g').hom) = 𝟙 (D.bendLeftPair.obj (f' ≫ g')) := by
    rw [Iso.refl_hom, Bicategory.whiskerLeft_id, CategoryTheory.Functor.map_id]
  refine (hu.trans (congrArg (fun r => i.hom ≫ D.bendRightPair.map adj.counit ≫ r) hα.symm)).trans
    ?_
  refine Eq.trans ?_ (congrArg (fun r => i.hom ≫ D.bendRightPair.map (adj.counit ≫ α.inv) ≫ r)
    ((Category.comp_id _).symm.trans (congrArg (ν.hom.app g' ≫ ·) e₁.symm)))
  exact congrArg (i.hom ≫ ·) ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ ν.hom.app g') (D.bendRightPair.map_comp _ _).symm))

end ExchangeData

end CobordismLow.DimensionTwo.DualPart
