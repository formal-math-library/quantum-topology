import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.BendEquivalence
import Canon.Lemmas.CobordismLow.DimensionTwo.ScalarTransfer

/-!
# Bending read through invertible 1-morphisms

The two bendings along a pair stay equivalences when the pairs, the outer object and the
1-morphism bent along are moved along invertible 1-morphisms, and when the two factors are
exchanged.  So bending after tensoring with an object is an equivalence as soon as it is joined
to the bending of six components with two invertible zigzags.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.TensorObj.bendAlong`, `bendBefore`: the two bendings.
* `CobordismLow.DimensionTwo.DualPart.TensorObj.isEquivalence_bendAlong_of_iso`,
  `isEquivalence_bendBefore_of_iso`: moving them.
* `CobordismLow.DimensionTwo.DualPart.TensorObj.swapIso`: the tensor product is symmetric.
* `CobordismLow.DimensionTwo.DualPart.BendData.isEquivalence_bendAlong`,
  `isEquivalence_bendBefore`
* `CobordismLow.DimensionTwo.DualPart.isEquivalence_bend_tensorWith`,
  `isEquivalence_bendOut_tensorWith`: the same for bending after `tensorWith`.
-/

universe u

open CategoryTheory HigherCat
open scoped Bicategory

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}

namespace TensorObj

variable {s b y t q o s₁ b₁ y₁ t₁ q₁ o₁ : LabelBicat hC oneLabel} (w : TensorObj hC s y t)
  (w' : TensorObj hC b y q) (w₁ : TensorObj hC s₁ y₁ t₁) (w₁' : TensorObj hC b₁ y₁ q₁)

/-- Bending along a 1-morphism into the source of a pair: tensoring, then precomposing. -/
def bendAlong (c : o ⟶ t) : (s ⟶ b) ⥤ (o ⟶ q) :=
  Bicategory.compose ((Functor.const _).obj c)
    (tensorAt w w' (𝟭 _) ((Functor.const _).obj (𝟙 _)))

/-- Bending by a 1-morphism out of the target of a pair: tensoring, then composing. -/
def bendBefore (k : q ⟶ o) : (s ⟶ b) ⥤ (t ⟶ o) :=
  Bicategory.compose (tensorAt w w' (𝟭 _) ((Functor.const _).obj (𝟙 _)))
    ((Functor.const _).obj k)

/-- Conjugation by two 1-morphisms. -/
def conj (e' : s₁ ⟶ s) (g : b ⟶ b₁) : (s ⟶ b) ⥤ (s₁ ⟶ b₁) :=
  Bicategory.compose ((Functor.const _).obj e')
    (Bicategory.compose (𝟭 (s ⟶ b)) ((Functor.const _).obj g))

/-- A moved endomorphism beside a moved identity, after the moving 1-morphism. -/
def moveIso {e : s ⟶ s₁} {e' : s₁ ⟶ s} (i : 𝟙 s ≅ e ≫ e') (g : b ⟶ b₁) (f : y ⟶ y₁) :
    Bicategory.compose ((Functor.const (s ⟶ b)).obj ((tensor w w₁).obj (e, f)))
        (tensorAt w₁ w₁' (conj e' g) ((Functor.const _).obj (𝟙 _))) ≅
      Bicategory.compose (tensorAt w w' (𝟭 _) ((Functor.const _).obj (𝟙 _)))
        ((Functor.const _).obj ((tensor w' w₁').obj (g, f))) :=
  Bicategory.composeCongr (tensorConst e f).symm (Iso.refl _) ≪≫
    tensorCompose _ _ _ _ ≪≫
    tensorCongr
      ((Bicategory.composeAssoc _ _ _).symm ≪≫
        Bicategory.composeCongr
          (Bicategory.composeConst e e' ≪≫ (Functor.const _).mapIso i.symm) (Iso.refl _) ≪≫
        Bicategory.composeIdLeft _)
      (Bicategory.composeIdRight _ ≪≫ (Bicategory.composeIdLeft _).symm) ≪≫
    (tensorCompose (w' := w') _ _ _ _).symm ≪≫
    Bicategory.composeCongr (Iso.refl _) (tensorConst g f)

/-- Bending conjugated 1-morphisms along a moved 1-morphism is bending, moved. -/
def bendAlongConjIso {e : s ⟶ s₁} {e' : s₁ ⟶ s} (i : 𝟙 s ≅ e ≫ e') {g : b ⟶ b₁} {f : y ⟶ y₁}
    {j : o₁ ⟶ o} {c : o ⟶ t} {c₁ : o₁ ⟶ t₁} (hc : c₁ ≅ j ≫ c ≫ (tensor w w₁).obj (e, f)) :
    conj e' g ⋙ bendAlong w₁ w₁' c₁ ≅ bendAlong w w' c ⋙ (Bicategory.precomposing o₁ o q).obj j ⋙
      (Bicategory.postcomposing o₁ q q₁).obj ((tensor w' w₁').obj (g, f)) :=
  let K {a a' : LabelBicat hC oneLabel} (h : a ⟶ a') := (Functor.const (s ⟶ b)).obj h
  NatIso.ofComponents (F := conj e' g ⋙ bendAlong w₁ w₁' c₁)
      (G := Bicategory.compose (K c₁) (tensorAt w₁ w₁' (conj e' g) (K (𝟙 _))))
      (fun _ => Iso.refl _) (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) ≪≫
    Bicategory.composeCongr ((Functor.const _).mapIso hc ≪≫
      (Bicategory.composeConst j (c ≫ (tensor w w₁).obj (e, f))).symm ≪≫
      Bicategory.composeCongr (Iso.refl _) (Bicategory.composeConst c _).symm)
      (Iso.refl _) ≪≫
    Bicategory.composeAssoc _ _ _ ≪≫
    Bicategory.composeCongr (Iso.refl _) (Bicategory.composeAssoc _ _ _ ≪≫
      Bicategory.composeCongr (Iso.refl _) (moveIso w w' w₁ w₁' i g f) ≪≫
      (Bicategory.composeAssoc _ _ _).symm) ≪≫
    Bicategory.composeConstLeft j _ ≪≫
    Functor.isoWhiskerRight (Bicategory.composeConstRight (bendAlong w w' c) _) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (NatIso.ofComponents
      (fun h => (Bicategory.associator j h ((tensor w' w₁').obj (g, f))).symm) fun η =>
        Bicategory.associator_inv_naturality_middle j η _)

/-- Bending before a moved 1-morphism is bending conjugated 1-morphisms, moved. -/
def bendBeforeConjIso {e : s ⟶ s₁} {e' : s₁ ⟶ s} (i : 𝟙 s ≅ e ≫ e') {g : b ⟶ b₁} {f : y ⟶ y₁}
    {j : o₁ ⟶ o} {k : q ⟶ o} {k₁ : q₁ ⟶ o₁} (hk : k ≅ (tensor w' w₁').obj (g, f) ≫ k₁ ≫ j) :
    bendBefore w w' k ≅ ((conj e' g ⋙ bendBefore w₁ w₁' k₁) ⋙
      (Bicategory.precomposing t t₁ o₁).obj ((tensor w w₁).obj (e, f))) ⋙
        (Bicategory.postcomposing t o₁ o).obj j :=
  let K {a a' : LabelBicat hC oneLabel} (h : a ⟶ a') := (Functor.const (s ⟶ b)).obj h
  Bicategory.composeCongr (Iso.refl _)
      ((Functor.const _).mapIso hk ≪≫
        (Bicategory.composeConst _ (k₁ ≫ j)).symm ≪≫
        Bicategory.composeCongr (Iso.refl _) (Bicategory.composeConst k₁ j).symm) ≪≫
    (Bicategory.composeAssoc _ _ _).symm ≪≫
    Bicategory.composeCongr (moveIso w w' w₁ w₁' i g f).symm (Iso.refl _) ≪≫
    Bicategory.composeAssoc _ _ _ ≪≫
    Bicategory.composeCongr (Iso.refl _) (Bicategory.composeAssoc _ _ _).symm ≪≫
    (Bicategory.composeAssoc _ _ _).symm ≪≫
    Bicategory.composeConstRight _ j ≪≫
    Functor.isoWhiskerRight
      (Bicategory.composeConstLeft _ _ ≪≫ Functor.isoWhiskerRight
        (NatIso.ofComponents
          (F := Bicategory.compose (tensorAt w₁ w₁' (conj e' g) (K (𝟙 _))) (K k₁))
          (G := conj e' g ⋙ bendBefore w₁ w₁' k₁)
          (fun _ => Iso.refl _) (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm))
        _) _

/-- Conjugation by invertible 1-morphisms is an equivalence. -/
theorem isEquivalence_conj {e' : s₁ ⟶ s} {g : b ⟶ b₁} (he : IsInvertible e')
    (hg : IsInvertible g) : (conj e' g).IsEquivalence := by
  obtain ⟨e, ⟨i⟩, ⟨i'⟩⟩ := he
  obtain ⟨g', ⟨k⟩, ⟨l⟩⟩ := hg
  have := (Bicategory.precompEquivalenceOfIso i i' b₁).isEquivalence_functor
  have := (Bicategory.postcompEquivalenceOfIso k l s).isEquivalence_functor
  exact Functor.isEquivalence_of_iso
    (F := (Bicategory.postcompEquivalenceOfIso k l s).functor ⋙
      (Bicategory.precompEquivalenceOfIso i i' b₁).functor)
    ((Functor.isoWhiskerRight ((Functor.leftUnitor _).symm ≪≫
        (Bicategory.composeConstRight (𝟭 _) g).symm) _) ≪≫
      (Bicategory.composeConstLeft e' _).symm)

variable {w w' w₁ w₁'}

/-- Bending along a moved 1-morphism is an equivalence when bending along the 1-morphism is. -/
theorem isEquivalence_bendAlong_of_iso {c : o ⟶ t} [(bendAlong w w' c).IsEquivalence]
    {e : s ⟶ s₁} {g : b ⟶ b₁} {f : y ⟶ y₁} {j : o₁ ⟶ o} (he : IsInvertible e)
    (hg : IsInvertible g) (hf : IsInvertible f) (hj : IsInvertible j) {c₁ : o₁ ⟶ t₁}
    (hc : c₁ ≅ j ≫ c ≫ (tensor w w₁).obj (e, f)) : (bendAlong w₁ w₁' c₁).IsEquivalence := by
  obtain ⟨E', ⟨k⟩, ⟨l⟩⟩ := isInvertible_tensor (w := w') (w' := w₁') hg hf
  obtain ⟨e', ⟨i⟩, ⟨i'⟩⟩ := he
  obtain ⟨j', ⟨m⟩, ⟨n⟩⟩ := hj
  have := (Bicategory.precompEquivalenceOfIso m n q).isEquivalence_functor
  have := (Bicategory.postcompEquivalenceOfIso k l o₁).isEquivalence_functor
  have := isEquivalence_conj (e' := e') (g := g) ⟨e, ⟨i'.symm⟩, ⟨i.symm⟩⟩ hg
  have : (conj e' g ⋙ bendAlong w₁ w₁' c₁).IsEquivalence :=
    Functor.isEquivalence_of_iso (F := bendAlong w w' c ⋙
      (Bicategory.precompEquivalenceOfIso m n q).functor ⋙
        (Bicategory.postcompEquivalenceOfIso k l o₁).functor)
      (bendAlongConjIso w w' w₁ w₁' i hc).symm
  exact Functor.isEquivalence_of_comp_left (conj e' g) (bendAlong w₁ w₁' c₁)

/-- Bending before a moved 1-morphism is an equivalence when bending before the 1-morphism is. -/
theorem isEquivalence_bendBefore_of_iso {k : q ⟶ o} [(bendBefore w w' k).IsEquivalence]
    {e : s ⟶ s₁} {g : b ⟶ b₁} {f : y ⟶ y₁} {j : o₁ ⟶ o} (he : IsInvertible e)
    (hg : IsInvertible g) (hf : IsInvertible f) (hj : IsInvertible j) {k₁ : q₁ ⟶ o₁}
    (hk : k ≅ (tensor w' w₁').obj (g, f) ≫ k₁ ≫ j) : (bendBefore w₁ w₁' k₁).IsEquivalence := by
  obtain ⟨E', ⟨u⟩, ⟨v⟩⟩ := isInvertible_tensor (w := w) (w' := w₁) he hf
  obtain ⟨e', ⟨i⟩, ⟨i'⟩⟩ := he
  obtain ⟨j', ⟨m⟩, ⟨n⟩⟩ := hj
  have hpre := (Bicategory.precompEquivalenceOfIso u v o₁).isEquivalence_functor
  have hpost := (Bicategory.postcompEquivalenceOfIso m n t).isEquivalence_functor
  have := isEquivalence_conj (e' := e') (g := g) ⟨e, ⟨i'.symm⟩, ⟨i.symm⟩⟩ hg
  let H := conj e' g ⋙ bendBefore w₁ w₁' k₁
  have : ((H ⋙ (Bicategory.precompEquivalenceOfIso u v o₁).functor) ⋙
      (Bicategory.postcompEquivalenceOfIso m n t).functor).IsEquivalence :=
    Functor.isEquivalence_of_iso (bendBeforeConjIso w w' w₁ w₁' i hk)
  have : (H ⋙ (Bicategory.precompEquivalenceOfIso u v o₁).functor).IsEquivalence :=
    Functor.isEquivalence_of_comp_right _ (Bicategory.postcompEquivalenceOfIso m n t).functor
  have : H.IsEquivalence :=
    Functor.isEquivalence_of_comp_right H (Bicategory.precompEquivalenceOfIso u v o₁).functor
  exact Functor.isEquivalence_of_comp_left (conj e' g) (bendBefore w₁ w₁' k₁)

/-- The factors exchanged. -/
abbrev swapLabel : twoLabel ⟶ twoLabel := SegalGamma.ofFun ![2, 1]

/-- A pair with its factors exchanged. -/
def swap (w : TensorObj hC s y t) : TensorObj hC y s t where
  pair := (labelMap hC swapLabel).obj w.pair
  fst_eq := (labelMap_obj_comp hC (h := sndLabel) (SegalGamma.hom_ext (by decide +revert))
    w.pair).symm.trans w.snd_eq
  snd_eq := (labelMap_obj_comp hC (h := fstLabel) (SegalGamma.hom_ext (by decide +revert))
    w.pair).symm.trans w.fst_eq
  fold_eq := (labelMap_obj_comp hC (h := gammaFold) (SegalGamma.hom_ext (by decide +revert))
    w.pair).symm.trans w.fold_eq

/-- The tensor product is symmetric, naturally. -/
def swapIso (v : TensorObj hC s y t) (v' : TensorObj hC s₁ y₁ t₁) :
    tensor v v' ≅ (CategoryTheory.Prod.snd _ _).prod' (CategoryTheory.Prod.fst _ _) ⋙
      tensor v.swap v'.swap :=
  ((Functor.whiskeringLeft _ _ _).obj (pairFun v v')).preimageIso <|
    pairIso v v' ≪≫
      (labelIso v.swap v'.swap (g := swapLabel) (g₀ := sndLabel) (g₁ := fstLabel) (h := gammaFold)
        (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))
        (SegalGamma.hom_ext (by decide +revert)) rfl rfl v.snd_eq v'.snd_eq v.fst_eq v'.fst_eq
        v.fold_eq v'.fold_eq).symm

/-- Tensor products of families are symmetric. -/
def tensorSwap {M : Type*} [Category M] (v : TensorObj hC s y t) (v' : TensorObj hC s₁ y₁ t₁)
    (F : M ⥤ (s ⟶ s₁)) (G : M ⥤ (y ⟶ y₁)) :
    tensorAt v v' F G ≅ tensorAt v.swap v'.swap G F :=
  Functor.isoWhiskerLeft (F.prod' G) (swapIso v v') ≪≫
    NatIso.ofComponents (fun _ => Iso.refl _)
      (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

end TensorObj

namespace BendData

variable {W : LabelBicat hC sixLabel} (d : BendData W) {s b y t q o : LabelBicat hC oneLabel}

/-- A 1-morphism joined to the coevaluation beside the first component bends by an
equivalence. -/
theorem isEquivalence_bendAlong (hl : IsInvertible d.leftZigzag)
    (hr : IsInvertible d.rightZigzag) (w : TensorObj hC s y t) (w' : TensorObj hC b y q)
    {e : imgAX W ⟶ s} {g : imgB W ⟶ b} {f : imgY W ⟶ y} {j : o ⟶ imgA W} (he : IsInvertible e)
    (hg : IsInvertible g) (hf : IsInvertible f) (hj : IsInvertible j) {c : o ⟶ t}
    (hc : c ≅ j ≫ d.coevBeside ≫ (TensorObj.tensor (pairAXWithY W) w).obj (e, f)) :
    (TensorObj.bendAlong w w' c).IsEquivalence :=
  have : (TensorObj.bendAlong (pairAXWithY W) (pairBY W) d.coevBeside).IsEquivalence :=
    d.isEquivalence_bendPair hl hr
  TensorObj.isEquivalence_bendAlong_of_iso (w := pairAXWithY W) (w' := pairBY W) he hg hf hj hc

/-- A 1-morphism joined to the evaluation beside the second component bends back by an
equivalence. -/
theorem isEquivalence_bendBefore (hl : IsInvertible d.leftZigzag)
    (hr : IsInvertible d.rightZigzag) (w : TensorObj hC s y t) (w' : TensorObj hC b y q)
    {e : imgA W ⟶ s} {g : imgBY W ⟶ b} {f : imgX' W ⟶ y} {j : o ⟶ imgB W} (he : IsInvertible e)
    (hg : IsInvertible g) (hf : IsInvertible f) (hj : IsInvertible j) {k : q ⟶ o}
    (hk : d.evBeside ≅ (TensorObj.tensor (pairBYWithX' W) w').obj (g, f) ≫ k ≫ j) :
    (TensorObj.bendBefore w w' k).IsEquivalence :=
  have : (TensorObj.bendBefore (pairAX' W) (pairBYWithX' W) d.evBeside).IsEquivalence :=
    d.isEquivalence_bendBack hl hr
  TensorObj.isEquivalence_bendBefore_of_iso (w := pairAX' W) (w' := pairBYWithX' W) he hg hf hj hk

end BendData

section TensorWith

variable (w : LabelBicat hC twoLabel)

/-- A pair as the tensor product of its components. -/
abbrev ownPair : TensorObj hC ((labelMap hC fstLabel).obj w) ((labelMap hC sndLabel).obj w)
    ((labelMap hC gammaFold).obj w) :=
  ⟨w, rfl, rfl, rfl⟩

/-- The endomorphisms of the one object are those of the object. -/
def forgetHom : (Pseudofunctor.EndBicat.pt ((labelMap hC fstLabel).obj w) ⟶
      Pseudofunctor.EndBicat.pt ((labelMap hC fstLabel).obj w)) ⥤
    ((labelMap hC fstLabel).obj w ⟶ (labelMap hC fstLabel).obj w) :=
  (Pseudofunctor.forgetObject ((labelMap hC fstLabel).obj w)).mapFunctor
    (Pseudofunctor.EndBicat.pt _) (Pseudofunctor.EndBicat.pt _)

instance : (forgetHom w).IsEquivalence where
  faithful := ⟨fun e => CategoryTheory.Bicategory.InducedBicategory.hom₂_ext e⟩
  full := ⟨fun η => ⟨CategoryTheory.Bicategory.InducedBicategory.mkHom₂ η, rfl⟩⟩
  essSurj := ⟨fun f => ⟨CategoryTheory.Bicategory.InducedBicategory.mkHom f, ⟨Iso.refl _⟩⟩⟩

/-- Tensoring with the second object of a pair is the tensor product with its identity. -/
def tensorWithIso : (tensorWith hC w).mapFunctor (Pseudofunctor.EndBicat.pt _)
      (Pseudofunctor.EndBicat.pt _) ≅
    forgetHom w ⋙ TensorObj.tensorAt (ownPair w) (ownPair w) (𝟭 _)
      ((Functor.const _).obj (𝟙 _)) :=
  let S := ((labelMap hC fstLabel).sectionAt (labelMap hC sndLabel) w).mapFunctor
    (Pseudofunctor.EndBicat.pt ((labelMap hC fstLabel).obj w)) (Pseudofunctor.EndBicat.pt _)
  NatIso.ofComponents (G := S ⋙ labelHom hC gammaFold (ownPair w).fold_eq (ownPair w).fold_eq)
      (fun _ => Iso.refl _) (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) ≪≫
    Functor.isoWhiskerLeft S (TensorObj.pairIso (ownPair w) (ownPair w)).symm ≪≫
    Functor.isoWhiskerRight
      (NatIso.ofComponents (F := S ⋙ TensorObj.pairFun (ownPair w) (ownPair w))
          (G := S ⋙ ((labelMap hC fstLabel).pairing (labelMap hC sndLabel)).mapFunctor w w)
          (fun _ => Iso.refl _) (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm) ≪≫
        Pseudofunctor.sectionAtNatIso (labelMap hC fstLabel) (labelMap hC sndLabel) w)
      (TensorObj.tensor (ownPair w) (ownPair w))

/-- Bending after tensoring with the second object of a pair is an equivalence when bending along
the pair is. -/
theorem isEquivalence_bend_tensorWith {o : LabelBicat hC oneLabel}
    (c : o ⟶ (labelMap hC gammaFold).obj w)
    [(TensorObj.bendAlong (ownPair w) (ownPair w) c).IsEquivalence] :
    (Bicategory.bend (x := Pseudofunctor.EndBicat.pt _) (tensorWith hC w) c).IsEquivalence :=
  Functor.isEquivalence_of_iso (F := forgetHom w ⋙ TensorObj.bendAlong (ownPair w) (ownPair w) c)
    ((Functor.isoWhiskerRight (tensorWithIso w) _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (forgetHom w) (Bicategory.composeConstLeft c _).symm).symm)

/-- Bending out after tensoring with the second object of a pair is an equivalence when bending
before along the pair is. -/
theorem isEquivalence_bendOut_tensorWith {o : LabelBicat hC oneLabel}
    (k : (labelMap hC gammaFold).obj w ⟶ o)
    [(TensorObj.bendBefore (ownPair w) (ownPair w) k).IsEquivalence] :
    (Bicategory.bendOut (x := Pseudofunctor.EndBicat.pt _) (tensorWith hC w) k).IsEquivalence :=
  Functor.isEquivalence_of_iso (F := forgetHom w ⋙ TensorObj.bendBefore (ownPair w) (ownPair w) k)
    ((Functor.isoWhiskerRight (tensorWithIso w) _ ≪≫ Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (forgetHom w) (Bicategory.composeConstRight _ k).symm).symm)

end TensorWith

end CobordismLow.DimensionTwo.DualPart
