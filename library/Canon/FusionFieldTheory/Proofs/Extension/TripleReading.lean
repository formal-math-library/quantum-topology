/-
The two readings of a 1-morphism over three labels as tensor products.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.TensorAssociator

/-!
# Readings of 1-morphisms over three labels

A 1-morphism over three labels is read as a tensor product of its components in two ways, through
the first two labels folded and through the last two. The two readings differ by the associator.

## Main results

* `FusionFieldTheory.Extension.labelIso_inv_app`: a reading through a map of labels.
* `FusionFieldTheory.Extension.leftReading_eq`: the two readings differ by the associator.
-/

universe u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}

/-- A reading through a map of labels into two labels: compare the folds, then read the fold of
the image as the tensor product of its components. -/
theorem labelIso_inv_app {a b c a' b' c' : LabelBicat hC oneLabel} (w : TensorObj hC a b c)
    (w' : TensorObj hC a' b' c') {k : SegalGamma} {g : k ⟶ twoLabel} {g₀ g₁ h : k ⟶ oneLabel}
    (e₀ : g ≫ fstLabel = g₀) (e₁ : g ≫ sndLabel = g₁) (e : g ≫ gammaFold = h)
    {x y : LabelBicat hC k} (hx : (labelMap hC g).obj x = w.pair)
    (hy : (labelMap hC g).obj y = w'.pair) (hx₀ : (labelMap hC g₀).obj x = a)
    (hy₀ : (labelMap hC g₀).obj y = a') (hx₁ : (labelMap hC g₁).obj x = b)
    (hy₁ : (labelMap hC g₁).obj y = b') (hxh : (labelMap hC h).obj x = c)
    (hyh : (labelMap hC h).obj y = c') (F : x ⟶ y) :
    (TensorObj.labelIso w w' e₀ e₁ e hx hy hx₀ hy₀ hx₁ hy₁ hxh hyh).inv.app F =
      (labelHomComp hC e hx hy w.fold_eq w'.fold_eq hxh hyh).inv.app F ≫
        (TensorObj.pairIso w w').inv.app ((labelHom hC g hx hy).obj F) ≫
          (TensorObj.tensor w w').map
            (Prod.mkHom ((labelHomComp hC e₀ hx hy w.fst_eq w'.fst_eq hx₀ hy₀).hom.app F)
              ((labelHomComp hC e₁ hx hy w.snd_eq w'.snd_eq hx₁ hy₁).hom.app F)) := by
  simp only [TensorObj.labelIso, Iso.trans_inv, NatTrans.comp_app, Category.assoc]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  exact Category.id_comp _

section Preimage

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {P : Type u₁} [Category.{v₁} P] {Q : Type u₂} [Category.{v₂} Q] {D : Type u₃}
  [Category.{v₃} D] (T : P ⥤ Q) [T.IsEquivalence] {L R : Q ⥤ D} {M M' K : P ⥤ D}

/-- A comparison defined along an equivalence, at an object read through four comparisons. -/
private theorem preimageIso_reading (eA : T ⋙ L ≅ M) (eB : M ≅ K) (eC : M' ≅ K)
    (eD : M' ≅ T ⋙ R) (F : P) {q : Q} (j : T.obj F ⟶ q) :
    eB.inv.app F ≫ eA.inv.app F ≫ L.map j =
      eC.inv.app F ≫ (eD.hom.app F ≫ R.map j) ≫
        (((Functor.whiskeringLeft P Q D).obj T).preimageIso
          (eA ≪≫ eB ≪≫ eC.symm ≪≫ eD)).inv.app q := by
  have h := congrArg (fun i => NatTrans.app i F)
    (((Functor.whiskeringLeft P Q D).obj T).map_preimage
      (eA ≪≫ eB ≪≫ eC.symm ≪≫ eD).inv)
  simp only [Category.assoc, NatTrans.naturality, Functor.preimageIso_inv]
  erw [reassoc_of% h]
  simp

end Preimage

/-- A composite in the first variable of a functor of pairs. -/
private theorem map_comp_fst {A B D : Type*} [Category A] [Category B] [Category D]
    (T : A × B ⥤ D) {x y z : A} {u v : B} (f : x ⟶ y) (g : y ⟶ z) (h : u ⟶ v) :
    T.map (Prod.mkHom (f ≫ g) h) = T.map (Prod.mkHom f (𝟙 u)) ≫ T.map (Prod.mkHom g h) := by
  rw [← T.map_comp]; congr 1; simp

/-- A composite in the second variable of a functor of pairs. -/
private theorem map_comp_snd {A B D : Type*} [Category A] [Category B] [Category D]
    (T : A × B ⥤ D) {x y : A} {u v w : B} (h : x ⟶ y) (f : u ⟶ v) (g : v ⟶ w) :
    T.map (Prod.mkHom (𝟙 x) f) ≫ T.map (Prod.mkHom h g) = T.map (Prod.mkHom h (f ≫ g)) := by
  rw [← T.map_comp]; congr 1; simp

variable {a b c a' b' c' d d' e e' t t' : LabelBicat hC oneLabel} {z : TripleObj hC a b c}
  {z' : TripleObj hC a' b' c'} {l : TensorObj hC a b d} {ol : TensorObj hC d c t}
  {r : TensorObj hC b c e} {or' : TensorObj hC a e t} {l' : TensorObj hC a' b' d'}
  {ol' : TensorObj hC d' c' t'} {r' : TensorObj hC b' c' e'} {or'' : TensorObj hC a' e' t'}
  (hz : TripleObj.Bracketing z l ol r or') (hz' : TripleObj.Bracketing z' l' ol' r' or'')


/-- **The two readings differ by the associator.** -/
theorem leftReading_eq (F : z.triple ⟶ z'.triple) {f₁ : a ⟶ a'} {f₂ : b ⟶ b'} {f₃ : c ⟶ c'}
    (j₁ : (labelHom hC headLabel z.head_eq z'.head_eq).obj F ⟶ f₁)
    (j₂ : (labelHom hC midLabel z.mid_eq z'.mid_eq).obj F ⟶ f₂)
    (j₃ : (labelHom hC lastLabel z.last_eq z'.last_eq).obj F ⟶ f₃) :
    (TensorObj.labelIso ol ol' (g := foldHead) (SegalGamma.hom_ext (by decide +revert))
          (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))
          hz.outerLeft hz'.outerLeft (TripleObj.obj_headFold hz) (TripleObj.obj_headFold hz')
          z.last_eq z'.last_eq (TripleObj.obj_foldThree hz)
          (TripleObj.obj_foldThree hz')).inv.app F ≫
        (TensorObj.tensor ol ol').map (Prod.mkHom
          ((TensorObj.labelIso l l' (g := headPair) (SegalGamma.hom_ext (by decide +revert))
              (SegalGamma.hom_ext (by decide +revert)) (h := SegalGamma.ofFun ![1, 1, 0])
              (SegalGamma.hom_ext (by decide +revert)) hz.left hz'.left z.head_eq z'.head_eq
              z.mid_eq z'.mid_eq (TripleObj.obj_headFold hz)
              (TripleObj.obj_headFold hz')).inv.app F ≫
            (TensorObj.tensor l l').map (Prod.mkHom j₁ j₂)) j₃) =
      (TensorObj.labelIso or' or'' (g := foldLast) (SegalGamma.hom_ext (by decide +revert))
          (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))
          hz.outerRight hz'.outerRight z.head_eq z'.head_eq (TripleObj.obj_lastFold hz)
          (TripleObj.obj_lastFold hz') (TripleObj.obj_foldThree hz)
          (TripleObj.obj_foldThree hz')).inv.app F ≫
        (TensorObj.tensor or' or'').map (Prod.mkHom j₁
          ((TensorObj.labelIso r r' (g := lastPair) (SegalGamma.hom_ext (by decide +revert))
              (SegalGamma.hom_ext (by decide +revert)) (h := SegalGamma.ofFun ![0, 1, 1])
              (SegalGamma.hom_ext (by decide +revert)) hz.right hz'.right z.mid_eq z'.mid_eq
              z.last_eq z'.last_eq (TripleObj.obj_lastFold hz)
              (TripleObj.obj_lastFold hz')).inv.app F ≫
            (TensorObj.tensor r r').map (Prod.mkHom j₂ j₃))) ≫
          (TripleObj.assocIso hz hz').inv.app (f₁, (f₂, f₃)) := by
  unfold TripleObj.assocIso
  refine Eq.trans (congrArg (_ ≫ ·) ?_) ((preimageIso_reading (TripleObj.tripleFun z z')
    (L := TripleObj.leftTensor l ol l' ol') (R := TripleObj.rightTensor r or' r' or'') _ _ _ _ F
    (q := (f₁, (f₂, f₃))) (Prod.mkHom j₁ (Prod.mkHom j₂ j₃))).trans
      (congrArg (_ ≫ ·) (congrArg (· ≫ _) ?_)))
  · exact map_comp_fst _ _ _ _
  · exact Eq.trans (by rfl) (map_comp_snd (TensorObj.tensor or' or'') j₁ _ _)

end FusionFieldTheory.Extension
