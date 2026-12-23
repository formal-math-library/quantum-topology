/-
Evaluations under a map of targets.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.DualityTransport
import Canon.FusionFieldTheory.Proofs.Extension.TargetMap

/-!
# Evaluations under a map of targets

A map of symmetric monoidal complete 2-fold Segal spaces carries six components with two
coevaluations and an evaluation to six such components, and the two zigzags to the zigzags, so
evaluations to evaluations. Bending before the image of an elbow made from an evaluation and an
invertible strand is therefore an equivalence again.

## Main definitions and results

* `FusionFieldTheory.Extension.targetBendData`, `leftZigzagTargetIso`, `rightZigzagTargetIso`:
  the images of a duality and of its zigzags.
* `FusionFieldTheory.Extension.isEvaluation_targetHom`: images of evaluations are evaluations.
* `FusionFieldTheory.Extension.isEquivalence_bendBefore_targetHom`: bending before the image of
  an elbow beside a strand is an equivalence.
-/

universe u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Extension

variable {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {hC' : IsSymmetricMonoidalComplete C'} (F : C ⟶ C')

section Sides

variable {a b c a₁ b₁ m a₂ b₂ a₃ b₃ o : LabelBicat hC oneLabel}
  {a' b' c' a₁' b₁' m' a₂' b₂' a₃' b₃' o' : LabelBicat hC' oneLabel}
  {w : TensorObj hC a b c} {v : TensorObj hC a₁ b₁ m}
  {r : TensorObj hC a₂ b₂ m} {t : TensorObj hC a₃ b₃ o}
  {w' : TensorObj hC' a' b' c'} {v' : TensorObj hC' a₁' b₁' m'}
  {r' : TensorObj hC' a₂' b₂' m'} {t' : TensorObj hC' a₃' b₃' o'}

/-- A map of targets carries a composite of two tensor products to the composite of the tensor
products of any named images. -/
def tensorTensorTargetIso
    (hw : (targetMap hC hC' F twoLabel).obj w.pair = w'.pair)
    (hv : (targetMap hC hC' F twoLabel).obj v.pair = v'.pair)
    (hr : (targetMap hC hC' F twoLabel).obj r.pair = r'.pair)
    (ht : (targetMap hC hC' F twoLabel).obj t.pair = t'.pair)
    (ha : (targetMap hC hC' F oneLabel).obj a = a') (hb : (targetMap hC hC' F oneLabel).obj b = b')
    (hc : (targetMap hC hC' F oneLabel).obj c = c')
    (ha₁ : (targetMap hC hC' F oneLabel).obj a₁ = a₁')
    (hb₁ : (targetMap hC hC' F oneLabel).obj b₁ = b₁')
    (hm : (targetMap hC hC' F oneLabel).obj m = m')
    (ha₂ : (targetMap hC hC' F oneLabel).obj a₂ = a₂')
    (hb₂ : (targetMap hC hC' F oneLabel).obj b₂ = b₂')
    (ha₃ : (targetMap hC hC' F oneLabel).obj a₃ = a₃')
    (hb₃ : (targetMap hC hC' F oneLabel).obj b₃ = b₃')
    (ho : (targetMap hC hC' F oneLabel).obj o = o')
    {f : a ⟶ a₁} {g : b ⟶ b₁} {f₂ : a₂ ⟶ a₃} {g₂ : b₂ ⟶ b₃}
    {f' : a' ⟶ a₁'} {g' : b' ⟶ b₁'} {f₂' : a₂' ⟶ a₃'} {g₂' : b₂' ⟶ b₃'}
    (i : (targetHom F ha ha₁).obj f ≅ f') (j : (targetHom F hb hb₁).obj g ≅ g')
    (i₂ : (targetHom F ha₂ ha₃).obj f₂ ≅ f₂')
    (j₂ : (targetHom F hb₂ hb₃).obj g₂ ≅ g₂') :
    (targetHom F hc ho).obj
        ((TensorObj.tensor w v).obj (f, g) ≫ (TensorObj.tensor r t).obj (f₂, g₂)) ≅
      (TensorObj.tensor w' v').obj (f', g') ≫ (TensorObj.tensor r' t').obj (f₂', g₂') :=
  (targetHomCompNat F hc hm ho).app
      ((TensorObj.tensor w v).obj (f, g), (TensorObj.tensor r t).obj (f₂, g₂)) ≪≫
    Bicategory.whiskerRightIso
      ((tensorTargetIso F w v w' v' hw hv ha hb hc ha₁ hb₁ hm).app (f, g) ≪≫
        TensorObj.tensorConstCongr i j) _ ≪≫
    Bicategory.whiskerLeftIso _
      ((tensorTargetIso F r t r' t' hr ht ha₂ hb₂ hm ha₃ hb₃ ho).app (f₂, g₂) ≪≫
        TensorObj.tensorConstCongr i₂ j₂)

end Sides

section Zigzags

variable {W : LabelBicat hC sixLabel}

/-- The left zigzag, spelt out. -/
theorem leftZigzag_spelt (d : BendData W) :
    d.leftZigzag = (TensorObj.tensor (pairUX' W) (pairXYWithX' W)).obj (d.coev, 𝟙 _) ≫
      (TensorObj.tensor (pairXWithYX' W) (pairXU W)).obj (𝟙 _, d.ev) :=
  rfl

/-- The right zigzag, spelt out. -/
theorem rightZigzag_spelt (d : BendData W) :
    d.rightZigzag = (TensorObj.tensor (pairYU W) (pairYWithX'Y' W)).obj (𝟙 _, d.coev') ≫
      (TensorObj.tensor (pairYX'WithY' W) (pairUY' W)).obj (d.ev, 𝟙 _) :=
  rfl

variable (c : imgU W ⟶ img W ![0, 0, 1, 1, 0, 0]) (e : img W ![0, 0, 0, 1, 1, 0] ⟶ imgU W)
  (c' : imgU W ⟶ img W ![0, 0, 0, 0, 1, 1])

/-- The left zigzag of given components. -/
theorem leftZigzag_mk : (BendData.mk c e c').leftZigzag =
    (TensorObj.tensor (pairUX' W) (pairXYWithX' W)).obj (c, 𝟙 _) ≫
      (TensorObj.tensor (pairXWithYX' W) (pairXU W)).obj (𝟙 _, e) :=
  (leftZigzag_spelt _).trans
    (congrArg₂ (fun p q => (TensorObj.tensor (pairUX' W) (pairXYWithX' W)).obj (p, 𝟙 _) ≫
      (TensorObj.tensor (pairXWithYX' W) (pairXU W)).obj (𝟙 _, q))
      (rfl : (BendData.mk c e c').coev = c) (rfl : (BendData.mk c e c').ev = e))

/-- The right zigzag of given components. -/
theorem rightZigzag_mk : (BendData.mk c e c').rightZigzag =
    (TensorObj.tensor (pairYU W) (pairYWithX'Y' W)).obj (𝟙 _, c') ≫
      (TensorObj.tensor (pairYX'WithY' W) (pairUY' W)).obj (e, 𝟙 _) :=
  (rightZigzag_spelt _).trans
    (congrArg₂ (fun p q => (TensorObj.tensor (pairYU W) (pairYWithX'Y' W)).obj (𝟙 _, p) ≫
      (TensorObj.tensor (pairYX'WithY' W) (pairUY' W)).obj (q, 𝟙 _))
      (rfl : (BendData.mk c e c').coev' = c') (rfl : (BendData.mk c e c').ev = e))

end Zigzags

variable {W : LabelBicat hC sixLabel} {V : LabelBicat hC' sixLabel}
  (hV : (targetMap hC hC' F sixLabel).obj W = V)

include hV

/-- The images of the components of a point over six labels are the components of any point
named as its image. -/
theorem targetMap_obj_img (v : Fin 6 → Fin 2) :
    (targetMap hC hC' F oneLabel).obj (img W v) = img V v :=
  (labelMap_obj_targetMap F (SegalGamma.ofFun v) W).symm.trans
    (congrArg (labelMap hC' (SegalGamma.ofFun v)).obj hV)

/-- The images of the pairs of components of a point over six labels are those of its named
image. -/
theorem targetMap_obj_ofFun (v : Fin 6 → Fin 3) :
    (targetMap hC hC' F twoLabel).obj ((labelMap hC (SegalGamma.ofFun v)).obj W) =
      (labelMap hC' (SegalGamma.ofFun v)).obj V :=
  (labelMap_obj_targetMap F (SegalGamma.ofFun v) W).symm.trans
    (congrArg (labelMap hC' (SegalGamma.ofFun v)).obj hV)

/-- The image of a duality on six components. -/
def targetBendData (d : BendData W) : BendData V where
  coev := (targetHom F (targetMap_obj_img F hV _) (targetMap_obj_img F hV _)).obj d.coev
  ev := (targetHom F (targetMap_obj_img F hV _) (targetMap_obj_img F hV _)).obj d.ev
  coev' := (targetHom F (targetMap_obj_img F hV _) (targetMap_obj_img F hV _)).obj d.coev'

variable (d : BendData W)

/-- The image of the left zigzag is the left zigzag of the image. -/
theorem nonempty_leftZigzagTargetIso :
    Nonempty ((targetHom F (a := imgX' V) (b := imgX V) (targetMap_obj_img F hV _)
        (targetMap_obj_img F hV _)).obj d.leftZigzag ≅
      (targetBendData F hV d).leftZigzag) :=
  ⟨eqToIso (congrArg (targetHom F (a := imgX' V) (b := imgX V) (targetMap_obj_img F hV _)
        (targetMap_obj_img F hV _)).obj
      (leftZigzag_spelt d)) ≪≫
    tensorTensorTargetIso F (w := pairUX' W) (v := pairXYWithX' W)
      (r := pairXWithYX' W) (t := pairXU W) (w' := pairUX' V) (v' := pairXYWithX' V)
      (r' := pairXWithYX' V) (t' := pairXU V)
      (targetMap_obj_ofFun F hV _) (targetMap_obj_ofFun F hV _)
      (targetMap_obj_ofFun F hV _) (targetMap_obj_ofFun F hV _)
      (targetMap_obj_img F hV _) (targetMap_obj_img F hV _) (targetMap_obj_img F hV _)
      (targetMap_obj_img F hV _) (targetMap_obj_img F hV _) (targetMap_obj_img F hV _)
      (targetMap_obj_img F hV _) (targetMap_obj_img F hV _)
      (targetMap_obj_img F hV _) (targetMap_obj_img F hV _) (targetMap_obj_img F hV _)
      (Iso.refl _)
      (targetHomId F (x := imgX' W) (a := imgX' V) (targetMap_obj_img F hV _))
      (targetHomId F (x := imgX W) (a := imgX V) (targetMap_obj_img F hV _))
      (Iso.refl _) ≪≫
    eqToIso (leftZigzag_mk _ _ _).symm⟩

/-- The image of the right zigzag is the right zigzag of the image. -/
theorem nonempty_rightZigzagTargetIso :
    Nonempty ((targetHom F (a := imgY V) (b := imgY' V) (targetMap_obj_img F hV _)
        (targetMap_obj_img F hV _)).obj d.rightZigzag ≅
      (targetBendData F hV d).rightZigzag) :=
  ⟨eqToIso (congrArg (targetHom F (a := imgY V) (b := imgY' V) (targetMap_obj_img F hV _)
        (targetMap_obj_img F hV _)).obj
      (rightZigzag_spelt d)) ≪≫
    tensorTensorTargetIso F (w := pairYU W) (v := pairYWithX'Y' W)
      (r := pairYX'WithY' W) (t := pairUY' W) (w' := pairYU V) (v' := pairYWithX'Y' V)
      (r' := pairYX'WithY' V) (t' := pairUY' V)
      (targetMap_obj_ofFun F hV _) (targetMap_obj_ofFun F hV _)
      (targetMap_obj_ofFun F hV _) (targetMap_obj_ofFun F hV _)
      (targetMap_obj_img F hV _) (targetMap_obj_img F hV _) (targetMap_obj_img F hV _)
      (targetMap_obj_img F hV _) (targetMap_obj_img F hV _) (targetMap_obj_img F hV _)
      (targetMap_obj_img F hV _) (targetMap_obj_img F hV _)
      (targetMap_obj_img F hV _) (targetMap_obj_img F hV _) (targetMap_obj_img F hV _)
      (targetHomId F (x := imgY W) (a := imgY V) (targetMap_obj_img F hV _))
      (Iso.refl _)
      (Iso.refl _)
      (targetHomId F (x := imgY' W) (a := imgY' V) (targetMap_obj_img F hV _)) ≪≫
    eqToIso (rightZigzag_mk _ _ _).symm⟩

omit hV

variable {y x m u : LabelBicat hC oneLabel} {y' x' m' u' : LabelBicat hC' oneLabel}

/-- **Images of evaluations are evaluations.** -/
theorem isEvaluation_targetHom (w : TensorObj hC y x m) (w' : TensorObj hC' y' x' m')
    (hw : (targetMap hC hC' F twoLabel).obj w.pair = w'.pair)
    (hy : (targetMap hC hC' F oneLabel).obj y = y') (hx : (targetMap hC hC' F oneLabel).obj x = x')
    (hm : (targetMap hC hC' F oneLabel).obj m = m') (hu : (targetMap hC hC' F oneLabel).obj u = u')
    {ev : m ⟶ u} {ev' : m' ⟶ u'} (i : (targetHom F hm hu).obj ev ≅ ev')
    (h : IsEvaluation w ev) : IsEvaluation w' ev' := by
  obtain ⟨W, d, fy, fx, ju, hl, hr, hfy, hfx, hju, ⟨k⟩⟩ := h
  obtain ⟨V, hV⟩ : ∃ V, (targetMap hC hC' F sixLabel).obj W = V := ⟨_, rfl⟩
  have hI := targetMap_obj_img F hV
  refine ⟨V, targetBendData F hV d, (targetHom F (hI _) hy).obj fy,
    (targetHom F (hI _) hx).obj fx, (targetHom F hu (hI _)).obj ju,
    (isInvertible_targetHom F _ _ hl).of_iso (nonempty_leftZigzagTargetIso F hV d).some,
    (isInvertible_targetHom F _ _ hr).of_iso (nonempty_rightZigzagTargetIso F hV d).some,
    isInvertible_targetHom F _ _ hfy, isInvertible_targetHom F _ _ hfx,
    isInvertible_targetHom F _ _ hju, ⟨?_⟩⟩
  let T := tensorTargetIso F (pairYX' W) w (pairYX' V) w'
    (targetMap_obj_ofFun F hV _) hw (hI _) (hI _) (hI _) hy hx hm
  exact (targetHom F (hI ![0, 0, 0, 1, 1, 0]) (hI ![0, 0, 0, 0, 0, 0])).mapIso k ≪≫
    (targetHomCompNat F (hI ![0, 0, 0, 1, 1, 0]) hm (hI ![0, 0, 0, 0, 0, 0])).app
      ((TensorObj.tensor (pairYX' W) w).obj (fy, fx), ev ≫ ju) ≪≫
    Bicategory.whiskerRightIso (T.app (fy, fx)) _ ≪≫
    Bicategory.whiskerLeftIso _
      ((targetHomCompNat F hm hu (hI ![0, 0, 0, 0, 0, 0])).app (ev, ju) ≪≫
        Bicategory.whiskerRightIso i _)

/-- **Bending before the image of an elbow is an equivalence**: the elbow is an evaluation beside
an invertible strand, as in `IsEvaluation.isEquivalence_bendBefore`. -/
theorem isEquivalence_bendBefore_targetHom {p : TensorObj hC y x m} {ev : m ⟶ u}
    (h : IsEvaluation p ev) {s t b q₀ q o : LabelBicat hC oneLabel} (w : TensorObj hC s x t)
    (v : TensorObj hC q₀ x q) {pB : TensorObj hC b y q₀} {pBm : TensorObj hC b m q}
    {pbo : TensorObj hC o u o} {z : TripleObj hC b y x}
    (hz : TripleObj.Bracketing z pB v p pBm) {jb : b ⟶ o} (hjb : IsInvertible jb) {k : q ⟶ o}
    (hk : k ≅ (TensorObj.tensor pBm pbo).obj (jb, ev)) :
    (TensorObj.bendBefore (targetTensor (hC' := hC') F w) (targetTensor F v)
      ((targetHom F rfl rfl).obj k)).IsEquivalence := by
  let z' : TripleObj hC' ((targetMap hC hC' F oneLabel).obj b)
      ((targetMap hC hC' F oneLabel).obj y) ((targetMap hC hC' F oneLabel).obj x) :=
    ⟨(targetMap hC hC' F threeLabel).obj z.triple,
      (labelMap_obj_targetMap F headLabel z.triple).trans (congrArg _ z.head_eq),
      (labelMap_obj_targetMap F midLabel z.triple).trans (congrArg _ z.mid_eq),
      (labelMap_obj_targetMap F lastLabel z.triple).trans (congrArg _ z.last_eq)⟩
  have hz' : TripleObj.Bracketing z' (targetTensor F pB) (targetTensor F v) (targetTensor F p)
      (targetTensor F pBm) :=
    ⟨(labelMap_obj_targetMap F headPair z.triple).trans (congrArg _ hz.left),
      (labelMap_obj_targetMap F foldHead z.triple).trans (congrArg _ hz.outerLeft),
      (labelMap_obj_targetMap F lastPair z.triple).trans (congrArg _ hz.right),
      (labelMap_obj_targetMap F foldLast z.triple).trans (congrArg _ hz.outerRight)⟩
  exact (isEvaluation_targetHom F p (targetTensor F p) rfl rfl rfl rfl rfl (Iso.refl _)
    h).isEquivalence_bendBefore _ _ hz' (pbo := targetTensor F pbo)
      (isInvertible_targetHom F rfl rfl hjb)
      ((targetHom F rfl rfl).mapIso hk ≪≫
        (tensorTargetIso F pBm pbo (targetTensor F pBm) (targetTensor F pbo)
          rfl rfl rfl rfl rfl rfl rfl rfl).app (jb, ev))

end FusionFieldTheory.Extension
