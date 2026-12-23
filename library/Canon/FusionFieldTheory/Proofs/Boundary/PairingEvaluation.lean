/-
Exact pairings of classes of 1-morphisms are evaluations.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.LabelClasses
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Exact pairings are evaluations

In the symmetric monoidal homotopy category of a target, named pairs are tensor products and the
tensor product of 1-morphisms between named pairs has the class of the tensor product of classes.
So a 1-morphism out of a named pair whose class is the evaluation of an exact pairing of the two
components is an evaluation: the point over six labels with these components has two invertible
zigzags.

## Main results

* `FusionFieldTheory.LabelClasses.cls_tensor`: the class of a tensor product.
* `FusionFieldTheory.LabelClasses.pairTensorIso_swap`: the exchanged pair.
* `FusionFieldTheory.LabelClasses.leftZigzag_eq`, `rightZigzag_eq`: zigzags in folds.
* `FusionFieldTheory.LabelClasses.isEvaluation_of_exactPairing`
-/

universe v u

open CategoryTheory HigherCat MonoidalCategory
open CobordismLow.DimensionTwo.DualPart
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.LabelClasses

section Zigzags

variable {P : SegalGamma ⥤ Cat.{v, u}} (hP : SegalDiagram P) {m : ℕ} {V : gammaLevel P m}
  {X Y : gammaLevel P 1} {x y x' y' xy yx xy' t : @Quiver.Hom SegalGamma _ m (1 : ℕ)}

/-- A morphism beside a morphism between two folds, in images of one object. -/
theorem fold_comp_inv_fold {a b c a' b' c' : @Quiver.Hom SegalGamma _ m (1 : ℕ)}
    (s : GammaSplit a b c) (s' : GammaSplit a' b' c') {p q p' q' : gammaLevel P 1}
    (i : p ⟶ (gammaPr P a).obj V) (j : q ⟶ (gammaPr P b).obj V)
    (f : (gammaPr P a).obj V ⟶ (gammaPr P a').obj V)
    (g : (gammaPr P b).obj V ⟶ (gammaPr P b').obj V)
    (i' : p' ⟶ (gammaPr P a').obj V) (j' : q' ⟶ (gammaPr P b').obj V) (φ : p ⟶ p') (ψ : q ⟶ q')
    (hf : i ≫ f = φ ≫ i') (hg : j ≫ g = ψ ≫ j') :
    hP.fold s i j ≫ (hP.foldIso (W := V) s (Iso.refl _) (Iso.refl _)).inv ≫
        hP.tensorFunctor.map (CategoryTheory.Prod.mkHom f g) ≫
          (hP.foldIso (W := V) s' (Iso.refl _) (Iso.refl _)).hom =
      hP.tensorFunctor.map (CategoryTheory.Prod.mkHom φ ψ) ≫ hP.fold s' i' j' := by
  have e : hP.fold s i j = hP.tensorFunctor.map (CategoryTheory.Prod.mkHom i j) ≫
      (hP.foldIso (W := V) s (Iso.refl _) (Iso.refl _)).hom := by
    simp [SegalDiagram.foldIso, hP.map_comp_fold]
  rw [e, Category.assoc, Iso.hom_inv_id_assoc]
  simp only [SegalDiagram.foldIso, asIso_hom, Iso.refl_hom]
  rw [hP.map_comp_fold, hP.map_comp_fold, hP.map_comp_fold, Category.comp_id, Category.comp_id,
    hf, hg]

/-- **The zigzag at the first object, in folds.** -/
theorem leftZigzag_eq (s₀ : GammaSplit (gammaToZero m ≫ gammaFromZero) x' x')
    (s₁ : GammaSplit xy x' t) (s₂ : GammaSplit x yx t)
    (s₃ : GammaSplit x (gammaToZero m ≫ gammaFromZero) x) (sxy : GammaSplit x y xy)
    (syx : GammaSplit y x' yx) (jx : X ≅ (gammaPr P x).obj V) (jy : Y ≅ (gammaPr P y).obj V)
    (jx' : X ≅ (gammaPr P x').obj V) :
    letI := hP.monoidalCategory
    ∀ (η : 𝟙_ (gammaLevel P 1) ⟶ X ⊗ Y) (ε : Y ⊗ X ⟶ 𝟙_ (gammaLevel P 1))
      (_ : η ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε = (λ_ X).hom ≫ (ρ_ X).inv),
      jx'.hom ≫
          ((hP.foldIso (W := V) s₀ (Iso.refl _) (Iso.refl _)).inv ≫
            hP.tensorFunctor.map (CategoryTheory.Prod.mkHom
              ((hP.baseIso V).inv ≫ η ≫ hP.fold sxy jx.hom jy.hom)
              (𝟙 ((gammaPr P x').obj V))) ≫
            (hP.foldIso (W := V) s₁ (Iso.refl _) (Iso.refl _)).hom) ≫
          ((hP.foldIso (W := V) s₂ (Iso.refl _) (Iso.refl _)).inv ≫
            hP.tensorFunctor.map (CategoryTheory.Prod.mkHom (𝟙 ((gammaPr P x).obj V))
              ((hP.foldIso syx jy jx').inv ≫ ε ≫ (hP.baseIso V).hom)) ≫
            (hP.foldIso (W := V) s₃ (Iso.refl _) (Iso.refl _)).hom) =
        jx.hom := by
  let := hP.monoidalCategory
  intro η ε h
  have c₁ := fold_comp_inv_fold hP s₀ s₁ (hP.baseIso V).hom jx'.hom
    ((hP.baseIso V).inv ≫ η ≫ hP.fold sxy jx.hom jy.hom) (𝟙 _)
    (hP.fold sxy jx.hom jy.hom) jx'.hom η (𝟙 X) (by simp) (by simp)
  have c₂ := fold_comp_inv_fold hP s₂ s₃ jx.hom (hP.fold syx jy.hom jx'.hom) (𝟙 _)
    ((hP.foldIso syx jy jx').inv ≫ ε ≫ (hP.baseIso V).hom) jx.hom (hP.baseIso V).hom (𝟙 X) ε
    (by simp) ((asIso (hP.fold syx jy.hom jx'.hom)).hom_inv_id_assoc _)
  have a₁ := hP.assocIso_fold sxy syx s₁ s₂ jx.hom jy.hom jx'.hom
  rw [← cancel_epi (λ_ X).hom]
  rw [show (λ_ X).hom ≫ jx'.hom ≫ _ = ((hP.leftIso X).hom ≫ jx'.hom) ≫ _ from
    (Category.assoc _ _ _).symm, hP.leftIso_fold s₀]
  rw [← Category.assoc, c₁, Category.assoc, ← a₁]
  simp only [Category.assoc]
  rw [c₂, ← hP.rightIso_fold s₃]
  change η ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε ≫ (ρ_ X).hom ≫ jx.hom = (λ_ X).hom ≫ jx.hom
  rw [reassoc_of% h, Iso.inv_hom_id_assoc]

/-- **The zigzag at the second object, in folds.** -/
theorem rightZigzag_eq (r₀ : GammaSplit y (gammaToZero m ≫ gammaFromZero) y)
    (r₁ : GammaSplit y xy' t) (r₂ : GammaSplit yx y' t)
    (r₃ : GammaSplit (gammaToZero m ≫ gammaFromZero) y' y') (syx : GammaSplit y x' yx)
    (sxy' : GammaSplit x' y' xy') (jy : Y ≅ (gammaPr P y).obj V)
    (jx' : X ≅ (gammaPr P x').obj V) (jy' : Y ≅ (gammaPr P y').obj V) :
    letI := hP.monoidalCategory
    ∀ (η : 𝟙_ (gammaLevel P 1) ⟶ X ⊗ Y) (ε : Y ⊗ X ⟶ 𝟙_ (gammaLevel P 1))
      (_ : Y ◁ η ≫ (α_ Y X Y).inv ≫ ε ▷ Y = (ρ_ Y).hom ≫ (λ_ Y).inv),
      jy.hom ≫
          ((hP.foldIso (W := V) r₀ (Iso.refl _) (Iso.refl _)).inv ≫
            hP.tensorFunctor.map (CategoryTheory.Prod.mkHom (𝟙 ((gammaPr P y).obj V))
              ((hP.baseIso V).inv ≫ η ≫ hP.fold sxy' jx'.hom jy'.hom)) ≫
            (hP.foldIso (W := V) r₁ (Iso.refl _) (Iso.refl _)).hom) ≫
          ((hP.foldIso (W := V) r₂ (Iso.refl _) (Iso.refl _)).inv ≫
            hP.tensorFunctor.map (CategoryTheory.Prod.mkHom
              ((hP.foldIso syx jy jx').inv ≫ ε ≫ (hP.baseIso V).hom)
              (𝟙 ((gammaPr P y').obj V))) ≫
            (hP.foldIso (W := V) r₃ (Iso.refl _) (Iso.refl _)).hom) =
        jy'.hom := by
  let := hP.monoidalCategory
  intro η ε h
  have c₁ := fold_comp_inv_fold hP r₀ r₁ jy.hom (hP.baseIso V).hom (𝟙 _)
    ((hP.baseIso V).inv ≫ η ≫ hP.fold sxy' jx'.hom jy'.hom) jy.hom
    (hP.fold sxy' jx'.hom jy'.hom) (𝟙 Y) η (by simp) (by simp)
  have c₂ := fold_comp_inv_fold hP r₂ r₃ (hP.fold syx jy.hom jx'.hom) jy'.hom
    ((hP.foldIso syx jy jx').inv ≫ ε ≫ (hP.baseIso V).hom) (𝟙 _) (hP.baseIso V).hom jy'.hom ε
    (𝟙 Y) ((asIso (hP.fold syx jy.hom jx'.hom)).hom_inv_id_assoc _) (by simp)
  have a₁ := hP.assocIso_fold syx sxy' r₂ r₁ jy.hom jx'.hom jy'.hom
  rw [← Iso.eq_inv_comp] at a₁
  rw [← cancel_epi (ρ_ Y).hom]
  rw [show (ρ_ Y).hom ≫ jy.hom ≫ _ = ((hP.rightIso Y).hom ≫ jy.hom) ≫ _ from
    (Category.assoc _ _ _).symm, hP.rightIso_fold r₀]
  rw [← Category.assoc, c₁, Category.assoc, a₁]
  simp only [Category.assoc]
  rw [c₂, ← hP.leftIso_fold r₃]
  change Y ◁ η ≫ (α_ Y X Y).inv ≫ ε ▷ Y ≫ (λ_ Y).hom ≫ jy'.hom = (ρ_ Y).hom ≫ jy'.hom
  rw [reassoc_of% h, Iso.inv_hom_id_assoc]

/-- Folding images of an object is folding at its image over two elements. -/
theorem fold_eq_fold_split {a b c : @Quiver.Hom SegalGamma _ m (1 : ℕ)} (s : GammaSplit a b c)
    {W : gammaLevel P m} {S : gammaLevel P 2} {A B Z : gammaLevel P 1}
    (hS : S = (gammaPr P s.map).obj W) (pa : (gammaPr P a).obj W = A)
    (pb : (gammaPr P b).obj W = B) (pc : (gammaPr P c).obj W = Z)
    (qa : (gammaPr P (SegalGamma.segalMorphism 2 0)).obj S = A)
    (qb : (gammaPr P (SegalGamma.segalMorphism 2 1)).obj S = B)
    (qc : (gammaPr P gammaFold).obj S = Z) :
    hP.fold s (eqToHom pa.symm) (eqToHom pb.symm) ≫ eqToHom pc =
      hP.fold SegalDiagram.split₂ (eqToHom qa.symm) (eqToHom qb.symm) ≫ eqToHom qc := by
  subst hS pa pb pc
  rw [eqToHom_refl, eqToHom_refl, eqToHom_refl, Category.comp_id]
  have h := hP.fold_comp (W := W) SegalDiagram.split₂ s.map s.fst_eq s.snd_eq s.fold_eq s
    (𝟙 _) (𝟙 _)
  simp only [SegalDiagram.cmp, Iso.app_hom, eqToIso.hom, eqToHom_app, Category.id_comp] at h
  rw [← h, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

end Zigzags

section Pairs

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  (hP : SegalDiagram (diagram hC)) {a b c a' b' c' : LabelBicat hC oneLabel}

/-- A named pair as the tensor product of its components. -/
def pairTensorIso (w : TensorObj hC a b c) :
    hP.tensorFunctor.obj (lbl hC a, lbl hC b) ≅ lbl hC c :=
  hP.foldIso (W := lbl hC w.pair) SegalDiagram.split₂
      (eqToIso (pr_lbl (SegalGamma.segalMorphism 2 0) w.fst_eq).symm)
      (eqToIso (pr_lbl (SegalGamma.segalMorphism 2 1) w.snd_eq).symm) ≪≫
    eqToIso (pr_lbl gammaFold w.fold_eq)

/-- **The class of a tensor product of 1-morphisms.** -/
theorem cls_tensor (w : TensorObj hC a b c) (w' : TensorObj hC a' b' c') (f : a ⟶ a')
    (g : b ⟶ b') : cls hC ((TensorObj.tensor w w').obj (f, g)) =
      (pairTensorIso hP w).inv ≫
        hP.tensorFunctor.map (CategoryTheory.Prod.mkHom (cls hC f) (cls hC g)) ≫
          (pairTensorIso hP w').hom := by
  let h := (TensorObj.pairFun w w').objPreimage (f, g)
  let i : (TensorObj.pairFun w w').obj h ≅ (f, g) :=
    (TensorObj.pairFun w w').objObjPreimageIso (f, g)
  have e : cls hC ((TensorObj.tensor w w').obj (f, g)) =
      cls hC ((labelHom hC gammaFold w.fold_eq w'.fold_eq).obj h) :=
    cls_congr ((TensorObj.tensor w w').mapIso i.symm ≪≫ (TensorObj.pairIso w w').app h)
  have ef : cls hC f = cls hC ((labelHom hC fstLabel w.fst_eq w'.fst_eq).obj h) :=
    cls_congr ((CategoryTheory.Prod.fst _ _).mapIso i).symm
  have eg : cls hC g = cls hC ((labelHom hC sndLabel w.snd_eq w'.snd_eq).obj h) :=
    cls_congr ((CategoryTheory.Prod.snd _ _).mapIso i).symm
  have m₀ := map_cls (SegalGamma.segalMorphism 2 0) w.fst_eq w'.fst_eq h
  have m₁ := map_cls (SegalGamma.segalMorphism 2 1) w.snd_eq w'.snd_eq h
  have m₂ := map_cls gammaFold w.fold_eq w'.fold_eq h
  have n₀ : eqToHom (pr_lbl (SegalGamma.segalMorphism 2 0) w.fst_eq).symm ≫
      (gammaPr (diagram hC) (SegalGamma.segalMorphism 2 0)).map (cls hC h) =
        cls hC f ≫ eqToHom (pr_lbl (SegalGamma.segalMorphism 2 0) w'.fst_eq).symm := by
    rw [m₀, ef, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have n₁ : eqToHom (pr_lbl (SegalGamma.segalMorphism 2 1) w.snd_eq).symm ≫
      (gammaPr (diagram hC) (SegalGamma.segalMorphism 2 1)).map (cls hC h) =
        cls hC g ≫ eqToHom (pr_lbl (SegalGamma.segalMorphism 2 1) w'.snd_eq).symm := by
    rw [m₁, eg, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [e, Iso.eq_inv_comp]
  simp only [pairTensorIso, Iso.trans_hom, SegalDiagram.foldIso, asIso_hom, eqToIso.hom,
    Category.assoc]
  rw [← Category.assoc (hP.tensorFunctor.map _), hP.map_comp_fold, ← n₀, ← n₁,
    ← hP.fold_comp_map, Category.assoc]
  refine congrArg (hP.fold _ _ _ ≫ ·) ?_
  rw [m₂, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

/-- The tensor product of two images of a point over six labels is the fold at the point. -/
theorem foldIso_pairAt (W : LabelBicat hC sixLabel) {v : Fin 6 → Fin 3}
    {va vb vc : Fin 6 → Fin 2} (ea : SegalGamma.ofFun v ≫ fstLabel = SegalGamma.ofFun va)
    (eb : SegalGamma.ofFun v ≫ sndLabel = SegalGamma.ofFun vb)
    (ec : SegalGamma.ofFun v ≫ gammaFold = SegalGamma.ofFun vc) :
    hP.foldIso (W := lbl hC W) ⟨SegalGamma.ofFun v, ea, eb, ec⟩ (Iso.refl _) (Iso.refl _) =
      pairTensorIso hP (pairAt W v ea eb ec :
        TensorObj hC (img W va) (img W vb) (img W vc)) := by
  have h := fold_eq_fold_split hP ⟨SegalGamma.ofFun v, ea, eb, ec⟩ (W := lbl hC W)
    (pr_lbl (SegalGamma.ofFun v) rfl).symm (pr_lbl (SegalGamma.ofFun va) rfl)
    (pr_lbl (SegalGamma.ofFun vb) rfl) (pr_lbl (SegalGamma.ofFun vc) rfl)
    (pr_lbl (SegalGamma.segalMorphism 2 0) (pairAt W v ea eb ec :
      TensorObj hC (img W va) (img W vb) (img W vc)).fst_eq)
    (pr_lbl (SegalGamma.segalMorphism 2 1) (pairAt W v ea eb ec :
      TensorObj hC (img W va) (img W vb) (img W vc)).snd_eq)
    (pr_lbl gammaFold (pairAt W v ea eb ec :
      TensorObj hC (img W va) (img W vb) (img W vc)).fold_eq)
  exact Iso.ext ((Category.comp_id _).symm.trans h)

/-- The exchanged pair is the tensor product after the exchange. -/
theorem pairTensorIso_swap (w : TensorObj hC a b c) :
    (pairTensorIso hP w.swap).hom =
      (hP.braidIso (lbl hC b) (lbl hC a)).hom ≫ (pairTensorIso hP w).hom := by
  have ea : TensorObj.swapLabel ≫ fstLabel = SegalGamma.segalMorphism 2 1 :=
    SegalGamma.hom_ext (by decide +revert)
  have eb : TensorObj.swapLabel ≫ sndLabel = SegalGamma.segalMorphism 2 0 :=
    SegalGamma.hom_ext (by decide +revert)
  have ec : TensorObj.swapLabel ≫ gammaFold = gammaFold := SegalGamma.hom_ext (by decide +revert)
  have h := hP.fold_comp (W := lbl hC w.pair) SegalDiagram.split₂ TensorObj.swapLabel ea eb ec
    SegalDiagram.split₂.symm
    (eqToHom (pr_lbl (SegalGamma.segalMorphism 2 1) w.snd_eq).symm)
    (eqToHom (pr_lbl (SegalGamma.segalMorphism 2 0) w.fst_eq).symm)
  rw [← hP.braidIso_fold SegalDiagram.split₂.symm SegalDiagram.split₂] at h
  simp only [SegalDiagram.cmp, Iso.app_hom, eqToIso.hom, eqToHom_app, eqToHom_trans,
    Category.assoc] at h
  simp only [pairTensorIso, Iso.trans_hom, SegalDiagram.foldIso, asIso_hom, eqToIso.hom]
  refine (congrArg (· ≫ _) h.symm).trans ?_
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans ?_)
  exact congrArg (fun t => _ ≫ _ ≫ t) (eqToHom_trans _ _)

end Pairs

section Evaluation

/-- An evaluation moved along isomorphisms of the two factors and of the target. -/
theorem move_evaluation {D : Type*} [Category D] (F : D × D ⥤ D) {x y x' y' m m' e u e' : D}
    (j : x ≅ x') (j' : y ≅ y') (t : F.obj (x, y) ≅ m') (T' : F.obj (x', y') ≅ m')
    (T : F.obj (x, y) ≅ m) (ht : t.hom = F.map (CategoryTheory.Prod.mkHom j.hom j'.hom) ≫ T'.hom)
    (ε : F.obj (x, y) ⟶ e) (υ : e ≅ u) (β : e ⟶ e') :
    t.inv ≫ ε ≫ β = (T'.inv ≫ F.map (CategoryTheory.Prod.mkHom j.inv j'.inv) ≫ T.hom) ≫
      (T.inv ≫ ε ≫ υ.hom) ≫ υ.inv ≫ β := by
  obtain rfl : t = F.mapIso (Iso.prod j j') ≪≫ T' := Iso.ext ht
  simp

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  (hP : SegalDiagram (diagram hC))

/-- An object of the homotopy category over six labels with given components has these. -/
def componentIso {X : Fin 6 → gammaLevel (diagram hC) 1} (i : Fin 6) (v : Fin 6 → Fin 2)
    (e : SegalGamma.segalMorphism 6 i = SegalGamma.ofFun v) :
    X i ≅ (gammaPr (diagram hC) (SegalGamma.ofFun v)).obj (hP.lift X) :=
  hP.liftIso X i ≪≫ eqToIso (congrArg (fun t => (gammaPr (diagram hC) t).obj (hP.lift X)) e)

/-- **Exact pairings are evaluations.** A 1-morphism out of a named pair whose class is the
evaluation of an exact pairing of its components, up to the unit, is an evaluation. -/
theorem isEvaluation_of_exactPairing {x y m u : LabelBicat hC oneLabel} (w : TensorObj hC y x m)
    (ev : m ⟶ u)
    (h : letI := hP.monoidalCategory
      ∃ (p : ExactPairing (lbl hC x) (lbl hC y))
        (υ : 𝟙_ (gammaLevel (diagram hC) 1) ≅ lbl hC u),
        cls hC ev = (pairTensorIso hP w).inv ≫ p.evaluation' ≫ υ.hom) :
    IsEvaluation w ev := by
  let := hP.monoidalCategory
  obtain ⟨p, υ, hev⟩ := h
  let Z := ![lbl hC x, lbl hC y, lbl hC x, lbl hC y, lbl hC x, lbl hC y]
  have h₀ : gammaToZero 6 ≫ gammaFromZero = SegalGamma.ofFun (m' := 1) ![0, 0, 0, 0, 0, 0] :=
    SegalGamma.hom_ext (by decide)
  obtain ⟨W, ⟨jx⟩, ⟨jy⟩, ⟨jx'⟩, ⟨jy'⟩⟩ : ∃ W : LabelBicat hC sixLabel,
      Nonempty (lbl hC x ≅ lbl hC (imgX W)) ∧ Nonempty (lbl hC y ≅ lbl hC (imgY W)) ∧
        Nonempty (lbl hC x ≅ lbl hC (imgX' W)) ∧ Nonempty (lbl hC y ≅ lbl hC (imgY' W)) :=
    ⟨(hP.lift Z).as,
      ⟨componentIso hP (X := Z) 2 ![0, 0, 1, 0, 0, 0] (SegalGamma.hom_ext (by decide))⟩,
      ⟨componentIso hP (X := Z) 3 ![0, 0, 0, 1, 0, 0] (SegalGamma.hom_ext (by decide))⟩,
      ⟨componentIso hP (X := Z) 4 ![0, 0, 0, 0, 1, 0] (SegalGamma.hom_ext (by decide))⟩,
      ⟨componentIso hP (X := Z) 5 ![0, 0, 0, 0, 0, 1] (SegalGamma.hom_ext (by decide))⟩⟩
  obtain ⟨β, hβ⟩ : ∃ β : 𝟙_ (gammaLevel (diagram hC) 1) ≅ lbl hC (imgU W),
      β.hom = (hP.baseIso (lbl hC W)).hom ≫
        eqToHom (congrArg (fun t => (gammaPr (diagram hC) t).obj (lbl hC W)) h₀) :=
    ⟨hP.baseIso (lbl hC W) ≪≫
      eqToIso (congrArg (fun t => (gammaPr (diagram hC) t).obj (lbl hC W)) h₀), rfl⟩
  have wxy : GammaSplit (SegalGamma.ofFun ![0, 0, 1, 0, 0, 0])
      (SegalGamma.ofFun ![0, 0, 0, 1, 0, 0]) (SegalGamma.ofFun ![0, 0, 1, 1, 0, 0]) :=
    GammaSplit.ofValues (by decide)
  let wyx : GammaSplit (SegalGamma.ofFun ![0, 0, 0, 1, 0, 0])
      (SegalGamma.ofFun ![0, 0, 0, 0, 1, 0]) (SegalGamma.ofFun ![0, 0, 0, 1, 1, 0]) :=
    ⟨SegalGamma.ofFun ![0, 0, 0, 1, 2, 0], SegalGamma.hom_ext (by decide),
      SegalGamma.hom_ext (by decide), SegalGamma.hom_ext (by decide)⟩
  have wxy' : GammaSplit (SegalGamma.ofFun ![0, 0, 0, 0, 1, 0])
      (SegalGamma.ofFun ![0, 0, 0, 0, 0, 1]) (SegalGamma.ofFun ![0, 0, 0, 0, 1, 1]) :=
    GammaSplit.ofValues (by decide)
  let t₁₂ := hP.foldIso (W := lbl hC W) wyx jy jx'
  obtain ⟨coev, hcoev⟩ := exists_cls_eq (x := imgU W) (y := img W ![0, 0, 1, 1, 0, 0])
    (β.inv ≫ p.coevaluation' ≫ hP.fold (W := lbl hC W) wxy jx.hom jy.hom)
  obtain ⟨evW, hevW⟩ := exists_cls_eq (x := img W ![0, 0, 0, 1, 1, 0]) (y := imgU W)
    (t₁₂.inv ≫ p.evaluation' ≫ β.hom)
  obtain ⟨coev', hcoev'⟩ := exists_cls_eq (x := imgU W) (y := img W ![0, 0, 0, 0, 1, 1])
    (β.inv ≫ p.coevaluation' ≫ hP.fold (W := lbl hC W) wxy' jx'.hom jy'.hom)
  obtain ⟨d, hc₁, he, hc₂⟩ : ∃ d : BendData W,
      cls hC d.coev = β.inv ≫ p.coevaluation' ≫ hP.fold (W := lbl hC W) wxy jx.hom jy.hom ∧
        cls hC d.ev = t₁₂.inv ≫ p.evaluation' ≫ β.hom ∧
        cls hC d.coev' =
          β.inv ≫ p.coevaluation' ≫ hP.fold (W := lbl hC W) wxy' jx'.hom jy'.hom :=
    ⟨⟨coev, evW, coev'⟩, hcoev, hevW, hcoev'⟩
  have hl : jx'.hom ≫ cls hC d.leftZigzag = jx.hom := by
    rw [BendData.leftZigzag, cls_comp, BendData.coevSide, BendData.evSide]
    rw [cls_tensor hP, cls_tensor hP, pairUX', pairXYWithX', pairXWithYX', pairXU,
      ← foldIso_pairAt hP W, ← foldIso_pairAt hP W, ← foldIso_pairAt hP W, ← foldIso_pairAt hP W]
    have key : ∀ {z : @Quiver.Hom SegalGamma _ (6 : ℕ) (1 : ℕ)}
        (hz : gammaToZero 6 ≫ gammaFromZero = z)
        (s₀ : GammaSplit z (SegalGamma.ofFun ![0, 0, 0, 0, 1, 0])
          (SegalGamma.ofFun ![0, 0, 0, 0, 1, 0]))
        (s₁ : GammaSplit (SegalGamma.ofFun ![0, 0, 1, 1, 0, 0])
          (SegalGamma.ofFun ![0, 0, 0, 0, 1, 0]) (SegalGamma.ofFun ![0, 0, 1, 1, 1, 0]))
        (s₂ : GammaSplit (SegalGamma.ofFun ![0, 0, 1, 0, 0, 0])
          (SegalGamma.ofFun ![0, 0, 0, 1, 1, 0]) (SegalGamma.ofFun ![0, 0, 1, 1, 1, 0]))
        (s₃ : GammaSplit (SegalGamma.ofFun ![0, 0, 1, 0, 0, 0]) z
          (SegalGamma.ofFun ![0, 0, 1, 0, 0, 0]))
        (β' : 𝟙_ (gammaLevel (diagram hC) 1) ≅ (gammaPr (diagram hC) z).obj (lbl hC W)),
        β'.hom = (hP.baseIso (lbl hC W)).hom ≫
          eqToHom (congrArg (fun t => (gammaPr (diagram hC) t).obj (lbl hC W)) hz) → ∀ A B,
        A = β'.inv ≫ p.coevaluation' ≫ hP.fold (W := lbl hC W) wxy jx.hom jy.hom →
        B = (hP.foldIso (W := lbl hC W) wyx jy jx').inv ≫ p.evaluation' ≫ β'.hom →
        jx'.hom ≫ ((hP.foldIso (W := lbl hC W) s₀ (Iso.refl _) (Iso.refl _)).inv ≫
            hP.tensorFunctor.map (CategoryTheory.Prod.mkHom A
              (𝟙 ((gammaPr (diagram hC) (SegalGamma.ofFun ![0, 0, 0, 0, 1, 0])).obj (lbl hC W)))) ≫
            (hP.foldIso (W := lbl hC W) s₁ (Iso.refl _) (Iso.refl _)).hom) ≫
          ((hP.foldIso (W := lbl hC W) s₂ (Iso.refl _) (Iso.refl _)).inv ≫
            hP.tensorFunctor.map (CategoryTheory.Prod.mkHom
              (𝟙 ((gammaPr (diagram hC) (SegalGamma.ofFun ![0, 0, 1, 0, 0, 0])).obj (lbl hC W)))
              B) ≫
            (hP.foldIso (W := lbl hC W) s₃ (Iso.refl _) (Iso.refl _)).hom) = jx.hom := by
      intro z hz s₀ s₁ s₂ s₃ β' hβ A B hA hB
      subst hz hA hB
      obtain rfl : β' = hP.baseIso (lbl hC W) := Iso.ext (by simpa using hβ)
      exact leftZigzag_eq hP s₀ s₁ s₂ s₃ wxy wyx jx jy jx' _ _ p.evaluation_coevaluation'
    exact key h₀ _ _ _ _ β hβ _ _ hc₁ he
  have hr : jy.hom ≫ cls hC d.rightZigzag = jy'.hom := by
    rw [BendData.rightZigzag, cls_comp, cls_tensor hP, cls_tensor hP, pairYU, pairYWithX'Y',
      pairYX'WithY', pairUY', ← foldIso_pairAt hP W, ← foldIso_pairAt hP W,
      ← foldIso_pairAt hP W, ← foldIso_pairAt hP W]
    have key : ∀ {z : @Quiver.Hom SegalGamma _ (6 : ℕ) (1 : ℕ)}
        (hz : gammaToZero 6 ≫ gammaFromZero = z)
        (r₀ : GammaSplit (SegalGamma.ofFun ![0, 0, 0, 1, 0, 0]) z
          (SegalGamma.ofFun ![0, 0, 0, 1, 0, 0]))
        (r₁ : GammaSplit (SegalGamma.ofFun ![0, 0, 0, 1, 0, 0])
          (SegalGamma.ofFun ![0, 0, 0, 0, 1, 1]) (SegalGamma.ofFun ![0, 0, 0, 1, 1, 1]))
        (r₂ : GammaSplit (SegalGamma.ofFun ![0, 0, 0, 1, 1, 0])
          (SegalGamma.ofFun ![0, 0, 0, 0, 0, 1]) (SegalGamma.ofFun ![0, 0, 0, 1, 1, 1]))
        (r₃ : GammaSplit z (SegalGamma.ofFun ![0, 0, 0, 0, 0, 1])
          (SegalGamma.ofFun ![0, 0, 0, 0, 0, 1]))
        (β' : 𝟙_ (gammaLevel (diagram hC) 1) ≅ (gammaPr (diagram hC) z).obj (lbl hC W)),
        β'.hom = (hP.baseIso (lbl hC W)).hom ≫
          eqToHom (congrArg (fun t => (gammaPr (diagram hC) t).obj (lbl hC W)) hz) → ∀ A B,
        A = β'.inv ≫ p.coevaluation' ≫ hP.fold (W := lbl hC W) wxy' jx'.hom jy'.hom →
        B = (hP.foldIso (W := lbl hC W) wyx jy jx').inv ≫ p.evaluation' ≫ β'.hom →
        jy.hom ≫ ((hP.foldIso (W := lbl hC W) r₀ (Iso.refl _) (Iso.refl _)).inv ≫
            hP.tensorFunctor.map (CategoryTheory.Prod.mkHom
              (𝟙 ((gammaPr (diagram hC) (SegalGamma.ofFun ![0, 0, 0, 1, 0, 0])).obj (lbl hC W)))
              A) ≫
            (hP.foldIso (W := lbl hC W) r₁ (Iso.refl _) (Iso.refl _)).hom) ≫
          ((hP.foldIso (W := lbl hC W) r₂ (Iso.refl _) (Iso.refl _)).inv ≫
            hP.tensorFunctor.map (CategoryTheory.Prod.mkHom
              B (𝟙 ((gammaPr (diagram hC)
                (SegalGamma.ofFun ![0, 0, 0, 0, 0, 1])).obj (lbl hC W)))) ≫
            (hP.foldIso (W := lbl hC W) r₃ (Iso.refl _) (Iso.refl _)).hom) = jy'.hom := by
      intro z hz r₀ r₁ r₂ r₃ β' hβ A B hA hB
      subst hz hA hB
      obtain rfl : β' = hP.baseIso (lbl hC W) := Iso.ext (by simpa using hβ)
      exact rightZigzag_eq hP r₀ r₁ r₂ r₃ wyx wxy' jy jx' jy' _ _ p.coevaluation_evaluation'
    exact key h₀ _ _ _ _ β hβ _ _ hc₂ he
  have hdl : IsInvertible d.leftZigzag := isInvertible_of_isIso_cls <| by
    rw [(Iso.eq_inv_comp jx').2 hl]
    infer_instance
  have hdr : IsInvertible d.rightZigzag := isInvertible_of_isIso_cls <| by
    rw [(Iso.eq_inv_comp jy).2 hr]
    infer_instance
  obtain ⟨fy, hfy⟩ := exists_cls_eq (x := imgY W) (y := y) jy.inv
  obtain ⟨fx, hfx⟩ := exists_cls_eq (x := imgX' W) (y := x) jx'.inv
  obtain ⟨ju, hju⟩ := exists_cls_eq (x := u) (y := imgU W) (υ.inv ≫ β.hom)
  have key : cls hC d.ev =
      cls hC ((TensorObj.tensor (pairYX' W) w).obj (fy, fx) ≫ ev ≫ ju) := by
    refine he.trans (Eq.trans ?_ ((cls_comp _ _).trans (congrArg₂ (· ≫ ·) (cls_tensor hP _ _ _ _)
      (cls_comp _ _))).symm)
    rw [hev, hju, hfy, hfx]
    have e : t₁₂.hom = hP.tensorFunctor.map (CategoryTheory.Prod.mkHom jy.hom jx'.hom) ≫
        (pairTensorIso hP (pairYX' W)).hom := by
      refine Eq.trans ?_ (congrArg (fun t : _ ≅ _ => _ ≫ t.hom)
        (foldIso_pairAt hP W wyx.fst_eq wyx.snd_eq wyx.fold_eq))
      exact (congrArg₂ (hP.fold wyx) (Category.comp_id jy.hom).symm
        (Category.comp_id jx'.hom).symm).trans (hP.map_comp_fold _ _ _ _ _).symm
    exact move_evaluation hP.tensorFunctor jy jx' t₁₂ (pairTensorIso hP (pairYX' W))
      (pairTensorIso hP w) e p.evaluation' υ β.hom
  exact (d.isEvaluation hdl hdr).of_iso w
    (isInvertible_of_isIso_cls (by rw [hfy]; infer_instance))
    (isInvertible_of_isIso_cls (by rw [hfx]; infer_instance))
    (isInvertible_of_isIso_cls (by rw [hju]; infer_instance))
    (nonempty_iso_of_cls_eq key).some

end Evaluation

end FusionFieldTheory.LabelClasses
