/-
Zigzag cells under the units as zigzags of the monoidal category of objects under the units.
-/
import Canon.FusionFieldTheory.Proofs.Boundary.SnakeHalves
import Canon.FusionFieldTheory.Proofs.LaxCoslice.TensorAssociativity

/-!
# Zigzags under the units

The unitors of the monoidal category of objects under the units are, along the comparisons of
tensor products, the cells by which tensoring with the unit changes nothing. So the two triangles
of a square of a coevaluation and a square of an evaluation compose to the zigzag of their arrows
into and out of the tensor products.

## Main definitions and results

* `FusionFieldTheory.UnderUnits.unitBaseIso`: the unit is the identity of the unit.
* `FusionFieldTheory.UnderUnits.leftUnitor_eq`, `rightUnitor_eq`: **the unitors.**
* `FusionFieldTheory.UnderUnits.coevaluationArrow`, `evaluationArrow`: the arrows of two squares.
* `FusionFieldTheory.UnderUnits.zigzag_eq`, `zigzag_eq_id`: **the zigzag.**
-/

universe u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart MonoidalCategory
open FusionFieldTheory.BicatCoslice (adjustHom tensorHom)
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.UnderUnits

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {U : ∀ m : SegalGamma, LabelBicat hC m}
  (hU : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m')

/-- An object under the unit over one label, in the category of the diagram. -/
abbrev point {x : LabelBicat hC oneLabel} (u : U oneLabel ⟶ x) : gammaLevel (diagram hU) 1 :=
  (⟨x, u⟩ : BicatCoslice (U oneLabel))

/-- The splitting of one label with nothing before it. -/
def splitInr : GammaSplit unitLabel (𝟙 oneLabel) (𝟙 oneLabel) :=
  ⟨inrLabel, SegalGamma.hom_ext (by decide +revert), SegalGamma.hom_ext (by decide +revert),
    SegalGamma.hom_ext (by decide +revert)⟩

/-- The splitting of one label with nothing after it. -/
def splitInl : GammaSplit (𝟙 oneLabel) unitLabel (𝟙 oneLabel) :=
  ⟨inlLabel, SegalGamma.hom_ext (by decide +revert), SegalGamma.hom_ext (by decide +revert),
    SegalGamma.hom_ext (by decide +revert)⟩

/-- The monoidal unit is the identity of the unit. -/
def unitBaseIso : 𝟙_ (gammaLevel (diagram hU) 1) ≅
    (base (U := U) oneLabel : gammaLevel (diagram hU) 1) :=
  (segalDiagram hU).baseIso (base (U := U) oneLabel) ≪≫
    (readingIso hU (gammaToZero 1 ≫ gammaFromZero) (hU _) (labelHomId hC _ (hU _))).symm

/-- Isomorphisms out of the identity of the unit are unique. -/
theorem unitBaseIso_comp_eq {X : gammaLevel (diagram hU) 1}
    (j : (base (U := U) oneLabel : gammaLevel (diagram hU) 1) ≅ X)
    (k : 𝟙_ (gammaLevel (diagram hU) 1) ≅ X) : (unitBaseIso hU).hom ≫ j.hom = k.hom :=
  BicatCoslice.tight_eq_of_isInvertible (isInvertible_hom_unitObj hU)
    (@BicatCoslice.isStrong_of_isIso _ _ _ _ _ _ (unitBaseIso hU ≪≫ j).isIso_hom).isTight
    (@BicatCoslice.isStrong_of_isIso _ _ _ _ _ _ k.isIso_hom).isTight

variable {x : LabelBicat hC oneLabel} (hx : (labelMap hC (gammaToZero 1)).obj x = U noLabel)

/-- The left unit law of the tensor product, read at the units. -/
def leftUnitCell (uz : TensorObj hC (U oneLabel) x x)
    (hz : (labelMap hC inrLabel).obj x = uz.pair) :
    TensorObj.tensorAt (unitTensor hU) uz
      ((Functor.const (U oneLabel ⟶ x)).obj (𝟙 (U oneLabel))) (𝟭 _) ≅ 𝟭 _ :=
  TensorObj.unitLeftIso (unitTensor hU) uz (hU _) hz (hU _) hx (hU _)

/-- The right unit law of the tensor product, read at the units. -/
def rightUnitCell (ux : TensorObj hC x (U oneLabel) x)
    (hxl : (labelMap hC inlLabel).obj x = ux.pair) :
    TensorObj.tensorAt (unitTensor hU) ux (𝟭 (U oneLabel ⟶ x))
      ((Functor.const _).obj (𝟙 (U oneLabel))) ≅ 𝟭 _ :=
  TensorObj.unitRightIso (unitTensor hU) ux (hU _) hxl (hU _) hx (hU _)

/-- The unit at an image along any map that forgets everything. -/
def unitImageIso {g : oneLabel ⟶ oneLabel} (e : gammaToZero 1 ≫ gammaFromZero = g)
    (W : gammaLevel (diagram hU) 1) :
    𝟙_ (gammaLevel (diagram hU) 1) ≅ (gammaPr (diagram hU) g).obj W :=
  (segalDiagram hU).baseIso W ≪≫ eqToIso (by rw [e])

/-- The left unitor at a splitting of a map that forgets everything. -/
theorem leftUnitor_fold {g a : oneLabel ⟶ oneLabel} (e : gammaToZero 1 ≫ gammaFromZero = g)
    (s : GammaSplit g a a) {W X : gammaLevel (diagram hU) 1}
    (ix : X ⟶ (gammaPr (diagram hU) a).obj W) :
    (λ_ X).hom ≫ ix = (segalDiagram hU).fold s (unitImageIso hU e W).hom ix := by
  subst e
  simp only [unitImageIso, eqToIso_refl, Iso.trans_refl]
  exact (segalDiagram hU).leftIso_fold s ix

/-- The right unitor at a splitting of a map that forgets everything. -/
theorem rightUnitor_fold {g a : oneLabel ⟶ oneLabel} (e : gammaToZero 1 ≫ gammaFromZero = g)
    (s : GammaSplit a g a) {W X : gammaLevel (diagram hU) 1}
    (ix : X ⟶ (gammaPr (diagram hU) a).obj W) :
    (ρ_ X).hom ≫ ix = (segalDiagram hU).fold s ix (unitImageIso hU e W).hom := by
  subst e
  simp only [unitImageIso, eqToIso_refl, Iso.trans_refl]
  exact (segalDiagram hU).rightIso_fold s ix

/-- **The left unitor.** -/
theorem leftUnitor_eq (uz : TensorObj hC (U oneLabel) x x)
    (hz : (labelMap hC inrLabel).obj x = uz.pair) (u : U oneLabel ⟶ x) :
    (λ_ (point hU u)).hom =
      (unitBaseIso hU).hom ▷ point hU u ≫ (tensorIso hU uz (𝟙 _) u).hom ≫
        (BicatCoslice.cellIso ((leftUnitCell hU hx uz hz).app u)).hom := by
  let hP := segalDiagram hU
  have e : gammaToZero 1 ≫ gammaFromZero = unitLabel :=
    congrArg (gammaToZero 1 ≫ ·) (SegalGamma.hom_zero_ext _ _)
  let κ₀ : (labelHom hC unitLabel (hU _) (obj_unitLabel hx (hU _))).obj u ≅ 𝟙 (U oneLabel) :=
    (unitLabelIso (hU _) hx (hU _)).app u
  let κ₁ : (labelHom hC (𝟙 oneLabel) (hU _) (obj_idLabel x)).obj u ≅ u :=
    (labelHomOfId _ x (obj_idLabel _) (obj_idLabel x)).app u
  have key := fold_readingIso hU splitInr uz hz (obj_unitLabel hx (hU _)) (obj_idLabel x)
    (obj_idLabel x) u κ₀ κ₁
  have hb := unitBaseIso_comp_eq hU (readingIso hU unitLabel (obj_unitLabel hx (hU _)) κ₀)
    (unitImageIso hU e (point hU u))
  refine (cancel_mono (readingIso hU (𝟙 oneLabel) (obj_idLabel x) κ₁).hom).1 ?_
  refine (leftUnitor_fold hU e splitInr _).trans ?_
  rw [← hb]
  refine ((congrArg₂ (hP.fold splitInr) rfl (Category.id_comp _).symm).trans
    (hP.map_comp_fold splitInr _ _ _ _).symm).trans ?_
  rw [key]
  let L := (TensorObj.labelIso (unitTensor hU) uz (g := inrLabel) splitInr.fst_eq splitInr.snd_eq
    splitInr.fold_eq (hU _) hz (hU _) (obj_unitLabel hx (hU _)) (hU _) (obj_idLabel x) (hU _)
    (obj_idLabel x)).app u
  let T := TensorObj.tensor (unitTensor hU) uz
  let hl := (leftUnitCell hU hx uz hz).app u
  have hκ : L.symm ≪≫ T.mapIso (Iso.prod κ₀ κ₁) = κ₁ ≪≫ hl.symm := by
    refine Iso.ext ?_
    change L.inv ≫ T.map (Prod.mkHom κ₀.hom κ₁.hom) =
      κ₁.hom ≫ ((κ₁.inv ≫ L.inv) ≫ T.map (Prod.mkHom κ₀.hom κ₁.hom))
    exact ((congrArg (κ₁.hom ≫ ·) (Category.assoc _ _ _)).trans
      (Iso.hom_inv_id_assoc κ₁ _)).symm
  have hr : (readingIso hU (𝟙 oneLabel) (obj_idLabel x) (κ₁ ≪≫ hl.symm)).hom =
      (BicatCoslice.cellIso hl).hom ≫ (readingIso hU (𝟙 oneLabel) (obj_idLabel x) κ₁).hom := by
    have e' : (κ₁ ≪≫ hl.symm).symm = hl ≪≫ κ₁.symm := Iso.ext rfl
    exact (congrArg (fun i => (BicatCoslice.cellIso i).hom ≫ _) e').trans
      ((congrArg (·.hom ≫ _) (BicatCoslice.cellIso_trans _ _)).trans (Category.assoc _ _ _))
  refine (congrArg (fun κ => _ ≫ _ ≫ (readingIso hU (𝟙 oneLabel) (obj_idLabel x) κ).hom) hκ).trans
    ((congrArg (fun i => _ ≫ _ ≫ i) hr).trans ?_)
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

/-- **The right unitor.** -/
theorem rightUnitor_eq (ux : TensorObj hC x (U oneLabel) x)
    (hxl : (labelMap hC inlLabel).obj x = ux.pair) (u : U oneLabel ⟶ x) :
    (ρ_ (point hU u)).hom =
      point hU u ◁ (unitBaseIso hU).hom ≫ (tensorIso hU ux u (𝟙 _)).hom ≫
        (BicatCoslice.cellIso ((rightUnitCell hU hx ux hxl).app u)).hom := by
  let hP := segalDiagram hU
  have e : gammaToZero 1 ≫ gammaFromZero = unitLabel :=
    congrArg (gammaToZero 1 ≫ ·) (SegalGamma.hom_zero_ext _ _)
  let κ₀ : (labelHom hC unitLabel (hU _) (obj_unitLabel hx (hU _))).obj u ≅ 𝟙 (U oneLabel) :=
    (unitLabelIso (hU _) hx (hU _)).app u
  let κ₁ : (labelHom hC (𝟙 oneLabel) (hU _) (obj_idLabel x)).obj u ≅ u :=
    (labelHomOfId _ x (obj_idLabel _) (obj_idLabel x)).app u
  have key := fold_readingIso hU splitInl ux hxl (obj_idLabel x) (obj_unitLabel hx (hU _))
    (obj_idLabel x) u κ₁ κ₀
  have hb := unitBaseIso_comp_eq hU (readingIso hU unitLabel (obj_unitLabel hx (hU _)) κ₀)
    (unitImageIso hU e (point hU u))
  refine (cancel_mono (readingIso hU (𝟙 oneLabel) (obj_idLabel x) κ₁).hom).1 ?_
  refine (rightUnitor_fold hU e splitInl _).trans ?_
  rw [← hb]
  refine ((congrArg₂ (hP.fold splitInl) (Category.id_comp _).symm rfl).trans
    (hP.map_comp_fold splitInl _ _ _ _).symm).trans ?_
  rw [key]
  let L := (TensorObj.labelIso (unitTensor hU) ux (g := inlLabel) splitInl.fst_eq splitInl.snd_eq
    splitInl.fold_eq (hU _) hxl (hU _) (obj_idLabel x) (hU _) (obj_unitLabel hx (hU _)) (hU _)
    (obj_idLabel x)).app u
  let T := TensorObj.tensor (unitTensor hU) ux
  let hl := (rightUnitCell hU hx ux hxl).app u
  have hκ : L.symm ≪≫ T.mapIso (Iso.prod κ₁ κ₀) = κ₁ ≪≫ hl.symm := by
    refine Iso.ext ?_
    change L.inv ≫ T.map (Prod.mkHom κ₁.hom κ₀.hom) =
      κ₁.hom ≫ ((κ₁.inv ≫ L.inv) ≫ T.map (Prod.mkHom κ₁.hom κ₀.hom))
    exact ((congrArg (κ₁.hom ≫ ·) (Category.assoc _ _ _)).trans
      (Iso.hom_inv_id_assoc κ₁ _)).symm
  have hr : (readingIso hU (𝟙 oneLabel) (obj_idLabel x) (κ₁ ≪≫ hl.symm)).hom =
      (BicatCoslice.cellIso hl).hom ≫ (readingIso hU (𝟙 oneLabel) (obj_idLabel x) κ₁).hom := by
    have e' : (κ₁ ≪≫ hl.symm).symm = hl ≪≫ κ₁.symm := Iso.ext rfl
    exact (congrArg (fun i => (BicatCoslice.cellIso i).hom ≫ _) e').trans
      ((congrArg (·.hom ≫ _) (BicatCoslice.cellIso_trans _ _)).trans (Category.assoc _ _ _))
  refine (congrArg (fun κ => _ ≫ _ ≫ (readingIso hU (𝟙 oneLabel) (obj_idLabel x) κ).hom) hκ).trans
    ((congrArg (fun i => _ ≫ _ ≫ i) hr).trans ?_)
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

section General

variable {D : Type*} [Category D] [MonoidalCategory D] {X I Q P R S : D}

/-- An arrow out of the unit put after an object, through comparisons. -/
private theorem whiskerLeft_through (i : 𝟙_ D ≅ I) {g : I ⟶ Q} (tP : P ≅ Q) {tR : X ⊗ Q ⟶ R}
    {tS : X ⊗ I ⟶ S} {h : S ⟶ R} (r : S ≅ X) {b : X ⟶ R} (h₁ : X ◁ g ≫ tR = tS ≫ h)
    (hr : (ρ_ X).hom = X ◁ i.hom ≫ tS ≫ r.hom) (hb : r.inv ≫ h = b) :
    X ◁ (i.hom ≫ g ≫ tP.inv) ≫ X ◁ tP.hom ≫ tR = (ρ_ X).hom ≫ b := by
  subst hb
  simp [hr, h₁]

/-- An arrow into the unit put before an object, through comparisons. -/
private theorem whiskerRight_through (i : 𝟙_ D ≅ I) {g : Q ⟶ I} (tP : P ≅ Q) {tR : Q ⊗ X ⟶ R}
    (tS : I ⊗ X ≅ S) {h : R ⟶ S} (l : S ≅ X) {b : R ⟶ X} (h₁ : g ▷ X ≫ tS.hom = tR ≫ h)
    (hl : (λ_ X).hom = i.hom ▷ X ≫ tS.hom ≫ l.hom) (hb : h ≫ l.hom = b) :
    (tP.hom ≫ g ≫ i.inv) ▷ X = tP.hom ▷ X ≫ tR ≫ b ≫ (λ_ X).inv := by
  subst hb
  rw [← cancel_mono (λ_ X).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hl]
  simp [reassoc_of% h₁]

/-- A zigzag from its two halves through bracketings. -/
private theorem zigzag_through {Y L : D} {η : 𝟙_ D ⟶ Y ⊗ X} {ε : X ⊗ Y ⟶ 𝟙_ D}
    (tP : Y ⊗ X ≅ P) (tR : X ⊗ P ≅ R) (tQ : X ⊗ Y ≅ Q) (tL : Q ⊗ X ≅ L) (a : L ≅ R) {b : X ⟶ R}
    {cl : L ⟶ X} {d : X ⟶ L} (h₁ : X ◁ η ≫ X ◁ tP.hom ≫ tR.hom = (ρ_ X).hom ≫ b)
    (h₂ : ε ▷ X = tQ.hom ▷ X ≫ tL.hom ≫ cl ≫ (λ_ X).inv)
    (ha : tQ.hom ▷ X ≫ tL.hom ≫ a.hom =
      (MonoidalCategoryStruct.associator X Y X).hom ≫ X ◁ tP.hom ≫ tR.hom)
    (hd : b ≫ a.inv = d) :
    X ◁ η ≫ (MonoidalCategoryStruct.associator X Y X).inv ≫ ε ▷ X =
      (ρ_ X).hom ≫ (d ≫ cl) ≫ (λ_ X).inv := by
  subst hd
  have hT : tQ.hom ▷ X ≫ tL.hom = (MonoidalCategoryStruct.associator X Y X).hom ≫
      X ◁ tP.hom ≫ tR.hom ≫ a.inv := by
    rw [← cancel_mono a.hom]
    simpa using ha
  rw [h₂, reassoc_of% hT]
  simp only [Iso.inv_hom_id_assoc]
  rw [reassoc_of% h₁]
  simp

end General

/-- The tensor product of two arrows, along the comparisons of tensor products. -/
theorem tensor_map_comp_tensorIso_eq {a b c a' b' c' : LabelBicat hC oneLabel}
    (w : TensorObj hC a b c) (w' : TensorObj hC a' b' c') {f : U oneLabel ⟶ a}
    {g : U oneLabel ⟶ b} {f' : U oneLabel ⟶ a'} {g' : U oneLabel ⟶ b'}
    (p : point hU f ⟶ point hU f') (q : point hU g ⟶ point hU g') :
    (p ⊗ₘ q) ≫ (tensorIso hU w' f' g').hom =
      (tensorIso hU w f g).hom ≫ tensorHom (unitTensor hU) w w' p q := by
  obtain ⟨θ₁, α₁, rfl⟩ := BicatCoslice.exists_homMk p
  obtain ⟨θ₂, α₂, rfl⟩ := BicatCoslice.exists_homMk q
  exact tensor_map_comp_tensorIso hU w w' f g f' g' θ₁ θ₂ α₁ α₂

variable {y q m t : LabelBicat hC oneLabel} {v : U oneLabel ⟶ y} {u : U oneLabel ⟶ x}

/-- The arrow of a square of a coevaluation, out of the unit. -/
def coevaluationArrow (wq : TensorObj hC y x q) {c : U oneLabel ⟶ q}
    (β : c ⟶ (TensorObj.tensor (unitTensor hU) wq).obj (v, u)) :
    𝟙_ (gammaLevel (diagram hU) 1) ⟶ point hU v ⊗ point hU u :=
  (unitBaseIso hU).hom ≫
    BicatCoslice.homMk (X := (⟨U oneLabel, 𝟙 _⟩ : BicatCoslice (U oneLabel)))
      (Y := ⟨q, (TensorObj.tensor (unitTensor hU) wq).obj (v, u)⟩) c
      ((Bicategory.leftUnitor c).hom ≫ β) ≫
    (tensorIso hU wq v u).inv

/-- The arrow of a square of an evaluation, into the unit. -/
def evaluationArrow (wm : TensorObj hC x y m) {ev : m ⟶ U oneLabel}
    (ε : (TensorObj.tensor (unitTensor hU) wm).obj (u, v) ≫ ev ⟶ 𝟙 (U oneLabel)) :
    point hU u ⊗ point hU v ⟶ 𝟙_ (gammaLevel (diagram hU) 1) :=
  (tensorIso hU wm u v).hom ≫
    BicatCoslice.homMk (X := (⟨m, (TensorObj.tensor (unitTensor hU) wm).obj (u, v)⟩ :
        BicatCoslice (U oneLabel))) (Y := ⟨U oneLabel, 𝟙 _⟩) ev ε ≫
    (unitBaseIso hU).inv

variable {wq : TensorObj hC y x q} {wm : TensorObj hC x y m} {wt : TensorObj hC m x t}
  {wt' : TensorObj hC x q t} {zt : TripleObj hC x y x}
  {zu : TripleObj hC (U oneLabel) (U oneLabel) (U oneLabel)}
  (hu : TripleObj.Bracketing zu (unitTensor hU) (unitTensor hU) (unitTensor hU) (unitTensor hU))
  (hzu : zu.triple = U threeLabel) (ht : TripleObj.Bracketing zt wm wt wq wt')
  {ux : TensorObj hC x (U oneLabel) x} (hxl : (labelMap hC inlLabel).obj x = ux.pair)
  {uz : TensorObj hC (U oneLabel) x x} (hz : (labelMap hC inrLabel).obj x = uz.pair)
  {c : U oneLabel ⟶ q} (β : c ⟶ (TensorObj.tensor (unitTensor hU) wq).obj (v, u))
  {ev : m ⟶ U oneLabel}
  (ε : (TensorObj.tensor (unitTensor hU) wm).obj (u, v) ≫ ev ⟶ 𝟙 (U oneLabel))

/-- The first half of the zigzag: the triangle of a boundary beside a square of the coevaluation. -/
theorem whiskerLeft_coevaluationArrow :
    point hU u ◁ coevaluationArrow hU wq β ≫ point hU u ◁ (tensorIso hU wq v u).hom ≫
        (tensorIso hU wt' u ((TensorObj.tensor (unitTensor hU) wq).obj (v, u))).hom =
      (ρ_ (point hU u)).hom ≫
        BicatCoslice.homMk (X := (⟨x, u⟩ : BicatCoslice (U oneLabel)))
          (Y := ⟨t, (TensorObj.tensor (unitTensor hU) wt').obj
            (u, (TensorObj.tensor (unitTensor hU) wq).obj (v, u))⟩)
          ((TensorObj.tensor ux wt').obj (𝟙 x, c))
          (Boundary.besideCell wt' (rightUnitCell hU hx ux hxl) β u) := by
  have h₁ : point hU u ◁ (BicatCoslice.homMk (X := (⟨U oneLabel, 𝟙 _⟩ : BicatCoslice (U oneLabel)))
      (Y := ⟨q, (TensorObj.tensor (unitTensor hU) wq).obj (v, u)⟩) c
      ((Bicategory.leftUnitor c).hom ≫ β) : point hU (𝟙 (U oneLabel)) ⟶ point hU _) ≫
        (tensorIso hU wt' u _).hom =
      (tensorIso hU ux u (𝟙 _)).hom ≫ tensorHom (unitTensor hU) ux wt' (𝟙 (point hU u)) _ :=
    (congrArg (· ≫ _) (MonoidalCategory.id_tensorHom (point hU u) _).symm).trans
      (tensor_map_comp_tensorIso_eq hU ux wt' _ _)
  have h₂ := rightUnitor_eq hU hx ux hxl u
  have h₃ := Boundary.besideCell_homMk (wt' := wt') (rightUnitCell hU hx ux hxl) β u
  have h₄ := whiskerLeft_through (D := gammaLevel (diagram hU) 1) (X := point hU u)
    (unitBaseIso hU) (tensorIso hU wq v u)
    (BicatCoslice.cellIso ((rightUnitCell hU hx ux hxl).app u)) h₁ h₂ (b := _) rfl
  refine h₄.trans (congrArg (fun b => (ρ_ (point hU u)).hom ≫ b) ?_)
  exact h₃

/-- The second half of the zigzag: the triangle of a square of the evaluation beside a boundary. -/
theorem evaluationArrow_whiskerRight :
    evaluationArrow hU wm ε ▷ point hU u =
      (tensorIso hU wm u v).hom ▷ point hU u ≫
        (tensorIso hU wt ((TensorObj.tensor (unitTensor hU) wm).obj (u, v)) u).hom ≫
          BicatCoslice.homMk
            (X := (⟨t, (TensorObj.tensor (unitTensor hU) wt).obj
              ((TensorObj.tensor (unitTensor hU) wm).obj (u, v), u)⟩ : BicatCoslice (U oneLabel)))
            (Y := ⟨x, u⟩) (Boundary.evBesideSelf wt uz ev)
            (Boundary.closedCell wt (leftUnitCell hU hx uz hz) ε u) ≫
          (λ_ (point hU u)).inv := by
  let g : point hU ((TensorObj.tensor (unitTensor hU) wm).obj (u, v)) ⟶
      point hU (𝟙 (U oneLabel)) := BicatCoslice.homMk
    (X := (⟨m, (TensorObj.tensor (unitTensor hU) wm).obj (u, v)⟩ : BicatCoslice (U oneLabel)))
    (Y := ⟨U oneLabel, 𝟙 _⟩) ev ε
  have h₁ : g ▷ point hU u ≫ (tensorIso hU uz (𝟙 _) u).hom =
      (tensorIso hU wt ((TensorObj.tensor (unitTensor hU) wm).obj (u, v)) u).hom ≫
        tensorHom (unitTensor hU) wt uz g (𝟙 (point hU u)) :=
    (congrArg (· ≫ _) (MonoidalCategory.tensorHom_id _ (point hU u)).symm).trans
      (tensor_map_comp_tensorIso_eq hU wt uz _ _)
  have h₂ := leftUnitor_eq hU hx uz hz u
  have h₃ := Boundary.closedCell_homMk (wt := wt) (leftUnitCell hU hx uz hz) ε u
  have h₄ := whiskerRight_through (D := gammaLevel (diagram hU) 1) (X := point hU u)
    (unitBaseIso hU) (tensorIso hU wm u v) (tensorIso hU uz (𝟙 _) u)
    (BicatCoslice.cellIso ((leftUnitCell hU hx uz hz).app u)) h₁ h₂ (b := _) rfl
  refine h₄.trans (congrArg (fun b => (tensorIso hU wm u v).hom ▷ point hU u ≫
    (tensorIso hU wt _ u).hom ≫ b ≫ (λ_ (point hU u)).inv) ?_)
  exact h₃

set_option maxHeartbeats 600000 in
include hu hzu ht in
/-- **The zigzag.** The zigzag of the arrows of the two squares is the composite of their
triangles. -/
theorem zigzag_eq :
    point hU u ◁ coevaluationArrow hU wq β ≫ (MonoidalCategoryStruct.associator _ _ _).inv ≫
        evaluationArrow hU wm ε ▷ point hU u =
      (ρ_ (point hU u)).hom ≫
        (BicatCoslice.homMk (X := (⟨x, u⟩ : BicatCoslice (U oneLabel)))
            (Y := ⟨t, (TensorObj.tensor (unitTensor hU) wt).obj
              ((TensorObj.tensor (unitTensor hU) wm).obj (u, v), u)⟩)
            ((TensorObj.tensor ux wt').obj (𝟙 x, c))
            (Boundary.bracketedCell hu ht (rightUnitCell hU hx ux hxl) β u) ≫
          BicatCoslice.homMk (Y := ⟨x, u⟩) (Boundary.evBesideSelf wt uz ev)
            (Boundary.closedCell wt (leftUnitCell hU hx uz hz) ε u)) ≫
        (λ_ (point hU u)).inv := by
  have ha : (tensorIso hU wm u v).hom ▷ point hU u ≫ (tensorIso hU wt _ u).hom ≫
      (BicatCoslice.cellIso ((TripleObj.assocIso hu ht).app (u, (v, u)))).hom =
      (MonoidalCategoryStruct.associator _ _ _).hom ≫ point hU u ◁ (tensorIso hU wq v u).hom ≫
        (tensorIso hU wt' u _).hom :=
    ((congrArg (· ≫ _) (MonoidalCategory.tensorHom_id _ (point hU u)).symm).trans
      (tensorIso_assoc hU hu ht hzu u v u)).trans
      (congrArg (fun i => (MonoidalCategoryStruct.associator _ _ _).hom ≫ i ≫ _)
        (MonoidalCategory.id_tensorHom (point hU u) _))
  have h := zigzag_through (D := gammaLevel (diagram hU) 1) (tensorIso hU wq v u)
    (tensorIso hU wt' u _) (tensorIso hU wm u v) (tensorIso hU wt _ u)
    (BicatCoslice.cellIso ((TripleObj.assocIso hu ht).app (u, (v, u))))
    (whiskerLeft_coevaluationArrow hU hx hxl β) (evaluationArrow_whiskerRight hU hx hz ε)
    ha (d := _) rfl
  refine h.trans (congrArg (fun d => (ρ_ (point hU u)).hom ≫ (d ≫ _) ≫ (λ_ (point hU u)).inv) ?_)
  exact BicatCoslice.homMk_comp_adjustHom _ _ _

include hu hzu ht in
/-- A zigzag under the units which is the identity gives arrows with the zigzag of a duality. -/
theorem zigzag_eq_id
    (h : BicatCoslice.homMk (X := (⟨x, u⟩ : BicatCoslice (U oneLabel)))
        (Y := ⟨t, (TensorObj.tensor (unitTensor hU) wt).obj
          ((TensorObj.tensor (unitTensor hU) wm).obj (u, v), u)⟩)
        ((TensorObj.tensor ux wt').obj (𝟙 x, c))
        (Boundary.bracketedCell hu ht (rightUnitCell hU hx ux hxl) β u) ≫
      BicatCoslice.homMk (Y := ⟨x, u⟩) (Boundary.evBesideSelf wt uz ev)
        (Boundary.closedCell wt (leftUnitCell hU hx uz hz) ε u) =
      𝟙 (⟨x, u⟩ : BicatCoslice (U oneLabel))) :
    point hU u ◁ coevaluationArrow hU wq β ≫ (MonoidalCategoryStruct.associator _ _ _).inv ≫
        evaluationArrow hU wm ε ▷ point hU u =
      (ρ_ (point hU u)).hom ≫ (λ_ (point hU u)).inv :=
  (zigzag_eq hU hx hu hzu ht hxl hz β ε).trans
    ((congrArg (fun d => (ρ_ (point hU u)).hom ≫ d ≫ (λ_ (point hU u)).inv) h).trans
      (congrArg (_ ≫ ·) (Category.id_comp _)))

end FusionFieldTheory.UnderUnits
