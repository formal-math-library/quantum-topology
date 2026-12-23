/-
A zigzag under the unit from an adjoint of a boundary.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.TensorFunctor
import Canon.FusionFieldTheory.Proofs.Boundary.SnakeHalves
import Canon.FusionFieldTheory.Proofs.LaxCoslice.FinalComposite
import Canon.FusionFieldTheory.Proofs.LaxCoslice.ImageCalculus
import Canon.Lemmas.FusionFieldTheory.LaxCoslice.Restrictions

/-!
# A zigzag under the unit from an adjoint of a boundary

Let `u` be a boundary of `x`, let the evaluation bend the boundary `v` of `y` to a left adjoint of
`u`, and let tensoring with the identity and closing with the evaluation be full. Then the counit
gives a square `ε` of the evaluation, and for every coevaluation `c` whose snake is the identity a
square `β` of it has with `ε` a zigzag under the unit which is the identity.

## Main results

* `FusionFieldTheory.Boundary.restricts_labelImage_fold_of_isFinal`.
* `FusionFieldTheory.Boundary.exists_zigzag_eq_id`: the zigzag.
-/

universe u

open CategoryTheory HigherCat CobordismLow.DimensionTwo.DualPart
open FusionFieldTheory.BicatCoslice
open scoped Bicategory

noncomputable section

namespace FusionFieldTheory.Boundary

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} {hC : IsSymmetricMonoidalComplete C}
  {o : LabelBicat hC noLabel} {e x : LabelBicat hC oneLabel}

/-- The images of the image of an object over no labels are its images. -/
private theorem obj_unitHom_comp {k l : SegalGamma} (g : k ⟶ l) (o : LabelBicat hC noLabel) :
    (labelMap hC g).obj ((labelMap hC (SegalGamma.unitHom k)).obj o) =
      (labelMap hC (SegalGamma.unitHom l)).obj o :=
  (labelMap_obj_comp hC (g := SegalGamma.unitHom k) (g' := g) (h := SegalGamma.unitHom l)
    (SegalGamma.hom_zero_ext _ _) o).symm

/-- The statement below, with the pairs as variables. -/
private theorem restricts_of_pairs {pe px pz : LabelBicat hC twoLabel}
    (ho : (labelMap hC (SegalGamma.unitHom oneLabel)).obj o = e)
    (hue : (labelMap hC (SegalGamma.unitHom twoLabel)).obj o = pe)
    (hux : (labelMap hC inlLabel).obj x = px) (huz : (labelMap hC inrLabel).obj x = pz)
    (ef : (labelMap hC fstLabel).obj pe = e) (es : (labelMap hC sndLabel).obj pe = e)
    (eg : (labelMap hC gammaFold).obj pe = e)
    (xf : (labelMap hC fstLabel).obj px = x) (xs : (labelMap hC sndLabel).obj px = e)
    (xg : (labelMap hC gammaFold).obj px = x)
    (zf : (labelMap hC fstLabel).obj pz = e) (zs : (labelMap hC sndLabel).obj pz = x)
    (zg : (labelMap hC gammaFold).obj pz = x)
    (hel : (labelMap hC inlLabel).obj e = pe) (her : (labelMap hC inrLabel).obj e = pe)
    {u : e ⟶ x}
    (Z : (⟨px, (labelHom hC inlLabel hel hux).obj u⟩ : BicatCoslice pe) ⟶
      ⟨pz, (labelHom hC inrLabel her huz).obj u⟩)
    (h₁ : IsFinal (labelImage fstLabel ef xf zf Z))
    (h₂ : IsTight (labelImage sndLabel es xs zs Z))
    (r : (⟨x, (labelHom hC gammaFold eg xg).obj
        ((labelHom hC inlLabel hel hux).obj u)⟩ : BicatCoslice e) ⟶
      ⟨x, (labelHom hC gammaFold eg zg).obj ((labelHom hC inrLabel her huz).obj u)⟩) :
    IsRestriction r (labelImage gammaFold eg xg zg Z) := by
  obtain ⟨U, hU, rfl, rfl⟩ : ∃ (U : ∀ m : SegalGamma, LabelBicat hC m)
      (_ : ∀ {m m' : SegalGamma} (g : m ⟶ m'), (labelMap hC g).obj (U m) = U m'),
      U oneLabel = e ∧ U twoLabel = pe :=
    ⟨fun m => (labelMap hC (SegalGamma.unitHom m)).obj o, fun g => obj_unitHom_comp g o, ho, hue⟩
  subst hux huz
  let X : BicatCoslice (U oneLabel) := ⟨x, u⟩
  have el : (UnderUnits.push hU inlLabel).obj X =
      ⟨(labelMap hC inlLabel).obj x, (labelHom hC inlLabel hel rfl).obj u⟩ :=
    map_obj_mk (g := inlLabel) hel rfl u
  have er : (UnderUnits.push hU inrLabel).obj X =
      ⟨(labelMap hC inrLabel).obj x, (labelHom hC inrLabel her rfl).obj u⟩ :=
    map_obj_mk (g := inrLabel) her rfl u
  let Z' : (UnderUnits.push hU inlLabel).obj X ⟶ (UnderUnits.push hU inrLabel).obj X :=
    eqToHom el ≫ Z ≫ eqToHom er.symm
  have img : ∀ (g : twoLabel ⟶ oneLabel) (he : (labelMap hC g).obj (U twoLabel) = U oneLabel)
      {a b : LabelBicat hC oneLabel}
      (ha : (labelMap hC g).obj ((labelMap hC inlLabel).obj x) = a)
      (hb : (labelMap hC g).obj ((labelMap hC inrLabel).obj x) = b),
      ∃ (p : (UnderUnits.push hU g).obj ((UnderUnits.push hU inlLabel).obj X) = _)
        (q : (UnderUnits.push hU g).obj ((UnderUnits.push hU inrLabel).obj X) = _),
        (UnderUnits.push hU g).map Z' = eqToHom p ≫ labelImage g he ha hb Z ≫ eqToHom q.symm :=
    fun g he a b ha hb =>
      ⟨(congrArg (UnderUnits.push hU g).obj el).trans (map_obj_mk (g := g) he ha _),
        (congrArg (UnderUnits.push hU g).obj er).trans (map_obj_mk (g := g) he hb _), by
        simp [Z', labelImage_eq_map, Functor.map_comp, eqToHom_map]⟩
  obtain ⟨p₁, q₁, e₁⟩ := img fstLabel ef xf zf
  obtain ⟨p₂, q₂, e₂⟩ := img sndLabel es xs zs
  obtain ⟨p₀, q₀, e₀⟩ := img gammaFold eg xg zg
  have H := UnderUnits.restricts_fold_of_isFinal hU X Z'
    (by rw [e₁]; exact IsFinal.iso_comp (IsFinal.comp_tight h₁ (isTight_eqToHom _)) _)
    (by rw [e₂]; exact (isTight_eqToHom _).comp (h₂.comp (isTight_eqToHom _)))
    (eqToHom p₀ ≫ r ≫ eqToHom q₀.symm)
  rw [e₀] at H
  simpa using (H.comp_right (eqToHom q₀)).comp_left (eqToHom p₀.symm)

/-- **The fold of an arrow with final first component, between named objects.** Let an object be
put in the first and in the second of two places. Every arrow between the folds restricts the fold
of an arrow from the first to the second with final first and tight second component. -/
theorem restricts_labelImage_fold_of_isFinal
    (ho : (labelMap hC (SegalGamma.unitHom oneLabel)).obj o = e) {ue : TensorObj hC e e e}
    (hue : (labelMap hC (SegalGamma.unitHom twoLabel)).obj o = ue.pair)
    {ux : TensorObj hC x e x} (hux : (labelMap hC inlLabel).obj x = ux.pair)
    {uz : TensorObj hC e x x} (huz : (labelMap hC inrLabel).obj x = uz.pair)
    (hel : (labelMap hC inlLabel).obj e = ue.pair) (her : (labelMap hC inrLabel).obj e = ue.pair)
    {u : e ⟶ x}
    (Z : (⟨ux.pair, (labelHom hC inlLabel hel hux).obj u⟩ : BicatCoslice ue.pair) ⟶
      ⟨uz.pair, (labelHom hC inrLabel her huz).obj u⟩)
    (h₁ : IsFinal (labelImage fstLabel ue.fst_eq ux.fst_eq uz.fst_eq Z))
    (h₂ : IsTight (labelImage sndLabel ue.snd_eq ux.snd_eq uz.snd_eq Z))
    (r : (⟨x, (labelHom hC gammaFold ue.fold_eq ux.fold_eq).obj
        ((labelHom hC inlLabel hel hux).obj u)⟩ : BicatCoslice e) ⟶
      ⟨x, (labelHom hC gammaFold ue.fold_eq uz.fold_eq).obj
        ((labelHom hC inrLabel her huz).obj u)⟩) :
    IsRestriction r (labelImage gammaFold ue.fold_eq ux.fold_eq uz.fold_eq Z) := by
  exact restricts_of_pairs ho hue hux huz _ _ _ _ _ _ _ _ _ hel her Z h₁ h₂ r

/-- One label put first of three. -/
private abbrev headThree : oneLabel ⟶ threeLabel := SegalGamma.ofFun ![1]

/-- A 1-morphism over three labels with given components. -/
private theorem exists_tripleComponents {a b c a' b' c' : LabelBicat hC oneLabel}
    (z : TripleObj hC a b c) (z' : TripleObj hC a' b' c') (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') :
    ∃ Θ : z.triple ⟶ z'.triple,
      Nonempty ((labelHom hC headLabel z.head_eq z'.head_eq).obj Θ ≅ f) ∧
      Nonempty ((labelHom hC midLabel z.mid_eq z'.mid_eq).obj Θ ≅ g) ∧
      Nonempty ((labelHom hC lastLabel z.last_eq z'.last_eq).obj Θ ≅ h) := by
  let i := (TripleObj.tripleFun z z').objObjPreimageIso (f, (g, h))
  exact ⟨_, ⟨(CategoryTheory.Prod.fst _ _).mapIso i⟩,
    ⟨(CategoryTheory.Prod.fst _ _).mapIso ((CategoryTheory.Prod.snd _ _).mapIso i)⟩,
    ⟨(CategoryTheory.Prod.snd _ _).mapIso ((CategoryTheory.Prod.snd _ _).mapIso i)⟩⟩

/-- The regrouping of a cell beside a square. -/
private theorem regroup_whiskerLeft {D : Type*} [Category D] {P P' Q Q' R R' S S' : D}
    {X : P ⟶ Q} {I : Q ⟶ R} {M : R ⟶ S} {As : S ⟶ S'} {T : P ⟶ P'} {X' : P' ⟶ Q'} {T' : Q ⟶ Q'}
    {I' : Q' ⟶ R'} {N : R ⟶ R'} {M' : R' ⟶ S} (h₁ : X ≫ T' = T ≫ X') (h₂ : T' ≫ I' = I ≫ N)
    (h₃ : N ≫ M' = M) : (X ≫ I ≫ M) ≫ As = T ≫ (X' ≫ I' ≫ M') ≫ As := by
  subst h₃
  simp only [Category.assoc]
  rw [← reassoc_of% h₁, reassoc_of% h₂]

/-- A commuting square with both vertical sides inverted. -/
private theorem invert_square {D : Type*} [Category D] {P P' Q Q' R : D} {X : P ⟶ Q} {Y : P' ⟶ Q'}
    {a : P ⟶ P'} {a' : P' ⟶ P} {b : Q ⟶ Q'} {b' : Q' ⟶ Q} (ha : a' ≫ a = 𝟙 P')
    (hb : b ≫ b' = 𝟙 Q) (h : X ≫ b = a ≫ Y) (S : Q ⟶ R) : Y ≫ b' ≫ S = a' ≫ X ≫ S := by
  rw [← Category.id_comp Y, ← ha]
  simp only [Category.assoc]
  rw [← reassoc_of% h, reassoc_of% hb]

section Adjust

variable {B : Type*} [Bicategory B] {b a : B} {f f' : b ⟶ a}

/-- A triangle with invertible cell whose 1-morphism is the identity up to isomorphism is the
arrow of an invertible cell. -/
private theorem exists_homMk_eq_adjustHom (g : a ⟶ a) (η : g ≅ 𝟙 a) (α : f ≫ g ⟶ f') [IsIso α] :
    ∃ i : f ≅ f', (homMk g α : (⟨a, f⟩ : BicatCoslice b) ⟶ ⟨a, f'⟩) = adjustHom i.hom :=
  ⟨(Bicategory.rightUnitor f).symm ≪≫ Bicategory.whiskerLeftIso f η.symm ≪≫ asIso α,
    homMk_eq η (by simp)⟩

/-- The arrow of an invertible cell is an isomorphism. -/
private instance isIso_adjustHom (i : f ⟶ f') [IsIso i] :
    IsIso (adjustHom i : (⟨a, f⟩ : BicatCoslice b) ⟶ ⟨a, f'⟩) :=
  ⟨⟨adjustHom (inv i), by rw [adjustHom_comp, IsIso.hom_inv_id, adjustHom_id],
    by rw [adjustHom_comp, IsIso.inv_hom_id, adjustHom_id]⟩⟩

/-- A triangle with invertible cell followed by a square of the counit of a left adjoint to its
boundary is final. -/
private theorem exists_isFinal_comp_of_adjunction {a' : B} {f₀ : b ⟶ a} {g T : a ⟶ a'}
    {f₁ : b ⟶ a'} {ev : a' ⟶ b} (κ : f₀ ≅ f) (α : f₀ ≫ g ⟶ f₁) [IsIso α] (j : g ≅ T)
    (adj : T ≫ ev ⊣ f) :
    ∃ ε : f₁ ≫ ev ⟶ 𝟙 b,
      IsFinal ((homMk g α : (⟨a, f₀⟩ : BicatCoslice b) ⟶ ⟨a', f₁⟩) ≫
        homMk (Y := ⟨b, 𝟙 b⟩) ev ε) := by
  let α' : f ≫ g ⟶ f₁ := κ.inv ▷ g ≫ α
  refine ⟨inv α' ▷ ev ≫ (Bicategory.associator f g ev).hom ≫ f ◁ j.hom ▷ ev ≫ adj.counit, ?_⟩
  have e' : (homMk g α : (⟨a, f₀⟩ : BicatCoslice b) ⟶ ⟨a', f₁⟩) =
      adjustHom κ.hom ≫ homMk g α' := by
    rw [adjustHom_comp_homMk]
    simp [α']
  rw [e', Category.assoc]
  refine (IsFinal.iso_comp ?_ (adjustHom κ.hom) : IsFinal _)
  rw [show homMk (X := ⟨a, f⟩) (Y := ⟨a', f₁⟩) g α' ≫ homMk (Y := ⟨b, 𝟙 b⟩) ev
          (inv α' ▷ ev ≫ (Bicategory.associator f g ev).hom ≫ f ◁ j.hom ▷ ev ≫ adj.counit) =
      homMk (T ≫ ev) adj.counit from
    (homMk_comp _ _ _ _).trans (homMk_eq (Bicategory.whiskerRightIso j ev) (by simp))]
  exact isFinal_of_adjunction (X := (⟨a, f⟩ : BicatCoslice b)) adj

/-- The arrow of an invertible cell is tight. -/
private theorem isTight_adjustHom (i : f ⟶ f') [IsIso i] :
    IsTight (adjustHom i : (⟨a, f⟩ : BicatCoslice b) ⟶ ⟨a, f'⟩) :=
  isTight_homMk _ _

end Adjust

/-- A tight triangle between named objects has invertible cell. -/
private theorem isIso_of_isTight {B : Type*} [Bicategory B] {b a a' : B} {f : b ⟶ a} {f' : b ⟶ a'}
    {g : a ⟶ a'} {α : f ≫ g ⟶ f'}
    (h : IsTight (homMk g α : (⟨a, f⟩ : BicatCoslice b) ⟶ ⟨a', f'⟩)) : IsIso α := by
  obtain ⟨g', α', e, hα⟩ := h
  obtain ⟨θ, hθ⟩ := homMk_eq_iff.1 e
  rw [← hθ]
  infer_instance

variable {y m q t : LabelBicat hC oneLabel} {ue : TensorObj hC e e e} {uz : TensorObj hC e x x}
  {ux : TensorObj hC x e x} {wq : TensorObj hC y x q} {wm : TensorObj hC x y m}
  {wt : TensorObj hC m x t} {wt' : TensorObj hC x q t} {zu : TripleObj hC e e e}
  {zt : TripleObj hC x y x} {ev : m ⟶ e} {u : e ⟶ x} {v : e ⟶ y}
  (hu : TripleObj.Bracketing zu ue ue ue ue) (ht : TripleObj.Bracketing zt wm wt wq wt')
  (hl : TensorObj.tensorAt ue uz ((Functor.const (e ⟶ x)).obj (𝟙 e)) (𝟭 _) ≅ 𝟭 _)
  (hr : TensorObj.tensorAt ue ux (𝟭 (e ⟶ x)) ((Functor.const _).obj (𝟙 e)) ≅ 𝟭 _)

/-- The cell of a boundary beside a square is that of the identity square after the square. -/
theorem bracketedCell_eq_whiskerLeft_comp {c : e ⟶ q}
    (β : c ⟶ (TensorObj.tensor ue wq).obj (v, u)) :
    bracketedCell hu ht hr β u =
      u ◁ (TensorObj.tensor ux wt').map (Prod.mkHom (𝟙 (𝟙 x)) β) ≫
        bracketedCell hu ht hr (𝟙 ((TensorObj.tensor ue wq).obj (v, u))) u := by
  have h₂ := whiskerLeft_tensor_interchangeApp ue ux wt' (f₁ := u) (f₂ := 𝟙 e) (𝟙 (𝟙 x)) β
  have h₃ : (TensorObj.tensor ue wt').map (Prod.mkHom (u ◁ 𝟙 (𝟙 x)) (𝟙 e ◁ β)) ≫
      (TensorObj.tensor ue wt').map (Prod.mkHom (Bicategory.rightUnitor u).hom
        ((Bicategory.leftUnitor ((TensorObj.tensor ue wq).obj (v, u))).hom ≫ 𝟙 _)) =
      (TensorObj.tensor ue wt').map
        (Prod.mkHom (Bicategory.rightUnitor u).hom ((Bicategory.leftUnitor c).hom ≫ β)) := by
    rw [← Functor.map_comp]
    refine congrArg _ (Prod.ext ?_ ?_)
    · simp
    · simp
  exact regroup_whiskerLeft (Bicategory.whisker_exchange _ _).symm h₂ h₃

section Halves

variable {zx : TripleObj hC x e e} (hz : TripleObj.Bracketing zx ux ux ue ux)
  {G : zu.triple ⟶ zx.triple} {Θ : zx.triple ⟶ zt.triple}
  (kh : (labelHom hC headLabel zx.head_eq zt.head_eq).obj Θ ≅ 𝟙 x)
  (jh : (labelHom hC headLabel zu.head_eq zt.head_eq).obj (G ≫ Θ) ≅ u)
  (jm : (labelHom hC midLabel zu.mid_eq zt.mid_eq).obj (G ≫ Θ) ≅ v)
  (jl : (labelHom hC lastLabel zu.last_eq zt.last_eq).obj (G ≫ Θ) ≅ u)

omit hl hr in
include kh in
/-- The lower half of the tight arrow over three labels: its first component is the arrow of an
invertible cell and its second one that of the tensor product of the last two components. -/
private theorem exists_lowerHalf
    (i₂ : (labelHom hC sndLabel ue.snd_eq ux.snd_eq).obj
      ((labelHom hC foldLast hu.outerRight hz.outerRight).obj G) ≅ 𝟙 e) :
    ∃ i₁ : (labelHom hC fstLabel ue.fst_eq ux.fst_eq).obj
        ((labelHom hC foldLast hu.outerRight hz.outerRight).obj G) ≅ u,
      labelImage fstLabel ue.fst_eq ux.fst_eq wt'.fst_eq
            (labelImage foldLast hu.outerRight hz.outerRight ht.outerRight
              (homMk (X := ⟨zx.triple, G⟩) (Y := ⟨zt.triple, G ≫ Θ⟩) Θ (𝟙 (G ≫ Θ)))) ≫
          adjustHom ((labelHomComp hC (h := headLabel) (SegalGamma.hom_ext (by decide +revert))
            hu.outerRight ht.outerRight ue.fst_eq wt'.fst_eq zu.head_eq zt.head_eq).hom.app
              (G ≫ Θ) ≫ jh.hom) =
        adjustHom i₁.hom ∧
      labelImage sndLabel ue.snd_eq ux.snd_eq wt'.snd_eq
            (labelImage foldLast hu.outerRight hz.outerRight ht.outerRight
              (homMk (X := ⟨zx.triple, G⟩) (Y := ⟨zt.triple, G ≫ Θ⟩) Θ (𝟙 (G ≫ Θ)))) ≫
          adjustHom ((labelHomComp hC (h := SegalGamma.ofFun ![0, 1, 1])
              (SegalGamma.hom_ext (by decide +revert)) hu.outerRight ht.outerRight ue.snd_eq
              wt'.snd_eq (TripleObj.obj_lastFold hu) (TripleObj.obj_lastFold ht)).hom.app (G ≫ Θ) ≫
            (TensorObj.labelIso ue wq (g := lastPair) (SegalGamma.hom_ext (by decide +revert))
              (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))
              hu.right ht.right zu.mid_eq zt.mid_eq zu.last_eq zt.last_eq
              (TripleObj.obj_lastFold hu) (TripleObj.obj_lastFold ht)).inv.app (G ≫ Θ) ≫
            (TensorObj.tensor ue wq).map (Prod.mkHom jm.hom jl.hom)) =
        adjustHom i₂.hom ≫ homMk (X := ⟨e, 𝟙 e⟩)
          (Y := ⟨q, (TensorObj.tensor ue wq).obj (v, u)⟩) ((TensorObj.tensor ue wq).obj (v, u))
          ((Bicategory.leftUnitor _).hom ≫ 𝟙 _) := by
  have hR : IsTight (homMk (X := ⟨zx.triple, G⟩) (Y := ⟨zt.triple, G ≫ Θ⟩) Θ (𝟙 (G ≫ Θ))) :=
    ⟨Θ, _, rfl, inferInstance⟩
  obtain ⟨i, hi⟩ : ∃ i : (labelHom hC fstLabel ue.fst_eq ux.fst_eq).obj
      ((labelHom hC foldLast hu.outerRight hz.outerRight).obj G) ≅
        (labelHom hC fstLabel ue.fst_eq wt'.fst_eq).obj
          ((labelHom hC foldLast hu.outerRight ht.outerRight).obj (G ≫ Θ)),
      labelImage fstLabel ue.fst_eq ux.fst_eq wt'.fst_eq
        (labelImage foldLast hu.outerRight hz.outerRight ht.outerRight
          (homMk (X := ⟨zx.triple, G⟩) (Y := ⟨zt.triple, G ≫ Θ⟩) Θ (𝟙 (G ≫ Θ)))) =
        adjustHom i.hom := by
    have ht' := isTight_labelImage ue.fst_eq ux.fst_eq wt'.fst_eq
      (isTight_labelImage hu.outerRight hz.outerRight ht.outerRight hR)
    simp only [labelImage_homMk] at ht' ⊢
    have := isIso_of_isTight ht'
    exact exists_homMk_eq_adjustHom _ ((labelHomComp hC (h := headLabel)
      (SegalGamma.hom_ext (by decide +revert)) hz.outerRight ht.outerRight ux.fst_eq wt'.fst_eq
      zx.head_eq zt.head_eq).app Θ ≪≫ kh) _
  refine ⟨i ≪≫ (labelHomComp hC (h := headLabel) (SegalGamma.hom_ext (by decide +revert))
    hu.outerRight ht.outerRight ue.fst_eq wt'.fst_eq zu.head_eq zt.head_eq).app (G ≫ Θ) ≪≫ jh,
    by rw [hi, adjustHom_comp]; rfl, ?_⟩
  have : IsIso (Prod.mkHom jm.hom jl.hom) := (Iso.prod jm jl).isIso_hom
  exact tight_eq_of_isInvertible ((isInvertible_id e).of_iso i₂.symm)
    ((isTight_labelImage _ _ _ (isTight_labelImage _ _ _ hR)).comp (isTight_adjustHom _))
    ((isTight_adjustHom _).comp ⟨_, _, rfl, inferInstance⟩)

omit hl hr in
include kh in
/-- The first component of the upper half followed by the square of the counit is final. -/
private theorem exists_isFinal_upperHalf
    (km : (labelHom hC midLabel zx.mid_eq zt.mid_eq).obj Θ ≅ v)
    (κ : (labelHom hC fstLabel ue.fst_eq ux.fst_eq).obj
      ((labelHom hC foldHead hu.outerLeft hz.outerLeft).obj G) ≅ u)
    (adj : (TensorObj.tensor ux wm).obj (𝟙 x, v) ≫ ev ⊣ u) :
    ∃ ε : (TensorObj.tensor ue wm).obj (u, v) ≫ ev ⟶ 𝟙 e,
      IsFinal (labelImage fstLabel ue.fst_eq ux.fst_eq wt.fst_eq
          (labelImage foldHead hu.outerLeft hz.outerLeft ht.outerLeft
            (homMk (X := ⟨zx.triple, G⟩) (Y := ⟨zt.triple, G ≫ Θ⟩) Θ (𝟙 (G ≫ Θ)))) ≫
        adjustHom ((labelHomComp hC (h := SegalGamma.ofFun ![1, 1, 0])
            (SegalGamma.hom_ext (by decide +revert)) hu.outerLeft ht.outerLeft ue.fst_eq wt.fst_eq
            (TripleObj.obj_headFold hu) (TripleObj.obj_headFold ht)).hom.app (G ≫ Θ) ≫
          (TensorObj.labelIso ue wm (g := headPair) (SegalGamma.hom_ext (by decide +revert))
            (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))
            hu.left ht.left zu.head_eq zt.head_eq zu.mid_eq zt.mid_eq
            (TripleObj.obj_headFold hu) (TripleObj.obj_headFold ht)).inv.app (G ≫ Θ) ≫
          (TensorObj.tensor ue wm).map (Prod.mkHom jh.hom jm.hom)) ≫
        homMk (Y := ⟨e, 𝟙 e⟩) ev ε) := by
  have hR : IsTight (homMk (X := ⟨zx.triple, G⟩) (Y := ⟨zt.triple, G ≫ Θ⟩) Θ (𝟙 (G ≫ Θ))) :=
    ⟨Θ, _, rfl, inferInstance⟩
  let g := (labelHom hC fstLabel ux.fst_eq wt.fst_eq).obj
    ((labelHom hC foldHead hz.outerLeft ht.outerLeft).obj Θ)
  have : IsIso (Prod.mkHom jh.hom jm.hom) := (Iso.prod jh jm).isIso_hom
  obtain ⟨a, ha, hK⟩ : ∃ (a : (labelHom hC fstLabel ue.fst_eq ux.fst_eq).obj
        ((labelHom hC foldHead hu.outerLeft hz.outerLeft).obj G) ≫ g ⟶
          (TensorObj.tensor ue wm).obj (u, v)) (_ : IsIso a),
      labelImage fstLabel ue.fst_eq ux.fst_eq wt.fst_eq
          (labelImage foldHead hu.outerLeft hz.outerLeft ht.outerLeft
            (homMk (X := ⟨zx.triple, G⟩) (Y := ⟨zt.triple, G ≫ Θ⟩) Θ (𝟙 (G ≫ Θ)))) ≫
        adjustHom ((labelHomComp hC (h := SegalGamma.ofFun ![1, 1, 0])
            (SegalGamma.hom_ext (by decide +revert)) hu.outerLeft ht.outerLeft ue.fst_eq wt.fst_eq
            (TripleObj.obj_headFold hu) (TripleObj.obj_headFold ht)).hom.app (G ≫ Θ) ≫
          (TensorObj.labelIso ue wm (g := headPair) (SegalGamma.hom_ext (by decide +revert))
            (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))
            hu.left ht.left zu.head_eq zt.head_eq zu.mid_eq zt.mid_eq
            (TripleObj.obj_headFold hu) (TripleObj.obj_headFold ht)).inv.app (G ≫ Θ) ≫
          (TensorObj.tensor ue wm).map (Prod.mkHom jh.hom jm.hom)) = homMk g a := by
    have ht' := isTight_labelImage ue.fst_eq ux.fst_eq wt.fst_eq
      (isTight_labelImage hu.outerLeft hz.outerLeft ht.outerLeft hR)
    simp only [labelImage_homMk] at ht' ⊢
    have := isIso_of_isTight ht'
    exact ⟨_, inferInstance, homMk_comp_adjustHom _ _ _⟩
  let j : g ≅ (TensorObj.tensor ux wm).obj (𝟙 x, v) :=
    (labelHomComp hC (h := SegalGamma.ofFun ![1, 1, 0]) (SegalGamma.hom_ext (by decide +revert))
        hz.outerLeft ht.outerLeft ux.fst_eq wt.fst_eq
        (TripleObj.obj_headFold hz) (TripleObj.obj_headFold ht)).app Θ ≪≫
    (TensorObj.labelIso ux wm (g := headPair) (SegalGamma.hom_ext (by decide +revert))
        (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))
        hz.left ht.left zx.head_eq zt.head_eq zx.mid_eq zt.mid_eq
        (TripleObj.obj_headFold hz) (TripleObj.obj_headFold ht)).symm.app Θ ≪≫
      (TensorObj.tensor ux wm).mapIso (Iso.prod kh km)
  obtain ⟨ε, hε⟩ := exists_isFinal_comp_of_adjunction κ a j adj
  refine ⟨ε, ?_⟩
  rw [reassoc_of% hK]
  exact hε

omit hl hr in
/-- The composite of the folds of the two halves is that of the upper one beside its
continuation. -/
private theorem fold_halves {U' : ue.pair ⟶ uz.pair}
    (R : (⟨zx.triple, G⟩ : BicatCoslice zu.triple) ⟶ ⟨zt.triple, G ≫ Θ⟩)
    (s : (⟨wt.pair, (labelHom hC foldHead hu.outerLeft ht.outerLeft).obj (G ≫ Θ)⟩ :
      BicatCoslice ue.pair) ⟶ ⟨uz.pair, U'⟩) :
    (labelImage gammaFold ue.fold_eq ux.fold_eq wt'.fold_eq
          (labelImage foldLast hu.outerRight hz.outerRight ht.outerRight R) ≫
        adjustHom ((labelHomComp hC (h := foldThree) (SegalGamma.hom_ext (by decide +revert))
          hu.outerRight ht.outerRight ue.fold_eq wt'.fold_eq (TripleObj.obj_foldThree hu)
          (TripleObj.obj_foldThree ht)).hom.app (G ≫ Θ))) ≫
      adjustHom ((labelHomComp hC (h := foldThree) (SegalGamma.hom_ext (by decide +revert))
          hu.outerLeft ht.outerLeft ue.fold_eq wt.fold_eq (TripleObj.obj_foldThree hu)
          (TripleObj.obj_foldThree ht)).inv.app (G ≫ Θ)) ≫
        labelImage gammaFold ue.fold_eq wt.fold_eq uz.fold_eq s =
      (adjustHom ((labelHomComp hC (h := foldThree) (SegalGamma.hom_ext (by decide +revert))
          hu.outerRight hz.outerRight ue.fold_eq ux.fold_eq (TripleObj.obj_foldThree hu)
          (TripleObj.obj_foldThree hz)).hom.app G) ≫
        adjustHom ((labelHomComp hC (h := foldThree) (SegalGamma.hom_ext (by decide +revert))
          hu.outerLeft hz.outerLeft ue.fold_eq ux.fold_eq (TripleObj.obj_foldThree hu)
          (TripleObj.obj_foldThree hz)).inv.app G)) ≫
        labelImage gammaFold ue.fold_eq ux.fold_eq uz.fold_eq
          (labelImage foldHead hu.outerLeft hz.outerLeft ht.outerLeft R ≫ s) := by
  have h₁ := labelImage_labelImage hu.outerRight hz.outerRight ht.outerRight
    (g' := gammaFold) (h := foldThree) (SegalGamma.hom_ext (by decide +revert)) ue.fold_eq
    ux.fold_eq wt'.fold_eq (TripleObj.obj_foldThree hu) (TripleObj.obj_foldThree hz)
    (TripleObj.obj_foldThree ht) R
  have h₂ := labelImage_labelImage hu.outerLeft hz.outerLeft ht.outerLeft
    (g' := gammaFold) (h := foldThree) (SegalGamma.hom_ext (by decide +revert)) ue.fold_eq
    ux.fold_eq wt.fold_eq (TripleObj.obj_foldThree hu) (TripleObj.obj_foldThree hz)
    (TripleObj.obj_foldThree ht) R
  rw [labelImage_comp _ ux.fold_eq wt.fold_eq, h₁]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) (invert_square ?_ ?_ h₂ _)
  · exact (adjustHom_comp _ _).trans
      ((congrArg adjustHom (Iso.inv_hom_id_app _ _)).trans (adjustHom_id _))
  · exact (adjustHom_comp _ _).trans
      ((congrArg adjustHom (Iso.hom_inv_id_app _ _)).trans (adjustHom_id _))

end Halves

omit hl hr in
/-- Named images of isomorphisms of this form are isomorphisms. -/
private theorem isIso_labelImage {k k' : SegalGamma} {g : k ⟶ k'} {a b : LabelBicat hC k}
    {a' b' : LabelBicat hC k'} (ha : (labelMap hC g).obj a = a') (hb : (labelMap hC g).obj b = b')
    {F F' : a ⟶ b} (r : (⟨b, F⟩ : BicatCoslice a) ⟶ ⟨b, F'⟩) [IsIso r] :
    IsIso (labelImage g ha hb hb r) := by
  rw [labelImage_eq_map]
  infer_instance

/-- The square of the coevaluation, from the two halves. -/
private theorem exists_square
    (ho : (labelMap hC (SegalGamma.unitHom oneLabel)).obj o = e)
    (hue : (labelMap hC (SegalGamma.unitHom twoLabel)).obj o = ue.pair)
    (hux : (labelMap hC inlLabel).obj x = ux.pair) (huz : (labelMap hC inrLabel).obj x = uz.pair)
    (hel : (labelMap hC inlLabel).obj e = ue.pair) (her : (labelMap hC inrLabel).obj e = ue.pair)
    {zx : TripleObj hC x e e} (hz : TripleObj.Bracketing zx ux ux ue ux)
    {G : zu.triple ⟶ zx.triple} {Θ : zx.triple ⟶ zt.triple}
    (compH : (labelHom hC foldHead hu.outerLeft hz.outerLeft).obj G ≅
      (labelHom hC inlLabel hel hux).obj u)
    (i₁ : (labelHom hC fstLabel ue.fst_eq ux.fst_eq).obj
      ((labelHom hC foldLast hu.outerRight hz.outerRight).obj G) ≅ u)
    (i₂ : (labelHom hC sndLabel ue.snd_eq ux.snd_eq).obj
      ((labelHom hC foldLast hu.outerRight hz.outerRight).obj G) ≅ 𝟙 e)
    (i₁' : (labelHom hC fstLabel ue.fst_eq uz.fst_eq).obj
      ((labelHom hC inrLabel her huz).obj u) ≅ 𝟙 e)
    (i₂' : (labelHom hC sndLabel ue.snd_eq uz.snd_eq).obj
      ((labelHom hC inrLabel her huz).obj u) ≅ u)
    (jh : (labelHom hC headLabel zu.head_eq zt.head_eq).obj (G ≫ Θ) ≅ u)
    (jm : (labelHom hC midLabel zu.mid_eq zt.mid_eq).obj (G ≫ Θ) ≅ v)
    (jl : (labelHom hC lastLabel zu.last_eq zt.last_eq).obj (G ≫ Θ) ≅ u)
    (ε : (TensorObj.tensor ue wm).obj (u, v) ≫ ev ⟶ 𝟙 e)
    (hi₁ : labelImage fstLabel ue.fst_eq ux.fst_eq wt'.fst_eq
          (labelImage foldLast hu.outerRight hz.outerRight ht.outerRight
            (homMk (X := ⟨zx.triple, G⟩) (Y := ⟨zt.triple, G ≫ Θ⟩) Θ (𝟙 (G ≫ Θ)))) ≫
        adjustHom ((labelHomComp hC (h := headLabel) (SegalGamma.hom_ext (by decide +revert))
          hu.outerRight ht.outerRight ue.fst_eq wt'.fst_eq zu.head_eq zt.head_eq).hom.app
            (G ≫ Θ) ≫ jh.hom) =
      adjustHom i₁.hom)
    (hi₂ : labelImage sndLabel ue.snd_eq ux.snd_eq wt'.snd_eq
          (labelImage foldLast hu.outerRight hz.outerRight ht.outerRight
            (homMk (X := ⟨zx.triple, G⟩) (Y := ⟨zt.triple, G ≫ Θ⟩) Θ (𝟙 (G ≫ Θ)))) ≫
        adjustHom ((labelHomComp hC (h := SegalGamma.ofFun ![0, 1, 1])
            (SegalGamma.hom_ext (by decide +revert)) hu.outerRight ht.outerRight ue.snd_eq
            wt'.snd_eq (TripleObj.obj_lastFold hu) (TripleObj.obj_lastFold ht)).hom.app (G ≫ Θ) ≫
          (TensorObj.labelIso ue wq (g := lastPair) (SegalGamma.hom_ext (by decide +revert))
            (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))
            hu.right ht.right zu.mid_eq zt.mid_eq zu.last_eq zt.last_eq
            (TripleObj.obj_lastFold hu) (TripleObj.obj_lastFold ht)).inv.app (G ≫ Θ) ≫
          (TensorObj.tensor ue wq).map (Prod.mkHom jm.hom jl.hom)) =
      adjustHom i₂.hom ≫ homMk (X := ⟨e, 𝟙 e⟩)
        (Y := ⟨q, (TensorObj.tensor ue wq).obj (v, u)⟩) ((TensorObj.tensor ue wq).obj (v, u))
        ((Bicategory.leftUnitor _).hom ≫ 𝟙 _))
    (hε : IsFinal (labelImage fstLabel ue.fst_eq ux.fst_eq wt.fst_eq
          (labelImage foldHead hu.outerLeft hz.outerLeft ht.outerLeft
            (homMk (X := ⟨zx.triple, G⟩) (Y := ⟨zt.triple, G ≫ Θ⟩) Θ (𝟙 (G ≫ Θ)))) ≫
        adjustHom ((labelHomComp hC (h := SegalGamma.ofFun ![1, 1, 0])
            (SegalGamma.hom_ext (by decide +revert)) hu.outerLeft ht.outerLeft ue.fst_eq wt.fst_eq
            (TripleObj.obj_headFold hu) (TripleObj.obj_headFold ht)).hom.app (G ≫ Θ) ≫
          (TensorObj.labelIso ue wm (g := headPair) (SegalGamma.hom_ext (by decide +revert))
            (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))
            hu.left ht.left zu.head_eq zt.head_eq zu.mid_eq zt.mid_eq
            (TripleObj.obj_headFold hu) (TripleObj.obj_headFold ht)).inv.app (G ≫ Θ) ≫
          (TensorObj.tensor ue wm).map (Prod.mkHom jh.hom jm.hom)) ≫
        homMk (Y := ⟨e, 𝟙 e⟩) ev ε))
    (hfull : ∀ {f f' : e ⟶ q}
      (ψ : snakeArrow ux wt wt' uz f ev ⟶ snakeArrow ux wt wt' uz f' ev),
      ∃ β : f ⟶ f', (TensorObj.tensor ux wt').map (Prod.mkHom (𝟙 (𝟙 x)) β) ▷
        evBesideSelf wt uz ev = ψ)
    {c : e ⟶ q} (θ : 𝟙 x ≅ snakeArrow ux wt wt' uz c ev) :
    ∃ β : c ⟶ (TensorObj.tensor ue wq).obj (v, u),
      homMk (X := ⟨x, u⟩)
          (Y := ⟨t, (TensorObj.tensor ue wt).obj ((TensorObj.tensor ue wm).obj (u, v), u)⟩)
          ((TensorObj.tensor ux wt').obj (𝟙 x, c)) (bracketedCell hu ht hr β u) ≫
        homMk (Y := ⟨x, u⟩) (evBesideSelf wt uz ev) (closedCell wt hl ε u) =
      𝟙 (⟨x, u⟩ : BicatCoslice e) := by
  let R := homMk (X := ⟨zx.triple, G⟩) (Y := ⟨zt.triple, G ≫ Θ⟩) Θ (𝟙 (G ≫ Θ))
  have hR : IsTight R := ⟨Θ, _, rfl, inferInstance⟩
  let P := (labelHomComp hC (h := SegalGamma.ofFun ![1, 1, 0])
        (SegalGamma.hom_ext (by decide +revert)) hu.outerLeft ht.outerLeft ue.fst_eq wt.fst_eq
        (TripleObj.obj_headFold hu) (TripleObj.obj_headFold ht)).hom.app (G ≫ Θ) ≫
    (TensorObj.labelIso ue wm (g := headPair) (SegalGamma.hom_ext (by decide +revert))
        (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))
        hu.left ht.left zu.head_eq zt.head_eq zu.mid_eq zt.mid_eq
        (TripleObj.obj_headFold hu) (TripleObj.obj_headFold ht)).inv.app (G ≫ Θ) ≫
      (TensorObj.tensor ue wm).map (Prod.mkHom jh.hom jm.hom)
  let L := (labelHomComp hC (h := lastLabel) (SegalGamma.hom_ext (by decide +revert))
    hu.outerLeft ht.outerLeft ue.snd_eq wt.snd_eq zu.last_eq zt.last_eq).app (G ≫ Θ) ≪≫ jl
  obtain ⟨s, hs₁, hs₂⟩ := exists_labelImage_pair (g := fstLabel) (g₂ := sndLabel) ue.fst_eq
    wt.fst_eq uz.fst_eq (F := (labelHom hC foldHead hu.outerLeft ht.outerLeft).obj (G ≫ Θ))
    (G := (labelHom hC inrLabel her huz).obj u) ue.snd_eq wt.snd_eq uz.snd_eq
    (isWeakEquivalence_lift_segalMorphism hC)
    (adjustHom P ≫ homMk (Y := ⟨e, 𝟙 e⟩) ev ε ≫ adjustHom i₁'.inv)
    (adjustHom L.hom ≫ adjustHom i₂'.inv)
  let hh := labelImage foldHead hu.outerLeft hz.outerLeft ht.outerLeft R
  let A : (⟨ux.pair, (labelHom hC inlLabel hel hux).obj u⟩ : BicatCoslice ue.pair) ⟶
      ⟨ux.pair, (labelHom hC foldHead hu.outerLeft hz.outerLeft).obj G⟩ := adjustHom compH.inv
  have := isIso_labelImage ue.fst_eq ux.fst_eq A
  have := isIso_labelImage ue.fold_eq ux.fold_eq A
  have hZ₁ : IsFinal (labelImage fstLabel ue.fst_eq ux.fst_eq uz.fst_eq (A ≫ hh ≫ s)) := by
    rw [labelImage_comp _ ux.fst_eq ux.fst_eq, labelImage_comp _ ux.fst_eq wt.fst_eq, hs₁]
    refine IsFinal.iso_comp ?_ _
    exact (congrArg IsFinal ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
      (Category.assoc _ _ _).symm)).mpr (IsFinal.comp_tight hε (isTight_adjustHom i₁'.inv))
  have hZ₂ : IsTight (labelImage sndLabel ue.snd_eq ux.snd_eq uz.snd_eq (A ≫ hh ≫ s)) := by
    rw [labelImage_comp _ ux.snd_eq ux.snd_eq, labelImage_comp _ ux.snd_eq wt.snd_eq, hs₂]
    exact (isTight_labelImage _ _ _ (isTight_adjustHom _)).comp
      ((isTight_labelImage _ _ _ (isTight_labelImage _ _ _ hR)).comp
        ((isTight_adjustHom _).comp (isTight_adjustHom _)))
  let cG := (labelHomComp hC (h := foldThree) (SegalGamma.hom_ext (by decide +revert))
    hu.outerRight hz.outerRight ue.fold_eq ux.fold_eq (TripleObj.obj_foldThree hu)
    (TripleObj.obj_foldThree hz)).app G
  let cG' := (labelHomComp hC (h := foldThree) (SegalGamma.hom_ext (by decide +revert))
    hu.outerLeft hz.outerLeft ue.fold_eq ux.fold_eq (TripleObj.obj_foldThree hu)
    (TripleObj.obj_foldThree hz)).app G
  let M := (adjustHom cG.hom ≫ adjustHom cG'.inv) ≫
    inv (labelImage gammaFold ue.fold_eq ux.fold_eq ux.fold_eq A)
  let Z := M ≫ labelImage gammaFold ue.fold_eq ux.fold_eq uz.fold_eq (A ≫ hh ≫ s)
  have : IsIso (foldReading ue ux ((labelHom hC foldLast hu.outerRight hz.outerRight).obj G)
      i₁.hom i₂.hom) :=
    (((TensorObj.pairIso ue ux).app _).symm ≪≫
      (TensorObj.tensor ue ux).mapIso (Iso.prod i₁ i₂)).isIso_hom
  have : IsIso (foldReading ue uz ((labelHom hC inrLabel her huz).obj u) i₁'.hom i₂'.hom) :=
    (((TensorObj.pairIso ue uz).app _).symm ≪≫
      (TensorObj.tensor ue uz).mapIso (Iso.prod i₁' i₂')).isIso_hom
  let Lf := adjustHom (foldReading ue ux ((labelHom hC foldLast hu.outerRight hz.outerRight).obj G)
      i₁.hom i₂.hom) ≫
    adjustHom (f := (TensorObj.tensor ue ux).obj (u, 𝟙 e)) (f' := u) (hr.hom.app u)
  let Rt := adjustHom (foldReading ue uz ((labelHom hC inrLabel her huz).obj u) i₁'.hom i₂'.hom) ≫
    adjustHom (f := (TensorObj.tensor ue uz).obj (𝟙 e, u)) (f' := u) (hl.hom.app u)
  have : IsIso Lf := IsIso.comp_isIso' (isIso_adjustHom _)
    (@isIso_adjustHom _ _ _ _ _ _ (hr.hom.app u) (hr.app u).isIso_hom)
  have : IsIso Rt := IsIso.comp_isIso' (isIso_adjustHom _)
    (@isIso_adjustHom _ _ _ _ _ _ (hl.hom.app u) (hl.app u).isIso_hom)
  have hW : IsRestriction (𝟙 (⟨x, u⟩ : BicatCoslice e)) (inv Lf ≫ Z ≫ Rt) := by
    have h := ((restricts_labelImage_fold_of_isFinal ho hue hux huz hel her (A ≫ hh ≫ s) hZ₁ hZ₂
      (inv M ≫ Lf ≫ inv Rt)).comp_right Rt).comp_left (inv Lf ≫ M)
    simpa [Z] using h
  have hA₀ := bracketed_comp_closed_eq hu ht hl hr (𝟙 ((TensorObj.tensor ue wq).obj (v, u))) ε
    i₁ i₂ i₁'.hom i₂'.hom jh.hom jm.hom jl.hom _ s hi₁ hi₂
    (by rw [hs₁]; simp [P, adjustHom_comp, adjustHom_id])
    (by rw [hs₂]; simp [L, adjustHom_comp])
    Z ((fold_halves hu ht hz R s).trans (by
      simp only [Z, M, labelImage_comp _ ux.fold_eq ux.fold_eq]
      simp [cG, cG', hh]))
    (inv Lf ≫ Z ≫ Rt) ((IsIso.hom_inv_id_assoc Lf (Z ≫ Rt)).symm.trans (Category.assoc _ _ _))
  obtain ⟨k, δ, hk⟩ := IsRestriction.exists_eq
    ((congrArg (IsRestriction _) (hA₀.symm.trans (homMk_comp _ _ _ _))).mp hW)
  rw [id_eq_homMk] at hk
  obtain ⟨η, hη⟩ := homMk_eq_iff.1 hk
  obtain ⟨β, hβ⟩ := hfull (θ.inv ≫ η.hom ≫ δ)
  refine ⟨β, ?_⟩
  rw [homMk_comp, id_eq_homMk, bracketedCell_eq_whiskerLeft_comp hu ht hr β]
  refine homMk_eq θ.symm ?_
  rw [Bicategory.comp_whiskerRight, Category.assoc, Bicategory.whisker_assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [hβ, Bicategory.whiskerLeft_comp, Bicategory.whiskerLeft_comp]
  simp only [Iso.symm_hom, Category.assoc]
  exact congrArg (_ ≫ ·) hη.symm

variable (ho : (labelMap hC (SegalGamma.unitHom oneLabel)).obj o = e)
  (hx₀ : (labelMap hC (gammaToZero 1)).obj x = o)
  (hue : (labelMap hC (SegalGamma.unitHom twoLabel)).obj o = ue.pair)
  (hzu : (labelMap hC (SegalGamma.unitHom threeLabel)).obj o = zu.triple)
  (hux : (labelMap hC inlLabel).obj x = ux.pair) (huz : (labelMap hC inrLabel).obj x = uz.pair)

include ho hx₀ hue hzu hux huz

/-- **The zigzag of a boundary with an adjoint bending.** If the bending of `v` by the evaluation is
left adjoint to `u` and tensoring with the identity followed by the evaluation is full, then there
are a square of the evaluation and, for every coevaluation with trivial snake, a square of it
whose zigzag under the unit is the identity. -/
theorem exists_zigzag_eq_id (adj : (TensorObj.tensor ux wm).obj (𝟙 x, v) ≫ ev ⊣ u)
    (hfull : ∀ {f f' : e ⟶ q}
      (ψ : snakeArrow ux wt wt' uz f ev ⟶ snakeArrow ux wt wt' uz f' ev),
      ∃ β : f ⟶ f', (TensorObj.tensor ux wt').map (Prod.mkHom (𝟙 (𝟙 x)) β) ▷
        evBesideSelf wt uz ev = ψ) :
    ∃ ε : (TensorObj.tensor ue wm).obj (u, v) ≫ ev ⟶ 𝟙 e,
      ∀ (c : e ⟶ q) (_θ : 𝟙 x ≅ snakeArrow ux wt wt' uz c ev),
        ∃ β : c ⟶ (TensorObj.tensor ue wq).obj (v, u),
          homMk (X := ⟨x, u⟩)
              (Y := ⟨t, (TensorObj.tensor ue wt).obj ((TensorObj.tensor ue wm).obj (u, v), u)⟩)
              ((TensorObj.tensor ux wt').obj (𝟙 x, c)) (bracketedCell hu ht hr β u) ≫
            homMk (Y := ⟨x, u⟩) (evBesideSelf wt uz ev) (closedCell wt hl ε u) =
          𝟙 (⟨x, u⟩ : BicatCoslice e) := by
  have img : ∀ {k k' k'' : SegalGamma} {g : k ⟶ k'} {g' : k' ⟶ k''} {h : k ⟶ k''},
      g ≫ g' = h → ∀ z : LabelBicat hC k,
        (labelMap hC g').obj ((labelMap hC g).obj z) = (labelMap hC h).obj z :=
    fun e z => (labelMap_obj_comp hC e z).symm
  have he₀ : (labelMap hC (gammaToZero 1)).obj e = o := by
    rw [← ho, obj_unitHom_comp]
    exact (congrArg (fun g => (labelMap hC g).obj o) (SegalGamma.hom_zero_ext _ (𝟙 _))).trans
      (obj_idLabel o)
  have hel : (labelMap hC inlLabel).obj e = ue.pair :=
    (congrArg _ ho.symm).trans ((obj_unitHom_comp _ o).trans hue)
  have her : (labelMap hC inrLabel).obj e = ue.pair :=
    (congrArg _ ho.symm).trans ((obj_unitHom_comp _ o).trans hue)
  -- the object over three labels with components `x`, `e`, `e`
  have he₃ : (labelMap hC headThree).obj e = zu.triple :=
    (congrArg _ ho.symm).trans ((obj_unitHom_comp _ o).trans hzu)
  let zx : TripleObj hC x e e := ⟨(labelMap hC headThree).obj x,
    (img (h := 𝟙 _) (SegalGamma.hom_ext (by decide +revert)) x).trans (obj_idLabel x),
    (img (h := unitLabel) (SegalGamma.hom_ext (by decide +revert)) x).trans (obj_unitLabel hx₀ ho),
    (img (h := unitLabel) (SegalGamma.hom_ext (by decide +revert)) x).trans (obj_unitLabel hx₀ ho)⟩
  have hz : TripleObj.Bracketing zx ux ux ue ux :=
    ⟨(img (SegalGamma.hom_ext (by decide +revert)) x).trans hux,
      (img (SegalGamma.hom_ext (by decide +revert)) x).trans hux,
      ((img (g := headThree) (g' := lastPair) (h := gammaToZero 1 ≫ SegalGamma.unitHom twoLabel)
        (SegalGamma.hom_ext (by decide +revert)) x).trans
        ((img rfl x).symm.trans ((congrArg _ hx₀).trans hue))),
      (img (SegalGamma.hom_ext (by decide +revert)) x).trans hux⟩
  let G : zu.triple ⟶ zx.triple := (labelHom hC headThree he₃ rfl).obj u
  obtain ⟨Θ, ⟨kh⟩, ⟨km⟩, ⟨kl⟩⟩ := exists_tripleComponents zx zt (𝟙 x) v u
  let gh : (labelHom hC headLabel zu.head_eq zx.head_eq).obj G ≅ u :=
    (labelHomComp hC (h := 𝟙 _) (SegalGamma.hom_ext (by decide +revert)) he₃ rfl zu.head_eq
      zx.head_eq (obj_idLabel e) (obj_idLabel x)).app u ≪≫ (labelHomOfId e x _ _).app u
  let gm : (labelHom hC midLabel zu.mid_eq zx.mid_eq).obj G ≅ 𝟙 e :=
    (labelHomComp hC (h := unitLabel) (SegalGamma.hom_ext (by decide +revert)) he₃ rfl zu.mid_eq
      zx.mid_eq (obj_unitLabel he₀ ho) (obj_unitLabel hx₀ ho)).app u ≪≫
      (unitLabelIso he₀ hx₀ ho).app u
  let gl : (labelHom hC lastLabel zu.last_eq zx.last_eq).obj G ≅ 𝟙 e :=
    (labelHomComp hC (h := unitLabel) (SegalGamma.hom_ext (by decide +revert)) he₃ rfl zu.last_eq
      zx.last_eq (obj_unitLabel he₀ ho) (obj_unitLabel hx₀ ho)).app u ≪≫
      (unitLabelIso he₀ hx₀ ho).app u
  let jh : (labelHom hC headLabel zu.head_eq zt.head_eq).obj (G ≫ Θ) ≅ u :=
    (labelHomCompNat hC headLabel zu.head_eq zx.head_eq zt.head_eq).app (G, Θ) ≪≫
      Bicategory.whiskerRightIso gh _ ≪≫ Bicategory.whiskerLeftIso u kh ≪≫
      Bicategory.rightUnitor u
  let jm : (labelHom hC midLabel zu.mid_eq zt.mid_eq).obj (G ≫ Θ) ≅ v :=
    (labelHomCompNat hC midLabel zu.mid_eq zx.mid_eq zt.mid_eq).app (G, Θ) ≪≫
      Bicategory.whiskerRightIso gm _ ≪≫ Bicategory.leftUnitor _ ≪≫ km
  let jl : (labelHom hC lastLabel zu.last_eq zt.last_eq).obj (G ≫ Θ) ≅ u :=
    (labelHomCompNat hC lastLabel zu.last_eq zx.last_eq zt.last_eq).app (G, Θ) ≪≫
      Bicategory.whiskerRightIso gl _ ≪≫ Bicategory.leftUnitor _ ≪≫ kl
  let i₂ : (labelHom hC sndLabel ue.snd_eq ux.snd_eq).obj
      ((labelHom hC foldLast hu.outerRight hz.outerRight).obj G) ≅ 𝟙 e :=
    (labelHom hC sndLabel ue.snd_eq ux.snd_eq).mapIso ((labelHomComp hC (h := inlLabel)
      (SegalGamma.hom_ext (by decide +revert)) he₃ rfl hu.outerRight hz.outerRight hel
      hux).app u) ≪≫
    (labelHomComp hC (h := unitLabel) (SegalGamma.hom_ext (by decide +revert)) hel hux ue.snd_eq
      ux.snd_eq (obj_unitLabel he₀ ho) (obj_unitLabel hx₀ ho)).app u ≪≫
      (unitLabelIso he₀ hx₀ ho).app u
  let compH := (labelHomComp hC (h := inlLabel) (SegalGamma.hom_ext (by decide +revert)) he₃ rfl
    hu.outerLeft hz.outerLeft hel hux).app u
  obtain ⟨i₁, hi₁, hi₂⟩ := exists_lowerHalf hu ht hz kh jh jm jl i₂
  obtain ⟨ε, hε⟩ := exists_isFinal_upperHalf hu ht hz kh jh jm km
    ((labelHom hC fstLabel ue.fst_eq ux.fst_eq).mapIso compH ≪≫
    (labelHomComp hC (h := 𝟙 _) (SegalGamma.hom_ext (by decide +revert)) hel hux ue.fst_eq
      ux.fst_eq (obj_idLabel e) (obj_idLabel x)).app u ≪≫ (labelHomOfId e x _ _).app u) adj
  refine ⟨ε, fun c θ => ?_⟩
  let i₁' : (labelHom hC fstLabel ue.fst_eq uz.fst_eq).obj
      ((labelHom hC inrLabel her huz).obj u) ≅ 𝟙 e :=
    (labelHomComp hC (h := unitLabel) (SegalGamma.hom_ext (by decide +revert)) her huz ue.fst_eq
      uz.fst_eq (obj_unitLabel he₀ ho) (obj_unitLabel hx₀ ho)).app u ≪≫
      (unitLabelIso he₀ hx₀ ho).app u
  let i₂' : (labelHom hC sndLabel ue.snd_eq uz.snd_eq).obj
      ((labelHom hC inrLabel her huz).obj u) ≅ u :=
    (labelHomComp hC (h := 𝟙 _) (SegalGamma.hom_ext (by decide +revert)) her huz ue.snd_eq
      uz.snd_eq (obj_idLabel e) (obj_idLabel x)).app u ≪≫ (labelHomOfId e x _ _).app u
  obtain ⟨β, hβ⟩ := exists_square hu ht hl hr ho hue hux huz hel her hz compH i₁ i₂ i₁' i₂' jh jm
    jl ε hi₁ hi₂ hε hfull θ
  exact ⟨β, hβ⟩

end FusionFieldTheory.Boundary
