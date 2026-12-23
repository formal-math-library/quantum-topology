import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.TensorFunctor

/-!
# Associativity of the tensor product of 1-morphisms

An object over three labels gives the two bracketed tensor products of its three components.
Between two of them both bracketings of the tensor of three 1-morphisms are the fold of a
1-morphism over three labels, so they are isomorphic, naturally.

## Main definitions and results

* `CobordismLow.DimensionTwo.DualPart.isWeakEquivalence_lift_threeLabel`
* `CobordismLow.DimensionTwo.DualPart.TripleObj`, with `left`, `right`, `outerLeft`, `outerRight`
* `CobordismLow.DimensionTwo.DualPart.TripleObj.assocIso`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge MonoidalCategory
  CartesianMonoidalCategory
open scoped Bicategory

noncomputable section

namespace CobordismLow.DimensionTwo.DualPart

variable {C : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2} (hC : IsSymmetricMonoidalComplete C)

/-- The first of three labels. -/
abbrev headLabel : threeLabel ⟶ oneLabel := SegalGamma.ofFun ![1, 0, 0]

/-- The second of three labels. -/
abbrev midLabel : threeLabel ⟶ oneLabel := SegalGamma.ofFun ![0, 1, 0]

/-- The third of three labels. -/
abbrev lastLabel : threeLabel ⟶ oneLabel := SegalGamma.ofFun ![0, 0, 1]

/-- The first two of three labels. -/
abbrev headPair : threeLabel ⟶ twoLabel := SegalGamma.ofFun ![1, 2, 0]

/-- The last two of three labels. -/
abbrev lastPair : threeLabel ⟶ twoLabel := SegalGamma.ofFun ![0, 1, 2]

/-- The first two of three labels folded, beside the third. -/
abbrev foldHead : threeLabel ⟶ twoLabel := SegalGamma.ofFun ![1, 1, 2]

/-- The first of three labels, beside the last two folded. -/
abbrev foldLast : threeLabel ⟶ twoLabel := SegalGamma.ofFun ![1, 2, 2]

/-- All three labels folded. -/
abbrev foldThree : threeLabel ⟶ oneLabel := SegalGamma.ofFun ![1, 1, 1]

include hC in
/-- Over three labels the cells are levelwise those of the first beside those of the last two. -/
theorem isWeakEquivalence_lift_threeLabel (a b : SimplexCategoryᵒᵖ) :
    IsWeakEquivalence (lift (((cellsMap 1 (C.map headLabel)).app a).app b)
      (((cellsMap 1 (C.map lastPair)).app a).app b)) := by
  let K : (Fin 2 → SimplexCategory)ᵒᵖ := op ((cellIndexFunctor 1 2).obj (a.unop, b.unop))
  let φ := fun i : Bool => (match i with
    | false => headLabel
    | true => lastPair : @Quiver.Hom SegalGamma _ (3 : ℕ) ((cond i 2 1 : ℕ)))
  have hφ : ∀ i γ, φ i ≫ SegalGamma.segalMorphism (cond i 2 1) γ =
      SegalGamma.segalMorphism (1 + 2) (sigmaBoolFinEquiv 1 2 ⟨i, γ⟩) := by
    rintro (_ | _) γ <;> fin_cases γ <;> exact SegalGamma.hom_ext (by decide +revert)
  let F : Bool → SSet.{u} := fun i => (C.obj ((cond i 2 1 : ℕ))).obj K
  let e : ∏ᶜ F ≅ F false ⊗ F true :=
    { hom := lift (Limits.Pi.π _ false) (Limits.Pi.π _ true)
      inv := Limits.Pi.lift fun i => match i with
        | false => fst (F false) (F true)
        | true => snd (F false) (F true)
      hom_inv_id := Limits.Pi.hom_ext _ _ fun i => by cases i <;> simp
      inv_hom_id := by ext : 1 <;> simp }
  have : IsIso e.hom := Iso.isIso_hom e
  have h := (hC.1.isWeakEquivalence_pi_lift_map_app (fun m K => kanComplex_obj hC m K) _ φ
    (sigmaBoolFinEquiv 1 2) hφ K).comp (isWeakEquivalence_of_isIso e.hom)
  have he : Limits.Pi.lift (fun i => (C.map (φ i)).app K) ≫ e.hom =
      lift ((C.map headLabel).app K) ((C.map lastPair).app K) := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · exact (Category.assoc _ _ _).trans ((congrArg (Limits.Pi.lift _ ≫ ·) (lift_fst _ _)).trans
        ((Limits.Pi.lift_π _ _).trans (lift_fst _ _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (Limits.Pi.lift _ ≫ ·) (lift_snd _ _)).trans
        ((Limits.Pi.lift_π _ _).trans (lift_snd _ _).symm))
  rw [he] at h
  exact h

/-- An object over three labels with given components. -/
structure TripleObj (a b c : LabelBicat hC oneLabel) where
  /-- The object over three labels. -/
  triple : LabelBicat hC threeLabel
  head_eq : (labelMap hC headLabel).obj triple = a
  mid_eq : (labelMap hC midLabel).obj triple = b
  last_eq : (labelMap hC lastLabel).obj triple = c

namespace TripleObj

variable {hC} {a b c a' b' c' d d' e e' t t' : LabelBicat hC oneLabel}

/-- The bracketings of an object over three labels: the four tensor products are its images. -/
structure Bracketing (z : TripleObj hC a b c) (l : TensorObj hC a b d) (ol : TensorObj hC d c t)
    (r : TensorObj hC b c e) (or' : TensorObj hC a e t) : Prop where
  left : (labelMap hC headPair).obj z.triple = l.pair
  outerLeft : (labelMap hC foldHead).obj z.triple = ol.pair
  right : (labelMap hC lastPair).obj z.triple = r.pair
  outerRight : (labelMap hC foldLast).obj z.triple = or'.pair

variable (z : TripleObj hC a b c) (z' : TripleObj hC a' b' c')

/-- The three components of a 1-morphism over three labels. -/
def tripleFun : (z.triple ⟶ z'.triple) ⥤ (a ⟶ a') × ((b ⟶ b') × (c ⟶ c')) :=
  (labelHom hC headLabel z.head_eq z'.head_eq).prod'
    ((labelHom hC midLabel z.mid_eq z'.mid_eq).prod' (labelHom hC lastLabel z.last_eq z'.last_eq))

instance : (tripleFun z z').IsEquivalence := by
  obtain ⟨p, rfl, rfl, rfl⟩ := z
  obtain ⟨p', rfl, rfl, rfl⟩ := z'
  let r : TensorObj hC ((labelMap hC midLabel).obj p) ((labelMap hC lastLabel).obj p)
      ((labelMap hC gammaFold).obj ((labelMap hC lastPair).obj p)) :=
    ⟨(labelMap hC lastPair).obj p,
      (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) p).symm,
      (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) p).symm, rfl⟩
  let r' : TensorObj hC ((labelMap hC midLabel).obj p') ((labelMap hC lastLabel).obj p')
      ((labelMap hC gammaFold).obj ((labelMap hC lastPair).obj p')) :=
    ⟨(labelMap hC lastPair).obj p',
      (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) p').symm,
      (labelMap_obj_comp hC (SegalGamma.hom_ext (by decide +revert)) p').symm, rfl⟩
  have h₁ :
      (((labelMap hC headLabel).pairing (labelMap hC lastPair)).mapFunctor p p').IsEquivalence :=
    isEquivalence_mapFunctor_pairing hC _ _ (isWeakEquivalence_lift_threeLabel hC) p p'
  have hr : (TensorObj.pairFun r r').IsEquivalence := TensorObj.isEquivalence_pairFun r r'
  let H := labelHom hC headLabel (x := p) (y := p') rfl rfl
  have hH : (H.prod' (labelHom hC lastPair (x := p) (y := p') rfl rfl)).IsEquivalence := h₁
  have hP : ((𝟭 _).prod (TensorObj.pairFun r r') :
      ((labelMap hC headLabel).obj p ⟶ (labelMap hC headLabel).obj p') × (r.pair ⟶ r'.pair) ⥤
        _).IsEquivalence :=
    (CategoryTheory.Equivalence.refl.prod
      (TensorObj.pairFun r r').asEquivalence).isEquivalence_functor
  have : (H.prod' (labelHom hC lastPair (x := p) (y := p') rfl rfl) ⋙
      (𝟭 _).prod (TensorObj.pairFun r r')).IsEquivalence :=
          @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hH hP
  exact Functor.isEquivalence_of_iso
    (F := H.prod' (labelHom hC lastPair (x := p) (y := p') rfl rfl) ⋙
      (𝟭 _).prod (TensorObj.pairFun r r'))
    (NatIso.prodPair (Iso.refl H) (NatIso.prodPair
      (labelHomComp hC (x := p) (y := p') (g := lastPair) (g' := fstLabel) (h := midLabel)
        (SegalGamma.hom_ext (by decide +revert)) rfl rfl r.fst_eq r'.fst_eq rfl rfl)
      (labelHomComp hC (x := p) (y := p') (g := lastPair) (g' := sndLabel) (h := lastLabel)
        (SegalGamma.hom_ext (by decide +revert)) rfl rfl r.snd_eq r'.snd_eq rfl rfl)))

variable {z z'} {l : TensorObj hC a b d} {ol : TensorObj hC d c t} {r : TensorObj hC b c e}
  {or' : TensorObj hC a e t} {l' : TensorObj hC a' b' d'} {ol' : TensorObj hC d' c' t'}
  {r' : TensorObj hC b' c' e'} {or'' : TensorObj hC a' e' t'}
  (hz : Bracketing z l ol r or') (hz' : Bracketing z' l' ol' r' or'')

include hz in
/-- The fold of the three components. -/
theorem obj_foldThree : (labelMap hC foldThree).obj z.triple = t :=
  (labelMap_obj_comp hC (g := foldHead) (g' := gammaFold) (SegalGamma.hom_ext (by decide +revert))
    z.triple).trans ((congrArg (labelMap hC gammaFold).obj hz.outerLeft).trans ol.fold_eq)

include hz in
/-- The fold of the first two components. -/
theorem obj_headFold : (labelMap hC (SegalGamma.ofFun ![1, 1, 0])).obj z.triple = d :=
  (labelMap_obj_comp hC (g := headPair) (g' := gammaFold) (SegalGamma.hom_ext (by decide +revert))
    z.triple).trans ((congrArg (labelMap hC gammaFold).obj hz.left).trans l.fold_eq)

include hz in
/-- The fold of the last two components. -/
theorem obj_lastFold : (labelMap hC (SegalGamma.ofFun ![0, 1, 1])).obj z.triple = e :=
  (labelMap_obj_comp hC (g := lastPair) (g' := gammaFold) (SegalGamma.hom_ext (by decide +revert))
    z.triple).trans ((congrArg (labelMap hC gammaFold).obj hz.right).trans r.fold_eq)

/-- The bracketing to the left of three 1-morphisms. -/
def leftTensor (l : TensorObj hC a b d) (ol : TensorObj hC d c t) (l' : TensorObj hC a' b' d')
    (ol' : TensorObj hC d' c' t') : (a ⟶ a') × ((b ⟶ b') × (c ⟶ c')) ⥤ (t ⟶ t') :=
  ((𝟭 _).prod (CategoryTheory.Prod.fst _ _) ⋙ TensorObj.tensor l l').prod'
      (CategoryTheory.Prod.snd _ _ ⋙ CategoryTheory.Prod.snd _ _) ⋙ TensorObj.tensor ol ol'

/-- The bracketing to the right of three 1-morphisms. -/
def rightTensor (r : TensorObj hC b c e) (or' : TensorObj hC a e t) (r' : TensorObj hC b' c' e')
    (or'' : TensorObj hC a' e' t') : (a ⟶ a') × ((b ⟶ b') × (c ⟶ c')) ⥤ (t ⟶ t') :=
  (CategoryTheory.Prod.fst _ _).prod' (CategoryTheory.Prod.snd _ _ ⋙ TensorObj.tensor r r') ⋙
    TensorObj.tensor or' or''

include hz hz' in
/-- Associativity, naturally in the three 1-morphisms. -/
def assocIso : leftTensor l ol l' ol' ≅ rightTensor r or' r' or'' :=
  ((Functor.whiskeringLeft _ _ _).obj (tripleFun z z')).preimageIso <|
    Functor.isoWhiskerRight (NatIso.prodPair
      (TensorObj.labelIso l l' (g := headPair) (SegalGamma.hom_ext (by decide +revert))
        (SegalGamma.hom_ext (by decide +revert)) (h := SegalGamma.ofFun ![1, 1, 0])
        (SegalGamma.hom_ext (by decide +revert)) hz.left hz'.left z.head_eq z'.head_eq z.mid_eq
        z'.mid_eq (obj_headFold hz) (obj_headFold hz'))
      (Iso.refl (labelHom hC lastLabel z.last_eq z'.last_eq))) (TensorObj.tensor ol ol') ≪≫
    TensorObj.labelIso ol ol' (g := foldHead) (SegalGamma.hom_ext (by decide +revert))
      (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))
      hz.outerLeft hz'.outerLeft (obj_headFold hz) (obj_headFold hz') z.last_eq z'.last_eq
      (obj_foldThree hz) (obj_foldThree hz') ≪≫
    (TensorObj.labelIso or' or'' (g := foldLast) (SegalGamma.hom_ext (by decide +revert))
      (SegalGamma.hom_ext (by decide +revert)) (SegalGamma.hom_ext (by decide +revert))
      hz.outerRight hz'.outerRight z.head_eq z'.head_eq (obj_lastFold hz) (obj_lastFold hz')
      (obj_foldThree hz) (obj_foldThree hz')).symm ≪≫
    Functor.isoWhiskerRight (NatIso.prodPair (Iso.refl (labelHom hC headLabel z.head_eq z'.head_eq))
      (TensorObj.labelIso r r' (g := lastPair) (SegalGamma.hom_ext (by decide +revert))
        (SegalGamma.hom_ext (by decide +revert)) (h := SegalGamma.ofFun ![0, 1, 1])
        (SegalGamma.hom_ext (by decide +revert)) hz.right hz'.right z.mid_eq z'.mid_eq z.last_eq
        z'.last_eq (obj_lastFold hz) (obj_lastFold hz')).symm) (TensorObj.tensor or' or'')

end TripleObj

end CobordismLow.DimensionTwo.DualPart
