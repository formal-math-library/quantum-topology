import Canon.Models.TangleStacking.IsotopicCSOfIsotopic
import Canon.Models.TangleStacking.TangleMonoidalInstanceCS
import Canon.TensorCat.StrictMonoidal
import Canon.Topology.Knot.RibbonTangle

/-!
# The strict category of ribbon tangles

Words of coloured directed ends and isotopy classes of ribbon tangles form a strict monoidal
category, `TangleStacking.TangObjCS Lab`. It is a category of ribbon tangles.

## Main definitions

* `classOf K`: the class of the ribbon tangle `K`.
* `tangleCategory Lab`: the category as a `RibbonTangleCategory`.
-/

open CategoryTheory MonoidalCategory TangleStacking

universe w

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

variable (Lab : Type w)

/-- A word, as an object of the category of classes of tangles. -/
def ofWord : List (Lab × Bool) ≃ TangObjCS Lab :=
  Equiv.refl _

/-- The tensor product of two words is their concatenation. -/
theorem tensor_ofWord (s t : List (Lab × Bool)) :
    ofWord Lab s ⊗ ofWord Lab t = ofWord Lab (s ++ t) :=
  rfl

/-- The unit object is the empty word. -/
theorem tensorUnit_eq_ofWord : 𝟙_ (TangObjCS Lab) = ofWord Lab [] :=
  rfl

instance : TensorCat.IsStrictMonoidal (TangObjCS Lab) where
  tensor_assoc := tensorObjCS_assoc
  tensor_unit := tensorObjCS_nil_right
  unit_tensor := tensorObjCS_nil_left
  associator_eq := associator_hom_CS
  unitor_tensor_unit_eq := rightUnitor_hom_CS
  unitor_unit_tensor_eq := leftUnitor_hom_CS

variable {Lab}

/-- The class of a tangle, as a morphism between the words of its ends. -/
def classOf (K : RibbonTangle Lab) : ofWord Lab K.source ⟶ ofWord Lab K.target :=
  TangHomCS.mk ⟨K, rfl, rfl⟩

/-- The class of a tangle whose ends are recorded by other words. -/
theorem arrow_classOf {K : RibbonTangle Lab} {x y : TangObjCS Lab} (hs : K.source = x)
    (ht : K.target = y) : Arrow.mk (classOf K) = Arrow.mk (TangHomCS.mk ⟨K, hs, ht⟩ : x ⟶ y) := by
  subst hs ht
  rfl

/-- The class of a stacking is the composite of the classes. -/
theorem mk_stacking {a b b' c a' c' : TangObjCS Lab} (hs : a' = a) (hm : b = b')
    (ht : c = c') (K : {T : RibbonTangle Lab // T.source = a ∧ T.target = b})
    (L : {T : RibbonTangle Lab // T.source = b' ∧ T.target = c})
    (P : {T : RibbonTangle Lab // T.source = a' ∧ T.target = c'}) (h : K.1.IsStacking L.1 P.1) :
    (TangHomCS.mk P : a' ⟶ c') = eqToHom hs ≫ (TangHomCS.mk K : a ⟶ b) ≫ eqToHom hm ≫
      (TangHomCS.mk L : b' ⟶ c) ≫ eqToHom ht := by
  subst hs hm ht
  simpa using (TangHomCS.mk_comp K L P h).symm

/-- The class of a juxtaposition is the tensor product of the classes. -/
theorem mk_juxtaposition {x y x' y' a c : TangObjCS Lab} (hs : a = x ⊗ x') (ht : y ⊗ y' = c)
    (K : {T : RibbonTangle Lab // T.source = x ∧ T.target = y})
    (L : {T : RibbonTangle Lab // T.source = x' ∧ T.target = y'})
    (P : {T : RibbonTangle Lab // T.source = a ∧ T.target = c}) (h : K.1.IsJuxtaposition L.1 P.1) :
    (TangHomCS.mk P : a ⟶ c) =
      eqToHom hs ≫ ((TangHomCS.mk K : x ⟶ y) ⊗ₘ (TangHomCS.mk L : x' ⟶ y')) ≫ eqToHom ht := by
  subst hs ht
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  exact (tensorHomCS_mk_of_isJuxtaposition K L P h).symm

variable (Lab)

/-- **Words and isotopy classes of ribbon tangles form a category of ribbon tangles**, in which the
tensor product is the concatenation of words. -/
def tangleCategory : RibbonTangleCategory Lab (TangObjCS Lab) where
  obj := ofWord Lab
  unit := eqToIso (tensorUnit_eq_ofWord Lab)
  μ s t := eqToIso (tensor_ofWord Lab s t)
  μ_left s := by
    simp only [eqToIso.hom, eqToHom_whiskerRight, eqToHom_trans, leftUnitor_hom_CS]
  μ_right s := by
    simp only [eqToIso.hom, whiskerLeft_eqToHom, eqToHom_trans, rightUnitor_hom_CS]
  μ_assoc r s t := by
    simp only [eqToIso.hom, eqToHom_whiskerRight, whiskerLeft_eqToHom, eqToHom_trans,
      associator_hom_CS]
  toHom := classOf
  toHom_eq_iff K L hs ht :=
    (Iff.of_eq (congrArg (classOf K = ·) (TangHomCS.eqToHom_comp_mk_comp_eqToHom
      (congrArg (ofWord Lab) hs) (congrArg (ofWord Lab) ht.symm) ⟨L, rfl, rfl⟩))).trans
      ((TangHomCS.mk_eq_mk_iff _ _).trans isotopicCS_iff_isotopic)
  exists_toHom {s t} φ := by
    obtain ⟨T, rfl⟩ := TangHomCS.exists_mk φ
    exact ⟨T.1, T.2.1, T.2.2, (TangHomCS.eqToHom_comp_mk_comp_eqToHom
      (congrArg (ofWord Lab) T.2.1) (congrArg (ofWord Lab) T.2.2.symm) T).symm⟩
  toHom_stacking K L P hs hm ht h :=
    mk_stacking (congrArg (ofWord Lab) hs) (congrArg (ofWord Lab) hm) (congrArg (ofWord Lab) ht)
      ⟨K, rfl, rfl⟩ ⟨L, rfl, rfl⟩ ⟨P, rfl, rfl⟩ h
  toHom_juxtaposition K L P hs ht h := by
    refine (mk_juxtaposition ((congrArg (ofWord Lab) hs).trans (tensor_ofWord Lab _ _).symm)
      ((tensor_ofWord Lab _ _).trans (congrArg (ofWord Lab) ht))
      ⟨K, rfl, rfl⟩ ⟨L, rfl, rfl⟩ ⟨P, rfl, rfl⟩ h).trans ?_
    simp only [eqToIso.hom, eqToIso.inv, eqToHom_trans, eqToHom_trans_assoc]
    rfl

end ComparisonTheorems.RibbonTangleFunctor

end
