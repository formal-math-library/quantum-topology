/-
Tests for normalised pairs on the end of a ribbon category.
-/
import Canon.CategoryTheory.Monoidal.BPHopf.Factorizable
import Canon.CategoryTheory.Monoidal.Ribbon.LyubashenkoNormalization
import Canon.Lemmas.CategoryTheory.Monoidal.CrossedRelation
import Canon.Lemmas.CategoryTheory.Monoidal.EquivariantRelation
import Canon.Lemmas.TensorCat.LyubashenkoEndHopf
import Canon.Lemmas.TensorCat.SingleObjAction
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Basic

/-!
# Tests for factorizing pairs

For a BP Hopf algebra on the end with the same structure the pair of its integrals is factorizing
exactly when it is factorizable; a factorizing pair is the same as a normalised two-sided pair
matched by the copairing, and the zero pair is none.  Among equivariant relations the copairing of
the end is the pair of neutral elements: a pair exists for the trivial group, whereas for the
symmetric group on three letters none does, the category being symmetric and not trivial.

Among crossed relations the braiding is not symmetric and the ribbon morphism is not the
identity: the copairing of the end matches the pair `(d, a)` of degree and element with
`(a⁻¹, d⁻¹)`, so the form at the neutral element and the pairs of degree one are a factorizing
pair.

In the one-object category of the scalars of a field the end is the object, and the factorizing
pairs are `(1, 1)` and `(-1, -1)`.
-/

namespace CategoryTheory.RibbonCategory.LyubashenkoNormalizationSanity

open MonoidalCategory EquivariantRel

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] [RibbonCategory C]

/-- For a BP Hopf algebra on the end with the same structure the pair of its integrals is
factorizing exactly when the algebra is factorizable. -/
theorem isFactorizingPair_iff_isFactorizable (E : LyubashenkoEnd C) (H : BPHopfObj E.obj)
    (hmul : H.hopf.toBimonObj.toMonObj.mul = E.mul)
    (hone : H.hopf.toBimonObj.toMonObj.one = E.one)
    (hcomul : H.hopf.toBimonObj.toComonObj.comul = E.comul)
    (hcounit : H.hopf.toBimonObj.toComonObj.counit = E.counit)
    (hantipode : H.hopf.antipode = E.antipode) (hribbon : H.ribbon = E.ribbon) :
    E.IsFactorizingPair H.integral H.cointegral ↔ H.IsFactorizable := by
  have hw : H.copairing ≫ H.integral ▷ E.obj ≫ (λ_ E.obj).hom =
      E.one ≫ E.ribbon.inv ≫ E.comul ≫ (E.ribbon.hom ⊗ₘ E.ribbon.hom) ≫
        H.integral ▷ E.obj ≫ (λ_ E.obj).hom := by
    rw [H.copairing_eq, hone, hcomul, hribbon]
    simp only [Category.assoc]
  rw [BPHopfObj.IsFactorizable, hw]
  exact ⟨fun h => h.copairing_integral, fun h =>
    ⟨hcomul ▸ hone ▸ H.comul_integral, hmul ▸ hcounit ▸ H.cointegral_mul, H.cointegral_integral,
      hantipode ▸ H.cointegral_antipode, hantipode ▸ H.antipode_integral, h⟩⟩

/-- An element matched with a form is unique. -/
theorem isFactorizingPair_unique (E : LyubashenkoEnd C) {l : E.obj ⟶ 𝟙_ C}
    {L L' : 𝟙_ C ⟶ E.obj} (h : E.IsFactorizingPair l L) (h' : E.IsFactorizingPair l L') : L = L' :=
  h.copairing_integral.symm.trans h'.copairing_integral

/-- A factorizing pair is the same as a normalised pair of a two-sided integral and a two-sided
cointegral that the copairing matches. -/
theorem isFactorizingPair_iff_twoSided (E : LyubashenkoEnd C) (l : E.obj ⟶ 𝟙_ C)
    (L : 𝟙_ C ⟶ E.obj) :
    E.IsFactorizingPair l L ↔
      E.IsTwoSidedIntegral l ∧ E.IsTwoSidedCointegral L ∧ L ≫ l = 𝟙 (𝟙_ C) ∧
        E.one ≫ E.ribbon.inv ≫ E.comul ≫ (E.ribbon.hom ⊗ₘ E.ribbon.hom) ≫
          l ▷ E.obj ≫ (λ_ E.obj).hom = L := by
  constructor
  · intro h
    have hl := E.isTwoSidedIntegral_iff_comul.2 h.comul_integral
    exact ⟨hl, (LyubashenkoEnd.isTwoSidedCointegral_iff_antipode hl h.cointegral_mul
      h.cointegral_integral).2 h.cointegral_antipode, h.cointegral_integral, h.copairing_integral⟩
  · rintro ⟨hl, hL, hLl, hf⟩
    exact ⟨hl.1, hL.1, hLl, LyubashenkoEnd.cointegral_comp_antipode hl hL hLl,
      LyubashenkoEnd.antipode_comp_integral hl hL hLl, hf⟩

/-- Where the identity of the unit is not zero, the zero pair is not factorizing. -/
theorem not_isFactorizingPair_zero [Limits.HasZeroMorphisms C] (E : LyubashenkoEnd C)
    (h : 𝟙 (𝟙_ C) ≠ 0) : ¬ E.IsFactorizingPair 0 0 := fun hp =>
  h (by rw [← hp.cointegral_integral, Limits.comp_zero])

variable {G : Type} [Group G]

/-- The end of equivariant relations: the group under conjugation. -/
def groupEnd (G : Type) [Group G] : LyubashenkoEnd (EquivariantRel G) where
  obj := conjugation G
  π := actionGraph
  dinatural := actionGraph_dinatural
  universal := actionGraph_universal
  mul := groupMul
  mul_π := groupMul_actionGraph
  one := groupOne
  one_π := groupOne_actionGraph
  counit := groupTotal
  counit_π := actionGraph_unit
  comul := groupDiag
  comul_π := groupDiag_actionGraph
  antipode := groupInv
  antipode_π := groupInv_actionGraph
  ribbon := Iso.refl _
  ribbon_π := ribbon_actionGraph

/-- The element matched with a form is supported at the neutral element, where the form is. -/
theorem copairing_groupEnd {l : conjugation G ⟶ 𝟙_ (EquivariantRel G)}
    {L : 𝟙_ (EquivariantRel G) ⟶ conjugation G} (hl : (groupEnd G).IsFactorizingPair l L) (h : G) :
    L.rel PUnit.unit h ↔ h = 1 ∧ l.rel (1 : G) PUnit.unit := by
  refine (iff_of_eq (congrArg (fun q : 𝟙_ (EquivariantRel G) ⟶ conjugation G =>
    q.rel PUnit.unit h) hl.copairing_integral)).symm.trans ?_
  simp [groupEnd, groupDiag, groupOne]

/-- Example: for the trivial group the full form and the full element are a factorizing pair. -/
theorem exists_pair_trivial :
    ∃ (l : conjugation PUnit ⟶ 𝟙_ (EquivariantRel PUnit))
      (L : 𝟙_ (EquivariantRel PUnit) ⟶ conjugation PUnit),
      (groupEnd PUnit).IsFactorizingPair l L := by
  refine ⟨⟨fun _ _ => True, fun _ _ _ _ _ => trivial⟩, ⟨fun _ _ => True, fun _ _ _ _ _ => trivial⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
  · ext ⟨⟩ ⟨⟩
    simp [groupEnd, groupMul, groupOne, groupTotal, groupDiag, groupInv]

/-- The pair of empty relations is not factorizing: the value one is missing. -/
theorem not_isFactorizingPair_empty :
    ¬ (groupEnd (Equiv.Perm (Fin 3))).IsFactorizingPair ⟨fun _ _ => False, fun _ _ _ _ e => e⟩
      ⟨fun _ _ => False, fun _ _ _ _ e => e⟩ := fun h => by
  have e := congrArg (fun q : 𝟙_ (EquivariantRel (Equiv.Perm (Fin 3))) ⟶ 𝟙_ _ =>
    q.rel PUnit.unit PUnit.unit) h.cointegral_integral
  simp at e

/-- Non-example: for the symmetric group on three letters there is no factorizing pair. -/
theorem not_exists_pair_perm :
    ¬ ∃ (l : conjugation (Equiv.Perm (Fin 3)) ⟶ 𝟙_ (EquivariantRel (Equiv.Perm (Fin 3))))
      (L : 𝟙_ (EquivariantRel (Equiv.Perm (Fin 3))) ⟶ conjugation (Equiv.Perm (Fin 3))),
      (groupEnd (Equiv.Perm (Fin 3))).IsFactorizingPair l L := by
  rintro ⟨l, L, hp⟩
  have hf := copairing_groupEnd hp
  have e1 := congrArg (fun q : 𝟙_ (EquivariantRel (Equiv.Perm (Fin 3))) ⟶ 𝟙_ _ =>
    q.rel PUnit.unit PUnit.unit) hp.cointegral_integral
  simp at e1
  obtain ⟨(x : Equiv.Perm (Fin 3)), hx, -⟩ := e1
  have e2 := congrArg
    (fun q : conjugation (Equiv.Perm (Fin 3)) ⟶ conjugation (Equiv.Perm (Fin 3)) =>
      q.rel (x⁻¹ * Equiv.swap 0 1 : Equiv.Perm (Fin 3)) (Equiv.swap 0 1 : Equiv.Perm (Fin 3)))
    hp.cointegral_mul
  simp [groupEnd, groupMul, groupTotal] at e2
  have h2 := ((hf _).1 (e2.1 ⟨x, hx, by group⟩)).1
  revert h2
  decide

/-- The copairing among crossed relations exchanges degrees and elements and inverts them. -/
theorem copairing_fullEnd {A : Type} [CommGroup A]
    {l : AbelianCrossedRel.fullObj A ⟶ 𝟙_ (AbelianCrossedRel A)}
    {L : 𝟙_ (AbelianCrossedRel A) ⟶ AbelianCrossedRel.fullObj A}
    (h : (AbelianCrossedRel.fullEnd A).IsFactorizingPair l L) (d a : A) :
    L.val.rel PUnit.unit (d, a) ↔ l.val.rel (a⁻¹, d⁻¹) PUnit.unit := by
  refine (iff_of_eq (congrArg (fun q : 𝟙_ (AbelianCrossedRel A) ⟶ AbelianCrossedRel.fullObj A =>
    q.val.rel PUnit.unit (d, a)) h.copairing_integral)).symm.trans ?_
  simp [AbelianCrossedRel.fullEnd]
  aesop

/-- Example: among crossed relations over a commutative group, whose braiding is not symmetric
unless the group is trivial, the form at the neutral element and the pairs of degree one are a
factorizing pair. -/
theorem isFactorizingPair_crossed (A : Type) [CommGroup A] :
    (AbelianCrossedRel.fullEnd A).IsFactorizingPair
      (AbelianCrossedRel.fullHom (fun p _ => p.2 = 1) (fun _ _ _ h => h) fun _ _ _ => rfl)
      ⟨⟨fun _ p => p.1 = 1, fun _ _ _ _ h => h⟩, fun _ _ _ => rfl⟩ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext ⟨d, a⟩ ⟨e, b⟩
    simp [AbelianCrossedRel.fullEnd]
    exact ⟨fun h => ⟨h.2.2.symm, h.2.1.trans h.2.2.symm⟩,
      fun h => ⟨⟨e⁻¹ * d, mul_inv_cancel_left e d⟩, h.2.trans h.1.symm, h.1.symm⟩⟩
  · ext ⟨d, a⟩ ⟨e, b⟩
    simp [AbelianCrossedRel.fullEnd]
    have h : ∃ x, b = x * a := ⟨b * a⁻¹, (inv_mul_cancel_right b a).symm⟩
    aesop
  · ext ⟨⟩ ⟨⟩
    simp
    exact ⟨(1, 1), rfl, rfl⟩
  · ext ⟨⟩ ⟨d, a⟩
    simp [AbelianCrossedRel.fullEnd]
    have h : ∃ x, a = x⁻¹ := ⟨a⁻¹, (inv_inv a).symm⟩
    aesop
  · ext ⟨d, a⟩ ⟨⟩
    simp [AbelianCrossedRel.fullEnd]
  · ext ⟨⟩ ⟨d, a⟩
    simp [AbelianCrossedRel.fullEnd]
    have h : ∃ x, a = x⁻¹ := ⟨a⁻¹, (inv_inv a).symm⟩
    aesop

/-- The total form and element among crossed relations have value one and are matched by the
copairing, but are no factorizing pair, the form being no integral. -/
theorem not_isFactorizingPair_total :
    ¬ (AbelianCrossedRel.fullEnd (Multiplicative (ZMod 3))).IsFactorizingPair
      (AbelianCrossedRel.fullHom (fun _ _ => True) (fun _ _ _ h => h) fun _ _ _ => rfl)
      ⟨⟨fun _ _ => True, fun _ _ _ _ h => h⟩, fun _ _ _ => rfl⟩ := by
  intro hp
  have := congrArg (fun q : AbelianCrossedRel.fullObj (Multiplicative (ZMod 3)) ⟶
    AbelianCrossedRel.fullObj (Multiplicative (ZMod 3)) =>
      q.val.rel (1, Multiplicative.ofAdd (1 : ZMod 3)) (1, Multiplicative.ofAdd (1 : ZMod 3)))
    hp.comul_integral
  simp [AbelianCrossedRel.fullEnd] at this

/-! ### The category of scalars -/

section Scalars

attribute [local instance] SingleObj.commMonoidalCategory

/-- The one-object category of the scalars of the field with five elements is symmetric. -/
local instance scalarBraided : BraidedCategory (SingleObj (ZMod 5)) where
  braiding _ _ := Iso.refl _
  braiding_naturality_right _ _ _ f := mul_comm (1 : ZMod 5) (show ZMod 5 from f)
  braiding_naturality_left f _ := mul_comm (1 : ZMod 5) (show ZMod 5 from f)
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl

/-- The object of the category of scalars is its own dual. -/
local instance scalarRigid : RightRigidCategory (SingleObj (ZMod 5)) where
  rightDual X := { rightDual := X, exact := ⟨(1 : ZMod 5), (1 : ZMod 5), rfl, rfl⟩ }

/-- The category of scalars is a ribbon category with the twist one. -/
local instance scalarRibbon : RibbonCategory (SingleObj (ZMod 5)) where
  twist _ := Iso.refl _
  twist_naturality f := mul_comm (1 : ZMod 5) (show ZMod 5 from f)
  twist_tensor _ _ := rfl
  twist_rightDual _ := rfl

/-- The end of the category of scalars is its object. -/
def scalarEnd : LyubashenkoEnd (SingleObj (ZMod 5)) where
  obj := SingleObj.star _
  π _ := (1 : ZMod 5)
  dinatural f :=
    (by decide : ∀ c : ZMod 5, c * 1 = 1 * 1 * 1 * c * 1 * 1 * 1) f
  universal _ g _ := ⟨g (SingleObj.star _), fun _ => one_mul (M := ZMod 5) _, fun _ hh =>
    (one_mul (M := ZMod 5) _).symm.trans (hh (SingleObj.star _))⟩
  mul := (1 : ZMod 5)
  mul_π _ := rfl
  one := (1 : ZMod 5)
  one_π _ := rfl
  counit := (1 : ZMod 5)
  counit_π := rfl
  comul := (1 : ZMod 5)
  comul_π _ _ := rfl
  antipode := (1 : ZMod 5)
  antipode_π _ := rfl
  ribbon := Iso.refl _
  ribbon_π _ := rfl

/-- Among the scalars of the field with five elements the factorizing pairs are `(1, 1)` and
`(-1, -1)`: axiom (f) matches a form with the element given by the same scalar, and the two have
value one. -/
theorem isFactorizingPair_scalars (a b : ZMod 5) :
    scalarEnd.IsFactorizingPair a b ↔ b = a ∧ (a = 1 ∨ a = -1) := by
  have key : ∀ a b : ZMod 5, a * b = 1 ∧ a = b ↔ b = a ∧ (a = 1 ∨ a = -1) := by decide
  have hf : scalarEnd.one ≫ scalarEnd.ribbon.inv ≫ scalarEnd.comul ≫
      (scalarEnd.ribbon.hom ⊗ₘ scalarEnd.ribbon.hom) ≫
        (show scalarEnd.obj ⟶ 𝟙_ _ from a) ▷ scalarEnd.obj ≫ (λ_ scalarEnd.obj).hom =
      (show 𝟙_ _ ⟶ scalarEnd.obj from a) :=
    (by decide : ∀ c : ZMod 5, 1 * c * (1 * 1) * 1 * 1 * 1 = c) a
  rw [← key]
  refine ⟨fun h => ⟨h.cointegral_integral, hf.symm.trans h.copairing_integral⟩, ?_⟩
  rintro ⟨h, rfl⟩
  refine ⟨?_, ?_, h, ?_, ?_, hf⟩
  · exact (by decide : ∀ c : ZMod 5, 1 * c * 1 = 1 * c) a
  · exact (by decide : ∀ c : ZMod 5, 1 * c * 1 = c * 1) a
  · exact (by decide : ∀ c : ZMod 5, 1 * c = c) a
  · exact (by decide : ∀ c : ZMod 5, c * 1 = c) a

end Scalars

end CategoryTheory.RibbonCategory.LyubashenkoNormalizationSanity
