import Canon.Lemmas.ClassicalLanglands.ChernClass.FrameSplitting
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.MayerVietoris
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# The first Chern class on the union of two opens with frames

Let `L` have frames `e` on `U` and `e' = g e` on `V`. On `U ⊔ V` the Chern class of `L` is, up to
sign, the connecting class of the cover composed with the class of `dlog g` in `Ext¹` of
`O_{U ⊓ V}` by `O`. So the class does not kill `v` in `Ext^p(O, M)` if that class times `v` is not
a difference of classes on `U` and on `V`.

## Main definitions

* `ClassicalLanglands.frameClass`: the class of `dlog g`.

## Main results

* `ClassicalLanglands.ι_comp_chernClass`: the formula.
* `ClassicalLanglands.chernClass_comp_ne_zero_of_frames`: the criterion.
-/

universe u


noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

namespace ExtExternal

variable {C : Type*} [Category* C] [Abelian C] [HasExt C]

/-- Two classes of degree one composed, pulled back along a map over which one of them is the
image of a class that anticommutes with a connecting class. -/
theorem comp_comp_eq_neg {O O' O'' N N' N'' Z : C} (a : Ext O N 1) (b : Ext N Z 1)
    (a' : Ext O' N' 1) (a'' : Ext O'' N'' 1) (m : Ext O' O'' 1) (m' : Ext N' N'' 1) {i : O' ⟶ O}
    {j : N' ⟶ N} {φ : N'' ⟶ Z}
    (e₁ : a'.comp (Ext.mk₀ j) (add_zero 1) = (Ext.mk₀ i).comp a (zero_add 1))
    (e₂ : m'.comp (Ext.mk₀ φ) (add_zero 1) = (Ext.mk₀ j).comp b (zero_add 1))
    (e₃ : m.comp a'' (rfl : 1 + 1 = 2) + a'.comp m' rfl = 0) :
    (Ext.mk₀ i).comp (a.comp b rfl) (zero_add 2) =
      -(m.comp (a''.comp (Ext.mk₀ φ) (add_zero 1)) rfl) := by
  rw [← Ext.comp_assoc _ _ _ (zero_add 1) rfl (by lia), ← e₁,
    Ext.comp_assoc _ _ _ (add_zero 1) (zero_add 1) (by lia), ← e₂,
    ← Ext.comp_assoc _ _ _ rfl (add_zero 1) (by lia), eq_neg_of_add_eq_zero_right e₃, Ext.neg_comp,
    Ext.comp_assoc _ _ _ rfl (add_zero 1) (by lia)]

/-- A class on a biproduct composed with the difference map is the difference of its parts. -/
theorem mk₀_lift_neg_comp {A P Q M : C} (a : A ⟶ P) (b : A ⟶ Q) {n : ℕ} (x : Ext (P ⊞ Q) M n) :
    (Ext.mk₀ (biprod.lift a (-b))).comp x (zero_add n) =
      (Ext.mk₀ a).comp ((Ext.mk₀ biprod.inl).comp x (zero_add n)) (zero_add n) -
        (Ext.mk₀ b).comp ((Ext.mk₀ biprod.inr).comp x (zero_add n)) (zero_add n) := by
  rw [Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc, biprod.lift_eq, Preadditive.neg_comp,
    Ext.mk₀_add, Ext.add_comp, Ext.mk₀_neg, Ext.neg_comp, sub_eq_add_neg]

/-- If a class restricts to minus a connecting class times `a` and kills `v`, then `a` times `v`
comes from the middle term. -/
theorem exists_eq_of_neg_comp_comp_eq_zero {S : ShortComplex C} (hS : S.ShortExact) {O N : C}
    {c : Ext O N 2} {i : S.X₃ ⟶ O} {a : Ext S.X₁ N 1} {M : C} {p : ℕ} (v : Ext N M p)
    (e : (Ext.mk₀ i).comp c (zero_add 2) = -(hS.extClass.comp a rfl))
    (h0 : c.comp v (rfl : 2 + p = 2 + p) = 0) :
    ∃ x : Ext S.X₂ M (1 + p), (Ext.mk₀ S.f).comp x (zero_add (1 + p)) = a.comp v rfl := by
  refine Ext.contravariant_sequence_exact₁ hS M (a.comp v rfl)
    (by lia : 1 + (1 + p) = 2 + p) ?_
  rw [← Ext.comp_assoc _ _ _ (rfl : 1 + 1 = 2) rfl (by lia), ← neg_eq_zero, ← Ext.neg_comp, ← e,
    Ext.comp_assoc _ _ _ (zero_add 2) rfl (by lia), h0, Ext.comp_zero]

end ExtExternal

end

noncomputable section

namespace ClassicalLanglands

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
  TopologicalSpace DerivedGeometry LanglandsStatement

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

attribute [local instance] SheafOfModules.hasExt

set_option synthInstance.maxHeartbeats 400000

variable {L : X.left.Modules} (hL : HasFrames L) {U V : X.left.Opens} {e : Γ(L, U)}
  {e' : Γ(L, V)} (he : IsFrame L e) (he' : IsFrame L e')

/-- The class of the logarithmic derivative of the change of frame on the intersection: the
augmentation extension there, pushed out by the transition. -/
def frameClass :
    Ext (sectionsSupportedIn (structureModule X) (U ⊓ V)) (structureModule X) 1 :=
  (((augmentationSequence_shortExact X).map_of_exact
    (sectionsSupportedInFunctor (U ⊓ V))).extClass).comp
      (Ext.mk₀ (frameTransition he hL he')) (add_zero 1)

/-- On the union the Chern class is minus the connecting class of the cover times the class of
the change of frame. -/
theorem ι_comp_chernClass :
    (Ext.mk₀ (sectionsSupportedInι (structureModule X) (U ⊔ V))).comp (chernClass X L hL)
        (zero_add 2) =
      -((shortExact_mayerVietoris U V (structureModule X)).extClass.comp (frameClass hL he he')
        rfl) := by
  let A := augmentationSequence X
  have hA : A.ShortExact := augmentationSequence_shortExact X
  let f₁ : A.map (sectionsSupportedInFunctor (U ⊔ V)) ⟶ A :=
    ShortComplex.homMk (sectionsSupportedInι A.X₁ (U ⊔ V)) (sectionsSupportedInι A.X₂ (U ⊔ V))
      (sectionsSupportedInι A.X₃ (U ⊔ V)) (sectionsSupportedInMap_ι A.f (U ⊔ V)).symm
      (sectionsSupportedInMap_ι A.g (U ⊔ V)).symm
  have e₁ := ShortComplex.ShortExact.extClass_naturality
    (hA.map_of_exact (sectionsSupportedInFunctor (U ⊔ V))) hA f₁
  let f₂ : ShortComplex.mk ((mayerVietorisLeft U V).app (augmentationIdeal X))
      ((mayerVietorisRight U V).app (augmentationIdeal X))
      (mayerVietorisLift_desc U V (augmentationIdeal X)) ⟶ logSequence X L :=
    ShortComplex.homMk (frameTransition he hL he')
      (biprod.desc (frameSplitting he) (frameSplitting he'))
      (sectionsSupportedInι (augmentationIdeal X) (U ⊔ V))
      (by
        refine (frameTransition_comp he hL he').trans ?_
        refine Eq.trans ?_ biprod.lift_desc.symm
        rw [Preadditive.neg_comp, ← sub_eq_add_neg])
      (by
        apply biprod.hom_ext'
        · refine (biprod.inl_desc_assoc _ _ _).trans ((frameSplitting_comp he).trans ?_)
          exact ((biprod.inl_desc_assoc _ _ _).trans (sectionsSupportedInOfLE_ι _ _)).symm
        · refine (biprod.inr_desc_assoc _ _ _).trans ((frameSplitting_comp he').trans ?_)
          exact ((biprod.inr_desc_assoc _ _ _).trans (sectionsSupportedInOfLE_ι _ _)).symm)
  have e₂ := ShortComplex.ShortExact.extClass_naturality
    (shortExact_mayerVietoris U V (augmentationIdeal X)) (logSequence_shortExact X L hL) f₂
  have e₃ := extClass_mayerVietoris_anticomm U V hA
  exact ExtExternal.comp_comp_eq_neg hA.extClass (logSequence_shortExact X L hL).extClass
    (hA.map_of_exact (sectionsSupportedInFunctor (U ⊔ V))).extClass
    (hA.map_of_exact (sectionsSupportedInFunctor (U ⊓ V))).extClass
    (shortExact_mayerVietoris U V A.X₃).extClass (shortExact_mayerVietoris U V A.X₁).extClass
    e₁ e₂ e₃

/-- If the class of the change of frame times `v` is not a difference of classes on the two opens,
the Chern class does not kill `v`. -/
theorem chernClass_comp_ne_zero_of_frames {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {p : ℕ} (v : Ext (structureModule X) M p)
    (hv : ∀ (y : Ext (sectionsSupportedIn (structureModule X) U) M (1 + p))
        (z : Ext (sectionsSupportedIn (structureModule X) V) M (1 + p)),
      (Ext.mk₀ (sectionsSupportedInOfLE (structureModule X) inf_le_left)).comp y
          (zero_add (1 + p)) -
        (Ext.mk₀ (sectionsSupportedInOfLE (structureModule X) inf_le_right)).comp z
          (zero_add (1 + p)) ≠ (frameClass hL he he').comp v rfl) :
    (chernClass X L hL).comp v (rfl : 2 + p = 2 + p) ≠ 0 := by
  intro h0
  obtain ⟨x, hx⟩ := ExtExternal.exists_eq_of_neg_comp_comp_eq_zero
    (shortExact_mayerVietoris U V (structureModule X)) v (ι_comp_chernClass hL he he') h0
  exact hv _ _ ((ExtExternal.mk₀_lift_neg_comp _ _ x).symm.trans hx)

end ClassicalLanglands

end
