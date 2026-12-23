/-
Passing to dual objects in a spherical prefusion 2-category.
-/
import Canon.Lemmas.Bicategory.Presemisimple.SimpleIdentity
import Canon.Lemmas.Bicategory.Semistrict.Reverse
import Canon.Lemmas.DouglasReutter.Dimension.Dual
import Canon.Lemmas.DouglasReutter.Moves.Balance
import Canon.Lemmas.DouglasReutter.Reorder.Bend

/-!
# Dual objects

Bending a 1-morphism `f : A ⟶ X` with the fold of `X#` on the left, and a 1-morphism
`g : X# ⟶ A#` with the fold of `A#` on the right, lands in the same category, and both bends are
equivalences.  The resulting equivalence reverses composition, so it carries equivalences of
objects to equivalences of their duals; it matches simple 1-morphisms with simple ones and, by
sphericality, keeps dimensions.  Hence the dual of a simple object is simple, and the duality is a
bijection between the classes of simple objects that keeps components and dimensions.

## Main definitions

* `DouglasReutter.Reorder.dualHom`: the equivalence between the 1-morphisms `A ⟶ X` and
  `X# ⟶ A#`.

## Main results

* `DouglasReutter.Reorder.isSimple_dualObj`: the dual of a simple object is simple.
* `DouglasReutter.Reorder.nonempty_equivalence_dualObj`: equivalent objects have equivalent duals.
* `DouglasReutter.Reorder.simpleDim_dualObj`: a simple object and its dual have the same `d`.
-/

namespace DouglasReutter.Reorder

open CategoryTheory Bicategory SemistrictMonoidal Limits Moves

universe w' w v u

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] {M : SemistrictMonoidal B}
  {P : M.PlanarPivotal} (S : Pivotal P) {A X Y : B}

/-- The bend of the 1-morphisms `X# ⟶ A#` by the fold of `A#` on the right. -/
noncomputable abbrev dualBendR (A X : B) :
    (S.dualObj X ⟶ S.dualObj A) ⥤ (M.tensorObj (S.dualObj X) A ⟶ M.tensorUnit) :=
  M.tensorRight A ⋙ postcomp _ (S.evDual A)

/-- The bend of the 1-morphisms `A ⟶ X` by the fold of `X#` on the left. -/
noncomputable abbrev dualBendL (A X : B) :
    (A ⟶ X) ⥤ (M.tensorObj (S.dualObj X) A ⟶ M.tensorUnit) :=
  M.tensorLeft (S.dualObj X) ⋙ postcomp _ (S.evDual X)

/-- The equivalence between the 1-morphisms `A ⟶ X` and `X# ⟶ A#` given by the two bends. -/
noncomputable def dualHom (A X : B) : (A ⟶ X) ≌ (S.dualObj X ⟶ S.dualObj A) :=
  have : (dualBendL S A X).IsEquivalence := S.isEquivalence_bendLeft A X
  have : (dualBendR S A X).IsEquivalence := S.isEquivalence_bendDual (S.dualObj X) A
  (dualBendL S A X).asEquivalence.trans (dualBendR S A X).asEquivalence.symm

/-- The two bends of a 1-morphism and of the one corresponding to it agree. -/
noncomputable def dualHomIso (f : A ⟶ X) :
    (dualBendR S A X).obj ((dualHom S A X).functor.obj f) ≅ (dualBendL S A X).obj f :=
  have : (dualBendR S A X).IsEquivalence := S.isEquivalence_bendDual (S.dualObj X) A
  (dualBendR S A X).asEquivalence.counitIso.app ((dualBendL S A X).obj f)

/-- The identity of `A` corresponds to that of `A#`. -/
theorem nonempty_dualHom_id (A : B) :
    Nonempty ((dualHom S A A).functor.obj (𝟙 A) ≅ 𝟙 (S.dualObj A)) := by
  have : (dualBendR S A A).IsEquivalence := S.isEquivalence_bendDual (S.dualObj A) A
  exact ⟨(dualBendR S A A).preimageIso (dualHomIso S (𝟙 A) ≪≫ eqToIso (congrArg
    (· ≫ S.evDual A) ((M.tensorLeft_id _ A).trans (M.tensorRight_id A _).symm)))⟩

/-- A composite corresponds to the composite in the reversed order. -/
theorem nonempty_dualHom_comp (f : A ⟶ X) (g : X ⟶ Y) :
    Nonempty ((dualHom S A Y).functor.obj (f ≫ g) ≅
      (dualHom S X Y).functor.obj g ≫ (dualHom S A X).functor.obj f) := by
  have : (dualBendR S A Y).IsEquivalence := S.isEquivalence_bendDual (S.dualObj Y) A
  let f' := (dualHom S A X).functor.obj f
  let g' := (dualHom S X Y).functor.obj g
  let R := (M.tensorRight A).obj g'
  let e₁ : (dualBendR S A Y).obj (g' ≫ f') ≅ R ≫ (dualBendR S A X).obj f' :=
    eqToIso (congrArg (· ≫ S.evDual A) (M.tensorRight_comp A g' f')) ≪≫ α_ _ _ _
  let e₂ : R ≫ (M.tensorLeft (S.dualObj X)).obj f ≫ S.evDual X ≅
      (M.tensorLeft (S.dualObj Y)).obj f ≫ (dualBendR S X Y).obj g' :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (M.interchange g' f).symm (S.evDual X) ≪≫ α_ _ _ _
  let e₃ : (M.tensorLeft (S.dualObj Y)).obj f ≫ (dualBendL S X Y).obj g ≅
      (dualBendL S A Y).obj (f ≫ g) :=
    (α_ _ _ _).symm ≪≫ eqToIso (congrArg (· ≫ S.evDual Y) (M.tensorLeft_comp _ f g).symm)
  exact ⟨(dualBendR S A Y).preimageIso (dualHomIso S (f ≫ g) ≪≫ e₃.symm ≪≫
    whiskerLeftIso _ (dualHomIso S g).symm ≪≫ e₂.symm ≪≫
    whiskerLeftIso R (dualHomIso S f).symm ≪≫ e₁.symm)⟩

/-- Equivalent objects have equivalent duals. -/
theorem nonempty_equivalence_dualObj (he : Nonempty (Bicategory.Equivalence A X)) :
    Nonempty (Bicategory.Equivalence (S.dualObj A) (S.dualObj X)) := by
  obtain ⟨e⟩ := he
  obtain ⟨a⟩ := nonempty_dualHom_id S A
  obtain ⟨x⟩ := nonempty_dualHom_id S X
  obtain ⟨c⟩ := nonempty_dualHom_comp S e.hom e.inv
  obtain ⟨c'⟩ := nonempty_dualHom_comp S e.inv e.hom
  exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
    (a.symm ≪≫ (dualHom S A A).functor.mapIso e.unit ≪≫ c)
    (c'.symm ≪≫ (dualHom S X X).functor.mapIso e.counit ≪≫ x)⟩

/-- Equivalent duals come from equivalent objects. -/
theorem nonempty_equivalence_dualObj_iff :
    Nonempty (Bicategory.Equivalence (S.dualObj A) (S.dualObj X)) ↔
      Nonempty (Bicategory.Equivalence A X) :=
  ⟨fun he => by simpa only [S.dualObj_dualObj] using nonempty_equivalence_dualObj S he,
    nonempty_equivalence_dualObj S⟩

variable [∀ a b : B, Preadditive (a ⟶ b)]

/-- Corresponding 1-morphisms are zero together. -/
theorem isZero_dualHom_iff (f : A ⟶ X) :
    IsZero ((dualHom S A X).functor.obj f) ↔ IsZero f :=
  ⟨fun hz => ((dualHom S A X).inverse.map_isZero hz).of_iso ((dualHom S A X).unitIso.app f),
    fun hz => (dualHom S A X).functor.map_isZero hz⟩

/-- Corresponding 1-morphisms are simple together. -/
theorem simple_dualHom_iff (f : A ⟶ X) : Simple ((dualHom S A X).functor.obj f) ↔ Simple f :=
  simple_obj_iff _ _

variable {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] (h : M.IsPrefusion k)

include h in
/-- The dual of a simple object is simple. -/
theorem isSimple_dualObj (hA : IsSimple A) : IsSimple (S.dualObj A) := by
  have := h.locallyLinear
  have := h.isPresemisimple.simple_id_of_isSimple hA
  obtain ⟨e⟩ := nonempty_dualHom_id S A
  have := (simple_dualHom_iff S (𝟙 A)).2 this
  have : Simple (𝟙 (S.dualObj A)) := Simple.of_iso e.symm
  exact h.isPresemisimple.isSimple_of_simple_id

/-- The duality of simple objects, an involution. -/
def dualSimple : {X : B // IsSimple X} ≃ {X : B // IsSimple X} where
  toFun X := ⟨S.dualObj X.1, isSimple_dualObj S h X.2⟩
  invFun X := ⟨S.dualObj X.1, isSimple_dualObj S h X.2⟩
  left_inv X := Subtype.ext (S.dualObj_dualObj X.1)
  right_inv X := Subtype.ext (S.dualObj_dualObj X.1)

/-- The dual objects of two simple objects lie in one component exactly when the objects do. -/
theorem mk_dualSimple_eq_iff {X Y : {X : B // IsSimple X}} :
    (Quot.mk SameComponent (dualSimple S h X) : SimpleComponents B) =
        Quot.mk _ (dualSimple S h Y) ↔
      (Quot.mk SameComponent X : SimpleComponents B) = Quot.mk _ Y := by
  have := h.locallyLinear
  have key : ∀ {X Y : {X : B // IsSimple X}},
      (Quot.mk SameComponent X : SimpleComponents B) = Quot.mk _ Y →
        (Quot.mk SameComponent (dualSimple S h X) : SimpleComponents B) =
          Quot.mk _ (dualSimple S h Y) := fun {X Y} e => by
    obtain ⟨f, hf⟩ := (simpleComponents_mk_eq_iff h.isPresemisimple).1 e
    exact (Quot.sound ⟨(dualHom S X.1 Y.1).functor.obj f,
      fun hz => hf ((isZero_dualHom_iff S f).1 hz)⟩).symm
  exact ⟨fun e => by simpa [dualSimple, S.dualObj_dualObj] using key e, key⟩

/-- A simple object and its dual have the same number of classes of simple objects in their
components. -/
theorem numSimpleClassesInComponent_dualSimple (X : {X : B // IsSimple X}) :
    numSimpleClassesInComponent (dualSimple S h X) = numSimpleClassesInComponent X :=
  (Nat.card_congr (Quot.congr ((dualSimple S h).subtypeEquiv fun Y => (mk_dualSimple_eq_iff S h
    (X := Y) (Y := X)).symm) fun _ _ => (nonempty_equivalence_dualObj_iff S).symm)).symm

variable [IsAlgClosed k]

/-- Corresponding 1-morphisms have the same dimension, by sphericality. -/
theorem dim_dualHom (hS : S.IsSpherical) (f : A ⟶ X) :
    h.dim S ((dualHom S A X).functor.obj f) = h.dim S f := by
  have hg : S.backTrace (𝟙 ((dualHom S A X).functor.obj f)) =
      P.rightTrace (𝟙 ((dualBendR S A X).obj ((dualHom S A X).functor.obj f))) := by
    rw [backTrace_eq_rightTrace_evDual, CategoryTheory.Functor.map_id, id_whiskerRight]
    rfl
  have hf : S.backTrace (𝟙 f) = P.rightTrace (𝟙 ((dualBendL S A X).obj f)) := by
    rw [← hS.frontTrace_eq_backTrace, Pivotal.frontTrace, CategoryTheory.Functor.map_id,
      id_whiskerRight]
    rfl
  refine congrArg h.endUnitEquiv (hg.trans (Eq.trans ?_ hf.symm))
  rw [← (dualHomIso S f).hom_inv_id, P.toPlanarPivotal.rightTrace_comp_comm,
    (dualHomIso S f).inv_hom_id]

include h in
/-- The category of 1-morphisms between two dual objects has the dimension of that between the
objects. -/
theorem homDim_dualObj (hS : S.IsSpherical) (hA : IsSimple A) (hX : IsSimple X) :
    homDim k (S.dualObj X) (S.dualObj A) = homDim k A X := by
  let E := dualHom S A X
  let F : {x : Quotient (isIsomorphicSetoid (A ⟶ X)) // Simple x.out} →
      {x : Quotient (isIsomorphicSetoid (S.dualObj X ⟶ S.dualObj A)) // Simple x.out} := fun x =>
    ⟨⟦E.functor.obj x.1.out⟧, by
      obtain ⟨e⟩ := Quotient.mk_out (s := isIsomorphicSetoid _) (E.functor.obj x.1.out)
      have := (simple_dualHom_iff S x.1.out).2 x.2
      exact Simple.of_iso e⟩
  have hF : Function.Bijective F := by
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · obtain ⟨e⟩ := Quotient.exact (congrArg Subtype.val hxy)
      exact Subtype.ext (Quotient.out_equiv_out.1 ⟨E.functor.preimageIso e⟩)
    · obtain ⟨f, ⟨e⟩⟩ : ∃ f, Nonempty (E.functor.obj f ≅ y.1.out) :=
        ⟨_, ⟨E.functor.objObjPreimageIso y.1.out⟩⟩
      obtain ⟨r⟩ := Quotient.mk_out (s := isIsomorphicSetoid _) f
      have := y.2
      have : Simple f := (simple_dualHom_iff S f).1 (Simple.of_iso e)
      refine ⟨⟨⟦f⟧, Simple.of_iso r⟩, Subtype.ext ?_⟩
      exact (Quotient.sound (s := isIsomorphicSetoid _)
        (show IsIsomorphic _ _ from ⟨E.functor.mapIso r ≪≫ e⟩)).trans (Quotient.out_eq y.1)
  refine (finsum_eq_of_bijective F hF fun x => ?_).symm
  have := x.2
  have := (F x).2
  obtain ⟨e⟩ := Quotient.mk_out (s := isIsomorphicSetoid _) (E.functor.obj x.1.out)
  have hA' := isSimple_dualObj S h hA
  have hX' := isSimple_dualObj S h hX
  refine mul_left_cancel₀ (mul_ne_zero (h.objDim_ne_zero S hX) (h.objDim_ne_zero S hA)) ?_
  rw [← dim_mul_dim_dual h S hA hX, dim_dual h S, mul_comm (h.objDim S X),
    ← h.objDim_dualObj S hS A, ← h.objDim_dualObj S hS X,
    ← dim_mul_dim_dual h S hX' hA' (F x).1.out, dim_dual h S, dim_congr_iso h S e,
    dim_dualHom S h hS]

/-- A simple object and its dual have the same `d`. -/
theorem simpleDim_dualObj (hS : S.IsSpherical) (hA : IsSimple A) :
    h.simpleDim S ⟨S.dualObj A, isSimple_dualObj S h hA⟩ = h.simpleDim S ⟨A, hA⟩ := by
  rw [IsPrefusion.simpleDim, IsPrefusion.simpleDim, h.objDim_dualObj S hS,
    homDim_dualObj S h hS hA hA]
  exact congrArg (fun n : ℕ => _ * (n : k))
    (numSimpleClassesInComponent_dualSimple S h ⟨A, hA⟩)

end DouglasReutter.Reorder
