import Canon.Lemmas.CategoryTheory.Triangulated.CompactLocalizing
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# Conservative right adjoints generate under triangles and coproducts

Let `R a : C ⥤ B a` be exact functors with left adjoints `L a`, which preserve countable
coproducts and jointly detect zero objects.  Then the objects `L a (R a X)` lie in no proper
triangulated property of `C` closed under coproducts: the cone of the sum of the counits at `X`
is killed by every `R a`, so the telescope of iterated cones vanishes.  This is the homotopy
category form of the monadicity of conservative right adjoints which preserve colimits; it needs
no compact objects and no smallness of morphism sets.

## Main results

* `CategoryTheory.Triangulated.CompactLocalizing.isIso_oneSubShift_of_forall_map_eq_zero`;
* `CategoryTheory.Triangulated.CompactLocalizing.prop_of_conservative`: the criterion.
-/

universe w

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Triangulated.CompactLocalizing

variable {C : Type*} [Category* C] [HasShift C ℤ] [HasZeroObject C] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCoproducts.{w} C]
  {A : Type w} {B : A → Type*} [∀ a, Category (B a)] [∀ a, HasShift (B a) ℤ]
  [∀ a, HasZeroObject (B a)] [∀ a, Preadditive (B a)]
  [∀ a (n : ℤ), (shiftFunctor (B a) n).Additive] [∀ a, Pretriangulated (B a)]
  (R : ∀ a, C ⥤ B a) [∀ a, (R a).CommShift ℤ] [∀ a, (R a).IsTriangulated]
  [∀ a, PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) (R a)]

/-- If exact functors which preserve countable coproducts and detect zero objects kill every step
of a sequence, then one minus the shift is invertible on the coproduct of the sequence. -/
theorem isIso_oneSubShift_of_forall_map_eq_zero
    (hR : ∀ X : C, (∀ a, IsZero ((R a).obj X)) → IsZero X) (W : ℕ → C)
    (t : ∀ n, W n ⟶ W (n + 1)) (ht : ∀ a k, (R a).map (t k) = 0) :
    IsIso (oneSubShift.{w} W t) := by
  obtain ⟨Z, φ, δ, hT⟩ := distinguished_cocone_triangle (oneSubShift.{w} W t)
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hR Z fun a => ?_)
  refine (Triangle.isZero₃_iff_isIso₁ _ ((R a).map_distinguished _ hT)).2 ?_
  have h : (R a).map (oneSubShift.{w} W t) = 𝟙 _ := by
    refine (isColimitOfPreserves (R a) (coproductIsCoproduct _)).hom_ext fun ⟨⟨k⟩⟩ => ?_
    refine ((R a).map_comp _ _).symm.trans (Eq.trans ?_ (Category.comp_id _).symm)
    refine (congrArg (R a).map (ι_oneSubShift W t k)).trans ?_
    rw [Functor.map_sub, Functor.map_comp, ht a k, zero_comp, sub_zero]
    rfl
  change IsIso ((R a).map (oneSubShift.{w} W t))
  rw [h]
  infer_instance

variable [IsTriangulated C] (Q : ObjectProperty C) [Q.IsTriangulated]
  [Q.IsClosedUnderIsomorphisms] [∀ J : Type w, Q.IsClosedUnderColimitsOfShape (Discrete J)]
  {L : ∀ a, B a ⥤ C}

/-- **Conservative right adjoints generate**: a triangulated property closed under coproducts
which holds at all `L a (R a X)` holds everywhere, when the exact right adjoints `R a` preserve
coproducts and jointly detect zero objects. -/
theorem prop_of_conservative (adj : ∀ a, L a ⊣ R a)
    (hR : ∀ X : C, (∀ a, IsZero ((R a).obj X)) → IsZero X)
    (hQ : ∀ a X, Q ((L a).obj ((R a).obj X))) (X : C) : Q X := by
  have hkill : ∀ Y : C, ∃ (Y' : C) (p : Y ⟶ Y'), Q.trW p ∧ ∀ a, (R a).map p = 0 := by
    intro Y
    let q : (∐ fun a => (L a).obj ((R a).obj Y)) ⟶ Y :=
      Sigma.desc fun a => (adj a).counit.app Y
    obtain ⟨Y', p, δ, hT⟩ := distinguished_cocone_triangle q
    refine ⟨Y', p, ObjectProperty.trW.mk' _ hT (Q.prop_colimit _ fun a => hQ a.as Y), fun a => ?_⟩
    have h0 : q ≫ p = 0 := comp_distTriang_mor_zero₁₂ _ hT
    have h1 : (adj a).counit.app Y ≫ p = 0 := by
      refine (congrArg (· ≫ p) (Sigma.ι_desc (fun a => (adj a).counit.app Y) a).symm).trans ?_
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h0).trans comp_zero)
    calc (R a).map p = (adj a).unit.app _ ≫ (R a).map ((adj a).counit.app Y) ≫ (R a).map p :=
          ((adj a).right_triangle_components_assoc Y _).symm
      _ = 0 := by rw [← Functor.map_comp, h1, Functor.map_zero, comp_zero]
  choose next p hp hp0 using hkill
  let W : ℕ → C := fun n => Nat.rec X (fun _ Y => next Y) n
  let t : ∀ n, W n ⟶ W (n + 1) := fun n => p (W n)
  let a : ∀ n, X ⟶ W n := fun n =>
    Nat.rec (motive := fun n => X ⟶ W n) (𝟙 X) (fun k g => g ≫ t k) n
  have ha : ∀ n, Q.trW (a n) := by
    intro n
    induction n with
    | zero => exact MorphismProperty.id_mem _ _
    | succ n ih => exact MorphismProperty.comp_mem _ _ _ ih (hp (W n))
  let u : (∐ fun _ : ULift.{w} ℕ => X) ⟶ ∐ fun n : ULift.{w} ℕ => W n.down :=
    Limits.Sigma.map fun n => a n.down
  have hu : Q.trW u := trW_sigmaMap Q _ fun n => ha n.down
  have hcomm : (oneSubShift.{w} (fun _ => X) fun _ => 𝟙 X) ≫ u = u ≫ oneSubShift.{w} W t := by
    refine Sigma.hom_ext _ _ fun ⟨n⟩ => ?_
    simp only [u, oneSubShift, Sigma.ι_desc_assoc, Preadditive.sub_comp, Category.id_comp,
      Sigma.ι_map, Sigma.ι_map_assoc, Sigma.ι_desc, Preadditive.comp_sub]
    rw [← Category.assoc]
  have := isIso_oneSubShift_of_forall_map_eq_zero R hR W t fun a k => hp0 (W k) a
  have hd : Q.trW (oneSubShift.{w} (fun _ => X) fun _ => 𝟙 X) := by
    refine trW_of_postcomp Q _ u hu ?_
    rw [hcomm]
    exact MorphismProperty.RespectsIso.postcomp Q.trW (oneSubShift.{w} W t) u hu
  obtain ⟨δ, hT⟩ := exists_triangle_oneSubShift_const.{w} X
  exact (Q.trW_iff_of_distinguished _ hT).1 hd

end CategoryTheory.Triangulated.CompactLocalizing
