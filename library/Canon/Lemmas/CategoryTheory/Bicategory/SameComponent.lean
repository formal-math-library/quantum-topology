/-
Lying in the same component is an equivalence relation on the simple objects of a presemisimple
2-category.
-/
import Canon.Lemmas.Bicategory.Presemisimple.ComponentDim
import Canon.Lemmas.Bicategory.Presemisimple.Simple
import Canon.Lemmas.Bicategory.Presemisimple.Unfold

/-!
# Components of a presemisimple 2-category

Two simple objects of a presemisimple 2-category lie in the same component when there is a
non-zero 1-morphism between them.  This relation is reflexive because a simple object is not a
zero object, symmetric because the right adjoint of a non-zero 1-morphism is not zero, and
transitive because the composite of two non-zero 1-morphisms between simple objects is not zero.

## Main results

* `CategoryTheory.Bicategory.Adjunction.not_isZero_right`: the right adjoint of a non-zero
  1-morphism is not zero.
* `CategoryTheory.Bicategory.SameComponent.refl`, `CategoryTheory.Bicategory.SameComponent.symm`,
  `CategoryTheory.Bicategory.SameComponent.trans`,
  `CategoryTheory.Bicategory.sameComponent_equivalence`: the relation is an equivalence relation.
* `CategoryTheory.Bicategory.simpleComponents_mk_eq_iff`: two simple objects have the same class
  in the set of components exactly when they lie in the same component.
* `CategoryTheory.Bicategory.dim_eq_sum`: the dimension of a presemisimple 2-category as a sum
  over a finite family of simple objects, one in each component.
-/

universe w' w v u

namespace CategoryTheory.Bicategory

open Limits

variable {C : Type u} [Bicategory.{w, v} C] [∀ a b : C, Preadditive (a ⟶ b)]

section Additive

variable [IsLocallyAdditive C]

/-- Whiskering on the left sends the zero 2-morphism to zero. -/
theorem IsLocallyAdditive.whiskerLeft_zero {a b c : C} (f : a ⟶ b) {g h : b ⟶ c} :
    f ◁ (0 : g ⟶ h) = 0 := by
  have e := IsLocallyAdditive.whiskerLeft_add f (0 : g ⟶ h) 0
  rw [add_zero] at e
  exact left_eq_add.1 e

/-- Whiskering on the right sends the zero 2-morphism to zero. -/
theorem IsLocallyAdditive.zero_whiskerRight {a b c : C} {f g : a ⟶ b} (h : b ⟶ c) :
    (0 : f ⟶ g) ▷ h = 0 := by
  have e := IsLocallyAdditive.add_whiskerRight (0 : f ⟶ g) 0 h
  rw [add_zero] at e
  exact left_eq_add.1 e

/-- The composite of a 1-morphism with a zero 1-morphism is zero. -/
theorem IsLocallyAdditive.isZero_comp_of_isZero_right {a b c : C} (f : a ⟶ b) {g : b ⟶ c}
    (hg : IsZero g) : IsZero (f ≫ g) := by
  rw [IsZero.iff_id_eq_zero] at hg ⊢
  rw [← whiskerLeft_id, hg, IsLocallyAdditive.whiskerLeft_zero]

/-- The composite of a zero 1-morphism with a 1-morphism is zero. -/
theorem IsLocallyAdditive.isZero_comp_of_isZero_left {a b c : C} {f : a ⟶ b} (hf : IsZero f)
    (g : b ⟶ c) : IsZero (f ≫ g) := by
  rw [IsZero.iff_id_eq_zero] at hf ⊢
  rw [← id_whiskerRight, hf, IsLocallyAdditive.zero_whiskerRight]

/-- The counit of an adjunction whose left adjoint is not zero is not zero. -/
theorem Adjunction.counit_ne_zero {a b : C} {f : a ⟶ b} {r : b ⟶ a} (adj : f ⊣ r)
    (hf : ¬IsZero f) : adj.counit ≠ 0 := by
  intro h
  apply hf
  rw [IsZero.iff_id_eq_zero]
  have t := adj.left_triangle
  rw [leftZigzag, h, IsLocallyAdditive.whiskerLeft_zero] at t
  simp only [bicategoricalComp, comp_zero] at t
  have := congrArg (fun x => (λ_ f).inv ≫ x ≫ (ρ_ f).hom) t
  simpa using this.symm

/-- The unit of an adjunction whose left adjoint is not zero is not zero. -/
theorem Adjunction.unit_ne_zero {a b : C} {f : a ⟶ b} {r : b ⟶ a} (adj : f ⊣ r)
    (hf : ¬IsZero f) : adj.unit ≠ 0 := by
  intro h
  apply hf
  rw [IsZero.iff_id_eq_zero]
  have t := adj.left_triangle
  rw [leftZigzag, h, IsLocallyAdditive.zero_whiskerRight] at t
  simp only [bicategoricalComp, zero_comp] at t
  have := congrArg (fun x => (λ_ f).inv ≫ x ≫ (ρ_ f).hom) t
  simpa using this.symm

/-- The right adjoint of a 1-morphism that is not zero is not zero. -/
theorem Adjunction.not_isZero_right {a b : C} {f : a ⟶ b} {r : b ⟶ a} (adj : f ⊣ r)
    (hf : ¬IsZero f) : ¬IsZero r := by
  intro hr
  apply hf
  rw [IsZero.iff_id_eq_zero]
  have t := adj.left_triangle
  have hz : IsZero ((f ≫ r) ≫ f) :=
    IsLocallyAdditive.isZero_comp_of_isZero_left
      (IsLocallyAdditive.isZero_comp_of_isZero_right f hr) f
  rw [leftZigzag, hz.eq_zero_of_tgt (adj.unit ▷ f)] at t
  simp only [bicategoricalComp, zero_comp] at t
  have := congrArg (fun x => (λ_ f).inv ≫ x ≫ (ρ_ f).hom) t
  simpa using this.symm

end Additive

omit [∀ a b : C, Preadditive (a ⟶ b)] in
/-- A simple object lies in its own component: it is not a zero object, so one of its
1-endomorphisms is not zero. -/
theorem SameComponent.refl (X : {X : C // IsSimple X}) : SameComponent X X :=
  exists_not_isZero_of_not_isZeroObject X.2.1

section Presemisimple

variable {k : Type w'} [Field k] [∀ a b : C, Linear k (a ⟶ b)] [LocallyLinear k C]
  {X Y Z : {X : C // IsSimple X}}

/-- In a presemisimple 2-category, lying in the same component is symmetric: a non-zero
1-morphism has a non-zero right adjoint. -/
theorem SameComponent.symm (hC : Presemisimple k C) (h : SameComponent X Y) :
    SameComponent Y X := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨⟨r, adj⟩⟩ := (hC.isLeftAdjoint f).nonempty
  haveI := hC.isLocallySemisimple
  exact ⟨r, adj.not_isZero_right hf⟩

/-- In a presemisimple 2-category, lying in the same component is transitive: the composite of
two non-zero 1-morphisms between simple objects is not zero. -/
theorem SameComponent.trans (hC : Presemisimple k C) (h₁ : SameComponent X Y)
    (h₂ : SameComponent Y Z) : SameComponent X Z := by
  haveI := hC.isLocallySemisimple
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  refine ⟨f ≫ g, fun hfg => ?_⟩
  obtain ⟨⟨r, adjf⟩⟩ := (hC.isLeftAdjoint f).nonempty
  obtain ⟨⟨s, adjg⟩⟩ := (hC.isLeftAdjoint g).nonempty
  -- the 2-morphism `ε_f ≫ η_g` of `r ≫ f ⟶ g ≫ s` factors through the zero 1-morphism
  -- `(r ≫ f) ≫ (g ≫ s)`
  have hz : IsZero ((r ≫ f) ≫ (g ≫ s)) :=
    (IsLocallyAdditive.isZero_comp_of_isZero_right r
      (IsLocallyAdditive.isZero_comp_of_isZero_left hfg s)).of_iso
      (α_ r f (g ≫ s) ≪≫ whiskerLeftIso r (α_ f g s).symm)
  have hzero : adjf.counit ≫ adjg.unit = 0 := by
    have ex := whisker_exchange adjf.counit adjg.unit
    rw [hz.eq_zero_of_tgt ((r ≫ f) ◁ adjg.unit), zero_comp, whiskerRight_id,
      id_whiskerLeft] at ex
    have := congrArg (fun x => (ρ_ (r ≫ f)).inv ≫ x ≫ (λ_ (g ≫ s)).hom) ex
    simpa [unitors_inv_equal] using this.symm
  -- but `ε_f` and `η_g` are non-zero 2-morphisms to and from the simple 1-morphism `𝟙 Y`
  have hY : Simple (𝟙 Y.1) := hC.simple_id_of_isSimple Y.2
  have hss := IsLocallySemisimple.isSemisimpleCategory (B := C) Y.1 Y.1
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := hss.toIsPresemisimple.isSemisimpleObject (r ≫ f)
  obtain ⟨m, T, b', hT, ⟨hb'⟩, ⟨e'⟩⟩ := hss.toIsPresemisimple.isSemisimpleObject (g ≫ s)
  have hε : e.hom ≫ adjf.counit ≠ 0 := fun h0 =>
    adjf.counit_ne_zero hf (by simpa using congrArg (e.inv ≫ ·) h0)
  have hη : adjg.unit ≫ e'.inv ≠ 0 := fun h0 =>
    adjg.unit_ne_zero hg (by simpa using congrArg (· ≫ e'.hom) h0)
  obtain ⟨i, hi⟩ : ∃ i, b.ι i ≫ e.hom ≫ adjf.counit ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hε
    rw [← Category.id_comp (e.hom ≫ adjf.counit), ← IsBilimit.total hb, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun j _ => by rw [Category.assoc, hc j, comp_zero]
  obtain ⟨j, hj⟩ : ∃ j, (adjg.unit ≫ e'.inv) ≫ b'.π j ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hη
    rw [← Category.comp_id (adjg.unit ≫ e'.inv), ← IsBilimit.total hb', Preadditive.comp_sum]
    exact Finset.sum_eq_zero fun l _ => by rw [← Category.assoc, hc l, zero_comp]
  have hS' := hS i
  have hT' := hT j
  apply hss.toIsPresemisimple.comp_ne_zero hi hj
  simp only [Category.assoc]
  rw [reassoc_of% hzero, zero_comp, comp_zero, comp_zero]

variable (C) in
/-- In a presemisimple 2-category, lying in the same component is an equivalence relation on the
simple objects. -/
theorem sameComponent_equivalence (hC : Presemisimple k C) :
    _root_.Equivalence (SameComponent (C := C)) :=
  ⟨SameComponent.refl, SameComponent.symm hC, SameComponent.trans hC⟩

/-- In a presemisimple 2-category, two simple objects have the same class in the set of
components exactly when they lie in the same component. -/
theorem simpleComponents_mk_eq_iff (hC : Presemisimple k C) :
    (Quot.mk SameComponent X : SimpleComponents C) = Quot.mk SameComponent Y ↔
      SameComponent X Y :=
  ⟨fun h => (sameComponent_equivalence C hC).eqvGen_iff.1 (Quot.eqvGen_exact h), Quot.sound⟩

/-- The dimension of a presemisimple 2-category as a finite sum: for a finite family of simple
objects meeting every component exactly once, and provided that the dimension of the category of
endomorphisms is the same for two simple objects of one component, the dimension of the
2-category is the sum of the inverses of the dimensions of the categories of endomorphisms of
the members of the family. -/
theorem dim_eq_sum (hC : Presemisimple k C) {ι : Type*} [Fintype ι]
    (s : ι → {X : C // IsSimple X}) (hinj : ∀ i j, SameComponent (s i) (s j) → i = j)
    (hsurj : ∀ X : {X : C // IsSimple X}, ∃ i, SameComponent X (s i))
    (hdim : ∀ X Y : {X : C // IsSimple X}, SameComponent X Y →
      homDim k X.1 X.1 = homDim k Y.1 Y.1) :
    dim C k = ∑ i, (homDim k (s i).1 (s i).1)⁻¹ := by
  let E : ι → SimpleComponents C := fun i => Quot.mk _ (s i)
  have hE : Function.Bijective E := by
    constructor
    · intro i j hij
      exact hinj i j ((simpleComponents_mk_eq_iff hC).1 hij)
    · intro q
      induction q using Quot.ind with
      | mk X =>
        obtain ⟨i, hi⟩ := hsurj X
        exact ⟨i, (Quot.sound hi).symm⟩
  rw [dim, ← finsum_comp_equiv (Equiv.ofBijective E hE), finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg (·⁻¹)
    (componentDim_eq k fun X hX => hdim X (s i) ((simpleComponents_mk_eq_iff hC).1 hX))

end Presemisimple

end CategoryTheory.Bicategory
