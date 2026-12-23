import Canon.CategoryTheory.Bicategory.Monoidal.Spherical
import Canon.Lemmas.Bicategory.Presemisimple.Simple
import Canon.Lemmas.Bicategory.Presemisimple.Unfold

universe w v u

namespace CategoryTheory.Bicategory.SphericalComponents

open CategoryTheory Bicategory Limits

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]

section Additive

variable [IsLocallyAdditive B]

/-- Left whiskering sends the zero 2-morphism to zero.
Catalogue: qt-not-n-a-number-of-simples-in-the-component-of-a-simple-object. -/
theorem whiskerLeft_zero {a b c : B} (f : a ⟶ b) {g h : b ⟶ c} : f ◁ (0 : g ⟶ h) = 0 := by
  have e := IsLocallyAdditive.whiskerLeft_add f (0 : g ⟶ h) 0
  rw [add_zero] at e
  calc f ◁ (0 : g ⟶ h) = f ◁ 0 + f ◁ 0 - f ◁ 0 := by abel
    _ = 0 := by rw [← e, sub_self]

/-- Right whiskering sends the zero 2-morphism to zero.
Catalogue: qt-not-n-a-number-of-simples-in-the-component-of-a-simple-object. -/
theorem zero_whiskerRight {a b c : B} {f g : a ⟶ b} (h : b ⟶ c) : (0 : f ⟶ g) ▷ h = 0 := by
  have e := IsLocallyAdditive.add_whiskerRight (0 : f ⟶ g) 0 h
  rw [add_zero] at e
  calc (0 : f ⟶ g) ▷ h = 0 ▷ h + 0 ▷ h - 0 ▷ h := by abel
    _ = 0 := by rw [← e, sub_self]

/-- A 1-morphism followed by a zero 1-morphism is zero.
Catalogue: qt-not-n-a-number-of-simples-in-the-component-of-a-simple-object. -/
theorem isZero_comp_of_right {a b c : B} (f : a ⟶ b) {g : b ⟶ c} (hg : IsZero g) :
    IsZero (f ≫ g) := by
  rw [IsZero.iff_id_eq_zero] at hg ⊢
  rw [← whiskerLeft_id, hg, whiskerLeft_zero]

/-- A zero 1-morphism followed by a 1-morphism is zero.
Catalogue: qt-not-n-a-number-of-simples-in-the-component-of-a-simple-object. -/
theorem isZero_comp_of_left {a b c : B} {f : a ⟶ b} (hf : IsZero f) (g : b ⟶ c) :
    IsZero (f ≫ g) := by
  rw [IsZero.iff_id_eq_zero] at hf ⊢
  rw [← id_whiskerRight, hf, zero_whiskerRight]

/-- The counit of an adjunction out of a nonzero left adjoint is nonzero.
Catalogue: qt-not-n-a-number-of-simples-in-the-component-of-a-simple-object. -/
theorem counit_ne_zero {a b : B} {f : a ⟶ b} {r : b ⟶ a} (adj : f ⊣ r) (hf : ¬IsZero f) :
    adj.counit ≠ 0 := by
  intro h
  apply hf
  rw [IsZero.iff_id_eq_zero]
  have t := adj.left_triangle
  rw [leftZigzag, h, whiskerLeft_zero] at t
  simp only [bicategoricalComp, comp_zero] at t
  have := congrArg (fun x => (λ_ f).inv ≫ x ≫ (ρ_ f).hom) t
  simpa using this.symm

/-- The unit of an adjunction out of a nonzero left adjoint is nonzero.
Catalogue: qt-not-n-a-number-of-simples-in-the-component-of-a-simple-object. -/
theorem unit_ne_zero {a b : B} {f : a ⟶ b} {r : b ⟶ a} (adj : f ⊣ r) (hf : ¬IsZero f) :
    adj.unit ≠ 0 := by
  intro h
  apply hf
  rw [IsZero.iff_id_eq_zero]
  have t := adj.left_triangle
  rw [leftZigzag, h, zero_whiskerRight] at t
  simp only [bicategoricalComp, zero_comp] at t
  have := congrArg (fun x => (λ_ f).inv ≫ x ≫ (ρ_ f).hom) t
  simpa using this.symm

/-- A right adjoint `r` of a nonzero 1-morphism `f` is itself nonzero: if `r` were zero, the left
triangle identity would force `𝟙 f = 0`.
Catalogue: qt-not-n-a-number-of-simples-in-the-component-of-a-simple-object. -/
theorem not_isZero_right_adjoint {a b : B} {f : a ⟶ b} {r : b ⟶ a} (adj : f ⊣ r)
    (hf : ¬IsZero f) : ¬IsZero r := by
  intro hr
  apply hf
  rw [IsZero.iff_id_eq_zero]
  have t := adj.left_triangle
  have hz : IsZero ((f ≫ r) ≫ f) := isZero_comp_of_left (isZero_comp_of_right f hr) f
  rw [leftZigzag, hz.eq_zero_of_tgt (adj.unit ▷ f)] at t
  simp only [bicategoricalComp, zero_comp] at t
  have := congrArg (fun x => (λ_ f).inv ≫ x ≫ (ρ_ f).hom) t
  simpa using this.symm

end Additive

section Presemisimple

variable {k : Type*} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [LocallyLinear k B]
  (hB : Presemisimple k B)

include hB

/-- On a presemisimple 2-category, being in the same component is symmetric: the right adjoint of
a nonzero 1-morphism between simple objects is a nonzero 1-morphism back.
Catalogue: qt-not-n-a-number-of-simples-in-the-component-of-a-simple-object. -/
theorem sameComponent_symm {X Y : {X : B // IsSimple X}} (h : SameComponent X Y) :
    SameComponent Y X := by
  haveI := hB.isLocallySemisimple
  obtain ⟨f, hf⟩ := h
  obtain ⟨⟨r, adj⟩⟩ := (hB.isLeftAdjoint f).nonempty
  exact ⟨r, not_isZero_right_adjoint adj hf⟩

/-- On a presemisimple 2-category, being in the same component is transitive: for simple objects
`X`, `Y`, `Z` and nonzero 1-morphisms `f : X ⟶ Y`, `g : Y ⟶ Z`, the composite `f ≫ g` is nonzero.
Catalogue: qt-not-n-a-number-of-simples-in-the-component-of-a-simple-object. -/
theorem sameComponent_trans {X Y Z : {X : B // IsSimple X}} (h₁ : SameComponent X Y)
    (h₂ : SameComponent Y Z) : SameComponent X Z := by
  haveI := hB.isLocallySemisimple
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  refine ⟨f ≫ g, fun hfg => ?_⟩
  obtain ⟨⟨r, adjf⟩⟩ := (hB.isLeftAdjoint f).nonempty
  obtain ⟨⟨s, adjg⟩⟩ := (hB.isLeftAdjoint g).nonempty
  have hz : IsZero ((r ≫ f) ≫ (g ≫ s)) := by
    have : IsZero (r ≫ ((f ≫ g) ≫ s)) := isZero_comp_of_right r (isZero_comp_of_left hfg s)
    exact this.of_iso (α_ r f (g ≫ s) ≪≫ whiskerLeftIso r (α_ f g s).symm)
  have hzero : adjf.counit ≫ adjg.unit = 0 := by
    have ex := whisker_exchange adjf.counit adjg.unit
    rw [hz.eq_zero_of_tgt ((r ≫ f) ◁ adjg.unit), zero_comp, whiskerRight_id,
      id_whiskerLeft] at ex
    have := congrArg (fun x => (ρ_ (r ≫ f)).inv ≫ x ≫ (λ_ (g ≫ s)).hom) ex
    simpa [unitors_inv_equal] using this.symm
  have hY : Simple (𝟙 Y.1) := hB.simple_id_of_isSimple Y.2
  have hss := IsLocallySemisimple.isSemisimpleCategory (B := B) Y.1 Y.1
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ :=
    hss.toIsPresemisimple.isSemisimpleObject (r ≫ f)
  obtain ⟨m, T, b', hT, ⟨hb'⟩, ⟨e'⟩⟩ :=
    hss.toIsPresemisimple.isSemisimpleObject (g ≫ s)
  have hε : e.hom ≫ adjf.counit ≠ 0 := fun h0 =>
    counit_ne_zero adjf hf (by simpa using congrArg (e.inv ≫ ·) h0)
  have hη : adjg.unit ≫ e'.inv ≠ 0 := fun h0 =>
    unit_ne_zero adjg hg (by simpa using congrArg (· ≫ e'.hom) h0)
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
    exact Finset.sum_eq_zero fun k _ => by rw [← Category.assoc, hc k, zero_comp]
  have hS' := hS i
  have hT' := hT j
  apply hss.toIsPresemisimple.comp_ne_zero hi hj
  simp only [Category.assoc]
  rw [reassoc_of% hzero, zero_comp, comp_zero, comp_zero]

/-- On a presemisimple 2-category, being in the same component is an equivalence relation on
simple objects.
Catalogue: qt-not-n-a-number-of-simples-in-the-component-of-a-simple-object. -/
theorem sameComponent_equivalence : _root_.Equivalence (SameComponent (C := B)) :=
  haveI := hB.isLocallySemisimple
  ⟨fun X => ⟨𝟙 X.1, X.2.not_isZero_id⟩, sameComponent_symm hB, sameComponent_trans hB⟩

/-- On a presemisimple 2-category, two simple objects have the same class in `SimpleComponents`
exactly when there is a nonzero 1-morphism between them: equality under `Quot.mk` is the source's
⸤same component⸥.
Catalogue: qt-not-n-a-number-of-simples-in-the-component-of-a-simple-object. -/
theorem quot_mk_eq_iff {X Y : {X : B // IsSimple X}} :
    (Quot.mk SameComponent X : SimpleComponents B) = Quot.mk _ Y ↔ SameComponent X Y :=
  ⟨fun h => (sameComponent_equivalence hB).eqvGen_iff.1 (Quot.eqvGen_exact h), Quot.sound⟩

end Presemisimple

/-- In a finite presemisimple 2-category there are finitely many equivalence classes of simple
objects in the component of a simple object `A`.
Catalogue: qt-not-n-a-number-of-simples-in-the-component-of-a-simple-object. -/
theorem finite_classesInComponent {k : Type*} [Field k] [∀ a b : B, Linear k (a ⟶ b)]
    [LocallyLinear k B] [IsFinitePresemisimple k B] (A : {X : B // IsSimple X}) :
    Finite (Quot fun X Y : {Y : {X : B // IsSimple X} //
      (Quot.mk SameComponent Y : SimpleComponents B) = Quot.mk _ A} =>
      Nonempty (Bicategory.Equivalence X.1.1 Y.1.1)) := by
  have := IsFinitePresemisimple.finite_equivalenceClasses (k := k) (C := B)
  have equiv : ∀ {ι : Type u} (F : ι → B),
      _root_.Equivalence fun X Y : ι => Nonempty (Bicategory.Equivalence (F X) (F Y)) :=
    fun F => ⟨fun X => ⟨Bicategory.Equivalence.id (F X)⟩,
      fun ⟨e⟩ => ⟨Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm⟩,
      fun ⟨e⟩ ⟨e'⟩ => ⟨Bicategory.Equivalence.mkOfAdjointifyCounit
        (e.unit ≪≫ whiskerLeftIso e.hom ((λ_ e.inv).symm ≪≫ whiskerRightIso e'.unit e.inv ≪≫
          α_ _ _ _) ≪≫ (α_ _ _ _).symm)
        (α_ _ _ _ ≪≫ whiskerLeftIso e'.inv ((α_ _ _ _).symm ≪≫ whiskerRightIso e.counit e'.hom ≪≫
          λ_ e'.hom) ≪≫ e'.counit)⟩⟩
  refine Finite.of_injective (β := Quot fun X Y : {X : B // IsSimple X} =>
    Nonempty (Bicategory.Equivalence X.1 Y.1)) (Quot.map (fun Y => Y.1) fun _ _ r => r) ?_
  intro q q' hq
  induction q using Quot.ind
  induction q' using Quot.ind
  exact Quot.sound ((equiv (fun X : {X : B // IsSimple X} => X.1)).eqvGen_iff.1
    (Quot.eqvGen_exact hq))

end CategoryTheory.Bicategory.SphericalComponents
