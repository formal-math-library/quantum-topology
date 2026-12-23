/-
Quasi-isomorphic categories from families of objects.
-/
import Canon.Lemmas.CategoryTheory.Twisted.Replacement
import Canon.Lemmas.ChainFactorization.QuasiIsomorphic

/-!
# Quasi-isomorphic categories from families of objects

Two families of objects with the same indices, of two differential graded symmetric monoidal
categories, are quasi-isomorphic if the categories of their indices are.

## Main definitions

* `CategoryTheory.ObjectFamily.Equivalent`

## Main results

* `CategoryTheory.ObjectFamily.Equivalent.of_functor`
* `CategoryTheory.ObjectFamily.Equivalent.of_resolution`: replacing a circle by a resolution.
-/

universe u u₁ u₂

noncomputable section

namespace CategoryTheory.ObjectFamily

open ChainDGCategory ChainFactorization DGSymmetricMonoidalCategory FurtherNotions.OpenCategory

variable {K : Type u} [CommRing K] {S : Type u} {op : S → S → S}
  {C : Type u₁} [Category.{u} C] [Preadditive C] [Linear K C] [ChainDGCategory K C]
  [DGSymmetricMonoidalCategory K C] {D : Type u₂} [Category.{u} D] [Preadditive D] [Linear K D]
  [ChainDGCategory K D] [DGSymmetricMonoidalCategory K D]

/-- Two families of objects are quasi-isomorphic if the categories of their indices are. -/
def Equivalent (x : ObjectFamily K C op) (y : ObjectFamily K D op) : Prop :=
  QuasiIsomorphic (K := K) ⟨Index x⟩ ⟨Index y⟩

/-- A monoidal functor that takes the objects of `x` to those of `y`, up to closed isomorphisms, and
that is a quasi-isomorphism on the morphisms between them. -/
theorem Equivalent.of_functor {x : ObjectFamily K C op} {y : ObjectFamily K D op}
    (F : DGSymmetricMonoidalFunctor K C D) [∀ X Y, IsIso (F.μ X Y)]
    (h : ∀ s, ClosedIso (F.obj (x.obj s)) (y.obj s))
    (hF : ∀ s t, IsHomologyIso (d (x.obj s) (x.obj t)) (d _ _)
      (LeftModule.restrictScalarsMonoidalMap F (x.obj s) (x.obj t))) : Equivalent x y := by
  choose e he using h
  exact .rel _ _ ⟨map e he, ⟨fun a b h => Index.ext (congrArg (fun c : Index y => c.val) h),
    fun b => ⟨⟨b.val⟩, rfl⟩⟩, fun a b => isHomologyIso_map e he a b (hF a.val b.val),
    ⟨fun a b => inv ((map e he).μ a b), fun a b => closedDegZero_inv _ ((map e he).μ_mem a b),
      fun _ _ => IsIso.hom_inv_id _, fun _ _ => IsIso.inv_hom_id _⟩⟩

/-- A category whose objects are those of a family, once each. -/
theorem quasiIsomorphic_of_bijective {E : Type u} [Category.{u} E] [Preadditive E] [Linear K E]
    [ChainDGCategory K E] [DGSymmetricMonoidalCategory K E] (x : ObjectFamily K E op)
    (h : Function.Bijective x.obj) : QuasiIsomorphic (K := K) ⟨Index x⟩ ⟨E⟩ :=
  .rel _ _ ⟨Index.eval x,
    ⟨fun _ _ e => Index.ext (h.1 e), fun b => (h.2 b).imp' Index.mk fun _ => id⟩, fun _ _ =>
      .of_bijective rfl Function.bijective_id, ⟨fun a b => (x.iso a.val b.val).inv,
        fun a b => x.inv_mem a.val b.val, fun _ _ => Iso.hom_inv_id _, fun _ _ => Iso.inv_hom_id _⟩⟩

/-- A family of split closed morphisms from the objects of `x` to those of `y` that induce
quasi-isomorphisms on morphisms. -/
theorem Equivalent.of_arrows (I : ObjectFamily K (ClosedArrow K C) op) {x y : ObjectFamily K C op}
    (hI : ∀ s, (I.obj s).IsSplit) (hx : ∀ s, ClosedIso (I.obj s).source (x.obj s))
    (hy : ∀ s, ClosedIso (I.obj s).target (y.obj s))
    (h₁ : ∀ s t, IsHomologyIso (d (I.obj s).target (I.obj t).target)
      (d (I.obj s).source (I.obj t).target) (Linear.leftComp K (I.obj t).target (I.obj s).hom))
    (h₂ : ∀ s t, IsHomologyIso (d (I.obj s).source (I.obj t).source)
      (d (I.obj s).source (I.obj t).target) (Linear.rightComp K (I.obj s).source (I.obj t).hom)) :
    Equivalent x y :=
  .trans _ _ _ (.symm _ _ (Equivalent.of_functor (x := I) (ClosedArrow.sourceFunctor K C) hx
      fun s t => ClosedArrow.isHomologyIso_left ((hI s).extends _) (h₁ s t)))
    (Equivalent.of_functor (ClosedArrow.targetFunctor K C) hy fun s t =>
      ClosedArrow.isHomologyIso_right ((hI s).extends _) (h₂ s t))

/-- The unions of copies of `U` or `Y` with the objects `o s`, for a closed morphism `A : U ⟶ Y`
with a cylinder. -/
theorem Equivalent.of_cylinder {A : ClosedArrow K C} (c : ClosedArrow.Cylinder A) (n : S → ℕ)
    (o : S → C) (hn : ∀ s t, n (op s t) = n s + n t)
    (ho : ∀ s t, ClosedIso (tensorObj (o s) (o t)) (o (op s t))) {x y : ObjectFamily K C op}
    (hx : ∀ s, ClosedIso (power A.source (n s) (o s)) (x.obj s))
    (hy : ∀ s, ClosedIso (power A.target (n s) (o s)) (y.obj s))
    (h₁ : ∀ s t, IsHomologyIso (d (power A (n s) (.ofObj K (o s))).target
      (power A (n t) (.ofObj K (o t))).target) (d (power A (n s) (.ofObj K (o s))).source _)
        (Linear.leftComp K _ (power A (n s) (.ofObj K (o s))).hom))
    (h₂ : ∀ s t, IsHomologyIso (d (power A (n s) (.ofObj K (o s))).source
      (power A (n t) (.ofObj K (o t))).source) (d _ (power A (n t) (.ofObj K (o t))).target)
        (Linear.rightComp K _ (power A (n t) (.ofObj K (o t))).hom)) : Equivalent x y := by
  have ho' (s t : S) := (ClosedArrow.closedIso_ofObj_union (R := K) (o s) (o t)).trans
    (ClosedArrow.closedIso_ofObj (ho s t))
  let v : ObjectFamily K C op := powers c.obj n o hn ho
  have top : Equivalent x v := by
    refine .of_arrows (powers c.topArrow n _ hn ho')
      (fun s => ClosedArrow.isSplit_power c.isSplit_topArrow (ClosedArrow.isSplit_ofObj _) (n s))
      (fun s => (ClosedArrow.closedIso_source_power _ _ (n s)).trans (hx s))
      (fun s => ClosedArrow.closedIso_target_power _ _ (n s)) (fun s t => ?_) fun s t => ?_
    · obtain ⟨f, hf, hf'⟩ := c.hasSquare.power (o s) (n s)
      obtain ⟨g, -, hg⟩ := c.hasSquare.power (o t) (n t)
      exact ClosedArrow.isHomologyIso_leftComp_of_square hf hf' hg (h₁ s t)
    · obtain ⟨f, hf, hf'⟩ := c.hasSquare.power (o t) (n t)
      obtain ⟨g, hg, -⟩ := c.hasSquare.power (o s) (n s)
      exact ClosedArrow.isHomologyIso_rightComp_of_square hf hf' hg (h₂ s t)
  have base : Equivalent y v :=
    .of_arrows (powers c.baseArrow n _ hn ho')
      (fun s => ClosedArrow.isSplit_power c.isSplit_baseArrow (ClosedArrow.isSplit_ofObj _) (n s))
      (fun s => (ClosedArrow.closedIso_source_power _ _ (n s)).trans (hy s))
      (fun s => ClosedArrow.closedIso_target_power _ _ (n s))
      (fun s t => isHomologyIso_leftComp (ClosedArrow.homotopyEquivalences_power
        c.homotopyEquivalences_base (o s) (n s)) _)
      fun s t => isHomologyIso_rightComp _ (ClosedArrow.homotopyEquivalences_power
        c.homotopyEquivalences_base (o t) (n t))
  exact .trans _ _ _ top (.symm _ _ base)

/-- **Replacing a circle by a resolution.** Let `A : U ⟶ Y` be a closed morphism that has a
cylinder. If the unions of `A` with the objects of a class `P` induce quasi-isomorphisms on the
morphisms to unions of copies of `Y` and objects `o s`, and on the morphisms from unions of copies
of `U` and objects `o s`, then these two families of objects are quasi-isomorphic. -/
theorem Equivalent.of_resolution {A : ClosedArrow K C} (c : ClosedArrow.Cylinder A) (n : S → ℕ)
    (o : S → C) (hn : ∀ s t, n (op s t) = n s + n t)
    (ho : ∀ s t, ClosedIso (tensorObj (o s) (o t)) (o (op s t))) {x y : ObjectFamily K C op}
    (hx : ∀ s, ClosedIso (power A.source (n s) (o s)) (x.obj s))
    (hy : ∀ s, ClosedIso (power A.target (n s) (o s)) (y.obj s)) {P : C → Prop}
    (hP : ∀ X Y, P X → P Y → P (tensorObj X Y)) (h₁ : P A.source) (h₂ : P A.target)
    (h₃ : ∀ s, P (o s))
    (hl : ∀ X, P X → ∀ s, IsHomologyIso (d (tensorObj A.target X) (y.obj s))
      (d (tensorObj A.source X) (y.obj s)) (Linear.leftComp K (y.obj s) (tensorHom A.hom (𝟙 X))))
    (hr : ∀ X, P X → ∀ s, IsHomologyIso (d (x.obj s) (tensorObj A.source X))
      (d (x.obj s) (tensorObj A.target X)) (Linear.rightComp K (x.obj s) (tensorHom A.hom (𝟙 X)))) :
    Equivalent x y :=
  .of_cylinder c n o hn ho hx hy
    (fun s t => ClosedArrow.isHomologyIso_leftComp_of_iso
      ((ClosedArrow.closedIso_target_power _ _ (n t)).trans (hy t))
      ((ClosedArrow.isStable_leftComp (y.obj t)).power hP (fun X hX => hl X hX t) h₁ h₂ (h₃ s)
        (n s)))
    fun s t => ClosedArrow.isHomologyIso_rightComp_of_iso
      ((ClosedArrow.closedIso_source_power _ _ (n s)).trans (hx s))
      ((ClosedArrow.isStable_rightComp (x.obj s)).power hP (fun X hX => hr X hX s) h₁ h₂ (h₃ t)
        (n t))

/-- **Replacing circles by resolutions.** Let the objects of a small category `E` be the unions of
copies of an object `c` and objects `o s`, and let `F : E ⥤ C` be a monoidal functor that is a
quasi-isomorphism on morphisms, with a closed morphism `A : U ⟶ F c` as in
`ObjectFamily.Equivalent.of_resolution`. Then `E` is quasi-isomorphic to the category on the unions
of copies of `U` and the objects `F (o s)`. -/
theorem quasiIsomorphic_of_resolution {E : Type u} [Category.{u} E] [Preadditive E] [Linear K E]
    [ChainDGCategory K E] [DGSymmetricMonoidalCategory K E] (F : DGSymmetricMonoidalFunctor K E C)
    [∀ X Y, IsIso (F.μ X Y)] (hF : ∀ X Y, IsHomologyIso (d X Y) (d (F.obj X) (F.obj Y))
      (LeftModule.restrictScalarsMonoidalMap F X Y)) {U : C} {Y : E} {A : U ⟶ F.obj Y}
    (hA : closedDegZero C A) (c : ClosedArrow.Cylinder (⟨U, F.obj Y, A, hA⟩ : ClosedArrow K C))
    (n : S → ℕ) (o : S → E) (hn : ∀ s t, n (op s t) = n s + n t)
    (ho : ∀ s t, ClosedIso (tensorObj (o s) (o t)) (o (op s t)))
    (hE : Function.Bijective fun s => power Y (n s) (o s)) {x : ObjectFamily K C op}
    (hx : ∀ s, ClosedIso (power U (n s) (F.obj (o s))) (x.obj s)) {P : C → Prop}
    (hP : ∀ X Y, P X → P Y → P (tensorObj X Y)) (h₁ : P U) (h₂ : ∀ X, P (F.obj X))
    (hl : ∀ X, P X → ∀ Z, IsHomologyIso (d (tensorObj (F.obj Y) X) (F.obj Z))
      (d (tensorObj U X) (F.obj Z)) (Linear.leftComp K (F.obj Z) (tensorHom A (𝟙 X))))
    (hr : ∀ X, P X → ∀ s, IsHomologyIso (d (x.obj s) (tensorObj U X))
      (d (x.obj s) (tensorObj (F.obj Y) X)) (Linear.rightComp K (x.obj s) (tensorHom A (𝟙 X)))) :
    QuasiIsomorphic (K := K) ⟨E⟩ ⟨Index x⟩ := by
  let y : ObjectFamily K E op := powers Y n o hn ho
  let z : ObjectFamily K C op := powers (F.obj Y) n (fun s => F.obj (o s)) hn fun s t =>
    (ClosedIso.trans ⟨asIso (F.μ (o s) (o t)), F.μ_mem _ _⟩ (F.closedIso_map (ho s t)))
  have h₃ : Equivalent y z := .of_functor F (fun s => (F.closedIso_power Y (o s) (n s)).symm)
    fun s t => hF _ _
  have h₄ : Equivalent x z := by
    refine .of_resolution c n (fun s => F.obj (o s)) hn (fun s t =>
      (ClosedIso.trans ⟨asIso (F.μ (o s) (o t)), F.μ_mem _ _⟩ (F.closedIso_map (ho s t)))) hx
      (fun s => .refl _) hP h₁ (h₂ _) (fun s => h₂ _) (fun X hX s => ?_) hr
    exact ClosedArrow.isHomologyIso_leftComp_of_iso
      (f := ⟨tensorObj U X, tensorObj (F.obj Y) X, tensorHom A (𝟙 X), closedDegZero_tensorHom hA
        ((closedDegZero C).id_mem X)⟩) (F.closedIso_power Y (o s) (n s)) (hl X hX _)
  exact .trans _ _ _ (.symm _ _ (quasiIsomorphic_of_bijective y hE))
    (.trans _ _ _ h₃ (.symm _ _ h₄))

end CategoryTheory.ObjectFamily

end
