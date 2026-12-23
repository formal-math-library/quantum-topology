/-
Quasi-isomorphic marked categories from families of objects.
-/
import Canon.Lemmas.CategoryTheory.Twisted.HomologyClasses
import Canon.Lemmas.CategoryTheory.Twisted.Marked
import Canon.Lemmas.CategoryTheory.Twisted.Replacement

/-!
# Marked categories from families of objects

A family of objects closed under unions gives a small marked category if classes of morphisms are
chosen. Replacing an object by a resolution does not change it up to quasi-isomorphism, if the class
consists of morphisms between objects of the family in which this object does not occur.

## Main definitions

* `CategoryTheory.MarkedCategory.ofClasses`, `CategoryTheory.MarkedCategory.ofFamily`

## Main results

* `CategoryTheory.MarkedCategory.Joined.of_functor`
* `CategoryTheory.MarkedCategory.joined_of_cylinder`: replacing a circle by a resolution.
-/

universe u u₁ u₂

noncomputable section

namespace CategoryTheory.MarkedCategory

open ChainDGCategory ChainFactorization DGSymmetricMonoidalCategory FurtherNotions.OpenCategory
  ObjectFamily

variable {K : Type u} [Field K] {S : Type u} {o : S} {I : Type u} {op : S → S → S}
  {C : Type u₁} [Category.{u} C] [Preadditive C] [Linear K C] [ChainDGCategory K C]
  [DGSymmetricMonoidalCategory K C] {D : Type u₂} [Category.{u} D] [Preadditive D] [Linear K D]
  [ChainDGCategory K D] [DGSymmetricMonoidalCategory K D] {E : Type u} [Category.{u} E]
  [Preadditive E] [Linear K E] [ChainDGCategory K E] [DGSymmetricMonoidalCategory K E]

/-- The objects `x s`, with classes of morphisms between those with indices in `T i`. -/
abbrev ofClasses (x : S → E) (hx : IsSelfUnit (R := K) (x o)) (T : I → Set S)
    {W : I → MorphismProperty E} (hW : ∀ i, IsHomological K (W i)) : MarkedCategory K o I where
  cat := ⟨E⟩
  obj := x
  isSelfUnit := hx
  part i s t := {f | s ∈ T i → t ∈ T i → W i f}
  add_d_mem hf h hs ht := (hW _).add_d h (hf hs ht)
  homCongr_mem hf _ _ ha hb hs ht := (hW _).homCongr ha hb (hf hs ht)

/-- The category of the indices of a family of objects, with classes of morphisms between those with
indices in `T i`. -/
abbrev ofFamily (x : ObjectFamily K C op) (hx : IsSelfUnit (R := K) (x.obj o)) (T : I → Set S)
    {W : I → MorphismProperty C} (hW : ∀ i, IsHomological K (W i)) : MarkedCategory K o I :=
  ofClasses (E := Index x) Index.mk (isSelfUnit_index hx) T fun i =>
    (hW i).inverseImage (Index.eval x).toFunctor

variable {T : I → Set S} {W : I → MorphismProperty C} {hW : ∀ i, IsHomological K (W i)}
  {W' : I → MorphismProperty D} {hW' : ∀ i, IsHomological K (W' i)}

theorem Joined.of_functor {x : ObjectFamily K C op} {hx : IsSelfUnit (R := K) (x.obj o)}
    {y : ObjectFamily K D op} {hy : IsSelfUnit (R := K) (y.obj o)}
    (F : DGSymmetricMonoidalFunctor K C D) [∀ X Y, IsIso (F.μ X Y)]
    (h : ∀ s, ClosedIso (F.obj (x.obj s)) (y.obj s))
    (hF : ∀ s t, IsHomologyIso (d (x.obj s) (x.obj t)) (d _ _)
      (LeftModule.restrictScalarsMonoidalMap F (x.obj s) (x.obj t)))
    (hT : ∀ i, ∀ s ∈ T i, ∀ t ∈ T i, ∀ f : x.obj s ⟶ x.obj t, d _ _ f = 0 →
      (W i f ↔ W' i (F.map f))) : Joined (ofFamily x hx T hW) (ofFamily y hy T hW') := by
  choose e he using h
  refine .rel _ _ ⟨map e he, ⟨inferInstance, fun a b => isHomologyIso_map e he a b (hF a.val b.val),
    fun s => Iso.refl _, fun s => (closedDegZero _).id_mem _, fun i s t f hf =>
      forall₂_congr fun hs ht => (hT i s hs t ht f hf).trans ?_⟩, ⟨fun a b h => Index.ext
        (congrArg (fun c : Index y => c.val) h), fun b => ⟨⟨b.val⟩, rfl⟩⟩, fun _ => rfl⟩
  show _ ↔ W' i (𝟙 (y.obj s) ≫ ((e s).inv ≫ F.map f ≫ (e t).hom) ≫ 𝟙 (y.obj t))
  rw [Category.id_comp, Category.comp_id]
  exact ((hW' i).homCongr_iff (he s) (he t)).symm

theorem Joined.of_bijective {W : I → MorphismProperty E} {hW : ∀ i, IsHomological K (W i)}
    (x : ObjectFamily K E op) (hx : IsSelfUnit (R := K) (x.obj o)) (h : Function.Bijective x.obj) :
    Joined (ofFamily x hx T hW) (ofClasses x.obj hx T hW) :=
  .rel _ _ ⟨Index.eval x, ⟨fun a b => inferInstanceAs (IsIso (x.iso a.val b.val).hom),
    fun _ _ => .of_bijective rfl Function.bijective_id, fun s => Iso.refl _,
    fun s => (closedDegZero _).id_mem _, fun i s t f hf => forall₂_congr fun hs ht => by
      show W i f ↔ W i (𝟙 (x.obj s) ≫ f ≫ 𝟙 (x.obj t))
      rw [Category.id_comp, Category.comp_id]⟩,
      ⟨fun _ _ e => Index.ext (h.1 e), fun b => (h.2 b).imp' Index.mk fun _ => id⟩, fun _ => rfl⟩

/-- Equal families of objects give the same marked category. -/
theorem Joined.of_eq {W : I → MorphismProperty E} {hW : ∀ i, IsHomological K (W i)} {x y : S → E}
    {hx : IsSelfUnit (R := K) (x o)} {hy : IsSelfUnit (R := K) (y o)} (h : x = y) :
    Joined (ofClasses x hx T hW) (ofClasses y hy T hW) := by
  subst h
  exact .refl _

theorem _root_.CategoryTheory.ClosedArrow.isSelfUnit_ofObj {X : C} (h : IsSelfUnit (R := K) X) :
    IsSelfUnit (R := K) (ClosedArrow.ofObj K X) := by
  obtain ⟨e, he, h⟩ := h
  refine ⟨ClosedArrow.isoMk (i := ClosedArrow.union (.ofObj K X) (.ofObj K X)) e e ?_,
    ⟨⟨he.1, he.1⟩, ClosedArrow.hom_ext he.2 he.2⟩, fun f => ?_⟩
  · show e.hom ≫ 𝟙 X = tensorHom (𝟙 X) (𝟙 X) ≫ e.hom
    rw [tensorHom_id, Category.comp_id, Category.id_comp]
  · exact ⟨ClosedArrow.hom_ext (h _).1 (h _).1, ClosedArrow.hom_ext (h _).2 (h _).2⟩

/-- A family of split closed morphisms from the objects of `x` to those of `y` that induce
quasi-isomorphisms on morphisms. -/
theorem Joined.of_arrows (J : ObjectFamily K (ClosedArrow K C) op)
    (hJ : IsSelfUnit (R := K) (J.obj o)) {x y : ObjectFamily K C op}
    {hx' : IsSelfUnit (R := K) (x.obj o)} {hy' : IsSelfUnit (R := K) (y.obj o)}
    (hJ' : ∀ s, (J.obj s).IsSplit) (hx : ∀ s, ClosedIso (J.obj s).source (x.obj s))
    (hy : ∀ s, ClosedIso (J.obj s).target (y.obj s))
    (h₁ : ∀ s t, IsHomologyIso (d (J.obj s).target (J.obj t).target)
      (d (J.obj s).source (J.obj t).target) (Linear.leftComp K (J.obj t).target (J.obj s).hom))
    (h₂ : ∀ s t, IsHomologyIso (d (J.obj s).source (J.obj t).source)
      (d (J.obj s).source (J.obj t).target) (Linear.rightComp K (J.obj s).source (J.obj t).hom))
    (hT : ∀ i, ∀ s ∈ T i, IsIso (J.obj s).hom) :
    Joined (ofFamily x hx' T hW) (ofFamily y hy' T hW) :=
  .trans _ _ _ (.symm _ _ (Joined.of_functor (x := J) (hx := hJ)
      (hW := fun i => (hW i).inverseImage (ClosedArrow.sourceFunctor K C).toFunctor)
      (ClosedArrow.sourceFunctor K C) hx
      (fun s t => ClosedArrow.isHomologyIso_left ((hJ' s).extends _) (h₁ s t))
      fun _ _ _ _ _ _ _ => Iff.rfl))
    (Joined.of_functor (ClosedArrow.targetFunctor K C) hy (fun s t =>
      ClosedArrow.isHomologyIso_right ((hJ' s).extends _) (h₂ s t)) fun i s hs t ht f _ =>
        have := hT i s hs
        have := hT i t ht
        ((hW i).right_iff_left f).symm)

/-- The unions of copies of `U` or `Y` with the objects `q s`, for a closed morphism `A : U ⟶ Y`
with a cylinder. -/
theorem Joined.of_cylinder {A : ClosedArrow K C} (c : ClosedArrow.Cylinder A) (n : S → ℕ)
    (q : S → C) (hn : ∀ s t, n (op s t) = n s + n t)
    (hq : ∀ s t, ClosedIso (tensorObj (q s) (q t)) (q (op s t))) {x y : ObjectFamily K C op}
    {hx' : IsSelfUnit (R := K) (x.obj o)} {hy' : IsSelfUnit (R := K) (y.obj o)}
    (hx : ∀ s, ClosedIso (power A.source (n s) (q s)) (x.obj s))
    (hy : ∀ s, ClosedIso (power A.target (n s) (q s)) (y.obj s))
    (h₁ : ∀ s t, IsHomologyIso (d (power A (n s) (.ofObj K (q s))).target
      (power A (n t) (.ofObj K (q t))).target) (d (power A (n s) (.ofObj K (q s))).source _)
        (Linear.leftComp K _ (power A (n s) (.ofObj K (q s))).hom))
    (h₂ : ∀ s t, IsHomologyIso (d (power A (n s) (.ofObj K (q s))).source
      (power A (n t) (.ofObj K (q t))).source) (d _ (power A (n t) (.ofObj K (q t))).target)
        (Linear.rightComp K _ (power A (n t) (.ofObj K (q t))).hom))
    (h₀ : n o = 0) (hT : ∀ i, ∀ s ∈ T i, n s = 0) :
    Joined (ofFamily x hx' T hW) (ofFamily y hy' T hW) := by
  have hq' (s t : S) := (ClosedArrow.closedIso_ofObj_union (R := K) (q s) (q t)).trans
    (ClosedArrow.closedIso_ofObj (hq s t))
  have hu : IsSelfUnit (R := K) (q o) := by
    have := (hx o).symm
    rw [h₀] at this
    exact hx'.of_closedIso this
  have hp (B : ClosedArrow K C) : IsSelfUnit (R := K) (power B (n o) (.ofObj K (q o))) := by
    rw [h₀]
    exact ClosedArrow.isSelfUnit_ofObj hu
  have hT' (B : ClosedArrow K C) : ∀ i, ∀ s ∈ T i, IsIso (power B (n s) (.ofObj K (q s))).hom :=
    fun i s hs => by
      rw [hT i s hs]
      exact inferInstanceAs (IsIso (𝟙 (q s)))
  let v : ObjectFamily K C op := powers c.obj n q hn hq
  have hv : IsSelfUnit (R := K) (v.obj o) := by
    show IsSelfUnit (R := K) (power c.obj (n o) (q o))
    rw [h₀]
    exact hu
  have top : Joined (ofFamily x hx' T hW) (ofFamily v hv T hW) := by
    refine .of_arrows (powers c.topArrow n _ hn hq') (hp _)
      (fun s => ClosedArrow.isSplit_power c.isSplit_topArrow (ClosedArrow.isSplit_ofObj _) (n s))
      (fun s => (ClosedArrow.closedIso_source_power _ _ (n s)).trans (hx s))
      (fun s => ClosedArrow.closedIso_target_power _ _ (n s)) (fun s t => ?_) (fun s t => ?_)
      (hT' _)
    · obtain ⟨f, hf, hf'⟩ := c.hasSquare.power (q s) (n s)
      obtain ⟨g, -, hg⟩ := c.hasSquare.power (q t) (n t)
      exact ClosedArrow.isHomologyIso_leftComp_of_square hf hf' hg (h₁ s t)
    · obtain ⟨f, hf, hf'⟩ := c.hasSquare.power (q t) (n t)
      obtain ⟨g, hg, -⟩ := c.hasSquare.power (q s) (n s)
      exact ClosedArrow.isHomologyIso_rightComp_of_square hf hf' hg (h₂ s t)
  have base : Joined (ofFamily y hy' T hW) (ofFamily v hv T hW) :=
    .of_arrows (powers c.baseArrow n _ hn hq') (hp _)
      (fun s => ClosedArrow.isSplit_power c.isSplit_baseArrow (ClosedArrow.isSplit_ofObj _) (n s))
      (fun s => (ClosedArrow.closedIso_source_power _ _ (n s)).trans (hy s))
      (fun s => ClosedArrow.closedIso_target_power _ _ (n s))
      (fun s t => isHomologyIso_leftComp (ClosedArrow.homotopyEquivalences_power
        c.homotopyEquivalences_base (q s) (n s)) _)
      (fun s t => isHomologyIso_rightComp _ (ClosedArrow.homotopyEquivalences_power
        c.homotopyEquivalences_base (q t) (n t))) (hT' _)
  exact .trans _ _ _ top (.symm _ _ base)

/-- **Replacing circles by resolutions.** Let the objects of a small category `E` be the unions of
copies of an object `Y` and objects `q s`, and let `F : E ⥤ C` be a monoidal functor that is a
quasi-isomorphism on morphisms. Let `A : U ⟶ F Y` be a closed morphism that has a cylinder. If the
unions of copies of `A` with the objects `F (q s)` induce quasi-isomorphisms on the morphisms to the
objects `F Z`, and on the morphisms from unions of copies of `U` and objects `F (q s)`, then `E` is
quasi-isomorphic to the category on these unions. -/
theorem joined_of_cylinder {V : I → MorphismProperty E} {hV : ∀ i, IsHomological K (V i)}
    (F : DGSymmetricMonoidalFunctor K E C) [∀ X Y, IsIso (F.μ X Y)]
    (hF : ∀ X Y, IsHomologyIso (d X Y) (d (F.obj X) (F.obj Y))
      (LeftModule.restrictScalarsMonoidalMap F X Y)) {A : ClosedArrow K C} (c : A.Cylinder) {Y : E}
    (hY : A.target = F.obj Y) (n : S → ℕ) (q : S → E) (hn : ∀ s t, n (op s t) = n s + n t)
    (hq : ∀ s t, ClosedIso (tensorObj (q s) (q t)) (q (op s t)))
    (hE : Function.Bijective fun s => power Y (n s) (q s)) {x : ObjectFamily K C op}
    {hx' : IsSelfUnit (R := K) (x.obj o)} {hE' : IsSelfUnit (R := K) (power Y (n o) (q o))}
    (hx : ∀ s, ClosedIso (power A.source (n s) (F.obj (q s))) (x.obj s))
    (h₁ : ∀ s Z, IsHomologyIso (d (power A (n s) (.ofObj K (F.obj (q s)))).target (F.obj Z))
      (d (power A (n s) (.ofObj K (F.obj (q s)))).source (F.obj Z))
        (Linear.leftComp K (F.obj Z) (power A (n s) (.ofObj K (F.obj (q s)))).hom))
    (h₂ : ∀ s t, IsHomologyIso (d (x.obj s) (power A (n t) (.ofObj K (F.obj (q t)))).source)
      (d (x.obj s) (power A (n t) (.ofObj K (F.obj (q t)))).target)
        (Linear.rightComp K (x.obj s) (power A (n t) (.ofObj K (F.obj (q t)))).hom))
    (h₀ : n o = 0) (hT : ∀ i, ∀ s ∈ T i, n s = 0)
    (hVW : ∀ i {X Y : E} (f : X ⟶ Y), W i (F.map f) ↔ V i f) :
    Joined (ofClasses (fun s => power Y (n s) (q s)) hE' T hV) (ofFamily x hx' T hW) := by
  let y : ObjectFamily K E op := powers Y n q hn hq
  have hq' (s t : S) : ClosedIso (tensorObj (F.obj (q s)) (F.obj (q t))) (F.obj (q (op s t))) :=
    .trans ⟨asIso (F.μ (q s) (q t)), F.μ_mem _ _⟩ (F.closedIso_map (hq s t))
  let z : ObjectFamily K C op := powers (F.obj Y) n (fun s => F.obj (q s)) hn hq'
  have hz : IsSelfUnit (R := K) (z.obj o) := by
    have h := (hx o).symm
    show IsSelfUnit (R := K) (power (F.obj Y) (n o) (F.obj (q o)))
    rw [h₀] at h ⊢
    exact hx'.of_closedIso h
  have h₃ : Joined (ofFamily y hE' T hV) (ofFamily z hz T hW) :=
    .of_functor F (fun s => (F.closedIso_power Y (q s) (n s)).symm) (fun s t => hF _ _)
      fun i _ _ _ _ f _ => (hVW i f).symm
  have h₄ : Joined (ofFamily x hx' T hW) (ofFamily z hz T hW) := by
    refine .of_cylinder c n (fun s => F.obj (q s)) hn hq' hx (fun s => hY ▸ .refl _)
      (fun s t => ClosedArrow.isHomologyIso_leftComp_of_iso ?_ (h₁ s (power Y (n t) (q t))))
      (fun s t => ClosedArrow.isHomologyIso_rightComp_of_iso
        ((ClosedArrow.closedIso_source_power _ _ (n s)).trans (hx s)) (h₂ s t)) h₀ hT
    exact (ClosedArrow.closedIso_target_power _ _ (n t)).trans
      (hY ▸ F.closedIso_power Y (q t) (n t))
  exact .trans _ _ _ (.symm _ _ (Joined.of_bijective y hE' hE))
    (.trans _ _ _ h₃ (.symm _ _ h₄))

end CategoryTheory.MarkedCategory
