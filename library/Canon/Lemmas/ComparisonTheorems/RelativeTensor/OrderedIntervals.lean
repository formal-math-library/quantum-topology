/-
Families of intervals and their order along the line.
-/
import Canon.Lemmas.FactorizationHomology.AssocRL.Components
import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence

/-!
# Functors that keep the order of intervals

The families of intervals in `J` are a full subcategory of the families of disks in `J`, and they
are the families of basic intervals.  There is only one functor from them to the operators of
`AssocRL` that keeps the order of disjoint intervals along `J`.

## Main result

* `AdditionalLemmas.OrderedIntervals.exists_keepsOrder_iff`: **the two ways to compare** a functor on the
  disks with an algebra over `AssocRL` agree.
-/

universe u

open CategoryTheory Set InfinityCat FactorizationHomology FactorizationHomology.IntervalOp
open ComparisonTheorems.IntervalAlgebra

noncomputable section

namespace AdditionalLemmas.OrderedIntervals

variable {J : Set ℝ}

/-- The families whose members are intervals, among the families of disks in `J`. -/
abbrev intervals (J : Set ℝ) : ObjectProperty (Fam.{u} J) := fun X =>
  ∀ i, (X.down.2 i).1.Nonempty ∧ (X.down.2 i).1.OrdConnected

/-- The colours of the members of a family, for the colours `c` of intervals. -/
abbrev colours (c : Set ℝ → AssocRL.Colour) (X : (intervals.{u} J).FullSubcategory) :
    AssocRL.Operators.{u + 1} :=
  .of fun i => c (X.obj.down.2 i).1

/-- The functor `G` sends each family of intervals to their colours, and disjoint intervals in one
interval to their linear order along `J`. -/
def KeepsOrder (c : Set ℝ → AssocRL.Colour)
    (G : (intervals.{u} J).FullSubcategory ⥤ AssocRL.Operators.{u + 1}) : Prop :=
  ∃ hG : ∀ X, G.obj X = colours c X, ∀ (X Y : (intervals.{u} J).FullSubcategory) (a : X ⟶ Y),
    ∃ (l : _) (h : AssocRL.Operators.IsHom (colours c X) (colours c Y)
        (((intervals J).ι.map a).down.1, l)),
      G.map a = eqToHom (hG X) ≫
        (⟨(((intervals J).ι.map a).down.1, l), h⟩ : colours c X ⟶ colours c Y) ≫
          eqToHom (hG Y).symm ∧
      ∀ j, (l j).Pairwise fun i i' =>
        ∀ x ∈ (X.obj.down.2 i).1, ∀ y ∈ (X.obj.down.2 i').1, x < y

/-- A family of intervals is a family of basic intervals. -/
theorem exists_toFam_eq (X : (intervals.{u} J).FullSubcategory) :
    ∃ S : IntervalFam.{u} J, (IntervalFam.toFam J).obj S = X.obj :=
  ⟨.up ⟨X.obj.card, fun i => ⟨X.obj.mem i, (X.obj.down.2 i).2.isBasic_of_isPreconnected
    (X.property i).1 (X.property i).2.isPreconnected⟩⟩, rfl⟩

/-- The functor from the families of basic intervals to the families of intervals. -/
def lift (J : Set ℝ) : IntervalFam.{u} J ⥤ (intervals.{u} J).FullSubcategory :=
  (intervals J).lift (IntervalFam.toFam J) fun S i =>
    ⟨(S.down.2 i).2.2.1, (S.down.2 i).2.2.2.1⟩

/-- The map of nerves that a functor on the families of intervals gives. -/
def onNerves (G : (intervals.{u} J).FullSubcategory ⥤ AssocRL.Operators.{u + 1}) :
    nerve (intervals.{u} J).FullSubcategory ⟶ nerve AssocRL.Operators.{u + 1} where
  app _ := ↾(fun x => x ⋙ G)
  naturality _ _ _ := rfl

/-- A functor that keeps the order is the functor to the operators on the basic intervals. -/
theorem KeepsOrder.lift_comp {G : (intervals.{u} J).FullSubcategory ⥤ AssocRL.Operators.{u + 1}}
    (h : KeepsOrder (IntervalFam.colour J) G) : lift J ⋙ G = IntervalFam.toOperators J := by
  obtain ⟨hG, h⟩ := h
  refine CategoryTheory.Functor.ext (fun S => hG ((lift J).obj S)) fun S S' f => ?_
  obtain ⟨l, hl, h₁, h₂⟩ := h _ _ ((lift J).map f)
  refine h₁.trans ?_
  congr 2
  let g : S ⟶ S' := ⟨⟨(f.1.map, l), hl⟩, f.2.1, h₂⟩
  have hg : g = f := toFam_map_injective rfl
  exact congrArg Subtype.val hg

/-- The functor of components keeps the order. -/
theorem keepsOrder_components : KeepsOrder (IntervalFam.colour J)
    ((intervals.{u} J).ι ⋙ components J ⋙ IntervalFam.toOperators J) := by
  have key (X : (intervals.{u} J).FullSubcategory) :
      (componentFam X.obj).colours = colours (IntervalFam.colour J) X := by
    obtain ⟨S, hS⟩ := exists_toFam_eq X
    obtain ⟨X, hX⟩ := X
    subst hS
    change _ = S.colours
    exact congrArg IntervalFam.colours (componentFam_toFam S)
  refine ⟨key, fun X Y a => ?_⟩
  obtain ⟨S, hS⟩ := exists_toFam_eq X
  obtain ⟨S', hS'⟩ := exists_toFam_eq Y
  obtain ⟨X, hX⟩ := X
  obtain ⟨Y, hY⟩ := Y
  subst hS hS'
  obtain ⟨f, hf⟩ : ∃ f, (IntervalFam.toFam J).map f = (intervals J).ι.map a :=
    (fullyFaithfulToFam J).map_surjective ((intervals J).ι.map a)
  have hfa : f.1.map = ((intervals J).ι.map a).down.1 := by rw [← hf]; rfl
  refine ⟨f.1.fibre, hfa ▸ f.1.2, ?_, f.2.2⟩
  have h1 : (⟨(((intervals J).ι.map a).down.1, f.1.fibre), hfa ▸ f.1.2⟩ :
      S.colours ⟶ S'.colours) = f.1 := Subtype.ext (Prod.ext hfa.symm rfl)
  have h2 : (IntervalFam.toOperators J).map (mapComponents ((intervals J).ι.map a)) =
      eqToHom (congrArg IntervalFam.colours (componentFam_toFam S)) ≫ f.1 ≫
        eqToHom (congrArg IntervalFam.colours (componentFam_toFam S')).symm := by
    rw [← hf, mapComponents_toFam_map, CategoryTheory.Functor.map_comp,
      CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
    rfl
  rw [← h1] at h2
  exact h2

/-- The components of a family of intervals are its members. -/
theorem ι_comp_components_comp_toFam :
    ((intervals.{u} J).ι ⋙ components J) ⋙ IntervalFam.toFam J = (intervals J).ι := by
  have key (X : (intervals.{u} J).FullSubcategory) :
      (IntervalFam.toFam J).obj (componentFam X.obj) = X.obj := by
    obtain ⟨S, hS⟩ := exists_toFam_eq X
    rw [← hS, componentFam_toFam]
  refine CategoryTheory.Functor.ext key fun X Y a => ?_
  obtain ⟨S, hS⟩ := exists_toFam_eq X
  obtain ⟨S', hS'⟩ := exists_toFam_eq Y
  obtain ⟨X, hX⟩ := X
  obtain ⟨Y, hY⟩ := Y
  subst hS hS'
  obtain ⟨f, hf⟩ : ∃ f, (IntervalFam.toFam J).map f = (intervals J).ι.map a :=
    (fullyFaithfulToFam J).map_surjective ((intervals J).ι.map a)
  change (IntervalFam.toFam J).map (mapComponents ((intervals J).ι.map a)) = _
  rw [← hf, mapComponents_toFam_map, CategoryTheory.Functor.map_comp,
    CategoryTheory.Functor.map_comp, eqToHom_map, eqToHom_map]
  rfl

open Classical in
/-- The colours of intervals in `[-1, 1]`. -/
theorem colour_Icc : IntervalFam.colour (Icc (-1) 1) = fun U : Set ℝ =>
    if (-1 : ℝ) ∈ U then .L else if (1 : ℝ) ∈ U then .R else .M := by
  have h : (-1 : ℝ) ≤ 1 := by norm_num
  have h1 (U : Set ℝ) : (∃ x ∈ U, IsLeast (Icc (-1) 1) x) ↔ -1 ∈ U :=
    ⟨fun ⟨x, hx, h'⟩ => h'.unique (isLeast_Icc h) ▸ hx, fun hU => ⟨-1, hU, isLeast_Icc h⟩⟩
  have h2 (U : Set ℝ) : (∃ x ∈ U, IsGreatest (Icc (-1) 1) x) ↔ 1 ∈ U :=
    ⟨fun ⟨x, hx, h'⟩ => h'.unique (isGreatest_Icc h) ▸ hx, fun hU => ⟨1, hU, isGreatest_Icc h⟩⟩
  exact funext fun U => if_congr (h1 U) rfl (if_congr (h2 U) rfl rfl)

/-- **A functor on the disks and an algebra over `AssocRL`** agree on the families of intervals by a
functor that keeps the order if and only if they agree on the families of basic intervals. -/
theorem exists_keepsOrder_iff {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    (hq : IsCoCartesianFibration q) {T : (IntervalOp.{u} J).1 ⟶ V} {E : assocRL.{u + 1}.1 ⟶ V}
    {c : Set ℝ → AssocRL.Colour} (hc : c = IntervalFam.colour J) :
    (∃ G, KeepsOrder c G ∧
      AreNaturallyEquivalentOver q (nerveMap (intervals.{u} J).ι ≫ T) (onNerves G ≫ E)) ↔
    AreNaturallyEquivalentOver q (nerveMap (IntervalFam.toOperators J) ≫ E)
      (IntervalFam.discs J ≫ T) := by
  subst hc
  constructor
  · rintro ⟨G, hG, h⟩
    let φ : nerve (IntervalFam.{u} J) ⟶ nerve (intervals.{u} J).FullSubcategory :=
      { app _ := ↾fun x => x ⋙ lift J
        naturality _ _ _ := rfl }
    rw [← hG.lift_comp]
    exact CatTransfer.areNaturallyEquivalentOver_comp_left φ
      (CatTransfer.areNaturallyEquivalentOver_symm hq h)
  · intro h
    let φ : nerve (intervals.{u} J).FullSubcategory ⟶ nerve (IntervalFam.{u} J) :=
      { app _ := ↾fun x => x ⋙ (intervals J).ι ⋙ components J
        naturality _ _ _ := rfl }
    refine ⟨_, keepsOrder_components, ?_⟩
    have h1 : φ ≫ IntervalFam.discs J = nerveMap (intervals J).ι :=
      congrArg nerveMap ι_comp_components_comp_toFam
    have h2 := CatTransfer.areNaturallyEquivalentOver_comp_left φ
      (CatTransfer.areNaturallyEquivalentOver_symm hq h)
    rw [← Category.assoc φ, h1] at h2
    exact h2

end AdditionalLemmas.OrderedIntervals
