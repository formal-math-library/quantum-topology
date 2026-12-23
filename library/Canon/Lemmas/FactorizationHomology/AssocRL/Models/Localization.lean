/-
The category of operators of AssocRL is a localization of the families of basic intervals.
-/
import Canon.Lemmas.FactorizationHomology.AssocRL.EndIntervals
import Canon.Lemmas.FactorizationHomology.AssocRL.Isotopies
import Canon.Lemmas.FactorizationHomology.AssocRL.NestedEnds
import Canon.Lemmas.InfinityCat.RelativeLocalization.EquivalentOver
import Canon.Lemmas.FurtherNotions.GluedExcision.Models.ChainLocalization

/-!
# `AssocRL` as a localization

The nerve of the category of operators of `AssocRL` is the localization of the nerve of the families
of basic intervals of `[-1, 1]` at the isotopies: the families over a chain of operators are nested
families of boxes, of which some keep an end point of `[-1, 1]`, and these form a preorder with
weakly contractible nerve.

## Main results

* `ComparisonTheorems.IntervalAlgebra.isLocalizationAt_toOperators`
-/

universe u

open CategoryTheory Set SSet Simplicial
open FactorizationHomology FactorizationHomology.IntervalOp FurtherNotions.GluedExcision
open InfinityCat FurtherNotions.LineAlgebras FurtherTheory

noncomputable section

namespace ComparisonTheorems.IntervalAlgebra

open AssocRL

variable (J : Set ℝ)

/-- The functor that forgets the intervals, between small categories. -/
abbrev smallToOperators :
    ULiftHom.{u + 1} (IntervalFam.{u} J) ⥤ ULiftHom.{u + 1} Operators.{u + 1} :=
  ULiftHom.down ⋙ IntervalFam.toOperators J ⋙ ULiftHom.up

variable {J}

instance : (smallToOperators.{u} J).Faithful where
  map_injective h := ULift.ext _ _ (Subtype.ext (congrArg ULift.down h))

/-- The identity along an equality of objects stays one when morphisms are no longer lifted. -/
theorem eqToHom_down {X Y : ULiftHom.{u + 1} Operators.{u + 1}} (e : X = Y) :
    (eqToHom e).down = eqToHom (show ULiftHom.objDown X = ULiftHom.objDown Y from e) := by
  subst e
  rfl

/-- A morphism of small categories goes to an identity when it is an isotopy. -/
theorem vertical_smallToOperators_iff {X Y : ULiftHom.{u + 1} (IntervalFam.{u} J)} (f : X ⟶ Y) :
    vertical (smallToOperators J) f ↔ isotopies J f.down :=
  ⟨fun ⟨e, he⟩ => ⟨e, (congrArg ULift.down he).trans (eqToHom_down e)⟩,
    fun ⟨e, he⟩ => ⟨e, ULift.ext _ _ (he.trans (eqToHom_down e).symm)⟩⟩

/-- A family with the same colours lies over another when its members are smaller. -/
theorem isVertical_smallToOperators_iff {k : ℕ} {I I' : Fin k → {I : Set ℝ // IsBasic J I}}
    (hc : ∀ a, IntervalFam.colour J (I a).1 = IntervalFam.colour J (I' a).1) :
    IsVertical (smallToOperators.{u} J) (ULiftHom.objUp (IntervalFam.of I))
      (ULiftHom.objUp (IntervalFam.of I')) ↔ ∀ a, (I a).1 ⊆ (I' a).1 := by
  constructor
  · rintro ⟨f, hf⟩ a
    obtain ⟨e, he⟩ := (vertical_smallToOperators_iff f).1 hf
    exact f.down.2.1 a a (congrFun (exists_eq_eqToHom_iff.1 ⟨e, he⟩).2 a)
  · intro h
    exact ⟨ULift.up (isotopy hc h), (vertical_smallToOperators_iff _).2 (isotopies_isotopy hc h)⟩

/-- In a multimorphism a module that stands first goes to one, and stands first. -/
theorem left_of_isMultimorphism {I : Type*} {σ : I → Colour} {l : List I} {c : Colour}
    (h : IsMultimorphism σ l c) {i : I} (hi : i ∈ l) (hσ : σ i = .L) :
    c = .L ∧ l.head? = some i :=
  ⟨(h i hi).1.elim (fun h => nomatch hσ.symm.trans h) fun h => h.symm.trans hσ, (h i hi).2.1 hσ⟩

/-- In a multimorphism a module that stands last goes to one, and stands last. -/
theorem right_of_isMultimorphism {I : Type*} {σ : I → Colour} {l : List I} {c : Colour}
    (h : IsMultimorphism σ l c) {i : I} (hi : i ∈ l) (hσ : σ i = .R) :
    c = .R ∧ l.getLast? = some i :=
  ⟨(h i hi).1.elim (fun h => nomatch hσ.symm.trans h) fun h => h.symm.trans hσ, (h i hi).2.2 hσ⟩

variable {n : ℕ} (τ : ComposableArrows (ULiftHom.{u + 1} Operators.{u + 1}) n)

/-- The chain of finite sets with ordered fibres under a chain of operators. -/
abbrev orderChain : ComposableArrows Assoc n :=
  τ ⋙ ULiftHom.down ⋙ forgetColours

/-- The colour of an element of a chain. -/
abbrev colourAt (i : Fin (n + 1)) : Fin (count (orderChain τ) i) → Colour :=
  (ULiftHom.objDown (τ.obj i)).colour

/-- The elements coloured `L` and `R`. -/
def endMarks : EndMarks (orderChain τ) where
  left i a := colourAt τ i a = .L
  right i a := colourAt τ i a = .R
  left_place _ _ h _ b hab := left_of_isMultimorphism
    (Operators.Hom.isMultimorphism (τ.map h).down b)
      ((Operators.Hom.mem_fibre (τ.map h).down).2 hab)
  right_place _ _ h _ b hab := right_of_isMultimorphism
    (Operators.Hom.isMultimorphism (τ.map h).down b)
      ((Operators.Hom.mem_fibre (τ.map h).down).2 hab)

variable {τ}

/-- The coordinates of a nested family of boxes are admitted when its boxes fit the colours. -/
theorem coordinates_mem_coordinateSet_iff {z : NestedBoxes (orderChain τ)} :
    z.coordinates ∈ (endMarks τ).coordinateSet ↔ ∀ i a, Fits (colourAt τ i a) (z.box i a) := by
  constructor
  · rintro ⟨-, h₁, h₂⟩ i a
    exact ⟨neg_le.1 (h₁ (.inl ⟨i, a⟩)), h₁ (.inr ⟨i, a⟩),
      fun h => neg_eq_iff_eq_neg.1 (h₂ (.inl ⟨i, a⟩) h), h₂ (.inr ⟨i, a⟩)⟩
  · intro h
    refine ⟨⟨z, rfl⟩, ?_, ?_⟩
    · rintro (⟨i, a⟩ | ⟨i, a⟩)
      exacts [neg_le.1 (h i a).neg_one_le, (h i a).le_one]
    · rintro (⟨i, a⟩ | ⟨i, a⟩) hk
      exacts [neg_eq_iff_eq_neg.2 ((h i a).lo_eq hk), (h i a).hi_eq hk]

/-- The chain of families of basic intervals of a nested family of boxes. -/
def endChain (z : NestedBoxes (orderChain τ)) (hz : ∀ i a, Fits (colourAt τ i a) (z.box i a)) :
    ComposableArrows (ULiftHom.{u + 1} (IntervalFam.{u} (Icc (-1) 1))) n where
  obj i := ULiftHom.objUp (IntervalFam.of fun a => ⟨_, (hz i a).isBasic⟩)
  map {i j} h := ULift.up ⟨recolour (funext fun a => (hz i a).colour_endInterval)
    (funext fun a => (hz j a).colour_endInterval) (τ.map h).down, fun a b hab =>
      ((hz i a).endInterval_subset_iff (hz j b) (fun ha => ((endMarks τ).left_place h hab ha).1)
        fun ha => ((endMarks τ).right_place h hab ha).1).2 (z.box_le h hab), fun b =>
          (z.ordered h b).imp fun {a a'} h' => ((hz i a).precedes_endInterval_iff (hz i a')).2 h'⟩
  map_id i := ULift.ext _ _ (Subtype.ext (Operators.Hom.ext
    (congrArg (fun f : τ.obj i ⟶ τ.obj i => Operators.Hom.map f.down) (τ.map_id i))
      (congrArg (fun f : τ.obj i ⟶ τ.obj i => Operators.Hom.fibre f.down) (τ.map_id i))))
  map_comp {i _ k} h h' := ULift.ext _ _ (Subtype.ext (Operators.Hom.ext
    (congrArg (fun f : τ.obj i ⟶ τ.obj k => Operators.Hom.map f.down) (τ.map_comp h h'))
      (congrArg (fun f : τ.obj i ⟶ τ.obj k => Operators.Hom.fibre f.down) (τ.map_comp h h'))))

/-- Lifted morphisms are equal when the morphisms are. -/
theorem up_heq {X X' Y Y' : Operators.{u + 1}} (hX : X = X') (hY : Y = Y') {f : X ⟶ Y}
    {g : X' ⟶ Y'} (h : f ≍ g) :
    (ULift.up f : ULiftHom.objUp.{u + 1} X ⟶ ULiftHom.objUp Y) ≍
      (ULift.up g : ULiftHom.objUp.{u + 1} X' ⟶ ULiftHom.objUp Y') := by
  subst hX hY
  obtain rfl := eq_of_heq h
  rfl

/-- The chain lies over the given one. -/
theorem endChain_comp (z : NestedBoxes (orderChain τ))
    (hz : ∀ i a, Fits (colourAt τ i a) (z.box i a)) :
    endChain z hz ⋙ smallToOperators (Icc (-1) 1) = τ := by
  have hc : ∀ i, (fun a => IntervalFam.colour (Icc (-1) 1)
      (endInterval (colourAt τ i a) (z.box i a))) = colourAt τ i :=
    fun i => funext fun a => (hz i a).colour_endInterval
  exact Functor.hext (fun i => congrArg (fun σ => ULiftHom.objUp (Operators.of σ)) (hc i))
    fun i j h => up_heq (congrArg Operators.of (hc i)) (congrArg Operators.of (hc j))
      (hom_heq (hc i) (hc j) rfl rfl)

/-- The lift of a chain. -/
def endLift (z : NestedBoxes (orderChain τ)) (hz : ∀ i a, Fits (colourAt τ i a) (z.box i a)) :
    ChainLift (smallToOperators.{u} (Icc (-1) 1)) τ :=
  ⟨endChain z hz, endChain_comp z hz⟩

/-- The lifts of two nested families of boxes are ordered as the coordinates of these families. -/
theorem endLift_le_iff {z z' : NestedBoxes (orderChain τ)}
    {hz : ∀ i a, Fits (colourAt τ i a) (z.box i a)}
    {hz' : ∀ i a, Fits (colourAt τ i a) (z'.box i a)} :
    endLift z hz ≤ endLift z' hz' ↔ z.coordinates ≤ z'.coordinates := by
  rw [NestedBoxes.coordinates_le_iff, NestedBoxes.lift_le_lift_iff]
  refine forall_congr' fun i => (isVertical_smallToOperators_iff fun a => ?_).trans
    (forall_congr' fun a => (hz i a).endInterval_subset_iff (hz' i a) id id)
  exact (hz i a).colour_endInterval.trans (hz' i a).colour_endInterval.symm

/-- Every lift of a chain is a nested family of boxes. -/
theorem exists_endLift (x : ChainLift (smallToOperators.{u} (Icc (-1) 1)) τ) :
    ∃ (z : NestedBoxes (orderChain τ)) (hz : ∀ i a, Fits (colourAt τ i a) (z.box i a)),
      endLift z hz ≤ x ∧ x ≤ endLift z hz := by
  obtain ⟨c, rfl⟩ := x
  choose b hb h using fun i a => exists_endInterval_eq ((ULiftHom.objDown (c.obj i)).down.2 a).2
  have hle : ∀ {i j} (h' : i ⟶ j) {a a'}, Operators.Hom.map (c.map h').down.1 a = some a' →
      b i a ≤ b j a' := fun {i j} h' {a a'} haa' => by
    have H := (c.map h').down.2.1 a a' haa'
    have hm := (Operators.Hom.mem_fibre (c.map h').down.1).2 haa'
    have hf := Operators.Hom.isMultimorphism (c.map h').down.1 a'
    exact ((hb i a).endInterval_subset_iff (hb j a')
      (fun ha => (left_of_isMultimorphism hf hm ha).1)
      fun ha => (right_of_isMultimorphism hf hm ha).1).1
        ((h i a).subset.trans (H.trans (h j a').superset))
  refine ⟨{ box := b, box_le := fun i j h' a a' => hle h', ordered := fun i j h' a =>
    ((c.map h').down.2.2 a).imp fun {a a'} h'' =>
      ((hb i a).precedes_endInterval_iff (hb i a')).1 ?_ },
      hb, ?_, ?_⟩
  · exact fun x hx x' hx' => h'' x ((h i a).subset hx) x' ((h i a').subset hx')
  · exact fun i => (isVertical_smallToOperators_iff fun a => (hb i a).colour_endInterval).2
      fun a => (h i a).subset
  · exact fun i => (isVertical_smallToOperators_iff fun a => (hb i a).colour_endInterval.symm).2
      fun a => (h i a).superset

/-- **The families of basic intervals over a chain of operators form a preorder with weakly
contractible nerve.** -/
theorem isContractible_nerve_chainLift_smallToOperators :
    Nonempty (ChainLift (smallToOperators.{u} (Icc (-1) 1)) τ) ∧
      IsContractible (nerve (ChainLift (smallToOperators.{u} (Icc (-1) 1)) τ)) := by
  choose z hz h h' using exists_endLift (τ := τ)
  refine (endMarks τ).isContractible_nerve z (fun x y => ?_) ?_
  · exact ⟨fun hxy => endLift_le_iff.1 ((h x).trans (hxy.trans (h' y))),
      fun hxy => (h' x).trans ((endLift_le_iff.2 hxy).trans (h y))⟩
  · refine subset_antisymm (fun _ ⟨x, hx⟩ => hx ▸ coordinates_mem_coordinateSet_iff.2 (hz x)) ?_
    rintro e he
    obtain ⟨w, rfl⟩ := he.1
    have hw := coordinates_mem_coordinateSet_iff.1 he
    exact ⟨endLift w hw, le_antisymm (endLift_le_iff (hz' := hw).1 (h _))
      (endLift_le_iff (hz := hw).1 (h' _))⟩

/-- **The category of operators of `AssocRL` is the localization of the families of basic intervals
of `[-1, 1]` at the isotopies.** -/
theorem isLocalizationAt_toOperators : IsLocalizationAt (nerveEdges (isotopies (Icc (-1) 1)))
    (nerveMap (IntervalFam.toOperators.{u} (Icc (-1) 1))) := by
  have h := isLocalizationAt_nerveMap_of_chainLift (p := smallToOperators.{u} (Icc (-1) 1))
    fun _ => isContractible_nerve_chainLift_smallToOperators
  exact isLocalizationAt_iso_comp (nerveLiftIso _).symm
    (fun e => vertical_smallToOperators_iff (ULift.up (ComposableArrows.hom e)))
    (isLocalizationAt_comp_of_isEquivalence h (isEquivalence_of_isIso (nerveLiftIso _).hom))

/-- **Maps from `AssocRL` over pointed finite sets are equivalent** when they are on the families of
basic intervals of `[-1, 1]`. -/
theorem areNaturallyEquivalentOver_of_toOperators {V : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
    {S S' : assocRL.{u + 1}.1 ⟶ V} (hS : S ≫ q = S' ≫ q)
    (h : AreNaturallyEquivalentOver q (nerveMap (IntervalFam.toOperators (Icc (-1) 1)) ≫ S)
      (nerveMap (IntervalFam.toOperators (Icc (-1) 1)) ≫ S')) :
    AreNaturallyEquivalentOver q S S' := by
  have := h.innerFibration
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  have : Quasicategory V := quasicategory_of_innerFibration q
  exact areNaturallyEquivalentOver_of_isLocalizationAt isLocalizationAt_toOperators hS h

end ComparisonTheorems.IntervalAlgebra

end
