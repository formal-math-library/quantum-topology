import Canon.AlgebraicTopology.Theta.FramedTangle
import Canon.AlgebraicTopology.Theta.SegalSheaf.Sanity
import Canon.Lemmas.AlgebraicTopology.Theta.LevelComponents

/-!
# Tests for the univalent completion and its base point

* Examples: a univalent Segal sheaf is its own completion, so is `Bℕ`; the inclusion of the origin
  into the constant presheaf at the line `ℝ¹` completes the point by a presheaf that is not
  isomorphic to it.
* Properties: a completion is unique up to a unique isomorphism of the localized category, every
  map to a univalent Segal sheaf factors uniquely through it, the completion of a univalent
  sheaf changes no set of path components, and a completion of the nerve of two isomorphic
  objects puts the two in one path component.
* Non-examples: the nerve of two isomorphic objects is not its own completion, `Bℕ` is not
  completed by a presheaf with one component at each level, and the point is not completed by
  the constant presheaf at two points.
* The base point of a completion is the image of the given object under the unit.
-/

namespace CategoryTheory.Theta.FramedTangleSanity

open CategoryTheory Limits Opposite

universe u

open Canon.Models.NatDeloopingTheta

variable {n : ℕ}

/-- The flagged (∞,n)-category of a univalent Segal sheaf. -/
abbrev flagged (D : UnivalentSegalSheaf.{u} n) :
    ObjectProperty.FullSubcategory (IsSegalSheaf.{u} (n := n)) :=
  ⟨D.obj, D.property.1⟩

/-! ### Examples -/

/-- A levelwise weak homotopy equivalence into a univalent Segal sheaf is a completion. -/
def ofWeq {C : ObjectProperty.FullSubcategory (IsSegalSheaf.{u} (n := n))}
    (D : UnivalentSegalSheaf.{u} n) (η : C.obj ⟶ D.obj) (hη : levelwiseWeakEquivalences n η) :
    UnivalentCompletion C where
  target := D
  unit := η
  isCompletion E := by
    have := Localization.inverts (levelwiseWeakEquivalences.{u} n).Q
      (levelwiseWeakEquivalences.{u} n) η hη
    exact (asIso ((levelwiseWeakEquivalences.{u} n).Q.map η)).homFromEquiv.symm.bijective

/-- A univalent Segal sheaf is its own completion, by the identity. -/
def ofUnivalent (D : UnivalentSegalSheaf.{u} n) : UnivalentCompletion (flagged D) where
  target := D
  unit := 𝟙 D.obj
  isCompletion E := by
    simp only [CategoryTheory.Functor.map_id, Category.id_comp]
    exact Function.bijective_id

/-- The nerve of the monoid `ℕ` as a univalent Segal sheaf. -/
def natDelooping : UnivalentSegalSheaf.{0} 1 :=
  ⟨natNerve, SegalSheafSanity.isUnivalentSegalSheaf_natNerve⟩

/-- The walking endomorphism `Bℕ` is its own completion, and the unit is the identity. -/
theorem exists_completion_natNerve :
    ∃ c : UnivalentCompletion (flagged natDelooping), c.target = natDelooping ∧ HEq c.unit
      (𝟙 natNerve) :=
  ⟨ofUnivalent natDelooping, rfl, HEq.rfl⟩

/-- The constant presheaf at a space, as an (∞,n)-category. -/
def constSheaf (n : ℕ) (X : TopCat.{0}) : UnivalentSegalSheaf.{0} n :=
  ⟨(Functor.const (Theta n)ᵒᵖ).obj X, SegalSheafSanity.isUnivalentSegalSheaf_const X⟩

/-- The inclusion of the origin into the line, on constant presheaves. -/
def lineUnit (n : ℕ) :
    (constSheaf n (TopCat.of PUnit)).obj ⟶ (constSheaf n (TopCat.of (Fin 1 → ℝ))).obj :=
  (Functor.const (Theta n)ᵒᵖ).map
    (TopCat.ofHom (ContinuousMap.const PUnit (0 : Fin 1 → ℝ)))

/-- The completion of the point by the line. -/
def lineCompletion (n : ℕ) : UnivalentCompletion (flagged (constSheaf n (TopCat.of PUnit))) :=
  ofWeq (constSheaf n (TopCat.of (Fin 1 → ℝ))) (lineUnit n)
    SegalSheafSanity.levelwiseWeakEquivalences_const_zero

/-- Completions are taken up to levelwise weak homotopy equivalence: the point is completed by
the line, whose levels are not single points. -/
theorem exists_completion_not_subsingleton (n : ℕ) :
    ∃ (h : IsUnivalentSegalSheaf ((Functor.const (Theta n)ᵒᵖ).obj (TopCat.of PUnit.{1})))
      (c : UnivalentCompletion ⟨_, h.1⟩), ∀ T, ¬ Subsingleton (c.target.obj.obj T) :=
  ⟨(constSheaf n (TopCat.of PUnit)).property, lineCompletion n, fun _ h =>
    zero_ne_one (congrFun (@Subsingleton.elim (Fin 1 → ℝ) h 0 1) 0)⟩

/-! ### The universal property -/

/-- A map of presheaves to a univalent Segal sheaf factors uniquely through a completion in the
localized category. -/
theorem existsUnique_factor {C : ObjectProperty.FullSubcategory (IsSegalSheaf.{u} (n := n))}
    (c : UnivalentCompletion C) (D : UnivalentSegalSheaf.{u} n) (α : C.obj ⟶ D.obj) :
    ∃! g : (levelwiseWeakEquivalences n).Q.obj c.target.obj ⟶
        (levelwiseWeakEquivalences n).Q.obj D.obj,
      (levelwiseWeakEquivalences n).Q.map c.unit ≫ g = (levelwiseWeakEquivalences n).Q.map α :=
  (c.isCompletion D).existsUnique _

/-- Two completions differ by a unique morphism of the localized category compatible with the
units, and it is an isomorphism. -/
theorem existsUnique_comparison {C : ObjectProperty.FullSubcategory (IsSegalSheaf.{u} (n := n))}
    (c c' : UnivalentCompletion C) :
    ∃! g : (levelwiseWeakEquivalences n).Q.obj c.target.obj ⟶
        (levelwiseWeakEquivalences n).Q.obj c'.target.obj,
      (levelwiseWeakEquivalences n).Q.map c.unit ≫ g =
          (levelwiseWeakEquivalences n).Q.map c'.unit ∧ IsIso g := by
  obtain ⟨g, hg, huniq⟩ := existsUnique_factor c c'.target c'.unit
  obtain ⟨g', hg', -⟩ := existsUnique_factor c' c.target c.unit
  change (levelwiseWeakEquivalences n).Q.map c.unit ≫ g = _ at hg
  change (levelwiseWeakEquivalences n).Q.map c'.unit ≫ g' = _ at hg'
  refine ⟨g, ⟨hg, ⟨g', (c.isCompletion c.target).1 ?_, (c'.isCompletion c'.target).1 ?_⟩⟩,
    fun y hy => huniq y hy.1⟩
  · simp only [← Category.assoc, hg, hg', Category.comp_id]
  · simp only [← Category.assoc, hg, hg', Category.comp_id]

/-- The unit of a completion of a univalent Segal sheaf is invertible in the localized category:
completing is idempotent. -/
theorem isIso_unit_of_univalent (D : UnivalentSegalSheaf.{u} n)
    (c : UnivalentCompletion (flagged D)) :
    IsIso ((levelwiseWeakEquivalences n).Q.map c.unit) := by
  obtain ⟨g, hg⟩ := (c.isCompletion D).2 (𝟙 ((levelwiseWeakEquivalences n).Q.obj D.obj))
  dsimp only at hg
  refine ⟨g, hg, (c.isCompletion c.target).1 ?_⟩
  show _ ≫ g ≫ _ = _ ≫ 𝟙 _
  rw [← Category.assoc, hg, Category.id_comp, Category.comp_id]

/-- The unit of a completion of a univalent Segal sheaf is bijective on the path components of
every level. -/
theorem bijective_components_unit (D : UnivalentSegalSheaf.{u} n)
    (c : UnivalentCompletion (flagged D)) (T : (Theta n)ᵒᵖ) :
    Function.Bijective ((levelComponents n T).map c.unit) := by
  have := isIso_unit_of_univalent D c
  have h : IsIso ((levelComponents n T).map c.unit) :=
    (NatIso.isIso_map_iff (Localization.fac (levelComponents n T)
      (levelComponents_isInvertedBy n T) (levelwiseWeakEquivalences n).Q) c.unit).1
        (Functor.map_isIso (Localization.lift (levelComponents n T)
          (levelComponents_isInvertedBy n T) (levelwiseWeakEquivalences n).Q)
          ((levelwiseWeakEquivalences n).Q.map c.unit))
  exact (isIso_iff_bijective _).1 h

/-- Points of one component of a discrete space are equal. -/
theorem eq_of_levelComponent_eq {F : (Theta n)ᵒᵖ ⥤ TopCat.{u}} {T : (Theta n)ᵒᵖ}
    [DiscreteTopology (F.obj T)] {x y : F.obj T}
    (h : levelComponent x = levelComponent y) : x = y := by
  obtain ⟨γ⟩ := Quotient.exact h
  have : DiscreteTopology (TopCat.toDeltaGenerated.obj (F.obj T)) :=
    discreteTopology_coreflection (F.obj T)
  exact (γ.target.symm.trans ((path_const γ.toContinuousMap 1).trans γ.source)).symm

/-! ### Non-examples -/

/-- `Bℕ` is not completed by a presheaf whose levels have one path component, as its levels
have infinitely many and completion does not change them. -/
theorem not_exists_completion_natNerve_subsingleton :
    ∃ h : IsSegalSheaf natNerve,
      IsUnivalentSegalSheaf ((Functor.const (Theta 1)ᵒᵖ).obj (TopCat.of PUnit.{1})) ∧
        ¬ ∃ c : UnivalentCompletion ⟨natNerve, h⟩,
          ∀ T, Subsingleton ((levelComponents 1 T).obj c.target.obj) := by
  refine ⟨SegalSheafSanity.isSegalSheaf_natNerve,
    SegalSheafSanity.isUnivalentSegalSheaf_const _, ?_⟩
  rintro ⟨c, hc⟩
  have h := (bijective_components_unit natDelooping c (op (simplex 1))).1
    ((hc _).elim ((levelComponents 1 _).map c.unit
        (levelComponent (F := natNerve) (T := op (simplex 1)) (NatSimplex.zero _)))
      ((levelComponents 1 _).map c.unit (levelComponent (F := natNerve) (T := op (simplex 1)) (natEdge 1))))
  exact absurd (congrFun (congrFun (congrArg Subtype.val (eq_of_levelComponent_eq h).symm)
    (0 : Fin 2)) (1 : Fin 2)) (by decide)

/-- The point is not completed by the constant presheaf at two points: completion does not
change a univalent sheaf. -/
theorem not_exists_completion_punit_bool (n : ℕ) :
    ∃ h : IsUnivalentSegalSheaf ((Functor.const (Theta n)ᵒᵖ).obj (TopCat.of PUnit.{1})),
      IsUnivalentSegalSheaf ((Functor.const (Theta n)ᵒᵖ).obj (TopCat.of Bool)) ∧
        ¬ ∃ c : UnivalentCompletion ⟨_, h.1⟩,
          c.target.obj = (Functor.const (Theta n)ᵒᵖ).obj (TopCat.of Bool) := by
  refine ⟨(constSheaf n (TopCat.of PUnit)).property, (constSheaf n (TopCat.of Bool)).property, ?_⟩
  rintro ⟨⟨⟨D, hD⟩, η, h⟩, e⟩
  change D = _ at e
  subst e
  obtain ⟨x, hx⟩ := (bijective_components_unit (constSheaf n (TopCat.of PUnit)) ⟨_, η, h⟩ (op (cell n 0 (Nat.zero_le n)))).2
    (levelComponent (F := (constSheaf n (TopCat.of Bool)).obj) false)
  obtain ⟨y, hy⟩ := (bijective_components_unit (constSheaf n (TopCat.of PUnit)) ⟨_, η, h⟩ (op (cell n 0 (Nat.zero_le n)))).2
    (levelComponent (F := (constSheaf n (TopCat.of Bool)).obj) true)
  have : x = y := by
    obtain ⟨x, rfl⟩ := levelComponent_surjective x
    obtain ⟨y, rfl⟩ := levelComponent_surjective y
    rfl
  subst this
  have hd : DiscreteTopology ((constSheaf n (TopCat.of Bool)).obj.obj
      (op (cell n 0 (Nat.zero_le n)))) := inferInstanceAs (DiscreteTopology Bool)
  exact Bool.false_ne_true (eq_of_levelComponent_eq (hx.symm.trans hy))

/-- The nerve of two isomorphic objects as a flagged (∞,1)-category. -/
def twoObjects : ObjectProperty.FullSubcategory (IsSegalSheaf.{0} (n := 1)) :=
  ⟨colourNerve Bool, SegalSheafSanity.isSegalSheaf_colourNerve Bool⟩

/-- The nerve of two isomorphic objects is not its own completion: it is not univalent. -/
theorem not_exists_completion_twoObjects_self :
    ∃ h : IsSegalSheaf (colourNerve Bool),
      ¬ ∃ c : UnivalentCompletion ⟨colourNerve Bool, h⟩, c.target.obj = colourNerve Bool :=
  ⟨SegalSheafSanity.isSegalSheaf_colourNerve Bool, fun ⟨c, h⟩ => SegalSheafSanity.not_isUnivalentSegalSheaf_colourNerve (h ▸ c.target.property)⟩

/-- A map from the nerve of two isomorphic objects to a univalent Segal sheaf sends them to one
path component of the objects. -/
theorem levelComponent_eq_of_univalent (D : UnivalentSegalSheaf.{0} 1)
    (α : colourNerve Bool ⟶ D.obj) (b b' : Bool) :
    levelComponent (α.app (op (simplex 0)) (fun _ => b)) =
      levelComponent (α.app (op (simplex 0)) (fun _ => b')) := by
  let q : UnivalenceLimit D.obj univalenceDiagramOne :=
    ⟨(fun r => α.app _ (SegalSheafSanity.alternating.1.1 r), fun d =>
      ContinuousMap.const _ (α.app _ (SegalSheafSanity.alternating.1.2 d 0))), fun d => by
      constructor
      · show α.app _ (SegalSheafSanity.alternating.1.2 d 0) = _
        rw [(SegalSheafSanity.alternating.2 d).1]
        exact (ConcreteCategory.congr_hom (α.naturality _) _)
      · show α.app _ (SegalSheafSanity.alternating.1.2 d 0) = _
        rw [show SegalSheafSanity.alternating.1.2 d 0 = SegalSheafSanity.alternating.1.2 d 1
          from rfl, (SegalSheafSanity.alternating.2 d).2]
        exact (ConcreteCategory.congr_hom (α.naturality _) _)⟩
  obtain ⟨z, hz⟩ := (D.property.2 univalenceDiagramOne isUnivalenceDiagram_one).1.2
    (ZerothHomotopy.mk (X := TopCat.toDeltaGenerated.obj
      (TopCat.of (UnivalenceLimit D.obj univalenceDiagramOne))) q)
  obtain ⟨z, rfl⟩ := levelComponent_surjective (F := D.obj) (T := op (simplex 0)) z
  have key : ∀ d : Bool, levelComponent (α.app (op (simplex 0)) (fun _ => d)) =
      levelComponent (F := D.obj) (T := op (simplex 0)) z := fun d => by
    let pr : TopCat.of (UnivalenceLimit D.obj univalenceDiagramOne) ⟶ D.obj.obj (op (simplex 0)) :=
      TopCat.ofHom ⟨fun w => w.1.1 (some d),
        (continuous_apply (some d)).comp (continuous_fst.comp continuous_subtype_val)⟩
    have h := congrArg (DeltaGeneratedQuillen.pi0Map (TopCat.toDeltaGenerated.map pr).hom.hom) hz
    refine h.symm.trans (congrArg levelComponent ?_)
    show D.obj.map (univalenceDiagramOne.map (WithTerminal.homFrom (.right (some d)))).op z = z
    rw [show univalenceDiagramOne.map (WithTerminal.homFrom (.right (some d))) = 𝟙 (simplex 0)
      from hom_ext_of_vertexMap fun x => Subsingleton.elim (α := Fin 1) _ _]
    exact ConcreteCategory.congr_hom (D.obj.map_id (op (simplex 0))) z
  exact (key b).trans (key b').symm

/-- A completion of the nerve of two isomorphic objects puts them in one path component of its
objects, so its unit is not a levelwise weak homotopy equivalence. -/
theorem components_completion_twoObjects (c : UnivalentCompletion twoObjects) :
    levelComponent (c.unit.app (op (simplex 0)) (fun _ => false)) =
        levelComponent (c.unit.app (op (simplex 0)) (fun _ => true)) ∧
      ¬ levelwiseWeakEquivalences 1 c.unit := by
  have h := levelComponent_eq_of_univalent c.target c.unit false true
  refine ⟨h, fun hw => ?_⟩
  have : DiscreteTopology (twoObjects.obj.obj (op (simplex 0))) :=
    inferInstanceAs (DiscreteTopology ((colourNerve Bool).obj (op (simplex 0))))
  have := eq_of_levelComponent_eq ((hw (op (simplex 0))).1.1 h)
  exact Bool.false_ne_true (congrFun this 0)

/-! ### The base point -/

/-- The pointed completion is univalent. -/
theorem pointed_univalent {C : ObjectProperty.FullSubcategory (IsSegalSheaf.{u} (n := n))}
    (c : UnivalentCompletion C) (x : objects C.obj) : IsUnivalentSegalSheaf (c.pointed x).1 :=
  c.target.property

/-- The unit is a map of pointed presheaves from `(C, x)` to the pointed completion. -/
theorem exists_pointedHom {C : ObjectProperty.FullSubcategory (IsSegalSheaf.{u} (n := n))}
    (c : UnivalentCompletion C) (x : objects C.obj) :
    ∃ f : Quiver.Hom (V := PointedPresheaf.{u} n) ⟨C.obj, x⟩ (c.pointed x), f.1 = c.unit :=
  ⟨⟨c.unit, rfl⟩, rfl⟩

/-- In the completion of the point by the line the base point is the origin and the objects are
the whole line, not one point. -/
theorem pointed_lineCompletion (n : ℕ) :
    HEq ((lineCompletion n).pointed PUnit.unit).2 (0 : Fin 1 → ℝ) ∧
      ¬ Subsingleton (objects ((lineCompletion n).pointed PUnit.unit).1) :=
  ⟨HEq.rfl, fun h => zero_ne_one (congrFun (@Subsingleton.elim (Fin 1 → ℝ) h 0 1) 0)⟩

/-- Some completion of the point has, as pointed presheaf, a space of objects that is not one
point: the pointed completion is carried by the completion and not by the presheaf completed. -/
theorem exists_pointed_not_subsingleton (n : ℕ) :
    ∃ (h : IsUnivalentSegalSheaf ((Functor.const (Theta n)ᵒᵖ).obj (TopCat.of PUnit.{1})))
      (c : UnivalentCompletion ⟨_, h.1⟩),
      ¬ Subsingleton (objects (c.pointed PUnit.unit).1) :=
  ⟨(constSheaf n (TopCat.of PUnit)).property, lineCompletion n, (pointed_lineCompletion n).2⟩

/-- The two base points of a completion of the nerve of two isomorphic objects lie in one path
component. -/
theorem pointed_twoObjects (c : UnivalentCompletion twoObjects) :
    levelComponent (n := 1) (T := op (cell 1 0 (Nat.zero_le 1))) (F := c.target.obj)
        (c.pointed (fun _ => false)).2 =
      levelComponent (c.pointed (fun _ => true)).2 :=
  levelComponent_eq_of_univalent c.target c.unit false true

end CategoryTheory.Theta.FramedTangleSanity
