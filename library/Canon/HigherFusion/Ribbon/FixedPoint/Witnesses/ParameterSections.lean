import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.Interval
import Canon.HigherFusion.Ribbon.FixedPoint.Witnesses.ParameterDescent

/-!
# Sections over a contractible simplicial set of parameters

Let an element of a diagram `Q` on boxes be an element of `P` with a simplex of a contractible
simplicial set over its parameters.  Then the sections of a diagram on `Q` form a diagram on `P` with
the same values, if the diagram is injectively fibrant and locally constant.

## Main definition

* `Supplements.sectionsOver h`: the sections.

## Main results

* `Supplements.isInjectivelyFibrant_sectionsOver`
* `Supplements.isWeakEquivalence_sectionsOver_counit`
-/

open CategoryTheory Simplicial Opposite CartesianMonoidalCategory HigherCat HigherBord HigherFusion
open Published3 (IsInjectivelyFibrant)

noncomputable section

namespace Supplements

section Descend

variable {C : Type} [SmallCategory C] {P : C ⥤ Type}

/-- Maps of diagrams on elements give maps of their sections. -/
@[simps]
def descendFunctor : (P.Elements ⥤ SSet.{0}) ⥤ C ⥤ SSet.{0} where
  obj := descend
  map {H H'} g :=
    { app c :=
        { app m := ↾fun s => ⟨fun w f => (g.app w).app m (s.1 w f), fun {w w'} u f =>
            (congrArg (fun t => t.app m (s.1 w f)) (g.naturality u)).symm.trans
              (congrArg ((g.app w').app m) (s.2 u f))⟩
          naturality m m' θ := ConcreteCategory.hom_ext _ _ fun s => Subtype.ext <|
            funext fun w => funext fun f => NatTrans.naturality_apply (g.app w) θ _ } }

end Descend

variable {P Q : PictureCellᵒᵖ ⥤ Type} {X : SSet.{0}} {a : Q ⟶ P} {b : Q ⟶ pictureParam.op ⋙ X}
  (h : ∀ J, Function.Bijective fun q : Q.obj J => (a.app J q, b.app J q))

variable (a b) in
/-- An element with its simplex of parameters. -/
def withSimplex : Q.Elements ⥤ (simplicesOver P X).Elements where
  obj x := ⟨(CategoryOfElements.map a).obj x, b.app x.1 x.2⟩
  map f := ⟨(CategoryOfElements.map a).map f,
    (NatTrans.naturality_apply b f.1 _).symm.trans (congrArg (b.app _) f.2)⟩

/-- The pair of an element of `P` and a simplex gives an element of `Q` back. -/
theorem apply_ofBijective_symm {J : PictureCellᵒᵖ} (x : P.obj J × X.obj (pictureParam.op.obj J)) :
    (a.app J ((Equiv.ofBijective _ (h J)).symm x), b.app J ((Equiv.ofBijective _ (h J)).symm x)) =
      x :=
  Equiv.apply_symm_apply (Equiv.ofBijective _ (h J)) x

/-- The element that is given by an element and a simplex. -/
def ofSimplex : (simplicesOver P X).Elements ⥤ Q.Elements where
  obj x := ⟨x.1.1, (Equiv.ofBijective _ (h x.1.1)).symm (x.1.2, x.2)⟩
  map {x y} f := ⟨f.1.1, (h y.1.1).1 <| by
    refine Eq.trans (Prod.ext ?_ ?_) (apply_ofBijective_symm h (y.1.2, y.2)).symm
    · refine (NatTrans.naturality_apply a f.1.1 _).trans (Eq.trans ?_ f.1.2)
      exact congrArg (fun z => P.map f.1.1 z.1) (apply_ofBijective_symm h (x.1.2, x.2))
    · refine (NatTrans.naturality_apply b f.1.1 _).trans (Eq.trans ?_ f.2)
      exact congrArg (fun z => (pictureParam.op ⋙ X).map f.1.1 z.2)
        (apply_ofBijective_symm h (x.1.2, x.2))⟩

/-- An element and a simplex are those of the element that they give. -/
def ofSimplex.unit : 𝟭 _ ⟶ ofSimplex h ⋙ withSimplex a b where
  app x := ⟨⟨𝟙 x.1.1, (P.map_id_apply _ _).trans
      (congrArg Prod.fst (apply_ofBijective_symm h (x.1.2, x.2))).symm⟩,
    (X.map_id_apply _ _).trans (congrArg Prod.snd (apply_ofBijective_symm h (x.1.2, x.2))).symm⟩
  naturality _ _ f := Subtype.ext (Subtype.ext
    ((Category.comp_id f.1.1).trans (Category.id_comp f.1.1).symm))

/-- An element is given by its element of `P` and its simplex. -/
def ofSimplex.counit : withSimplex a b ⋙ ofSimplex h ⟶ 𝟭 _ where
  app x := ⟨𝟙 x.1, (Q.map_id_apply _ _).trans ((Equiv.ofBijective _ (h x.1)).symm_apply_apply x.2)⟩
  naturality _ _ f := Subtype.ext ((Category.comp_id f.1).trans (Category.id_comp f.1).symm)

/-- The sections of diagrams on `Q`, as diagrams on `P`. -/
def sectionsOver : (Q.Elements ⥤ SSet.{0}) ⥤ P.Elements ⥤ SSet.{0} :=
  (Functor.whiskeringLeft _ _ _).obj (ofSimplex h) ⋙ descendFunctor

/-- The values of the sections. -/
def sectionsOver.counit : sectionsOver h ⋙
    (Functor.whiskeringLeft _ _ _).obj (CategoryOfElements.map a) ⟶ 𝟭 _ where
  app F := Functor.whiskerLeft (withSimplex a b) (descend.counit (ofSimplex h ⋙ F)) ≫
    Functor.whiskerRight (ofSimplex.counit h) F
  naturality _ _ g := NatTrans.ext <| funext fun x => SSet.hom_ext fun m =>
    ConcreteCategory.hom_ext _ _ fun s =>
      congrArg (fun t => t.app m (s.1 ((withSimplex a b).obj x) (𝟙 _)))
        (g.naturality ((ofSimplex.counit h).app x)).symm

section Fibrant

variable {F : Q.Elements ⥤ SSet.{0}} (hF : IsInjectivelyFibrant F)

include hF

/-- Diagrams on `Q` stay injectively fibrant as diagrams on elements with a simplex. -/
theorem isInjectivelyFibrant_ofSimplex : IsInjectivelyFibrant (ofSimplex h ⋙ F) :=
  isInjectivelyFibrant_comp_of_unit (ofSimplex.unit h) (ofSimplex.counit h)
    (fun _ => Subtype.ext (Category.comp_id _)) hF

/-- The sections of an injectively fibrant diagram are injectively fibrant. -/
theorem isInjectivelyFibrant_sectionsOver : IsInjectivelyFibrant ((sectionsOver h).obj F) :=
  isInjectivelyFibrant_descend (isInjectivelyFibrant_ofSimplex h hF)

/-- The sections over a contractible simplicial set have the values of the diagram. -/
theorem isWeakEquivalence_sectionsOver_counit (hX : IsWeakEquivalence (toUnit X))
    (hc : IsLocallyConstant F) (x : Q.Elements) :
    IsWeakEquivalence (((sectionsOver.counit h).app F).app x) := by
  have : IsIso ((ofSimplex.counit h).app x) := ⟨⟨𝟙 x.1, (Q.map_id_apply _ _).trans
    ((Equiv.ofBijective _ (h x.1)).symm_apply_apply x.2).symm⟩, Subtype.ext (Category.comp_id _),
      Subtype.ext (Category.comp_id _)⟩
  exact (isWeakEquivalence_counit_simplicesOver hX (isInjectivelyFibrant_ofSimplex h hF)
    (fun e he _ _ _ _ f hf => hc e he ((ofSimplex h).map f) hf) _).comp
      (isWeakEquivalence_of_isIso (F.map ((ofSimplex.counit h).app x)))

end Fibrant

/-- Levelwise weak equivalences of diagrams give those of their sections. -/
theorem isWeakEquivalence_sectionsOver_map (hX : IsWeakEquivalence (toUnit X))
    (ha : ∀ J, Function.Surjective (a.app J)) {F F' : Q.Elements ⥤ SSet.{0}}
    (hF : IsInjectivelyFibrant F) (hF' : IsInjectivelyFibrant F') (hc : IsLocallyConstant F)
    (hc' : IsLocallyConstant F') (g : F ⟶ F') (hg : ∀ x, IsWeakEquivalence (g.app x))
    (x : P.Elements) : IsWeakEquivalence (((sectionsOver h).map g).app x) := by
  obtain ⟨J, x⟩ := x
  obtain ⟨y, rfl⟩ := ha J x
  refine (isWeakEquivalence_sectionsOver_counit h hF' hX hc' ⟨J, y⟩).of_comp_right ?_
  refine (congrArg (fun t => IsWeakEquivalence (t.app (Q.elementsMk J y)))
    ((sectionsOver.counit h).naturality g)).mpr ?_
  exact (isWeakEquivalence_sectionsOver_counit h hF hX hc ⟨J, y⟩).comp (hg _)

/-- The sections of a locally constant diagram form a calculus if the diagram gives one along some
framings of boxes. -/
theorem isCalculusFamily_sectionsOver {a : Q ⟶ solidFramings ⦋0⦌} {b : Q ⟶ pictureParam.op ⋙ X}
    (h : ∀ J, Function.Bijective fun q : Q.obj J => (a.app J q, b.app J q))
    (hX : IsWeakEquivalence (toUnit X)) {F : Q.Elements ⥤ SSet.{0}} (hF : IsInjectivelyFibrant F)
    (hc : IsLocallyConstant F) {s : solidFramings ⦋0⦌ ⟶ Q} (hs : s ≫ a = 𝟙 _)
    (hF' : IsCalculusFamily (CategoryOfElements.map s ⋙ F)) :
    IsCalculusFamily ((sectionsOver h).obj F) := by
  have h₁ := isInjectivelyFibrant_sectionsOver h hF
  have h₂ := hF'.of_isWeakEquivalence' (isInjectivelyFibrant_elements (α := s ≫ a) h₁)
    (Functor.whiskerLeft (CategoryOfElements.map s) ((sectionsOver.counit h).app F))
    fun x => isWeakEquivalence_sectionsOver_counit h hF hX hc _
  rw [hs] at h₂
  exact h₂

end Supplements
