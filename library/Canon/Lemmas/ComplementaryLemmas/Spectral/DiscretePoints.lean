import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.FurtherNotions.AccessibleNerve.UniversalPoint
import Canon.Lemmas.SSet.NerveRightKanExtension

/-!
# Functors of points with values in sets

A functor that assigns to the objects of a category `C` functors from a category `J` to sets is a
functor of points with values in discrete spaces.  An element of one of its sets that represents
it in both variables is a universal point in both variables.

## Main definitions

* `ComplementaryLemmas.Spectral.discretePoints`: the functor of points.

## Main results

* `ComplementaryLemmas.Spectral.exists_universal_point`: universal elements are universal points.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

noncomputable section

namespace ComplementaryLemmas.Spectral

/-- An arrow that is composed of an invertible one and a universal one is universal. -/
theorem isUniversalArrow_of_compStruct {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    {G : D ⟶ C} {c c' : C _⦋0⦌} {d : D _⦋0⦌} {e : Edge c (G.app _ d)} (he : IsUniversalArrow G e)
    {g : Edge c' c} (hg : IsInvertibleEdge g) {e' : Edge c' (G.app _ d)}
    (s : Edge.CompStruct g e e') : IsUniversalArrow G e' := by
  have := (CoreKan.isInvertibleEdge_iff_isIso g).1 hg
  obtain ⟨h, hh⟩ := TwoCells.exists_homMk_eq (E := C)
    (inv (SSet.Truncated.HomotopyCategory.homMk g.toTruncated))
  have hi : IsInvertibleEdge h := (CoreKan.isInvertibleEdge_iff_isIso h).2 (hh ▸ inferInstance)
  have h₁ : IsUniversalArrow (𝟙 C) (d := c') h :=
    (RepresentableExamples.isUniversalArrow_iso (Iso.refl C) c).of_isInvertibleEdge h hi
      (Edge.CompStruct.idComp h)
  have he₂ : IsUniversalArrow (G ≫ 𝟙 C) (d := d) (e.map (𝟙 C)) :=
    he.of_isos (Iso.refl D) (Iso.refl C) (Category.id_comp _) (e.map (𝟙 C)) rfl
  refine h₁.of_comp_of_compStruct (H := G) he₂ ((TwoCells.nonempty_compStruct_iff _ _ _).2 ?_).some
  refine (congrArg (· ≫ _) hh).trans ((IsIso.inv_comp_eq _).2 ?_)
  exact ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨s⟩).symm

variable {C J : Type (u + 1)} [Category.{u} C] [Category.{u} J]

/-- An element of a set, as an edge from the one-point space to the discrete space of the set. -/
theorem exists_pointEdge {V : Type u} (t : V) :
    ∃ (g : Edge SSet.kanComplexNerve.point.{u} (discreteMap.app _ (nerveEquiv.symm PUnit.{u + 1})))
      (e : Edge SSet.kanComplexNerve.point.{u} (discreteMap.app _ (nerveEquiv.symm V))),
      IsInvertibleEdge g ∧
        Nonempty (Edge.CompStruct g ((nerve.edgeMk (↾fun _ : PUnit.{u + 1} ↦ t)).map discreteMap)
          e) := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  obtain ⟨g, hg⟩ := RepresentableTwoPoints.exists_isInvertibleEdge_point.{u}
  obtain ⟨e, he⟩ := TwoCells.exists_homMk_eq (E := infinityCategoryOfSpaces.{u})
    (SSet.Truncated.HomotopyCategory.homMk g.toTruncated ≫
      SSet.Truncated.HomotopyCategory.homMk
        ((nerve.edgeMk (↾fun _ : PUnit.{u + 1} ↦ t)).map discreteMap).toTruncated)
  exact ⟨g, e, hg, (TwoCells.nonempty_compStruct_iff _ _ _).2 he.symm⟩

/-- A representing element of a functor to sets is a universal point of the functor to spaces, as
soon as the edge of the point is composed of the edge of the element and an equivalence. -/
theorem isUniversalArrow_of_edge {E : Type (u + 1)} [Category.{u} E] {T : E ⥤ Type u} {w : E}
    {t : T.obj w} (h : ∀ w' : E, Function.Bijective fun f : w ⟶ w' ↦ T.map f t)
    {g : Edge SSet.kanComplexNerve.point.{u} (discreteMap.app _ (nerveEquiv.symm PUnit.{u + 1}))}
    (hg : IsInvertibleEdge g)
    {e : Edge SSet.kanComplexNerve.point.{u} (discreteMap.app _ (nerveEquiv.symm (T.obj w)))}
    (s : Edge.CompStruct g ((nerve.edgeMk (↾fun _ : PUnit.{u + 1} ↦ t)).map discreteMap) e)
    {G : nerve E ⟶ infinityCategoryOfSpaces.{u}} (hG : G = nerveMap T ≫ discreteMap)
    (x : Edge SSet.kanComplexNerve.point.{u} (G.app _ (nerveEquiv.symm w)))
    (hx : x.edge = e.edge) : IsUniversalArrow G x := by
  have := quasicategory_infinityCategoryOfSpaces.{u}
  subst hG
  have hη : IsUniversalArrow (nerveMap T) (nerveArrow T (↾fun _ : PUnit.{u + 1} ↦ t)) := by
    refine isUniversalArrow_nerveArrow T _ fun w' ↦ ?_
    let c : T.obj w' ≃ (PUnit.{u + 1} ⟶ T.obj w') :=
      { toFun t := ↾fun _ ↦ t
        invFun φ := φ PUnit.unit
        left_inv _ := rfl
        right_inv _ := rfl }
    exact c.bijective.comp (h w')
  refine isUniversalArrow_of_compStruct (LanglandsSpectral.isUniversalArrow_map_fullyFaithful hη
    RepresentableTwoPoints.isFullyFaithful_discreteMap) hg (e' := x) ?_
  exact Edge.CompStruct.mk s.simplex s.d₂ s.d₀ (s.d₁.trans hx.symm)

variable (F : C ⥤ J ⥤ Type u)

/-- The values of chains of functors at chains of objects. -/
def pairValues : nerve J ⊗ nerve C ⟶ nerve (Type u) where
  app d := ↾fun (p : ComposableArrows J d.unop.len × ComposableArrows C d.unop.len) ↦
    p.2.prod' p.1 ⋙ Functor.uncurry.obj F
  naturality _ _ _ := rfl

/-- The functor of points that a functor with values in functors to sets is. -/
def discretePoints : nerve C ⟶ (ihom (nerve J)).obj infinityCategoryOfSpaces.{u} :=
  MonoidalClosed.curry (pairValues F ≫ discreteMap)

/-- The vertex of an object. -/
abbrev objectVertex {E : Type (u + 1)} [Category.{u} E] (a : E) : (nerve E) _⦋0⦌ :=
  nerveEquiv.symm a

/-- The values of the functor of points at one object. -/
theorem discretePoints_comp_evalAt (a : J) :
    discretePoints F ≫ SSet.evalAt infinityCategoryOfSpaces.{u} (objectVertex a) =
      nerveMap (F.flip.obj a) ≫ discreteMap := by
  rw [comp_evalAt, discretePoints, MonoidalClosed.uncurry_curry, ← Category.assoc]
  refine congrArg (· ≫ discreteMap) ?_
  ext n x
  let y : ComposableArrows C n.unop.len := x
  refine CategoryTheory.Functor.hext (fun i ↦ rfl) fun i j f ↦ heq_of_eq ?_
  exact (congrArg ((F.map (y.map f)).app a ≫ ·) ((F.obj (y.obj j)).map_id a)).trans
    (Category.comp_id _)

/-- The functor of points of one object. -/
theorem homOfVertex_discretePoints (c : C) :
    homOfVertex ((discretePoints F).app _ (nerveEquiv.symm c)) =
      nerveMap (F.obj c) ≫ discreteMap := by
  refine (SSet.homOfVertex_curry_app _ _).trans ?_
  rw [← Category.assoc]
  refine congrArg (· ≫ discreteMap) ?_
  ext n x
  let y : ComposableArrows J n.unop.len := x
  refine CategoryTheory.Functor.hext (fun i ↦ rfl) fun i j f ↦ heq_of_eq ?_
  exact (congrArg (fun t ↦ NatTrans.app t (y.obj i) ≫ (F.obj c).map (y.map f)) (F.map_id c)).trans
    (Category.id_comp _)

/-- An element that represents a functor in both variables is a universal point of it in both
variables. -/
theorem exists_universal_point {s : C} {a : J} (ξ : (F.obj s).obj a)
    (h₁ : ∀ c : C, Function.Bijective fun f : s ⟶ c ↦ (F.map f).app a ξ)
    (h₂ : ∀ b : J, Function.Bijective fun f : a ⟶ b ↦ (F.obj s).map f ξ) :
    ∃ (x : Edge SSet.kanComplexNerve.point.{u}
        ((discretePoints F ≫ SSet.evalAt infinityCategoryOfSpaces.{u} (objectVertex a)).app _ (objectVertex s)))
      (y : Edge SSet.kanComplexNerve.point.{u}
        ((homOfVertex ((discretePoints F).app _ (objectVertex s))).app _ (objectVertex a))),
      x.edge = y.edge ∧ IsUniversalArrow (discretePoints F ≫ SSet.evalAt infinityCategoryOfSpaces.{u} (objectVertex a)) x ∧
        IsUniversalArrow (homOfVertex ((discretePoints F).app _ (objectVertex s))) y := by
  obtain ⟨g, e, hg, ⟨t⟩⟩ := exists_pointEdge ξ
  let x : Edge SSet.kanComplexNerve.point.{u}
      ((discretePoints F ≫ SSet.evalAt infinityCategoryOfSpaces.{u} (objectVertex a)).app _ (objectVertex s)) :=
    e.ofEq rfl (by
      rw [discretePoints_comp_evalAt]
      exact congrArg (discreteMap.app _) (nerveMap_app_mk₀ (F.flip.obj a) s).symm)
  let y : Edge SSet.kanComplexNerve.point.{u}
      ((homOfVertex ((discretePoints F).app _ (objectVertex s))).app _ (objectVertex a)) :=
    e.ofEq rfl (by
      rw [homOfVertex_discretePoints]
      exact congrArg (discreteMap.app _) (nerveMap_app_mk₀ (F.obj s) a).symm)
  exact ⟨x, y, rfl,
    isUniversalArrow_of_edge (T := F.flip.obj a) (w := s) h₁ hg t (discretePoints_comp_evalAt F a)
      x rfl,
    isUniversalArrow_of_edge (T := F.obj s) (w := a) h₂ hg t (homOfVertex_discretePoints F s)
      y rfl⟩

end ComplementaryLemmas.Spectral

end
