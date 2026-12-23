import Canon.Lemmas.ComplementaryLemmas.Quasicategory.StrictGroup
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.Quasicategory.CurryEvaluation
import Canon.Lemmas.SSet.NerveOppositeCategory
import Canon.Lemmas.SSet.NerveRightKanExtension

/-!
# Families of strict commutative groups

A contravariant functor `G` from a category to the strict commutative groups of Kan complexes gives
a functor of ∞-categories, from the opposite of the nerve of the category to the commutative group
objects of spaces. This file computes its values and its transition maps.

## Main definitions and results

* `ComplementaryLemmas.StrictFamilies.family`: the functor of ∞-categories.
* `ComplementaryLemmas.StrictFamilies.segalDiagram_family`: its values.
* `ComplementaryLemmas.StrictFamilies.family_comp_app_one`: its transition maps.
* `ComplementaryLemmas.StrictFamilies.comp_strictUnderlying`: transition maps of underlying spaces.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite

noncomputable section

namespace ComplementaryLemmas.StrictFamilies

section Covariant

variable {E : Type w} [Category.{w} E] (G : E ⥤ FinBasedSet.Skel ⥤ kanComplexNerve.KanCat.{w})

/-- A functor of two variables to Kan complexes, as a map of nerves. -/
def values : nerve (AsSmall.{w + 1} FinBasedSet.Skel) ⊗ uliftFunctor.{w + 1}.obj (nerve E) ⟶
    nerve kanComplexNerve.KanCat.{w} where
  app _ := ↾fun (p : (nerve (AsSmall.{w + 1} FinBasedSet.Skel)).obj _ × ULift ((nerve E).obj _)) =>
    (Functor.prod' p.2.down (p.1 ⋙ AsSmall.down) ⋙ Functor.uncurry.obj G : ComposableArrows _ _)
  naturality _ _ _ := rfl

/-- The functor on finite based sets at an object. -/
theorem lift_const_values (x : (nerve E) _⦋0⦌) :
    lift (𝟙 _) (SSet.const (ULift.up x)) ≫ values G = segalNerve (G.obj (nerveEquiv x)) := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  ext n σ
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j f => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  change (G.map (𝟙 x)).app _ ≫ (G.obj x).map _ = _
  exact (congrArg (fun k : G.obj x ⟶ G.obj x => k.app _ ≫ (G.obj x).map _) (G.map_id x)).trans
    (Category.id_comp _)

/-- The map of Kan complexes at a morphism. -/
theorem const_lift_values {x y : E} (f : x ⟶ y) (n : FinBasedSet.Skel) :
    (lift (SSet.const (nerveEquiv.symm (AsSmall.up.obj n))) (𝟙 _) ≫ values G).app (op ⦋1⦌)
      (ULift.up (ComposableArrows.mk₁ f)) = ComposableArrows.mk₁ ((G.map f).app n) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (congrArg (fun k => _ ≫ k) ((G.obj y).map_id n)).trans (Category.comp_id _)

/-- The family of functors to spaces. -/
def toFunctors : uliftFunctor.{w + 1}.obj (nerve E) ⟶
    (ihom (nerve (AsSmall.{w + 1} FinBasedSet.Skel))).obj kanComplexNerve.{w} :=
  curry (values G ≫ CoherentNerve.ofNerve _)

/-- The functor to spaces at an object. -/
theorem homOfVertex_toFunctors (x : (nerve E) _⦋0⦌) :
    homOfVertex ((toFunctors G).app _ (ULift.up x)) =
      segalNerve (G.obj (nerveEquiv x)) ≫ CoherentNerve.ofNerve _ :=
  (homOfVertex_curry_app _ _).trans ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (lift_const_values G x)))

/-- The map of spaces at a morphism. -/
theorem toFunctors_comp_app_one {x y : E} (f : x ⟶ y) (n : FinBasedSet.Skel) :
    (toFunctors G ≫ evalAt _ (nerveEquiv.symm (AsSmall.up.obj n))).app (op ⦋1⦌)
      (ULift.up (ComposableArrows.mk₁ f)) = (spaceEdge ((G.map f).app n)).edge := by
  refine (ConcreteCategory.congr_hom (congr_app (curry_comp_evalAt _ _) (op ⦋1⦌)) _).trans ?_
  exact congrArg ((CoherentNerve.ofNerve _).app (op ⦋1⦌)) (const_lift_values G f n)

end Covariant

variable {D : Type w} [Category.{w} D] {G : Dᵒᵖ ⥤ FinBasedSet.Skel ⥤ kanComplexNerve.KanCat.{w}}
  (hG : ∀ X, IsSegalCommGroup (segalNerve (G.obj X) ≫ CoherentNerve.ofNerve _))

/-- **A family of strict commutative groups**, as a family of commutative group objects of
spaces. -/
def family : uliftFunctor.{w + 1}.obj (nerve D).op ⟶
    (commGroupObjects kanComplexNerve.{w} : SSet.{w + 1}) :=
  uliftFunctor.map (nerveOppositeIso D).inv ≫ Subcomplex.lift (toFunctors G) (
    InfinityCat.range_le_fullSubcomplex (P := {F | IsSegalCommGroup (homOfVertex F)}) _ fun x =>
      (congrArg IsSegalCommGroup (homOfVertex_toFunctors G x.down)).mpr (hG _))

/-- The Segal diagram of a member of a family of strict commutative groups. -/
theorem segalDiagram_family (x : (nerve D) _⦋0⦌) :
    segalDiagram (homOfVertex ((family hG).app _ (ULift.up (opObjEquiv.symm x))).1) =
      G.obj (op (nerveEquiv x)) ⋙ homotopyType :=
  (congrArg segalDiagram (homOfVertex_toFunctors G _)).trans
    (segalDiagram_segalNerve_comp.{w, w + 1} _ _)

/-- The transition maps of a family of strict commutative groups. -/
theorem family_comp_app_one {x y : (nerve D) _⦋0⦌} (f : Edge x y) (n : FinBasedSet.Skel) :
    (family hG ≫ (commGroupObjects _).ι ≫ evalAt _ (nerveEquiv.symm (AsSmall.up.obj n))).app
      (op ⦋1⦌) (ULift.up (opObjEquiv.symm f.edge)) =
        (spaceEdge ((G.map (nerve.homEquiv f).op).app n)).edge := by
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ := nerve.homEquiv.symm.surjective f
  refine Eq.trans ?_ ((toFunctors_comp_app_one G f.op n).trans ?_)
  · exact congrArg (fun e => (toFunctors G ≫ evalAt _ (nerveEquiv.symm (AsSmall.up.obj n))).app
      (op ⦋1⦌) (ULift.up e)) (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
  · exact congrArg (fun k => (spaceEdge ((G.map (Quiver.Hom.op k)).app n)).edge)
      (Equiv.apply_symm_apply nerve.homEquiv f).symm

/-- Maps between the underlying spaces of two strict commutative groups. -/
theorem comp_strictUnderlying {M M' : FinBasedSet.Skel ⥤ hoFunctor.obj kanComplexNerve.{w}}
    {H H' : FinBasedSet.Skel ⥤ kanComplexNerve.KanCat.{w}} (h : M = H ⋙ homotopyType)
    (h' : M' = H' ⋙ homotopyType)
    {g : M.obj (show FinBasedSet.Skel from (1 : ℕ)) ⟶ M'.obj (show FinBasedSet.Skel from (1 : ℕ))}
    {φ : H.obj (show FinBasedSet.Skel from (1 : ℕ)) ⟶ H'.obj (show FinBasedSet.Skel from (1 : ℕ))}
    (hg : Arrow.mk g = Arrow.mk (homotopyType.map φ)) {L L' : kanComplexNerve.KanCat.{w}}
    (e : H.obj (show FinBasedSet.Skel from (1 : ℕ)) ≅ L)
    (e' : H'.obj (show FinBasedSet.Skel from (1 : ℕ)) ≅ L') {p : L ⟶ L'}
    (hp : e.hom ≫ p = φ ≫ e'.hom) :
    g ≫ (strictUnderlying (eqToIso h') e').hom =
      (strictUnderlying (eqToIso h) e).hom ≫ homotopyType.map p := by
  subst h h'
  obtain rfl : g = homotopyType.map φ := Arrow.mk_injective _ _ hg
  change homotopyType.map φ ≫ 𝟙 _ ≫ homotopyType.map e'.hom =
    (𝟙 _ ≫ homotopyType.map e.hom) ≫ homotopyType.map p
  rw [Category.id_comp, Category.id_comp, ← Functor.map_comp, ← Functor.map_comp, hp]

end ComplementaryLemmas.StrictFamilies
