import Canon.Lemmas.FurtherTheory.RelativeMapping.Gluing
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.SegalSpaceIso
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveValue
import Canon.Lemmas.InfinityCat.PathFibreProduct.MapTerms
import Canon.Lemmas.InfinityCat.PathFibreProduct.RigidifiedFibreMap
import Canon.Lemmas.InfinityCat.RelativeNerveKanFibration
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ComponentsFunctor
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.FibrewiseInverse
import Canon.Lemmas.FurtherNotions.AffineLine.DeformationsLift

/-!
# Relative nerves of diagrams of Kan complexes

A diagram of Kan complexes on a category has a relative nerve, a left fibration over the nerve of
the category whose fibres are the values.  Transformations give maps over the nerve, and squares
of diagrams that are homotopy pullbacks at every object give fibre products by paths.

## Main definitions and results

* `MainEquivalence.diagramNerve F`: the relative nerve, over the nerve of the category.
* `MainEquivalence.diagramNerveMap α`: the map of a transformation.
* `MainEquivalence.isWeakEquivalence_lift_diagramNerve`: homotopy pullbacks.
* `MainEquivalence.exists_diagramNerve_loops`: the strict fibre at a point of a fibration from a
  contractible diagram gives the loops at this point.
-/

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  LanglandsSpectral
open InfinityCat hiding objectVertex
open InfinityCat.Monadicity (valueIncl nerveMapNat)
open InfinityCat.RelativeLocalization (nerveDownIso)
open Export (relativeNerve)
open scoped SSet.modelCategoryQuillen

noncomputable section

namespace MainEquivalence

variable {A : Type (u + 1)} [Category.{u} A] {F G H : ULiftHom.{u + 1} A ⥤ SSet.{u + 1}}

/-- The relative nerve of a diagram, over the nerve of its category. -/
abbrev diagramNerve (F : ULiftHom.{u + 1} A ⥤ SSet.{u + 1}) : Over (nerve A : SSet.{u + 1}) :=
  Over.mk (relativeNerve.proj F ≫ (nerveDownIso A).hom)

/-- The map of relative nerves of a transformation. -/
def diagramNerveMap (α : F ⟶ G) : diagramNerve F ⟶ diagramNerve G :=
  Over.homMk (nerveMapNat α) rfl

/-- Transformations compose. -/
theorem diagramNerveMap_comp (α : F ⟶ G) (β : G ⟶ H) :
    diagramNerveMap (α ≫ β) = diagramNerveMap α ≫ diagramNerveMap β := by
  refine Over.OverMorphism.ext (SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun s => ?_)
  rfl

/-- A diagram of Kan complexes gives a left fibration. -/
theorem leftFibrations_diagramNerve (hF : ∀ i, KanComplex (F.obj i)) :
    leftFibrations (diagramNerve F).hom :=
  MorphismProperty.RespectsIso.postcomp (P := SSet.leftHornInclusions.rlp) _ _
    (Monadicity.leftFibrations_proj _ hF)

/-- A value is the fibre over its object. -/
def diagramValueIso (F : ULiftHom.{u + 1} A ⥤ SSet.{u + 1}) (a : A) :
    F.obj (ULiftHom.up.obj a) ≅
      pullback (diagramNerve F).hom (SSet.const (X := Δ[0]) (objectVertex a)) :=
  (FurtherNotions.isPullback_valueIncl F a).isoPullback

/-- On fibres the map of a transformation is its component. -/
theorem diagramValueIso_naturality (α : F ⟶ G) (a : A) :
    α.app (ULiftHom.up.obj a) ≫ (diagramValueIso G a).hom =
      (diagramValueIso F a).hom ≫ overFibreMap (diagramNerveMap α) (objectVertex a) := by
  refine pullback.hom_ext ?_ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, Category.assoc, pathFibreProduct.overFibreMap_comp_fst, diagramValueIso,
    diagramValueIso]
  refine (congrArg (α.app _ ≫ ·) (FurtherNotions.isPullback_valueIncl G a).isoPullback_hom_fst).trans ?_
  refine (Monadicity.valueIncl_nerveMapNat α (ULiftHom.up.obj a)).symm.trans ?_
  exact (congrArg (· ≫ nerveMapNat α)
    (FurtherNotions.isPullback_valueIncl F a).isoPullback_hom_fst).symm.trans (Category.assoc _ _ _)

/-- The map of a transformation is a weak equivalence on a fibre when its component is. -/
theorem isWeakEquivalence_diagramNerveMap (α : F ⟶ G) (a : A)
    (h : HigherCat.IsWeakEquivalence (α.app (ULiftHom.up.obj a))) :
    HigherCat.IsWeakEquivalence (overFibreMap (diagramNerveMap α) (objectVertex a)) := by
  refine HigherCat.IsWeakEquivalence.of_comp_left
    (HigherCat.isWeakEquivalence_of_isIso (diagramValueIso F a).hom) ?_
  rw [← diagramValueIso_naturality]
  exact h.comp (HigherCat.isWeakEquivalence_of_isIso _)

/-- Every vertex of a nerve is an object. -/
theorem exists_objectVertex (b : (nerve A : SSet.{u + 1}) _⦋0⦌) : ∃ a, objectVertex a = b :=
  ⟨nerveEquiv b, nerveEquiv.symm_apply_apply b⟩

section

variable {P Q U F : ULiftHom.{u + 1} A ⥤ SSet.{u + 1}} (hQ : ∀ i, KanComplex (Q.obj i))
  (hU : ∀ i, KanComplex (U.obj i)) (hF : ∀ i, KanComplex (F.obj i)) (p : P ⟶ Q) (q : P ⟶ U)
  (f : Q ⟶ F) (g : U ⟶ F) (w : p ≫ f = q ≫ g)

include w in
/-- The square of relative nerves of a square of diagrams. -/
theorem diagramNerveMap_square :
    diagramNerveMap p ≫ diagramNerveMap f = diagramNerveMap q ≫ diagramNerveMap g := by
  rw [← diagramNerveMap_comp, ← diagramNerveMap_comp, w]

include hQ hU hF in
/-- **Homotopy pullbacks of diagrams** give fibre products by paths of relative nerves. -/
theorem isWeakEquivalence_lift_diagramNerve
    (h : ∀ i, HigherCat.IsHomotopyPullback (p.app i) (q.app i) (f.app i) (g.app i))
    (b : (nerve A : SSet.{u + 1}) _⦋0⦌) :
    HigherCat.IsWeakEquivalence (overFibreMap (pathFibreProduct.lift (diagramNerveMap p)
      (diagramNerveMap q) (diagramNerveMap_square p q f g w)) b) := by
  obtain ⟨a, rfl⟩ := exists_objectVertex b
  refine (pathFibreProduct.isWeakEquivalence_fibre_lift_iff _ _ (leftFibrations_diagramNerve hQ)
    (leftFibrations_diagramNerve hU) (leftFibrations_diagramNerve hF) _ _ _ _).2 ?_
  exact (h (ULiftHom.up.obj a)).of_isIso (diagramValueIso P a).hom (diagramValueIso Q a).hom
    (diagramValueIso U a).hom (diagramValueIso F a).hom
    (diagramValueIso_naturality p a) (diagramValueIso_naturality q a)
    (diagramValueIso_naturality f a) (diagramValueIso_naturality g a)

end

variable (A) in
/-- The diagram of points. -/
abbrev pointDiagram : ULiftHom.{u + 1} A ⥤ SSet.{u + 1} := (Functor.const _).obj Δ[0]

/-- The map to the diagram of points. -/
def toPointDiagram (P : ULiftHom.{u + 1} A ⥤ SSet.{u + 1}) : P ⟶ pointDiagram A where
  app i := stdSimplex.isTerminalObj₀.from (P.obj i)
  naturality _ _ _ := stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **Loops of a diagram.** If `P` is the strict fibre of a fibration from a contractible diagram
`Q` to `F` at a point, the relative nerve of `P` is that of the loops at this point. -/
theorem exists_diagramNerve_loops {P Q F : ULiftHom.{u + 1} A ⥤ SSet.{u + 1}}
    (hQ : ∀ i, KanComplex (Q.obj i)) (hF : ∀ i, KanComplex (F.obj i)) (p : P ⟶ Q) (f : Q ⟶ F)
    (z : pointDiagram A ⟶ Q) (x : pointDiagram A ⟶ F) (hx : z ≫ f = x)
    (hsq : ∀ i, IsPullback (p.app i) ((toPointDiagram P).app i) (f.app i) (x.app i))
    (hf : ∀ i, HomotopicalAlgebra.Fibration (f.app i))
    (hz : ∀ i, HigherCat.IsWeakEquivalence (z.app i)) :
    ∃ e : diagramNerve P ⟶ pathFibreProduct (diagramNerveMap x) (diagramNerveMap x),
      ∀ b, HigherCat.IsWeakEquivalence (overFibreMap e b) := by
  have hU : ∀ i, KanComplex ((pointDiagram A).obj i) := fun _ =>
    HigherCat.kanComplex_stdSimplex_zero.{u + 1}
  have w : p ≫ f = toPointDiagram P ≫ x := by
    ext i : 2
    exact (hsq i).w
  have hl := isWeakEquivalence_lift_diagramNerve hQ hU hF p (toPointDiagram P) f x w fun i => by
    have := hQ i
    have := hU i
    have := hF i
    have := hf i
    exact .of_isWeakEquivalence_lift (hsq i).w
      (HigherCat.isWeakEquivalence_hoPullback_lift_of_fibration_fst (hsq i))
  have h₁ : diagramNerveMap x ≫ 𝟙 _ = diagramNerveMap z ≫ diagramNerveMap f := by
    rw [Category.comp_id, ← diagramNerveMap_comp, hx]
  have h₂ : diagramNerveMap x ≫ 𝟙 _ = 𝟙 _ ≫ diagramNerveMap x := by
    rw [Category.comp_id, Category.id_comp]
  have hid : ∀ (V : Over (nerve A : SSet.{u + 1})) b,
      HigherCat.IsWeakEquivalence (overFibreMap (𝟙 V) b) := fun V b => by
    have : IsIso (𝟙 V : V ⟶ V).left := inferInstanceAs (IsIso (𝟙 V.left))
    exact HigherCat.isWeakEquivalence_of_isIso _
  obtain ⟨g, hg⟩ := exists_fibrewiseInverse
    (pathFibreProduct.leftFibrations_hom _ _ (leftFibrations_diagramNerve hU)
      (leftFibrations_diagramNerve hU) (leftFibrations_diagramNerve hF))
    (pathFibreProduct.leftFibrations_hom _ _ (leftFibrations_diagramNerve hQ)
      (leftFibrations_diagramNerve hU) (leftFibrations_diagramNerve hF))
    (pathFibreProduct.mapTerms (diagramNerveMap z) (𝟙 _) (𝟙 _) h₁ h₂) fun b =>
      FurtherTheory.RelativeMapping.isWeakEquivalence_mapTerms (leftFibrations_diagramNerve hU)
        (leftFibrations_diagramNerve hU) (leftFibrations_diagramNerve hF)
        (leftFibrations_diagramNerve hQ) (leftFibrations_diagramNerve hU)
        (leftFibrations_diagramNerve hF) _ _ _ _ _ b (by
          obtain ⟨a, rfl⟩ := exists_objectVertex b
          exact isWeakEquivalence_diagramNerveMap z a (hz _)) (hid _ b) (hid _ b)
  refine ⟨pathFibreProduct.lift _ _ (diagramNerveMap_square p (toPointDiagram P) f x w) ≫ g,
    fun b => ?_⟩
  rw [pathFibreProduct.overFibreMap_comp_eq]
  exact (hl b).comp (hg b)

end MainEquivalence

end
