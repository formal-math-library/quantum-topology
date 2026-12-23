import Canon.Lemmas.ComplementaryLemmas.ExcisiveFunctors.FinitePushouts
import Canon.Lemmas.ComplementaryLemmas.ExcisiveFunctors.NerveCones
import Canon.Lemmas.InfinityCat.PointwiseFinal
import Canon.Lemmas.InfinityCat.SpacesComponents
import Canon.Lemmas.SSet.SpacesNerve.TwoPoints
import Canon.Lemmas.SSet.SpacesNerve.VertexEdges
import Canon.Lemmas.SSet.SpacesNerve.Vertices

/-!
# A functor of pointed finite spaces that is not excisive

The components of a pointed finite space do not form an excisive functor: the suspension of two
points is a pushout square of pointed finite spaces, and its image is not a pullback square, since
two components do not embed in the product of two sets with one element.

## Main definition and results

* `ComplementaryLemmas.pointedComponents`: the set of components of a pointed finite space.
* `ComplementaryLemmas.not_isNExcisive_pointedComponents`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat

noncomputable section

namespace ComplementaryLemmas

/-- The set of components of the underlying space of a pointed finite space. -/
def pointedComponents :
    (pointedFiniteSpaces.{u} : SSet.{u + 1}) ⟶ (nerve (Type u) : SSet.{u + 1}) :=
  pointedFiniteSpaces.ι ≫ evalAt _ (stdSimplex.obj₀Equiv.symm 1) ≫ SpacesNerve.iso.inv ≫
    componentsMap

/-- The value of the components functor at a space is its set of components. -/
theorem nerveEquiv_components (x : (spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    (nerveEquiv ((SpacesNerve.iso.inv ≫ componentsMap).app _ x) : Type u) =
      π₀ (NerveComponents.value x) := by
  obtain ⟨y, rfl⟩ : ∃ y, SpacesNerve.iso.hom.app _ y = x := ⟨SpacesNerve.iso.inv.app _ x,
    ConcreteCategory.congr_hom (NatTrans.congr_app SpacesNerve.iso.inv_hom_id _) x⟩
  exact congrArg (fun z ↦ (nerveEquiv (componentsMap.app (op ⦋0⦌) z) : Type u))
    (ConcreteCategory.congr_hom (NatTrans.congr_app SpacesNerve.iso.hom_inv_id _) y)

/-- The two-point space, pointed at the first point. -/
def pointedTwoPoints : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  ⟨diagramVertex (SpacesExamples.pointArrow (T := ULift.{u} (Fin 2)) ⟨0⟩), by
    refine (SpacesExamples.mem_fullSubcomplex_zero _ _).2 ⟨?_, ?_⟩
    · exact (congrArg (IsHomTerminal _) (SpacesExamples.diagramVertex_arrow_zero _)).mpr
        SpacesNerve.isHomTerminal_point
    · obtain ⟨c, hc, h⟩ := SpacesTwoPoints.exists_isColimitCocone_twoPoints.{u}
      have := SpacesTwoPoints.finite_shape.{u}
      refine (congrArg IsFiniteSpace ((SpacesExamples.diagramVertex_arrow_one _).trans
        hc.symm)).mpr (IsFiniteSpace.colimit _ c (fun k ↦ ?_) h)
      exact (congrArg IsFiniteSpace (SSet.const_app_vertex _ k)).mpr
        (.final _ SpacesNerve.isHomTerminal_point)⟩

/-- The point, as a pointed finite space. -/
def pointedPoint : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  ⟨diagramVertex (SSet.const SpacesNerve.point), by
    refine (SpacesExamples.mem_fullSubcomplex_zero _ _).2 ?_
    rw [homOfVertex_diagramVertex_eq]
    exact ⟨(congrArg (IsHomTerminal _) (SSet.const_app_vertex _ _)).mpr
      SpacesNerve.isHomTerminal_point, (congrArg IsFiniteSpace (SSet.const_app_vertex _ _)).mpr
        (.final _ SpacesNerve.isHomTerminal_point)⟩⟩

/-- Both values of the pointed point are the point. -/
theorem homOfVertex_pointedPoint (a : (Δ[1] : SSet.{u + 1}) _⦋0⦌) :
    (homOfVertex pointedPoint.{u}.1).app (op ⦋0⦌) a = SpacesNerve.point := by
  rw [pointedPoint, homOfVertex_diagramVertex_eq]
  exact SSet.const_app_vertex _ _

/-- The pointed point is a final object of pointed finite spaces. -/
theorem isStronglyFinal_pointedPoint : IsStronglyFinal pointedPoint.{u} := by
  have : Quasicategory (spaces.{u} : SSet.{u + 1}) := quasicategory_of_iso SpacesNerve.iso
  exact isStronglyFinal_fullSubcomplex_of_app {f | IsHomTerminal _
    ((homOfVertex f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ∧
      IsFiniteSpace ((homOfVertex f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))}
    pointedPoint fun a ↦ (congrArg IsStronglyFinal (homOfVertex_pointedPoint a)).mpr
      ((isStronglyFinal_iff_isHomTerminal _).2 SpacesNerve.isHomTerminal_point)

/-- The value of the components functor at a pointed finite space is the set of components of its
underlying space. -/
theorem nerveEquiv_pointedComponents {x : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {v : (spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (h : (homOfVertex x.1).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = v) :
    (nerveEquiv (pointedComponents.app (op ⦋0⦌) x) : Type u) = π₀ (NerveComponents.value v) :=
  (nerveEquiv_components _).trans (congrArg (fun v ↦ π₀ (NerveComponents.value v))
    ((evalAt_app_eq_homOfVertex_app _ _).trans h))

/-- The pointed point has at most one component. -/
theorem subsingleton_pointedComponents_pointedPoint :
    Subsingleton (nerveEquiv (pointedComponents.{u}.app (op ⦋0⦌) pointedPoint) : Type u) :=
  (congrArg Subsingleton (nerveEquiv_pointedComponents (homOfVertex_pointedPoint _))).mpr
    (NerveComponents.subsingleton_π₀_of_isHomTerminal _ SpacesNerve.isHomTerminal_point)

/-- The underlying space of the pointed two-point space is discrete with two points. -/
theorem homOfVertex_pointedTwoPoints :
    (homOfVertex pointedTwoPoints.{u}.1).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      SpacesExamples.discrete (ULift.{u} (Fin 2)) :=
  SpacesExamples.diagramVertex_arrow_one _

/-- The pointed two-point space has two components. -/
theorem not_subsingleton_pointedComponents_pointedTwoPoints :
    ¬ Subsingleton (nerveEquiv (pointedComponents.{u}.app (op ⦋0⦌) pointedTwoPoints) : Type u) := by
  intro h
  have h' := (congrArg Subsingleton
    (nerveEquiv_pointedComponents homOfVertex_pointedTwoPoints.{u})).mp h
  have e := congrArg (π₀.lift (X := (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u} (Fin 2)))
    (fun t ↦ (t : ULift.{u} (Fin 2))) fun a b ε ↦ ε.src_eq.symm.trans ε.tgt_eq)
      (h'.elim (π₀.mk (⟨0⟩ : ULift.{u} (Fin 2))) (π₀.mk (⟨1⟩ : ULift.{u} (Fin 2))))
  exact absurd (congrArg ULift.down e) Fin.zero_ne_one

/-- **The components of a pointed finite space do not form an excisive functor.** -/
theorem not_isNExcisive_pointedComponents : ¬ IsNExcisive 1 pointedComponents.{u} := by
  intro H
  have : Quasicategory (spaces.{u} : SSet.{u + 1}) := quasicategory_of_iso SpacesNerve.iso
  have : Quasicategory (pointedFiniteSpaces.{u} : SSet.{u + 1}) := fullSubcomplex_isQuasicategory _
  obtain ⟨e⟩ := isStronglyFinal_pointedPoint.nonempty_edge pointedTwoPoints.{u}
  obtain ⟨q, hq, h₂, h₀, h₁⟩ :=
    exists_isStronglyCocartesianCube hasColimitsOfShape_pointedFiniteSpaces e e
  have hs (z) (hz : z = pointedPoint) : Subsingleton (PUnit.{u + 1} ⟶
      (nerveEquiv (pointedComponents.app (op ⦋0⦌) z) : Type u)) := by
    subst hz
    have := subsingleton_pointedComponents_pointedPoint.{u}
    exact ⟨fun f g ↦ by ext; exact Subsingleton.elim _ _⟩
  have h := subsingleton_of_isCartesianCube.{u, u + 1} (H q hq) (b := PUnit.{u + 1})
    (hs _ h₀) (hs _ h₁)
  have h' (z) (hz : z = pointedTwoPoints) (h : Subsingleton (PUnit.{u + 1} ⟶
      (nerveEquiv (pointedComponents.app (op ⦋0⦌) z) : Type u))) : False := by
    subst hz
    refine not_subsingleton_pointedComponents_pointedTwoPoints ⟨fun s t ↦ ?_⟩
    exact congrArg (fun f : PUnit.{u + 1} ⟶ (nerveEquiv
      (pointedComponents.app (op ⦋0⦌) pointedTwoPoints) : Type u) ↦ f PUnit.unit)
        (h.elim (↾fun _ ↦ s) (↾fun _ ↦ t))
  exact h' _ h₂ h

end ComplementaryLemmas
