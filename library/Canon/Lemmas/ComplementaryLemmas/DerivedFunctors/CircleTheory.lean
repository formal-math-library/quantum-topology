import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.Circle
import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.Clopen
import Canon.Lemmas.ComplementaryLemmas.DerivedFunctors.Theory

/-!
# The sheaf theory on the circle site

On the circle site the open subsheaves are unions of components. If only isomorphisms count as
smooth, the derived categories of functors on the categories of points form a sheaf theory.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry.Perfectoid
  AlgebraicGeometry.Perfectoid.PerfdData

universe u v w'

noncomputable section

namespace ComplementaryLemmas.DerivedFunctors

/-- Isomorphisms as the smooth maps. -/
def isoSmoothness (C : Type u) [Category.{v} C] : CohomologicalSmoothness C where
  IsSmooth f := IsIso f
  isSmooth_of_isIso _ _ := inferInstance
  isSmooth_comp _ _ _ _ := inferInstance
  isSmooth_pullback_snd _ _ _ := inferInstance

/-- An open subsheaf on the circle site contains a point if it contains a restriction of it. -/
lemma mem_of_isOpenSubfunctor {F : WalkingCospanᵒᵖ ⥤ Type} {U : Subfunctor F}
    (hU : circleSite.IsOpenSubfunctor U) {T T' : WalkingCospanᵒᵖ} (f : T ⟶ T') {x : F.obj T}
    (h : F.map f x ∈ U.obj T') : x ∈ U.obj T := by
  obtain ⟨V, hV, hV'⟩ := hU T.unop x
  have hT : Nonempty (circleSpace.obj T'.unop) := by
    obtain ⟨_ | _ | _⟩ := T'
    · exact ⟨false⟩
    · exact ⟨PUnit.unit⟩
    · exact ⟨PUnit.unit⟩
  obtain rfl | rfl := (TopologicalSpace.isOpen_top_iff V).1 hV
  · exact ((hV' T'.unop f.unop).1 h ⟨hT.some, rfl⟩).elim
  · have := (hV' T.unop (𝟙 _)).2 (Set.subset_univ _)
    rwa [op_id, F.map_id_apply] at this

/-- The points of an open subsheaf on the circle site form a union of components. -/
lemma essImage_of_isOpenSubfunctor {F : WalkingCospanᵒᵖ ⥤ Type} {U : Subfunctor F}
    (hU : circleSite.IsOpenSubfunctor U)
    {x : (allPoints _).obj (U.toFunctor ⋙ typeToCat)} {y : (allPoints _).obj (F ⋙ typeToCat)}
    (f : y ⟶ (inclusion (allPoints _) U).obj x) : (inclusion (allPoints _) U).essImage y := by
  obtain ⟨T, ⟨⟨y⟩⟩⟩ := y
  obtain ⟨T', ⟨⟨x⟩⟩⟩ := x
  exact essImage_allPoints_ι U (mem_of_isOpenSubfunctor hU (Grothendieck.Hom.base f)
    ((map_pointBase f).symm ▸ x.2))

/-- The sheaf theory on the circle site. -/
def circleTheory (k : Type) [Field k]
    [∀ X : Cat.{0, 0}, HasDerivedCategory.{w'} (X ⥤ ModuleCat.{0} k)] :
    circleSite.SheafTheory (isoSmoothness _) fun X => Sheaves k ((allPoints _).obj X) :=
  theory k circleSite _ (allPoints _)
    (fun U _ =>
      have h₁ := full_allPoints_ι U
      have h₂ := faithful_allPoints_map (Functor.whiskerRight U.ι typeToCat)
      ⟨⟨h₁, h₂⟩, preservesFiniteLimits_lan k _ (essImage_allPoints_ι_of_hom U)⟩)
    fun p O hO hg _ =>
      have := full_allPoints_ι O
      have := faithful_allPoints_map (Functor.whiskerRight O.ι typeToCat)
      have := preservesFiniteLimits_lan k (inclusion (allPoints _) O)
        (essImage_allPoints_ι_of_hom O)
      have := isEquivalence_allPoints_map _ fun T t => (hg.2 T t).2.2
      ⟨componentAdj k (inclusion (allPoints _) O) (essImage_allPoints_ι_of_hom O)
        (essImage_of_isOpenSubfunctor hO) ((allPoints _).map p).toFunctor _ (compIso _ _ p _ rfl)⟩

end ComplementaryLemmas.DerivedFunctors
