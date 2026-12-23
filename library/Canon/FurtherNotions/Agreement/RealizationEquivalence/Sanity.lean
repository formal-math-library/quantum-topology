import Canon.AlgebraicTopology.HomotopyColimit.Basic.Sanity
import Canon.AlgebraicTopology.LoopSpace.Recognition.Sanity
import Canon.Lemmas.FurtherNotions.Agreement.CircleAndPoint
import Canon.Lemmas.FurtherNotions.Agreement.SingularRealization
import Canon.Models.FurtherNotions.RealizationWeakEquivalence
import Canon.FurtherNotions.Agreement.RealizationEquivalence

/-!
# Tests for weak homotopy equivalences of simplicial sets by realization

* `iff_isWeakEquivalence`: they are the weak equivalences `SSet.IsWeakEquivalence`, which are
  tested on homotopy classes of maps into Kan complexes.
* `iff_exists_homotopyInverse`: the realization has an inverse up to homotopy.
* `toSSet_map_iff`: a continuous map is a weak homotopy equivalence exactly when its map of
  singular complexes is one.
* `of_isIso`, `comp`, `of_comp_left`, `of_comp_right`, `unit_app`: isomorphisms, two-out-of-three,
  the map from a simplicial set to the singular complex of its realization.
* Examples: a standard simplex onto a point, the bijections among the maps of discrete simplicial
  sets, a map without an inverse up to simplicial homotopy.
* Non-examples: the circle and the `2`-sphere onto a point, the empty space in a point, a circle
  and a point side by side onto two points.
-/

namespace RealizationEquivalenceSanity

open CategoryTheory Limits Simplicial TypeCat FurtherNotions

universe u

variable {X Y Z : SSet.{u}}

/-! ### Other forms of the definition -/

/-- The weak homotopy equivalences defined by realization are the maps that induce bijections on
homotopy classes of maps into all Kan complexes. -/
theorem iff_isWeakEquivalence (f : X ⟶ Y) : IsRealizationEquivalence f ↔ SSet.IsWeakEquivalence f :=
  (isWeakEquivalence_iff_isWeakHomotopyEquiv_toTop f).symm

/-- A map of simplicial sets is a weak homotopy equivalence exactly when its realization is a
homotopy equivalence. -/
theorem iff_exists_homotopyInverse (f : X ⟶ Y) :
    IsRealizationEquivalence f ↔ ∃ g : C(SSet.toTop.obj Y, SSet.toTop.obj X),
      (g.comp (SSet.toTop.map f).hom).Homotopic (.id _) ∧
        ((SSet.toTop.map f).hom.comp g).Homotopic (.id _) := by
  refine ⟨fun h => ?_, fun ⟨g, h₁, h₂⟩ => Export.isWeakHomotopyEquiv_of_homotopic _ g h₁ h₂⟩
  exact CobordismProgram.Realization.isHomotopyEquiv_toTop_map
    ((SSet.Ulift.isWeakEquivalence_iff_higherCat f).1 ((iff_isWeakEquivalence f).1 h))

/-- A continuous map is a weak homotopy equivalence exactly when its map of singular complexes is
a weak homotopy equivalence of simplicial sets. -/
theorem toSSet_map_iff {S T : TopCat.{0}} (f : S ⟶ T) :
    IsRealizationEquivalence (TopCat.toSSet.map f) ↔ f.hom.IsWeakHomotopyEquiv := by
  refine and_congr (bijective_onPathComponents_singular_iff f) (forall_congr' fun n =>
    ⟨fun h x => ?_, fun h p => (bijective_onHomotopyGroup_singular_iff f n p).2 (h _)⟩)
  rw [← CobordismProgram.Realization.counit_pointOf x]
  exact (bijective_onHomotopyGroup_singular_iff f n _).1 (h _)

/-! ### Closure properties -/

/-- An isomorphism of simplicial sets is a weak homotopy equivalence. -/
theorem of_isIso (f : X ⟶ Y) [IsIso f] : IsRealizationEquivalence f :=
  Homeomorph.isWeakHomotopyEquiv (TopCat.homeoOfIso (asIso (SSet.toTop.map f)))

/-- Weak homotopy equivalences compose. -/
theorem comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsRealizationEquivalence f)
    (hg : IsRealizationEquivalence g) : IsRealizationEquivalence (f ≫ g) := by
  rw [IsRealizationEquivalence, Functor.map_comp]
  exact WeakHomotopyEquivSanity.comp hg hf

/-- If `g` and `f ≫ g` are weak homotopy equivalences, so is `f`. -/
theorem of_comp_right {f : X ⟶ Y} {g : Y ⟶ Z} (hg : IsRealizationEquivalence g)
    (hfg : IsRealizationEquivalence (f ≫ g)) : IsRealizationEquivalence f := by
  rw [IsRealizationEquivalence, Functor.map_comp] at hfg
  exact WeakHomotopyEquivSanity.of_comp_left hg hfg

/-- If `f` and `f ≫ g` are weak homotopy equivalences, so is `g`. -/
theorem of_comp_left {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsRealizationEquivalence f)
    (hfg : IsRealizationEquivalence (f ≫ g)) : IsRealizationEquivalence g := by
  rw [IsRealizationEquivalence, Functor.map_comp] at hfg
  exact DeltaGeneratedQuillen.isPiBijective_of_precomp hf hfg

/-- The map from a simplicial set to the singular complex of its realization is a weak homotopy
equivalence. -/
theorem unit_app (X : SSet.{u}) : IsRealizationEquivalence (sSetTopAdj.unit.app X) :=
  (iff_isWeakEquivalence _).2 ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2
    (CobordismProgram.Realization.isWeakEquivalence_sSetTopAdj_unit X))

/-! ### Examples -/

/-- The map from a standard simplex to a point is a weak homotopy equivalence. -/
theorem stdSimplex_to_point (n : ℕ) :
    IsRealizationEquivalence (SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u})) := by
  have := SSet.contractibleSpace_toTop_stdSimplex.{u} n
  have := SSet.contractibleSpace_toTop_stdSimplex.{u} 0
  exact ContinuousMap.isWeakHomotopyEquiv_of_contractibleSpace _

/-- A map of discrete simplicial sets is a weak homotopy equivalence exactly when it is a
bijection. -/
theorem const_map_iff {S T : Type u} (f : S → T) :
    IsRealizationEquivalence ((SimplicialObject.const (Type u)).map (↾f)) ↔ Function.Bijective f :=
  (iff_isWeakEquivalence _).trans (HomotopyColimitSanity.isWeakEquivalence_const_map_iff f)

/-- A weak homotopy equivalence need not have an inverse up to simplicial homotopy: the inclusion
of the boundary of a triangle into the union of this boundary and a second triangle, glued in along
two of its edges, has no left inverse up to homotopy. -/
theorem exists_not_exists_left_inverse :
    ∃ (A B : SSet.{u}) (f : A ⟶ B), IsRealizationEquivalence f ∧ ¬ ∃ r : B ⟶ A,
      Relation.EqvGen (fun a b : A ⟶ A => Nonempty (SSet.Homotopy a b)) (f ≫ r) (𝟙 A) := by
  obtain ⟨h₁, h₂⟩ := HomotopyColimitSanity.isWeakEquivalence_and_not_exists_left_inverse.{u}
    fun _ _ ha h => ha (Set.eq_univ_iff_forall.2 fun j => Or.inl (h j))
  exact ⟨_, _, _, (iff_isWeakEquivalence _).2 h₁, h₂⟩

/-! ### Non-examples -/

/-- The map from the circle to a point is not a weak homotopy equivalence, although it is bijective
on path components. -/
theorem not_circle_to_point : ¬ IsRealizationEquivalence
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const Circle ()))) := fun h =>
  WeakHomotopyEquivSanity.not_const_circle_unit ((toSSet_map_iff _).1 h)

/-- The map from the `2`-sphere to a point is not a weak homotopy equivalence, although it is
bijective on path components and on fundamental groups. -/
theorem not_sphere_to_point : ¬ IsRealizationEquivalence (TopCat.toSSet.map (TopCat.ofHom
    (ContinuousMap.const (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ()))) := fun h =>
  WeakHomotopyEquivSanity.not_const_sphere_unit ((toSSet_map_iff _).1 h)

/-- The map from the empty space to a point is not a weak homotopy equivalence, although the
condition on homotopy groups holds for it. -/
theorem not_empty_to_point : ¬ IsRealizationEquivalence
    (TopCat.toSSet.map (TopCat.ofHom (ContinuousMap.const Empty ()))) := fun h =>
  WeakHomotopyEquivSanity.not_const_empty ((toSSet_map_iff _).1 h)

/-- The map of a circle and a point, side by side, to two points is not a weak homotopy equivalence,
although it is bijective on path components and on the homotopy groups at the point. -/
theorem not_circle_and_point :
    ¬ IsRealizationEquivalence (TopCat.toSSet.map (TopCat.ofHom circleAndPoint)) := fun h =>
  not_injective_onHomotopyGroup_circleAndPoint (((toSSet_map_iff _).1 h).2 1 _).1

end RealizationEquivalenceSanity
