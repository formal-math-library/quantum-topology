/-
Simple decorated cobordisms coloured by a category.
-/
import Canon.DGGPR.DecoratedCobordism
import Canon.Lemmas.CGP.EmptyCobordism
import Canon.Lemmas.CGP.SphereUnknot
import Canon.Lemmas.CGP.TorusCylinder

/-!
# Simple decorated cobordisms coloured by a category

The decorated surface of an extended surface without marked points, the decorated cobordism of a
bordism without ribbons, the empty decorated cobordism, and the 3-sphere with a round unknot,
also seen beside the empty cobordism.

## Main definitions

* `DGGPR.DecoratedSurface.ofExtended`: an extended surface without marked points.
* `DGGPR.DecoratedCobordism.plain`: a bordism with a weight and no ribbon.
* `DGGPR.DecoratedCobordism.empty`: the empty decorated cobordism of a weight.
* `DGGPR.DecoratedCobordism.roundUnknot`: the 3-sphere with the round unknot.
* `DGGPR.DecoratedCobordism.roundUnknotBeside`: the same beside the empty cobordism.
* `DGGPR.DecoratedCobordism.torusCylinder`: cylinders over the torus between Lagrangian lines.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB CategoryTheory MonoidalCategory RibbonGraphB Set

noncomputable section

universe v u

namespace DGGPR

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {S S' : DecoratedSurface C}

/-- An extended surface as a decorated surface without marked points. -/
def DecoratedSurface.ofExtended (E : ExtendedSurface) : DecoratedSurface C where
  toExtendedSurface := E
  marks := ∅
  finite_marks := Set.finite_empty
  injOn_pt := Set.injOn_empty _

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The identity moves no figure. -/
theorem BordismFigure.map_id_eq {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] (T : BordismFigure C X) : T.map id = T := by
  refine Prod.ext ?_ ?_
  · change (fun z => _) '' T.1 = T.1
    convert Set.image_id T.1 using 2
    simp only [mfderiv_id]
    rfl
  · exact Set.image_id T.2

namespace CobordismGraph

/-- The graph without ribbons of a bordism between surfaces without marked points. -/
def withoutRibbons (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (W : BordismB S.surface S'.surface) : CobordismGraph (S := S) (S' := S') W where
  bottom := Boundary.empty
  top := Boundary.empty
  diagram := Diagram.void rfl rfl
  nhd := ∅
  chart h := (Set.not_nonempty_empty h).elim
  isOpen_nhd := isOpen_empty
  support_subset_nhd := by
    rintro p ⟨hp, -⟩
    rcases hp with hp | hp
    · obtain ⟨_, ⟨ρ, rfl⟩, -⟩ := hp
      exact ρ.elim0
    · obtain ⟨_, ⟨c, rfl⟩, -⟩ := hp
      exact c.elim0
  contMDiffOn_chart h := (Set.not_nonempty_empty h).elim
  injOn_chart h := (Set.not_nonempty_empty h).elim
  preservesAt_chart h := (Set.not_nonempty_empty h).elim
  bottom_end a ha := (Set.notMem_empty a ha).elim
  marks_bottom p hp := by rw [hS] at hp; exact (Set.notMem_empty p hp).elim
  top_end a ha := (Set.notMem_empty a ha).elim
  marks_top p hp := by rw [hS'] at hp; exact (Set.notMem_empty p hp).elim

/-- The graph without ribbons has the empty figure. -/
theorem figure_withoutRibbons (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (W : BordismB S.surface S'.surface) :
    (withoutRibbons (C := C) hS hS' W).figure = (∅, ∅) := by
  rw [CobordismGraph.figure]
  have : IsEmpty (withoutRibbons (C := C) hS hS' W).nhd.Nonempty := ⟨Set.not_nonempty_empty⟩
  rw [iSup_of_empty]
  rfl

/-- The graph without ribbons has no point. -/
theorem support_withoutRibbons (hS : S.marks = ∅) (hS' : S'.marks = ∅)
    (W : BordismB S.surface S'.surface) :
    (withoutRibbons (C := C) hS hS' W).support = ∅ := by
  rw [CobordismGraph.support, hS, hS']
  simp only [Set.image_empty, Set.union_empty, Set.iUnion_eq_empty]
  exact fun h => (Set.not_nonempty_empty h).elim

end CobordismGraph

namespace DecoratedCobordism

/-- A bordism between surfaces without marked points, without ribbons, with the weight `n`. -/
def plain (hS : S.marks = ∅) (hS' : S'.marks = ∅) (W : BordismB S.surface S'.surface) (n : ℤ) :
    DecoratedCobordism S S' :=
  ⟨W, CobordismGraph.withoutRibbons hS hS' W, n⟩

/-- The empty decorated cobordism of weight `n`. -/
def empty (n : ℤ) : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C)
    DecoratedSurface.empty :=
  plain rfl rfl (emptyBordism _ _) n

/-- The empty decorated cobordism has no point. -/
instance isEmpty_carrier_empty (n : ℤ) : IsEmpty (empty (C := C) n).toBordismB.carrier :=
  inferInstanceAs (IsEmpty (emptyBordism _ _).carrier)

/-- The empty decorated cobordism is admissible. -/
theorem isAdmissible_empty (n : ℤ) : (empty (C := C) n).IsAdmissible := fun x => isEmptyElim x

/-- The 3-sphere with the round unknot of colour `Z` and weight `n`. -/
def roundUnknot (Z : C) (d : Bool) (n : ℤ) :
    DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface C) DecoratedSurface.empty where
  toBordismB := BordismB.sphere 2
  graph :=
    { bottom := Boundary.empty
      top := Boundary.empty
      diagram := Diagram.roundAnnulus Z d
      nhd := univ
      chart := fun _ => CGP.SphereUnknot.chart
      isOpen_nhd := isOpen_univ
      support_subset_nhd := subset_univ _
      contMDiffOn_chart := fun _ => CGP.SphereUnknot.contMDiff_chart.contMDiffOn
      injOn_chart := fun _ => CGP.SphereUnknot.injective_chart.injOn
      preservesAt_chart := fun _ p _ => CGP.SphereUnknot.preserves_chart p
      bottom_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_bottom := fun p hp => (Set.notMem_empty p hp).elim
      top_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_top := fun p hp => (Set.notMem_empty p hp).elim }
  weight := n

/-- The colours of the ribbons of the round unknot. -/
theorem colours_roundUnknot (Z : C) (d : Bool) (n : ℤ) :
    (fun z => z.2.2.2) '' (roundUnknot Z d n).graph.figure.1 = {Z} := by
  have hfig : (roundUnknot Z d n).graph.figure =
      Figure.image (𝓡∂ (2 + 1)) CGP.SphereUnknot.chart
        ({z ∈ (Diagram.roundAnnulus Z d).figure.1 | z.1 ∈ openCube},
          (Diagram.roundAnnulus Z d).figure.2) := iSup_pos univ_nonempty
  rw [hfig]
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨z, ⟨⟨ρ, s, -, a, -, b, -, c, rfl⟩, -⟩, rfl⟩, rfl⟩
    rfl
  · intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    refine ⟨_, ⟨_, ⟨⟨(0 : Fin 1), 1 / 2, ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos,
      0, rfl⟩, ?_⟩, rfl⟩, rfl⟩
    exact (Diagram.roundAnnulus Z d).strand_mem_openCube (0 : Fin 1) (1 / 2)
      ⟨by norm_num, by norm_num⟩ fun e _ he => by
        cases e <;> simp [level] at he

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The empty decorated surface united with itself has no marked point. -/
theorem marks_empty_sum_empty :
    ((DecoratedSurface.empty : DecoratedSurface C).sum DecoratedSurface.empty).marks = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro p (⟨q, hq, -⟩ | ⟨q, hq, -⟩) <;> exact hq

/-- The empty decorated cobordism between two empty unions, of weight `n`. -/
def emptyUnion (n : ℤ) :
    DecoratedCobordism ((DecoratedSurface.empty : DecoratedSurface C).sum DecoratedSurface.empty)
      (DecoratedSurface.empty.sum DecoratedSurface.empty) :=
  plain marks_empty_sum_empty marks_empty_sum_empty
    ((empty (C := C) 0).toBordismB.sum (empty (C := C) 0).toBordismB) n

/-- The 3-sphere with the round unknot beside the empty cobordism. -/
def roundUnknotBeside (Z : C) (d : Bool) (n : ℤ) :
    DecoratedCobordism ((DecoratedSurface.empty : DecoratedSurface C).sum DecoratedSurface.empty)
      (DecoratedSurface.empty.sum DecoratedSurface.empty) where
  toBordismB := (empty (C := C) 0).toBordismB.sum (BordismB.sphere 2)
  graph :=
    { bottom := Boundary.empty
      top := Boundary.empty
      diagram := Diagram.roundAnnulus Z d
      nhd := univ
      chart := fun _ => Sum.inr ∘ CGP.SphereUnknot.chart
      isOpen_nhd := isOpen_univ
      support_subset_nhd := subset_univ _
      contMDiffOn_chart := fun _ =>
        ContMDiff.inr.comp_contMDiffOn CGP.SphereUnknot.contMDiff_chart.contMDiffOn
      injOn_chart := fun _ =>
        Sum.inr_injective.comp_injOn CGP.SphereUnknot.injective_chart.injOn
      preservesAt_chart := fun _ p _ =>
        (Manifold.Orientation.preservesAt_inr_comp_iff _ _ _ _ p).2
          (CGP.SphereUnknot.preserves_chart p)
      bottom_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_bottom := fun p hp => by rw [marks_empty_sum_empty] at hp; exact (notMem_empty p hp).elim
      top_end := fun a ha => (Set.notMem_empty a ha).elim
      marks_top := fun p hp => by rw [marks_empty_sum_empty] at hp; exact (notMem_empty p hp).elim }
  weight := n

/-- The colours of the round unknot beside the empty cobordism. -/
theorem colours_roundUnknotBeside (Z : C) (d : Bool) (n : ℤ) :
    (fun z => z.2.2.2) '' (roundUnknotBeside Z d n).graph.figure.1 = {Z} := by
  have hfig : (roundUnknotBeside Z d n).graph.figure =
      Figure.image (𝓡∂ (2 + 1))
        (Sum.inr ∘ CGP.SphereUnknot.chart :
          ℝ × ℝ × ℝ → ((empty (C := C) 0).toBordismB.sum (BordismB.sphere 2)).carrier)
        ({z ∈ (Diagram.roundAnnulus Z d).figure.1 | z.1 ∈ openCube},
          (Diagram.roundAnnulus Z d).figure.2) := iSup_pos univ_nonempty
  rw [hfig]
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨z, ⟨⟨ρ, s, -, a, -, b, -, c, rfl⟩, -⟩, rfl⟩, rfl⟩
    rfl
  · intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    refine ⟨_, ⟨_, ⟨⟨(0 : Fin 1), 1 / 2, ⟨by norm_num, by norm_num⟩, 1, one_pos, 1, one_pos,
      0, rfl⟩, ?_⟩, rfl⟩, rfl⟩
    exact (Diagram.roundAnnulus Z d).strand_mem_openCube (0 : Fin 1) (1 / 2)
      ⟨by norm_num, by norm_num⟩ fun e _ he => by
        cases e <;> simp [level] at he

/-- The torus with the Lagrangian line of `u`, without marked points. -/
abbrev torusLine {u : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0) :
    DecoratedSurface C :=
  DecoratedSurface.ofExtended (CGP.lineTorus 2 u hu).toExtendedSurface

/-- The cylinder over the torus from the line of `u` to the line of `v`, of weight `n`. -/
def torusCylinder {u v : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1} (hu : u ≠ 0)
    (hv : v ≠ 0) (n : ℤ) : DecoratedCobordism (torusLine (C := C) hu) (torusLine hv) :=
  plain rfl rfl (BordismB.cylinder (CGP.lineTorus 2 u hu).surface) n

end DecoratedCobordism

end DGGPR

end
