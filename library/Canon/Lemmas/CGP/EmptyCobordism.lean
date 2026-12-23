/-
The decorated cobordisms without points.
-/
import Canon.CGP.CobordismGluing
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.CGP.VoidGraph
import Canon.Lemmas.SingularHomology.Betti

/-!
# The decorated cobordisms without points

Between two decorated surfaces without points there is, for every integer `n`, the decorated
cobordism without points of weight `n`; between two copies of the empty decorated surface this is
the empty decorated cobordism, the unit of the disjoint union for `n = 0`.  Gluings and disjoint
unions of decorated cobordisms without points are again such, and the weights add.

## Main definitions

* `CGP.DecoratedCobordism.ofIsEmpty E E' n`: the decorated cobordism without points of weight
  `n` between two decorated surfaces without points.
* `CGP.DecoratedCobordism.empty n`: the empty decorated cobordism of weight `n`, from the empty
  decorated surface to itself.

## Main results

* `CGP.DecoratedCobordism.IsGluing.isEmpty`: a gluing of two decorated cobordisms without
  points has no points.
* `CGP.DecoratedCobordism.IsGluing.weight_eq_add`: along a surface without points the weights
  add.
* `CGP.DecoratedCobordism.isGluing_ofIsEmpty`, `CGP.DecoratedCobordism.isDisjointUnion_ofIsEmpty`:
  the gluing and the disjoint union of two decorated cobordisms without points.
-/

open scoped Manifold ContDiff
open AlgebraicTopology BordismB QuantumGroup.UnrolledSl2 RibbonGraphB Set

noncomputable section

/-- The relative cohomology of a space without points is zero. -/
theorem AlgebraicTopology.subsingleton_relativeCohomology_of_isEmpty (R : Type*) [CommRing R]
    (X : Type) [TopologicalSpace X] [IsEmpty X] (A : Type*) [AddCommGroup A] [Module R A]
    (S : Set X) (n : ℕ) : Subsingleton (relativeCohomology R X A S n) := by
  have := isEmpty_singularSimplex (X := X) n
  unfold relativeCohomology
  infer_instance

/-- The Betti numbers of a space without points vanish. -/
theorem AlgebraicTopology.bettiNumber_of_isEmpty (n : ℕ) (X : Type*) [TopologicalSpace X]
    [IsEmpty X] : bettiNumber n X = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [bettiNumber_zero_of_totallyDisconnectedSpace, Cardinal.mk_eq_zero]
  · exact bettiNumber_of_totallyDisconnectedSpace hn X

/-- The Maslov index of three subspaces of a vector space without non-zero vectors is `0`. -/
theorem LinearMap.BilinForm.maslovIndex_of_subsingleton {V : Type*} [AddCommGroup V]
    [Module ℝ V] [Subsingleton V] (B : LinearMap.BilinForm ℝ V) (L₁ L₂ L₃ : Submodule ℝ V) :
    B.maslovIndexB L₁ L₂ L₃ = 0 := by
  have h1 : sigPos (LinearMap.BilinForm.maslovForm B L₁ L₂ L₃) = 0 :=
    Nat.le_zero.1 ((sigPos_le_finrank _).trans_eq Module.finrank_zero_of_subsingleton)
  have h2 : sigNeg (LinearMap.BilinForm.maslovForm B L₁ L₂ L₃) = 0 :=
    Nat.le_zero.1 ((sigPos_le_finrank _).trans_eq Module.finrank_zero_of_subsingleton)
  rw [LinearMap.BilinForm.maslovIndexB, h1, h2]
  rfl

namespace CGP

variable {r : ℕ} [NeZero r]

namespace DecoratedCobordism

section OfIsEmpty

variable (E E' : DecoratedSurface r) [IsEmpty E.surface.carrier] [IsEmpty E'.surface.carrier]

omit [NeZero r] in
/-- A decorated surface without points has no marked point. -/
theorem _root_.CGP.DecoratedSurface.marks_eq_empty_of_isEmpty : E.marks = ∅ :=
  Set.eq_empty_of_forall_notMem fun p _ => isEmptyElim p.pt

omit [NeZero r] in
/-- The class of a decorated surface without points is zero. -/
theorem _root_.CGP.DecoratedSurface.cohomologyClass_eq_zero_of_isEmpty :
    E.cohomologyClass = 0 :=
  (subsingleton_relativeCohomology_of_isEmpty ℤ _ _ _ 1).elim _ _

/-- The **decorated cobordism without points** of weight `n` between two decorated surfaces
without points: the bordism without points, with the graph without ribbons, the zero class and
the weight `n`. -/
def ofIsEmpty (n : ℤ) : DecoratedCobordism E E' :=
  ofVoid E.marks_eq_empty_of_isEmpty E'.marks_eq_empty_of_isEmpty
    E.cohomologyClass_eq_zero_of_isEmpty E'.cohomologyClass_eq_zero_of_isEmpty
    (emptyBordism _ _) (fun x => isEmptyElim x) n

@[simp]
theorem weight_ofIsEmpty (n : ℤ) : (ofIsEmpty E E' n).weight = n :=
  rfl

instance isEmpty_carrier_ofIsEmpty (n : ℤ) : IsEmpty (ofIsEmpty E E' n).toBordismB.carrier :=
  inferInstanceAs (IsEmpty (emptyBordism _ _).carrier)

end OfIsEmpty

/-- The **empty decorated cobordism** of weight `n`: the decorated cobordism without points from
the empty decorated surface to itself.  For `n = 0` it is the unit of the disjoint union of
decorated cobordisms. -/
def empty (n : ℤ) : DecoratedCobordism (DecoratedSurface.empty r) (DecoratedSurface.empty r) :=
  ofIsEmpty _ _ n

@[simp]
theorem weight_empty (n : ℤ) : (empty (r := r) n).weight = n :=
  rfl

instance isEmpty_carrier_empty (n : ℤ) : IsEmpty (empty (r := r) n).toBordismB.carrier :=
  inferInstanceAs (IsEmpty (emptyBordism _ _).carrier)

variable {E E' E'' : DecoratedSurface r}

/-- A gluing of two decorated cobordisms without points has no points. -/
theorem IsGluing.isEmpty {M₁ : DecoratedCobordism E E'} {M₂ : DecoratedCobordism E' E''}
    {X : DecoratedCobordism E E''} (h : M₁.IsGluing M₂ X) [IsEmpty M₁.toBordismB.carrier]
    [IsEmpty M₂.toBordismB.carrier] : IsEmpty X.toBordismB.carrier := by
  obtain ⟨j₁, j₂, ⟨-, -, ⟨hcov, -⟩, -⟩, -⟩ := h
  refine ⟨fun x => ?_⟩
  have hx : x ∈ range j₁ ∪ range j₂ := by rw [hcov]; exact mem_univ x
  rcases hx with ⟨w, -⟩ | ⟨w, -⟩ <;> exact isEmptyElim w

omit [NeZero r] in
/-- The first real cohomology of a surface without points is zero. -/
theorem subsingleton_singularCohomology_surface (E : DecoratedSurface r)
    [IsEmpty E.surface.carrier] : Subsingleton (singularCohomologyB ℝ E.surface.carrier ℝ 1) := by
  have := isEmpty_singularSimplex (X := E.surface.carrier) 1
  unfold singularCohomologyB
  infer_instance

/-- The weight of a gluing along a surface without points is the sum of the weights: the Maslov
index is taken in the zero space. -/
theorem IsGluing.weight_eq_add {M₁ : DecoratedCobordism E E'} {M₂ : DecoratedCobordism E' E''}
    {X : DecoratedCobordism E E''} (h : M₁.IsGluing M₂ X) [IsEmpty E'.surface.carrier] :
    X.weight = M₁.weight + M₂.weight := by
  obtain ⟨j₁, j₂, -, -, -, -, -, β, -, hw⟩ := h
  have hsub := subsingleton_singularCohomology_surface E'
  rw [hw, LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero]

/-- The decorated cobordism without points of weight `n + n'` is a gluing of those of weights
`n` and `n'`. -/
theorem isGluing_ofIsEmpty (E E' E'' : DecoratedSurface r) [IsEmpty E.surface.carrier]
    [IsEmpty E'.surface.carrier] [IsEmpty E''.surface.carrier] (n n' : ℤ) :
    (ofIsEmpty E E' n).IsGluing (ofIsEmpty E' E'' n') (ofIsEmpty E E'' (n + n')) := by
  have h0 : IsEmpty (ofIsEmpty E E'' (n + n')).toBordismB.carrier := inferInstance
  refine ⟨fun x => isEmptyElim x, fun x => isEmptyElim x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact BordismB.IsGluing.mk continuous_of_discreteTopology continuous_of_discreteTopology
      (fun x => isEmptyElim x) (fun x => isEmptyElim x) (Subsingleton.elim _ _)
      (fun w => isEmptyElim w) (fun w => isEmptyElim w) (fun w => isEmptyElim w)
      (fun w => isEmptyElim w) (fun w => isEmptyElim w) (fun y => isEmptyElim y)
      ⟨1, one_pos, fun p => isEmptyElim p.2⟩ ⟨1, one_pos, fun p => isEmptyElim p.2⟩
  · exact Subsingleton.elim _ _
  · ext z
    exact isEmptyElim z.1
  · ext w
    exact isEmptyElim (w.1 ⟨(0, 0), by simp [unitSquare]⟩)
  · refine ⟨0, ?_, ?_, ?_⟩
    · exact ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩,
        fun x => isEmptyElim x.1, fun x => isEmptyElim x.1, by rw [map_zero]; rfl⟩
    · exact ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩,
        fun x => isEmptyElim x.1, fun x => isEmptyElim x.1, by rw [map_zero]; rfl⟩
    · exact ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩,
        fun x => isEmptyElim x.1, fun x => isEmptyElim x.1, by rw [map_zero]; rfl⟩
  · obtain ⟨β, hβ, -⟩ := E'.surface.exists_isIntersectionForm_isLagrangian_of_isEmpty ⊥
    have hsub := subsingleton_singularCohomology_surface E'
    refine ⟨β, hβ, ?_⟩
    rw [LinearMap.BilinForm.maslovIndex_of_subsingleton, sub_zero]
    rfl

/-- The empty decorated cobordism of weight `n + n'` is a gluing of those of weights `n` and
`n'`. -/
theorem isGluing_empty (n n' : ℤ) :
    (empty (r := r) n).IsGluing (empty n') (empty (n + n')) :=
  isGluing_ofIsEmpty _ _ _ n n'

/-- The decorated cobordism without points of weight `n + n'` is a disjoint union of those of
weights `n` and `n'`. -/
theorem isDisjointUnion_ofIsEmpty (E₁ E₁' E₂ E₂' : DecoratedSurface r)
    [IsEmpty E₁.surface.carrier] [IsEmpty E₁'.surface.carrier] [IsEmpty E₂.surface.carrier]
    [IsEmpty E₂'.surface.carrier] (n n' : ℤ) :
    (ofIsEmpty E₁ E₁' n).IsDisjointUnion (ofIsEmpty E₂ E₂' n')
      (ofIsEmpty (E₁.sum E₂) (E₁'.sum E₂') (n + n')) := by
  have h0 : IsEmpty (ofIsEmpty (E₁.sum E₂) (E₁'.sum E₂') (n + n')).toBordismB.carrier :=
    inferInstance
  have h1 : IsEmpty ((ofIsEmpty E₁ E₁' n).toBordismB.sum
      (ofIsEmpty E₂ E₂' n').toBordismB).carrier :=
    inferInstanceAs (IsEmpty ((ofIsEmpty E₁ E₁' n).toBordismB.carrier ⊕
      (ofIsEmpty E₂ E₂' n').toBordismB.carrier))
  refine ⟨{ toEquiv := Equiv.equivOfIsEmpty _ _
            contMDiff_toFun := fun x => isEmptyElim x
            contMDiff_invFun := fun x => isEmptyElim x }, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · exact ⟨Manifold.Orientation.preserves_of_isEmpty _ _ _,
      ⟨1, one_pos, fun p => isEmptyElim (α := (E₁.sum E₂).surface.carrier) p.2⟩,
      ⟨1, one_pos, fun p => isEmptyElim (α := (E₁'.sum E₂').surface.carrier) p.2⟩⟩
  · ext z
    exact isEmptyElim z.1
  · ext w
    exact isEmptyElim (w.1 ⟨(0, 0), by simp [unitSquare]⟩)
  · exact ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩,
      fun x => isEmptyElim x.1, fun x => isEmptyElim x.1,
      (subsingleton_relativeCohomology_of_isEmpty ℤ _ _ _ 1).elim _ _⟩
  · exact ⟨⟨fun x => isEmptyElim x.1, continuous_of_discreteTopology⟩,
      fun x => isEmptyElim x.1, fun x => isEmptyElim x.1,
      (subsingleton_relativeCohomology_of_isEmpty ℤ _ _ _ 1).elim _ _⟩

end DecoratedCobordism

end CGP
