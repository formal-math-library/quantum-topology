/-
Tests for decorated surfaces coloured by a category.
-/
import Canon.CGP.DecoratedSurface
import Canon.DGGPR.DecoratedSurface
import Canon.Lemmas.Bordism.DisjointUnion
import Canon.Lemmas.Bordism.IntersectionFormEnds
import Canon.Lemmas.Bordism.SumLagrangian
import Canon.Lemmas.Bordism.TorusIntersectionForm
import Canon.Lemmas.CGP.SphereFrame
import Canon.Lemmas.DGGPR.EmptyUnique
import Canon.Lemmas.SingularCohomology.Zero

/-!
# Tests for decorated surfaces coloured by a category

* Examples: spheres without points, with one point and with two points of opposite signs; the
  torus with one point and each of two different Lagrangian lines.
* What fails: two marks at one position, a zero framing, infinitely many marks, the torus with
  the zero subspace.
* The empty surface is, up to diffeomorphism, the only decorated surface without points.
* The disjoint union: its orientation, marks, framings and Lagrangian subspace, units and
  symmetry.
* Forgetting base points and classes gives one from a decorated surface of the unrolled theory.
-/


noncomputable section

universe u

namespace DGGPR.DecoratedSurfaceTest

open scoped Manifold ContDiff
open AlgebraicTopology BordismB Manifold.FlatTorus

variable {C : Type u}

/-- The point `(1, 0, 0)` of the sphere. -/
def eastPole : (ClosedOrientedManifold.sphere 2).carrier :=
  (⟨EuclideanSpace.single 0 1, by simp⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The point `(-1, 0, 0)` of the sphere. -/
def westPole : (ClosedOrientedManifold.sphere 2).carrier :=
  (⟨-EuclideanSpace.single 0 1, by simp⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

theorem eastPole_ne_westPole : eastPole ≠ westPole := fun h => by
  have h0 := congrArg (fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => v.1 0) h
  simp [eastPole, westPole] at h0
  norm_num at h0

/-- The mark at a point of the sphere with the given sign, colour and a coordinate framing. -/
def sphereMark (x : (ClosedOrientedManifold.sphere 2).carrier) (ε : Bool) (V : C) :
    MarkedPoint C (ClosedOrientedManifold.sphere 2) where
  pt := x
  positive := ε
  vec := (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))
  vec_ne_zero := fun h => by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    change (EuclideanSpace.single (0 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) 0 =
      (0 : EuclideanSpace ℝ (Fin 2)) 0 at h0
    simp at h0
  colour := V

/-- Real example: the sphere with a positive and a negative point of colour `V`. -/
def twoPointSphere (V : C) : DecoratedSurface C where
  toExtendedSurface := CGP.extendedSphere
  marks := {sphereMark eastPole true V, sphereMark westPole false V}
  finite_marks := (Set.finite_singleton _).insert _
  injOn_pt := by
    rintro x (rfl | rfl) y (rfl | rfl) h
    · rfl
    · exact absurd h eastPole_ne_westPole
    · exact absurd h.symm eastPole_ne_westPole
    · rfl

/-- Real example: the sphere with one positive point, which needs no condition on the colour. -/
def onePointSphere (V : C) : DecoratedSurface C where
  toExtendedSurface := CGP.extendedSphere
  marks := {sphereMark eastPole true V}
  finite_marks := Set.finite_singleton _
  injOn_pt := Set.injOn_singleton _ _

/-- The two-point sphere has two marks, one of each sign, and is not the empty surface. -/
theorem twoPointSphere_spec (V : C) :
    MarkedPoint.pt '' (twoPointSphere V).marks = {eastPole, westPole} ∧
      (∀ p ∈ (twoPointSphere V).marks, p.colour = V ∧ (p.positive = true ↔ p.pt = eastPole)) ∧
      twoPointSphere V ≠ DecoratedSurface.empty := by
  refine ⟨Set.image_pair _ _ _, ?_, fun h => ?_⟩
  · rintro p (rfl | rfl)
    · exact ⟨rfl, fun _ => rfl, fun _ => rfl⟩
    · exact ⟨rfl, fun h => absurd h (by simp [sphereMark]),
        fun h => absurd h.symm eastPole_ne_westPole⟩
  · have he : IsEmpty (twoPointSphere V).surface.carrier := h ▸ inferInstance
    exact he.false eastPole

/-- Real example: the sphere without marks, which is not the empty surface. -/
theorem exists_marks_eq_empty :
    ∃ S : DecoratedSurface C, S.surface = ClosedOrientedManifold.sphere 2 ∧ S.marks = ∅ :=
  ⟨{ toExtendedSurface := CGP.extendedSphere
     marks := ∅
     finite_marks := Set.finite_empty
     injOn_pt := Set.injOn_empty _ }, rfl, rfl⟩

/-- The coordinate framing `(1, 0)` is not zero. -/
theorem single_ne_zero : (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 := fun h => by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  simp at h0

/-- Real example: the torus with the line of a non-zero class `a` of its first cohomology and one
positive point. -/
def onePointTorus (a : singularCohomologyB ℝ (Manifold.FlatTorus 2) ℝ 1) (ha : a ≠ 0)
    (x : Manifold.FlatTorus 2) (V : C) : DecoratedSurface C where
  surface := flatTorus
  lagrangian := Submodule.span ℝ {a}
  isLagrangian := ⟨_, isIntersectionForm_flatTorus_periodForm ℝ,
    isLagrangian_periodForm_span_singleton ha⟩
  marks := {{ pt := x
              positive := true
              vec := (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 2))
              vec_ne_zero := single_ne_zero
              colour := V }}
  finite_marks := Set.finite_singleton _
  injOn_pt := Set.injOn_singleton _ _

/-- The Lagrangian line of the first winding class does not contain the second. -/
theorem onePointTorus_lagrangian (x : Manifold.FlatTorus 2) (V : C) :
    windingClassOne ℝ ∈
        (onePointTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ) x V).lagrangian ∧
      windingClassTwo ℝ ∉
        (onePointTorus (windingClassOne ℝ) (windingClassOne_ne_zero ℝ) x V).lagrangian := by
  refine ⟨show windingClassOne ℝ ∈ Submodule.span ℝ {windingClassOne ℝ} from
    Submodule.mem_span_singleton_self _, fun h => ?_⟩
  have h0 : windingClassTwo ℝ ∈ Submodule.span ℝ {windingClassOne ℝ} := h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h0
  have h1 := congrArg (periodTwo ℝ) ha
  rw [map_smul, periodTwo_windingClassTwo, periodTwo_windingClassOne, smul_zero] at h1
  exact zero_ne_one h1

/-- What fails: the torus with the zero subspace, which is not Lagrangian. -/
theorem lagrangian_ne_bot_of_torus (S : DecoratedSurface C) (hS : S.surface = flatTorus) :
    S.lagrangian ≠ ⊥ := by
  have key : ∀ F : ClosedOrientedManifold 2, F = flatTorus → ¬ F.IsLagrangianB ⊥ := by
    rintro _ rfl ⟨β, hβ, hL⟩
    obtain rfl : β = periodForm ℝ := ClosedOrientedManifold.IsCupPairing.eq (k := 1) hβ
      (isIntersectionForm_flatTorus_periodForm ℝ)
    exact not_isLagrangian_periodForm_bot ℝ hL
  exact fun h => key _ hS (h ▸ S.isLagrangian)

section Laws

variable (S S' : DecoratedSurface C)

/-- What fails: marks with one position and two signs are not both in one surface. -/
theorem not_two_signs (p q : MarkedPoint C S.surface) (hp : p ∈ S.marks) (h : p.pt = q.pt)
    (hs : p.positive ≠ q.positive) : q ∉ S.marks :=
  fun hq => hs (congrArg MarkedPoint.positive (S.injOn_pt hp hq h))

/-- The marked positions are finitely many, as many as the marks. -/
theorem finite_positions :
    (MarkedPoint.pt '' S.marks).Finite ∧ (MarkedPoint.pt '' S.marks).ncard = S.marks.ncard :=
  ⟨S.finite_marks.image _, S.injOn_pt.ncard_image⟩

/-- The marked positions do not accumulate: the surface without them is open. -/
theorem isOpen_compl_positions : IsOpen (MarkedPoint.pt '' S.marks)ᶜ :=
  (S.finite_marks.image _).isClosed.isOpen_compl

/-- A framing spans a line of the tangent plane. -/
theorem finrank_span_vec {F : ClosedOrientedManifold 2} (p : MarkedPoint C F) :
    Module.finrank ℝ (Submodule.span ℝ {p.vec}) = 1 :=
  finrank_span_singleton p.vec_ne_zero

/-- A framing may be stretched or reversed: each non-zero multiple of it frames the same point. -/
theorem exists_smul_vec {F : ClosedOrientedManifold 2} (p : MarkedPoint C F) {c : ℝ}
    (hc : c ≠ 0) :
    ∃ q : MarkedPoint C F, q.positive = p.positive ∧ q.colour = p.colour ∧
      ∃ h : q.pt = p.pt, h ▸ q.vec = c • p.vec :=
  ⟨{ p with
      vec := c • p.vec
      vec_ne_zero := smul_ne_zero hc p.vec_ne_zero }, rfl, rfl, rfl, rfl⟩

/-- The empty surface has no point and no mark. -/
theorem empty_spec :
    IsEmpty (DecoratedSurface.empty : DecoratedSurface C).surface.carrier ∧
      (DecoratedSurface.empty : DecoratedSurface C).marks = ∅ :=
  ⟨inferInstance, rfl⟩

/-- A decorated surface without points is the empty one: it has no mark, and exactly one
diffeomorphism leads to the empty one, preserving orientations and Lagrangian subspaces. -/
theorem eq_empty_of_isEmpty (E : DecoratedSurface C) [IsEmpty E.surface.carrier] :
    E.marks = ∅ ∧ E.lagrangian = ⊥ ∧
      ∃! f : E.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
          (DecoratedSurface.empty : DecoratedSurface C).surface.carrier,
        E.surface.orientation.Preserves
            (DecoratedSurface.empty : DecoratedSurface C).surface.orientation f ∧
          (DecoratedSurface.empty : DecoratedSurface C).lagrangian.map
            (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩) = E.lagrangian :=
  ⟨E.marks_eq_empty_of_isEmpty, E.lagrangian_eq_bot_of_isEmpty,
    E.existsUnique_diffeomorph_empty⟩

/-- A mark seen in a disjoint union keeps sign and colour; its position and framing are carried
by the inclusion. -/
theorem inl_inr_fields {F F' : ClosedOrientedManifold 2} (p : MarkedPoint C F)
    (q : MarkedPoint C F') :
    ((p.inl : MarkedPoint C (F.sum F')).pt = Sum.inl p.pt ∧
        (p.inl : MarkedPoint C (F.sum F')).positive = p.positive ∧
        (p.inl : MarkedPoint C (F.sum F')).colour = p.colour ∧
        (p.inl : MarkedPoint C (F.sum F')).vec =
          mfderiv (𝓡 2) (𝓡 2) (Sum.inl : F.carrier → (F.sum F').carrier) p.pt p.vec) ∧
      ((q.inr : MarkedPoint C (F.sum F')).pt = Sum.inr q.pt ∧
        (q.inr : MarkedPoint C (F.sum F')).positive = q.positive ∧
        (q.inr : MarkedPoint C (F.sum F')).colour = q.colour ∧
        (q.inr : MarkedPoint C (F.sum F')).vec =
          mfderiv (𝓡 2) (𝓡 2) (Sum.inr : F'.carrier → (F.sum F').carrier) q.pt q.vec) := by
  refine ⟨⟨rfl, rfl, rfl, ?_⟩, rfl, rfl, rfl, ?_⟩
  · rw [mfderiv_sumInl (p := Sum.inl p.pt)]
    rfl
  · rw [mfderiv_sumInr]
    rfl

/-- The marks of a disjoint union are those of both summands, as many as their sum. -/
theorem ncard_sum_marks :
    (S.sum S').marks.ncard = S.marks.ncard + S'.marks.ncard ∧
      MarkedPoint.pt '' (S.sum S').marks =
        (Sum.inl '' (MarkedPoint.pt '' S.marks) ∪ Sum.inr '' (MarkedPoint.pt '' S'.marks) :
          Set (S.surface.sum S'.surface).carrier) := by
  have hl : Set.InjOn (MarkedPoint.inl (S' := S'.surface)) S.marks := fun p hp q hq h =>
    S.injOn_pt hp hq (Sum.inl_injective (congrArg MarkedPoint.pt h))
  have hr : Set.InjOn (MarkedPoint.inr (S := S.surface)) S'.marks := fun p hp q hq h =>
    S'.injOn_pt hp hq (Sum.inr_injective (congrArg MarkedPoint.pt h))
  refine ⟨?_, ?_⟩
  · show (MarkedPoint.inl '' S.marks ∪ MarkedPoint.inr '' S'.marks).ncard = _
    rw [Set.ncard_union_eq ?_ (S.finite_marks.image _) (S'.finite_marks.image _),
      hl.ncard_image, hr.ncard_image]
    rw [Set.disjoint_left]
    rintro _ ⟨p, -, rfl⟩ ⟨q, -, h⟩
    exact Sum.inr_ne_inl (congrArg MarkedPoint.pt h)
  · show MarkedPoint.pt '' (MarkedPoint.inl '' S.marks ∪ MarkedPoint.inr '' S'.marks) = _
    ext z
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩, rfl⟩
      · exact Or.inl ⟨p.pt, ⟨p, hp, rfl⟩, rfl⟩
      · exact Or.inr ⟨p.pt, ⟨p, hp, rfl⟩, rfl⟩
    · rintro (⟨_, ⟨p, hp, rfl⟩, rfl⟩ | ⟨_, ⟨p, hp, rfl⟩, rfl⟩)
      · exact ⟨p.inl, Or.inl ⟨p, hp, rfl⟩, rfl⟩
      · exact ⟨p.inr, Or.inr ⟨p, hp, rfl⟩, rfl⟩

/-- The Lagrangian subspace of a disjoint union is the direct sum. -/
theorem mem_sum_lagrangian_iff
    (a : singularCohomologyB ℝ (S.sum S').surface.carrier ℝ 1) :
    a ∈ (S.sum S').lagrangian ↔
      singularCohomologyB.map ℝ ℝ 1
          (⟨Sum.inl, continuous_inl⟩ : C(S.surface.carrier, (S.sum S').surface.carrier)) a ∈
        S.lagrangian ∧
      singularCohomologyB.map ℝ ℝ 1
          (⟨Sum.inr, continuous_inr⟩ : C(S'.surface.carrier, (S.sum S').surface.carrier)) a ∈
        S'.lagrangian :=
  Iff.rfl

/-- Both summands keep their orientation in a disjoint union. -/
theorem preserves_inl_inr :
    S.surface.orientation.Preserves (S.sum S').surface.orientation Sum.inl ∧
      S'.surface.orientation.Preserves (S.sum S').surface.orientation Sum.inr :=
  ⟨Manifold.Orientation.preserves_inl _ _, Manifold.Orientation.preserves_inr _ _⟩

/-- The empty surface is a unit on both sides. -/
theorem sum_empty_spec :
    (DecoratedSurface.empty.sum S).marks = MarkedPoint.inr '' S.marks ∧
      (S.sum DecoratedSurface.empty).marks = MarkedPoint.inl '' S.marks ∧
      (DecoratedSurface.empty.sum S).lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
          ⟨ClosedOrientedManifold.emptySum S.surface,
            (ClosedOrientedManifold.emptySum S.surface).continuous⟩) = S.lagrangian ∧
      (S.sum DecoratedSurface.empty).lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
          ⟨ClosedOrientedManifold.sumEmpty S.surface,
            (ClosedOrientedManifold.sumEmpty S.surface).continuous⟩) = S.lagrangian := by
  refine ⟨?_, ?_, sumLagrangian_comap_emptySum S.lagrangian,
    sumLagrangian_comap_sumEmpty S.lagrangian⟩
  · show MarkedPoint.inl '' (∅ : Set _) ∪ MarkedPoint.inr '' S.marks = _
    rw [Set.image_empty, Set.empty_union]
  · show MarkedPoint.inl '' S.marks ∪ MarkedPoint.inr '' (∅ : Set _) = _
    rw [Set.image_empty, Set.union_empty]

/-- The disjoint union is symmetric up to the exchange of the summands. -/
theorem sum_comm_spec :
    (S'.sum S).marks = MarkedPoint.inr '' S.marks ∪ MarkedPoint.inl '' S'.marks ∧
      (S.sum S').lagrangian.comap (singularCohomologyB.map ℝ ℝ 1
          ⟨ClosedOrientedManifold.sumComm S.surface S'.surface,
            (ClosedOrientedManifold.sumComm S.surface S'.surface).continuous⟩) =
        (S'.sum S).lagrangian :=
  ⟨Set.union_comm _ _, sumLagrangian_comap_sumComm S.lagrangian S'.lagrangian⟩

end Laws

/-- A marked point of the unrolled theory, without its degree. -/
def ofCGPPoint {r : ℕ} {F : ClosedOrientedManifold 2} (p : CGP.MarkedPoint r F) :
    MarkedPoint (QuantumGroup.UnrolledSl2.WeightModuleB r) F where
  pt := p.pt
  positive := p.positive
  vec := p.vec
  vec_ne_zero := p.vec_ne_zero
  colour := p.colour

/-- The agreement with the decorated surfaces of the unrolled theory: forgetting base points,
degrees and the class gives a decorated surface with the same positions. -/
theorem exists_ofCGP {r : ℕ} (S : CGP.DecoratedSurface r) :
    ∃ T : DecoratedSurface (QuantumGroup.UnrolledSl2.WeightModuleB r),
      ∃ h : T.toExtendedSurface = S.toExtendedSurface,
        T.marks.ncard = S.marks.ncard ∧
          h ▸ (MarkedPoint.pt '' T.marks) = CGP.MarkedPoint.pt '' S.marks := by
  refine ⟨{ toExtendedSurface := S.toExtendedSurface
            marks := ofCGPPoint '' S.marks
            finite_marks := S.finite_marks.image _
            injOn_pt := ?_ }, rfl, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
    rw [S.injOn_pt hp hq h]
  · exact Set.InjOn.ncard_image fun p hp q hq h =>
      S.injOn_pt hp hq (congrArg MarkedPoint.pt h)
  · exact Set.image_image _ _ _

end DGGPR.DecoratedSurfaceTest

end
