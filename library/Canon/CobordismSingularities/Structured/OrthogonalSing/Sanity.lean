import Canon.CobordismSingularities.Structured.OrthogonalSing
import Canon.HigherCat.SingularGroup
import Mathlib.Topology.Algebra.Star.Real
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.CobordismLurie.ExtendedRestriction
import Canon.Lemmas.Bordism.Higher.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Tests for the simplicial group of the orthogonal group

* Its vertices are the orthogonal matrices: for `d = 0` one, for `d = 1` two.
* Its edges are paths: two different edges of `O(2)` can share a vertex.
* Its simplices are continuous: the determinant is constant along a simplex.
* It is a group: simplices multiply and invert as matrices do, parameter by parameter, with the
  constant unit, and for `d = 2` two vertices do not commute.
* A product of two simplices moves a vector as the second followed by the first, so it acts on
  vectors from the left.
* It is a model of `Sing O(d)`, Mathlib's `TopCat.toSSet` of the space: restriction to standard
  simplices is bijective on vertices, multiplicative, and lifts against every boundary inclusion,
  so it is a trivial Kan fibration.
-/

namespace CobordismSingularities.OrthogonalSingSanity

open CategoryTheory Opposite Simplicial HigherCat HigherBord

/-- Every matrix of `O(d)` is a vertex of the simplicial group of `O(d)`. -/
theorem exists_vertex_orthogonalSing (d : ℕ) (A : Matrix.orthogonalGroup (Fin d) ℝ) :
    ∃ g : (orthogonalSing d) _⦋0⦌,
      ∀ s : ExtSimplex 0, (show C(ExtSimplex 0, _) from g) s = A :=
  ⟨ContinuousMap.const _ A, fun _ => rfl⟩

/-- The values of a simplex of the simplicial group are orthogonal matrices. -/
theorem orthogonalSing_isometry (d l : ℕ) (g : (orthogonalSing d) _⦋l⦌) (s : ExtSimplex l) :
    ((show C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ) from g) s).1 *
      ((show C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ) from g) s).1.transpose = 1 :=
  Matrix.mem_orthogonalGroup_iff (Fin d) ℝ |>.1
    ((show C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ) from g) s).2

/-- A vertex of the simplicial group of `O(1)` is not forced to be the unit. -/
theorem orthogonalSing_ne_one :
    ∃ g : (orthogonalSing 1) _⦋0⦌, ∀ s : ExtSimplex 0,
      (show C(ExtSimplex 0, Matrix.orthogonalGroup (Fin 1) ℝ) from g) s ≠ 1 := by
  let A : Matrix.orthogonalGroup (Fin 1) ℝ :=
    ⟨-1, by rw [Matrix.mem_orthogonalGroup_iff]; simp⟩
  refine ⟨ContinuousMap.const _ A, fun s h => ?_⟩
  have h' : A.1 0 0 = (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0 :=
    congrArg (fun B : Matrix.orthogonalGroup (Fin 1) ℝ => B.1 0 0) h
  norm_num [A] at h'

/-- `O(0)` has one vertex. -/
theorem subsingleton_vertices_zero : Subsingleton ((orthogonalSing 0) _⦋0⦌) :=
  ⟨fun _ _ => ContinuousMap.ext fun _ => Subsingleton.elim _ _⟩

/-- `O(1)` has two vertices. -/
theorem card_vertices_one : Nat.card ((orthogonalSing 1) _⦋0⦌) = 2 := by
  refine Nat.card_eq_two_iff.2
    ⟨ContinuousMap.const (ExtSimplex 0) (1 : Matrix.orthogonalGroup (Fin 1) ℝ),
    ContinuousMap.const (ExtSimplex 0) (-1 : Matrix.orthogonalGroup (Fin 1) ℝ), ?_, ?_⟩
  · intro h
    have h' : (1 : ℝ) = -1 := congrArg
      (fun g : C(ExtSimplex 0, Matrix.orthogonalGroup (Fin 1) ℝ) => (g (ExtSimplex.vertex 0)).1 0 0)
      h
    norm_num at h'
  · refine Set.eq_univ_of_forall fun g => ?_
    let s : ExtSimplex 0 := ExtSimplex.vertex 0
    have hA := orthogonalSing_isometry 1 0 g s
    have h2 := congrFun (congrFun hA 0) 0
    simp only [Matrix.mul_apply, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.transpose_apply, Matrix.one_apply_eq] at h2
    rcases mul_self_eq_one_iff.1 h2 with h | h
    · refine Or.inl (ContinuousMap.ext fun x => Subtype.ext (Matrix.ext fun i j => ?_))
      obtain rfl := Subsingleton.elim (α := ExtSimplex 0) x s
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      exact h
    · refine Or.inr (ContinuousMap.ext fun x => Subtype.ext (Matrix.ext fun i j => ?_))
      obtain rfl := Subsingleton.elim (α := ExtSimplex 0) x s
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      refine h.trans ?_
      show (-1 : ℝ) = -((1 : Matrix (Fin 1) (Fin 1) ℝ) 0 0)
      simp

/-- The rotation of the plane by an angle. -/
noncomputable def rotation (t : ℝ) : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨!![Real.cos t, -Real.sin t; Real.sin t, Real.cos t], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      nlinarith [Real.sin_sq_add_cos_sq t]⟩

/-- The reflection of the plane in the first axis. -/
noncomputable def reflection : Matrix.orthogonalGroup (Fin 2) ℝ :=
  ⟨!![1, 0; 0, -1], by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩

/-- The edges are continuous paths of matrices: the constant edge and a rotation through the angle
of the last coordinate differ and share their first vertex. -/
theorem exists_edges_same_vertex :
    ∃ g h : (orthogonalSing 2) _⦋1⦌,
      g ≠ h ∧
        SimplicialObject.δ (orthogonalSing 2) 1 g = SimplicialObject.δ (orthogonalSing 2) 1 h := by
  have hc : Continuous fun x : ExtSimplex 1 => rotation (Real.pi * x.1 1) := by
    refine Continuous.subtype_mk (continuous_matrix fun i j => ?_) _
    have h1 : Continuous fun x : ExtSimplex 1 => Real.pi * x.1 1 :=
      continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)
    fin_cases i <;> fin_cases j
    exacts [Real.continuous_cos.comp h1, (Real.continuous_sin.comp h1).neg,
      Real.continuous_sin.comp h1, Real.continuous_cos.comp h1]
  have h0 : ∀ t, t = (0 : ℝ) → rotation (Real.pi * t) = 1 := by
    rintro t rfl
    refine Subtype.ext (Matrix.ext fun i j => ?_)
    fin_cases i <;> fin_cases j <;> simp [rotation]
  refine ⟨ContinuousMap.const _ 1, (⟨fun x => rotation (Real.pi * x.1 1), hc⟩ :
    C(ExtSimplex 1, Matrix.orthogonalGroup (Fin 2) ℝ)), fun e => ?_, ?_⟩
  · have h' := congrArg (fun g : C(ExtSimplex 1, Matrix.orthogonalGroup (Fin 2) ℝ) =>
      (g (ExtSimplex.vertex 1)).1 0 0) e
    simp [rotation, ExtSimplex.vertex] at h'
    change (1 : ℝ) = -1 at h'
    norm_num at h'
  · refine ContinuousMap.ext fun x => (h0 _ ?_).symm
    show ExtSimplex.pushforward (Fin.succAbove (1 : Fin 2)) x.1 1 = 0
    simp [ExtSimplex.pushforward, Fin.succAbove, Finset.filter_singleton]

/-- **Continuity.** A simplex stays in one component: the determinant is constant along it, so
that the edges of `O(1)` have equal ends and no edge joins a reflection to a rotation. -/
theorem det_eq_of_mem_simplex (d l : ℕ) (g : (orthogonalSing d) _⦋l⦌) (s t : ExtSimplex l) :
    ((show C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ) from g) s).1.det =
      ((show C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ) from g) t).1.det := by
  let f : C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ) := g
  have : PathConnectedSpace (ExtSimplex l) := ExtSimplex.pathConnectedSpace l
  have hd : ∀ x, (f x).1.det = 1 ∨ (f x).1.det = -1 := fun x => mul_self_eq_one_iff.1 <| by
    have h := congrArg Matrix.det (orthogonalSing_isometry d l g x)
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have : Finite ↥({1, -1} : Set ℝ) := Set.toFinite _
  exact congrArg Subtype.val (PreconnectedSpace.constant (Y := ↥({1, -1} : Set ℝ)) inferInstance
    ((continuous_subtype_val.comp f.continuous).matrix_det.subtype_mk fun x => hd x)
    (x := s) (y := t))

/-- **The group law.** Two simplices of the simplicial group multiply as matrices, the first on
the left, parameter by parameter, and the inverse of a simplex is its transpose at every
parameter. -/
theorem orthogonalSing_mul_inv (d l : ℕ) (g h : (orthogonalSing d) _⦋l⦌) (s : ExtSimplex l) :
    ((show C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ) from
        (orthogonalSingGrp d).grp.mul.app (Opposite.op ⦋l⦌) (g, h)) s).1 =
      ((show C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ) from g) s).1 *
        ((show C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ) from h) s).1 ∧
    ((show C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ) from
        (orthogonalSingGrp d).grp.inv.app (Opposite.op ⦋l⦌) g) s).1 =
      ((show C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ) from g) s).1.transpose :=
  ⟨rfl, rfl⟩

/-- The unit simplex is constant at the unit matrix. -/
theorem orthogonalSing_one_apply (d l : ℕ) (s : ExtSimplex l) :
    (show C(ExtSimplex l, Matrix.orthogonalGroup (Fin d) ℝ) from
      (MonObj.one (X := orthogonalSing d)).app (op ⦋l⦌) PUnit.unit) s = 1 :=
  rfl

/-- The simplicial group of `O(2)` is not commutative: a reflection and a quarter turn. -/
theorem exists_vertices_not_commute :
    ∃ g h : (orthogonalSing 2) _⦋0⦌,
      (MonObj.mul (X := orthogonalSing 2)).app (op ⦋0⦌) (g, h) ≠
        (MonObj.mul (X := orthogonalSing 2)).app (op ⦋0⦌) (h, g) := by
  refine ⟨ContinuousMap.const _ reflection, ContinuousMap.const _ (rotation (Real.pi / 2)),
    fun e => ?_⟩
  have h' := congrArg (fun g : C(ExtSimplex 0, Matrix.orthogonalGroup (Fin 2) ℝ) =>
    (g (ExtSimplex.vertex 0)).1 1 0) e
  change (reflection.1 * (rotation (Real.pi / 2)).1) 1 0 =
    ((rotation (Real.pi / 2)).1 * reflection.1) 1 0 at h'
  simp [reflection, rotation, Matrix.mul_apply, Fin.sum_univ_two] at h'
  norm_num at h'

/-- **A left action.** The product of a reflection and a quarter turn moves the first unit vector
of the plane as the turn followed by the reflection, to the negative second one. -/
theorem mul_mulVec_single :
    ((show C(ExtSimplex 0, Matrix.orthogonalGroup (Fin 2) ℝ) from
        (orthogonalSingGrp 2).grp.mul.app (op ⦋0⦌)
          (ContinuousMap.const _ reflection, ContinuousMap.const _ (rotation (Real.pi / 2))))
        (ExtSimplex.vertex 0)).1.mulVec ![1, 0] = ![0, -1] := by
  show (reflection.1 * (rotation (Real.pi / 2)).1).mulVec ![1, 0] = _
  ext i
  fin_cases i <;> simp [reflection, rotation, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Fin.sum_univ_two]

/-- The group structure that is found on the simplicial set is that of the group object. -/
theorem grpObj_eq :
    ∀ d : ℕ, (inferInstance : GrpObj (orthogonalSing d)) = (orthogonalSingGrp d).grp :=
  fun _ => rfl

/-- **A model of `Sing O(d)`.** Restriction to the standard simplices, to Mathlib's singular
simplicial set of `O(d)`, lifts against every boundary inclusion: it is a trivial Kan fibration,
so a weak homotopy equivalence, and it is onto in each dimension. -/
theorem restriction_trivial_fibration (d n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι
        (show orthogonalSing d ⟶ TopCat.toSSet.obj
          (TopCat.of (Matrix.orthogonalGroup (Fin d) ℝ)) from extSing.toSing _) ∧
      Function.Surjective ((show orthogonalSing d ⟶ TopCat.toSSet.obj
          (TopCat.of (Matrix.orthogonalGroup (Fin d) ℝ)) from extSing.toSing _).app (op ⦋n⦌)) :=
  ⟨CobordismLurie.SpaceModel.hasLiftingProperty_boundary_toSing _ n,
    extSing.toSing_app_surjective _ _⟩

/-- The vertices of the simplicial group are those of Mathlib's singular simplicial set. -/
theorem restriction_bijective_vertices (d : ℕ) :
    Function.Bijective ((show orthogonalSing d ⟶ TopCat.toSSet.obj
      (TopCat.of (Matrix.orthogonalGroup (Fin d) ℝ)) from extSing.toSing _).app (op ⦋0⦌)) := by
  refine ⟨fun g h e => ?_, extSing.toSing_app_surjective _ _⟩
  refine ContinuousMap.ext fun s => ?_
  have h' := congrArg (fun t => (TopCat.of (Matrix.orthogonalGroup (Fin d) ℝ)).toSSetObjEquiv
    (op ⦋0⦌) t (stdSimplex.vertex 0)) e
  obtain rfl := Subsingleton.elim (α := ExtSimplex 0) s
    (ExtSimplex.ofStdSimplex (stdSimplex.vertex 0))
  exact (extSing.toSing_app_apply _ g _).symm.trans (h'.trans (extSing.toSing_app_apply _ h _))

/-- Restriction takes the product to the product of matrices at each point of the standard
simplex, so it is a map of simplicial groups. -/
theorem restriction_mul (d l : ℕ) (g h : (orthogonalSing d) _⦋l⦌)
    (x : stdSimplex ℝ (Fin (l + 1))) :
    (TopCat.of (Matrix.orthogonalGroup (Fin d) ℝ)).toSSetObjEquiv (op ⦋l⦌)
        ((extSing.toSing _).app (op ⦋l⦌) ((orthogonalSingGrp d).grp.mul.app (op ⦋l⦌) (g, h))) x =
      (TopCat.of (Matrix.orthogonalGroup (Fin d) ℝ)).toSSetObjEquiv (op ⦋l⦌)
          ((extSing.toSing _).app (op ⦋l⦌) g) x *
        (TopCat.of (Matrix.orthogonalGroup (Fin d) ℝ)).toSSetObjEquiv (op ⦋l⦌)
          ((extSing.toSing _).app (op ⦋l⦌) h) x :=
  rfl

end CobordismSingularities.OrthogonalSingSanity
