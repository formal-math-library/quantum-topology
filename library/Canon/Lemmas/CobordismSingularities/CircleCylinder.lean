import Canon.Bordism.Higher.Framed
import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.SimplexTangent
import Canon.Lemmas.Bordism.Higher.StrHomeomorph

/-!
# A framed circle times a box of directions

For intervals `I` in `m + 1` directions whose direction `0` leaves the time `1/2` free, the unit
circle of `ℝ^2` at the time `1/2` of the direction `0`, times the open intervals of the other
directions, is an `(m + 1)`-dimensional bordism in `ℝ^2 × ℝ^(m+1)`.  Its tangent spaces are
`ℝ^(m+1)` by the coordinates `(θ, t_1, …, t_m)`, `θ` the counterclockwise arc length, so a
continuous family of isomorphisms `g` of `ℝ^(m+1)`, one for each point of the circle, frames it.
These are the examples of links of codimension two: the closed one-manifold `S^1` with a framing
of its tangent line plus a trivial bundle of rank `m`.

## Main definitions

* `CobordismSingularities.circleCylinderSet I`: the manifold.
* `CobordismSingularities.circleCylinder I h g hg`: it with the framing `g`.

## Main results

* `CobordismSingularities.mem_circleCylinder_iff`: its triples of point, vector and value.
-/

open scoped ContDiff
open Bundle Module

namespace CobordismSingularities

open HigherBord

variable {m : ℕ} {k : Fin (m + 1) → ℕ}

/-- The unit circle of `ℝ^2` at the time `1/2` of the direction `0`, times the box of the
intervals `I`. -/
def circleCylinderSet (I : ∀ i, IntSimplex (k i) 0) : Set (Total 2 (m + 1) 0) :=
  {x | x.2 ∈ boxFamily I ∧ x.1 0 ^ 2 + x.1 1 ^ 2 = 1 ∧ x.2.1 0 = 1 / 2}

/-- The equations of the circle cylinder in the ambient vector space: the circle, the time of
the direction `0`, and the extended `0`-simplex. -/
noncomputable def circleCylinderEquation (m : ℕ) (e : Ambient 2 (m + 1) 0) : Fin 3 → ℝ :=
  ![e.1 0 ^ 2 + e.1 1 ^ 2 - 1, e.2.1 0 - 1 / 2, e.2.2 0 - 1]

/-- The circle cylinder is bounded in the plane. -/
theorem isBounded_fst_circleCylinderSet (I : ∀ i, IntSimplex (k i) 0) :
    Bornology.IsBounded (Prod.fst '' circleCylinderSet I) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset ?_
  rintro v ⟨x, ⟨-, h, -⟩, rfl⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, ← sq_le_one_iff_abs_le_one]
  fin_cases i
  · show x.1 0 ^ 2 ≤ 1
    nlinarith [sq_nonneg (x.1 1)]
  · show x.1 1 ^ 2 ≤ 1
    nlinarith [sq_nonneg (x.1 0)]

/-- The circle cylinder is closed over the box. -/
theorem mem_circleCylinderSet_of_mem_closure (I : ∀ i, IntSimplex (k i) 0)
    {x : Total 2 (m + 1) 0} (hx : x ∈ closure (circleCylinderSet I))
    (hbox : x.2 ∈ boxFamily I) : x ∈ circleCylinderSet I := by
  have hc : IsClosed {y : Total 2 (m + 1) 0 | y.1 0 ^ 2 + y.1 1 ^ 2 = 1 ∧ y.2.1 0 = 1 / 2} :=
    (isClosed_eq (by unfold HigherBord.Total; fun_prop) (by fun_prop)).inter
      (isClosed_eq (by unfold HigherBord.Total; fun_prop) (by fun_prop))
  exact ⟨hbox, closure_minimal (fun y hy => hy.2) hc hx⟩

/-- The equations of the circle cylinder are smooth. -/
theorem contDiff_circleCylinderEquation (m : ℕ) : ContDiff ℝ ∞ (circleCylinderEquation m) := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun e : Ambient 2 (m + 1) 0 => e.1 0 ^ 2 + e.1 1 ^ 2 - 1
    fun_prop
  · show ContDiff ℝ ∞ fun e : Ambient 2 (m + 1) 0 => e.2.1 0 - 1 / 2
    fun_prop
  · show ContDiff ℝ ∞ fun e : Ambient 2 (m + 1) 0 => e.2.2 0 - 1
    fun_prop

/-- The derivative of the equations of the circle cylinder. -/
theorem fderiv_circleCylinderEquation (x e : Ambient 2 (m + 1) 0) :
    fderiv ℝ (circleCylinderEquation m) x e =
      ![2 * x.1 0 * e.1 0 + 2 * x.1 1 * e.1 1, e.2.1 0, e.2.2 0] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    ((contDiff_circleCylinderEquation m).differentiable (by simp) x) fun i => ?_
  have hv : HasDerivAt (fun s : ℝ => x.1 0 + s * e.1 0) (e.1 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.1 0)).const_add (x.1 0)
  have hw : HasDerivAt (fun s : ℝ => x.1 1 + s * e.1 1) (e.1 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.1 1)).const_add (x.1 1)
  have ht : HasDerivAt (fun s : ℝ => x.2.1 0 + s * e.2.1 0) (e.2.1 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.1 0)).const_add (x.2.1 0)
  have hs : HasDerivAt (fun s : ℝ => x.2.2 0 + s * e.2.2 0) (e.2.2 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.2 0)).const_add (x.2.2 0)
  fin_cases i
  · have h : HasDerivAt
        (fun s : ℝ => (x.1 0 + s * e.1 0) ^ 2 + (x.1 1 + s * e.1 1) ^ 2 - 1)
        (2 * x.1 0 * e.1 0 + 2 * x.1 1 * e.1 1) 0 :=
      (((hv.pow 2).add (hw.pow 2)).sub_const 1).congr_deriv (by norm_num)
    simpa [circleCylinderEquation] using h
  · simpa [circleCylinderEquation] using ht.sub_const (1 / 2)
  · simpa [circleCylinderEquation] using hs.sub_const 1

/-- The equations are a local equation of the circle cylinder at each of its points. -/
theorem isLocalEquation_circleCylinder (I : ∀ i, IntSimplex (k i) 0) {x : Total 2 (m + 1) 0}
    (hx : x ∈ circleCylinderSet I) :
    IsLocalEquation (Total.toAmbient '' circleCylinderSet I) x.toAmbient
      (circleCylinderEquation m) := by
  refine ⟨contDiff_circleCylinderEquation m, fun y => ?_,
    {e | ∀ i, (I i).a 0 (ExtSimplex.vertex 0) < e.2.1 i ∧
      e.2.1 i < (I i).b (Fin.last (k i)) (ExtSimplex.vertex 0)}, ?_, ?_, ?_⟩
  · refine ⟨(![y 0 * x.1 0 / 2, y 0 * x.1 1 / 2], Pi.single 0 (y 1), fun _ => y 2), ?_⟩
    rw [fderiv_circleCylinderEquation]
    funext i
    fin_cases i
    · show 2 * x.1 0 * (y 0 * x.1 0 / 2) + 2 * x.1 1 * (y 0 * x.1 1 / 2) = y 0
      linear_combination y 0 * hx.2.1
    · exact Pi.single_eq_same (M := fun _ => ℝ) 0 (y 1)
    · rfl
  · rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => ?_
    rw [Set.ofPred_and]
    exact (isOpen_lt continuous_const (by unfold HigherBord.Ambient; fun_prop)).inter
      (isOpen_lt (by unfold HigherBord.Ambient; fun_prop) continuous_const)
  · intro i
    have h := hx.1 i
    rwa [Subsingleton.elim x.2.2 (ExtSimplex.vertex 0)] at h
  · ext e
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨z, ⟨-, h1, h2⟩, rfl⟩, hU⟩
      refine ⟨funext fun i => ?_, hU⟩
      have h3 := z.2.2.2
      rw [Fin.sum_univ_one] at h3
      fin_cases i
      · show z.1 0 ^ 2 + z.1 1 ^ 2 - 1 = 0
        linarith
      · show z.2.1 0 - 1 / 2 = 0
        linarith
      · show z.2.2.1 0 - 1 = 0
        linarith
    · rintro ⟨h, hU⟩
      have h0 : e.1 0 ^ 2 + e.1 1 ^ 2 - 1 = 0 := congrFun h 0
      have h1 : e.2.1 0 - 1 / 2 = 0 := congrFun h 1
      have h2 : e.2.2 0 - 1 = 0 := congrFun h 2
      refine ⟨⟨(e.1, e.2.1, ⟨e.2.2, by rw [Fin.sum_univ_one]; linarith⟩),
        ⟨fun i => ?_, by linarith, by linarith⟩, rfl⟩, hU⟩
      rw [Subsingleton.elim (⟨e.2.2, _⟩ : ExtSimplex 0) (ExtSimplex.vertex 0)]
      exact hU i

/-- The intervals `I` leave the time `1/2` of the direction `0` free: it lies in their box and
in none of them. -/
def HalfFree (I : ∀ i, IntSimplex (k i) 0) : Prop :=
  ∀ (j : Fin (k 0 + 1)) (s : ExtSimplex 0), 1 / 2 < (I 0).a j s ∨ (I 0).b j s < 1 / 2

/-- The circle cylinder as a bordism with the intervals `I`. -/
noncomputable def circleCylinderBordism (I : ∀ i, IntSimplex (k i) 0) (h : HalfFree I) :
    PBordSimplex 2 (m + 1) (m + 1) k 0 where
  I := I
  M := circleCylinderSet I
  subset_box _ hx := hx.1
  isBounded := isBounded_fst_circleCylinderSet I
  isClosed _ hx hbox := mem_circleCylinderSet_of_mem_closure I hx hbox
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded (isBounded_fst_circleCylinderSet I)
      (fun _ hx hbox => mem_circleCylinderSet_of_mem_closure I hx hbox) hK hKc
  submersion x hx := by
    refine ⟨⟨x, hx, rfl⟩, 3, circleCylinderEquation m, ?_, isLocalEquation_circleCylinder I hx,
      fun e he => (isLocalEquation_circleCylinder I hx).simplexProj_mem hx he,
      fun w hw => ⟨0, by simp, ?_⟩⟩
    · rw [finrank_ambient]
      omega
    · rw [eq_zero_of_mem_simplexDirection_zero hw, map_zero]
  cut_submersive i j x hx h1 h2 := by
    have hi : i ≠ 0 := by
      rintro rfl
      rcases h j x.2.2 with hh | hh <;> linarith [hx.2.2]
    refine ⟨⟨x, hx, rfl⟩, 3, circleCylinderEquation m, ?_, isLocalEquation_circleCylinder I hx,
      fun e he => ⟨trivial, (isLocalEquation_circleCylinder I hx).simplexProj_mem hx he⟩,
      fun w hw => ?_⟩
    · rw [finrank_ambient]
      omega
    · have h0 : w.2 = 0 := eq_zero_of_mem_simplexDirection_zero hw.2
      refine ⟨(0, fun j' => if hj : i ≤ j' then w.1 ⟨j', hj⟩ else 0, 0), ?_, ?_⟩
      · rw [fderiv_circleCylinderEquation]
        funext l
        fin_cases l
        · simp
        · exact dif_neg fun hle => hi (Fin.le_zero_iff.1 hle)
        · rfl
      · refine Prod.ext (funext fun j' => ?_) h0.symm
        exact dif_pos j'.2

/-- A vector is vertical at a point of the circle cylinder exactly when it is orthogonal to the
radius in the plane and has no component in the direction `0`. -/
theorem mem_verticalSpace_circleCylinder (I : ∀ i, IntSimplex (k i) 0)
    {x : Total 2 (m + 1) 0} (hx : x ∈ circleCylinderSet I)
    (u : (Fin 2 → ℝ) × (Fin (m + 1) → ℝ)) :
    u ∈ verticalSpace (circleCylinderSet I) x ↔
      x.1 0 * u.1 0 + x.1 1 * u.1 1 = 0 ∧ u.2 0 = 0 := by
  change (u.1, u.2, (0 : Fin 1 → ℝ)) ∈
    tangentSpace (Total.toAmbient '' circleCylinderSet I) x.toAmbient ↔ _
  rw [tangentSpace_eq_ker (isLocalEquation_circleCylinder I hx) ⟨x, hx, rfl⟩, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, fderiv_circleCylinderEquation]
  constructor
  · intro h
    have h0 : 2 * x.1 0 * u.1 0 + 2 * x.1 1 * u.1 1 = 0 := congrFun h 0
    exact ⟨by linarith, congrFun h 1⟩
  · intro h
    funext i
    fin_cases i
    · show 2 * x.1 0 * u.1 0 + 2 * x.1 1 * u.1 1 = 0
      linarith [h.1]
    · exact h.2
    · rfl

/-- The points of the unit circle of the plane. -/
abbrev UnitCircle : Type := {v : Fin 2 → ℝ // v 0 ^ 2 + v 1 ^ 2 = 1}

/-- The coordinates `(θ, t_1, …, t_m)` of a vertical vector `u` at the point `v` of the plane:
the counterclockwise component of `u` and its components in the directions `1, …, m`. -/
def circleCoords (v : Fin 2 → ℝ) (u : (Fin 2 → ℝ) × (Fin (m + 1) → ℝ)) : Fin (m + 1) → ℝ :=
  Fin.cons (v 0 * u.1 1 - v 1 * u.1 0) fun j => u.2 j.succ

/-- The vertical spaces of the circle cylinder are `ℝ^(m+1)` by the coordinates. -/
noncomputable def circleCylinderCoordsEquiv (I : ∀ i, IntSimplex (k i) 0)
    (x : circleCylinderSet I) :
    verticalSpace (circleCylinderSet I) (x : Total 2 (m + 1) 0) ≃ₗ[ℝ] (Fin (m + 1) → ℝ) where
  toFun u := circleCoords x.1.1 u.1
  map_add' u w := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [circleCoords]; ring
  map_smul' c u := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [circleCoords]; ring
  invFun w := ⟨(![-(w 0 * x.1.1 1), w 0 * x.1.1 0], Fin.cons 0 (Fin.tail w)),
    (mem_verticalSpace_circleCylinder I x.2 _).2 ⟨by
      show x.1.1 0 * -(w 0 * x.1.1 1) + x.1.1 1 * (w 0 * x.1.1 0) = 0
      ring, Fin.cons_zero (α := fun _ => ℝ) 0 (Fin.tail w)⟩⟩
  left_inv u := by
    obtain ⟨hu, hu0⟩ := (mem_verticalSpace_circleCylinder I x.2 u.1).1 u.2
    have hx := x.2.2.1
    refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · fin_cases i
      · show -((x.1.1 0 * u.1.1 1 - x.1.1 1 * u.1.1 0) * x.1.1 1) = u.1.1 0
        linear_combination (-x.1.1 0) * hu + u.1.1 0 * hx
      · show (x.1.1 0 * u.1.1 1 - x.1.1 1 * u.1.1 0) * x.1.1 0 = u.1.1 1
        linear_combination (-x.1.1 1) * hu + u.1.1 1 * hx
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hu0.symm
      · simp [circleCoords]
  right_inv w := by
    have hx := x.2.2.1
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · show x.1.1 0 * (w 0 * x.1.1 0) - x.1.1 1 * -(w 0 * x.1.1 1) = w 0
      linear_combination w 0 * hx
    · simp [circleCoords, Fin.tail]

/-- The circle cylinder framed by a continuous family `g` of isomorphisms of `ℝ^(m+1)`, one for
each point of the circle, applied to the coordinates `(θ, t_1, …, t_m)`. -/
noncomputable def circleCylinder (I : ∀ i, IntSimplex (k i) 0) (h : HalfFree I)
    (g : UnitCircle → (Fin (m + 1) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (hg : Continuous fun p : UnitCircle × (Fin (m + 1) → ℝ) => g p.1 p.2) :
    StrSimplex (EuclideanSpace ℝ (Fin (m + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (m + 1)))) 2 (m + 1) (m + 1) k 0 :=
  StrSimplex.ofContinuous (circleCylinderBordism I h) (fun _ => PUnit.unit) continuous_const
    (fun x => (circleCylinderCoordsEquiv I x).trans (g ⟨x.1.1, x.2.2.1⟩)) (by
      have h2 : Continuous fun p : verticalBundle (circleCylinderSet I) =>
          g ⟨p.1.1.1, p.2.1.2.1⟩ (circleCoords p.1.1.1 p.1.2) := by
        have h0 : Continuous fun p : verticalBundle (circleCylinderSet I) =>
            p.1.1.1 0 * p.1.2.1 1 - p.1.1.1 1 * p.1.2.1 0 := by
          unfold HigherBord.Total
          fun_prop
        have h1 : Continuous fun p : verticalBundle (circleCylinderSet I) =>
            fun j : Fin m => p.1.2.2 j.succ := by
          unfold HigherBord.Total
          fun_prop
        exact hg.comp (((continuous_fst.comp (continuous_fst.comp
          continuous_subtype_val)).subtype_mk _).prodMk (h0.finCons h1))
      exact (Bundle.Trivial.isInducing_toProd PUnit.{1}
        (EuclideanSpace ℝ (Fin (m + 1)))).continuous_iff.2 (continuous_const.prodMk h2))

/-- The triples of the framed circle cylinder: a point `(v, t)` with `v` on the circle,
`t_0 = 1/2` and `t` in the box, a vector tangent to it there, and the image under `g` of the
coordinates of the vector. -/
theorem mem_circleCylinder_iff (I : ∀ i, IntSimplex (k i) 0) (h : HalfFree I)
    (g : UnitCircle → (Fin (m + 1) → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)))
    (hg : Continuous fun p : UnitCircle × (Fin (m + 1) → ℝ) => g p.1 p.2)
    (z : GraphInf (EuclideanSpace ℝ (Fin (m + 1)))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin (m + 1)))) (m + 1) 0) :
    z ∈ (circleCylinder I h g hg).graphInf ↔
      ∃ (y : Total 2 (m + 1) 0) (u : (Fin 2 → ℝ) × (Fin (m + 1) → ℝ)),
        ∃ hy : y ∈ circleCylinderSet I, y.1 0 * u.1 0 + y.1 1 * u.1 1 = 0 ∧ u.2 0 = 0 ∧
        z = ((y.toInf, (extendZero 2 u.1, u.2)),
          ⟨PUnit.unit, g ⟨y.1, hy.2.1⟩ (circleCoords y.1 u)⟩) := by
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨h1, h2⟩ := (mem_verticalSpace_circleCylinder I q.2.1 q.1.2).1 q.2.2
    exact ⟨q.1.1, q.1.2, q.2.1, h1, h2, rfl⟩
  · rintro ⟨y, u, hy, h1, h2, rfl⟩
    exact ⟨⟨(y, u), hy, (mem_verticalSpace_circleCylinder I hy u).2 ⟨h1, h2⟩⟩, rfl⟩

end CobordismSingularities
