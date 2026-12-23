import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.Bordism.Higher.StrHomeomorph
import Canon.Bordism.Higher.Structured
import Canon.Bordism.Higher.Framed

/-!
# The closed framed circle, with no direction

The unit circle of the plane `ℝ^2` is a closed one-dimensional manifold.  Placed in the ambient
space `ℝ^2` of the bordisms with no box direction (`d = 0`), it is a vertex of the space of
embedded bordisms, and its tangent lines are trivialised by the counterclockwise unit tangent
vector, which makes it a closed framed manifold of dimension one: an object of the `Γ`-object of
one-dimensional framed bordisms with no direction, whose graph is not empty.

## Main definitions

* `HigherBord.closedCircleSet`, `HigherBord.closedCircleEquation`: the circle and its equations.
* `HigherBord.PBordSimplex.closedCircle`: the circle as a simplex of the space of embedded
  bordisms with no direction.
* `HigherBord.StrSimplex.closedCircle`: the circle with its counterclockwise framing.
* `HigherBord.PBordFrGamma.closedCircle`: the framed circle as an object of the `Γ`-object of
  framed bordisms with no direction.

## Main results

* `HigherBord.PBordFrGamma.closedCircle_nonempty`: the graph of the framed circle is not empty.
-/

open scoped ContDiff
open CategoryTheory Opposite Bundle Module

namespace HigherBord

/-! ### The circle as an embedded bordism with no direction -/

/-- The unit circle of the plane `ℝ^2`, over the extended `0`-simplex, with no box direction. -/
def closedCircleSet : Set (Total 2 0 0) :=
  {x | x.1 0 ^ 2 + x.1 1 ^ 2 = 1}

/-- The two equations of the unit circle in the ambient vector space: the equation of the
circle, and the equation of the extended `0`-simplex. -/
noncomputable def closedCircleEquation (e : Ambient 2 0 0) : Fin 2 → ℝ :=
  ![e.1 0 ^ 2 + e.1 1 ^ 2 - 1, e.2.2 0 - 1]

/-- The unit circle is bounded. -/
theorem isBounded_fst_closedCircleSet : Bornology.IsBounded (Prod.fst '' closedCircleSet) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 1)).subset ?_
  rintro v ⟨x, hx, rfl⟩
  have h : x.1 0 ^ 2 + x.1 1 ^ 2 = 1 := hx
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  have h0 : -1 ≤ x.1 0 ∧ x.1 0 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (x.1 0 - 1), sq_nonneg (x.1 0 + 1), sq_nonneg (x.1 1)]
  have h1 : -1 ≤ x.1 1 ∧ x.1 1 ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg (x.1 1 - 1), sq_nonneg (x.1 1 + 1), sq_nonneg (x.1 0)]
  fin_cases i
  · exact h0
  · exact h1

/-- The unit circle is closed. -/
theorem isClosed_closedCircleSet : IsClosed closedCircleSet :=
  isClosed_eq (by unfold Total; fun_prop) (by fun_prop)

/-- The image of the unit circle in the ambient vector space. -/
theorem image_closedCircleSet :
    Total.toAmbient '' closedCircleSet =
      {e : Ambient 2 0 0 | e.1 0 ^ 2 + e.1 1 ^ 2 = 1 ∧ e.2.2 0 = 1} := by
  ext e
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨hx, ?_⟩
    have h := x.2.2.2
    rwa [Fin.sum_univ_one] at h
  · rintro ⟨h1, h3⟩
    exact ⟨(e.1, e.2.1, ⟨e.2.2, by rw [Fin.sum_univ_one]; exact h3⟩), h1, rfl⟩

/-- The equations of the unit circle are smooth. -/
theorem contDiff_closedCircleEquation : ContDiff ℝ ∞ closedCircleEquation := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun e : Ambient 2 0 0 => e.1 0 ^ 2 + e.1 1 ^ 2 - 1
    fun_prop
  · show ContDiff ℝ ∞ fun e : Ambient 2 0 0 => e.2.2 0 - 1
    fun_prop

/-- The derivative of the equations of the unit circle. -/
theorem fderiv_closedCircleEquation (x e : Ambient 2 0 0) :
    fderiv ℝ closedCircleEquation x e =
      ![2 * x.1 0 * e.1 0 + 2 * x.1 1 * e.1 1, e.2.2 0] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    (contDiff_closedCircleEquation.differentiable (by simp) x) fun i => ?_
  have hv : HasDerivAt (fun s : ℝ => x.1 0 + s * e.1 0) (e.1 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.1 0)).const_add (x.1 0)
  have hw : HasDerivAt (fun s : ℝ => x.1 1 + s * e.1 1) (e.1 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.1 1)).const_add (x.1 1)
  have hs : HasDerivAt (fun s : ℝ => x.2.2 0 + s * e.2.2 0) (e.2.2 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.2 0)).const_add (x.2.2 0)
  fin_cases i
  · have h : HasDerivAt
        (fun s : ℝ => (x.1 0 + s * e.1 0) ^ 2 + (x.1 1 + s * e.1 1) ^ 2 - 1)
        (2 * x.1 0 * e.1 0 + 2 * x.1 1 * e.1 1) 0 :=
      (((hv.pow 2).add (hw.pow 2)).sub_const 1).congr_deriv (by norm_num)
    simpa [closedCircleEquation] using h
  · have h : HasDerivAt (fun s : ℝ => x.2.2 0 + s * e.2.2 0 - 1) (e.2.2 0) 0 := hs.sub_const 1
    simpa [closedCircleEquation] using h

/-- The derivative of the equations of the unit circle is onto at every point of the circle. -/
theorem surjective_fderiv_closedCircleEquation {x : Ambient 2 0 0}
    (hx : x.1 0 ^ 2 + x.1 1 ^ 2 = 1) :
    Function.Surjective (fderiv ℝ closedCircleEquation x) := by
  intro y
  refine ⟨(![y 0 * x.1 0 / 2, y 0 * x.1 1 / 2], 0, fun _ => y 1), ?_⟩
  rw [fderiv_closedCircleEquation]
  funext i
  fin_cases i
  · show 2 * x.1 0 * (y 0 * x.1 0 / 2) + 2 * x.1 1 * (y 0 * x.1 1 / 2) = y 0
    linear_combination y 0 * hx
  · rfl

/-- The equations of the unit circle are a local equation of the circle at each of its
points. -/
theorem isLocalEquation_closedCircle {x : Total 2 0 0} (hx : x ∈ closedCircleSet) :
    IsLocalEquation (Total.toAmbient '' closedCircleSet) x.toAmbient closedCircleEquation := by
  refine ⟨contDiff_closedCircleEquation, surjective_fderiv_closedCircleEquation hx, Set.univ,
    isOpen_univ, trivial, ?_⟩
  rw [image_closedCircleSet]
  ext e
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
    Set.mem_univ, and_true]
  constructor
  · rintro ⟨h1, h3⟩
    funext i
    fin_cases i
    · show e.1 0 ^ 2 + e.1 1 ^ 2 - 1 = 0
      linarith
    · show e.2.2 0 - 1 = 0
      linarith
  · intro h
    have h0 : e.1 0 ^ 2 + e.1 1 ^ 2 - 1 = 0 := congrFun h 0
    have h1 : e.2.2 0 - 1 = 0 := congrFun h 1
    exact ⟨by linarith, by linarith⟩

/-- The unit circle of `ℝ^2`, a closed one-dimensional manifold, as a vertex of the space of
embedded bordisms with no box direction. -/
noncomputable def PBordSimplex.closedCircle : PBordSimplex 2 1 0 (fun _ => 0) 0 where
  I := fun i => i.elim0
  M := closedCircleSet
  subset_box _ _ := fun i => i.elim0
  isBounded := isBounded_fst_closedCircleSet
  isClosed _ hx _ := isClosed_closedCircleSet.closure_subset hx
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded isBounded_fst_closedCircleSet
      (fun _ hx _ => isClosed_closedCircleSet.closure_subset hx) hK hKc
  submersion x hx := by
    refine ⟨⟨x, hx, rfl⟩, 2, closedCircleEquation, ?_, isLocalEquation_closedCircle hx,
      fun e he => (isLocalEquation_closedCircle hx).simplexProj_mem hx he,
      fun w hw => ⟨0, by simp, ?_⟩⟩
    · rw [finrank_ambient]
    · rw [eq_zero_of_mem_simplexDirection_zero hw, map_zero]
  cut_submersive i := i.elim0

/-! ### The framing -/

/-- A vector is vertical at a point of the unit circle exactly when it is orthogonal to the
radius through the point. -/
theorem mem_verticalSpace_closedCircleSet {x : Total 2 0 0} (hx : x ∈ closedCircleSet)
    (u : (Fin 2 → ℝ) × (Fin 0 → ℝ)) :
    u ∈ verticalSpace closedCircleSet x ↔ x.1 0 * u.1 0 + x.1 1 * u.1 1 = 0 := by
  have hmem : x.toAmbient ∈ Total.toAmbient '' closedCircleSet := ⟨x, hx, rfl⟩
  change (u.1, u.2, (0 : Fin 1 → ℝ)) ∈
    tangentSpace (Total.toAmbient '' closedCircleSet) x.toAmbient ↔ _
  rw [tangentSpace_eq_ker (isLocalEquation_closedCircle hx) hmem, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, fderiv_closedCircleEquation]
  constructor
  · intro h
    have h0 : 2 * x.1 0 * u.1 0 + 2 * x.1 1 * u.1 1 = 0 := congrFun h 0
    linarith
  · intro h
    funext i
    fin_cases i
    · show 2 * x.1 0 * u.1 0 + 2 * x.1 1 * u.1 1 = 0
      linarith
    · rfl

/-- The linear form on the plane, with values in the line `ℝ^1`, that takes the value `1` on
the counterclockwise unit tangent vector of the unit circle at the point `x`: it sends a
vector `u` to `x_0 u_1 - x_1 u_0`. -/
noncomputable def closedCircleFraming (x : Total 2 0 0) :
    ((Fin 2 → ℝ) × (Fin 0 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun u := WithLp.toLp 2 fun _ => x.1 0 * u.1 1 - x.1 1 * u.1 0
  map_add' u w := by
    ext i
    simp
    ring
  map_smul' c u := by
    ext i
    simp
    ring

/-- The value of the framing form. -/
theorem closedCircleFraming_apply (x : Total 2 0 0) (u : (Fin 2 → ℝ) × (Fin 0 → ℝ))
    (i : Fin 1) : closedCircleFraming x u i = x.1 0 * u.1 1 - x.1 1 * u.1 0 :=
  rfl

/-- The framing of the unit circle at one of its points: the isomorphism from the tangent line
onto `ℝ^1` that sends the counterclockwise unit tangent vector to `1`. -/
noncomputable def closedCircleTriv (x : closedCircleSet) :
    verticalSpace closedCircleSet (x : Total 2 0 0) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun u := closedCircleFraming x u.1
  map_add' u w := (closedCircleFraming x).map_add u.1 w.1
  map_smul' c u := (closedCircleFraming x).map_smul c u.1
  invFun c := ⟨(![-(c 0 * x.1.1 1), c 0 * x.1.1 0], 0),
    (mem_verticalSpace_closedCircleSet x.2 _).2 (by
      show x.1.1 0 * -(c 0 * x.1.1 1) + x.1.1 1 * (c 0 * x.1.1 0) = 0
      ring)⟩
  left_inv u := by
    have hu := (mem_verticalSpace_closedCircleSet x.2 u.1).1 u.2
    have hx : x.1.1 0 ^ 2 + x.1.1 1 ^ 2 = 1 := x.2
    refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => i.elim0))
    fin_cases i
    · show -((x.1.1 0 * u.1.1 1 - x.1.1 1 * u.1.1 0) * x.1.1 1) = u.1.1 0
      linear_combination (-x.1.1 0) * hu + u.1.1 0 * hx
    · show (x.1.1 0 * u.1.1 1 - x.1.1 1 * u.1.1 0) * x.1.1 0 = u.1.1 1
      linear_combination (-x.1.1 1) * hu + u.1.1 1 * hx
  right_inv c := by
    have hx : x.1.1 0 ^ 2 + x.1.1 1 ^ 2 = 1 := x.2
    ext i
    rw [Fin.fin_one_eq_zero i]
    show x.1.1 0 * (c 0 * x.1.1 0) - x.1.1 1 * -(c 0 * x.1.1 1) = c 0
    linear_combination c 0 * hx

/-- The framing form depends continuously on the point and on the vector. -/
theorem continuous_closedCircleFraming :
    Continuous fun p : Total 2 0 0 × ((Fin 2 → ℝ) × (Fin 0 → ℝ)) =>
      closedCircleFraming p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => ?_)
  unfold Total
  fun_prop

/-- The unit circle of `ℝ^2` with its counterclockwise framing, as a vertex of the space of
framed one-dimensional bordisms with no box direction: a closed framed manifold. -/
noncomputable def StrSimplex.closedCircle :
    StrSimplex (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      2 1 0 (fun _ => 0) 0 :=
  StrSimplex.ofContinuous PBordSimplex.closedCircle (fun _ => PUnit.unit) continuous_const
    (fun x => closedCircleTriv x) (by
      have h2 : Continuous fun p : verticalBundle closedCircleSet =>
          closedCircleFraming p.1.1 p.1.2 :=
        continuous_closedCircleFraming.comp continuous_subtype_val
      exact (Bundle.Trivial.isInducing_toProd PUnit.{1}
        (EuclideanSpace ℝ (Fin 1))).continuous_iff.2 (continuous_const.prodMk h2))

/-- The manifold of the framed unit circle is the unit circle. -/
theorem StrSimplex.closedCircle_M : StrSimplex.closedCircle.M = closedCircleSet :=
  rfl

/-- The closed framed circle, as an object of the `Γ`-object of one-dimensional framed bordisms
with no direction: the unit circle of `ℝ^2` with its counterclockwise framing, a closed framed
manifold of dimension one. -/
noncomputable def PBordFrGamma.closedCircle :
    HigherCat.NUpleSimplicialSpace.Obj ((PBordFrGamma 1 0).obj (1 : ℕ)) :=
  ⟨(fun i => i.elim0, fun _ => StrSimplex.closedCircle.graphInf),
    ⟨2, fun _ => ⟨StrSimplex.closedCircle, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The manifold of the closed framed circle, inside `ℝ^∞`, is the unit circle. -/
theorem PBordFrGamma.support_closedCircle (β : Fin 1) :
    GraphInf.support (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      (PBordFrGamma.closedCircle.1.2 β) = Total.toInf '' closedCircleSet :=
  StrSimplex.closedCircle.image_graphInf

/-- The closed framed circle is not empty: its graph has a point. -/
theorem PBordFrGamma.closedCircle_nonempty : (PBordFrGamma.closedCircle.1.2 0).Nonempty := by
  have h : (Total.toInf '' closedCircleSet).Nonempty :=
    ⟨_, ⟨(![1, 0], 0, ExtSimplex.vertex 0), by
      show (1 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 1
      norm_num, rfl⟩⟩
  rw [← PBordFrGamma.support_closedCircle 0] at h
  exact Set.Nonempty.of_image h

end HigherBord
