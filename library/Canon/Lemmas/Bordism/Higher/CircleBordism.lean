import Canon.Lemmas.Bordism.Higher.Cup
import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Manifold.CircleInclusion
import Canon.Manifold.Orientation.ModelChange
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Topology.OrthonormalFrameBundle.Action

/-!
# The framed circle: a closed bordism

The circle of radius `1/8` about the point `(0, 1/2)` of the plane with coordinates `(v, t)` is
a closed one-dimensional bordism embedded in `ℝ × (0, 1)`: with the two intervals
`[0, 1/4] ≤ [3/4, 1]`, which it does not meet, it is a point of the level `1` of the space of
embedded bordisms, a bordism from the empty set to the empty set.  Its tangent lines are
trivialised by the counterclockwise unit tangent vector, which makes it a framed bordism and a
vertex of the level `(1)` of the `Γ`-object of one-dimensional framed bordisms.  It is the image
of Mathlib's unit circle, charted over the half-line, under `z ↦ (re z / 8, 1/2 + im z / 8)`.

## Main definitions

* `HigherBord.circleSet`, `HigherBord.circleSetEquation`: the circle and its equations.
* `HigherBord.PBordSimplex.circle`: the circle as a simplex of the space of embedded bordisms.
* `HigherBord.StrSimplex.circle`: the circle with its counterclockwise framing.
* `HigherBord.PBordStrGamma.circle`: the framed circle as a vertex of the `Γ`-object.
* `HigherBord.circleEmbedding`: the embedding of the abstract circle.

The last section is about the graph of any structured bordism: over a point of the manifold it is
the graph of a linear isomorphism from a subspace of `ℝ^∞ × ℝ^d` onto a fibre of the bundle
(`HigherBord.StableStrTuple.exists_linearEquiv_graph`), so that the structure can be evaluated on
linear combinations of tangent vectors (`HigherBord.StableStrTuple.sum_smul_mem_graph`).

The part after it holds what the tests of closed oriented manifolds need to compare two
embeddings of one bordism:

* `HigherBord.contMDiff_of_comp_eq`: a map into a compact manifold without boundary is smooth
  when its composite with a smooth injective map with injective differentials is.
* `HigherBord.StrSimplex.eq_sum_smul_of_mem_graphInf`: if tangent vectors at a point are
  combinations of others, their images under the structure are the same combinations.
* `HigherBord.padProd`: the inclusion of `ℝ^r × ℝ^n` into `ℝ^R × ℝ^n`.
* `HigherBord.StrSimplex.orientation_map_eq_of_mem_graphInf`: bases of tangent vectors that the
  structure sends to two frames of one rotation orbit have the same orientation.
-/

open scoped ContDiff Manifold Simplicial
open CategoryTheory Opposite Bundle Module

namespace HigherBord

/-! ### The circle as an embedded bordism -/

/-- The circle of radius `1/8` about the point `(0, 1/2)` of the plane with coordinates
`(v, t)`, over the extended `0`-simplex. -/
def circleSet : Set (Total 1 1 0) :=
  {x | x.1 0 ^ 2 + (x.2.1 0 - 1 / 2) ^ 2 = 1 / 64}

/-- The two equations of the circle in the ambient vector space: the equation of the circle, and
the equation of the extended `0`-simplex. -/
noncomputable def circleSetEquation (e : Ambient 1 1 0) : Fin 2 → ℝ :=
  ![e.1 0 ^ 2 + (e.2.1 0 - 1 / 2) ^ 2 - 1 / 64, e.2.2 0 - 1]

/-- The height of a point of the circle lies between `3/8` and `5/8`. -/
theorem circleSet_height {x : Total 1 1 0} (hx : x ∈ circleSet) :
    3 / 8 ≤ x.2.1 0 ∧ x.2.1 0 ≤ 5 / 8 := by
  have h : x.1 0 ^ 2 + (x.2.1 0 - 1 / 2) ^ 2 = 1 / 64 := hx
  constructor <;> nlinarith [sq_nonneg (x.1 0), sq_nonneg (x.2.1 0 - 1 / 2)]

/-- The circle lies in the box spanned by the intervals `[0, 1/4] ≤ [3/4, 1]`. -/
theorem circleSet_subset_box {x : Total 1 1 0} (hx : x ∈ circleSet) :
    x.2 ∈ boxFamily (fun _ : Fin 1 => cupIntervals) := by
  rw [mem_boxFamily_cupIntervals]
  obtain ⟨h1, h2⟩ := circleSet_height hx
  exact ⟨by linarith, by linarith⟩

/-- The circle is bounded in the direction of `v`. -/
theorem isBounded_fst_circleSet : Bornology.IsBounded (Prod.fst '' circleSet) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 1 → ℝ)) (r := 1)).subset ?_
  rintro v ⟨x, hx, rfl⟩
  have h : x.1 0 ^ 2 + (x.2.1 0 - 1 / 2) ^ 2 = 1 / 64 := hx
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  rw [Fin.fin_one_eq_zero i, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [sq_nonneg (x.1 0 - 1), sq_nonneg (x.1 0 + 1),
    sq_nonneg (x.2.1 0 - 1 / 2)]

/-- The circle is closed. -/
theorem isClosed_circleSet : IsClosed circleSet :=
  isClosed_eq (by unfold Total; fun_prop) (by fun_prop)

/-- The image of the circle in the ambient vector space. -/
theorem image_circleSet :
    Total.toAmbient '' circleSet =
      {e : Ambient 1 1 0 | e.1 0 ^ 2 + (e.2.1 0 - 1 / 2) ^ 2 = 1 / 64 ∧ e.2.2 0 = 1} := by
  ext e
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨hx, ?_⟩
    have h := x.2.2.2
    rwa [Fin.sum_univ_one] at h
  · rintro ⟨h1, h3⟩
    exact ⟨(e.1, e.2.1, ⟨e.2.2, by rw [Fin.sum_univ_one]; exact h3⟩), h1, rfl⟩

/-- The equations of the circle are smooth. -/
theorem contDiff_circleSetEquation : ContDiff ℝ ∞ circleSetEquation := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · show ContDiff ℝ ∞ fun e : Ambient 1 1 0 => e.1 0 ^ 2 + (e.2.1 0 - 1 / 2) ^ 2 - 1 / 64
    fun_prop
  · show ContDiff ℝ ∞ fun e : Ambient 1 1 0 => e.2.2 0 - 1
    fun_prop

/-- The derivative of the equations of the circle. -/
theorem fderiv_circleSetEquation (x e : Ambient 1 1 0) :
    fderiv ℝ circleSetEquation x e =
      ![2 * x.1 0 * e.1 0 + 2 * (x.2.1 0 - 1 / 2) * e.2.1 0, e.2.2 0] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    (contDiff_circleSetEquation.differentiable (by simp) x) fun i => ?_
  have hv : HasDerivAt (fun s : ℝ => x.1 0 + s * e.1 0) (e.1 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.1 0)).const_add (x.1 0)
  have ht : HasDerivAt (fun s : ℝ => x.2.1 0 + s * e.2.1 0) (e.2.1 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.1 0)).const_add (x.2.1 0)
  have hs : HasDerivAt (fun s : ℝ => x.2.2 0 + s * e.2.2 0) (e.2.2 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (e.2.2 0)).const_add (x.2.2 0)
  fin_cases i
  · have h : HasDerivAt
        (fun s : ℝ => (x.1 0 + s * e.1 0) ^ 2 + (x.2.1 0 + s * e.2.1 0 - 1 / 2) ^ 2 - 1 / 64)
        (2 * x.1 0 * e.1 0 + 2 * (x.2.1 0 - 1 / 2) * e.2.1 0) 0 :=
      (((hv.pow 2).add ((ht.sub_const (1 / 2)).pow 2)).sub_const (1 / 64)).congr_deriv
        (by norm_num)
    simpa [circleSetEquation] using h
  · have h : HasDerivAt (fun s : ℝ => x.2.2 0 + s * e.2.2 0 - 1) (e.2.2 0) 0 := hs.sub_const 1
    simpa [circleSetEquation] using h

/-- The derivative of the equations of the circle is onto at every point of the circle. -/
theorem surjective_fderiv_circleSetEquation {x : Ambient 1 1 0}
    (hx : x.1 0 ^ 2 + (x.2.1 0 - 1 / 2) ^ 2 = 1 / 64) :
    Function.Surjective (fderiv ℝ circleSetEquation x) := by
  intro y
  refine ⟨(fun _ => 32 * y 0 * x.1 0, fun _ => 32 * y 0 * (x.2.1 0 - 1 / 2), fun _ => y 1), ?_⟩
  rw [fderiv_circleSetEquation]
  funext i
  fin_cases i
  · show 2 * x.1 0 * (32 * y 0 * x.1 0) + 2 * (x.2.1 0 - 1 / 2) * (32 * y 0 * (x.2.1 0 - 1 / 2)) =
      y 0
    linear_combination 64 * y 0 * hx
  · rfl

/-- The equations of the circle are a local equation of the circle at each of its points. -/
theorem isLocalEquation_circle {x : Total 1 1 0} (hx : x ∈ circleSet) :
    IsLocalEquation (Total.toAmbient '' circleSet) x.toAmbient circleSetEquation := by
  refine ⟨contDiff_circleSetEquation, surjective_fderiv_circleSetEquation hx, Set.univ, isOpen_univ,
    trivial, ?_⟩
  rw [image_circleSet]
  ext e
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff,
    Set.mem_univ, and_true]
  constructor
  · rintro ⟨h1, h3⟩
    funext i
    fin_cases i
    · show e.1 0 ^ 2 + (e.2.1 0 - 1 / 2) ^ 2 - 1 / 64 = 0
      linarith
    · show e.2.2 0 - 1 = 0
      linarith
  · intro h
    have h0 : e.1 0 ^ 2 + (e.2.1 0 - 1 / 2) ^ 2 - 1 / 64 = 0 := congrFun h 0
    have h1 : e.2.2 0 - 1 = 0 := congrFun h 1
    exact ⟨by linarith, by linarith⟩

/-- The circle, a closed bordism: the circle of radius `1/8` about `(0, 1/2)` in the plane, with
the intervals `[0, 1/4] ≤ [3/4, 1]`, which it does not meet. -/
noncomputable def PBordSimplex.circle : PBordSimplex 1 1 1 (fun _ => 1) 0 where
  I := fun _ => cupIntervals
  M := circleSet
  subset_box _ hx := circleSet_subset_box hx
  isBounded := isBounded_fst_circleSet
  isClosed _ hx _ := isClosed_circleSet.closure_subset hx
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded isBounded_fst_circleSet
      (fun _ hx _ => isClosed_circleSet.closure_subset hx) hK hKc
  submersion x hx := by
    refine ⟨⟨x, hx, rfl⟩, 2, circleSetEquation, ?_, isLocalEquation_circle hx,
      fun e he => (isLocalEquation_circle hx).simplexProj_mem hx he,
      fun w hw => ⟨0, by simp, ?_⟩⟩
    · rw [finrank_ambient]
    · rw [eq_zero_of_mem_simplexDirection_zero hw, map_zero]
  cut_submersive i j x hx h1 h2 := by
    exfalso
    have hi : i = 0 := Fin.fin_one_eq_zero i
    subst hi
    obtain ⟨h3, h4⟩ := circleSet_height hx
    fin_cases j
    · have h2' : x.2.1 0 ≤ 1 / 4 := h2
      linarith
    · have h1' : (3 : ℝ) / 4 ≤ x.2.1 0 := h1
      linarith

/-! ### The framing -/

/-- A vector is vertical at a point of the circle exactly when it is orthogonal to the radius
through the point. -/
theorem mem_verticalSpace_circleSet {x : Total 1 1 0} (hx : x ∈ circleSet)
    (u : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :
    u ∈ verticalSpace circleSet x ↔ x.1 0 * u.1 0 + (x.2.1 0 - 1 / 2) * u.2 0 = 0 := by
  have hmem : x.toAmbient ∈ Total.toAmbient '' circleSet := ⟨x, hx, rfl⟩
  change (u.1, u.2, (0 : Fin 1 → ℝ)) ∈ tangentSpace (Total.toAmbient '' circleSet) x.toAmbient ↔ _
  rw [tangentSpace_eq_ker (isLocalEquation_circle hx) hmem, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, fderiv_circleSetEquation]
  constructor
  · intro h
    have h0 : 2 * x.1 0 * u.1 0 + 2 * (x.2.1 0 - 1 / 2) * u.2 0 = 0 := congrFun h 0
    linarith
  · intro h
    funext i
    fin_cases i
    · show 2 * x.1 0 * u.1 0 + 2 * (x.2.1 0 - 1 / 2) * u.2 0 = 0
      linarith
    · rfl

/-- The linear form on the plane, with values in the line `ℝ^1`, that takes the value `1` on
the counterclockwise unit tangent vector of the circle at the point `x = (v, t)`: it sends
`(u_v, u_t)` to `64 (v u_t - (t - 1/2) u_v)`. -/
noncomputable def circleFraming (x : Total 1 1 0) :
    ((Fin 1 → ℝ) × (Fin 1 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun u := WithLp.toLp 2 fun _ => 64 * (x.1 0 * u.2 0 - (x.2.1 0 - 1 / 2) * u.1 0)
  map_add' u w := by
    ext i
    simp
    ring
  map_smul' c u := by
    ext i
    simp
    ring

/-- The value of the framing form. -/
theorem circleFraming_apply (x : Total 1 1 0) (u : (Fin 1 → ℝ) × (Fin 1 → ℝ)) (i : Fin 1) :
    circleFraming x u i = 64 * (x.1 0 * u.2 0 - (x.2.1 0 - 1 / 2) * u.1 0) :=
  rfl

/-- The framing of the circle at one of its points: the isomorphism from the tangent line onto
`ℝ^1` that sends the counterclockwise unit tangent vector to `1`. -/
noncomputable def circleTriv (x : circleSet) :
    verticalSpace circleSet (x : Total 1 1 0) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun u := circleFraming x u.1
  map_add' u w := (circleFraming x).map_add u.1 w.1
  map_smul' c u := (circleFraming x).map_smul c u.1
  invFun c := ⟨(fun _ => -(c 0 * (x.1.2.1 0 - 1 / 2)), fun _ => c 0 * x.1.1 0),
    (mem_verticalSpace_circleSet x.2 _).2 (by ring)⟩
  left_inv u := by
    have hu := (mem_verticalSpace_circleSet x.2 u.1).1 u.2
    have hx : x.1.1 0 ^ 2 + (x.1.2.1 0 - 1 / 2) ^ 2 = 1 / 64 := x.2
    refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · rw [Fin.fin_one_eq_zero i]
      show -(64 * (x.1.1 0 * u.1.2 0 - (x.1.2.1 0 - 1 / 2) * u.1.1 0) * (x.1.2.1 0 - 1 / 2)) =
        u.1.1 0
      linear_combination (-64 * x.1.1 0) * hu + 64 * u.1.1 0 * hx
    · rw [Fin.fin_one_eq_zero i]
      show 64 * (x.1.1 0 * u.1.2 0 - (x.1.2.1 0 - 1 / 2) * u.1.1 0) * x.1.1 0 = u.1.2 0
      linear_combination (-64 * (x.1.2.1 0 - 1 / 2)) * hu + 64 * u.1.2 0 * hx
  right_inv c := by
    have hx : x.1.1 0 ^ 2 + (x.1.2.1 0 - 1 / 2) ^ 2 = 1 / 64 := x.2
    ext i
    rw [Fin.fin_one_eq_zero i]
    show 64 * (x.1.1 0 * (c 0 * x.1.1 0) - (x.1.2.1 0 - 1 / 2) * -(c 0 * (x.1.2.1 0 - 1 / 2))) =
      c 0
    linear_combination 64 * c 0 * hx

/-- The framing form depends continuously on the point and on the vector. -/
theorem continuous_circleFraming :
    Continuous fun p : Total 1 1 0 × ((Fin 1 → ℝ) × (Fin 1 → ℝ)) => circleFraming p.1 p.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => ?_)
  unfold Total
  fun_prop

/-- The circle of radius `1/8` about `(0, 1/2)` with its counterclockwise framing, as a family
of framed one-dimensional bordisms over the extended `0`-simplex. -/
noncomputable def StrSimplex.circle :
    StrSimplex (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      1 1 1 (fun _ => 1) 0 :=
  StrSimplex.ofContinuous PBordSimplex.circle (fun _ => PUnit.unit) continuous_const
    (fun x => circleTriv x) (by
      have h2 : Continuous fun p : verticalBundle circleSet => circleFraming p.1.1 p.1.2 :=
        continuous_circleFraming.comp continuous_subtype_val
      exact (Bundle.Trivial.isInducing_toProd PUnit.{1}
        (EuclideanSpace ℝ (Fin 1))).continuous_iff.2 (continuous_const.prodMk h2))

/-- The map of total spaces of the framed circle: a tangent vector goes to its value under the
framing form. -/
theorem StrSimplex.circle_total (q : verticalBundle StrSimplex.circle.M) :
    StrSimplex.circle.total q = ⟨PUnit.unit, circleFraming q.1.1 q.1.2⟩ :=
  rfl

/-- The framed circle, as a vertex of the level `(1)` of the value at `⟨1⟩` of the `Γ`-object of
one-dimensional framed bordisms: a `1`-morphism from the empty set to the empty set. -/
noncomputable def PBordStrGamma.circle :
    (((PBordStrGamma (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1).obj (1 : ℕ)).obj
      (op fun _ : Fin 1 => SimplexCategory.mk 1)) _⦋0⦌ :=
  ⟨(fun _ => cupIntervals, fun _ => StrSimplex.circle.graphInf),
    ⟨1, fun _ => ⟨StrSimplex.circle, rfl, rfl⟩⟩, Subsingleton.pairwise⟩

/-- The manifold of the framed circle, inside `ℝ^∞ × ℝ`, is the circle of radius `1/8` about
`(0, 1/2)`. -/
theorem PBordStrGamma.support_circle (β : Fin 1) :
    GraphInf.support (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      (PBordStrGamma.circle.1.2 β) = Total.toInf '' circleSet :=
  StrSimplex.circle.image_graphInf

/-! ### The abstract circle -/

/-- The linear map `z ↦ (re z / 8, im z / 8)` from the complex plane to the plane `ℝ × ℝ`. -/
noncomputable def circleScaleLinear : ℂ →L[ℝ] (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  (ContinuousLinearMap.pi fun _ : Fin 1 => (1 / 8 : ℝ) • Complex.reCLM).prod
    (ContinuousLinearMap.pi fun _ : Fin 1 => (1 / 8 : ℝ) • Complex.imCLM)

/-- The affine map `z ↦ (re z / 8, 1/2 + im z / 8)` from the complex plane to the plane
`ℝ × ℝ`: it carries the unit circle onto the circle of radius `1/8` about `(0, 1/2)`. -/
noncomputable def circleScale (z : ℂ) : (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  (fun _ => z.re / 8, fun _ => 1 / 2 + z.im / 8)

/-- The value of the linear scaling map. -/
theorem circleScaleLinear_apply (z : ℂ) :
    circleScaleLinear z = (fun _ => z.re / 8, fun _ => z.im / 8) := by
  refine Prod.ext (funext fun _ => ?_) (funext fun _ => ?_)
  · show (1 / 8 : ℝ) * z.re = z.re / 8
    ring
  · show (1 / 8 : ℝ) * z.im = z.im / 8
    ring

/-- The affine scaling map is its linear part followed by the translation by `(0, 1/2)`. -/
theorem circleScale_eq (z : ℂ) :
    circleScale z = circleScaleLinear z + (0, fun _ => 1 / 2) := by
  rw [circleScaleLinear_apply]
  refine Prod.ext (funext fun _ => ?_) (funext fun _ => ?_)
  · show z.re / 8 = z.re / 8 + 0
    ring
  · show 1 / 2 + z.im / 8 = z.im / 8 + 1 / 2
    ring

/-- The derivative of the affine scaling map is its linear part. -/
theorem hasFDerivAt_circleScale (z : ℂ) : HasFDerivAt circleScale circleScaleLinear z := by
  have h : circleScale = fun z => circleScaleLinear z + (0, fun _ => 1 / 2) :=
    funext circleScale_eq
  rw [h]
  exact circleScaleLinear.hasFDerivAt.add_const _

/-- The affine scaling map is smooth. -/
theorem contDiff_circleScale : ContDiff ℝ ∞ circleScale := by
  have h : circleScale = fun z => circleScaleLinear z + (0, fun _ => 1 / 2) :=
    funext circleScale_eq
  rw [h]
  exact circleScaleLinear.contDiff.add contDiff_const

/-- The linear scaling map is injective. -/
theorem injective_circleScaleLinear : Function.Injective circleScaleLinear := by
  intro z w h
  rw [circleScaleLinear_apply, circleScaleLinear_apply] at h
  have h1 : z.re / 8 = w.re / 8 := congrFun (congrArg Prod.fst h) 0
  have h2 : z.im / 8 = w.im / 8 := congrFun (congrArg Prod.snd h) 0
  exact Complex.ext (by linarith) (by linarith)

/-- The affine scaling map is injective. -/
theorem injective_circleScale : Function.Injective circleScale := by
  intro z w h
  have h1 : z.re / 8 = w.re / 8 := congrFun (congrArg Prod.fst h) 0
  have h2 : 1 / 2 + z.im / 8 = 1 / 2 + w.im / 8 := congrFun (congrArg Prod.snd h) 0
  exact Complex.ext (by linarith) (by linarith)

/-- The embedding of the unit circle of the complex plane, charted over the half-line, onto the
circle of radius `1/8` about `(0, 1/2)`: the point `z` goes to `(re z / 8, 1/2 + im z / 8)`. -/
noncomputable def circleEmbedding (y : Manifold.OverHalfSpace 1 Circle) :
    (Fin 1 → ℝ) × (Fin 1 → ℝ) :=
  circleScale (((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y : Circle) : ℂ)

/-- The embedding of the circle is smooth. -/
theorem contMDiff_circleEmbedding :
    ContMDiff (𝓡∂ 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) ∞ circleEmbedding :=
  contDiff_circleScale.contMDiff.comp
    (Manifold.contMDiff_circle_coe.comp
      (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm.contMDiff)

/-- The embedding of the circle is injective. -/
theorem injective_circleEmbedding : Function.Injective circleEmbedding := fun _ _ h =>
  (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm.injective
    (Subtype.ext (injective_circleScale h))

/-- The differential of the embedding of the circle: the differential of the inclusion of the
circle in the complex plane, followed by the scaling. -/
theorem mfderiv_circleEmbedding (y : Manifold.OverHalfSpace 1 Circle)
    (v : TangentSpace (𝓡∂ 1) y) :
    mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) circleEmbedding y v =
      circleScaleLinear (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ))
        ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y)
        (mfderiv (𝓡∂ 1) (𝓡 1) (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y v)) := by
  have hΦ : MDifferentiableAt (𝓡∂ 1) (𝓡 1)
      (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y :=
    (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm.contMDiff.mdifferentiableAt (by simp)
  have hc : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ))
      ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y) :=
    (Manifold.contMDiff_circle_coe (n := 1)).mdifferentiableAt one_ne_zero
  have hs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) circleScale
      (((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y : Circle) : ℂ) :=
    (hasFDerivAt_circleScale _).differentiableAt.mdifferentiableAt
  have h1 : mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) circleEmbedding y =
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) circleScale
        (((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y : Circle) : ℂ)).comp
        (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℂ) ((fun z : Circle => (z : ℂ)) ∘
          (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm) y) :=
    mfderiv_comp y hs (hc.comp y hΦ)
  have h2 : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℂ) ((fun z : Circle => (z : ℂ)) ∘
      (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm) y =
      (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ))
        ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y)).comp
        (mfderiv (𝓡∂ 1) (𝓡 1) (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y) :=
    mfderiv_comp y hc hΦ
  rw [h1, h2, mfderiv_eq_fderiv, (hasFDerivAt_circleScale _).fderiv]
  rfl

/-- The differential at a point of the identity map from the circle charted over the half-line
to the circle is a linear isomorphism which carries the orientation to the counterclockwise
one. -/
theorem exists_linearEquiv_mfderiv_symm (y : Manifold.OverHalfSpace 1 Circle) :
    ∃ A : TangentSpace (𝓡∂ 1) y ≃ₗ[ℝ]
        TangentSpace (𝓡 1) ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y),
      (∀ v, A v =
        mfderiv (𝓡∂ 1) (𝓡 1) (Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y v) ∧
      Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) A
        ((Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation).toFun y) =
        Surface.circleOrientation.toFun
          ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y) := by
  obtain ⟨A, hA, hAo⟩ := Manifold.ModelChange.preserves_equiv_symm
    (Manifold.contMDiffOn_expChart 1 1) (Manifold.contMDiffOn_expChart_symm 1 1)
    Surface.circleOrientation y
  refine ⟨A, hA, ?_⟩
  have hc : finCongr A.finrank_eq = Equiv.refl _ := Equiv.ext fun i => Fin.ext rfl
  rw [hc] at hAo
  refine Eq.trans ?_ hAo
  exact (DFunLike.congr_fun (Orientation.reindex_refl (R := ℝ)
    (M := TangentSpace (𝓡 1) ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y))
    (ι := Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))))) _).symm

/-- The differentials of the embedding of the circle are injective. -/
theorem injective_mfderiv_circleEmbedding (y : Manifold.OverHalfSpace 1 Circle) :
    Function.Injective
      (mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) circleEmbedding y) := by
  obtain ⟨A, hA, -⟩ := exists_linearEquiv_mfderiv_symm y
  intro v w h
  rw [mfderiv_circleEmbedding, mfderiv_circleEmbedding, ← hA, ← hA] at h
  exact A.injective (injective_mfderiv_circle_coe _ (injective_circleScaleLinear h))

/-- The image of the embedding of the circle is the circle of radius `1/8` about `(0, 1/2)`. -/
theorem range_circleEmbedding :
    Set.range (fun y : Manifold.OverHalfSpace 1 Circle =>
      (((circleEmbedding y).1, (circleEmbedding y).2, ExtSimplex.vertex 0) : Total 1 1 0)) =
      circleSet := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    let z : ℂ := ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y : Circle)
    have hz : z.re * z.re + z.im * z.im = 1 := by
      have h := Circle.normSq_coe ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y)
      rwa [Complex.normSq_apply] at h
    show (z.re / 8) ^ 2 + (1 / 2 + z.im / 8 - 1 / 2) ^ 2 = 1 / 64
    linear_combination (1 / 64) * hz
  · intro hx
    have hx' : x.1 0 ^ 2 + (x.2.1 0 - 1 / 2) ^ 2 = 1 / 64 := hx
    have hz : (⟨8 * x.1 0, 8 * (x.2.1 0 - 1 / 2)⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := by
      refine mem_sphere_zero_iff_norm.2 ?_
      rw [Complex.norm_eq_sqrt_sq_add_sq]
      have h1 : (8 * x.1 0) ^ 2 + (8 * (x.2.1 0 - 1 / 2)) ^ 2 = 1 := by
        linear_combination 64 * hx'
      rw [h1, Real.sqrt_one]
    refine ⟨Manifold.OverHalfSpace.diffeomorph 1 Circle ∞
      (Subtype.mk (⟨8 * x.1 0, 8 * (x.2.1 0 - 1 / 2)⟩ : ℂ) hz : Circle), ?_⟩
    refine Prod.ext (funext fun i => ?_)
      (Prod.ext (funext fun i => ?_) (ExtSimplex.eq_vertex_zero _).symm)
    · rw [Fin.fin_one_eq_zero i]
      show 8 * x.1 0 / 8 = x.1 0
      ring
    · rw [Fin.fin_one_eq_zero i]
      show 1 / 2 + 8 * (x.2.1 0 - 1 / 2) / 8 = x.2.1 0
      ring

/-- At every point of the circle charted over the half-line there is a positive basis of the
tangent line whose vector goes, under the differential of the embedding, to the position vector
turned counterclockwise by a right angle. -/
theorem exists_basis_mfderiv_circleEmbedding (y : Manifold.OverHalfSpace 1 Circle) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡∂ 1) y),
      b.orientation =
        (Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation).toFun y ∧
      ∀ i, mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) circleEmbedding y (b i) =
        (fun _ => -(((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y : Circle) : ℂ).im / 8,
          fun _ =>
            (((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y : Circle) : ℂ).re / 8) := by
  obtain ⟨A, hA, hAo⟩ := exists_linearEquiv_mfderiv_symm y
  refine ⟨((Surface.circleFrame ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y)).reindex
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm)).map A.symm, ?_, fun i => ?_⟩
  · rw [Basis.orientation_map]
    show Orientation.map _ A.symm (Surface.circleOrientation.toFun
      ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y)) = _
    rw [← hAo, ← Orientation.map_symm]
    exact Equiv.symm_apply_apply _ _
  · rw [mfderiv_circleEmbedding, ← hA]
    simp only [Basis.map_apply, Basis.reindex_apply, LinearEquiv.apply_symm_apply,
      Surface.circleFrame_apply]
    rw [Surface.mfderiv_coe_circleTangent, circleScaleLinear_apply]
    refine Prod.ext (funext fun _ => ?_) (funext fun _ => ?_)
    · show (Complex.I * (((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y : Circle) : ℂ)).re
        / 8 = _
      simp
    · show (Complex.I * (((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y : Circle) : ℂ)).im
        / 8 = _
      simp

/-- The points of the image of the embedding lie on the circle. -/
theorem circleEmbedding_mem (y : Manifold.OverHalfSpace 1 Circle) :
    (((circleEmbedding y).1, (circleEmbedding y).2, ExtSimplex.vertex 0) : Total 1 1 0) ∈
      circleSet := by
  rw [← range_circleEmbedding]
  exact Set.mem_range_self y

/-- A point of the circle, a vector orthogonal to the radius through it on which the framing
form takes the value `1`, and the vector of the standard frame of the line form a triple of the
graph of the framed circle. -/
theorem mem_graph_circle {x : Total 1 1 0} (hx : x ∈ circleSet) {u : (Fin 1 → ℝ) × (Fin 1 → ℝ)}
    (hu : x.1 0 * u.1 0 + (x.2.1 0 - 1 / 2) * u.2 0 = 0)
    (hfr : 64 * (x.1 0 * u.2 0 - (x.2.1 0 - 1 / 2) * u.1 0) = 1) (i : Fin 1) :
    ((x.toInf, (extendZero 1 u.1, u.2)),
      (⟨PUnit.unit, EuclideanSpace.basisFun (Fin 1) ℝ i⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin 1))
          (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))))) ∈ PBordStrGamma.circle.1.2 0 := by
  refine ⟨⟨(x, u), hx, (mem_verticalSpace_circleSet hx u).2 hu⟩, Prod.ext rfl ?_⟩
  show StrSimplex.circle.total _ = _
  rw [StrSimplex.circle_total]
  congr 1
  ext j
  rw [circleFraming_apply, Subsingleton.elim i j]
  simpa using hfr

/-- At every point of the circle charted over the half-line there is a positive basis of the
tangent line whose vector the framing of the circle sends to the vector `1` of the standard
frame of the line: the point, the image of the vector under the differential of the embedding
and the vector of the frame form a triple of the graph of the framed circle. -/
theorem exists_basis_mem_graph_circle (y : Manifold.OverHalfSpace 1 Circle) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡∂ 1) y),
      b.orientation =
        (Manifold.OverHalfSpace.orientation 1 Surface.circleOrientation).toFun y ∧
      ∀ i, ((Total.toInf ((circleEmbedding y).1, (circleEmbedding y).2, ExtSimplex.vertex 0),
          (extendZero 1
            (mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) circleEmbedding y (b i)).1,
            (mfderiv (𝓡∂ 1) 𝓘(ℝ, (Fin 1 → ℝ) × (Fin 1 → ℝ)) circleEmbedding y (b i)).2)),
          (⟨PUnit.unit, EuclideanSpace.basisFun (Fin 1) ℝ
              (Fin.cast finrank_euclideanSpace_fin i)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 1))
              (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))))) ∈
        PBordStrGamma.circle.1.2 0 := by
  obtain ⟨b, hb, hd⟩ := exists_basis_mfderiv_circleEmbedding y
  refine ⟨b, hb, fun i => ?_⟩
  have hx := circleEmbedding_mem y
  have hz : (((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y : Circle) : ℂ).re *
      (((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y : Circle) : ℂ).re +
      (((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y : Circle) : ℂ).im *
      (((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y : Circle) : ℂ).im = 1 := by
    have h := Circle.normSq_coe ((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y)
    rwa [Complex.normSq_apply] at h
  have key : ∀ u : (Fin 1 → ℝ) × (Fin 1 → ℝ),
      u = (fun _ => -(((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y : Circle) : ℂ).im / 8,
        fun _ => (((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y : Circle) : ℂ).re / 8) →
      ((Total.toInf ((circleEmbedding y).1, (circleEmbedding y).2, ExtSimplex.vertex 0),
          (extendZero 1 u.1, u.2)),
        (⟨PUnit.unit, EuclideanSpace.basisFun (Fin 1) ℝ
            (Fin.cast finrank_euclideanSpace_fin i)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 1))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))))) ∈
        PBordStrGamma.circle.1.2 0 := by
    rintro u rfl
    set z : ℂ := (((Manifold.OverHalfSpace.diffeomorph 1 Circle ∞).symm y : Circle) : ℂ)
    refine mem_graph_circle hx ?_ ?_ _
    · show z.re / 8 * (-z.im / 8) + (1 / 2 + z.im / 8 - 1 / 2) * (z.re / 8) = 0
      ring
    · show 64 * (z.re / 8 * (z.re / 8) - (1 / 2 + z.im / 8 - 1 / 2) * (-z.im / 8)) = 1
      linear_combination hz
  exact key _ (hd i)

/-! ### The graph of a structured bordism over a point -/

section Graph

variable {r n d l m : ℕ} {k : Fin d → ℕ}
variable {X : Type} [TopologicalSpace X] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E]

/-- The inclusion of `ℝ^r × ℝ^d` into `ℝ^∞ × ℝ^d`, extending vectors of `ℝ^r` by zero, as a
linear map. -/
def extendZeroProd (r d : ℕ) :
    ((Fin r → ℝ) × (Fin d → ℝ)) →ₗ[ℝ] ((ℕ → ℝ) × (Fin d → ℝ)) where
  toFun u := (extendZero r u.1, u.2)
  map_add' u v := by
    refine Prod.ext (funext fun i => ?_) rfl
    by_cases h : i < r <;> simp [extendZero, h]
  map_smul' c u := by
    refine Prod.ext (funext fun i => ?_) rfl
    by_cases h : i < r <;> simp [extendZero, h]

/-- Extending by zero is injective. -/
theorem extendZeroProd_injective (r d : ℕ) : Function.Injective (extendZeroProd r d) :=
  fun _ _ h => Prod.ext
    (extendZero_injective r (congrArg (fun w : (ℕ → ℝ) × (Fin d → ℝ) => w.1) h))
    (congrArg (fun w : (ℕ → ℝ) × (Fin d → ℝ) => w.2) h)

/-- Over a point of its manifold, the graph of a structured simplex is the graph of a linear
isomorphism: there are a point `y` of `X`, a subspace `V` of `ℝ^∞ × ℝ^d`, the vertical tangent
space at the point, and a linear isomorphism `T` from `V` onto the fibre of `E` over `y` such
that the triples of the graph at that point are the `(x, u, T u)` with `u` in `V`. -/
theorem StrSimplex.exists_linearEquiv_graphInf (σ : StrSimplex F E r n d k l) {x : TotalInf d l}
    (hx : x ∈ GraphInf.support F E σ.graphInf) :
    ∃ (y : X) (V : Submodule ℝ ((ℕ → ℝ) × (Fin d → ℝ))) (T : V ≃ₗ[ℝ] E y),
      ∀ (u : (ℕ → ℝ) × (Fin d → ℝ)) (z : TotalSpace F E),
        ((x, u), z) ∈ σ.graphInf ↔ ∃ hu : u ∈ V, z = TotalSpace.mk' F y (T ⟨u, hu⟩) := by
  obtain ⟨z₀, ⟨q₀, rfl⟩, rfl⟩ := hx
  let x₀ : σ.M := ⟨q₀.1.1, q₀.2.1⟩
  let ι : verticalSpace σ.M x₀ →ₗ[ℝ] ((ℕ → ℝ) × (Fin d → ℝ)) :=
    (extendZeroProd r d).comp (verticalSpace σ.M x₀).subtype
  have hι : Function.Injective ι :=
    (extendZeroProd_injective r d).comp (Submodule.subtype_injective _)
  let e : verticalSpace σ.M x₀ ≃ₗ[ℝ] LinearMap.range ι := LinearEquiv.ofInjective ι hι
  refine ⟨σ.base x₀, LinearMap.range ι, e.symm.trans (σ.triv x₀), fun u z => ?_⟩
  constructor
  · rintro ⟨q, hq⟩
    have h1 : q.1.1.toInf = q₀.1.1.toInf := congrArg (fun y => y.1.1) hq
    have h2 : (extendZero r q.1.2.1, q.1.2.2) = u := congrArg (fun y => y.1.2) hq
    have h3 : σ.total q = z := congrArg Prod.snd hq
    have hx' : q.1.1 = q₀.1.1 := Total.toInf_injective h1
    obtain ⟨⟨xq, vq⟩, hqM, hqv⟩ := q
    simp only at hx'
    subst hx'
    have hu : u ∈ LinearMap.range ι := ⟨⟨vq, hqv⟩, h2⟩
    refine ⟨hu, ?_⟩
    rw [← h3]
    have he : e.symm ⟨u, hu⟩ = ⟨vq, hqv⟩ := by
      rw [LinearEquiv.symm_apply_eq]
      exact Subtype.ext h2.symm
    show σ.total _ = TotalSpace.mk' F (σ.base x₀) ((σ.triv x₀) (e.symm ⟨u, hu⟩))
    rw [he]
    rfl
  · rintro ⟨hu, rfl⟩
    obtain ⟨v, hv⟩ := hu
    refine ⟨⟨(q₀.1.1, v.1), q₀.2.1, v.2⟩, Prod.ext (Prod.ext rfl hv) ?_⟩
    have he : e.symm ⟨u, ⟨v, hv⟩⟩ = v := by
      rw [LinearEquiv.symm_apply_eq]
      exact Subtype.ext hv.symm
    show σ.total _ = TotalSpace.mk' F (σ.base x₀) ((σ.triv x₀) (e.symm ⟨u, ⟨v, hv⟩⟩))
    rw [he]
    rfl

/-- Over a point of the manifold of an entry of a tuple of structured bordisms, the entry, a
subset of the graph space, is the graph of a linear isomorphism from a subspace of `ℝ^∞ × ℝ^d`
onto a fibre of `E`. -/
theorem StableStrTuple.exists_linearEquiv_graph (p : StableStrTuple F E n d m k l) (β : Fin m)
    {x : TotalInf d l} (hx : x ∈ GraphInf.support F E (p.1.2 β)) :
    ∃ (y : X) (V : Submodule ℝ ((ℕ → ℝ) × (Fin d → ℝ))) (T : V ≃ₗ[ℝ] E y),
      ∀ (u : (ℕ → ℝ) × (Fin d → ℝ)) (z : TotalSpace F E),
        ((x, u), z) ∈ p.1.2 β ↔ ∃ hu : u ∈ V, z = TotalSpace.mk' F y (T ⟨u, hu⟩) := by
  obtain ⟨r, hr⟩ := p.2.1
  obtain ⟨σ, -, hσ⟩ := hr β
  rw [← hσ] at hx ⊢
  exact σ.exists_linearEquiv_graphInf hx

/-- The entries of a tuple of structured bordisms are linear in the tangent vector: if the
vectors `u i` at a point `x` go to the vectors `e i` of the fibre over `y`, then a linear
combination of the `u i` goes to the same linear combination of the `e i`. -/
theorem StableStrTuple.sum_smul_mem_graph (p : StableStrTuple F E n d m k l) (β : Fin m)
    {ι : Type*} [Fintype ι] [Nonempty ι] {x : TotalInf d l} {u : ι → (ℕ → ℝ) × (Fin d → ℝ)}
    {y : X} {e : ι → E y} (h : ∀ i, ((x, u i), TotalSpace.mk' F y (e i)) ∈ p.1.2 β)
    (a : ι → ℝ) :
    ((x, ∑ i, a i • u i), TotalSpace.mk' F y (∑ i, a i • e i)) ∈ p.1.2 β := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hx : x ∈ GraphInf.support F E (p.1.2 β) := ⟨_, h i₀, rfl⟩
  obtain ⟨y₀, V, T, hG⟩ := p.exists_linearEquiv_graph β hx
  have hy : y = y₀ := by
    obtain ⟨_, h0⟩ := (hG _ _).1 (h i₀)
    exact congrArg TotalSpace.proj h0
  subst hy
  have hu : ∀ i, u i ∈ V := fun i => ((hG _ _).1 (h i)).1
  have he : ∀ i, e i = T ⟨u i, hu i⟩ := fun i => by
    obtain ⟨_, h0⟩ := (hG _ _).1 (h i)
    exact eq_of_heq (TotalSpace.mk.inj h0).2
  have hsum : ∑ i, a i • u i ∈ V := Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hu i)
  refine (hG _ _).2 ⟨hsum, ?_⟩
  have hT : (⟨∑ i, a i • u i, hsum⟩ : V) = ∑ i, a i • (⟨u i, hu i⟩ : V) :=
    Subtype.ext (by simp)
  rw [hT, map_sum]
  simp only [map_smul, ← he]

end Graph

/-! ### Embeddings of closed manifolds as structured bordisms

What the tests of closed oriented manifolds need beyond the circle: a map into a compact manifold
is smooth when its composite with an embedding is; the graph of a structured simplex is linear
over each point; embeddings into `ℝ^r × ℝ^n` may be moved to `ℝ^R × ℝ^n` for `R ≥ r`; and two
frames of one rotation orbit orient a tangent space in the same way. -/

section Embeddings

open Set Function
open scoped Topology

section Factor

variable {n : ℕ} [NeZero n] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace n) M']
  [IsManifold (𝓡∂ n) ∞ M'] [CompactSpace M'] [BoundarylessManifold (𝓡∂ n) M']

/-- A map into a compact manifold without boundary is smooth as soon as its composite with a
smooth injective map with injective differentials into a vector space is smooth. -/
theorem contMDiff_of_comp_eq {j' : M' → V} (hj' : ContMDiff (𝓡∂ n) 𝓘(ℝ, V) ∞ j')
    (hinj : Injective j') (hd : ∀ m', Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, V) j' m'))
    {g : M → V} (hg : ContMDiff (𝓡∂ n) 𝓘(ℝ, V) ∞ g) {Φ : M → M'}
    (hΦ : ∀ m, j' (Φ m) = g m) : ContMDiff (𝓡∂ n) (𝓡∂ n) ∞ Φ := by
  have hemb : Topology.IsClosedEmbedding j' := hj'.continuous.isClosedEmbedding hinj
  have hcomp : j' ∘ Φ = g := funext hΦ
  have hΦc : Continuous Φ :=
    hemb.isEmbedding.continuous_iff.2 (hcomp ▸ hg.continuous)
  intro m
  obtain ⟨ρ, hρ⟩ := (mfderiv (𝓡∂ n) 𝓘(ℝ, V) j' (Φ m)).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (hd (Φ m)))
  let ρc : V →L[ℝ] EuclideanSpace ℝ (Fin n) := LinearMap.toContinuousLinearMap ρ
  have hf : ContMDiff (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (ρc ∘ j') :=
    ρc.contMDiff.comp hj'
  have hder : mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ρc ∘ j') (Φ m) =
      ρc.comp (mfderiv (𝓡∂ n) 𝓘(ℝ, V) j' (Φ m)) := by
    rw [mfderiv_comp (Φ m) ((ρc.contMDiffAt (n := ∞)).mdifferentiableAt (by simp))
      ((hj' (Φ m)).mdifferentiableAt (by simp))]
    rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  have hid : ∀ v, mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ρc ∘ j') (Φ m) v = v := by
    intro v
    rw [hder]
    exact LinearMap.congr_fun hρ v
  have hbij : Bijective (mfderiv (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (ρc ∘ j') (Φ m)) :=
    ⟨fun v w hvw => by rw [← hid v, ← hid w, hvw], fun v => ⟨v, hid v⟩⟩
  have hloc : IsLocalDiffeomorphAt (𝓡∂ n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (ρc ∘ j') (Φ m) :=
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      (BoundarylessManifold.isInteriorPoint) (Filter.Eventually.of_forall fun y => hf y) hbij
  have hev : Φ =ᶠ[𝓝 m] hloc.localInverse ∘ (ρc ∘ g) := by
    filter_upwards [(hΦc.tendsto m).eventually hloc.localInverse_eventuallyEq_left] with m₁ h₁
    have h₂ : hloc.localInverse (ρc (j' (Φ m₁))) = Φ m₁ := h₁
    rw [hΦ m₁] at h₂
    exact h₂.symm
  have hψ : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ n) ∞ hloc.localInverse
      ((ρc ∘ g) m) := by
    have h := hloc.localInverse_contMDiffAt
    have h₂ : (ρc ∘ j') (Φ m) = (ρc ∘ g) m := congrArg ρc (hΦ m)
    rwa [h₂] at h
  exact (hψ.comp m (ρc.contMDiff.comp hg m)).congr_of_eventuallyEq hev

end Factor

section GraphLinear

variable {r d l : ℕ}

variable {n : ℕ} {k : Fin d → ℕ} {X : Type} [TopologicalSpace X] {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {E : X → Type}
  [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [FiberBundle F E] [VectorBundle ℝ F E]

/-- A point of the graph of a structured simplex lies over a point of its manifold. -/
theorem StrSimplex.exists_toInf_eq_of_mem_graphInf (σ : StrSimplex F E r n d k l)
    {z : GraphInf F E d l} (hz : z ∈ σ.graphInf) : ∃ x : σ.M, x.1.toInf = z.1.1 := by
  obtain ⟨q, rfl⟩ := hz
  exact ⟨⟨q.1.1, q.2.1⟩, rfl⟩

/-- The points of the graph of a structured simplex over a point `x` of its manifold are given
by the vertical tangent vectors at `x` and their images under the structure. -/
theorem StrSimplex.exists_of_mem_graphInf (σ : StrSimplex F E r n d k l) (x : σ.M)
    {w : (ℕ → ℝ) × (Fin d → ℝ)} {t : TotalSpace F E}
    (hz : ((x.1.toInf, w), t) ∈ σ.graphInf) :
    ∃ u : verticalSpace σ.M x, extendZeroProd r d u.1 = w ∧
      TotalSpace.mk' F (σ.base x) (σ.triv x u) = t := by
  obtain ⟨⟨⟨pt, vec⟩, hpt, hvec⟩, hq⟩ := hz
  have h1 : Total.toInf pt = x.1.toInf := congrArg (fun y => y.1.1) hq
  have h2 : (extendZero r vec.1, vec.2) = w := congrArg (fun y => y.1.2) hq
  have h3 : TotalSpace.mk' F (σ.base ⟨pt, hpt⟩) (σ.triv ⟨pt, hpt⟩ ⟨vec, hvec⟩) = t :=
    congrArg Prod.snd hq
  obtain rfl : (⟨pt, hpt⟩ : σ.M) = x := Subtype.ext (Total.toInf_injective h1)
  exact ⟨⟨vec, hvec⟩, h2, h3⟩

/-- The structure of a structured simplex is linear on each vertical tangent space: when
vectors `w i` over a point are combinations, with coefficients `P`, of vectors `w' i`, and the
graph sends the `w i` to vectors `e i` and the `w' i` to vectors `e' i` of one fibre, the `e i`
are the same combinations of the `e' i`. -/
theorem StrSimplex.eq_sum_smul_of_mem_graphInf (σ : StrSimplex F E r n d k l) {ι : Type*}
    [Fintype ι] {y : TotalInf d l} {w w' : ι → (ℕ → ℝ) × (Fin d → ℝ)} {ξ : X} {e e' : ι → E ξ}
    (hw : ∀ i, ((y, w i), (⟨ξ, e i⟩ : TotalSpace F E)) ∈ σ.graphInf)
    (hw' : ∀ i, ((y, w' i), (⟨ξ, e' i⟩ : TotalSpace F E)) ∈ σ.graphInf)
    (P : Matrix ι ι ℝ) (hP : ∀ i, w i = ∑ k, P k i • w' k) (i : ι) :
    e i = ∑ k, P k i • e' k := by
  obtain ⟨x, rfl⟩ := σ.exists_toInf_eq_of_mem_graphInf (hw i)
  choose u hu hue using fun i => σ.exists_of_mem_graphInf x (hw i)
  choose u' hu' hue' using fun i => σ.exists_of_mem_graphInf x (hw' i)
  obtain rfl : σ.base x = ξ := congrArg TotalSpace.proj (hue i)
  have he : ∀ i, σ.triv x (u i) = e i := fun i => TotalSpace.mk_inj.1 (hue i)
  have he' : ∀ i, σ.triv x (u' i) = e' i := fun i => TotalSpace.mk_inj.1 (hue' i)
  have hu'' : u i = ∑ k, P k i • u' k := by
    refine Subtype.ext (extendZeroProd_injective r d ?_)
    rw [hu, hP, Submodule.coe_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Submodule.coe_smul, map_smul, hu']
  rw [← he, hu'', map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, he']

/-- Two points of the graph of a structured simplex over the same point of its manifold lie in
the same fibre of the bundle. -/
theorem StrSimplex.proj_eq_of_mem_graphInf (σ : StrSimplex F E r n d k l) {y : TotalInf d l}
    {w w' : (ℕ → ℝ) × (Fin d → ℝ)} {t t' : TotalSpace F E}
    (h : ((y, w), t) ∈ σ.graphInf) (h' : ((y, w'), t') ∈ σ.graphInf) : t.proj = t'.proj := by
  obtain ⟨x, rfl⟩ := σ.exists_toInf_eq_of_mem_graphInf h
  obtain ⟨u, -, rfl⟩ := σ.exists_of_mem_graphInf x h
  obtain ⟨u', -, rfl⟩ := σ.exists_of_mem_graphInf x h'
  rfl

end GraphLinear

section Pad

/-- The map `ℝ^r → ℝ^R` that keeps the coordinates with index below `R` and fills up with
zeros. -/
def padCLM (r R : ℕ) : (Fin r → ℝ) →L[ℝ] (Fin R → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin R =>
    if h : (i : ℕ) < r then ContinuousLinearMap.proj (⟨i, h⟩ : Fin r) else 0

/-- Filling up with zeros to `ℝ^R` and then to `ℝ^∞` is filling up with zeros to `ℝ^∞`. -/
theorem extendZero_padCLM {r R : ℕ} (h : r ≤ R) (v : Fin r → ℝ) :
    extendZero R (padCLM r R v) = extendZero r v := by
  funext i
  by_cases hi : i < R
  · by_cases hr : i < r <;> simp [extendZero, padCLM, hi, hr]
  · have hr : ¬ i < r := fun hr => hi (lt_of_lt_of_le hr h)
    simp [extendZero, hi, hr]

/-- The map `ℝ^r × ℝ^n → ℝ^R × ℝ^n` that fills up the first factor with zeros. -/
def padProd (r R n : ℕ) : ((Fin r → ℝ) × (Fin n → ℝ)) →L[ℝ] ((Fin R → ℝ) × (Fin n → ℝ)) :=
  (padCLM r R).prodMap (ContinuousLinearMap.id ℝ (Fin n → ℝ))

/-- Filling up with zeros to `ℝ^R × ℝ^n` and then to `ℝ^∞ × ℝ^n` is filling up with zeros to
`ℝ^∞ × ℝ^n`. -/
theorem extendZeroProd_padProd {r R : ℕ} (h : r ≤ R) (n : ℕ) (u : (Fin r → ℝ) × (Fin n → ℝ)) :
    extendZeroProd R n (padProd r R n u) = extendZeroProd r n u :=
  Prod.ext (extendZero_padCLM h u.1) rfl

/-- Filling up with zeros is injective. -/
theorem padProd_injective {r R : ℕ} (h : r ≤ R) (n : ℕ) : Injective (padProd r R n) :=
  fun u u' huu' => extendZeroProd_injective r n (by
    rw [← extendZeroProd_padProd h, ← extendZeroProd_padProd h, huu'])

/-- The point of `ℝ^∞ × ℝ^n × |Δ^0|_e` given by a point of `ℝ^r × ℝ^n` does not change when
the first factor is filled up with zeros. -/
theorem toInf_padProd {r R : ℕ} (h : r ≤ R) (n : ℕ) (u : (Fin r → ℝ) × (Fin n → ℝ))
    (s : ExtSimplex 0) :
    Total.toInf ((padProd r R n u).1, (padProd r R n u).2, s) = Total.toInf (u.1, u.2, s) :=
  Prod.ext (extendZero_padCLM h u.1) rfl

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]

/-- The differential of a map to `ℝ^r × ℝ^n` followed by filling up with zeros. -/
theorem mfderiv_padProd_comp {r : ℕ} (R : ℕ) {j : M → (Fin r → ℝ) × (Fin n → ℝ)} {m : M}
    (hj : MDifferentiableAt (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m)
    (v : TangentSpace (𝓡∂ n) m) :
    mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin R → ℝ) × (Fin n → ℝ)) (padProd r R n ∘ j) m v =
      padProd r R n (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m v) := by
  rw [mfderiv_comp m (((padProd r R n).contMDiffAt (n := ∞)).mdifferentiableAt (by simp)) hj]
  rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
  rfl

end Pad

section Frames

variable {r₀ n : ℕ} [NeZero n] {k : Fin n → ℕ} {l : ℕ} {X P : Type} [TopologicalSpace X]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- Two frames of one rotation orbit that the structure of a structured simplex assigns to
bases of tangent vectors at one point give these bases the same orientation.  Here `Λ` carries
the vectors of a space `V'` to vectors of `ℝ^∞ × ℝ^n`, the basis `b` of `V` is carried to `V'`
by an isomorphism `A`, and the graph sends the images of the vectors of `b` to the frame `φ q`
and those of the basis `b'` of `V'` to the frame `φ q'`. -/
theorem StrSimplex.orientation_map_eq_of_mem_graphInf
    (σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r₀ n n k l) {φ : P → OrthonormalFrameB n E}
    (hφ : ∀ q q', (φ q).proj = (φ q').proj → ∃ g : Matrix.orthogonalGroup (Fin n) ℝ,
      (g : Matrix (Fin n) (Fin n) ℝ).det = 1 ∧ φ q' = g • φ q)
    {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V'] [Module ℝ V']
    (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ V)
    (b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ V')
    (A : V ≃ₗ[ℝ] V') (Λ : V' →ₗ[ℝ] (ℕ → ℝ) × (Fin n → ℝ)) {y : TotalInf n l} {q q' : P}
    (hfr : ∀ i, ((y, Λ (A (b i))),
      (⟨(φ q).proj, (φ q).basis (Fin.cast finrank_euclideanSpace_fin i)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ σ.graphInf)
    (hfr' : ∀ i, ((y, Λ (b' i)),
      (⟨(φ q').proj, (φ q').basis (Fin.cast finrank_euclideanSpace_fin i)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ σ.graphInf) :
    (b.map A).orientation = b'.orientation := by
  classical
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  let ce : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) ≃ Fin n := finCongr hn
  let P : Matrix (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))))
    (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ := b'.toMatrix (b.map A)
  have hP : ∀ i, Λ (A (b i)) = ∑ k, P k i • Λ (b' k) := by
    intro i
    have h1 : A (b i) = ∑ k, P k i • b' k := by
      have h := b'.sum_toMatrix_smul_self (b.map A) i
      rw [Basis.map_apply] at h
      exact h.symm
    rw [h1, map_sum]
    exact Finset.sum_congr rfl fun k _ => map_smul _ _ _
  have i₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    ⟨0, by rw [hn]; exact Nat.pos_of_ne_zero (NeZero.ne n)⟩
  have hproj : (φ q).proj = (φ q').proj := σ.proj_eq_of_mem_graphInf (hfr i₀) (hfr' i₀)
  obtain ⟨g, hg1, hgq⟩ := hφ q q' hproj
  rw [hgq] at hfr'
  have key : ∀ i, (φ q).basis (ce i) = ∑ k, P k i • rotateBasis g (φ q).basis (ce k) :=
    σ.eq_sum_smul_of_mem_graphInf (ξ := (φ q).proj) (e := fun i => (φ q).basis (ce i))
      (e' := fun i => rotateBasis g (φ q).basis (ce i)) hfr hfr' P hP
  have hQ : ∀ a : Fin n, (fun l₀ : Fin n => if a = l₀ then (1 : ℝ) else 0) =
      fun l₀ => ∑ j, (g : Matrix (Fin n) (Fin n) ℝ) j l₀ * P (ce.symm j) (ce.symm a) := by
    intro a
    refine eq_of_sum_smul_eq (φ q).basis ?_
    have h1 := key (ce.symm a)
    rw [Equiv.apply_symm_apply] at h1
    have h2 : ∑ k, P k (ce.symm a) • rotateBasis g (φ q).basis (ce k) =
        ∑ j, P (ce.symm j) (ce.symm a) • rotateBasis g (φ q).basis j :=
      Fintype.sum_equiv ce _ _ fun k => by rw [Equiv.symm_apply_apply]
    rw [h2, sum_smul_rotateBasis] at h1
    rw [← h1]
    simp
  have hmul : (g : Matrix (Fin n) (Fin n) ℝ).transpose * P.submatrix ce.symm ce.symm = 1 := by
    ext l₀ a
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h := congrFun (hQ a) l₀
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
    rw [← h]
    simp [eq_comm]
  have hdet : P.det = 1 := by
    have h := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_transpose, hg1, one_mul, Matrix.det_one,
      Matrix.det_submatrix_equiv_self] at h
    exact h
  refine ((Basis.orientation_eq_iff_det_pos _ _).2 ?_).symm
  rw [Basis.det_apply]
  have : (b'.toMatrix (b.map A)).det = 1 := hdet
  rw [this]
  exact one_pos

end Frames

section Vertex

variable {n : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The graph of a vertex of the level `(1, …, 1)` of the structured bordisms is the graph of
a structured simplex embedded in some `ℝ^r × ℝ^n`. -/
theorem PBordStrGamma.exists_strSimplex_graphInf_eq
    (p : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj
      (op fun _ : Fin n => SimplexCategory.mk 1)) _⦋0⦌) :
    ∃ (r₀ : ℕ) (σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r₀ n n (fun _ => 1) 0),
      σ.graphInf = p.1.2 0 := by
  obtain ⟨r₀, hσ⟩ :=
    (p : StableStrTuple (EuclideanSpace ℝ (Fin n)) E n n 1 (fun _ => 1) 0).2.1
  obtain ⟨σ, -, hσG⟩ := hσ 0
  exact ⟨r₀, σ, hσG⟩

end Vertex

/-- The standard frame of the line over a point is one orbit of the rotation group. -/
theorem exists_rotate_eq_standardFrame (q q' : PUnit)
    (_ : (Bundle.OrthonormalFrameB.mk (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
        PUnit.unit (EuclideanSpace.basisFun (Fin 1) ℝ)).proj =
      (Bundle.OrthonormalFrameB.mk (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
        PUnit.unit (EuclideanSpace.basisFun (Fin 1) ℝ)).proj) :
    ∃ g : Matrix.orthogonalGroup (Fin 1) ℝ, (g : Matrix (Fin 1) (Fin 1) ℝ).det = 1 ∧
      (fun _ : PUnit => Bundle.OrthonormalFrameB.mk
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) PUnit.unit
        (EuclideanSpace.basisFun (Fin 1) ℝ)) q' =
      g • ((fun _ : PUnit => Bundle.OrthonormalFrameB.mk
        (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) PUnit.unit
        (EuclideanSpace.basisFun (Fin 1) ℝ)) q) :=
  ⟨1, Matrix.det_one, (one_smul _ _).symm⟩

end Embeddings

end HigherBord
