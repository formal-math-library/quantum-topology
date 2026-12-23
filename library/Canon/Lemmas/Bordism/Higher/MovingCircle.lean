import Canon.Lemmas.Bordism.Higher.CircleBordism
import Canon.Lemmas.Bordism.Higher.IntSimplex

/-!
# Circles moving over the extended one-simplex

A circle of radius `1/8` whose centre runs along a smooth bounded path of points of the line
`t = 1/2` of `ℝ² × ℝ` is an edge of the space of one-dimensional bordisms: a family over the
extended one-simplex, the time being the second barycentric coordinate.  A nowhere vanishing
continuous function of the position relative to the centre rescales its counterclockwise
framing.  Finitely many such circles that stay disjoint make an edge of the level `(1)` of the
value at `⟨1⟩` of the `Γ`-object of framed bordisms.

## Main definitions

* `HigherBord.CirclePath`: a path of centres, with bounds.
* `HigherBord.StrSimplex.movingCircle`: the moving circle with a rescaled framing.
* `HigherBord.CircleTriple`: the triples of the graph of a framed circle at given centre.
* `HigherBord.circlesEdge`: the edge made of finitely many disjoint moving circles.
-/

open scoped ContDiff Manifold Simplicial
open CategoryTheory Opposite Bundle

noncomputable section

namespace HigherBord

/-- A smooth bounded path in the plane, along which the centre of a circle moves. -/
structure CirclePath where
  /-- The first coordinate of the centre. -/
  fst : ℝ → ℝ
  /-- The second coordinate of the centre. -/
  snd : ℝ → ℝ
  contDiff_fst : ContDiff ℝ ∞ fst
  contDiff_snd : ContDiff ℝ ∞ snd
  abs_fst_le : ∀ t, |fst t| ≤ 1
  abs_snd_le : ∀ t, |snd t| ≤ 1

/-- A continuous function without zeros of the position relative to the centre of a circle,
by which a framing is rescaled. -/
structure CircleWeight where
  /-- The function. -/
  toFun : ℝ × ℝ → ℝ
  continuous : Continuous toFun
  ne_zero : ∀ q, toFun q ≠ 0

/-- The weight that changes nothing. -/
def CircleWeight.one : CircleWeight := ⟨fun _ => 1, continuous_const, fun _ => one_ne_zero⟩

variable (P : CirclePath) (w : CircleWeight)

/-- The circles of radius `1/8` about the points of the path, at the height `1/2`. -/
def movingCircleSet : Set (Total 2 1 1) :=
  {x | (x.1 0 - P.fst (x.2.2.1 1)) ^ 2 + (x.2.1 0 - 1 / 2) ^ 2 = 1 / 64 ∧
    x.1 1 = P.snd (x.2.2.1 1)}

/-- The three equations of a moving circle in the ambient vector space. -/
def movingCircleEquation (p : Ambient 2 1 1) : Fin 3 → ℝ :=
  ![(p.1 0 - P.fst (p.2.2 1)) ^ 2 + (p.2.1 0 - 1 / 2) ^ 2 - 1 / 64, p.1 1 - P.snd (p.2.2 1),
    p.2.2 0 + p.2.2 1 - 1]

variable {P}

/-- A point of a moving circle has a height between `3/8` and `5/8`. -/
theorem movingCircleSet_height {x : Total 2 1 1} (hx : x ∈ movingCircleSet P) :
    3 / 8 ≤ x.2.1 0 ∧ x.2.1 0 ≤ 5 / 8 := by
  have h := hx.1
  constructor <;>
    nlinarith [sq_nonneg (x.1 0 - P.fst (x.2.2.1 1)), sq_nonneg (x.2.1 0 - 1 / 2)]

variable (P) in
/-- A moving circle stays in a bounded part of the plane. -/
theorem isBounded_fst_movingCircleSet :
    Bornology.IsBounded (Prod.fst '' movingCircleSet P) := by
  refine (Metric.isBounded_closedBall (x := (0 : Fin 2 → ℝ)) (r := 3)).subset ?_
  rintro v ⟨x, ⟨h1, h2⟩, rfl⟩
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  obtain ⟨hc1, hc2⟩ := abs_le.1 (P.abs_fst_le (x.2.2.1 1))
  have hd := abs_le.1 (P.abs_snd_le (x.2.2.1 1))
  rw [Real.norm_eq_abs, abs_le]
  match i with
  | 0 => constructor <;> nlinarith [sq_nonneg (x.2.1 0 - 1 / 2)]
  | 1 => constructor <;> linarith

variable (P) in
/-- A moving circle is closed. -/
theorem isClosed_movingCircleSet : IsClosed (movingCircleSet P) := by
  have ht : Continuous fun x : Total 2 1 1 => x.2.2.1 1 :=
    (continuous_apply 1).comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
  have hc := P.contDiff_fst.continuous.comp ht
  have hd := P.contDiff_snd.continuous.comp ht
  refine IsClosed.inter (isClosed_eq ?_ continuous_const) (isClosed_eq ?_ ?_) <;>
    (unfold Total; fun_prop)

variable (P) in
/-- The image of a moving circle in the ambient vector space is the zero set of its equations. -/
theorem image_movingCircleSet :
    Total.toAmbient '' movingCircleSet P = movingCircleEquation P ⁻¹' {0} := by
  ext p
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    have h3 := x.2.2.2
    rw [Fin.sum_univ_two] at h3
    funext i
    match i with
    | 0 => exact sub_eq_zero.2 h1
    | 1 => exact sub_eq_zero.2 h2
    | 2 => exact sub_eq_zero.2 h3
  · intro h
    have h0 : (p.1 0 - P.fst (p.2.2 1)) ^ 2 + (p.2.1 0 - 1 / 2) ^ 2 - 1 / 64 = 0 := congrFun h 0
    have h1 : p.1 1 - P.snd (p.2.2 1) = 0 := congrFun h 1
    have h2 : p.2.2 0 + p.2.2 1 - 1 = 0 := congrFun h 2
    exact ⟨(p.1, p.2.1, ⟨p.2.2, by rw [Fin.sum_univ_two]; exact sub_eq_zero.1 h2⟩),
      ⟨sub_eq_zero.1 h0, sub_eq_zero.1 h1⟩, rfl⟩

variable (P) in
/-- The equations of a moving circle are smooth. -/
theorem contDiff_movingCircleEquation : ContDiff ℝ ∞ (movingCircleEquation P) := by
  have hc := P.contDiff_fst
  have hd := P.contDiff_snd
  rw [contDiff_pi]
  intro i
  match i with
  | 0 =>
    show ContDiff ℝ ∞ fun p : Ambient 2 1 1 =>
      (p.1 0 - P.fst (p.2.2 1)) ^ 2 + (p.2.1 0 - 1 / 2) ^ 2 - 1 / 64
    fun_prop
  | 1 =>
    show ContDiff ℝ ∞ fun p : Ambient 2 1 1 => p.1 1 - P.snd (p.2.2 1)
    fun_prop
  | 2 =>
    show ContDiff ℝ ∞ fun p : Ambient 2 1 1 => p.2.2 0 + p.2.2 1 - 1
    fun_prop

variable (P) in
/-- The derivative of the equations of a moving circle. -/
theorem fderiv_movingCircleEquation (x e : Ambient 2 1 1) :
    fderiv ℝ (movingCircleEquation P) x e =
      ![2 * (x.1 0 - P.fst (x.2.2 1)) * (e.1 0 - deriv P.fst (x.2.2 1) * e.2.2 1) +
          2 * (x.2.1 0 - 1 / 2) * e.2.1 0,
        e.1 1 - deriv P.snd (x.2.2 1) * e.2.2 1, e.2.2 0 + e.2.2 1] := by
  refine fderiv_apply_eq_of_forall_hasDerivAt_line
    ((contDiff_movingCircleEquation P).differentiable (by simp) x) fun i => ?_
  have hlin : ∀ a b : ℝ, HasDerivAt (fun s : ℝ => a + s * b) b 0 := fun a b => by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a
  have hc : HasDerivAt (fun s : ℝ => P.fst (x.2.2 1 + s * e.2.2 1))
      (deriv P.fst (x.2.2 1) * e.2.2 1) 0 :=
    HasDerivAt.comp (h := fun s : ℝ => x.2.2 1 + s * e.2.2 1) (0 : ℝ)
      (by simpa using (P.contDiff_fst.differentiable (by simp) (x.2.2 1)).hasDerivAt)
      (hlin (x.2.2 1) (e.2.2 1))
  have hd : HasDerivAt (fun s : ℝ => P.snd (x.2.2 1 + s * e.2.2 1))
      (deriv P.snd (x.2.2 1) * e.2.2 1) 0 :=
    HasDerivAt.comp (h := fun s : ℝ => x.2.2 1 + s * e.2.2 1) (0 : ℝ)
      (by simpa using (P.contDiff_snd.differentiable (by simp) (x.2.2 1)).hasDerivAt)
      (hlin (x.2.2 1) (e.2.2 1))
  match i with
  | 0 =>
    have h := ((((hlin (x.1 0) (e.1 0)).sub hc).pow 2).add
      (((hlin (x.2.1 0) (e.2.1 0)).sub_const (1 / 2)).pow 2)).sub_const (1 / 64)
    simpa [movingCircleEquation, mul_assoc] using h
  | 1 =>
    have h := (hlin (x.1 1) (e.1 1)).sub hd
    exact h
  | 2 =>
    have h := ((hlin (x.2.2 0) (e.2.2 0)).add (hlin (x.2.2 1) (e.2.2 1))).sub_const 1
    simpa [movingCircleEquation] using h

/-- The equations of a moving circle are a local equation at each of its points. -/
theorem isLocalEquation_movingCircle {x : Total 2 1 1} (hx : x ∈ movingCircleSet P) :
    IsLocalEquation (Total.toAmbient '' movingCircleSet P) x.toAmbient
      (movingCircleEquation P) := by
  refine ⟨contDiff_movingCircleEquation P, fun y => ?_, Set.univ, isOpen_univ, trivial, by
    rw [image_movingCircleSet]⟩
  refine ⟨(![32 * y 0 * (x.1 0 - P.fst (x.2.2.1 1)), y 1],
    fun _ => 32 * y 0 * (x.2.1 0 - 1 / 2), ![y 2, 0]), ?_⟩
  rw [fderiv_movingCircleEquation]
  funext i
  match i with
  | 0 =>
    show 2 * (x.1 0 - P.fst (x.2.2.1 1)) *
        (32 * y 0 * (x.1 0 - P.fst (x.2.2.1 1)) - deriv P.fst (x.2.2.1 1) * 0) +
        2 * (x.2.1 0 - 1 / 2) * (32 * y 0 * (x.2.1 0 - 1 / 2)) = y 0
    linear_combination 64 * y 0 * hx.1
  | 1 =>
    show y 1 - deriv P.snd (x.2.2.1 1) * 0 = y 1
    ring
  | 2 =>
    show y 2 + 0 = y 2
    ring

/-- A moving circle as an edge of the space of embedded bordisms, over intervals that it does
not meet. -/
def PBordSimplex.movingCircle (P : CirclePath) (I : IntSimplex 1 1) (h0 : ∀ s, I.b 0 s < 3 / 8)
    (h1 : ∀ s, 5 / 8 < I.a 1 s) : PBordSimplex 2 1 1 (fun _ => 1) 1 where
  I := fun _ => I
  M := movingCircleSet P
  subset_box x hx i := by
    obtain ⟨e1, e2⟩ := movingCircleSet_height hx
    rw [Fin.fin_one_eq_zero i]
    exact ⟨lt_of_lt_of_le ((I.lt 0 _).trans (h0 _)) e1,
      lt_of_le_of_lt e2 ((h1 _).trans (I.lt 1 _))⟩
  isBounded := isBounded_fst_movingCircleSet P
  isClosed _ hx _ := (isClosed_movingCircleSet P).closure_subset hx
  proper _ hK hKc :=
    isCompact_inter_preimage_of_isBounded (isBounded_fst_movingCircleSet P)
      (fun _ hx _ => (isClosed_movingCircleSet P).closure_subset hx) hK hKc
  submersion x hx := by
    refine ⟨⟨x, hx, rfl⟩, 3, movingCircleEquation P, ?_, isLocalEquation_movingCircle hx,
      fun e he => (isLocalEquation_movingCircle hx).simplexProj_mem hx he, fun v hv => ?_⟩
    · rw [finrank_ambient]
    · have hsum : v 0 + v 1 = 0 := by
        simpa [simplexDirection, Fin.sum_univ_two] using hv
      refine ⟨(![deriv P.fst (x.2.2.1 1) * v 1, deriv P.snd (x.2.2.1 1) * v 1], 0, v), ?_, rfl⟩
      rw [fderiv_movingCircleEquation]
      funext i
      match i with
      | 0 => simp [Total.toAmbient]
      | 1 => simp [Total.toAmbient]
      | 2 => simpa using hsum
  cut_submersive i j x hx e1 e2 := by
    exfalso
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    obtain ⟨e3, e4⟩ := movingCircleSet_height hx
    have := h0 x.2.2
    have := h1 x.2.2
    match j with
    | 0 => linarith
    | 1 => linarith

/-- A vector is vertical at a point of a moving circle exactly when it keeps the second
coordinate and is orthogonal to the radius through the point. -/
theorem mem_verticalSpace_movingCircleSet {x : Total 2 1 1} (hx : x ∈ movingCircleSet P)
    (u : (Fin 2 → ℝ) × (Fin 1 → ℝ)) :
    u ∈ verticalSpace (movingCircleSet P) x ↔
      (x.1 0 - P.fst (x.2.2.1 1)) * u.1 0 + (x.2.1 0 - 1 / 2) * u.2 0 = 0 ∧ u.1 1 = 0 := by
  have hmem : x.toAmbient ∈ Total.toAmbient '' movingCircleSet P := ⟨x, hx, rfl⟩
  change (u.1, u.2, (0 : Fin 2 → ℝ)) ∈
    tangentSpace (Total.toAmbient '' movingCircleSet P) x.toAmbient ↔ _
  rw [tangentSpace_eq_ker (isLocalEquation_movingCircle hx) hmem, LinearMap.mem_ker,
    ContinuousLinearMap.coe_coe, fderiv_movingCircleEquation]
  constructor
  · intro h
    have e0 : 2 * (x.1 0 - P.fst (x.2.2.1 1)) * (u.1 0 - deriv P.fst (x.2.2.1 1) * 0) +
        2 * (x.2.1 0 - 1 / 2) * u.2 0 = 0 := congrFun h 0
    have e1 : u.1 1 - deriv P.snd (x.2.2.1 1) * 0 = 0 := congrFun h 1
    constructor <;> linarith
  · rintro ⟨e0, e1⟩
    funext i
    match i with
    | 0 =>
      show 2 * (x.1 0 - P.fst (x.2.2.1 1)) * (u.1 0 - deriv P.fst (x.2.2.1 1) * 0) +
        2 * (x.2.1 0 - 1 / 2) * u.2 0 = 0
      linear_combination 2 * e0
    | 1 =>
      show u.1 1 - deriv P.snd (x.2.2.1 1) * 0 = 0
      linear_combination e1
    | 2 =>
      show (0 : ℝ) + 0 = 0
      ring

variable (P) in
/-- The rescaled framing form of a moving circle at a point. -/
def movingCircleForm (x : Total 2 1 1) :
    ((Fin 2 → ℝ) × (Fin 1 → ℝ)) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun u := WithLp.toLp 2 fun _ =>
    w.toFun (x.1 0 - P.fst (x.2.2.1 1), x.2.1 0 - 1 / 2) *
      (64 * ((x.1 0 - P.fst (x.2.2.1 1)) * u.2 0 - (x.2.1 0 - 1 / 2) * u.1 0))
  map_add' u v := by
    ext i
    simp
    ring
  map_smul' c u := by
    ext i
    simp
    ring

/-- The rescaled framing of a moving circle at one of its points. -/
def movingCircleTriv (x : movingCircleSet P) :
    verticalSpace (movingCircleSet P) (x : Total 2 1 1) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun u := movingCircleForm P w x u.1
  map_add' u v := (movingCircleForm P w x).map_add u.1 v.1
  map_smul' c u := (movingCircleForm P w x).map_smul c u.1
  invFun c :=
    ⟨(![-(c 0 / w.toFun (x.1.1 0 - P.fst (x.1.2.2.1 1), x.1.2.1 0 - 1 / 2) *
          (x.1.2.1 0 - 1 / 2)), 0],
        fun _ => c 0 / w.toFun (x.1.1 0 - P.fst (x.1.2.2.1 1), x.1.2.1 0 - 1 / 2) *
          (x.1.1 0 - P.fst (x.1.2.2.1 1))),
      (mem_verticalSpace_movingCircleSet x.2 _).2 ⟨by simp; ring, by simp⟩⟩
  left_inv u := by
    obtain ⟨hu, hu1⟩ := (mem_verticalSpace_movingCircleSet x.2 u.1).1 u.2
    have hx := x.2.1
    have hw := w.ne_zero (x.1.1 0 - P.fst (x.1.2.2.1 1), x.1.2.1 0 - 1 / 2)
    refine Subtype.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · match i with
      | 0 =>
        simp only [movingCircleForm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero]
        rw [mul_div_cancel_left₀ _ hw]
        linear_combination (-64 * (x.1.1 0 - P.fst (x.1.2.2.1 1))) * hu + 64 * u.1.1 0 * hx
      | 1 => exact hu1.symm
    · rw [Fin.fin_one_eq_zero i]
      simp only [movingCircleForm, LinearMap.coe_mk, AddHom.coe_mk]
      rw [mul_div_cancel_left₀ _ hw]
      linear_combination (-64 * (x.1.2.1 0 - 1 / 2)) * hu + 64 * u.1.2 0 * hx
  right_inv c := by
    have hx := x.2.1
    have hw := w.ne_zero (x.1.1 0 - P.fst (x.1.2.2.1 1), x.1.2.1 0 - 1 / 2)
    ext i
    rw [Fin.fin_one_eq_zero i]
    simp only [movingCircleForm, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero]
    linear_combination (64 * ((x.1.1 0 - P.fst (x.1.2.2.1 1)) ^ 2 + (x.1.2.1 0 - 1 / 2) ^ 2)) *
      mul_div_cancel₀ (c 0) hw + 64 * c 0 * hx

/-- The rescaled framing form depends continuously on the point and on the vector. -/
theorem continuous_movingCircleForm :
    Continuous fun p : Total 2 1 1 × ((Fin 2 → ℝ) × (Fin 1 → ℝ)) =>
      movingCircleForm P w p.1 p.2 := by
  have hc : Continuous fun p : Total 2 1 1 × ((Fin 2 → ℝ) × (Fin 1 → ℝ)) =>
      P.fst (p.1.2.2.1 1) :=
    P.contDiff_fst.continuous.comp ((continuous_apply 1).comp (continuous_subtype_val.comp
      (continuous_snd.comp (continuous_snd.comp continuous_fst))))
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ => ?_)
  refine (w.continuous.comp (Continuous.prodMk ?_ ?_)).mul ?_ <;> (unfold Total; fun_prop)

/-- A moving circle with its rescaled framing, an edge of the space of framed bordisms. -/
def StrSimplex.movingCircle (P : CirclePath) (w : CircleWeight) (I : IntSimplex 1 1)
    (h0 : ∀ s, I.b 0 s < 3 / 8) (h1 : ∀ s, 5 / 8 < I.a 1 s) :
    StrSimplex (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      2 1 1 (fun _ => 1) 1 :=
  StrSimplex.ofContinuous (PBordSimplex.movingCircle P I h0 h1) (fun _ => PUnit.unit)
    continuous_const (fun x => movingCircleTriv w x) (by
      have h2 : Continuous fun p : verticalBundle (movingCircleSet P) =>
          movingCircleForm P w p.1.1 p.1.2 :=
        (continuous_movingCircleForm w).comp continuous_subtype_val
      exact (Bundle.Trivial.isInducing_toProd PUnit.{1}
        (EuclideanSpace ℝ (Fin 1))).continuous_iff.2 (continuous_const.prodMk h2))

/-- The triples of the graph of a circle of radius `1/8` about the point `(a, b)` at height
`1/2`, in `ℝ^∞ × ℝ`, with the rescaled counterclockwise framing. -/
def CircleTriple (a b : ℝ) {l : ℕ}
    (z : GraphInf (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      1 l) : Prop :=
  (z.1.1.1 0 - a) ^ 2 + (z.1.1.2.1 0 - 1 / 2) ^ 2 = 1 / 64 ∧ z.1.1.1 1 = b ∧
    (∀ i, 2 ≤ i → z.1.1.1 i = 0) ∧
    (z.1.1.1 0 - a) * z.1.2.1 0 + (z.1.1.2.1 0 - 1 / 2) * z.1.2.2 0 = 0 ∧
    (∀ i, 1 ≤ i → z.1.2.1 i = 0) ∧
    (show EuclideanSpace ℝ (Fin 1) from z.2.2) 0 =
      w.toFun (z.1.1.1 0 - a, z.1.1.2.1 0 - 1 / 2) *
        (64 * ((z.1.1.1 0 - a) * z.1.2.2 0 - (z.1.1.2.1 0 - 1 / 2) * z.1.2.1 0))

/-- The graph of a moving circle consists, at each time, of the triples of the circle about
the centre of that time. -/
theorem mem_graphInf_movingCircle {I : IntSimplex 1 1} {h0 : ∀ s, I.b 0 s < 3 / 8}
    {h1 : ∀ s, 5 / 8 < I.a 1 s}
    (z : GraphInf (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      1 1) :
    z ∈ (StrSimplex.movingCircle P w I h0 h1).graphInf ↔
      CircleTriple w (P.fst (z.1.1.2.2.1 1)) (P.snd (z.1.1.2.2.1 1)) z := by
  constructor
  · rintro ⟨⟨⟨x, u⟩, hx, hu⟩, rfl⟩
    obtain ⟨hu0, hu1⟩ := (mem_verticalSpace_movingCircleSet hx u).1 hu
    refine ⟨hx.1, hx.2, fun i hi => dif_neg (by omega), hu0, fun i hi => ?_, rfl⟩
    show extendZero 2 u.1 i = 0
    unfold extendZero
    split
    · next hi' =>
      obtain rfl : i = 1 := by omega
      exact hu1
    · rfl
  · rintro ⟨hc, hb, hp, hu0, hu, hv⟩
    obtain ⟨⟨⟨p, t, s⟩, ⟨q, qt⟩⟩, ⟨pt, v⟩⟩ := z
    have hx : ((fun i : Fin 2 => p i.val), t, s) ∈ movingCircleSet P := ⟨hc, hb⟩
    refine ⟨⟨(((fun i : Fin 2 => p i.val), t, s), ((fun i : Fin 2 => q i.val), qt)), hx,
      (mem_verticalSpace_movingCircleSet hx _).2 ⟨hu0, hu 1 le_rfl⟩⟩, ?_⟩
    refine Prod.ext (Prod.ext (Prod.ext (funext fun i => ?_) rfl)
      (Prod.ext (funext fun i => ?_) rfl)) ?_
    · show extendZero 2 (fun i : Fin 2 => p i.val) i = p i
      unfold extendZero
      split
      · rfl
      · exact (hp i (by omega)).symm
    · show extendZero 2 (fun i : Fin 2 => q i.val) i = q i
      unfold extendZero
      split
      · rfl
      · exact (hu i (by omega)).symm
    · cases pt
      refine congrArg (TotalSpace.mk PUnit.unit) ?_
      apply PiLp.ext
      intro i
      rw [Fin.fin_one_eq_zero i]
      exact hv.symm

variable {w}

/-- The centres of finitely many paths of circles stay apart: two of them never lie at the same
second coordinate within a distance `1/4` in the first. -/
def CirclesApart {ι : Type*} (P : ι → CirclePath) : Prop :=
  ∀ β β', β ≠ β' → ∀ t : ℝ, (P β).snd t = (P β').snd t → 1 / 4 < |(P β).fst t - (P β').fst t|

/-- The moving circles whose centres stay apart are disjoint. -/
theorem disjoint_movingCircleSet {ι : Type*} {P : ι → CirclePath} (hP : CirclesApart P) :
    Pairwise (Function.onFun Disjoint fun β => movingCircleSet (P β)) := by
  intro β β' hne
  refine Set.disjoint_left.2 fun x hx hx' => ?_
  have h := hP β β' hne (x.2.2.1 1) (hx.2.symm.trans hx'.2)
  rcases lt_abs.1 h with h | h <;>
    nlinarith [hx.1, hx'.1, sq_nonneg (x.2.1 0 - 1 / 2),
      sq_nonneg (x.1 0 - (P β).fst (x.2.2.1 1) - 1 / 8),
      sq_nonneg (x.1 0 - (P β).fst (x.2.2.1 1) + 1 / 8),
      sq_nonneg (x.1 0 - (P β').fst (x.2.2.1 1) - 1 / 8),
      sq_nonneg (x.1 0 - (P β').fst (x.2.2.1 1) + 1 / 8)]

/-- The edge of framed one-dimensional bordisms made of finitely many moving circles whose
centres stay apart, with their rescaled framings, over intervals that they do not meet. -/
def circlesEdge {ι : Type*} [Finite ι] (P : ι → CirclePath) (w : CircleWeight)
    (I : IntSimplex 1 1) (h0 : ∀ s, I.b 0 s < 3 / 8) (h1 : ∀ s, 5 / 8 < I.a 1 s)
    (hP : CirclesApart P) :
    (((PBordStrGamma (EuclideanSpace ℝ (Fin 1))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1).obj (1 : ℕ)).obj
      (op fun _ : Fin 1 => SimplexCategory.mk 1)) _⦋1⦌ :=
  ⟨(fun _ => I, fun _ => ⋃ β, (StrSimplex.movingCircle (P β) w I h0 h1).graphInf),
    ⟨2, fun _ => StrSimplex.exists_iUnion_graphInf (fun _ => I)
      (fun β => StrSimplex.movingCircle (P β) w I h0 h1) (fun _ => rfl)
      (disjoint_movingCircleSet hP)⟩,
    Subsingleton.pairwise⟩

/-- The graph of an edge of moving circles consists, at each time, of the triples of the
circles about the centres of that time. -/
theorem mem_circlesEdge_iff {ι : Type*} [Finite ι] {P : ι → CirclePath} {I : IntSimplex 1 1}
    {h0 : ∀ s, I.b 0 s < 3 / 8} {h1 : ∀ s, 5 / 8 < I.a 1 s} {hP : CirclesApart P}
    (z : GraphInf (EuclideanSpace ℝ (Fin 1)) (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1)))
      1 1) :
    z ∈ (circlesEdge P w I h0 h1 hP).1.2 0 ↔
      ∃ β, CircleTriple w ((P β).fst (z.1.1.2.2.1 1)) ((P β).snd (z.1.1.2.2.1 1)) z := by
  show (z ∈ ⋃ β, (StrSimplex.movingCircle (P β) w I h0 h1).graphInf) ↔ _
  simp only [Set.mem_iUnion, mem_graphInf_movingCircle]

/-- The two faces of an edge of moving circles agree when the intervals agree at the two
vertices and the centres at time `1` are those at time `0`, in some order. -/
theorem circlesEdge_δ_eq {ι : Type*} [Finite ι] {P : ι → CirclePath} {I : IntSimplex 1 1}
    {h0 : ∀ s, I.b 0 s < 3 / 8} {h1 : ∀ s, 5 / 8 < I.a 1 s} {hP : CirclesApart P}
    (hI : ∀ j, I.a j (ExtSimplex.vertex 0) = I.a j (ExtSimplex.vertex 1) ∧
      I.b j (ExtSimplex.vertex 0) = I.b j (ExtSimplex.vertex 1))
    (e : ι ≃ ι) (he : ∀ β, (P β).fst 1 = (P (e β)).fst 0 ∧ (P β).snd 1 = (P (e β)).snd 0) :
    ((((PBordStrGamma (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1).obj (1 : ℕ)).obj
        (op fun _ : Fin 1 => SimplexCategory.mk 1))).δ 1 (circlesEdge P w I h0 h1 hP) =
      ((((PBordStrGamma (EuclideanSpace ℝ (Fin 1))
        (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin 1))) 1 1).obj (1 : ℕ)).obj
        (op fun _ : Fin 1 => SimplexCategory.mk 1))).δ 0 (circlesEdge P w I h0 h1 hP) := by
  have hv : ∀ (j : Fin 2) (s : ExtSimplex 0),
      ExtSimplex.map (SimplexCategory.δ j).toOrderHom s = ExtSimplex.vertex (j.succAbove 0) :=
    fun j s => by
      rw [ExtSimplex.eq_vertex_zero s]
      exact ExtSimplex.map_vertex _ _
  refine Subtype.ext (Prod.ext (funext fun i => IntSimplex.ext (funext fun j => funext fun s => ?_)
    (funext fun j => funext fun s => ?_)) (funext fun β => Set.ext fun z => ?_))
  · show I.a j (ExtSimplex.map (SimplexCategory.δ 1).toOrderHom s) =
      I.a j (ExtSimplex.map (SimplexCategory.δ 0).toOrderHom s)
    rw [hv, hv]
    exact (hI j).1
  · show I.b j (ExtSimplex.map (SimplexCategory.δ 1).toOrderHom s) =
      I.b j (ExtSimplex.map (SimplexCategory.δ 0).toOrderHom s)
    rw [hv, hv]
    exact (hI j).2
  · obtain rfl : β = 0 := Fin.fin_one_eq_zero β
    show GraphInf.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom z ∈
        (circlesEdge P w I h0 h1 hP).1.2 0 ↔
      GraphInf.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom z ∈
        (circlesEdge P w I h0 h1 hP).1.2 0
    rw [mem_circlesEdge_iff, mem_circlesEdge_iff]
    have t0 : (GraphInf.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom z).1.1.2.2.1 1 = 0 := by
      show (ExtSimplex.map (SimplexCategory.δ (1 : Fin 2)).toOrderHom z.1.1.2.2).1 1 = 0
      rw [hv]
      show (Pi.single (0 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 0
      exact Pi.single_eq_of_ne (by decide) 1
    have t1 : (GraphInf.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom z).1.1.2.2.1 1 = 1 := by
      show (ExtSimplex.map (SimplexCategory.δ (0 : Fin 2)).toOrderHom z.1.1.2.2).1 1 = 1
      rw [hv]
      show (Pi.single (1 : Fin 2) (1 : ℝ) : Fin 2 → ℝ) 1 = 1
      exact Pi.single_eq_same 1 1
    rw [t0, t1]
    constructor
    · rintro ⟨β, hβ⟩
      refine ⟨e.symm β, ?_⟩
      rw [(he _).1, (he _).2, e.apply_symm_apply]
      exact hβ
    · rintro ⟨β, hβ⟩
      refine ⟨e β, ?_⟩
      rw [← (he β).1, ← (he β).2]
      exact hβ

end HigherBord
