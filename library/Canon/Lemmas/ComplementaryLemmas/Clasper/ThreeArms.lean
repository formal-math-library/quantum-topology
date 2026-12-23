/-
Plane claspers made of a disc and three arms, each of which ends in a leaf.
-/
import Canon.Lemmas.Topology.Knot.Clasper.PlaneClasper

/-!
# Plane claspers with three arms

A disc of radius `3` in the plane, a node or a box, from which three straight bands go out, each to
an elliptic leaf: a clasper for the empty link of `ℂ × ℝ`.  An arm is given by its direction, the
position of its axis, and the sizes of its leaf.

## Main definitions

* `ComplementaryLemmas.ThreeArms.Arm`: a band with a leaf at its end.
* `ComplementaryLemmas.ThreeArms.clasper`: the clasper of three disjoint arms.
-/

noncomputable section

open Set unitInterval Clasper
open scoped Manifold ContDiff

namespace ComplementaryLemmas.ThreeArms

/-- An arm of a plane clasper: a band which leaves the disc of radius `3` in the direction `dir`,
and an elliptic leaf with the half-axes `long` and `wide` whose centre lies at the distance
`shift + long * (4 + ext)` in this direction and `side` to the left. -/
structure Arm where
  /-- The direction of the arm. -/
  dir : ℂ
  /-- The direction is a unit vector. -/
  norm_dir : ‖dir‖ = 1
  /-- A part of the distance of the leaf. -/
  shift : ℝ
  /-- How far the axis of the arm lies to the left of the centre of the disc. -/
  side : ℝ
  /-- The half-axis of the leaf along the arm. -/
  long : ℝ
  /-- The half-axis of the leaf across the arm. -/
  wide : ℝ
  /-- A part of the distance of the leaf, in units of `long`. -/
  ext : ℝ
  /-- The arm is not shorter than the model of a basic clasper. -/
  ext_nonneg : 0 ≤ ext
  /-- The leaf is not flat. -/
  long_pos : 0 < long
  /-- The leaf is not flat. -/
  wide_pos : 0 < wide
  /-- The band meets the disc in an arc. -/
  side_le : |side| + wide / 4 ≤ 3 / 2
  /-- The leaf lies outside the disc. -/
  far : 3 < shift + long * (3 + ext)

namespace Arm

variable (A : Arm)

/-- The point of the plane which lies `a` in the direction of the arm and `c` to the left. -/
def pt (a c : ℝ) : ℂ × ℝ := (A.dir * ((a : ℂ) + (c : ℂ) * Complex.I), 0)

/-- The square of the norm of a complex number with given parts. -/
theorem norm_add_mul_I_sq (a c : ℝ) : ‖(a : ℂ) + (c : ℂ) * Complex.I‖ ^ 2 = a ^ 2 + c ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp
  ring

/-- The distance of a point of the plane from the centre of the disc. -/
theorem norm_pt_sq (a c : ℝ) : ‖(A.pt a c).1‖ ^ 2 = a ^ 2 + c ^ 2 := by
  rw [pt, norm_mul, A.norm_dir, one_mul, norm_add_mul_I_sq]

/-- A point of the plane is known by its distances along and across the arm. -/
theorem pt_inj {a c a' c' : ℝ} (h : A.pt a c = A.pt a' c') : a = a' ∧ c = c' := by
  have hd : A.dir ≠ 0 := norm_ne_zero_iff.1 (by rw [A.norm_dir]; exact one_ne_zero)
  have h1 := mul_left_cancel₀ hd (congrArg Prod.fst h)
  have hr := congrArg Complex.re h1
  have hi := congrArg Complex.im h1
  simp at hr hi
  exact ⟨hr, hi⟩

/-- The position of the point `t` across the band. -/
def cross (t : ℝ) : ℝ := A.side + A.wide * ((t - 1 / 2) / 2)

/-- Where the band leaves the disc. -/
def start (t : ℝ) : ℝ := √(9 - A.cross t ^ 2)

/-- Where the band meets the leaf. -/
def stop (t : ℝ) : ℝ := A.shift + A.long * (4 + A.ext - √(1 - ((t - 1 / 2) / 2) ^ 2))

/-- The band stays close to the middle of the disc. -/
theorem abs_cross_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : |A.cross t| ≤ 3 / 2 := by
  have h := A.side_le
  have hw := A.wide_pos
  have h1 := abs_add_le A.side (A.wide * ((t - 1 / 2) / 2))
  have h2 : |A.wide * ((t - 1 / 2) / 2)| ≤ A.wide / 4 := by
    rw [abs_mul, abs_of_pos hw]
    have : |(t - 1 / 2) / 2| ≤ 1 / 4 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    nlinarith
  exact h1.trans (by linarith)

/-- The square of the position across the band is at most `9 / 4`. -/
theorem cross_sq_le {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : A.cross t ^ 2 ≤ 9 / 4 := by
  have h := abs_le.1 (A.abs_cross_le ht)
  nlinarith

/-- The band leaves the disc on its boundary circle. -/
theorem start_sq {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : A.start t ^ 2 = 9 - A.cross t ^ 2 :=
  Real.sq_sqrt (by linarith [A.cross_sq_le ht])

/-- The band leaves the disc between the distances `5 / 2` and `3`. -/
theorem start_bounds {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : 5 / 2 ≤ A.start t ∧ A.start t ≤ 3 := by
  have h1 := A.start_sq ht
  have h2 := A.cross_sq_le ht
  have h3 : 0 ≤ A.start t := Real.sqrt_nonneg _
  constructor <;> nlinarith [sq_nonneg (A.cross t)]

/-- The band meets its leaf after it has left the disc. -/
theorem start_lt_stop {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : A.start t < A.stop t := by
  have h1 := A.start_bounds ht
  have h2 := A.far
  have h3 : √(1 - ((t - 1 / 2) / 2) ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]
    nlinarith [sq_nonneg ((t - 1 / 2) / 2)]
  have h4 := mul_le_mul_of_nonneg_left h3 A.long_pos.le
  unfold stop
  nlinarith

/-- The band of the arm, on the whole plane. -/
def strip (q : ℝ × ℝ) : ℂ × ℝ :=
  A.pt (A.start q.2 + q.1 * (A.stop q.2 - A.start q.2)) (A.cross q.2)

/-- The band is smooth. -/
theorem contDiffAt_strip (p : I × I) : ContDiffAt ℝ ∞ A.strip (SmoothBandKit.squareIncl p) := by
  set q := SmoothBandKit.squareIncl p with hq
  have ht : q.2 ∈ Icc (0 : ℝ) 1 := p.2.2
  have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => A.start q.2) q :=
    ContDiffAt.sqrt (by unfold cross; fun_prop) (by linarith [A.cross_sq_le ht])
  have h2 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => √(1 - ((q.2 - 1 / 2) / 2) ^ 2)) q :=
    ContDiffAt.sqrt (by fun_prop) (by nlinarith [ht.1, ht.2])
  have h3 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => A.stop q.2) q :=
    contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.sub h2))
  have h4 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ =>
      A.start q.2 + q.1 * (A.stop q.2 - A.start q.2)) q := h1.add (contDiffAt_fst.mul (h3.sub h1))
  have h5 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => A.cross q.2) q := by unfold cross; fun_prop
  exact (contDiffAt_const.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ h4).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ h5).mul contDiffAt_const))).prodMk
    contDiffAt_const

/-- The coordinates of a point of the plane along and across the arm. -/
def turn : ℂ × ℝ →L[ℝ] ℂ :=
  ((ContinuousLinearMap.mul ℝ ℂ) (A.dir⁻¹)).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)

/-- The coordinates of a point given by its coordinates. -/
theorem turn_pt (a c : ℝ) : A.turn (A.pt a c) = (a : ℂ) + (c : ℂ) * Complex.I := by
  have hd : A.dir ≠ 0 := norm_ne_zero_iff.1 (by rw [A.norm_dir]; exact one_ne_zero)
  show A.dir⁻¹ * (A.dir * _) = _
  rw [inv_mul_cancel_left₀ hd]

/-- The band is an immersion. -/
theorem fderiv_strip_injective (p : I × I) :
    Function.Injective (fderiv ℝ A.strip (SmoothBandKit.squareIncl p)) := by
  set q := SmoothBandKit.squareIncl p with hq
  have ht : q.2 ∈ Icc (0 : ℝ) 1 := p.2.2
  set D := fderiv ℝ A.strip q
  have hD : HasFDerivAt A.strip D q :=
    ((A.contDiffAt_strip p).differentiableAt (by simp)).hasFDerivAt
  have hP : HasFDerivAt (fun x => Complex.imCLM (A.turn (A.strip x)))
      ((Complex.imCLM.comp A.turn).comp D) q := (Complex.imCLM.comp A.turn).hasFDerivAt.comp q hD
  have hPe : (fun x => Complex.imCLM (A.turn (A.strip x))) =
      fun x : ℝ × ℝ => A.side + A.wide / 2 * (x.2 - 1 / 2) := by
    funext x
    rw [strip, turn_pt]
    simp [cross]
    ring
  have hL : HasFDerivAt (fun x : ℝ × ℝ => A.side + A.wide / 2 * (x.2 - 1 / 2))
      ((A.wide / 2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) q :=
    ((((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt (x := q)).sub_const (1 / 2)).const_mul
      (A.wide / 2)).const_add A.side
  rw [hPe] at hP
  have k2 : ∀ v, (A.turn (D v)).im = A.wide / 2 * v.2 := fun v =>
    DFunLike.congr_fun (hP.unique hL) v
  have hl : HasDerivAt (fun s : ℝ => (s, q.2)) ((1 : ℝ), (0 : ℝ)) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  have hD' : HasFDerivAt A.strip D (q.1, q.2) := hD
  have hc := HasFDerivAt.comp_hasDerivAt (l := A.strip) q.1 hD' hl
  have hQ0 := (Complex.reCLM.comp A.turn).hasFDerivAt.comp_hasDerivAt q.1 hc
  have hQ : HasDerivAt (fun s : ℝ => A.start q.2 + s * (A.stop q.2 - A.start q.2))
      (A.turn (D ((1 : ℝ), (0 : ℝ)))).re q.1 :=
    hQ0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by
      show _ = (A.turn (A.strip (s, q.2))).re
      rw [strip, turn_pt]
      simp)
  have hR : HasDerivAt (fun s : ℝ => A.start q.2 + s * (A.stop q.2 - A.start q.2))
      (A.stop q.2 - A.start q.2) q.1 := by
    have := ((hasDerivAt_id q.1).mul_const (A.stop q.2 - A.start q.2)).const_add (A.start q.2)
    simpa using this
  have k1 : (A.turn (D ((1 : ℝ), (0 : ℝ)))).re = A.stop q.2 - A.start q.2 := hQ.unique hR
  have hpos := A.start_lt_stop ht
  intro w w' hw
  have hv' : D (w - w') = 0 := by rw [map_sub, hw, sub_self]
  set v := w - w' with hvd
  have e2 : v.2 = 0 := by
    have h2 := k2 v
    rw [hv', map_zero, Complex.zero_im] at h2
    exact (mul_eq_zero.1 h2.symm).resolve_left (by linarith [A.wide_pos])
  have hsplit : v = v.1 • ((1 : ℝ), (0 : ℝ)) := by
    ext <;> simp [e2]
  have h1 := congrArg (fun x => (A.turn x).re) hv'
  rw [hsplit, map_smul, map_smul, Complex.smul_re, k1, map_zero, Complex.zero_re, smul_eq_mul] at h1
  have e1 : v.1 = 0 := (mul_eq_zero.1 h1).resolve_right (by linarith)
  exact sub_eq_zero.1 (Prod.ext e1 e2 : v = 0)

/-- The band does not meet itself. -/
theorem strip_injective : Function.Injective (A.strip ∘ SmoothBandKit.squareIncl) := by
  intro p q h
  obtain ⟨h1, h2⟩ := A.pt_inj h
  have h2 : A.cross p.2 = A.cross q.2 := h2
  have ht : (p.2 : ℝ) = q.2 := by
    unfold cross at h2
    have := mul_left_cancel₀ A.wide_pos.ne' (add_left_cancel h2)
    linarith
  have h1 : A.start p.2 + p.1 * (A.stop p.2 - A.start p.2) =
      A.start q.2 + q.1 * (A.stop q.2 - A.start q.2) := h1
  rw [ht] at h1
  have := A.start_lt_stop q.2.2
  exact Prod.ext (Subtype.ext (mul_right_cancel₀ (by linarith) (add_left_cancel h1)))
    (Subtype.ext ht)

/-- The band of the arm. -/
def band : EmbeddedBand 𝓘(ℝ, ℂ × ℝ) (ℂ × ℝ) :=
  SmoothBandKit.ofPlaneMap A.strip A.contDiffAt_strip A.fderiv_strip_injective A.strip_injective

/-- The points of the band. -/
theorem band_apply (p : I × I) : A.band.toFun p =
    A.pt (A.start p.2 + p.1 * (A.stop p.2 - A.start p.2)) (A.cross p.2) :=
  rfl

/-- The leaf of the arm, on the whole plane. -/
def leaf (z : ℂ) : ℂ × ℝ :=
  A.pt (A.shift + A.long * (4 + A.ext + z.re)) (A.side + A.wide * z.im)

/-- The leaf is continuous. -/
theorem continuous_leaf : Continuous A.leaf := by
  unfold leaf pt
  fun_prop

/-- The leaf does not meet itself. -/
theorem leaf_injective : Function.Injective A.leaf := fun z w h => by
  obtain ⟨h1, h2⟩ := A.pt_inj h
  exact Complex.ext
    (add_left_cancel (mul_left_cancel₀ A.long_pos.ne' (add_left_cancel h1)))
    (mul_left_cancel₀ A.wide_pos.ne' (add_left_cancel h2))

/-- A part of the plane which contains the band and the leaf of the arm. -/
def region : Set (ℂ × ℝ) := {x | ∃ a c, 5 / 2 ≤ a ∧ |c - A.side| ≤ A.wide ∧ A.pt a c = x}

/-- The points of the leaf lie outside the disc. -/
theorem far_le {z : ℂ} (hz : ‖z‖ ≤ 1) : 3 < A.shift + A.long * (4 + A.ext + z.re) := by
  have h1 := (abs_le.1 ((Complex.abs_re_le_norm z).trans hz)).1
  have h2 := mul_le_mul_of_nonneg_left h1 A.long_pos.le
  have h3 := A.far
  nlinarith

/-- The leaf lies in the region of its arm. -/
theorem leaf_mem_region {z : ℂ} (hz : ‖z‖ ≤ 1) : A.leaf z ∈ A.region := by
  have h1 := (Complex.abs_im_le_norm z).trans hz
  refine ⟨_, _, by linarith [A.far_le hz], ?_, rfl⟩
  rw [add_sub_cancel_left, abs_mul, abs_of_pos A.wide_pos]
  nlinarith [A.wide_pos]

/-- The leaf does not meet the disc. -/
theorem three_lt_norm_leaf {z : ℂ} (hz : ‖z‖ ≤ 1) : 3 < ‖(A.leaf z).1‖ := by
  have h1 := A.far_le hz
  have h2 := A.norm_pt_sq (A.shift + A.long * (4 + A.ext + z.re)) (A.side + A.wide * z.im)
  have h3 := norm_nonneg (A.leaf z).1
  unfold leaf at h3 ⊢
  nlinarith [sq_nonneg (A.side + A.wide * z.im)]

/-- The band lies in the region of its arm. -/
theorem band_mem_region (p : I × I) : A.band.toFun p ∈ A.region := by
  have h1 := A.start_bounds p.2.2
  have h2 := A.start_lt_stop p.2.2
  have h3 := p.1.2.1
  have h4 := p.2.2
  refine ⟨_, _, by nlinarith, ?_, (A.band_apply p).symm⟩
  have h5 : |((p.2 : ℝ) - 1 / 2) / 2| ≤ 1 := abs_le.2 ⟨by linarith [h4.1], by linarith [h4.2]⟩
  rw [cross, add_sub_cancel_left, abs_mul, abs_of_pos A.wide_pos]
  nlinarith [A.wide_pos]

end Arm

/-- The kinds of the constituents: a disc and three leaves. -/
def kind (κ : ConstituentKind) : Fin 4 → ConstituentKind := Fin.cons κ fun _ => .leaf

/-- The constituents on the whole plane: the disc of radius `3`, and the leaves of the arms. -/
def pieceFun (A : Fin 3 → Arm) : Fin 4 → ℂ → ℂ × ℝ :=
  Fin.cons (fun z => (3 * z, 0)) fun e => (A e).leaf

/-- The constituents at the two ends of an arm. -/
def target (x : Fin 3 × Bool) : Fin 4 := if x.2 then x.1.succ else 0

/-- The constituents are continuous. -/
theorem continuous_pieceFun (A : Fin 3 → Arm) (c : Fin 4) : Continuous (pieceFun A c) := by
  refine Fin.cases ?_ (fun e => ?_) c
  · show Continuous fun z : ℂ => (3 * z, (0 : ℝ))
    fun_prop
  · exact (A e).continuous_leaf

/-- The constituents lie in the plane. -/
theorem pieceFun_snd (A : Fin 3 → Arm) (c : Fin 4) (z : ℂ) : (pieceFun A c z).2 = 0 := by
  refine Fin.cases ?_ (fun e => ?_) c <;> rfl

/-- A constituent does not meet itself. -/
theorem pieceFun_injective (A : Fin 3 → Arm) (c : Fin 4) : Function.Injective (pieceFun A c) := by
  refine Fin.cases ?_ (fun e => ?_) c
  · exact fun z w h => mul_left_cancel₀ three_ne_zero (congrArg Prod.fst h)
  · exact (A e).leaf_injective

/-- The model of every constituent lies in the closed unit disc. -/
theorem norm_le_one_of_mem {κ : ConstituentKind} {z : ℂ} (h : z ∈ κ.model) : ‖z‖ ≤ 1 := by
  cases κ
  · exact h.2
  all_goals exact mem_closedBall_zero_iff.1 h

/-- A point of the disc and a point of a leaf are different. -/
theorem pieceFun_zero_ne_leaf (A : Fin 3 → Arm) (e : Fin 3) {z w : ℂ} (hz : ‖z‖ ≤ 1)
    (hw : ‖w‖ ≤ 1) : pieceFun A 0 z ≠ (A e).leaf w := by
  intro h
  have h1 := (A e).three_lt_norm_leaf hw
  rw [← h] at h1
  have h2 : ‖(3 : ℂ) * z‖ = 3 * ‖z‖ := by rw [norm_mul, Complex.norm_ofNat]
  have h1 : 3 < ‖(3 : ℂ) * z‖ := h1
  linarith

variable {A : Fin 3 → Arm} (hA : Pairwise fun e e' => Disjoint (A e).region (A e').region)

include hA in
/-- The constituents are disjoint. -/
theorem eq_of_pieceFun_eq {c c' : Fin 4} {z w : ℂ} (hz : ‖z‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (h : pieceFun A c z = pieceFun A c' w) : c = c' := by
  revert h
  refine Fin.cases ?_ (fun e => ?_) c <;> refine Fin.cases ?_ (fun e' => ?_) c'
  · exact fun _ => rfl
  · exact fun h => (pieceFun_zero_ne_leaf A e' hz hw h).elim
  · exact fun h => (pieceFun_zero_ne_leaf A e hw hz h.symm).elim
  · intro h
    by_contra hne
    have hne' : e ≠ e' := fun h' => hne (h' ▸ rfl)
    have h : (A e).leaf z = (A e').leaf w := h
    exact disjoint_left.1 (hA hne') ((A e).leaf_mem_region hz) (h ▸ (A e').leaf_mem_region hw)

include hA in
/-- A band meets a constituent only at its ends. -/
theorem band_meets {e : Fin 3} {p : I × I} {c : Fin 4} {z : ℂ} (hz : ‖z‖ ≤ 1)
    (h : (A e).band.toFun p = pieceFun A c z) :
    p.1 = 0 ∧ target (e, false) = c ∨ p.1 = 1 ∧ target (e, true) = c := by
  have h1 := (A e).start_lt_stop p.2.2
  have h2 := (A e).start_sq p.2.2
  have h3 := ((A e).start_bounds p.2.2).1
  have hs0 := p.1.2.1
  have hs1 := p.1.2.2
  rw [Arm.band_apply] at h
  revert h
  refine Fin.cases ?_ (fun e' => ?_) c
  · intro h
    refine .inl ⟨Subtype.ext ?_, rfl⟩
    have h4 := (A e).norm_pt_sq ((A e).start p.2 + p.1 * ((A e).stop p.2 - (A e).start p.2))
      ((A e).cross p.2)
    rw [h] at h4
    have h5 : ‖(3 : ℂ) * z‖ = 3 * ‖z‖ := by rw [norm_mul, Complex.norm_ofNat]
    have h4 : ‖(3 : ℂ) * z‖ ^ 2 = _ := h4
    rw [h5] at h4
    have h6 : 0 ≤ (p.1 : ℝ) * ((A e).stop p.2 - (A e).start p.2) := mul_nonneg hs0 (by linarith)
    have h7 : (p.1 : ℝ) * ((A e).stop p.2 - (A e).start p.2) = 0 := by
      nlinarith [norm_nonneg z]
    exact (mul_eq_zero.1 h7).resolve_right (by linarith)
  · intro h
    have h : _ = (A e').leaf z := h
    have hee : e = e' := by
      by_contra hne
      have h4 := (A e).band_mem_region p
      rw [Arm.band_apply, h] at h4
      exact disjoint_left.1 (hA hne) h4 ((A e').leaf_mem_region hz)
    subst hee
    refine .inr ⟨Subtype.ext ?_, rfl⟩
    obtain ⟨h4, h5⟩ := (A e).pt_inj h
    have h6 : ((p.2 : ℝ) - 1 / 2) / 2 = z.im :=
      mul_left_cancel₀ (A e).wide_pos.ne' (add_left_cancel h5)
    have h7 := PlaneClasper.norm_sq_eq_re_sq_add_im_sq z
    have h8 : -√(1 - (((p.2 : ℝ) - 1 / 2) / 2) ^ 2) ≤ z.re := by
      rw [h6]
      refine neg_le.1 (Real.le_sqrt_of_sq_le ?_)
      nlinarith [norm_nonneg z]
    have h9 := mul_le_mul_of_nonneg_left h8 (A e).long_pos.le
    have h10 : (A e).stop p.2 ≤ (A e).start p.2 + p.1 * ((A e).stop p.2 - (A e).start p.2) := by
      rw [h4]
      unfold Arm.stop
      nlinarith
    have h11 : 0 ≤ ((p.1 : ℝ) - 1) * ((A e).stop p.2 - (A e).start p.2) := by linarith
    show (p.1 : ℝ) = 1
    have h12 := nonneg_of_mul_nonneg_left h11 (by linarith)
    linarith

/-- The ends of a band lie on the boundary circles of the constituents there. -/
theorem exists_end (A : Fin 3 → Arm) (e : Fin 3) (b : Bool) (t : I) : ∃ z : ℂ, ‖z‖ = 1 ∧
    pieceFun A (target (e, b)) z = (A e).band.toFun (if b then 1 else 0, t) := by
  cases b
  · have h1 : (A e).band.toFun (0, t) = (A e).pt ((A e).start t) ((A e).cross t) := by
      rw [Arm.band_apply]
      simp
    have h2 := (A e).norm_pt_sq ((A e).start t) ((A e).cross t)
    rw [(A e).start_sq t.2] at h2
    refine ⟨((A e).pt ((A e).start t) ((A e).cross t)).1 / 3, ?_, ?_⟩
    · rw [norm_div, Complex.norm_ofNat]
      have h3 : ‖((A e).pt ((A e).start t) ((A e).cross t)).1‖ = 3 := by
        nlinarith [norm_nonneg ((A e).pt ((A e).start t) ((A e).cross t)).1]
      rw [h3, div_self three_ne_zero]
    · refine Eq.trans ?_ h1.symm
      exact Prod.ext (mul_div_cancel₀ _ three_ne_zero) rfl
  · have h1 : (A e).band.toFun (1, t) = (A e).pt ((A e).stop t) ((A e).cross t) := by
      rw [Arm.band_apply]
      simp
    refine ⟨⟨-√(1 - (((t : ℝ) - 1 / 2) / 2) ^ 2), ((t : ℝ) - 1 / 2) / 2⟩, ?_, ?_⟩
    · have h2 := PlaneClasper.norm_sq_eq_re_sq_add_im_sq
        ⟨-√(1 - (((t : ℝ) - 1 / 2) / 2) ^ 2), ((t : ℝ) - 1 / 2) / 2⟩
      have h3 := Real.sq_sqrt (show 0 ≤ 1 - (((t : ℝ) - 1 / 2) / 2) ^ 2 by nlinarith [t.2.1, t.2.2])
      simp only [neg_sq, h3, sub_add_cancel] at h2
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
    · refine Eq.trans ?_ h1.symm
      show (A e).pt _ _ = (A e).pt _ _
      congr 1

/-- The boundary circle of a constituent belongs to its model. -/
theorem mem_model_of_norm_eq_one (κ : ConstituentKind) {z : ℂ} (hz : ‖z‖ = 1) : z ∈ κ.model := by
  cases κ
  · exact ⟨by linarith, hz.le⟩
  all_goals exact mem_closedBall_zero_iff.2 hz.le

/-- The clasper made of a disc of the kind `κ`, a node or a box, and of three disjoint arms.  The
output end of a box is the end of the last arm. -/
def clasper (κ : ConstituentKind) (hκ : κ = .node ∨ κ = .box) : Clasper PlaneClasper.link where
  Constituent := Fin 4
  kind := kind κ
  Edge := Fin 3
  target := target
  piece c := ⟨fun z => pieceFun A c z, (continuous_pieceFun A c).comp continuous_subtype_val⟩
  piece_tame c := ⟨⟨fun x => ((pieceFun A c x.1).1, (x.2 : ℝ) - 1 / 2),
      ((continuous_fst.comp (continuous_pieceFun A c)).comp
        (continuous_subtype_val.comp continuous_fst)).prodMk (by fun_prop)⟩, by
    rintro ⟨z, u⟩ ⟨w, v⟩ h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (show ((pieceFun A c z).1, (u : ℝ) - 1 / 2) =
      ((pieceFun A c w).1, (v : ℝ) - 1 / 2) from h)
    have h3 : pieceFun A c z = pieceFun A c w :=
      Prod.ext h1 ((pieceFun_snd A c z).trans (pieceFun_snd A c w).symm)
    exact Prod.ext (Subtype.ext (pieceFun_injective A c h3)) (Subtype.ext (by linarith)), fun z =>
    Prod.ext rfl ((sub_self _).trans (pieceFun_snd A c z).symm)⟩
  band e := (A e).band
  piece_injective := by
    rintro ⟨c, z⟩ ⟨c', w⟩ h
    have h : pieceFun A c z = pieceFun A c' w := h
    obtain rfl := eq_of_pieceFun_eq hA (norm_le_one_of_mem z.2) (norm_le_one_of_mem w.2) h
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (pieceFun_injective A c h)))
  band_injective := by
    rintro ⟨e, p⟩ ⟨e', q⟩ h
    have h : (A e).band.toFun p = (A e').band.toFun q := h
    have hee : e = e' := by
      by_contra hne
      exact disjoint_left.1 (hA hne) ((A e).band_mem_region p) (h ▸ (A e').band_mem_region q)
    subst hee
    exact Prod.ext rfl ((A e).band.isEmbedding.injective h)
  end_mem e b t := by
    obtain ⟨z, hz, h⟩ := exists_end A e b t
    exact ⟨⟨z, mem_model_of_norm_eq_one _ hz⟩, hz, h⟩
  band_meets e p c z h := band_meets hA (norm_le_one_of_mem z.2) h
  mem_interior := by
    rw [ModelWithCorners.interior_eq_univ]
    exact ⟨fun _ _ => trivial, fun _ _ => trivial⟩
  disjoint_link := ⟨fun _ _ x _ => isEmptyElim x, fun _ _ x => isEmptyElim x⟩
  diskLeaf_meets _ _ :=
    ⟨Set.finite_empty.subset fun _ ⟨x, _⟩ => isEmptyElim x, fun _ x _ => isEmptyElim x⟩
  card_ends c := by
    rw [Nat.card_eq_fintype_card]
    rcases hκ with rfl | rfl <;> fin_cases c <;> decide
  output _ := (2, false)
  target_output c := by
    obtain ⟨c, hc⟩ := c
    revert hc
    refine Fin.cases (fun _ => rfl) (fun e hc => ?_) c
    exact absurd (show ConstituentKind.leaf = .box from hc) (by decide)

end ComplementaryLemmas.ThreeArms
