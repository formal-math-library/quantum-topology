import Canon.FockGoncharov.Atlas
import Canon.FockGoncharov.Atlas.Witnesses.LocalSystem
import Canon.FockGoncharov.Atlas.Witnesses.ProjectiveLine

/-!
# Framed local systems on a trivalent ribbon graph

The coordinate of an edge of a framed `PGL₂`-local system is the cross-ratio of the flags of the
four holes around the edge. When the coordinates are not zero, they determine the system, they
can be any non-zero numbers, and a flip changes them by `FockGoncharov.xFlip`.

## Main definitions and statements

* `FockGoncharov.AtlasSanity.FramedSystem`, `FockGoncharov.AtlasSanity.FramedSystem.coordinate`.
* `FockGoncharov.AtlasSanity.FramedSystem.coordinate_flip`: the coordinates after a flip.
* `FockGoncharov.AtlasSanity.FramedSystem.exists_coordinate_eq`,
  `FockGoncharov.AtlasSanity.FramedSystem.isIsomorphic_iff`: the systems with given coordinates.
-/

open Matrix Projectivization
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace FockGoncharov.AtlasSanity

variable {K : Type*} [Field K]

variable {E : Type*} {Γ : TrivalentRibbonGraph E}

/-- A framed `PGL₂`-local system on the trivalent ribbon graph `Γ`: a `PGL₂`-local system with an
invariant flag of the plane, a point of the projective line, at every hole. -/
abbrev FramedSystem (Γ : TrivalentRibbonGraph E) (K : Type*) [Field K] : Type _ :=
  FlaggedSystem Γ PGL(2, K) (ℙ K (Fin 2 → K)) 1

namespace FramedSystem

open FockGoncharov.TrivalentRibbonGraph RibbonGraphSanity FlipSanity FlaggedSystem

variable (L : FramedSystem Γ K)

/-- The cross-ratio of the flags of the four holes around the edge of `d`, in the fibre at the
start of the oriented edge `d`. The holes at the three corners there are, in the cyclic order, the
one on the left of `d`, the one opposite to `d` and the one on the right of `d`; the fourth is the
hole opposite to the edge at its other vertex. -/
noncomputable def edgeRatio (d : E × Bool) : K :=
  pointCrossRatio (L.flag d) (L.flag (Γ.rot d)) (L.flag (Γ.rot (Γ.rot d)))
    (L.transport (otherEnd d) • L.flag (Γ.rot (otherEnd d)))

/-- The coordinate of an edge, the cross-ratio of the flags of the four holes around it. -/
noncomputable def coordinate (e : E) : K :=
  L.edgeRatio (e, false)

theorem transport_otherEnd_mul (d : E × Bool) : L.transport (otherEnd d) * L.transport d = 1 :=
  L.transport_otherEnd d

/-- The flag of the hole on the right of an oriented edge is carried along by the transport. -/
theorem transport_smul_flag_rot_rot (d : E × Bool) :
    L.transport d • L.flag (Γ.rot (Γ.rot d)) = L.flag (otherEnd d) := by
  have h := L.transport_otherEnd_mul (otherEnd d)
  rw [otherEnd_otherEnd] at h
  rw [← transport_smul_flag_otherEnd, smul_smul, h, one_smul]

/-- The cross-ratio does not depend on the end from which it is counted. -/
theorem edgeRatio_otherEnd (d : E × Bool) : L.edgeRatio (otherEnd d) = L.edgeRatio d := by
  have h := L.transport_smul_flag_rot_rot (otherEnd d)
  rw [otherEnd_otherEnd] at h
  rw [edgeRatio, edgeRatio, otherEnd_otherEnd, ← pointCrossRatio_smul (L.transport (otherEnd d)),
    smul_smul (L.transport (otherEnd d)) (L.transport d), L.transport_otherEnd_mul, one_smul, h,
    transport_smul_flag_otherEnd, pointCrossRatio_shift_shift]

theorem edgeRatio_eq (d : E × Bool) : L.edgeRatio d = L.coordinate d.1 := by
  obtain ⟨e, b⟩ := d
  cases b
  · rfl
  · exact L.edgeRatio_otherEnd (e, false)

/-- When no coordinate is zero, the flags at the three corners of every vertex are different. -/
theorem flag_ne_flag_rot (h : ∀ e, L.coordinate e ≠ 0) (d : E × Bool) :
    L.flag d ≠ L.flag (Γ.rot d) := by
  have h1 := h d.1
  rw [← edgeRatio_eq, edgeRatio, pointCrossRatio, div_ne_zero_iff, mul_ne_zero_iff] at h1
  exact area_rep_ne_zero_iff.1 h1.1.1

/-- The flag opposite to an edge at its other vertex is none of the two flags beside the edge. -/
theorem flag_ne_opposite (h : ∀ d, L.flag d ≠ L.flag (Γ.rot d)) (d : E × Bool) :
    L.flag d ≠ L.transport (otherEnd d) • L.flag (Γ.rot (otherEnd d)) ∧
      L.flag (Γ.rot (Γ.rot d)) ≠ L.transport (otherEnd d) • L.flag (Γ.rot (otherEnd d)) := by
  have h1 := L.transport_smul_flag_rot_rot (otherEnd d)
  rw [otherEnd_otherEnd] at h1
  constructor
  · rw [← h1]
    exact fun e => h _ (smul_left_cancel _ e).symm
  · rw [← transport_smul_flag_otherEnd]
    exact fun e => h _ (smul_left_cancel _ e)

variable [DecidableEq E]

/-- The factor by which the flip at `k` multiplies the cross-ratio at an edge, for the end `d`. -/
noncomputable def flipFactor (k : E) (d : E × Bool) : K :=
  -pointCrossRatio (L.flag d) ((L.slide k d)⁻¹ • (L.flip k).flag ((Γ.flip k).rot d))
    (L.flag (Γ.rot (Γ.rot d))) (L.flag (Γ.rot d))

/-- The flip multiplies the cross-ratio at another edge by the factors of its two ends. -/
theorem edgeRatio_flip {k : E} (hk : ¬ Γ.IsLoop k) (h : ∀ d, L.flag d ≠ L.flag (Γ.rot d))
    {d : E × Bool} (hd : d.1 ≠ k) :
    FramedSystem.edgeRatio (L.flip k) d =
      L.edgeRatio d * L.flipFactor k d * L.flipFactor k (otherEnd d) := by
  have ho : (otherEnd d).1 ≠ k := hd
  have t1 := (L.flip_eq_of_ne hk ho).1
  have h3 := L.transport_smul_flag_rot_rot (otherEnd d)
  rw [otherEnd_otherEnd] at t1 h3
  have f3 : (L.flip k).flag ((Γ.flip k).rot ((Γ.flip k).rot d)) =
      L.slide k d • L.flag (Γ.rot (Γ.rot d)) := by
    rw [← transport_smul_flag_otherEnd, t1, (L.flip_eq_of_ne hk ho).2, smul_smul,
      inv_mul_cancel_right, mul_smul, transport_smul_flag_otherEnd]
  have key : FramedSystem.edgeRatio (L.flip k) d =
      pointCrossRatio (L.flag d) ((L.slide k d)⁻¹ • (L.flip k).flag ((Γ.flip k).rot d))
        (L.flag (Γ.rot (Γ.rot d)))
        (L.transport (otherEnd d) • (L.slide k (otherEnd d))⁻¹ •
          (L.flip k).flag ((Γ.flip k).rot (otherEnd d))) := by
    rw [edgeRatio, (L.flip_eq_of_ne hk hd).2, f3, t1, ← pointCrossRatio_smul (L.slide k d)⁻¹,
      inv_smul_smul, inv_smul_smul, mul_assoc, mul_smul, inv_smul_smul, mul_smul]
  have key' : pointCrossRatio (L.flag d) (L.flag (Γ.rot d)) (L.flag (Γ.rot (Γ.rot d)))
        (L.transport (otherEnd d) • (L.slide k (otherEnd d))⁻¹ •
          (L.flip k).flag ((Γ.flip k).rot (otherEnd d))) =
      L.edgeRatio d * L.flipFactor k (otherEnd d) := by
    rw [edgeRatio, ← pointCrossRatio_shift_shift (L.flag d), ← transport_smul_flag_otherEnd, ← h3,
      ← pointCrossRatio_smul (L.transport (otherEnd d))⁻¹,
      ← pointCrossRatio_shift_shift (L.transport (otherEnd d) • _) (L.flag (Γ.rot d)),
      ← pointCrossRatio_smul (L.transport (otherEnd d))⁻¹ (L.transport (otherEnd d) • _)]
    simp only [inv_smul_smul]
    exact pointCrossRatio_replace _ _ _ _ _ (h _) (h _)
  rw [key, pointCrossRatio_replace _ (L.flag (Γ.rot d)) _ _ _ (h _) (h _), key']
  exact mul_right_comm _ _ _

/-- After the flip of `k`, the hole opposite to each of the two other edges at a vertex of `k` is
the hole that was opposite to `k` at its other vertex. -/
theorem flag_flip_opposite {u : E × Bool} (hk : ¬ Γ.IsLoop u.1) :
    (L.slide u.1 (Γ.rot u))⁻¹ • (L.flip u.1).flag ((Γ.flip u.1).rot (Γ.rot u)) =
        L.transport (otherEnd u) • L.flag (Γ.rot (otherEnd u)) ∧
      (L.slide u.1 (Γ.rot (Γ.rot u)))⁻¹ •
          (L.flip u.1).flag ((Γ.flip u.1).rot (Γ.rot (Γ.rot u))) =
        L.transport (otherEnd u) • L.flag (Γ.rot (otherEnd u)) := by
  obtain ⟨k, b⟩ := u
  obtain ⟨-, f2, f3, -, f5, f6⟩ := flip_rot Γ k hk
  obtain ⟨sp, sq, sr, ss⟩ := L.slide_ends hk
  obtain ⟨a1, a2, a4, -, a3, -⟩ := L.flip_flag_ends hk
  have e : L.transport (k, true) = (L.transport (k, false))⁻¹ :=
    eq_inv_of_mul_eq_one_left (L.transport_otherEnd_mul (k, false))
  cases b
  · rw [f6, f2, a2, a3, sp, sq, inv_one, one_smul, one_smul, ← e]
    exact ⟨rfl, rfl⟩
  · rw [f3, f5, a1, a4, sr, ss, e, inv_inv]
    exact ⟨rfl, rfl⟩

/-- The factor at an end that follows an end of the flipped edge is `1 + X`. -/
theorem flipFactor_follow (h : ∀ d, L.flag d ≠ L.flag (Γ.rot d)) {u : E × Bool}
    (hk : ¬ Γ.IsLoop u.1) : L.flipFactor u.1 (Γ.rot u) = 1 + L.coordinate u.1 := by
  rw [flipFactor, (L.flag_flip_opposite hk).1, Γ.rot_rot_rot,
    neg_pointCrossRatio_follow _ _ _ _ (L.flag_ne_opposite h u).1 (h _), ← edgeRatio_eq]
  rfl

/-- The factor at an end that precedes an end of the flipped edge is `(1 + X⁻¹)⁻¹`. -/
theorem flipFactor_precede (h : ∀ d, L.flag d ≠ L.flag (Γ.rot d)) {u : E × Bool}
    (hk : ¬ Γ.IsLoop u.1) :
    L.flipFactor u.1 (Γ.rot (Γ.rot u)) = (1 + (L.coordinate u.1)⁻¹)⁻¹ := by
  rw [flipFactor, (L.flag_flip_opposite hk).2, Γ.rot_rot_rot, Γ.rot_rot_rot,
    neg_pointCrossRatio_precede _ _ _ _ (h u) (L.flag_ne_opposite h u).2, ← edgeRatio_eq]
  rfl

/-- At every other end there is no factor. -/
theorem flipFactor_of_ne (h : ∀ d, L.flag d ≠ L.flag (Γ.rot d)) {k : E} (hk : ¬ Γ.IsLoop k)
    {d : E × Bool} (hd : d.1 ≠ k) (hp : d ≠ Γ.rot (k, false)) (hq : d ≠ Γ.rot (Γ.rot (k, false)))
    (hr : d ≠ Γ.rot (k, true)) (hs : d ≠ Γ.rot (Γ.rot (k, true))) : L.flipFactor k d = 1 := by
  have hda : d ≠ (k, false) := fun e => hd (congrArg Prod.fst e)
  have hdb : d ≠ (k, true) := fun e => hd (congrArg Prod.fst e)
  have n1 : (Γ.rot d).1 ≠ k := fst_ne_of_ne k _ (fun e => hq (by rw [← Γ.rot_rot_rot d, e]))
    (fun e => hs (by rw [← Γ.rot_rot_rot d, e]))
  have s1 : L.slide k d = 1 := by rw [slide, if_neg hr, if_neg hs]
  have s2 : L.slide k (Γ.rot d) = 1 := by
    rw [slide, if_neg fun e => hdb (Γ.rot.injective e), if_neg fun e => hr (Γ.rot.injective e)]
  rw [flipFactor, flip_rot_of_ne Γ k d hda hdb hp hq hr hs, (L.flip_eq_of_ne hk n1).2, s1, s2,
    inv_one, one_smul, one_smul]
  exact neg_pointCrossRatio_self _ _ _ (h _) (h _)

/-- The factors at all the ends, by cases. -/
theorem flipFactor_eq (h : ∀ d, L.flag d ≠ L.flag (Γ.rot d)) {k : E} (hk : ¬ Γ.IsLoop k)
    {d : E × Bool} (hd : d.1 ≠ k) : L.flipFactor k d =
      ((if Γ.rot (k, false) = d then 1 + L.coordinate k else 1) *
        (if Γ.rot (k, true) = d then 1 + L.coordinate k else 1)) *
      ((if Γ.rot (Γ.rot (k, false)) = d then (1 + (L.coordinate k)⁻¹)⁻¹ else 1) *
        (if Γ.rot (Γ.rot (k, true)) = d then (1 + (L.coordinate k)⁻¹)⁻¹ else 1)) := by
  obtain ⟨⟨hpq, hpr, hps, hqr, hqs, hrs⟩, -, -⟩ := ends_ne Γ k hk
  by_cases e1 : Γ.rot (k, false) = d
  · subst e1
    rw [if_pos rfl, if_neg hpr.symm, if_neg hpq.symm, if_neg hps.symm, mul_one, mul_one, mul_one]
    exact L.flipFactor_follow h (u := (k, false)) hk
  by_cases e2 : Γ.rot (Γ.rot (k, false)) = d
  · subst e2
    rw [if_neg hpq, if_neg hqr.symm, if_pos rfl, if_neg hqs.symm, mul_one, mul_one, one_mul]
    exact L.flipFactor_precede h (u := (k, false)) hk
  by_cases e3 : Γ.rot (k, true) = d
  · subst e3
    rw [if_neg hpr, if_pos rfl, if_neg hqr, if_neg hrs.symm, mul_one, mul_one, one_mul]
    exact L.flipFactor_follow h (u := (k, true)) hk
  by_cases e4 : Γ.rot (Γ.rot (k, true)) = d
  · subst e4
    rw [if_neg hps, if_neg hrs, if_neg hqs, if_pos rfl, mul_one, one_mul, one_mul]
    exact L.flipFactor_precede h (u := (k, true)) hk
  rw [if_neg e1, if_neg e2, if_neg e3, if_neg e4, mul_one, mul_one]
  exact L.flipFactor_of_ne h hk hd (Ne.symm e1) (Ne.symm e2) (Ne.symm e3) (Ne.symm e4)

/-- The cross-ratio at the new edge is the inverse of the cross-ratio at the flipped edge. -/
theorem coordinate_flip_self {k : E} (hk : ¬ Γ.IsLoop k) :
    FramedSystem.coordinate (L.flip k) k = (L.coordinate k)⁻¹ := by
  obtain ⟨f1, f2, -, f4, -, -⟩ := flip_rot Γ k hk
  obtain ⟨a1, -, -, a2, a3, a4⟩ := L.flip_flag_ends hk
  have a5 : (L.flip k).transport (k, true) = 1 :=
    (if_neg hk).trans ((if_neg (by simp)).trans (if_pos rfl))
  rw [coordinate, edgeRatio]
  show pointCrossRatio _ _ _ ((L.flip k).transport (k, true) •
    (L.flip k).flag ((Γ.flip k).rot (k, true))) = _
  rw [a5, f1, f2, f4, a1, a2, a3, a4, one_smul, pointCrossRatio_shift]
  rfl

/-- **The rule for a flip is the change of the cross-ratios of the flags.** -/
theorem coordinate_flip (h : ∀ e, L.coordinate e ≠ 0) (k : E) :
    FramedSystem.coordinate (L.flip k) = xFlip Γ k L.coordinate := by
  funext e
  by_cases hk : Γ.IsLoop k
  · rw [xFlip, if_pos hk, coordinate, edgeRatio]
    simp only [L.flip_eq_of_isLoop hk, flip_of_isLoop Γ k hk]
    rfl
  by_cases he : e = k
  · subst he
    rw [L.coordinate_flip_self hk, xFlip, if_neg hk]
    exact (if_pos rfl).symm
  have ends : ∀ (x : E × Bool) (v : K), (if x = (e, false) then v else 1) *
      (if x = (e, true) then v else 1) = if x.1 = e then v else 1 := by
    rintro ⟨e', b⟩ v
    by_cases h' : e' = e
    · subst h'
      cases b <;> simp
    · simp [h']
  have hne := L.flag_ne_flag_rot h
  have h1 := L.edgeRatio_flip hk hne (d := (e, false)) he
  rw [L.flipFactor_eq hne hk (d := (e, false)) he,
    L.flipFactor_eq hne hk (d := otherEnd (e, false)) he] at h1
  rw [xFlip, if_neg hk]
  simp only [if_neg he, ← ends]
  refine h1.trans ?_
  show L.coordinate e * _ * _ = _
  have e1 : otherEnd (e, false) = (e, true) := rfl
  rw [e1]
  ring

section Frames

omit [DecidableEq E]

/-- The transformation of the projective line that permutes the points `∞, -1, 0` cyclically. -/
def turn (K : Type*) [Field K] : PGL(2, K) :=
  ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero !![-1, -1; 1, 0] (by simp [det_fin_two]))

/-- The involution of the projective line that exchanges `∞` with `0` and `-1` with `x`. -/
def cross (x : K) (hx : x ≠ 0) : PGL(2, K) :=
  ProjGenLinGroup.mk (GeneralLinearGroup.mkOfDetNeZero !![0, -x; 1, 0]
    (by simpa [det_fin_two] using hx))

/-- The three points `∞, -1, 0` follow one another. -/
theorem turn_smul : turn K • infinityPoint K = linePoint (-1) ∧
    turn K • linePoint (-1 : K) = linePoint 0 ∧
      turn K • linePoint (0 : K) = infinityPoint K := by
  refine ⟨mk_smul_mk_eq _ _ _ 1 fun i => ?_, mk_smul_mk_eq _ _ _ (-1) fun i => ?_,
    mk_smul_mk_eq _ _ _ (-1) fun i => ?_⟩ <;>
    fin_cases i <;> simp [GeneralLinearGroup.mkOfDetNeZero]

/-- The two pairs of points that are exchanged. -/
theorem cross_smul (x : K) (hx : x ≠ 0) : cross x hx • infinityPoint K = linePoint 0 ∧
    cross x hx • linePoint 0 = infinityPoint K ∧ cross x hx • linePoint (-1) = linePoint x ∧
      cross x hx • linePoint x = linePoint (-1) := by
  refine ⟨mk_smul_mk_eq _ _ _ 1 fun i => ?_, mk_smul_mk_eq _ _ _ (-x) fun i => ?_,
    mk_smul_mk_eq _ _ _ (-1) fun i => ?_, mk_smul_mk_eq _ _ _ x fun i => ?_⟩ <;>
    fin_cases i <;> simp [GeneralLinearGroup.mkOfDetNeZero]

theorem turn_pow_three : turn K ^ 3 = 1 := by
  obtain ⟨h0, h1, h2⟩ := turn_smul (K := K)
  refine eq_one_of_smul_eq ?_ ?_ ?_ <;>
    simp only [pow_succ, pow_zero, one_mul, mul_smul, h0, h1, h2]

theorem cross_mul_self (x : K) (hx : x ≠ 0) : cross x hx * cross x hx = 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := cross_smul x hx
  refine eq_one_of_smul_eq ?_ ?_ ?_ <;> simp only [mul_smul, h0, h1, h2, h3]

/-- **Every family of non-zero numbers is the family of coordinates of a framed local system.** -/
theorem exists_coordinate_eq (Γ : TrivalentRibbonGraph E) (x : E → K) (hx : ∀ e, x e ≠ 0) :
    ∃ L : FramedSystem Γ K, L.coordinate = x := by
  obtain ⟨n, hn⟩ := exists_position Γ
  obtain ⟨h0, h1, h2⟩ := turn_smul (K := K)
  let N : E × Bool → PGL(2, K) := fun d => turn K ^ (n d).val
  have hN : ∀ d, N (Γ.rot d) = N d * turn K := by
    intro d
    show turn K ^ (n (Γ.rot d)).val = turn K ^ (n d).val * turn K
    rw [hn]
    rcases (by decide : ∀ i : ZMod 3, i = 0 ∨ i = 1 ∨ i = 2) (n d) with e | e | e <;> rw [e]
    · exact pow_succ (turn K) 0
    · exact pow_succ (turn K) 1
    · exact turn_pow_three.symm.trans (pow_succ (turn K) 2)
  refine ⟨⟨fun d => N (otherEnd d) * cross (x d.1) (hx d.1) * (N d)⁻¹, fun d => ?_,
    fun d => N d • infinityPoint K, fun d => ?_⟩, funext fun e => ?_⟩
  · show N (otherEnd (otherEnd d)) * cross (x d.1) (hx d.1) * (N (otherEnd d))⁻¹ *
      (N (otherEnd d) * cross (x d.1) (hx d.1) * (N d)⁻¹) = 1
    rw [otherEnd_otherEnd, ← mul_assoc, ← mul_assoc, inv_mul_cancel_right, mul_assoc (N d),
      cross_mul_self, mul_one, mul_inv_cancel]
  · rw [← rot_left Γ d, hN, mul_smul, mul_smul, inv_smul_smul, (cross_smul _ _).1, mul_smul, h2]
  · show pointCrossRatio (N (e, false) • _) (N (Γ.rot (e, false)) • _)
      (N (Γ.rot (Γ.rot (e, false))) • _)
      ((N (e, false) * cross (x e) (hx e) * (N (e, true))⁻¹) • N (Γ.rot (e, true)) • _) = x e
    simp only [hN, mul_smul, h0, h1, inv_smul_smul, (cross_smul _ _).2.2.1, pointCrossRatio_smul,
      pointCrossRatio_infinity]

/-- The transports and the flags of a system with given non-zero coordinates, in frames at the
vertices. -/
theorem exists_frames (x : E → K) (hx : ∀ e, x e ≠ 0) (h : L.coordinate = x) :
    ∃ N : E × Bool → PGL(2, K), (∀ d, N (Γ.rot d) = N d * turn K) ∧
      (∀ d, L.flag d = N d • infinityPoint K) ∧
      ∀ d, L.transport d = N (otherEnd d) * cross (x d.1) (hx d.1) * (N d)⁻¹ := by
  obtain ⟨h0, h1, h2⟩ := turn_smul (K := K)
  have hne := L.flag_ne_flag_rot (h ▸ hx)
  choose N hN0 hN1 hN2 using fun d => exists_smul_eq_points (hne d) (hne (Γ.rot d))
    (fun e => hne (Γ.rot (Γ.rot d)) (by rw [Γ.rot_rot_rot, e]))
  refine ⟨N, fun d => eq_of_smul_eq_points ?_ ?_ ?_, fun d => (hN0 d).symm, fun d => ?_⟩
  · rw [hN0, mul_smul, h0, hN1]
  · rw [hN1, mul_smul, h1, hN2]
  · rw [hN2, mul_smul, h2, hN0, Γ.rot_rot_rot]
  · obtain ⟨c0, c1, c2, c3⟩ := cross_smul (x d.1) (hx d.1)
    refine eq_mul_inv_of_mul_eq (eq_of_smul_eq_points ?_ ?_ ?_)
    · rw [mul_smul, hN0, ← L.flag_left, mul_smul, c0, hN2, ← rot_left Γ d, Γ.rot_rot_rot]
    · have h3 := (L.edgeRatio_eq (otherEnd d)).trans (congrFun h d.1)
      rw [edgeRatio, otherEnd_otherEnd, ← hN0, ← hN1 (otherEnd d), ← hN2 (otherEnd d),
        ← pointCrossRatio_smul (N (otherEnd d))⁻¹, inv_smul_smul, inv_smul_smul,
        inv_smul_smul] at h3
      rw [mul_smul, hN1, mul_smul, c2, ← eq_linePoint (hx d.1) h3, smul_inv_smul]
    · have h3 := L.transport_otherEnd_mul (otherEnd d)
      rw [otherEnd_otherEnd] at h3
      rw [mul_smul, hN2, ← L.transport_smul_flag_otherEnd, smul_smul, h3, one_smul, mul_smul, c1,
        hN0]

/-- **A framed local system with non-zero coordinates is determined by them up to isomorphism.** -/
theorem isIsomorphic_iff (L' : FramedSystem Γ K) (h : ∀ e, L.coordinate e ≠ 0) :
    L.IsIsomorphic L' ↔ L'.coordinate = L.coordinate := by
  constructor
  · rintro ⟨η, h1, h2, h3⟩
    funext e
    rw [coordinate, edgeRatio, h2, h3, h3, h3, h3, h1, h1, h1, h1, otherEnd_otherEnd, smul_smul,
      inv_mul_cancel_right, mul_smul, pointCrossRatio_smul]
    rfl
  · intro h'
    obtain ⟨N, h1, h2, h3⟩ := L.exists_frames _ h rfl
    obtain ⟨N', h1', h2', h3'⟩ := FramedSystem.exists_frames L' _ h h'
    refine ⟨fun d => N' d * (N d)⁻¹, fun d => ?_, fun d => ?_, fun d => ?_⟩ <;> dsimp only
    · rw [h1, h1']
      group
    · rw [h3, h3']
      group
    · rw [h2, h2', mul_smul, inv_smul_smul]

end Frames

end FramedSystem

end FockGoncharov.AtlasSanity
