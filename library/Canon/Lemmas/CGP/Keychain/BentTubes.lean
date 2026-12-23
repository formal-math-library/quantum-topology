/-
Bent tubes in the cube and the ribbon diagram along their axes.
-/
import Canon.Lemmas.CGP.CylinderGraph
import Canon.Lemmas.CGP.UnitBall.Tube

/-!
# Bent tubes in the cube

The U-shaped tube of the unit ball, copied side by side in `n` slices of the cube and, for the
face at the bottom, turned by a half turn around a horizontal axis, gives `n` disjoint tubes with
both ends on one face.  The map `CGP.MarkDiscs.straighten` sends the `i`-th of them onto the
vertical tube of the `i`-th marked point of a decorated surface, orientation preserved, so a graph
of arcs in the cube is drawn in the cylinder over the surface as vertical ribbons.

## Main definitions and results

* `CGP.BentTube.turn`, `CGP.BentTube.piece`: the placed tubes, on the face given by a Boolean.
* `CGP.MarkDiscs.straighten`: the map onto the vertical tubes, with
  `CGP.MarkDiscs.contDiffOn_straighten`, `CGP.MarkDiscs.injOn_straighten`,
  `CGP.MarkDiscs.preservesAt_straighten`.
* `CGP.MarkDiscs.bentArc`, `CGP.MarkDiscs.bentFraming`: the arcs and their framings, sent to the
  vertical segments and to the framings of the vertical ribbons.
-/

open scoped Manifold ContDiff Topology
open BordismB RibbonGraphB Set Filter

noncomputable section

namespace CGP

namespace BentTube

open UnitBall

/-! ### Affine maps of the cube -/

/-- The linear part of `CGP.BentTube.turn`. -/
def turnLin (top : Bool) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (outward top • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      (outward top • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

/-- The identity of space for the top face; for the bottom face the half turn
`(x, y, z) ↦ (1 - x, y, 1 - z)`, which exchanges the two faces of the cube. -/
def turn (top : Bool) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((1 - outward top) / 2 + outward top * p.1, p.2.1,
    (1 - outward top) / 2 + outward top * p.2.2)

/-- Both signs square to one. -/
theorem outward_mul_self (top : Bool) : outward top * outward top = 1 := by
  cases top <;> simp [outward]

/-- Turning twice is the identity. -/
theorem turn_turn (top : Bool) (p : ℝ × ℝ × ℝ) : turn top (turn top p) = p := by
  cases top <;> simp [turn, outward]

/-- Turning has its linear part as differential. -/
theorem hasFDerivAt_turn (top : Bool) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (turn top) (turnLin top) p := by
  have h : turn top = fun p : ℝ × ℝ × ℝ =>
      turnLin top p + ((1 - outward top) / 2, 0, (1 - outward top) / 2) := by
    funext p
    simp [turn, turnLin, add_comm]
  rw [h]
  exact (turnLin top).hasFDerivAt.add_const _

/-- Turning is smooth. -/
theorem contDiff_turn (top : Bool) : ContDiff ℝ ∞ (turn top) := by
  unfold turn
  fun_prop

/-- Turning keeps the open cube. -/
theorem turn_mem_openCube (top : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) :
    turn top p ∈ openCube := by
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ := hp
  refine ⟨⟨⟨?_, ?_⟩, h3⟩, ?_, ?_⟩ <;> cases top <;> simp [turn, outward] <;> linarith

/-- The affine map which moves the cube into the `i`-th of `n` slices. -/
def shift (n : ℕ) (i : Fin n) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1, ((i : ℕ) + p.2.1) / n, p.2.2)

/-- The linear part of `CGP.BentTube.shift`. -/
def shiftLin (n : ℕ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    (((n : ℝ)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

/-- The number of slices of a slice is positive. -/
theorem cast_pos_of_fin {n : ℕ} (i : Fin n) : (0 : ℝ) < n :=
  Nat.cast_pos.2 i.pos

/-- Moving into a slice has its linear part as differential. -/
theorem hasFDerivAt_shift (n : ℕ) (i : Fin n) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (shift n i) (shiftLin n) p := by
  have h : shift n i = fun p : ℝ × ℝ × ℝ =>
      shiftLin n p + ((0, ((i : ℕ) : ℝ) / n, 0) : ℝ × ℝ × ℝ) := by
    funext p
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [shift, shiftLin]
    ring
  rw [h]
  exact (shiftLin n).hasFDerivAt.add_const _

/-- Moving into a slice keeps the open cube. -/
theorem shift_mem_openCube {n : ℕ} (i : Fin n) {p : ℝ × ℝ × ℝ} (hp : p ∈ openCube) :
    shift n i p ∈ openCube := by
  obtain ⟨⟨h1, h3, h4⟩, h5⟩ := hp
  have hn := cast_pos_of_fin i
  have hi : ((i : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast i.2
  refine ⟨⟨h1, ?_, ?_⟩, h5⟩
  · show 0 < ((i : ℕ) + p.2.1) / (n : ℝ)
    positivity
  · show ((i : ℕ) + p.2.1) / (n : ℝ) < 1
    rw [div_lt_one hn]
    linarith

/-- Two points moved into slices coincide only if the slices and the points coincide, when the
second coordinates lie in `(0, 1)`. -/
theorem shift_inj {n : ℕ} {i j : Fin n} {p q : ℝ × ℝ × ℝ} (hp : p.2.1 ∈ Ioo (0 : ℝ) 1)
    (hq : q.2.1 ∈ Ioo (0 : ℝ) 1) (h : shift n i p = shift n j q) : i = j ∧ p = q := by
  simp only [shift, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  rw [div_left_inj' (cast_pos_of_fin i).ne'] at h2
  have h4 : (i : ℕ) = (j : ℕ) := by
    have a : ((i : ℕ) : ℝ) < (j : ℕ) + 1 := by linarith [hp.1, hq.2]
    have b : ((j : ℕ) : ℝ) < (i : ℕ) + 1 := by linarith [hp.2, hq.1]
    norm_cast at a b
    omega
  have hij : i = j := Fin.ext h4
  subst hij
  exact ⟨rfl, Prod.ext h1 (Prod.ext (by linarith) h3)⟩

/-! ### The placed tubes -/

/-- The `i`-th tube on the face `top`. -/
def piece (n : ℕ) (top : Bool) (i : Fin n) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  turn top (shift n i (cubeTube p))

/-- The inverse of the two affine maps of a piece. -/
def unplace (n : ℕ) (top : Bool) (i : Fin n) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((turn top q).1, n * (turn top q).2.1 - (i : ℕ), (turn top q).2.2)

/-- Undoing the two affine maps of a piece gives the U-shaped tube. -/
theorem unplace_piece (n : ℕ) (top : Bool) (i : Fin n) (p : ℝ × ℝ × ℝ) :
    unplace n top i (piece n top i p) = cubeTube p := by
  have hn := (cast_pos_of_fin i).ne'
  rw [unplace, piece, turn_turn]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  simp only [shift]
  field_simp
  ring

/-- The two affine maps of a piece undo `CGP.BentTube.unplace`. -/
theorem turn_shift_unplace (n : ℕ) (top : Bool) (i : Fin n) (q : ℝ × ℝ × ℝ) :
    turn top (shift n i (unplace n top i q)) = q := by
  have hn := (cast_pos_of_fin i).ne'
  have h : shift n i (unplace n top i q) = turn top q := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    simp only [shift, unplace]
    field_simp
    ring
  rw [h, turn_turn]

/-- The map `unplace` is smooth. -/
theorem contDiff_unplace (n : ℕ) (top : Bool) (i : Fin n) :
    ContDiff ℝ ∞ (unplace n top i) := by
  unfold unplace turn
  fun_prop

/-- The pieces are smooth. -/
theorem contDiff_piece (n : ℕ) (top : Bool) (i : Fin n) : ContDiff ℝ ∞ (piece n top i) := by
  have h : ContDiff ℝ ∞ (shift n i) := by
    unfold shift
    fun_prop
  exact (contDiff_turn top).comp (h.comp contDiff_cubeTube)

/-- The differential of a piece. -/
theorem fderiv_piece (n : ℕ) (top : Bool) (i : Fin n) (p v : ℝ × ℝ × ℝ) :
    fderiv ℝ (piece n top i) p v = turnLin top (shiftLin n (fderiv ℝ cubeTube p v)) := by
  have h := (hasFDerivAt_turn top _).comp p
    ((hasFDerivAt_shift n i _).comp p
      (contDiff_cubeTube.differentiable (by simp) p).hasFDerivAt)
  rw [show piece n top i = turn top ∘ (shift n i ∘ cubeTube) from rfl, h.fderiv]
  rfl

/-- The pieces have positive Jacobian near their axes. -/
theorem det3_fderiv_piece_pos (n : ℕ) (top : Bool) (i : Fin n) {p : ℝ × ℝ × ℝ}
    (hp : -(1 / 4) < p.2.2) :
    0 < det3 (fderiv ℝ (piece n top i) p (1, 0, 0)) (fderiv ℝ (piece n top i) p (0, 1, 0))
      (fderiv ℝ (piece n top i) p (0, 0, 1)) := by
  have hR : 0 < 1 / 4 + p.2.2 := by linarith
  have h := bend_det_pos p.1 hR
  have hn := cast_pos_of_fin i
  have hcube : 0 < det3 (fderiv ℝ cubeTube p (1, 0, 0)) (fderiv ℝ cubeTube p (0, 1, 0))
      (fderiv ℝ cubeTube p (0, 0, 1)) := by
    rw [fderiv_cubeTube_one, fderiv_cubeTube_two, fderiv_cubeTube_three]
    simp only [det3]
    nlinarith
  simp only [fderiv_piece]
  rw [det3_map (turnLin top), det3_map (shiftLin n)]
  refine mul_pos ?_ (mul_pos ?_ hcube)
  · cases top <;> simp [det3, turnLin, outward]
  · simp [det3, shiftLin]
    exact i.pos

/-- Every point of a placed tube lies in the open cube. -/
theorem piece_mem_openCube (n : ℕ) (top : Bool) (i : Fin n) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ tubeDomain) : piece n top i p ∈ openCube :=
  turn_mem_openCube top (shift_mem_openCube i (cubeTube_mem_openCube hp))

/-- The placed tubes are disjoint, with their ends. -/
theorem piece_inj {n : ℕ} {top : Bool} {i j : Fin n} {p q : ℝ × ℝ × ℝ}
    (hp : |p.2.1| < 1 / 2) (hq : |q.2.1| < 1 / 2) (h : piece n top i p = piece n top j q) :
    i = j ∧ cubeTube p = cubeTube q := by
  have h' := congrArg (turn top) h
  simp only [piece, turn_turn] at h'
  rw [abs_lt] at hp hq
  exact shift_inj ⟨by simp only [cubeTube]; linarith [hp.1],
      by simp only [cubeTube]; linarith [hp.2]⟩
    ⟨by simp only [cubeTube]; linarith [hq.1], by simp only [cubeTube]; linarith [hq.2]⟩ h'

/-- Points of the domain have second coordinate of absolute value less than `1/2`. -/
theorem abs_lt_half_of_mem_tubeDomain {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    |p.2.1| < 1 / 2 := by
  obtain ⟨⟨h1, h2⟩, -⟩ := abs_lt_of_mem_tubeDomain hp
  rw [abs_lt]
  constructor <;> linarith

/-- The union of the placed tubes. -/
def nhd (n : ℕ) (top : Bool) : Set (ℝ × ℝ × ℝ) :=
  {q | ∃ i, unplace n top i q ∈ tubeNhd}

/-- The union of the placed tubes is open. -/
theorem isOpen_nhd (n : ℕ) (top : Bool) : IsOpen (nhd n top) := by
  have h : nhd n top = ⋃ i, unplace n top i ⁻¹' tubeNhd := by
    ext q
    simp [nhd]
  rw [h]
  exact isOpen_iUnion fun i => isOpen_tubeNhd.preimage (contDiff_unplace n top i).continuous

/-- A point of the union of the placed tubes is the image of one point of the domain. -/
theorem exists_piece_of_mem_nhd {n : ℕ} {top : Bool} {q : ℝ × ℝ × ℝ} (hq : q ∈ nhd n top) :
    ∃ i, ∃ p ∈ tubeDomain, piece n top i p = q := by
  obtain ⟨i, p, hp, hpq⟩ := hq
  exact ⟨i, p, hp, by rw [piece, hpq, turn_shift_unplace]⟩

/-- The placed tubes lie in their union. -/
theorem piece_mem_nhd (n : ℕ) (top : Bool) (i : Fin n) {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    piece n top i p ∈ nhd n top :=
  ⟨i, p, hp, (unplace_piece n top i p).symm⟩

/-- The index and the parameter of a point of the union of the placed tubes are determined. -/
theorem piece_injOn {n : ℕ} {top : Bool} {i j : Fin n} {p q : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain)
    (hq : q ∈ tubeDomain) (h : piece n top i p = piece n top j q) : i = j ∧ p = q :=
  let h' := piece_inj (abs_lt_half_of_mem_tubeDomain hp) (abs_lt_half_of_mem_tubeDomain hq) h
  ⟨h'.1, injOn_cubeTube hp hq h'.2⟩

end BentTube

namespace MarkDiscs

open BentTube UnitBall

variable {r : ℕ} {S : DecoratedSurface r} {n : ℕ} (D : MarkDiscs S n)

/-- The factor from the tube coordinates to the squares of the cube. -/
def slope (n : ℕ) : ℝ :=
  4 / (n + 1)

/-- The factor is positive. -/
theorem slope_pos (n : ℕ) : 0 < slope n := by
  unfold slope
  positivity

/-- The straight tube over the square of the `i`-th point, in the tube coordinates. -/
def line (n : ℕ) (i : Fin n) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  ((tubeCentre n i).1 + slope n * p.2.1, (tubeCentre n i).2 - slope n * p.2.2, (1 - p.1) / 2)

/-- The straight tube is smooth. -/
theorem contDiff_line (n : ℕ) (i : Fin n) : ContDiff ℝ ∞ (line n i) := by
  unfold line
  fun_prop

/-- The linear part of the straight tube. -/
def lineLin (n : ℕ) : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ :=
  (slope n • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
    (((-slope n) • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).prod
      ((-(1 / 2 : ℝ)) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))

/-- The straight tube has its linear part as differential. -/
theorem hasFDerivAt_line (n : ℕ) (i : Fin n) (p : ℝ × ℝ × ℝ) :
    HasFDerivAt (line n i) (lineLin n) p := by
  have h : line n i = fun p : ℝ × ℝ × ℝ =>
      lineLin n p + ((tubeCentre n i).1, (tubeCentre n i).2, 1 / 2) := by
    funext p
    simp [line, lineLin]
    exact ⟨by ring, by ring, by ring⟩
  rw [h]
  exact (lineLin n).hasFDerivAt.add_const _

/-- The straight tube lies over the square of its point. -/
theorem line_mem_tube (i : Fin n) {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    ((line n i p).1, (line n i p).2.1) ∈ tube n i := by
  obtain ⟨⟨ha1, ha2⟩, hb1, hb2⟩ := abs_lt_of_mem_tubeDomain hp
  have hs := slope_pos n
  have hw : slope n * (1 / 8) = tubeWidth n := by
    unfold slope tubeWidth
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · show |(tubeCentre n i).1 + slope n * p.2.1 - (tubeCentre n i).1| < tubeWidth n
    rw [add_sub_cancel_left, ← hw, abs_mul, abs_of_pos hs]
    exact mul_lt_mul_of_pos_left (abs_lt.2 ⟨ha1, ha2⟩) hs
  · show |(tubeCentre n i).2 - slope n * p.2.2 - (tubeCentre n i).2| < tubeWidth n
    rw [sub_sub_cancel_left, abs_neg, ← hw, abs_mul, abs_of_pos hs]
    exact mul_lt_mul_of_pos_left (abs_lt.2 ⟨hb1, hb2⟩) hs

/-- The straight tube over the square of a point maps the domain into the domain of the chart of
the vertical tubes. -/
theorem line_mem_nhd (i : Fin n) {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) : line n i p ∈ D.nhd := by
  refine ⟨⟨i, line_mem_tube i hp⟩, ?_⟩
  obtain ⟨h1, h2⟩ := abs_lt.1 hp.1
  show (1 - p.1) / 2 ∈ Ioo (0 : ℝ) 1
  constructor <;> linarith

/-- The map of the placed tubes onto the vertical tubes. -/
def straighten (n : ℕ) (top : Bool) (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  open Classical in
  if h : ∃ i, unplace n top i q ∈ tubeNhd then
    line n h.choose (Function.invFunOn cubeTube tubeDomain (unplace n top h.choose q))
  else q

/-- The map `straighten` on the `i`-th placed tube. -/
theorem straighten_piece (top : Bool) (i : Fin n) {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    straighten n top (piece n top i p) = line n i p := by
  have h : ∃ j, unplace n top j (piece n top i p) ∈ tubeNhd := piece_mem_nhd n top i hp
  obtain ⟨p', hp', hpp'⟩ := h.choose_spec
  have hj : piece n top h.choose p' = piece n top i p := by
    rw [piece, hpp', turn_shift_unplace]
  obtain ⟨hij, -⟩ := piece_injOn hp' hp hj
  rw [straighten, dif_pos h, hij, unplace_piece, invFunOn_cubeTube hp]

/-- Near a point of a placed tube the map `straighten` is the straight tube after the inverse
of the U-shaped tube. -/
theorem straighten_eventuallyEq (top : Bool) (i : Fin n) {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    straighten n top =ᶠ[𝓝 (piece n top i p)] fun q =>
      line n i (Function.invFunOn cubeTube tubeDomain (unplace n top i q)) := by
  have hU : unplace n top i ⁻¹' tubeNhd ∈ 𝓝 (piece n top i p) :=
    (isOpen_tubeNhd.preimage (contDiff_unplace n top i).continuous).mem_nhds
      ⟨p, hp, (unplace_piece n top i p).symm⟩
  filter_upwards [hU] with q ⟨p', hp', hq⟩
  have hq' : piece n top i p' = q := by rw [piece, hq, turn_shift_unplace]
  rw [← hq', straighten_piece top i hp', unplace_piece, invFunOn_cubeTube hp']

/-- The map `straighten` is smooth at the points of the placed tubes. -/
theorem contDiffAt_straighten (top : Bool) (i : Fin n) {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain) :
    ContDiffAt ℝ ∞ (straighten n top) (piece n top i p) := by
  refine ContDiffAt.congr_of_eventuallyEq ?_ (straighten_eventuallyEq top i hp)
  have h : ContDiffAt ℝ ∞ (Function.invFunOn cubeTube tubeDomain)
      (unplace n top i (piece n top i p)) := by
    rw [unplace_piece]
    exact contDiffAt_invFunOn_cubeTube hp
  exact (contDiff_line n i).contDiffAt.comp _ (h.comp _ (contDiff_unplace n top i).contDiffAt)

/-- The map `straighten` is smooth on the placed tubes. -/
theorem contDiffOn_straighten (top : Bool) :
    ContDiffOn ℝ ∞ (straighten n top) (BentTube.nhd n top) := by
  intro q hq
  obtain ⟨i, p, hp, rfl⟩ := exists_piece_of_mem_nhd hq
  exact (contDiffAt_straighten top i hp).contDiffWithinAt

/-- The map `straighten` sends the placed tubes into the vertical tubes. -/
theorem straighten_mem_nhd (top : Bool) {q : ℝ × ℝ × ℝ} (hq : q ∈ BentTube.nhd n top) :
    straighten n top q ∈ D.nhd := by
  obtain ⟨i, p, hp, rfl⟩ := exists_piece_of_mem_nhd hq
  rw [straighten_piece top i hp]
  exact D.line_mem_nhd i hp

/-- The map `straighten` is injective on the placed tubes. -/
theorem injOn_straighten (top : Bool) : InjOn (straighten n top) (BentTube.nhd n top) := by
  intro q hq q' hq' h
  obtain ⟨i, p, hp, rfl⟩ := exists_piece_of_mem_nhd hq
  obtain ⟨j, p', hp', rfl⟩ := exists_piece_of_mem_nhd hq'
  rw [straighten_piece top i hp, straighten_piece top j hp'] at h
  have hij : i = j := eq_of_mem_tube (line_mem_tube i hp) (h ▸ line_mem_tube j hp')
  subst hij
  simp only [line, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have hs := (slope_pos n).ne'
  have ha : p.2.1 = p'.2.1 := mul_left_cancel₀ hs (by linarith)
  have hb : p.2.2 = p'.2.2 := mul_left_cancel₀ hs (by linarith)
  rw [show p = p' from Prod.ext (by linarith) (Prod.ext ha hb)]

/-- The chain rule along a placed tube. -/
theorem fderiv_straighten_comp (top : Bool) (i : Fin n) {p : ℝ × ℝ × ℝ} (hp : p ∈ tubeDomain)
    (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (straighten n top) (piece n top i p) (fderiv ℝ (piece n top i) p v) =
      lineLin n v := by
  have hcomp : fderiv ℝ (straighten n top ∘ piece n top i) p =
      (fderiv ℝ (straighten n top) (piece n top i p)).comp (fderiv ℝ (piece n top i) p) :=
    fderiv_comp p ((contDiffAt_straighten top i hp).differentiableAt (by simp))
      ((contDiff_piece n top i).differentiable (by simp) p)
  have heq : straighten n top ∘ piece n top i =ᶠ[𝓝 p] line n i := by
    filter_upwards [isOpen_tubeDomain.mem_nhds hp] with p' hp'
    exact straighten_piece top i hp'
  rw [← (hasFDerivAt_line n i p).fderiv, ← heq.fderiv_eq, hcomp]
  rfl

/-- The map `straighten` preserves the orientation of space. -/
theorem preservesAt_straighten (top : Bool) {q : ℝ × ℝ × ℝ} (hq : q ∈ BentTube.nhd n top) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ × ℝ) spaceOrientation) (straighten n top) q := by
  obtain ⟨i, p, hp, rfl⟩ := exists_piece_of_mem_nhd hq
  have hpiece := det3_fderiv_piece_pos n top i (p := p)
    (by linarith [(abs_lt_of_mem_tubeDomain hp).2.1])
  have h := det3_map (fderiv ℝ (straighten n top) (piece n top i p))
    (fderiv ℝ (piece n top i) p (1, 0, 0)) (fderiv ℝ (piece n top i) p (0, 1, 0))
    (fderiv ℝ (piece n top i) p (0, 0, 1))
  rw [fderiv_straighten_comp top i hp, fderiv_straighten_comp top i hp,
    fderiv_straighten_comp top i hp] at h
  have hline : 0 < det3 (lineLin n (1, 0, 0)) (lineLin n (0, 1, 0)) (lineLin n (0, 0, 1)) := by
    have := slope_pos n
    simp [det3, lineLin]
    positivity
  rw [h] at hline
  have hpos := (mul_pos_iff_of_pos_right hpiece).1 hline
  refine Manifold.Orientation.preservesAt_of_basis_det_pos (n := 3) finrank_space finrank_space
    (Module.Basis.ofEquivFun spaceCoord) (Module.Basis.ofEquivFun spaceCoord) rfl rfl ?_
  have hfun : (fun j => mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) (straighten n top)
      (piece n top i p) ((Module.Basis.ofEquivFun spaceCoord) j)) =
      fun j => fderiv ℝ (straighten n top) (piece n top i p)
        ((Module.Basis.ofEquivFun spaceCoord) j) := by
    funext j
    rw [mfderiv_eq_fderiv]
    rfl
  have hd := det_spaceCoord_eq_det3 fun j => fderiv ℝ (straighten n top) (piece n top i p)
    ((Module.Basis.ofEquivFun spaceCoord) j)
  rw [ofEquivFun_spaceCoord_apply.1, ofEquivFun_spaceCoord_apply.2.1,
    ofEquivFun_spaceCoord_apply.2.2] at hd
  refine lt_of_lt_of_eq hpos ?_
  exact hd.symm.trans (congrArg (Module.Basis.ofEquivFun spaceCoord).det hfun.symm)

/-! ### The arcs and their framings -/

/-- The vector of the tube coordinates over the framing vector of the `i`-th vertical ribbon. -/
def bentDir (i : Fin n) : ℝ × ℝ × ℝ :=
  (0, (D.frame i).1 / slope n, -(D.frame i).2 / slope n)

/-- The `i`-th arc on the face `top`: the axis of the `i`-th placed tube. -/
def bentArc (n : ℕ) (top : Bool) (i : Fin n) (s : ℝ) : ℝ × ℝ × ℝ :=
  piece n top i (1 - 2 * s, 0, 0)

/-- The framing of the `i`-th arc. -/
def bentFraming (top : Bool) (i : Fin n) (s : ℝ) : ℝ × ℝ × ℝ :=
  fderiv ℝ (piece n top i) (1 - 2 * s, 0, 0) (D.bentDir i)

/-- The axis of the tubes, between its ends, lies in the domain. -/
theorem axis_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ) ∈ tubeDomain := by
  refine ⟨?_, by norm_num⟩
  show |1 - 2 * s| < 1
  rw [abs_lt]
  constructor <;> linarith [hs.1, hs.2]

/-- The velocity of an arc. -/
theorem hasDerivAt_bentArc (top : Bool) (i : Fin n) (s : ℝ) :
    HasDerivAt (bentArc n top i) (fderiv ℝ (piece n top i) (1 - 2 * s, 0, 0) (-2, 0, 0)) s := by
  have h1 : HasDerivAt (fun s : ℝ => ((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ)) ((-2 : ℝ), 0, 0) s := by
    refine HasDerivAt.prodMk ?_ (hasDerivAt_const s _)
    simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).const_sub 1
  exact ((contDiff_piece n top i).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s h1

/-- The arcs are smooth. -/
theorem contDiff_bentArc (top : Bool) (i : Fin n) : ContDiff ℝ ∞ (bentArc n top i) :=
  (contDiff_piece n top i).comp (by fun_prop)

/-- The framings are smooth. -/
theorem contDiff_bentFraming (top : Bool) (i : Fin n) : ContDiff ℝ ∞ (D.bentFraming top i) := by
  have h := ((contDiff_piece n top i).fderiv_right (m := ∞) (by simp)).comp
    (show ContDiff ℝ ∞ fun s : ℝ => ((1 - 2 * s, 0, 0) : ℝ × ℝ × ℝ) by fun_prop)
  exact h.clm_apply contDiff_const

/-- The vector over a framing vector is not zero. -/
theorem bentDir_ne_zero (i : Fin n) : D.bentDir i ≠ 0 := by
  intro h
  have hs := (slope_pos n).ne'
  simp [bentDir, hs] at h
  exact D.frame_ne_zero i (Prod.ext h.1 h.2)

/-- The framing of an arc is nowhere tangent to it. -/
theorem linearIndependent_bentFraming (top : Bool) (i : Fin n) (s : ℝ) :
    LinearIndependent ℝ ![deriv (bentArc n top i) s, D.bentFraming top i s] := by
  rw [(hasDerivAt_bentArc top i s).deriv, LinearIndependent.pair_iff]
  intro a b hab
  rw [bentFraming, ← map_smul, ← map_smul, ← map_add] at hab
  have hinj := injective_of_det3_pos _
    (det3_fderiv_piece_pos n top i (p := (1 - 2 * s, 0, 0)) (by norm_num))
  have h0 := hinj (hab.trans (map_zero _).symm)
  simp only [bentDir, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk_eq_zero, mul_zero,
    add_zero, zero_add] at h0
  obtain ⟨ha, hb1, hb2⟩ := h0
  refine ⟨by linarith, ?_⟩
  by_contra hb
  exact D.bentDir_ne_zero i (by
    rw [bentDir, (mul_eq_zero.1 hb1).resolve_left hb, (mul_eq_zero.1 hb2).resolve_left hb]
    rfl)

/-- The straightened arc is the vertical segment. -/
theorem straighten_bentArc (top : Bool) (i : Fin n) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    straighten n top (bentArc n top i s) = ((tubeCentre n i).1, (tubeCentre n i).2, s) := by
  rw [bentArc, straighten_piece top i (axis_mem hs)]
  simp [line]

/-- The straightened velocity is vertical. -/
theorem fderiv_straighten_velocity (top : Bool) (i : Fin n) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    fderiv ℝ (straighten n top) (bentArc n top i s) (deriv (bentArc n top i) s) = (0, 0, 1) := by
  rw [(hasDerivAt_bentArc top i s).deriv, bentArc, fderiv_straighten_comp top i (axis_mem hs)]
  simp [lineLin]

/-- The straightened framing is the framing of the vertical ribbon. -/
theorem fderiv_straighten_bentFraming (top : Bool) (i : Fin n) {s : ℝ}
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    fderiv ℝ (straighten n top) (bentArc n top i s) (D.bentFraming top i s) =
      ((D.frame i).1, (D.frame i).2, 0) := by
  have := (slope_pos n).ne'
  rw [bentArc, bentFraming, fderiv_straighten_comp top i (axis_mem hs)]
  simp [lineLin, bentDir]
  constructor <;> field_simp

end MarkDiscs

end CGP
