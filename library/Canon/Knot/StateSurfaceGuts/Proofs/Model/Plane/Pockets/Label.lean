/-
The white face seen from a point below the plane.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Body
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.LevelPlace
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.LowerLoops
import Canon.Knot.StateSurfaceGuts.Proofs.Model.Plane.Pockets.Section
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Jordan.Eilenberg
import Canon.Lemmas.SkeinStructure.StateSurface.UpperRegion

/-!
# The white face seen from a point below the plane

Below the plane, off the cans, the bands, the tubes of the undercrossing arcs and the body of a
level, a point is far out or in the layer above the body. Outside the diamonds of the boxes it sees
the face of the plane under its projection, in a diamond the face on its side of the middle leaf.
This face is locally constant, and next to a white point it is the face of that point.

## Main definitions

* `SkeinStructure.StateSurface.BoxSystem.plugs`: the closed tubes of the undercrossing arcs.
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.pocketLabel`: the face seen from a point.

## Main results

* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.eventually_pocketLabel`
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.eventually_pocketLabel_white`
* `SkeinStructure.StateSurface.BoxSystem.StateDiscs.pocketLabel_of_far`
-/

open Real Set Filter Topology Metric

noncomputable section

namespace SkeinStructure.StateSurface.BoxSystem

open Diagram Diagram.PlaneDiagram SkeinStructure.Guts.BoxLeaf

variable {n : ℕ} {D : PlaneDiagram n} (X : BoxSystem D)

/-- The tubes of radius `r` about the middle halves of the undercrossing arcs. -/
def plugs (r : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {P | ∃ x p ζ, |p| ≤ 1 / 2 ∧ ‖ζ + 1‖ ≤ r ∧ P = X.sectionPoint (1 / 4) x p ζ}

/-- The closed diamonds of the boxes. -/
def diamonds : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ x, X.boxPlane x '' (Icc (-1) 1 ×ˢ Icc (-1) 1)

/-- The diamonds are compact. -/
theorem isCompact_diamonds : IsCompact X.diamonds :=
  isCompact_iUnion fun x => (isCompact_Icc.prod isCompact_Icc).image (X.continuous_boxPlane x)

/-- The coordinates stay in the wide square. -/
theorem boxPlane_mem_box (x : D.crossings) {a : ℝ × ℝ} (hp : |a.1| ≤ 2) (hq : |a.2| ≤ 2) :
    X.boxPlane x a ∈ X.box x '' wide := by
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  exact ⟨_, ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, rfl⟩

/-- Coordinates in two boxes with one image are equal. -/
theorem boxPlane_inj {x y : D.crossings} {a b : ℝ × ℝ} (ha : |a.1| ≤ 2 ∧ |a.2| ≤ 2)
    (hb : |b.1| ≤ 2 ∧ |b.2| ≤ 2) (e : X.boxPlane x a = X.boxPlane y b) : x = y ∧ a = b := by
  obtain rfl : x = y := by
    by_contra hne
    exact disjoint_left.1 (X.disjoint_box hne) (X.boxPlane_mem_box x ha.1 ha.2)
      (e ▸ X.boxPlane_mem_box y hb.1 hb.2)
  exact ⟨rfl, X.injOn_boxPlane x ha hb e⟩

/-- Near a point the coordinates of a box in space cover all points. -/
theorem nhds_le_map_boxSpace (x : D.crossings) {Q : ℝ × ℝ × ℝ} (hp : |Q.1| < 2)
    (hq : |Q.2.1| < 2) : 𝓝 (X.boxSpace x Q) ≤ Filter.map (X.boxSpace x) (𝓝 Q) := by
  intro U hU
  have hdom : IsOpen {Q : ℝ × ℝ × ℝ | |Q.1| < 2 ∧ |Q.2.1| < 2} :=
    (isOpen_lt (by fun_prop) continuous_const).and (isOpen_lt (by fun_prop) continuous_const)
  obtain ⟨V, hVU, hVo, hQV⟩ := _root_.mem_nhds_iff.1 (Filter.inter_mem hU (hdom.mem_nhds ⟨hp, hq⟩))
  have hinj : InjOn (X.boxSpace x) V := fun A hA B hB e => by
    obtain ⟨e1, e2⟩ := lift_inj.1 e
    obtain ⟨e3, e4⟩ := Prod.ext_iff.1 (X.injOn_boxPlane x
      (show (A.1, A.2.1) ∈ {P : ℝ × ℝ | |P.1| ≤ 2 ∧ |P.2| ≤ 2} from
        ⟨(hVU hA).2.1.le, (hVU hA).2.2.le⟩)
      (show (B.1, B.2.1) ∈ {P : ℝ × ℝ | |P.1| ≤ 2 ∧ |P.2| ≤ 2} from
        ⟨(hVU hB).2.1.le, (hVU hB).2.2.le⟩) e1)
    exact Prod.ext e3 (Prod.ext e4 e2)
  have hcont : Continuous (X.boxSpace x) := liftHomeo.continuous.comp
    (((X.continuous_boxPlane x).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
      |>.prodMk (continuous_snd.comp continuous_snd))
  refine mem_of_superset ((Brouwer.isOpen_image_of_injOn_of_finrank_eq (by simp) hVo
    hcont.continuousOn hinj).mem_nhds (mem_image_of_mem _ hQV)) ?_
  rintro _ ⟨A, hA, rfl⟩
  exact (hVU hA).1

/-- Band, tube and middle leaf of a box are in the bands, the plugs and the body of a level. -/
theorem boxSpace_mem_of_midCut (x : D.crossings) {r R s : ℝ} (hs : -1 ≤ s) {Q : ℝ × ℝ × ℝ}
    (hp : Q.1 ∈ Icc (-1 : ℝ) 1) (h : Q ∈ midCut bandProfile r crossingWidth) :
    X.boxSpace x Q ∈ band (X.box x) (fun u => 1 / 4 * profile u) (fun u => -(1 / 4 * profile u)) ∪
      X.plugs r ∪ X.underBody r R s := by
  obtain ⟨p, q, z⟩ := Q
  rcases h with ⟨u, hu, e⟩ | ⟨hp2, hρ⟩ | ⟨l, hl, e⟩
  · rw [e]
    exact Or.inl (Or.inl (X.boxSpace_mem_band x hp hu))
  · refine Or.inl (Or.inr ⟨x, p, sectionCoord bandProfile (p, q, z) - 1, hp2, by simpa using hρ,
      ?_⟩)
    obtain ⟨e1, e2⟩ := Complex.ext_iff.1 (sectionCoord_mul isHeight_bandProfile (p, q, z))
    simp only [Complex.mul_re, Complex.mul_im, bandProfile] at e1 e2
    simp only [sectionPoint, boxSpace, boxPlane, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.one_re, Complex.one_im]
    congr 2
    · ext <;> simp only <;> linarith
    · linarith
  · refine Or.inr (Or.inr (mem_iUnion.2 ⟨x, _, ⟨p, hp, 0, ?_, l, hl, e⟩, rfl⟩))
    constructor <;> linarith

namespace StateDiscs

variable {X} (S : X.StateDiscs)

/-- The trace of the surface on the plane. -/
def planeTrace : Set (EuclideanSpace ℝ (Fin 2)) :=
  {q | lift q 0 ∈ S.canSurface (1 / 4) one_pos}

/-- The face of the plane off the surface at a point. -/
def planeFace (q : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  connectedComponentIn S.planeTraceᶜ q

/-- The face on one side of a box. -/
def sideFace (x : D.crossings) (right : Prop) [Decidable right] : Set (EuclideanSpace ℝ (Fin 2)) :=
  if right then S.planeFace (X.boxPlane x (0, 1)) else S.planeFace (X.boxPlane x (0, -1))

/-- The face round a disc of radius `R`. -/
def outerFace (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  S.planeFace (EuclideanSpace.single 0 (R + 2))

/-- `R` leaves room for the surface and the boxes. -/
def IsRoom (R : ℝ) : Prop :=
  3 ≤ R ∧ S.planeTrace ⊆ closedBall 0 (R - 1) ∧
    ∀ x, X.box x '' wide ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R - 1)

open Classical in
/-- The face seen from a point below the plane. -/
def pocketLabel (r R s : ℝ) (P : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 2)) :=
  if P 2 ≤ SkeinStructure.Guts.BoxLeaf.floor (2 + s) then S.outerFace R
  else if h : ∃ A : D.crossings × ℝ × ℝ, |A.2.1| < 1 ∧ |A.2.2| < 1 ∧
      X.boxPlane A.1 A.2 = vertProj P then
    S.sideFace h.choose.1 (0 < sideGap bandProfile r crossingWidth
      (h.choose.2.1, h.choose.2.2, P 2))
  else S.planeFace (vertProj P)

variable {r R s : ℝ}

/-- There is room for every large `R`. -/
theorem exists_isRoom : ∃ R₀, ∀ R ≥ R₀, S.IsRoom R := by
  obtain ⟨a, ha⟩ := ((S.isCompact_canSurface (δ := 1 / 4) one_pos).image
    continuous_vertProj).isBounded.subset_closedBall 0
  obtain ⟨b, hb⟩ := (isCompact_iUnion fun x : D.crossings =>
    isCompact_wide.image (X.continuous_box x)).isBounded.subset_closedBall 0
  refine ⟨max 3 (max (a + 1) (b + 1)), fun R hR => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hR
  refine ⟨hR.1, fun q hq => ?_, fun x => ?_⟩
  · exact closedBall_subset_closedBall (by linarith) (ha ⟨_, hq, vertProj_lift q 0⟩)
  · exact (subset_iUnion (fun x => X.box x '' wide) x).trans
      (hb.trans (closedBall_subset_closedBall (by linarith)))

/-- The trace of the surface is closed. -/
theorem isClosed_planeTrace : IsClosed S.planeTrace :=
  (S.isCompact_canSurface one_pos).isClosed.preimage
    (liftHomeo.continuous.comp (continuous_id.prodMk continuous_const))

/-- Off the diamonds the trace is made of state curves. -/
theorem planeTrace_subset : S.planeTrace ⊆ X.stateCurves ∪ X.diamonds := fun q hq => by
  rcases (S.mem_canSurface_iff one_pos).1 hq with ⟨h, -⟩ | ⟨j, -, h⟩ | ⟨x, h⟩
  · exact Or.inl h
  · exfalso
    linarith [S.depth_nonneg j q]
  · obtain ⟨p, hp, u, hu, e⟩ := X.exists_boxSpace_of_mem_band x h
    have hup : |u * p| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (abs_le.2 hu) (abs_nonneg p) (abs_le.2 hp)
    exact Or.inr (mem_iUnion.2 ⟨x, _, ⟨hp, abs_le.1 hup⟩, (lift_inj.1 e).1.symm⟩)

/-- The axis of a diamond is in the trace. -/
theorem boxPlane_axis_mem_planeTrace (x : D.crossings) {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 1) :
    X.boxPlane x (p, 0) ∈ S.planeTrace := by
  refine (S.mem_canSurface_iff one_pos).2 (Or.inr (Or.inr ⟨x, ?_⟩))
  simpa [boxSpace] using X.boxSpace_mem_band x hp (u := 0) (by norm_num)

/-- The state curves are in the trace. -/
theorem stateCurves_subset_planeTrace : X.stateCurves ⊆ S.planeTrace := fun _ hq =>
  (S.mem_canSurface_iff one_pos).2 (Or.inl ⟨hq, by norm_num, le_rfl⟩)

/-- Inside the diagonals the trace is the axis. -/
theorem boxPlane_notMem_planeTrace (x : D.crossings) {p q : ℝ} (hp : |p| < 1) (hq : |q| < 2)
    (hq0 : q ≠ 0) : X.boxPlane x (p, q) ∉ S.planeTrace := fun h => by
  rcases (S.mem_canSurface_iff one_pos).1 h with ⟨h, -⟩ | ⟨j, -, h⟩ | ⟨y, h⟩
  · exact boxPlane_notMem_stateCurves X x hp hq.le h
  · linarith [S.depth_nonneg j (X.boxPlane x (p, q))]
  · obtain ⟨p', hp', u, hu, e⟩ := X.exists_boxSpace_of_mem_band y h
    obtain ⟨e1, e2⟩ := lift_inj.1 e
    have hup : |u * p'| ≤ 1 := by
      rw [abs_mul]
      exact mul_le_one₀ (abs_le.2 hu) (abs_nonneg p') (abs_le.2 hp')
    obtain ⟨rfl, e3⟩ := X.boxPlane_inj ⟨hp.le.trans one_le_two, hq.le⟩
      ⟨(abs_le.2 hp').trans one_le_two, hup.trans one_le_two⟩ e1
    simp only [Prod.mk.injEq] at e3
    obtain ⟨rfl, rfl⟩ := e3
    have hpos : 0 < bandProfile p := mul_pos (by norm_num) (profile_pos hp)
    exact hq0 (by rw [(mul_eq_zero.1 e2.symm).resolve_right hpos.ne', zero_mul])

/-- The points on one side of the axis are in the face of that side. -/
theorem planeFace_boxPlane (x : D.crossings) {p q : ℝ} (hp : |p| < 1) (hq : |q| < 2) :
    (0 < q → S.planeFace (X.boxPlane x (p, q)) = S.planeFace (X.boxPlane x (0, 1))) ∧
      (q < 0 → S.planeFace (X.boxPlane x (p, q)) = S.planeFace (X.boxPlane x (0, -1))) := by
  have key : ∀ {I : Set ℝ}, IsPreconnected I → (∀ t ∈ I, |t| < 2 ∧ t ≠ 0) → ∀ t₀ ∈ I, q ∈ I →
      S.planeFace (X.boxPlane x (p, q)) = S.planeFace (X.boxPlane x (0, t₀)) := by
    intro I hI hI2 t₀ ht₀ hqI
    refine (connectedComponentIn_eq ?_).symm
    refine ((isPreconnected_Ioo.prod hI).image _
      (X.continuous_boxPlane x).continuousOn).subset_connectedComponentIn
      (mem_image_of_mem _ (mk_mem_prod (show (0 : ℝ) ∈ Ioo (-1) 1 by norm_num) ht₀)) ?_
      (mem_image_of_mem _ (mk_mem_prod (abs_lt.1 hp) hqI))
    rintro _ ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩
    exact S.boxPlane_notMem_planeTrace x (abs_lt.2 ha) (hI2 t ht).1 (hI2 t ht).2
  obtain ⟨q1, q2⟩ := abs_lt.1 hq
  constructor <;> intro h
  · exact key (isPreconnected_Ioo (a := (0 : ℝ)) (b := 2)) (fun t ht =>
      ⟨abs_lt.2 ⟨by linarith [ht.1], ht.2⟩, ht.1.ne'⟩) 1 (by norm_num) ⟨h, q2⟩
  · exact key (isPreconnected_Ioo (a := (-2 : ℝ)) (b := 0)) (fun t ht =>
      ⟨abs_lt.2 ⟨ht.1, by linarith [ht.2]⟩, ht.2.ne⟩) (-1) (by norm_num) ⟨q1, h⟩

/-- Beyond the room the face is the outer one, and there are no diamonds. -/
theorem planeFace_of_far (hR : S.IsRoom R) {q : EuclideanSpace ℝ (Fin 2)} (hq : R - 1 < ‖q‖) :
    S.planeFace q = S.outerFace R ∧
      ∀ x (a : ℝ × ℝ), |a.1| ≤ 2 → |a.2| ≤ 2 → X.boxPlane x a ≠ q := by
  refine ⟨?_, fun x a h1 h2 e => ?_⟩
  · have hpre : IsPreconnected (closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R - 1))ᶜ := by
      let e : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
      have h := (Jordan.isPreconnected_compl_closedBall 0 (R - 1)).image e e.continuous.continuousOn
      rwa [image_compl_eq e.bijective, LinearIsometryEquiv.image_closedBall, map_zero] at h
    refine connectedComponentIn_eq (hpre.subset_connectedComponentIn
      (x := q) (by simpa using hq) (compl_subset_compl.2 hR.2.1) ?_)
    simp only [mem_compl_iff, mem_closedBall, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs]
    rw [abs_of_pos (by linarith [hR.1])]
    linarith
  · have := hR.2.2 x (X.boxPlane_mem_box x h1 h2)
    rw [e, mem_closedBall, dist_zero_right] at this
    linarith

/-- Far out the face seen is the outer one. -/
theorem pocketLabel_of_far (hR : S.IsRoom R) (hs : s ∈ Icc (-1 : ℝ) 1)
    {P : EuclideanSpace ℝ (Fin 3)} (h : R + s < ‖vertProj P‖ ∨ P 2 < -(R + s)) :
    S.pocketLabel r R s P = S.outerFace R := by
  classical
  unfold pocketLabel
  split_ifs with hz hA
  · rfl
  all_goals
    rcases h with h | h
    swap
    · exfalso
      simp only [SkeinStructure.Guts.BoxLeaf.floor, speed,
        abs_of_pos (show 0 < 2 + s by linarith [hs.1]), not_le] at hz
      linarith [hR.1, hs.1, hs.2]
  · obtain ⟨A, a1, a2, e⟩ := hA
    exact absurd e ((S.planeFace_of_far hR (by linarith [hs.1] : R - 1 < ‖vertProj P‖)).2 A.1 A.2
      (a1.le.trans one_le_two) (a2.le.trans one_le_two))
  · exact (S.planeFace_of_far hR (by linarith [hs.1] : R - 1 < ‖vertProj P‖)).1

/-- In a diamond the face seen is that of the side. -/
theorem pocketLabel_boxSpace (x : D.crossings) {p q z : ℝ} (hp : |p| < 1) (hq : |q| < 1)
    (hz : SkeinStructure.Guts.BoxLeaf.floor (2 + s) < z) :
    S.pocketLabel r R s (X.boxSpace x (p, q, z)) =
      S.sideFace x (0 < sideGap bandProfile r crossingWidth (p, q, z)) := by
  classical
  have h2 : X.boxSpace x (p, q, z) 2 = z := by simp [boxSpace, lift]
  have hv : vertProj (X.boxSpace x (p, q, z)) = X.boxPlane x (p, q) := vertProj_lift _ _
  unfold pocketLabel
  rw [if_neg (by rw [h2]; linarith), dif_pos ⟨(x, p, q), hp, hq, hv.symm⟩]
  generalize_proofs hA
  obtain ⟨a1, a2, e⟩ := hA.choose_spec
  obtain ⟨e1, e2⟩ := X.boxPlane_inj ⟨a1.le.trans one_le_two, a2.le.trans one_le_two⟩
    (b := (p, q)) ⟨hp.le.trans one_le_two, hq.le.trans one_le_two⟩ (e.trans hv)
  simp only [Prod.ext_iff] at e2
  simp only [sideFace, e2.1, e2.2, h2]
  rw [e1]

/-- Outside the open diamonds the face seen is that under the point. -/
theorem pocketLabel_of_forall_ne {P : EuclideanSpace ℝ (Fin 3)}
    (hz : SkeinStructure.Guts.BoxLeaf.floor (2 + s) < P 2)
    (h : ∀ x p q, |p| < 1 → |q| < 1 → X.boxPlane x (p, q) ≠ vertProj P) :
    S.pocketLabel r R s P = S.planeFace (vertProj P) := by
  classical
  unfold pocketLabel
  rw [if_neg (by linarith), dif_neg fun ⟨A, a1, a2, e⟩ => h A.1 A.2.1 A.2.2 a1 a2 e]

/-- Near a point over a closed diamond the face seen is that of its side. -/
theorem eventually_pocketLabel_box (hr : r < outer) (x : D.crossings) {p q z : ℝ} (hp : |p| < 1)
    (hq : |q| ≤ 1) (hz : SkeinStructure.Guts.BoxLeaf.floor (2 + s) < z)
    (hw : -sectionCoord bandProfile (p, q, z) ∈ Complex.slitPlane)
    (hne : sideGap bandProfile r crossingWidth (p, q, z) ≠ 0)
    (hsign : |q| = 1 → (0 < sideGap bandProfile r crossingWidth (p, q, z) ↔ 0 < q)) :
    ∀ᶠ P in 𝓝 (X.boxSpace x (p, q, z)), S.pocketLabel r R s P =
      S.sideFace x (0 < sideGap bandProfile r crossingWidth (p, q, z)) := by
  classical
  set g := sideGap bandProfile r crossingWidth (p, q, z)
  refine X.nhds_le_map_boxSpace x (Q := (p, q, z)) (hp.trans one_lt_two) (hq.trans_lt one_lt_two)
    (Filter.eventually_map.2 ?_)
  have hgap := continuousAt_sideGap (r := r) isHeight_bandProfile hr hw
  have h1 : ∀ᶠ Q : ℝ × ℝ × ℝ in 𝓝 (p, q, z), |Q.1| < 1 ∧ |Q.2.1| < 2 ∧
      SkeinStructure.Guts.BoxLeaf.floor (2 + s) < Q.2.2 :=
    ((isOpen_lt (by fun_prop) continuous_const).and
      ((isOpen_lt (by fun_prop) continuous_const).and
        (isOpen_lt continuous_const (by fun_prop)))).mem_nhds
          ⟨hp, hq.trans_lt one_lt_two, hz⟩
  have h2 : ∀ᶠ Q in 𝓝 (p, q, z),
      (0 < sideGap bandProfile r crossingWidth Q ↔ 0 < g) := by
    rcases lt_or_gt_of_ne hne with hg | hg
    · filter_upwards [hgap.eventually (eventually_lt_nhds hg)] with Q hQ
      exact iff_of_false hQ.not_gt hg.not_gt
    · filter_upwards [hgap.eventually (eventually_gt_nhds hg)] with Q hQ
      exact iff_of_true hQ hg
  have h3 : ∀ᶠ Q : ℝ × ℝ × ℝ in 𝓝 (p, q, z),
      1 ≤ |Q.2.1| → Q.2.1 ≠ 0 ∧ (0 < Q.2.1 ↔ 0 < g) := by
    have hc : Continuous fun Q : ℝ × ℝ × ℝ => Q.2.1 := by fun_prop
    rcases hq.eq_or_lt with hq1 | hq1
    · have hg := hsign hq1
      rcases lt_or_gt_of_ne (show q ≠ 0 by rintro rfl; simp at hq1) with h0 | h0
      · filter_upwards [hc.continuousAt.eventually (eventually_lt_nhds h0)] with Q hQ _
        exact ⟨hQ.ne, iff_of_false hQ.not_gt fun h => h0.not_gt (hg.1 h)⟩
      · filter_upwards [hc.continuousAt.eventually (eventually_gt_nhds h0)] with Q hQ _
        exact ⟨hQ.ne', iff_of_true hQ (hg.2 h0)⟩
    · filter_upwards [(hc.abs.continuousAt.eventually (eventually_lt_nhds hq1))] with Q hQ hQ'
      exact absurd hQ' hQ.not_ge
  filter_upwards [h1, h2, h3] with ⟨p', q', z'⟩ ⟨a1, a2, a3⟩ b c
  simp only at a1 a2 a3 c
  rcases lt_or_ge |q'| 1 with hq' | hq'
  · rw [S.pocketLabel_boxSpace x a1 hq' a3]
    simp only [sideFace, b]
  · obtain ⟨c0, c1⟩ := c hq'
    have hv : vertProj (X.boxSpace x (p', q', z')) = X.boxPlane x (p', q') := vertProj_lift _ _
    rw [S.pocketLabel_of_forall_ne (by simpa [boxSpace, lift] using a3) fun y a b ha hb e => by
      obtain ⟨-, e'⟩ := X.boxPlane_inj (a := (a, b)) (b := (p', q'))
        ⟨ha.le.trans one_le_two, hb.le.trans one_le_two⟩ ⟨a1.le.trans one_le_two, a2.le⟩
        (e.trans hv)
      simp only [Prod.mk.injEq] at e'
      linarith [e'.2 ▸ hb], hv]
    rcases lt_or_gt_of_ne c0 with h0 | h0
    · rw [(S.planeFace_boxPlane x a1 a2).2 h0, sideFace, if_neg fun h => h0.not_gt (c1.2 h)]
    · rw [(S.planeFace_boxPlane x a1 a2).1 h0, sideFace, if_pos (c1.1 h0)]

/-- Near a point off the trace and the diamonds the face seen is that under it. -/
theorem eventually_pocketLabel_off {P : EuclideanSpace ℝ (Fin 3)}
    (hz : SkeinStructure.Guts.BoxLeaf.floor (2 + s) < P 2) (hd : vertProj P ∉ X.diamonds)
    (ht : vertProj P ∉ S.planeTrace) :
    ∀ᶠ P' in 𝓝 P, S.pocketLabel r R s P' = S.planeFace (vertProj P) := by
  have hV : X.diamondsᶜ ∩ connectedComponentIn S.planeTraceᶜ (vertProj P) ∈ 𝓝 (vertProj P) :=
    Filter.inter_mem (X.isCompact_diamonds.isClosed.isOpen_compl.mem_nhds hd)
      (S.isClosed_planeTrace.isOpen_compl.connectedComponentIn.mem_nhds
        (mem_connectedComponentIn ht))
  filter_upwards [continuous_vertProj.continuousAt.preimage_mem_nhds hV,
    (PiLp.continuous_apply 2 _ 2).continuousAt.eventually (eventually_gt_nhds hz)] with P' h1 h2
  rw [S.pocketLabel_of_forall_ne h2 fun x p q hp hq e => h1.1
    (mem_iUnion.2 ⟨x, _, ⟨abs_le.1 hp.le, abs_le.1 hq.le⟩, e⟩)]
  exact (connectedComponentIn_eq h1.2).symm

/-- **The face seen is locally constant.** -/
theorem eventually_pocketLabel (hr : r ∈ Ioo 0 outer) (hR : S.IsRoom R)
    (hs : s ∈ Icc (-1 : ℝ) 1) {P : EuclideanSpace ℝ (Fin 3)} (hz : P 2 < 0)
    (hP : P ∉ S.canSurface (1 / 4) one_pos ∪ X.underBody r R s ∪ X.plugs r) :
    ∀ᶠ P' in 𝓝 P, S.pocketLabel r R s P' = S.pocketLabel r R s P := by
  suffices ∃ K, ∀ᶠ P' in 𝓝 P, S.pocketLabel r R s P' = K by
    obtain ⟨K, hK⟩ := this
    filter_upwards [hK] with P' h'
    rw [h', hK.self_of_nhds]
  simp only [mem_union, not_or] at hP
  obtain ⟨⟨hF, hB⟩, hT⟩ := hP
  by_cases hfar : R + s < ‖vertProj P‖ ∨ P 2 < -(R + s)
  · have ho : IsOpen {P : EuclideanSpace ℝ (Fin 3) | R + s < ‖vertProj P‖ ∨ P 2 < -(R + s)} :=
      (isOpen_lt continuous_const continuous_vertProj.norm).union
        (isOpen_lt (PiLp.continuous_apply 2 _ 2) continuous_const)
    exact ⟨_, Filter.mem_of_superset (ho.mem_nhds hfar) fun P' h' => S.pocketLabel_of_far hR hs h'⟩
  simp only [not_or, not_lt] at hfar
  have hlift : lift (vertProj P) (P 2) = P := liftHomeo.apply_symm_apply P
  have hz0 : SkeinStructure.Guts.BoxLeaf.floor (2 + s) < P 2 := by
    by_contra h
    exact hB (Or.inl ⟨_, _, hlift.symm, hfar.1, hfar.2, not_lt.1 h⟩)
  have hfl : SkeinStructure.Guts.BoxLeaf.floor 0 < P 2 := by
    refine lt_of_le_of_lt ?_ hz0
    simp only [SkeinStructure.Guts.BoxLeaf.floor, speed,
      abs_of_pos (show 0 < 2 + s by linarith [hs.1]), abs_zero]
    linarith [hs.1]
  have hsc : vertProj P ∉ X.stateCurves := fun h => by
    refine hF ?_
    rw [← hlift]
    refine (S.mem_canSurface_iff one_pos).2 (Or.inl ⟨h, ?_, hz.le⟩)
    simp only [SkeinStructure.Guts.BoxLeaf.floor, speed, abs_zero] at hfl
    linarith
  by_cases hd : vertProj P ∈ X.diamonds
  swap
  · exact ⟨_, S.eventually_pocketLabel_off hz0 hd fun h =>
      (S.planeTrace_subset h).elim hsc hd⟩
  obtain ⟨x, ⟨p, q⟩, ⟨hp, hq⟩, e⟩ := mem_iUnion.1 hd
  have hp' : |p| < 1 := lt_of_le_of_ne (abs_le.2 hp) fun h =>
    hsc (e ▸ X.boxPlane_mem_stateCurves x h (abs_le.2 hq))
  have hPe : P = X.boxSpace x (p, q, P 2) := by
    rw [boxSpace, e, hlift]
  have hη : 0 < bandProfile p := mul_pos (by norm_num) (profile_pos hp')
  have hcut : (p, q, P 2) ∉ midCut bandProfile r crossingWidth := fun h => by
    rcases X.boxSpace_mem_of_midCut x (R := R) hs.1 hp h with (h' | h') | h'
    · exact hF (hPe ▸ Or.inr (mem_iUnion.2 ⟨x, h'⟩))
    · exact hT (hPe ▸ h')
    · exact hB (hPe ▸ h')
  obtain ⟨hw, hne⟩ := sideGap_ne_zero (P := (p, q, P 2)) isHeight_bandProfile hr hp hη hz.le hfl
    hcut
  have hsign : |q| = 1 → (0 < sideGap bandProfile r crossingWidth (p, q, P 2) ↔ 0 < q) :=
    fun hq1 => by
      obtain ⟨-, hpos, hneg⟩ := sideGap_of_abs_eq_one isHeight_bandProfile hr hp' hη hz.le hfl hq1
      refine ⟨fun hg => ?_, hpos⟩
      rcases lt_trichotomy q 0 with h0 | h0 | h0
      · exact absurd (hneg h0) hg.not_gt
      · simp [h0] at hq1
      · exact h0
  have := S.eventually_pocketLabel_box (R := R) hr.2 x hp' (abs_le.2 hq) hz0 hw hne hsign
  rw [← hPe] at this
  exact ⟨_, this⟩

/-- **Next to a white point the face seen is the face of the point.** -/
theorem eventually_pocketLabel_white (hr : r ∈ Ioo 0 outer) (hs : s ∈ Icc (-1 : ℝ) 1)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∉ S.planeTrace) :
    ∀ᶠ P' in 𝓝 (lift q 0), S.pocketLabel r R s P' = S.planeFace q := by
  have h2 : lift q 0 2 = 0 := by simp [lift]
  have hz : SkeinStructure.Guts.BoxLeaf.floor (2 + s) < 0 := by
    simp only [SkeinStructure.Guts.BoxLeaf.floor, speed,
      abs_of_pos (show 0 < 2 + s by linarith [hs.1])]
    linarith [hs.2]
  by_cases hd : q ∈ X.diamonds
  swap
  · have := S.eventually_pocketLabel_off (r := r) (R := R) (s := s) (P := lift q 0)
      (by rwa [h2]) (by rwa [vertProj_lift]) (by rwa [vertProj_lift])
    rwa [vertProj_lift] at this
  obtain ⟨x, ⟨p, t⟩, ⟨hp, ht⟩, e⟩ := mem_iUnion.1 hd
  have hp' : |p| < 1 := lt_of_le_of_ne (abs_le.2 hp) fun h =>
    hq (e ▸ S.stateCurves_subset_planeTrace (X.boxPlane_mem_stateCurves x h (abs_le.2 ht)))
  have ht0 : t ≠ 0 := by
    rintro rfl
    exact hq (e ▸ S.boxPlane_axis_mem_planeTrace x hp)
  have hη : 0 < bandProfile p := mul_pos (by norm_num) (profile_pos hp')
  have hPe : lift q 0 = X.boxSpace x (p, t, 0) := by rw [boxSpace, e]
  have hface := S.planeFace_boxPlane x hp' (lt_of_le_of_lt (abs_le.2 ht) one_lt_two)
  rw [hPe]
  rcases lt_or_gt_of_ne ht0 with h0 | h0
  · obtain ⟨hw, hg⟩ := sideGap_neg isHeight_bandProfile hr.2 hp hη h0
    filter_upwards [S.eventually_pocketLabel_box (R := R) hr.2 x hp' (abs_le.2 ht) hz hw hg.ne
      fun _ => iff_of_false hg.not_gt h0.not_gt] with P' h'
    rw [h', sideFace, if_neg hg.not_gt, ← hface.2 h0, e]
  · obtain ⟨hw, hg⟩ := sideGap_pos isHeight_bandProfile hr.2 hp hη h0
    filter_upwards [S.eventually_pocketLabel_box (R := R) hr.2 x hp' (abs_le.2 ht) hz hw hg.ne'
      fun _ => iff_of_true hg h0] with P' h'
    rw [h', sideFace, if_pos hg, ← hface.1 h0, e]

end StateDiscs

end SkeinStructure.StateSurface.BoxSystem

end
