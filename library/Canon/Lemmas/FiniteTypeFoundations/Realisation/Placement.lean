/-
Y-claspers placed in the unfolded slab.
-/
import Canon.Lemmas.Clasper.AtlasSqueeze
import Canon.Lemmas.Clasper.StackedTrees
import Canon.Lemmas.Clasper.SurgeryStage
import Canon.Lemmas.FiniteTypeFoundations.Realisation.CollarPiece
import Canon.Lemmas.FiniteTypeFoundations.Realisation.Zones

/-!
# Placed Y-claspers

When the three goals of a node are apart, the map of its Y-clasper is injective on the surface,
which it sends into the slab.  So every smooth orientation-preserving embedding of the slab turns
the images of the pieces of the flat Y-clasper into the pieces of a Y-clasper.

## Main results

* `FiniteTypeFoundations.Unfolding.yMap_surface`, `yMap_mem_slab`, `injOn_yMap`,
  `disjoint_image_yMap`.
* `FiniteTypeFoundations.Unfolding.yMap_leaf`, `yMap_circle`: the leaves and their circles.
* `FiniteTypeFoundations.Unfolding.spot_mem_linkBox`: the leaves of an edge lie in its box.
* `FiniteTypeFoundations.Unfolding.yMap_band_of_mem_linkBox`: there the bands run in half planes.
* `FiniteTypeFoundations.Unfolding.exists_isAtlas_placed`: the atlas of a placed Y-clasper.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FiniteTypeFoundations.Unfolding

open Clasper.ThetaRealisation
  (slotCoord slotDir_mul_slotCoord slotCoord_slotDir_mul slotCoord_re_le)

open Clasper (stdOr)

/-- The surface of the flat Y-clasper. -/
def flatSurface : Set (ℝ × ℂ) :=
  (Clasper.flatY ∅ (fun _ _ _ => id) (fun _ _ => id)).carrier

/-- The leaf at slot `k` of the flat Y-clasper. -/
def flatLeaf (k : Fin 3) : Set (ℝ × ℂ) :=
  (fun x => Clasper.slotRot k (Clasper.stdFlip false x)) '' Clasper.stdAnnulus

/-- The band at slot `k` of the flat Y-clasper. -/
def flatBand (k : Fin 3) : Set (ℝ × ℂ) :=
  Clasper.slotRot k '' Clasper.stdBand

theorem flatSurface_eq : flatSurface =
    (⋃ k : Fin 3, flatLeaf k) ∪ Clasper.stdDisc ∪ ⋃ k : Fin 3, flatBand k :=
  Clasper.flatY_carrier

variable {g f : ℕ} {N N' : ℂ} {s : ℝ} {G G' : Fin 3 → Goal}

/-- What is asked of a node: its place in the row, its size and its goals. -/
structure Placeable (g f : ℕ) (N : ℂ) (s : ℝ) (G : Fin 3 → Goal) : Prop where
  im_eq : N.im = -1
  abs_re : |N.re| + 4 * s < 1
  size_pos : 0 < s
  size_le : s ≤ 1 / 20
  fits : ∀ k, (G k).Fits g f
  apart : ∀ k k', k ≠ k' → GoalsApart (G k) (G k')

theorem Placeable.abs_re' (h : Placeable g f N s G) : |N.re| + 3 * s < 1 := by
  linarith [h.abs_re, h.size_pos]

/-- A point of the surface stays in the node, or goes into the zone of an arm and lies on the
band or the leaf of its slot. -/
theorem yMap_surface (hP : Placeable g f N s G) {p : ℝ × ℂ} (hp : p ∈ flatSurface) :
    p ∈ yDomain ∧
    ((IsNodePoint p.2 ∧ p.1 = 0 ∧ yMap N s G p = nodeMap N s p) ∨
      ∃ k, p ∈ slotPart k ∧ InZone N s k (G k) (yMap N s G p) ∧
        (p ∈ flatLeaf k ∨ p ∈ flatBand k)) := by
  rw [flatSurface_eq] at hp
  obtain ⟨h0, hn | ⟨k, hk, ha⟩⟩ := flatY_point hp fun k => (G k).turn
  · refine ⟨?_, .inl ⟨hn, h0, yMap_eq_nodeMap hP.fits hP.size_pos hn.2 (by linarith)⟩⟩
    by_cases hex : ∃ k, 39 / 20 < (slotCoord k p.2).re
    · obtain ⟨k, hk⟩ := hex
      refine .inr (mem_iUnion.2 ⟨k, by rw [h0]; norm_num, hk, fun j hj => ?_⟩)
      have h := slotCoord_re_le hj.symm (slotCoord k p.2)
      rw [slotDir_mul_slotCoord] at h
      have hz : ‖slotCoord k p.2‖ = ‖p.2‖ := by
        rw [slotCoord, norm_mul, RCLike.norm_conj, Clasper.norm_slotDir, one_mul]
      have hn2 := pow_le_pow_left₀ (norm_nonneg _) hn.1 2
      rw [← hz, Complex.sq_norm, Complex.normSq_apply] at hn2
      nlinarith [abs_nonneg (slotCoord k p.2).im, sq_abs (slotCoord k p.2).im]
    · push Not at hex
      exact .inl ⟨by rw [h0]; norm_num, fun k => by linarith [hex k]⟩
  · refine ⟨.inr (mem_iUnion.2 ⟨k, hk⟩), .inr ⟨k, hk,
      inZone_yMap (hP.fits k) hP.size_pos hP.im_eq h0 hk ha, ?_⟩⟩
    have e : p = (0, Clasper.slotDir k * slotCoord k p.2) :=
      Prod.ext h0 (slotDir_mul_slotCoord k p.2).symm
    rcases ha.2.2 with ⟨-, h2, h3⟩ | ⟨-, h⟩
    · exact .inr ⟨(0, slotCoord k p.2), ⟨rfl, ha.1.le, h2, h3⟩, e.symm⟩
    · refine .inl ⟨_, h, ?_⟩
      refine Eq.trans ?_ e.symm
      refine Prod.ext ?_ ?_ <;> simp [Clasper.slotRot, Clasper.stdFlip]

/-- A point of a zone is above the row, or over the band of its node. -/
theorem InZone.fst_pos {k : Fin 3} {H : Goal} {x : ℝ × ℂ} (h : InZone N s k H x)
    (hH : H.Fits g f) (hs : 0 < s) (hs' : s ≤ 1 / 20) (hN : |N.re| + 3 * s < 1) : 0 < x.1 := by
  rcases h with ⟨h, -⟩ | ⟨h, -⟩ | h
  · exact h
  · linarith
  · linarith [(h.bounds hH hs hN hs').1, four_le_start hH]

theorem yMap_mem_slab (hP : Placeable g f N s G) {p : ℝ × ℂ} (hp : p ∈ flatSurface) :
    yMap N s G p ∈ slab g f := by
  have hbox : ∀ v : ℂ, ‖v‖ ≤ 31 / 10 → N + (s : ℂ) * v ∈ freeBox := fun v hv => by
    have hn : ‖(s : ℂ) * v‖ ≤ s * (31 / 10) := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hP.size_pos.le]
      exact mul_le_mul_of_nonneg_left hv hP.size_pos.le
    have hr := abs_le.1 ((Complex.abs_re_le_norm _).trans hn)
    have hi := abs_le.1 ((Complex.abs_im_le_norm _).trans hn)
    have := hP.abs_re
    have := hP.size_pos
    have := hP.size_le
    have := le_abs_self N.re
    have := neg_le_abs N.re
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [Complex.add_re, Complex.add_im, hP.im_eq] <;> linarith
  obtain ⟨-, ⟨hn, h0, e⟩ | ⟨k, -, hz, -⟩⟩ := yMap_surface hP hp
  · rw [e]
    exact ⟨mem_univ _,
      freeBox_subset (hbox _ (by rw [norm_mul, Complex.norm_I, one_mul]; exact hn.1))⟩
  refine ⟨mem_univ _, ?_⟩
  rcases hz with ⟨-, -, q, q1, q2, q3, e⟩ | ⟨-, -, hre, him, -⟩ | h
  · rw [e]
    refine freeBox_subset (hbox _ ?_)
    rw [norm_mul, norm_mul, Complex.norm_I, Clasper.norm_slotDir, one_mul, one_mul,
      ← sq_le_sq₀ (norm_nonneg _) (by norm_num), Complex.sq_norm, Complex.normSq_apply,
      ← abs_mul_abs_self q.im]
    nlinarith [abs_nonneg q.im]
  · refine freeBox_subset ⟨?_, ?_⟩
    · have hrow := rowPoint_re N s k
      have hd : |(Clasper.slotDir k).im| ≤ 1 :=
        (Complex.abs_im_le_norm _).trans (Clasper.norm_slotDir k).le
      rw [abs_le] at hre hd
      have := hP.abs_re
      have := le_abs_self N.re
      have := neg_le_abs N.re
      have := mul_le_mul_of_nonneg_left hd.1 hP.size_pos.le
      have := mul_le_mul_of_nonneg_left hd.2 hP.size_pos.le
      constructor <;> linarith [hP.size_pos]
    · rw [abs_le] at him
      have := hP.size_le
      constructor <;> linarith
  · exact (h.bounds (hP.fits k) hP.size_pos hP.abs_re' hP.size_le).2.2.1

theorem injOn_yMap (hP : Placeable g f N s G) : InjOn (yMap N s G) flatSurface := by
  intro p hp p' hp' e
  obtain ⟨-, ⟨-, -, hn⟩ | ⟨k, hk, hz, -⟩⟩ := yMap_surface hP hp
  all_goals obtain ⟨-, ⟨-, hn0', hn'⟩ | ⟨k', hk', hz', -⟩⟩ := yMap_surface hP hp'
  · rw [hn, hn'] at e
    exact injective_nodeMap N hP.size_pos e
  · have := hz'.fst_pos (hP.fits k') hP.size_pos hP.size_le hP.abs_re'
    rw [← e, hn] at this
    have h0 : p.1 = 0 := (flatY_point (flatSurface_eq ▸ hp) fun _ => 0).1
    simp [nodeMap, h0] at this
  · have := hz.fst_pos (hP.fits k) hP.size_pos hP.size_le hP.abs_re'
    rw [e, hn'] at this
    simp [nodeMap, hn0'] at this
  · obtain rfl : k = k' := by
      by_contra hne
      exact not_inZone_both (hP.fits k) (hP.fits k') (.inl ⟨rfl, hne⟩) (hP.apart k k' hne)
        hP.size_pos hP.size_le hP.abs_re' hP.abs_re' hz (e ▸ hz')
    rw [yMap_of_mem_slotPart hk, yMap_of_mem_slotPart hk'] at e
    have h := Arm.injective_map (isRegular_route (hP.fits k) hP.size_pos) e
    have h1 : p.1 = p'.1 := (congrArg Prod.fst h :)
    have h2 : slotCoord k p.2 = slotCoord k p'.2 := (congrArg Prod.snd h :)
    exact Prod.ext h1 (by rw [← slotDir_mul_slotCoord k p.2, h2, slotDir_mul_slotCoord])

/-- Two placed Y-claspers of different nodes are disjoint. -/
theorem disjoint_image_yMap (hP : Placeable g f N s G) (hP' : Placeable g f N' s G')
    (hfar : 20 * s ≤ |N.re - N'.re|) (hap : ∀ k k', GoalsApart (G k) (G' k')) :
    Disjoint (yMap N s G '' flatSurface) (yMap N' s G' '' flatSurface) := by
  rw [Set.disjoint_left]
  rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', e⟩
  obtain ⟨-, ⟨hn, h0, hmap⟩ | ⟨k, -, hz, -⟩⟩ := yMap_surface hP hp
  all_goals obtain ⟨-, ⟨hn', h0', hmap'⟩ | ⟨k', -, hz', -⟩⟩ := yMap_surface hP' hp'
  · rw [hmap, hmap'] at e
    have hb : ∀ w : ℂ, ‖w‖ ≤ 31 / 10 → |((s : ℂ) * (Complex.I * w)).re| ≤ s * (31 / 10) :=
      fun w hw => by
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_of_nonneg hP.size_pos.le]
        exact mul_le_mul_of_nonneg_left hw hP.size_pos.le
    have e2 := congrArg (fun x : ℝ × ℂ => x.2.re) e
    simp only [nodeMap, Complex.add_re] at e2
    have := abs_le.1 (hb _ hn.1)
    have := abs_le.1 (hb _ hn'.1)
    have := hP.size_pos
    rcases abs_cases (N.re - N'.re) with ⟨a, _⟩ | ⟨a, _⟩ <;> rw [a] at hfar <;> linarith
  · have := hz'.fst_pos (hP'.fits k') hP'.size_pos hP'.size_le hP'.abs_re'
    rw [e, hmap] at this
    simp [nodeMap, h0] at this
  · have := hz.fst_pos (hP.fits k) hP.size_pos hP.size_le hP.abs_re'
    rw [← e, hmap'] at this
    simp [nodeMap, h0'] at this
  · exact not_inZone_both (hP.fits k) (hP'.fits k') (.inr hfar) (hap k k') hP.size_pos hP.size_le
      hP.abs_re' hP'.abs_re' hz (e ▸ hz')

/-- A leaf lies beyond the chord of its slot. -/
theorem leaf_mem_slotPart (k : Fin 3) {x : ℝ × ℂ} (hx : x ∈ Clasper.stdAnnulus) :
    Clasper.slotRot k (Clasper.stdFlip false x) =
      ((0 : ℝ), Clasper.slotDir k * ((26 / 5 : ℝ) - x.2)) ∧
    ((0 : ℝ), Clasper.slotDir k * ((26 / 5 : ℝ) - x.2)) ∈ slotPart k := by
  obtain ⟨⟨hx0, hxn, hxc⟩, -⟩ := hx
  refine ⟨Prod.ext ?_ ?_, by norm_num, ?_, fun j hj => ?_⟩
  · simp [Clasper.slotRot, Clasper.stdFlip, hx0]
  · simp [Clasper.slotRot, Clasper.stdFlip]
  · have hc0 := hxc 0
    simp [Clasper.slotDir] at hc0
    rw [slotCoord_slotDir_mul]
    simp
    linarith
  · have h := slotCoord_re_le hj.symm (((26 / 5 : ℝ) : ℂ) - x.2)
    have hc0 := hxc 0
    have := (Complex.abs_im_le_norm x.2).trans hxn
    simp [Clasper.slotDir] at hc0 h ⊢
    linarith

/-- A point of a leaf is at an offset from the middle of its goal. -/
theorem yMap_leaf (hP : Placeable g f N s G) (k : Fin 3) {p : ℝ × ℂ} (hp : p ∈ flatLeaf k) :
    ∃ u, IsLeafOffset u ∧ yMap N s G p =
      ((G k).height + (G k).thick * u.im * Real.sin (tiltAngle (G k).tilt (u.re + 26 / 5)),
        (G k).spot u) := by
  obtain ⟨x, hx, rfl⟩ := hp
  beta_reduce
  obtain ⟨e, hpart⟩ := leaf_mem_slotPart k hx
  rw [e, yMap_of_mem_slotPart hpart, slotCoord_slotDir_mul]
  have hl := isLeafOffset_squeeze (G k).turn hx
  have hr := abs_le.1 ((Complex.abs_re_le_norm _).trans hl.2)
  exact ⟨_, hl, route_map_outer (hP.fits k) rfl (.inl hl) (by linarith)⟩

/-- The circles of a leaf under the map of a Y-clasper. -/
theorem yMap_circle (N : ℂ) (s : ℝ) (G : Fin 3 → Goal) (k : Fin 3) {r : ℝ} (hr : 1 ≤ r)
    (hr' : r ≤ 3 / 2)
    (t : ℝ) :
    ((0 : ℝ), (r : ℂ) * Complex.exp (t * Complex.I)) ∈ Clasper.stdAnnulus ∧
    yMap N s G (Clasper.slotRot k (Clasper.stdFlip false
        (0, (r : ℂ) * Complex.exp (t * Complex.I)))) =
      (route N s k (G k)).map (0, (26 / 5 : ℝ) - (r : ℂ) * Complex.exp (t * Complex.I)) := by
  set w := (r : ℂ) * Complex.exp (t * Complex.I)
  have hn : ‖w‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  have hmem : ((0 : ℝ), w) ∈ Clasper.stdAnnulus := by
    refine ⟨⟨rfl, hn.le.trans (by linarith), fun j => (Complex.re_le_norm _).trans ?_⟩,
      le_trans (by linarith) hn.ge⟩
    rw [norm_mul, RCLike.norm_conj, Clasper.norm_slotDir, one_mul, hn]
    linarith
  refine ⟨hmem, ?_⟩
  obtain ⟨e, hpart⟩ := leaf_mem_slotPart k hmem
  rw [e, yMap_of_mem_slotPart hpart, slotCoord_slotDir_mul]

/-- A point of a band is on the riser, or at an offset from the middle of its goal. -/
theorem yMap_band (hP : Placeable g f N s G) (k : Fin 3) {p : ℝ × ℂ} (hp : p ∈ flatBand k) :
    (∃ z ρ, IsRiserOffset ρ ∧ yMap N s G p = (z, riserSpot (route N s k (G k)) z ρ)) ∨
    ∃ u, IsBandOffset u ∧ yMap N s G p =
      ((G k).height + (G k).thick * u.im * Real.sin (tiltAngle (G k).tilt (u.re + 26 / 5)),
        (G k).spot u) := by
  obtain ⟨⟨x, q⟩, ⟨hx0, hx1, hx2, hx3⟩, rfl⟩ := hp
  obtain rfl : x = 0 := hx0
  have hpart : ((0 : ℝ), Clasper.slotDir k * q) ∈ slotPart k := by
    refine ⟨by norm_num, by rw [slotCoord_slotDir_mul]; linarith, fun j hj => ?_⟩
    exact (slotCoord_re_le hj.symm q).trans_lt (by linarith)
  have e : yMap N s G (Clasper.slotRot k (0, q)) = (route N s k (G k)).map (0, q) := by
    show yMap N s G (0, Clasper.slotDir k * q) = _
    rw [yMap_of_mem_slotPart hpart, slotCoord_slotDir_mul]
  obtain ⟨hb, hge⟩ := isBandOffset_squeeze (G k).turn hx1 hx2 hx3
  rw [e]
  set u := squeezeLeaf (G k).turn q - (26 / 5 : ℝ) with hu
  have hre : u.re + 26 / 5 = (squeezeLeaf (G k).turn q).re := by simp [hu]
  rcases le_or_gt (u.re + 26 / 5) (103 / 50) with hx | hx
  · refine .inl ⟨_, _, ⟨abs_le.2 ?_, ?_⟩, route_map_riser hu hx⟩
    · simp
      constructor <;> linarith
    · simpa using (offset_bounds (.inr hb)).1
  · exact .inr ⟨u, hb, route_map_outer (hP.fits k) hu (.inr hb) hx.le⟩

/-- The box of an edge is in the slab. -/
theorem linkBox_subset_slab (H : ℝ) : linkBox H ⊆ slab g f := fun x hx => by
  obtain ⟨-, h2, h3⟩ := hx
  rw [abs_lt] at h2 h3
  exact ⟨mem_univ _, freeBox_subset ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩⟩

/-- The leaves of an edge lie in its box. -/
theorem spot_mem_linkBox {H : ℝ} {u : ℂ} (hu : IsLeafOffset u) {J : Goal}
    (hJ : J = firstGoal H ∨ J = secondGoal H) :
    (J.height + J.thick * u.im * Real.sin (tiltAngle J.tilt (u.re + 26 / 5)), J.spot u) ∈
      linkBox H := by
  have hre := abs_le.1 ((Complex.abs_re_le_norm u).trans hu.2)
  have him := abs_le.1 ((Complex.abs_im_le_norm u).trans hu.2)
  have h : tiltAngle (Real.pi / 2) (u.re + 26 / 5) = Real.pi / 2 := by
    rw [tiltAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  rcases hJ with rfl | rfl
  · rw [firstGoal_spot, h, Real.cos_pi_div_two]
    refine ⟨?_, abs_lt.2 ?_, abs_lt.2 ?_⟩ <;> simp [firstGoal, h] <;> constructor <;> linarith
  · rw [secondGoal_spot, h, Real.cos_pi_div_two]
    refine ⟨?_, abs_lt.2 ?_, abs_lt.2 ?_⟩ <;> simp [secondGoal, h] <;> constructor <;> linarith

/-- In the box of an edge the bands of its two leaves run in two half planes. -/
theorem yMap_band_of_mem_linkBox (hP : Placeable g f N s G) {k : Fin 3} {H : ℝ} (hH : 100 ≤ H)
    {p : ℝ × ℂ} (hp : p ∈ flatBand k) (hx : yMap N s G p ∈ linkBox H) :
    (G k = firstGoal H → 0 < (yMap N s G p).2.re ∧ (yMap N s G p).2.im = -(2 / 5)) ∧
    (G k = secondGoal H → (yMap N s G p).2.re = 0 ∧ (yMap N s G p).2.im < -(2 / 5)) := by
  have htilt : ∀ {u : ℂ}, -2 < u.re → tiltAngle (Real.pi / 2) (u.re + 26 / 5) = Real.pi / 2 :=
    fun {u} hu => by rw [tiltAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
  obtain ⟨⟨h1, -⟩, h2, h3⟩ := hx
  rw [abs_lt] at h2 h3
  rcases yMap_band hP k hp with ⟨z, ρ, hρ, e⟩ | ⟨u, hu, e⟩
  · -- the riser does not enter the box
    rw [e] at h1 h2 h3
    have hr := abs_le.1 hρ.1
    constructor <;> intro hG <;> exfalso <;> rw [hG] at h2 h3
    · obtain ⟨τ, -, hτ, e'⟩ := route_moved (N := N) (s := s) (k := k) (z := z)
        (fits_firstGoal (g := 0) (f := 0) hH) (by simp [firstGoal]; linarith) hρ
      rw [e', hτ (by simp [firstGoal]; linarith), firstGoal_spot] at h2
      simp at h2
      linarith
    · obtain ⟨τ, -, hτ, e'⟩ := route_moved (N := N) (s := s) (k := k) (z := z)
        (fits_secondGoal (g := 0) (f := 0) hH) (by simp [secondGoal]; linarith) hρ
      rw [e', hτ (by simp [secondGoal]; linarith), secondGoal_spot] at h3
      simp at h3
      linarith
  · have h0 := hu.1
    rw [e] at h2 h3 ⊢
    constructor <;> intro hG <;> rw [hG] at h2 h3 ⊢
    · rw [firstGoal_spot] at h2 ⊢
      rw [htilt (by linarith [h2.2]), Real.cos_pi_div_two]
      exact ⟨by linarith, by ring⟩
    · rw [secondGoal_spot] at h3 ⊢
      rw [htilt (by linarith [h3.1]), Real.cos_pi_div_two]
      exact ⟨by ring, by linarith⟩

/-- **The atlas of a placed Y-clasper.** -/
theorem exists_isAtlas_placed (hP : Placeable g f N s G) {W : Type*} [TopologicalSpace W]
    [ChartedSpace Space W] [IsManifold (𝓡 3) ∞ W] (oW : Manifold.Orientation (𝓡 3) W)
    {J : ℝ × ℂ → W} (hJ : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ J (slab g f))
    (hJi : InjOn J (slab g f)) (hJo : ∀ p ∈ slab g f, (stdOr).PreservesAt oW J p) :
    ∃ χ, Clasper.IsAtlas oW (∅ : Set W) (fun k : Fin 3 => (J ∘ yMap N s G) '' flatLeaf k)
        (fun d : Fin 0 => d.elim0) (fun _ : Fin 1 => (J ∘ yMap N s G) '' Clasper.stdDisc)
        (fun k : Fin 3 => (J ∘ yMap N s G) '' flatBand k) Clasper.flatYEnds (fun _ => false) χ ∧
      ∀ k : Fin 3, ∀ p ∈ Clasper.stdAnnulus,
        χ (Sum.inl k) p = J (yMap N s G (Clasper.slotRot k (Clasper.stdFlip false p))) := by
  have hsub : ∀ p ∈ flatSurface, p ∈ yDomain ∧ yMap N s G p ∈ slab g f :=
    fun p hp => ⟨(yMap_surface hP hp).1, yMap_mem_slab hP hp⟩
  obtain ⟨T, hT, hsT, hTi⟩ := (injOn_yMap hP).exists_isOpen_superset
    (Clasper.GraphClasper.isCompact_carrier _)
    (fun p hp => (contMDiffAt_yMap hP.fits hP.size_pos (hsub p hp).1).continuousAt)
    (fun p hp => by
      obtain ⟨F, e, -, hF, -⟩ := yMap_eventuallyEq (N := N) hP.fits hP.size_pos (hsub p hp).1
      exact ⟨_, e, fun a ha b hb h => hF (by rw [← ha, ← hb, h])⟩)
  have hcont : ContinuousOn (yMap N s G) yDomain := fun p hp =>
    (contMDiffAt_yMap hP.fits hP.size_pos hp).continuousAt.continuousWithinAt
  set O : Set (ℝ × ℂ) := T ∩ (yDomain ∩ yMap N s G ⁻¹' slab g f)
  have hO : IsOpen O := hT.inter (hcont.isOpen_inter_preimage isOpen_yDomain (isOpen_slab g f))
  have hflat := Clasper.isAtlas_flatY (∅ : Set (ℝ × ℂ)) (fun _ _ _ => id) fun _ _ => id
  obtain ⟨χ₀, hχ₀, hin, heq⟩ := hflat.exists_isAtlas_subset_eqOn hO (by
    refine le_trans (le_of_eq ?_) (fun p hp => ⟨hsT hp, hsub p hp⟩ : flatSurface ⊆ O)
    rfl)
  have hj : ∀ p ∈ O, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (J ∘ yMap N s G) p := fun p hp =>
    (hJ.contMDiffAt ((isOpen_slab g f).mem_nhds hp.2.2)).comp p
      (contMDiffAt_yMap hP.fits hP.size_pos hp.2.1)
  have hmap := hχ₀.mapOn (o' := oW) (γ' := (∅ : Set W)) (j := J ∘ yMap N s G) (V := O)
    (fun c p hp => (hin c ⟨p, hp, rfl⟩).1) hj
    (fun a ha b hb h => hTi ha.1 hb.1 (hJi ha.2.2 hb.2.2 h))
    (fun p hp => Manifold.Orientation.PreservesAt.comp (hJo _ hp.2.2)
      (preservesAt_yMap hP.fits hP.size_pos hp.2.1)
      ((hJ.contMDiffAt ((isOpen_slab g f).mem_nhds hp.2.2)).mdifferentiableAt (by simp))
      ((contMDiffAt_yMap hP.fits hP.size_pos hp.2.1).mdifferentiableAt (by simp)))
    (fun p _ => BoundarylessManifold.isInteriorPoint) (fun p _ => Iff.rfl)
  refine ⟨fun c => J ∘ yMap N s G ∘ χ₀ c, ?_, fun k p hp => ?_⟩
  · have hd : (fun d : Fin 0 => (d.elim0 : Set W)) =
        fun d : Fin 0 => (J ∘ yMap N s G) '' (d.elim0 : Set (ℝ × ℂ)) := funext fun d => d.elim0
    rw [hd]
    exact hmap
  · show J (yMap N s G (χ₀ (Sum.inl k) p)) = _
    rw [heq (Sum.inl k) (.inl hp)]
    rfl

end FiniteTypeFoundations.Unfolding
