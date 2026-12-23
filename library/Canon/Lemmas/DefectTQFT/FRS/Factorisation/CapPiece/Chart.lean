/-
The chart of a cap in which the loop is round, with the discs at its sites.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.CapPiece.Slots
import Canon.Lemmas.DefectTQFT.FRS.Net.SegmentExistence
import Canon.Lemmas.DefectTQFT.Manifold.InjOnPart

/-!
# The discs at the sites of the loop

A window of a surface has a chart in which the loop of the cap is round.  Round discs of this
chart at the four sites of the loop are disjoint, lie in the window, and see the loop and its exit
as stars.

## Main definitions

* `DefectTQFT.FRS.CapPiece.disc`: the discs.

## Main results

* `DefectTQFT.FRS.CapPiece.exists_windowChart`: the chart.
* `DefectTQFT.FRS.CapPiece.isStar_disc`: the stars.
-/

open Set Metric Real
open scoped Manifold ContDiff

noncomputable section

namespace DefectTQFT.FRS.CapPiece

open Net (Plane polar dir Disc upper)

variable (ring : Bool)

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {Ψ : Plane → X}

/-- The coordinates of the window from those of the chart. -/
def fromShift : Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane where
  toFun w := fromDisc (w + EuclideanSpace.single 0 4)
  invFun z := toDisc z - EuclideanSpace.single 0 4
  left_inv w := by simp [toDisc_fromDisc]
  right_inv z := by simp [fromDisc_toDisc]
  contMDiff_toFun := (contDiff_fromDisc.comp (contDiff_id.add contDiff_const)).contMDiff
  contMDiff_invFun := (contDiff_toDisc.sub contDiff_const).contMDiff

/-- **The chart of a window.** -/
theorem exists_windowChart [IsManifold (𝓡∂ 2) ∞ X]
    (hΨ : ∀ z ∈ window ring, IsLocalDiffeomorphAt 𝓘(ℝ, Plane) (𝓡∂ 2) ∞ Ψ z)
        (hinj : InjOn Ψ (window ring)) :
    ∃ e : OpenPartialHomeomorph X (EuclideanHalfSpace 2),
      e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X ∧ e.source = Ψ '' window ring ∧
      ∀ z ∈ window ring, e.extend (𝓡∂ 2) (Ψ z) = toDisc z := by
  set O : Set Plane := fromShift ⁻¹' window ring with hO
  obtain ⟨e, he, hsrc, hcoord⟩ := DefectTQFT.exists_planeChart_of_isOpen (G := Ψ ∘ fromShift)
    (O := O) (M := 4) ((isOpen_window ring).preimage fromShift.continuous)
    (fun w hw => by
      obtain ⟨⟨h, -⟩, -⟩ : fromDisc (w + EuclideanSpace.single 0 4) ∈ box := window_subset ring hw
      simp [fromDisc] at h
      linarith)
    (fun w hw => IsLocalDiffeomorphAt.comp (𝓡∂ 2) X (fromShift.isLocalDiffeomorph w)
      (hΨ _ hw))
    (hinj.comp fromShift.injective.injOn fun _ h => h)
  refine ⟨e, he, ?_, fun z hz => ?_⟩
  · rw [hsrc, image_comp, hO]
    exact congrArg _ (image_preimage_eq (window ring) fromShift.surjective)
  · have hw : toDisc z - EuclideanSpace.single 0 4 ∈ O := by
      show fromDisc (_ + _) ∈ window ring
      rwa [sub_add_cancel, fromDisc_toDisc]
    have h := hcoord _ hw
    rw [sub_add_cancel] at h
    rw [← h]
    show _ = e.extend (𝓡∂ 2) (Ψ (fromDisc (_ + _)))
    rw [sub_add_cancel, fromDisc_toDisc]

theorem centre_apply (i : Fin 4) : centre i =
    ![!₂[4, 1], !₂[4, 5], !₂[4 - √3, 4], !₂[4 + √3, 4]] i := by
  have e : cos (5 * π / 6) = -(√3 / 2) ∧ sin (5 * π / 6) = 1 / 2 := by
    rw [show 5 * π / 6 = π - π / 6 by ring]
    simp
  ext k
  fin_cases i <;> fin_cases k <;> simp [centre, polar, vertexAngle, e.1, e.2] <;> ring

theorem sq_add_sq_le {p : Plane} {i : Fin 4} (h : dist p (centre i) ≤ discRadius ring i) :
    (p 0 - centre i 0) ^ 2 + (p 1 - centre i 1) ^ 2 ≤ discRadius ring i ^ 2 := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two,
    sqrt_le_left (discRadius_mem ring i).1.le] at h
  simpa [Real.dist_eq, sq_abs] using h

/-- The discs lie in the window, that at the bottom low and the others high. -/
theorem fromDisc_mem_box {p : Plane} {i : Fin 4} (h : dist p (centre i) ≤ discRadius ring i) :
    fromDisc p ∈ box ∧ (i ≠ 0 → 17 / 4 ≤ fromDisc p 1) ∧ (i = 0 → fromDisc p 1 < 9 / 2) := by
  have h' := sq_add_sq_le ring h
  have h3 := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  have h31 : 17 / 10 < √3 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have h32 : √3 < 7 / 4 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  have h0 : |p 0 - centre i 0| ≤ discRadius ring i :=
    abs_le_of_sq_le_sq (by nlinarith) (discRadius_mem ring i).1.le
  have h1 : |p 1 - centre i 1| ≤ discRadius ring i :=
    abs_le_of_sq_le_sq (by nlinarith) (discRadius_mem ring i).1.le
  rw [abs_le] at h0 h1
  rw [centre_apply] at h' h0 h1
  fin_cases i <;> simp [discRadius] at h' h0 h1 <;> simp [box, fromDisc]
  · have hr : (if ring then 3 / 4 else 12 / 5 : ℝ) ≤ 12 / 5 := by split_ifs <;> norm_num
    have hq : (p 0 - 4) ^ 2 + (p 1 - 1) ^ 2 ≤ (12 / 5) ^ 2 := by
      cases ring <;> simp at h' <;> linarith
    clear h'
    refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> nlinarith [sq_nonneg (p 0 - 4), sq_nonneg (p 1 - 2)]
  · refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;> nlinarith [sq_nonneg (p 0 - 4)]
  · refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;>
      nlinarith [sq_nonneg (p 0 - 4), sq_nonneg (p 0 - 4 + √3 - (p 1 - 4)),
        sq_nonneg (√3 * (p 1 - 4) + (p 0 - 4 + √3))]
  · refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;>
      nlinarith [sq_nonneg (p 0 - 4), sq_nonneg (p 0 - 4 - √3 - (p 1 - 4)),
        sq_nonneg (√3 * (p 1 - 4) - (p 0 - 4 - √3))]

/-- The discs lie in the window of their figure. -/
theorem fromDisc_mem_window {p : Plane} {i : Fin 4}
    (h : dist p (centre i) ≤ discRadius ring i) : fromDisc p ∈ window ring := by
  cases ring
  · exact (fromDisc_mem_box false h).1
  · refine ⟨(fromDisc_mem_box true h).1, fun e => ?_⟩
    rw [mem_singleton_iff] at e
    have e' : p = !₂[4, 3] := by
      rw [← toDisc_fromDisc p, e]
      ext k
      fin_cases k <;> simp [toDisc]
    rw [e', dist_comm, centre, Net.dist_polar] at h
    fin_cases i <;> norm_num [discRadius] at h

theorem discRadius_lt_centre (i : Fin 4) : discRadius ring i < centre i 0 := by
  have h32 : √3 < 7 / 4 := (sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [centre_apply]
  fin_cases i <;> cases ring <;> simp [discRadius] <;> linarith [sqrt_nonneg (3 : ℝ)]

variable {e : OpenPartialHomeomorph X (EuclideanHalfSpace 2)}
  (he : e ∈ IsManifold.maximalAtlas (𝓡∂ 2) ∞ X) (hsrc : e.source = Ψ '' window ring)
  (hcoord : ∀ z ∈ window ring, e.extend (𝓡∂ 2) (Ψ z) = toDisc z)

/-- The disc at a site. -/
def disc (i : Fin 4) : Disc X where
  chart := e
  chart_mem := he
  centre := centre i
  centre_mem := (discRadius_mem ring i).1.le.trans (discRadius_lt_centre ring i).le
  radius := discRadius ring i
  radius_pos := (discRadius_mem ring i).1
  subset_target := fun p hp => by
    have hz := fromDisc_mem_window ring (mem_closedBall.1 hp.1)
    have h := (e.extend (𝓡∂ 2)).map_source (x := Ψ (fromDisc p)) (by
      rw [e.extend_source, hsrc]
      exact mem_image_of_mem Ψ hz)
    rwa [hcoord _ hz, toDisc_fromDisc] at h
  centred := Or.inr (discRadius_lt_centre ring i)

include hsrc hcoord

theorem coord_disc {i : Fin 4} {z : Plane} (hz : z ∈ window ring) :
    (disc ring he hsrc hcoord i).coord (Ψ z) = toDisc z :=
  hcoord z hz

theorem coord_symm_disc {i : Fin 4} {p : Plane} (hp : dist p (centre i) ≤ discRadius ring i) :
    (disc ring he hsrc hcoord i).coord.symm p = Ψ (fromDisc p) := by
  have hz := fromDisc_mem_window ring hp
  have h := coord_disc ring he hsrc hcoord (i := i) hz
  rw [toDisc_fromDisc] at h
  conv_lhs => rw [← h]
  refine PartialEquiv.left_inv _ ?_
  show Ψ (fromDisc p) ∈ (e.extend (𝓡∂ 2)).source
  rw [e.extend_source, hsrc]
  exact mem_image_of_mem Ψ hz

theorem carrier_disc (i : Fin 4) : (disc ring he hsrc hcoord i).carrier =
    Ψ '' (fromDisc '' closedBall (centre i) (discRadius ring i)) := by
  rw [Disc.carrier_eq_image, ← image_comp]
  ext y
  constructor
  · rintro ⟨p, ⟨hp, -⟩, rfl⟩
    exact ⟨p, hp, (coord_symm_disc ring he hsrc hcoord (mem_closedBall.1 hp)).symm⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p, ⟨hp, ?_⟩, coord_symm_disc ring he hsrc hcoord (mem_closedBall.1 hp)⟩
    have h : dist p (centre i) ≤ discRadius ring i := mem_closedBall.1 hp
    have h0 := (PiLp.dist_apply_le (p := 2) p (centre i) 0).trans h
    rw [Real.dist_eq, abs_le] at h0
    show (0 : ℝ) ≤ p 0
    linarith [discRadius_lt_centre ring i]

theorem carrier_disc_subset (i : Fin 4) : (disc ring he hsrc hcoord i).carrier ⊆ Ψ '' window ring
    := by
  rw [carrier_disc ring he hsrc hcoord]
  refine image_mono ?_
  rintro _ ⟨p, hp, rfl⟩
  exact (fromDisc_mem_window ring (mem_closedBall.1 hp))

theorem centrePt_disc (i : Fin 4) : (disc ring he hsrc hcoord i).centrePt = Ψ (place i) := by
  refine (coord_symm_disc ring he hsrc hcoord (p := centre i) ?_).trans ?_
  · rw [dist_self]
    exact (discRadius_mem ring i).1.le
  · rw [← toDisc_place, fromDisc_toDisc]

theorem mem_carrier_iff (hinj : InjOn Ψ (window ring)) {i : Fin 4} {z : Plane}
    (hz : z ∈ window ring) :
    Ψ z ∈ (disc ring he hsrc hcoord i).carrier ↔ dist (toDisc z) (centre i) ≤ discRadius ring i :=
        by
  rw [carrier_disc ring he hsrc hcoord]
  refine ⟨?_, fun h => ⟨z, ⟨toDisc z, mem_closedBall.2 h, fromDisc_toDisc z⟩, rfl⟩⟩
  rintro ⟨_, ⟨p, hp, rfl⟩, e'⟩
  rw [← hinj (fromDisc_mem_window ring (mem_closedBall.1 hp)) hz e', toDisc_fromDisc]
  exact mem_closedBall.1 hp

/-- The discs are disjoint. -/
theorem disjoint_disc (hinj : InjOn Ψ (window ring)) {i i' : Fin 4} (h : i ≠ i') :
    Disjoint (disc ring he hsrc hcoord i).carrier (disc ring he hsrc hcoord i').carrier := by
  refine disjoint_left.2 fun y hy hy' => ?_
  obtain ⟨z, hz, rfl⟩ := carrier_disc_subset ring he hsrc hcoord i hy
  rw [mem_carrier_iff ring he hsrc hcoord hinj hz] at hy hy'
  have hd := (dist_triangle_left (centre i) (centre i') (toDisc z)).trans (add_le_add hy hy')
  have h31 : 17 / 10 < √3 := (lt_sqrt (by norm_num)).2 (by norm_num)
  have h3 := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, sqrt_le_left
      (add_nonneg (discRadius_mem ring i).1.le
    (discRadius_mem ring i').1.le), centre_apply, centre_apply] at hd
  fin_cases i <;> fin_cases i' <;> first
    | exact absurd rfl h
    | (cases ring <;> simp [discRadius, Real.dist_eq, sq_abs] at hd <;> nlinarith)

/-- The rays in the surface. -/
theorem rayCurve_disc (i : Fin 4) (j : Fin (size ring i)) {ρ : ℝ}
    (hρ : ρ ∈ Icc 0 (discRadius ring i)) :
    (disc ring he hsrc hcoord i).rayCurve (fun j : Fin (size ring i) => rayAngle ring i j) j ρ =
      Ψ (windowRay ring i j ρ) := by
  refine coord_symm_disc ring he hsrc hcoord (p := polar (centre i) ρ (rayAngle ring i j ρ)) ?_
  rw [Net.dist_polar, abs_of_nonneg hρ.1]
  exact hρ.2

omit hsrc hcoord in
theorem continuous_rayAngle (i : Fin 4) (j : ℕ) : Continuous (rayAngle ring i j) := by
  unfold rayAngle
  split_ifs
  · exact continuous_const
  · exact continuous_const.add (continuous_const.mul
      (continuous_const.add (continuous_arcsin.comp (continuous_id.div_const 4))))

omit hsrc hcoord in
theorem contDiffOn_rayAngle (i : Fin 4) (j : ℕ) :
    ContDiffOn ℝ ∞ (rayAngle ring i j) (Icc 0 (discRadius ring i)) := by
  unfold rayAngle
  split_ifs
  · exact contDiffOn_const
  · refine contDiffOn_const.add (contDiffOn_const.mul (contDiffOn_const.add fun ρ hρ => ?_))
    have h1 : ρ / 4 < 1 := by linarith [hρ.2, (discRadius_mem ring i).2]
    have h2 : -1 < ρ / 4 := by linarith [hρ.1]
    exact ((Real.contDiffAt_arcsin h2.ne' h1.ne).comp ρ
      (contDiffAt_id.div_const _)).contDiffWithinAt

omit hsrc hcoord in
theorem separated_rayAngle (i : Fin 4) :
    Net.Separated (fun j : Fin (size ring i) => rayAngle ring i j) (discRadius ring i) := by
  intro ρ hρ j j' h
  by_contra hne
  set α := arcsin (ρ / 4) with hα
  have hcos : 0 < cos α := cos_pos_of_mem_Ioo
    ⟨lt_of_lt_of_le (by linarith [pi_pos]) (arcsin_nonneg.2 (by linarith [hρ.1])),
      arcsin_lt_pi_div_two.2 (by linarith [hρ.2, (discRadius_mem ring i).2])⟩
  have h0 := congrArg (fun v : Plane => v 0) h
  have h1 := congrArg (fun v : Plane => v 1) h
  have hne' : (j : ℕ) ≠ j' := fun e => hne (Fin.ext e)
  have hj := j.2
  have hj' := j'.2
  have e : cos (5 * π / 6) = -(√3 / 2) ∧ sin (5 * π / 6) = 1 / 2 := by
    rw [show 5 * π / 6 = π - π / 6 by ring]
    simp
  fin_cases i <;> cases ring <;> simp [size] at hj hj' <;>
    simp [rayAngle, IsExit, raySign, vertexAngle, ← hα] at h0 h1 <;>
    (rcases (show (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2 by omega) with a | a | a <;>
      rcases (show (j' : ℕ) = 0 ∨ (j' : ℕ) = 1 ∨ (j' : ℕ) = 2 by omega) with b | b | b <;>
      first
        | omega
        | (simp [a, b, cos_add, sin_add, e.1, e.2] at h0 h1
           nlinarith [sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)]))

/-- **The stars at the sites.** -/
theorem isStar_disc (hinj : InjOn Ψ (window ring)) {G : Set X}
    (hG : ∀ z ∈ window ring, Ψ z ∈ G ↔ z ∈ figure ring)
    (i : Fin 4) :
    Net.IsStar G (disc ring he hsrc hcoord i) fun j : Fin (size ring i) => rayAngle ring i j := by
  refine ⟨by fin_cases i <;> cases ring <;> simp [size], fun j => continuous_rayAngle ring i j,
    fun j => contDiffOn_rayAngle ring i j, separated_rayAngle ring i, ?_⟩
  have hex : ∀ ρ, |ρ| ≤ discRadius ring i → ∀ j : Fin (size ring i),
      polar (centre i) ρ (rayAngle ring i j ρ) = toDisc (windowRay ring i j ρ) := fun ρ _ j =>
    (toDisc_fromDisc _).symm
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, ⟨hxG, hx⟩, rfl⟩
    obtain ⟨z, hz, rfl⟩ := carrier_disc_subset ring he hsrc hcoord i hx
    rw [mem_carrier_iff ring he hsrc hcoord hinj hz] at hx
    rw [coord_disc ring he hsrc hcoord hz]
    show toDisc z ∈ Net.rays (centre i) (fun j : Fin (size ring i) => rayAngle ring i j)
        (discRadius ring i)
    have hr := discRadius_mem ring i
    refine mem_insert_of_mem _ (mem_iUnion.2 ?_)
    rcases mem_figure_iff.1 ((hG z hz).1 hxG) with ⟨t, rfl⟩ | ⟨h0, h5⟩
    · -- reduce the angle
      obtain ⟨d, hd, hdt⟩ : ∃ d, |d| ≤ π ∧ loop (vertexAngle i + d) = loop t := by
        refine ⟨toIocMod (mul_pos two_pos pi_pos) (-π) (t - vertexAngle i), ?_,
          loop_eq_loop_iff.2 ⟨toIocDiv (mul_pos two_pos pi_pos) (-π) (t - vertexAngle i), ?_⟩⟩
        · obtain ⟨h1, h2⟩ := toIocMod_mem_Ioc (mul_pos two_pos pi_pos) (-π) (t - vertexAngle i)
          exact abs_le.2 ⟨h1.le, by linarith⟩
        · have := toIocMod_add_toIocDiv_zsmul (mul_pos two_pos pi_pos) (-π) (t - vertexAngle i)
          rw [zsmul_eq_mul] at this
          linarith
      rw [← hdt, toDisc_loop] at hx ⊢
      have hb := discWidth_lt_pi_div_two ring i
      rcases abs_le_or_le_of_dist_le hx with hd' | hd'
      swap
      · linarith [pi_pos]
      obtain ⟨j, hj, hjd⟩ : ∃ j : Fin (size ring i), ¬ IsExit ring i j ∧ d = raySign j * |d| := by
        have hs : 2 ≤ size ring i := by fin_cases i <;> cases ring <;> simp [size]
        rcases le_total d 0 with h | h
        · refine ⟨⟨0, by omega⟩, fun h' => by simp [IsExit] at h', ?_⟩
          simp [raySign, abs_of_nonpos h]
        · by_cases h1 : IsExit ring i 1
          · refine ⟨⟨2, by rcases h1.1 with rfl | ⟨rfl, rfl⟩ <;> simp [size]⟩,
              fun h' => by simp [IsExit] at h', ?_⟩
            simp [raySign, abs_of_nonneg h]
          · refine ⟨⟨1, by omega⟩, h1, ?_⟩
            simp [raySign, abs_of_nonneg h]
      refine ⟨j, 4 * sin (|d| / 2), ?_, ?_⟩
      · have hsin : sin (|d| / 2) ≤ sin (discWidth ring i / 2) :=
          sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos, abs_nonneg d])
            (by linarith [pi_pos]) (by linarith)
        rw [sin_half_discWidth ring] at hsin
        exact ⟨mul_nonneg four_pos.le (sin_nonneg_of_nonneg_of_le_pi (by positivity)
          (by linarith [pi_pos])), by linarith⟩
      · show polar (centre i) (4 * sin (|d| / 2)) (rayAngle ring i j (4 * sin (|d| / 2))) = _
        rw [polar_rayAngle ring hj (by
          rw [abs_mul, abs_of_pos (four_pos (α := ℝ))]
          linarith [abs_sin_le_one (|d| / 2)]), rayTime, mul_div_cancel_left₀ _ four_ne_zero,
          arcsin_sin (by linarith [pi_pos, abs_nonneg d]) (by linarith),
          mul_div_cancel₀ _ two_ne_zero, ← hjd]
    · -- a straight ray
      have h' := sq_add_sq_le ring hx
      rw [centre_apply] at h'
      simp [toDisc, h0] at h'
      have hj : IsExit ring i 1 ∧ place i 1 ≤ z 1 := by
        have h3 := sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
        have h31 : 17 / 10 < √3 := (lt_sqrt (by norm_num)).2 (by norm_num)
        rcases h5 with h5 | ⟨rfl, h1, h3'⟩ <;> fin_cases i <;> (try cases ring) <;>
          simp [discRadius, IsExit, place] at * <;> nlinarith
      have hρ : z 1 - place i 1 ∈ Icc 0 (discRadius ring i) := by
        refine ⟨by linarith [hj.2], (abs_le.1 (abs_le_of_sq_le_sq ?_ hr.1.le)).2⟩
        rcases hj.1.1 with rfl | ⟨rfl, rfl⟩ <;> simp [discRadius, place] at h' ⊢ <;> linarith
      refine ⟨⟨1, ?_⟩, z 1 - place i 1, hρ, ?_⟩
      · rcases hj.1.1 with rfl | ⟨rfl, rfl⟩ <;> simp [size]
      · refine (hex _ ?_ _).trans ?_
        · rw [abs_of_nonneg hρ.1]
          exact hρ.2
        · show toDisc (windowRay ring i 1 (z 1 - place i 1)) = _
          rw [windowRay_exit ring hj.1]
          congr 1
          ext k
          fin_cases k <;> simp [h0]
  · rintro p hp
    rcases mem_insert_iff.1 hp with rfl | hp
    · have hc := fromDisc_mem_window ring (p := centre i) (i := i)
        (by rw [dist_self]; exact (discRadius_mem ring i).1.le)
      refine ⟨Ψ (fromDisc (centre i)), ⟨(hG _ hc).2 ?_, ?_⟩, ?_⟩
      · rw [← toDisc_place, fromDisc_toDisc, ← loop_vertexAngle]
        exact loop_mem_figure ring _
      · rw [mem_carrier_iff ring he hsrc hcoord hinj hc, toDisc_fromDisc, dist_self]
        exact (discRadius_mem ring i).1.le
      · rw [coord_disc ring he hsrc hcoord hc, toDisc_fromDisc]
        rfl
    · obtain ⟨j, ρ, hρ, rfl⟩ := mem_iUnion.1 hp
      have hd : dist (polar (centre i) ρ (rayAngle ring i j ρ)) (centre i) ≤ discRadius ring i := by
        rw [Net.dist_polar, abs_of_nonneg hρ.1]
        exact hρ.2
      have hbx := fromDisc_mem_window ring hd
      refine ⟨Ψ (windowRay ring i j ρ), ⟨(hG _ hbx).2 ?_, ?_⟩, ?_⟩
      · by_cases hj : IsExit ring i j
        · show windowRay ring i j ρ ∈ figure ring
          rw [windowRay_exit ring hj, mem_figure_iff]
          have hρ' : ρ ≤ discRadius ring i := hρ.2
          refine Or.inr ⟨by simp, ?_⟩
          rcases hj.1 with rfl | ⟨rfl, rfl⟩ <;> simp [place, discRadius] at hρ' ⊢
          · exact Or.inl hρ.1
          · exact Or.inr ⟨hρ.1, by linarith⟩
        · show windowRay ring i j ρ ∈ figure ring
          have hρ' : ρ ≤ discRadius ring i := hρ.2
          rw [windowRay_eq_loop ring hj (by
            rw [abs_of_nonneg hρ.1]; linarith [(discRadius_mem ring i).2])]
          exact loop_mem_figure ring _
      · rw [windowRay, mem_carrier_iff ring he hsrc hcoord hinj hbx, toDisc_fromDisc]
        exact hd
      · rw [windowRay, coord_disc ring he hsrc hcoord hbx, toDisc_fromDisc]
        rfl

end DefectTQFT.FRS.CapPiece

end
