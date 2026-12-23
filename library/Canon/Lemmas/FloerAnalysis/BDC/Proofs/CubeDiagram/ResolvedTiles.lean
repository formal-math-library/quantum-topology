/-
The regions of a resolved code are discs.
-/
import Canon.Lemmas.FloerAnalysis.BDC.Proofs.CubeDiagram.ResolvedSides
import Canon.Lemmas.Surface.TileChain

/-!
# The regions of a resolved code

Where a function that is flat for the deletion is not zero, the tiles are discs with at most two
sides on deleted arcs, and a tile at a kept crossing has at most one.  So the tiles of such a
region are a chain, and the region is a disc without the basepoint.

## Main results

* `FloerAnalysis.BDC.IsResolution.exists_disc_newRegion`: the regions off the basepoint.
* `FloerAnalysis.BDC.IsResolution.cornerRegion_unchanged`: the regions away from the first arc.
-/

noncomputable section

open Set Function Metric Filter Topology HeegaardFloer
open scoped Topology

namespace FloerAnalysis.BDC

open Gadget
open CodeDarts (IsDartCode codeMap endColour)
open Cells (box squareCoord squareSide sideTime)

/-- The times between two times are those of the points between two points. -/
theorem exists_image_sideTime {lo hi : ℝ} (h0 : 0 ≤ lo) (hlt : lo < hi) (h1 : hi ≤ 1) :
    ∃ A B, -1 ≤ A ∧ A < B ∧ B ≤ 1 ∧ sideTime '' Ioo A B = Ioo lo hi := by
  have hc : Continuous sideTime := by unfold Cells.sideTime; fun_prop
  have hex : ∀ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ Icc (-1 : ℝ) 1, sideTime x = t := fun t ht =>
    intermediate_value_Icc (by norm_num) hc.continuousOn
      (by rwa [Cells.sideTime_neg_one, Cells.sideTime_one])
  obtain ⟨A, hA, rfl⟩ := hex lo ⟨h0, hlt.le.trans h1⟩
  obtain ⟨B, hB, rfl⟩ := hex hi ⟨h0.trans hlt.le, h1⟩
  have hAB := Cells.strictMono_sideTime.lt_iff_lt.1 hlt
  refine ⟨A, B, hA.1, hAB, hB.2, Subset.antisymm ?_ (intermediate_value_Ioo hAB.le hc.continuousOn)⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨Cells.strictMono_sideTime hx.1, Cells.strictMono_sideTime hx.2⟩

/-- A point of the first family of lines of the disc, the ends of the horizontal diameter being
single points. -/
def lensCoord (q : ℝ × ℝ) : ℂ :=
  ⟨Real.cos (Real.pi * sideTime q.1), -q.2 * Real.sin (Real.pi * sideTime q.1)⟩

theorem continuous_lensCoord : Continuous lensCoord := by
  have h : lensCoord = fun q : ℝ × ℝ => (Real.cos (Real.pi * sideTime q.1) : ℂ) +
      ((-q.2 * Real.sin (Real.pi * sideTime q.1) : ℝ) : ℂ) * Complex.I :=
    funext fun q => Complex.ext
      (by simp only [lensCoord, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring)
      (by simp only [lensCoord, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring)
  rw [h]
  unfold Cells.sideTime
  fun_prop

theorem lens_angle {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    Real.pi * sideTime x ∈ Icc 0 Real.pi ∧ 0 ≤ Real.sin (Real.pi * sideTime x) := by
  obtain ⟨h0, h1⟩ := Cells.sideTime_mem_Icc hx
  have h := Real.pi_pos
  have hm : Real.pi * sideTime x ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg h.le h0, mul_le_of_le_one_right h.le h1⟩
  exact ⟨hm, Real.sin_nonneg_of_nonneg_of_le_pi hm.1 hm.2⟩

theorem lens_sin_pos {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    0 < Real.sin (Real.pi * sideTime x) := by
  obtain ⟨h0, h1⟩ := Cells.sideTime_mem_Ioo hx
  exact Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos h0)
    (mul_lt_of_lt_one_right Real.pi_pos h1)

theorem norm_lensCoord_le {q : ℝ × ℝ} (hq : q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    ‖lensCoord q‖ ≤ 1 := by
  rw [Complex.norm_def, Real.sqrt_le_one, Complex.normSq_apply]
  have := Real.sin_sq_add_cos_sq (Real.pi * sideTime q.1)
  simp only [lensCoord]
  nlinarith [mul_self_nonneg (Real.sin (Real.pi * sideTime q.1)),
    mul_nonneg (sub_nonneg.2 hq.2.2) (by linarith [hq.2.1] : (0 : ℝ) ≤ 1 + q.2)]

theorem eq_of_lensCoord_eq {q q' : ℝ × ℝ} (hx : q.1 ∈ Ioo (-1 : ℝ) 1)
    (hx' : q'.1 ∈ Icc (-1 : ℝ) 1) (e : lensCoord q = lensCoord q') : q' = q := by
  simp only [lensCoord, Complex.ext_iff] at e
  have hx1 := Real.injOn_cos (lens_angle (Ioo_subset_Icc_self hx)).1 (lens_angle hx').1 e.1
  have e1 : q'.1 = q.1 :=
    Cells.strictMono_sideTime.injective (mul_left_cancel₀ Real.pi_ne_zero hx1.symm)
  have e2 := e.2
  rw [e1] at e2
  exact Prod.ext e1 (neg_injective (mul_right_cancel₀ (lens_sin_pos hx).ne' e2)).symm

theorem image_lensCoord : lensCoord '' Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 = ball 0 1 := by
  refine Subset.antisymm ?_ fun z hz => ?_
  · rintro _ ⟨q, hq, rfl⟩
    rw [mem_ball_zero_iff, Complex.norm_def, Real.sqrt_lt' one_pos, Complex.normSq_apply]
    have := Real.sin_sq_add_cos_sq (Real.pi * sideTime q.1)
    simp only [lensCoord]
    nlinarith [mul_pos (lens_sin_pos hq.1) (lens_sin_pos hq.1), mul_pos (sub_pos.2 hq.2.2)
      (by linarith [hq.2.1] : (0 : ℝ) < 1 + q.2)]
  · rw [mem_ball_zero_iff, Complex.norm_def, Real.sqrt_lt' one_pos, Complex.normSq_apply] at hz
    have hre : z.re ∈ Ioo (-1 : ℝ) 1 :=
      abs_lt.1 ((sq_lt_one_iff_abs_lt_one z.re).1 (by nlinarith))
    obtain ⟨x, hx, ex⟩ := intermediate_value_Ioo' (f := fun x => Real.cos (Real.pi * sideTime x))
      (by norm_num : (-1 : ℝ) ≤ 1) (by unfold Cells.sideTime; fun_prop)
      (show z.re ∈ Ioo (Real.cos (Real.pi * sideTime 1)) (Real.cos (Real.pi * sideTime (-1))) by
        simpa using hre)
    have hs := lens_sin_pos hx
    have := Real.sin_sq_add_cos_sq (Real.pi * sideTime x)
    simp only at ex
    rw [← ex] at hz
    refine ⟨(x, -z.im / Real.sin (Real.pi * sideTime x)), ⟨hx, ?_⟩, ?_⟩
    · have habs : |-z.im / Real.sin (Real.pi * sideTime x)| < 1 := by
        rw [abs_div, abs_of_pos hs, div_lt_one hs, abs_neg]
        exact abs_lt_of_sq_lt_sq (by nlinarith) hs.le
      exact abs_lt.1 habs
    · refine Complex.ext ex ?_
      simp only [lensCoord]
      field_simp

theorem lensCoord_bottom (x : ℝ) : lensCoord (x, -1) = Surface.rim 2 (sideTime x) := by
  rw [Surface.rim, Circle.coe_exp, show 2 * Real.pi * sideTime x / ((2 : ℕ) : ℝ) =
    Real.pi * sideTime x by push_cast; ring]
  refine Complex.ext ?_ ?_
  · exact (Complex.exp_ofReal_mul_I_re _).symm
  · rw [Complex.exp_ofReal_mul_I_im]
    simp [lensCoord]

variable {Y : Type*} [TopologicalSpace Y] {m g : ℕ} {S : Set Y} {a b : Fin g × Circle → Y}
  {w : Y} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {P : Finset (Fin m × ZMod 4)} {pt : Fin m → Y} {c χ : Fin m → OpenPartialHomeomorph S ℂ}
  {arc : Fin m × ZMod 4 → ℝ → Y} {hc : IsDartCode edge circ} {o : Fin m × ZMod 4} {L k N : ℕ}
  {γ : ℝ → Y} {t₀ t₁ : ℝ} {D : Fin m × ZMod 4 → ℤ} {u u' : Fin m × ZMod 4} {Q : ℝ × ℝ → Y}
  {α β : ℝ → ℝ}

/-! ### Faces with four steps -/

/-- The corners of a face with four steps. -/
theorem mem_faceOf_four (he : ∀ d, edge (edge d) = d) {x y : Fin m × ZMod 4}
    (h4 : IsPeriodicPt (faceNext edge) 4 x) (hy : y ∈ faceOf edge x) :
    y = x ∨ y = faceNext edge x ∨ y = faceNext edge (faceNext edge x) ∨
      y = faceNext edge (faceNext edge (faceNext edge x)) := by
  obtain ⟨n, rfl⟩ := (mem_faceOf_iff he).1 hy
  rw [← h4.iterate_mod_apply n]
  have := Nat.mod_lt n (show 4 > 0 by norm_num)
  interval_cases n % 4 <;> simp

/-- A face with four steps has two or four corners. -/
theorem card_faceOf_four (hc : IsDartCode edge circ) {x : Fin m × ZMod 4}
    (h4 : IsPeriodicPt (faceNext edge) 4 x) :
    (faceOf edge x).card = 4 ∨
      (faceOf edge x).card = 2 ∧ faceNext edge (faceNext edge x) = x := by
  rw [CodeDarts.card_faceOf hc.edge_edge]
  have hdvd := h4.minimalPeriod_dvd
  have hle := Nat.le_of_dvd (by norm_num) hdvd
  have hpos : 0 < minimalPeriod (faceNext edge) x := h4.minimalPeriod_pos (by norm_num)
  have hne : minimalPeriod (faceNext edge) x ≠ 1 := by
    rw [Ne, minimalPeriod_eq_one_iff_isFixedPt]
    intro h
    have h' := endColour_faceNext hc x
    rw [show faceNext edge x = x from h] at h'
    simp at h'
  rcases (show minimalPeriod (faceNext edge) x = 2 ∨ minimalPeriod (faceNext edge) x = 3 ∨
    minimalPeriod (faceNext edge) x = 4 by omega) with h | h | h
  · exact Or.inr ⟨h, by
      have := isPeriodicPt_minimalPeriod (faceNext edge) x
      rwa [h] at this⟩
  · rw [h] at hdvd
    omega
  · exact Or.inl h

/-- **A closed disc of a face seen as a square** with the arc of the first corner below and that of
the third above. -/
theorem CellModel.exists_sideChart (C : CellModel S a b w edge circ P pt c arc)
    (hc : IsDartCode edge circ) {s : Fin m × ZMod 4} (hs : s ∉ P)
    (hinj : InjOn Prod.fst (faceOf edge s : Set (Fin m × ZMod 4)))
    (h4 : IsPeriodicPt (faceNext edge) 4 s) :
    ∃ Q : ℝ × ℝ → Y, ContinuousOn Q (Icc (-1) 1 ×ˢ Icc (-1) 1) ∧
      (∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, z.1 ∈ Ioo (-1 : ℝ) 1 →
        ∀ z' ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Q z = Q z' → z' = z) ∧
      Q '' Ioo (-1) 1 ×ˢ Ioo (-1) 1 = cornerRegion (range a ∪ range b) c s ∧
      (∀ x ∈ Icc (-1 : ℝ) 1, Q (x, -1) = arc s (sideTime x)) ∧
      (faceNext edge (faceNext edge s) ≠ s → ∀ x ∈ Icc (-1 : ℝ) 1,
        Q (x, 1) = arc (faceNext edge (faceNext edge s)) (sideTime (-x))) := by
  obtain ⟨G, hGc, hGi, hGb, hGr⟩ := C.cell s hs hinj
  rcases card_faceOf_four hc h4 with hn | ⟨hn, h2⟩ <;> rw [hn] at hGr
  · have hm : ∀ q ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, (⟨q.1, q.2⟩ : ℂ) ∈ box 1 1 := fun q hq =>
      Cells.mem_box.2 ⟨abs_le.2 hq.1, abs_le.2 hq.2⟩
    have hside : ∀ j : ℕ, j < 4 → ∀ y ∈ Icc (-1 : ℝ) 1,
        G (squareCoord (squareSide j y)) = arc ((faceNext edge)^[j] s) (sideTime y) := by
      intro j hj y hy
      rw [Cells.squareCoord_squareSide j hy]
      exact hGr j hj _ (Cells.sideTime_mem_Icc hy)
    have hcont : Continuous fun q : ℝ × ℝ => squareCoord ⟨q.1, q.2⟩ :=
      Cells.continuous_squareCoord.comp
        (((Complex.continuous_ofReal.comp continuous_fst).add
          ((Complex.continuous_ofReal.comp continuous_snd).mul
            (continuous_const (y := Complex.I)))).congr
          fun q => Complex.ext (by simp) (by simp))
    refine ⟨fun q => G (squareCoord ⟨q.1, q.2⟩),
      hGc.comp hcont.continuousOn fun q hq => Cells.squareCoord_mem_closedBall (hm q hq),
      fun z hz _ z' hz' e => ?_, ?_, fun x hx => ?_, fun _ x hx => ?_⟩
    · have := Cells.injective_squareCoord (hGi (Cells.squareCoord_mem_closedBall (hm z hz))
        (Cells.squareCoord_mem_closedBall (hm z' hz')) e)
      simp only [Complex.ext_iff] at this
      exact Prod.ext this.1.symm this.2.symm
    · rw [← hGb]
      refine Subset.antisymm (image_subset_iff.2 fun q hq => mem_image_of_mem G
        (Cells.squareCoord_mem_ball (Cells.mem_interior_box.2 ⟨abs_lt.2 hq.1, abs_lt.2 hq.2⟩))) ?_
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨z', -, rfl⟩ := Cells.exists_squareCoord_eq (ball_subset_closedBall hz)
      rw [mem_ball_zero_iff, Cells.norm_squareCoord, ← mem_ball_zero_iff,
        ← Cells.image_boxHomeomorph_interior (ha := one_pos) (hb := one_pos)] at hz
      obtain ⟨h1, h2⟩ := Cells.mem_interior_box.1 ((Homeomorph.injective _).mem_set_image.1 hz)
      exact ⟨(z'.re, z'.im), ⟨abs_lt.1 h1, abs_lt.1 h2⟩, rfl⟩
    · have e := hside 0 (by norm_num) x hx
      rw [(Cells.squareSide_eq x).1] at e
      exact e
    · have e := hside 2 (by norm_num) (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [(Cells.squareSide_eq (-x)).2.2.1, neg_neg] at e
      exact e
  · refine ⟨G ∘ lensCoord, hGc.comp continuous_lensCoord.continuousOn fun q hq =>
      mem_closedBall_zero_iff.2 (norm_lensCoord_le hq), fun z hz hx z' hz' e => ?_, ?_,
      fun x hx => ?_, fun h => absurd h2 h⟩
    · exact eq_of_lensCoord_eq hx hz'.1 (hGi (mem_closedBall_zero_iff.2 (norm_lensCoord_le hz))
        (mem_closedBall_zero_iff.2 (norm_lensCoord_le hz')) e)
    · rw [image_comp, image_lensCoord, hGb]
    · have e := hGr 0 (by norm_num) _ (Cells.sideTime_mem_Icc hx)
      rw [Nat.cast_zero, zero_add] at e
      show G (lensCoord (x, -1)) = _
      rw [lensCoord_bottom]
      exact e

/-- The deleted open arcs on the boundary of a tile. -/
def incident (hc : IsDartCode edge circ) (o : Fin m × ZMod 4) (k : ℕ) (a b : Fin g × Circle → Y)
    (γ : ℝ → Y) (χ : Fin m → OpenPartialHomeomorph S ℂ) (T : Set Y) : Finset (Fin (k + 1)) :=
  open scoped Classical in
  Finset.univ.filter fun e : Fin (k + 1) => tile a b γ χ (corner hc o e 0) = T ∨
    tile a b γ χ (corner hc o ((e : ℕ) + 1) 2) = T

theorem mem_incident {T : Set Y} {e : Fin (k + 1)} :
    e ∈ incident hc o k a b γ χ T ↔ tile a b γ χ (corner hc o e 0) = T ∨
      tile a b γ χ (corner hc o ((e : ℕ) + 1) 2) = T := by
  simp [incident]

namespace IsResolution

variable (R : IsResolution S a b w P pt c arc hc o L k N γ t₀ t₁)
include R

/-- The corners with the region of the first square. -/
theorem mem_square_iff_region {x : Fin m × ZMod 4} :
    x ∈ square hc o k 1 ↔ cornerRegion (range a ∪ range b) c x =
      cornerRegion (range a ∪ range b) c (corner hc o k 0) :=
  ⟨fun h => R.cells.readOff.cornerRegion_of_mem_faceOf (R.faceOf_square.1.symm ▸ h),
    R.mem_square_of_region⟩

/-- Which of the sides of the deleted arcs are in the first square. -/
theorem side_mem_square {e : ℕ} (he : e ≤ k) :
    (corner hc o e 0 ∈ square hc o k 1 ↔ e = k) ∧
      (corner hc o (e + 1) 2 ∈ square hc o k 1 ↔ e = 0) := by
  have h := R.strip
  have hL := h.lt_right
  have hN := h.one_le
  have h2 := R.two_le
  constructor <;> constructor
  · intro hm
    rw [mem_square_iff] at hm
    rcases hm with q | q | q | q <;>
      obtain ⟨e1, e2⟩ := (h.corner_inj (by omega) (by omega)).1 q <;>
      first | omega | exact absurd e2 (by decide)
  · rintro rfl
    simp [square]
  · intro hm
    rw [mem_square_iff] at hm
    rcases hm with q | q | q | q <;>
      obtain ⟨e1, e2⟩ := (h.corner_inj (by omega) (by omega)).1 q <;>
      first | omega | exact absurd e2 (by decide)
  · rintro rfl
    simp [square]

/-- A side of a deleted arc is lower and has a deleted crossing on it or after it. -/
theorem side_facts {e : ℕ} (he : e ≤ k) {s : Fin m × ZMod 4}
    (hs : s = corner hc o e 0 ∨ s = corner hc o (e + 1) 2) :
    endColour s = false ∧
      (s.1 ∉ outsideArc hc o k ∨ (faceNext edge s).1 ∉ outsideArc hc o k) := by
  have h2 := R.two_le
  have hout : ∀ i j, 1 ≤ i → i ≤ k → (corner hc o i j).1 ∉ outsideArc hc o k := fun i j h1 h2 =>
    Gadget.corner_notMem_outsideArc h1 h2 j
  rcases hs with rfl | rfl <;> refine ⟨by rw [endColour_corner hc o R.strip.colour]; rfl, ?_⟩
  · rcases Nat.eq_zero_or_pos e with rfl | h
    · exact Or.inr (by rw [faceNext_corner_zero]; exact hout _ _ le_rfl (by omega))
    · exact Or.inl (hout _ _ h he)
  · rcases he.eq_or_lt with rfl | h
    · exact Or.inr (by rw [faceNext_corner_two]; exact hout _ _ (by omega) le_rfl)
    · exact Or.inl (hout _ _ (by omega) h)

variable (hd : IsDeletable hc (outsideArc hc o k) P) (hD : IsFlat edge (outsideArc hc o k) P D)

section Flat

include hd hD

omit R in
/-- A corner where a flat function is not zero is off the basepoint. -/
theorem notMem_base {x : Fin m × ZMod 4} (h0 : D x ≠ 0) : x ∉ P :=
  fun hm => h0 (hD.apply_of_mem hd hm)

/-- Outside the first square a flat function is constant on faces. -/
theorem flat_of_mem_faceOf {x y : Fin m × ZMod 4} (hx : x ∉ square hc o k 1)
    (hy : y ∈ faceOf edge x) : D y = D x := by
  obtain ⟨n, rfl⟩ := (mem_faceOf_iff hc.edge_edge).1 hy
  clear hy
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    have hm : (faceNext edge)^[n] x ∈ faceOf edge x := (mem_faceOf_iff hc.edge_edge).2 ⟨n, rfl⟩
    have hsq : (faceNext edge)^[n] x ∉ square hc o k 1 := fun h => hx ((R.mem_square_iff_region).2
      ((R.cells.readOff.cornerRegion_of_mem_faceOf hm).symm.trans (R.mem_square_iff_region.1 h)))
    rw [R.strip.flat_faceNext hd hD (fun e => hsq (by simp [square, e]))
      (fun e => hsq (by simp [square, e])), ih]

/-- A flat function agrees on the two sides of a deleted arc. -/
theorem flat_side {e : ℕ} (he : e ≤ k) :
    D (corner hc o (e + 1) 2) = D (corner hc o e 0) := by
  obtain ⟨⟨f1, -, f3⟩, g1, -, g3⟩ := R.strip.flat_corners hD
  rcases Nat.eq_zero_or_pos e with rfl | h0
  · rw [Nat.zero_add, g1, g3]
  rcases he.eq_or_lt with rfl | hlt
  · rw [f3, f1]
  have h := R.strip
  have hL := h.lt_right
  have hN := h.one_le
  have e1 := hD.flat (corner hc o e 3) (by rw [endColour_corner hc o h.colour]; rfl)
    (Gadget.corner_notMem_outsideArc h0 he 3)
  rw [rotate_corner, show (3 : ZMod 4) + 1 = 0 from rfl] at e1
  have e2 := h.flat_faceNext hd hD (d := corner hc o (e + 1) 2)
    (fun q => by have := ((h.corner_inj (by omega) (by omega)).1 q).1; omega)
    (fun q => absurd ((h.corner_inj (by omega) (by omega)).1 q).2 (by decide))
  rw [faceNext_corner_two] at e2
  rw [← e2, e1]

end Flat

variable (hχ : IsSmallCharts a b (outsideArc hc o k) (resolvedLower hc o a arc k γ t₀ t₁)
    (γ '' Icc 0 1) c χ)
include hχ

/-- A tile lies in its old region. -/
theorem tile_subset_region (x : Fin m × ZMod 4) :
    tile a b γ χ x ⊆ cornerRegion (range a ∪ range b) c x := by
  have hm := hχ.cornerSet_subset x (cornerDir_mem_cornerSet χ x)
  rw [← R.cells.readOff.region_eq_of_mem hm]
  exact connectedComponentIn_mono _ (sdiff_subset_sdiff_right subset_union_left)

/-- A point of a tile. -/
theorem tile_nonempty (x : Fin m × ZMod 4) : (tile a b γ χ x).Nonempty :=
  ⟨_, mem_connectedComponentIn (R.cornerSet_subset_cut hχ x (cornerDir_mem_cornerSet χ x))⟩

/-- Corners with one tile have one old region. -/
theorem region_eq_of_tile_eq {x y : Fin m × ZMod 4} (e : tile a b γ χ x = tile a b γ χ y) :
    cornerRegion (range a ∪ range b) c x = cornerRegion (range a ∪ range b) c y := by
  obtain ⟨z, hz⟩ := R.tile_nonempty hχ x
  exact (connectedComponentIn_eq (R.tile_subset_region hχ x hz)).trans
    (connectedComponentIn_eq (R.tile_subset_region hχ y (e ▸ hz))).symm

variable [T2Space Y]

/-- The corners of the first square are in two tiles, each with one deleted side. -/
theorem square_tile_cases {x : Fin m × ZMod 4} (hx : x ∈ square hc o k 1) :
    ((x = corner hc o 1 2 ∨ x = corner hc o (k + 1) 1) ∧
        tile a b γ χ x = tile a b γ χ (corner hc o 1 2) ∧
        incident hc o k a b γ χ (tile a b γ χ x) = {0}) ∨
      ((x = corner hc o 0 3 ∨ x = corner hc o k 0) ∧
        tile a b γ χ x = tile a b γ χ (corner hc o k 0) ∧
        incident hc o k a b γ χ (tile a b γ χ x) = {Fin.last k}) := by
  classical
  obtain ⟨Q, α, β, H, -, -, e12, ek1, e03, ek0⟩ := R.exists_halves hχ
  have h2 := R.two_le
  have hne : rightHalf Q ≠ leftHalf Q := fun e => by
    obtain ⟨z, hz⟩ := R.tile_nonempty hχ (corner hc o 1 2)
    rw [e12] at hz
    exact disjoint_left.1 H.disjoint_leftHalf (e ▸ hz)
      (image_mono (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) hz)
  have hinc : ∀ x ∈ square hc o k 1, ∀ e : Fin (k + 1),
      e ∈ incident hc o k a b γ χ (tile a b γ χ x) →
      ((e : ℕ) = k ∧ tile a b γ χ x = leftHalf Q) ∨
        ((e : ℕ) = 0 ∧ tile a b γ χ x = rightHalf Q) := by
    intro x hx e he
    have hek := Nat.lt_succ_iff.1 e.2
    rcases mem_incident.1 he with q | q
    · have hm := R.mem_square_iff_region.2
        ((R.region_eq_of_tile_eq hχ q).trans (R.mem_square_iff_region.1 hx))
      have := (R.side_mem_square hek).1.1 hm
      exact Or.inl ⟨this, by rw [← q, this, ek0]⟩
    · have hm := R.mem_square_iff_region.2
        ((R.region_eq_of_tile_eq hχ q).trans (R.mem_square_iff_region.1 hx))
      have := (R.side_mem_square hek).2.1 hm
      exact Or.inr ⟨this, by rw [← q, this, Nat.zero_add, e12]⟩
  rw [mem_square_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · refine Or.inl ⟨Or.inl rfl, rfl, ?_⟩
    ext e
    rw [Finset.mem_singleton]
    refine ⟨fun he => ?_, fun he => mem_incident.2 (Or.inr (by rw [he]; rfl))⟩
    rcases hinc _ (by simp [square]) e he with ⟨-, q⟩ | ⟨q, -⟩
    · exact absurd (e12.symm.trans q) hne
    · exact Fin.ext q
  · refine Or.inr ⟨Or.inl rfl, e03.trans ek0.symm, ?_⟩
    ext e
    rw [Finset.mem_singleton]
    refine ⟨fun he => ?_, fun he => mem_incident.2 (Or.inl (by rw [he]; exact ek0.trans e03.symm))⟩
    rcases hinc _ (by simp [square]) e he with ⟨q, -⟩ | ⟨-, q⟩
    · exact Fin.ext q
    · exact absurd (q.symm.trans e03) hne
  · refine Or.inr ⟨Or.inr rfl, rfl, ?_⟩
    ext e
    rw [Finset.mem_singleton]
    refine ⟨fun he => ?_, fun he => mem_incident.2 (Or.inl (by rw [he]; rfl))⟩
    rcases hinc _ (by simp [square]) e he with ⟨q, -⟩ | ⟨-, q⟩
    · exact Fin.ext q
    · exact absurd (q.symm.trans ek0) hne
  · refine Or.inl ⟨Or.inr rfl, ek1.trans e12.symm, ?_⟩
    ext e
    rw [Finset.mem_singleton]
    refine ⟨fun he => ?_, fun he => mem_incident.2 (Or.inr (by rw [he]; exact e12.trans ek1.symm))⟩
    rcases hinc _ (by simp [square]) e he with ⟨-, q⟩ | ⟨q, -⟩
    · exact absurd (ek1.symm.trans q) hne
    · exact Fin.ext q

omit [T2Space Y] in
/-- A deleted arc on a tile outside the first square is the arc of a corner of its face. -/
theorem exists_side {x : Fin m × ZMod 4} (hx : x ∉ square hc o k 1) (hxP : x ∉ P)
    {e : Fin (k + 1)} (he : e ∈ incident hc o k a b γ χ (tile a b γ χ x)) :
    ∃ s ∈ faceOf edge x, (s = corner hc o e 0 ∨ s = corner hc o ((e : ℕ) + 1) 2) ∧
      s ∉ square hc o k 1 := by
  rcases mem_incident.1 he with q | q <;>
    refine ⟨_, R.cells.face x _ hxP (R.region_eq_of_tile_eq hχ q), ?_, fun h => hx ?_⟩
  · exact Or.inl rfl
  · exact R.mem_square_iff_region.2
      ((R.region_eq_of_tile_eq hχ q).symm.trans (R.mem_square_iff_region.1 h))
  · exact Or.inr rfl
  · exact R.mem_square_iff_region.2
      ((R.region_eq_of_tile_eq hχ q).symm.trans (R.mem_square_iff_region.1 h))

omit [T2Space Y] in
/-- The deleted arcs on a tile outside the first square come from distinct corners. -/
theorem card_incident_le {x : Fin m × ZMod 4} (hx : x ∉ square hc o k 1) (hxP : x ∉ P)
    {F : Finset (Fin m × ZMod 4)}
    (hF : ∀ s ∈ faceOf edge x, endColour s = false → ∀ e : ℕ, e ≤ k →
      (s = corner hc o e 0 ∨ s = corner hc o (e + 1) 2) → s ∉ square hc o k 1 → s ∈ F) :
    (incident hc o k a b γ χ (tile a b γ χ x)).card ≤ F.card := by
  classical
  have : Nonempty (Fin m × ZMod 4) := ⟨x⟩
  choose! f hf using fun e (he : e ∈ incident hc o k a b γ χ (tile a b γ χ x)) =>
    R.exists_side hχ hx hxP he
  refine Finset.card_le_card_of_injOn f (fun e he => ?_) fun e he e' he' q => ?_
  · have hek := Nat.lt_succ_iff.1 e.2
    obtain ⟨h1, h2, h3⟩ := hf e he
    exact hF _ h1 (R.side_facts hek h2).1 _ hek h2 h3
  · have h := R.strip
    have hL := h.lt_right
    have hN := h.one_le
    have := Nat.lt_succ_iff.1 e.2
    have := Nat.lt_succ_iff.1 e'.2
    rcases (hf e he).2.1 with q1 | q1 <;> rcases (hf e' he').2.1 with q2 | q2 <;>
      rw [q1, q2] at q <;> obtain ⟨i1, i2⟩ := (h.corner_inj (by omega) (by omega)).1 q <;>
      first | exact absurd i2 (by decide) | exact Fin.ext (by omega)

section Disc

include hd hD

/-- Corners with one tile have one value. -/
theorem flat_of_tile_eq {x y : Fin m × ZMod 4} (h0 : D x ≠ 0)
    (e : tile a b γ χ x = tile a b γ χ y) : D y = D x := by
  have er := R.region_eq_of_tile_eq hχ e
  by_cases hx : x ∈ square hc o k 1
  swap
  · exact R.flat_of_mem_faceOf hd hD hx
      (R.cells.face x y (notMem_base hd hD h0) er.symm)
  obtain ⟨⟨f1, -, -⟩, g1, -, -⟩ := R.strip.flat_corners hD
  have hy := R.mem_square_iff_region.2 (er.symm.trans (R.mem_square_iff_region.1 hx))
  have hi : ({0} : Finset (Fin (k + 1))) ≠ {Fin.last k} := fun q => by
    have hv : (0 : ℕ) = k := congrArg Fin.val (Finset.singleton_injective q)
    have := R.two_le
    omega
  rcases R.square_tile_cases hχ hx with ⟨hx, -, ix⟩ | ⟨hx, -, ix⟩ <;>
    rcases R.square_tile_cases hχ hy with ⟨hy, -, iy⟩ | ⟨hy, -, iy⟩ <;>
    rw [e, iy] at ix
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [g1]
  · exact absurd ix.symm hi
  · exact absurd ix hi
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [f1]

omit [T2Space Y] in
/-- The two sides of a deleted arc are different tiles. -/
theorem side_ne {e : ℕ} (he : e ≤ k) (h0 : D (corner hc o e 0) ≠ 0) :
    tile a b γ χ (corner hc o e 0) ≠ tile a b γ χ (corner hc o (e + 1) 2) := by
  intro q
  have er := R.region_eq_of_tile_eq hχ q
  have h2 := R.two_le
  obtain ⟨hk0, h12⟩ := R.side_mem_square he
  rcases Nat.eq_zero_or_pos e with rfl | hpos
  · refine R.cornerRegion_outer.1 ?_
    rw [← corner_zero hc o 0, er]
    exact R.mem_square_iff_region.1 (h12.2 rfl)
  rcases he.eq_or_lt with rfl | hlt
  · exact R.cornerRegion_outer.2 (er ▸ rfl)
  refine R.strip.edge_notMem_faceOf hd hD (w := corner hc o e 0)
    (by rw [endColour_corner hc o R.strip.colour]; rfl)
    (Gadget.corner_notMem_outsideArc hpos he 0) h0 ?_
  have : edge (corner hc o e 0) = corner hc o (e + 1) 2 := by rw [corner_zero, edge_pos hc o]
  rw [this]
  exact R.cells.face _ _ (notMem_base hd hD h0) er.symm

/-- A tile has at most two deleted sides. -/
theorem card_incident_two {x : Fin m × ZMod 4} (h0 : D x ≠ 0) :
    (incident hc o k a b γ χ (tile a b γ χ x)).card ≤ 2 := by
  classical
  by_cases hx : x ∈ square hc o k 1
  · rcases R.square_tile_cases hχ hx with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> simp [e]
  have hxP := notMem_base hd hD h0
  refine (R.card_incident_le hχ hx hxP
    (F := if endColour x = false then {x, faceNext edge (faceNext edge x)}
      else {faceNext edge x, faceNext edge (faceNext edge (faceNext edge x))})
    fun s hs hcol e _ _ _ => ?_).trans ?_
  · rcases mem_faceOf_four hc.edge_edge (hd.nice x hxP) hs with q | q | q | q <;>
      rw [q] at hcol ⊢ <;> cases hx' : endColour x <;> simp_all [endColour_faceNext hc]
  · split_ifs <;> exact Finset.card_le_two

/-- A tile at a kept crossing has at most one deleted side. -/
theorem card_incident_one (hu : endColour u = true) (hk : u.1 ∈ outsideArc hc o k)
    (h0 : D u ≠ 0) : (incident hc o k a b γ χ (tile a b γ χ u)).card ≤ 1 := by
  classical
  by_cases hx : u ∈ square hc o k 1
  · rcases R.square_tile_cases hχ hx with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> simp [e]
  have hxP := notMem_base hd hD h0
  refine (R.card_incident_le hχ hx hxP (F := {faceNext edge u}) fun s hs hcol e he hse hsq => ?_)
  have h4 := hd.nice u hxP
  rcases mem_faceOf_four hc.edge_edge h4 hs with rfl | rfl | rfl | rfl
  · rw [hu] at hcol
    exact absurd hcol (by decide)
  · exact Finset.mem_singleton_self _
  · rw [endColour_faceNext hc, endColour_faceNext hc, hu] at hcol
    exact absurd hcol (by decide)
  -- the side before the kept corner
  exfalso
  have h2 := R.two_le
  obtain ⟨hk0, h12⟩ := R.side_mem_square he
  rcases hse with q | q <;> rw [q] at h4 hsq
  · rw [faceNext_corner_zero] at h4
    rcases he.eq_or_lt with rfl | hlt
    · exact hsq (hk0.2 rfl)
    · exact Gadget.corner_notMem_outsideArc (by omega) hlt 1 (h4 ▸ hk)
  · rw [faceNext_corner_two] at h4
    rcases Nat.eq_zero_or_pos e with rfl | hpos
    · exact hsq (h12.2 rfl)
    · exact Gadget.corner_notMem_outsideArc hpos he 3 (h4 ▸ hk)

end Disc

omit [T2Space Y] hχ in
/-- A deleted open arc is an open piece of the arc of either side. -/
theorem exists_side_image {e : Fin (k + 1)} {s : Fin m × ZMod 4}
    (hs : s = corner hc o e 0 ∨ s = corner hc o ((e : ℕ) + 1) 2) :
    ∃ lo hi, 0 ≤ lo ∧ lo < hi ∧ hi ≤ 1 ∧ cutArc hc o arc k t₀ t₁ e = arc s '' Ioo lo hi := by
  obtain ⟨hlt, h0, h1⟩ := R.cutTimes e
  rcases hs with rfl | rfl
  · exact ⟨_, _, h0, hlt, h1, by rw [corner_zero]; rfl⟩
  refine ⟨_, _, sub_nonneg.2 h1, sub_lt_sub_left hlt 1, sub_le_self 1 h0, ?_⟩
  rw [show corner hc o ((e : ℕ) + 1) 2 = edge (pos hc o e) from (edge_pos hc o e).symm]
  refine (image_congr (g := fun t => arc (pos hc o e) (1 - t)) fun t ht =>
    R.cells.arc_edge _ t ⟨by linarith [ht.1], by linarith [ht.2]⟩).trans ?_ |>.symm
  rw [← image_image (arc (pos hc o e)), image_const_sub_Ioo, sub_sub_cancel, sub_sub_cancel]
  rfl

/-- The halves of the first square are caps. -/
theorem isCap_square {x : Fin m × ZMod 4} (hx : x ∈ square hc o k 1) {e : Fin (k + 1)}
    (he : incident hc o k a b γ χ (tile a b γ χ x) = {e}) :
    Surface.IsCap (tile a b γ χ x) (cutArc hc o arc k t₀ t₁ e) := by
  obtain ⟨Q, α, β, H, hα, hβ, e12, -, -, ek0⟩ := R.exists_halves hχ
  have h2 := R.two_le
  have hcap : ∀ {u u' : Fin m × ZMod 4} {Q : ℝ × ℝ → Y} {α β : ℝ → ℝ},
      IsSquareMap a b pt c arc hc o k γ t₀ t₁ u u' Q α β → ∀ {p q : ℝ}, p = α 0 → q = α 1 →
      Surface.IsCap (rightHalf Q) (arc u '' Ioo p q) := by
    intro u u' Q α β H p q hp hq
    let Q' : ℝ × ℝ → Y := fun z => Q ((z.1 + 1) / 2, z.2)
    have hm : ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        ((z.1 + 1) / 2, z.2) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun z hz =>
      ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
    have hc' : ContinuousOn Q' (Icc (-1) 1 ×ˢ Icc (-1) 1) :=
      H.continuousOn.comp (f := fun z : ℝ × ℝ => ((z.1 + 1) / 2, z.2)) (by fun_prop) hm
    have h := Surface.isCap_image hc' le_rfl (by norm_num : (-1 : ℝ) < 1) le_rfl
      fun z hz z' hz' e => by
        have := H.injOn (hm z ⟨Ioo_subset_Icc_self hz.2.1, by linarith [hz.1.1],
          by linarith [hz.1.2]⟩) (hm z' hz') e
        simp only [Prod.mk.injEq] at this
        exact Prod.ext (by linarith) this.2.symm
    have hI : (fun x : ℝ => (x + 1) / 2) '' Ioo (-1) 1 = Ioo 0 1 := by
      refine Subset.antisymm ?_ fun x hx =>
        ⟨2 * x - 1, ⟨by linarith [hx.1], by linarith [hx.2]⟩, by simp⟩
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hopen : Q' '' Ioo (-1) 1 ×ˢ Ioo (-1) 1 = rightHalf Q := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨((z.1 + 1) / 2, z.2), ⟨hI ▸ mem_image_of_mem _ hz.1, hz.2⟩, rfl⟩
      · rintro _ ⟨z, ⟨hz1, hz2⟩, rfl⟩
        rw [← hI] at hz1
        obtain ⟨x, hx, ex⟩ := hz1
        exact ⟨(x, z.2), ⟨hx, hz2⟩, congrArg Q (Prod.ext ex rfl)⟩
    have hside : Q' '' Ioo (-1) 1 ×ˢ {-1} = arc u '' Ioo p q := by
      have hsub : Ioo (0 : ℝ) 1 ⊆ Icc (-1) 1 :=
        Ioo_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num))
      have himg : α '' Ioo 0 1 = Ioo p q := by
        refine Subset.antisymm ?_ (hp ▸ hq ▸ intermediate_value_Ioo zero_le_one
          (H.bottomTime.1.mono (Icc_subset_Icc_left (by norm_num))))
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨hp ▸ H.bottomTime.2.1 (by simp) (hsub hx) hx.1,
          hq ▸ H.bottomTime.2.1 (hsub hx) (by simp) hx.2⟩
      rw [prod_singleton, image_image, ← himg, image_image]
      show (fun x => Q ((x + 1) / 2, -1)) '' _ = _
      rw [← image_image (fun x => Q (x, -1)) (fun x : ℝ => (x + 1) / 2), hI]
      exact image_congr fun x hx => H.bottom x (hsub hx)
    rwa [hopen, hside] at h
  rcases R.square_tile_cases hχ hx with ⟨-, ex, ie⟩ | ⟨-, ex, ie⟩ <;>
    obtain rfl := Finset.singleton_injective (he.symm.trans ie) <;> rw [ex]
  · rw [e12]
    have := hcap H (p := t₀) (q := 1) hα.symm H.bottomTime.2.2.2.symm
    simpa [cutArc, show (0 : ℕ) ≠ k by omega] using this
  · rw [ek0, ← rightHalf_neg]
    have h := hcap (H.neg R) (p := 1 - t₁) (q := 1) (by simp [hβ]) (by simp [H.topTime.2.2.1])
    have e : arc (corner hc o (k + 1) 2) '' Ioo (1 - t₁) 1 =
        cutArc hc o arc k t₀ t₁ (Fin.last k) := by
      rw [← edge_pos hc o k, image_congr (g := fun t => arc (pos hc o k) (1 - t)) fun t ht =>
        R.cells.arc_edge _ t ⟨by linarith [ht.1, R.mem₁.2], ht.2.le⟩,
        ← image_image (arc (pos hc o k)), image_const_sub_Ioo, sub_self, sub_sub_cancel]
      simp [cutArc, show k ≠ 0 by omega]
    rwa [e] at h

section Disc

include hd hD

omit [T2Space Y] in
/-- A tile with deleted sides outside the first square is a square between two of its sides. -/
theorem exists_tileChart {x : Fin m × ZMod 4} (h0 : D x ≠ 0) (hx : x ∉ square hc o k 1)
    {e : Fin (k + 1)} (he : e ∈ incident hc o k a b γ χ (tile a b γ χ x)) :
    ∃ (Q : ℝ × ℝ → Y) (A B : ℝ), ContinuousOn Q (Icc (-1) 1 ×ˢ Icc (-1) 1) ∧
      (∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, z.1 ∈ Ioo (-1 : ℝ) 1 →
        ∀ z' ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1, Q z = Q z' → z' = z) ∧
      Q '' Ioo (-1) 1 ×ˢ Ioo (-1) 1 = tile a b γ χ x ∧ -1 ≤ A ∧ A < B ∧ B ≤ 1 ∧
      Q '' Ioo A B ×ˢ {-1} = cutArc hc o arc k t₀ t₁ e ∧
      ∀ e' ∈ incident hc o k a b γ χ (tile a b γ χ x), e' ≠ e → ∃ A' B', -1 ≤ A' ∧ A' < B' ∧
        B' ≤ 1 ∧ Q '' Ioo A' B' ×ˢ {1} = cutArc hc o arc k t₀ t₁ e' := by
  classical
  have hxP := notMem_base hd hD h0
  have hR := R.cells.readOff
  obtain ⟨s, hs, hse, hsq⟩ := R.exists_side hχ hx hxP he
  have hek := Nat.lt_succ_iff.1 e.2
  obtain ⟨hcol, hdel⟩ := R.side_facts hek hse
  have hsD : D s = D x := R.flat_of_mem_faceOf hd hD hx hs
  have hsP : s ∉ P := notMem_base hd hD (hsD ▸ h0)
  have hface : faceOf edge s = faceOf edge x := CodeDarts.faceOf_eq_of_mem hc.edge_edge hs
  have hinj : InjOn Prod.fst (faceOf edge s : Set (Fin m × ZMod 4)) := by
    rcases hdel with hdel | hdel
    · exact R.strip.injOn_fst_faceOf hd hD hdel (hsD ▸ h0)
    · have hn : faceNext edge s ∈ faceOf edge s := (mem_faceOf_iff hc.edge_edge).2 ⟨1, rfl⟩
      rw [← CodeDarts.faceOf_eq_of_mem hc.edge_edge hn]
      exact R.strip.injOn_fst_faceOf hd hD hdel
        ((R.flat_of_mem_faceOf hd hD hx (hface ▸ hn)).symm ▸ h0)
  have h4 : IsPeriodicPt (faceNext edge) 4 s := hd.nice s hsP
  obtain ⟨Q, hQc, hQi, hQo, hQb, hQt⟩ := R.cells.exists_sideChart hc hsP hinj h4
  have hopen : Q '' Ioo (-1) 1 ×ˢ Ioo (-1) 1 = tile a b γ χ x := by
    rw [hQo, hR.cornerRegion_of_mem_faceOf hs,
      R.tile_eq_region hχ fun q => hx (R.mem_square_iff_region.2 q)]
  have himg : ∀ {d : Fin m × ZMod 4} {v : ℝ} {A B lo hi : ℝ} (φ : ℝ → ℝ),
      Ioo A B ⊆ Icc (-1) 1 → (∀ y ∈ Icc (-1 : ℝ) 1, Q (y, v) = arc d (φ y)) →
      φ '' Ioo A B = Ioo lo hi → Q '' Ioo A B ×ˢ {v} = arc d '' Ioo lo hi := by
    intro d v A B lo hi φ hsub hQ hφ
    rw [prod_singleton, image_image, ← hφ, image_image]
    exact image_congr fun y hy => hQ y (hsub hy)
  obtain ⟨lo, hi, hlo, hlt, hhi, ecut⟩ := R.exists_side_image hse
  obtain ⟨A, B, hA, hAB, hB, hAB'⟩ := exists_image_sideTime hlo hlt hhi
  refine ⟨Q, A, B, hQc, hQi, hopen, hA, hAB, hB, ?_, fun e' he' hne => ?_⟩
  · rw [ecut]
    exact himg sideTime (Ioo_subset_Icc_self.trans (Icc_subset_Icc hA hB)) hQb hAB'
  obtain ⟨s', hs', hse', hsq'⟩ := R.exists_side hχ hx hxP he'
  have hek' := Nat.lt_succ_iff.1 e'.2
  have hcol' := (R.side_facts hek' hse').1
  have hss : s' ≠ s := fun q => hne (Fin.ext (by
    have h := R.strip
    have hL := h.lt_right
    have hN := h.one_le
    subst q
    rcases hse with q1 | q1 <;> rcases hse' with q2 | q2 <;> rw [q1] at q2 <;>
      obtain ⟨i1, i2⟩ := (h.corner_inj (by omega) (by omega)).1 q2 <;>
      first | exact absurd i2 (by decide) | omega))
  have hs2 : s' = faceNext edge (faceNext edge s) := by
    rcases mem_faceOf_four hc.edge_edge h4 (hface ▸ hs') with q | q | q | q
    · exact absurd q hss
    · rw [q, endColour_faceNext hc, hcol] at hcol'
      exact absurd hcol' (by decide)
    · exact q
    · rw [q, endColour_faceNext hc, endColour_faceNext hc, endColour_faceNext hc, hcol] at hcol'
      exact absurd hcol' (by decide)
  obtain ⟨lo', hi', hlo', hlt', hhi', ecut'⟩ := R.exists_side_image hse'
  obtain ⟨A', B', hA', hAB₁, hB', hAB₂⟩ := exists_image_sideTime hlo' hlt' hhi'
  refine ⟨-B', -A', by linarith, by linarith, by linarith, ?_⟩
  rw [ecut', hs2]
  refine himg (fun y => sideTime (-y))
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc (by linarith) (by linarith)))
    (hQt (hs2 ▸ hss)) ?_
  rw [← image_image sideTime, image_neg_Ioo, neg_neg, neg_neg, hAB₂]

/-- **A region off the basepoint is an open disc.** -/
theorem exists_disc_newRegion (hu : endColour u = true) (hk : u.1 ∈ outsideArc hc o k)
    (h0 : D u ≠ 0) :
    w ∉ cornerRegion (newCircles hc o a b arc k γ t₀ t₁) χ u ∧
      Nonempty (cornerRegion (newCircles hc o a b arc k γ t₀ t₁) χ u ≃ₜ ball (0 : ℂ) 1) := by
  classical
  let X : Finset (Set Y) := (Finset.univ.filter fun x => D x ≠ 0).image (tile a b γ χ)
  have hX : ∀ T : {T // T ∈ X}, ∃ x, D x ≠ 0 ∧ tile a b γ χ x = T.1 := fun T => by
    obtain ⟨x, hx, e⟩ := Finset.mem_image.1 T.2
    exact ⟨x, (Finset.mem_filter.1 hx).2, e⟩
  have hmem : ∀ x, D x ≠ 0 → tile a b γ χ x ∈ X := fun x hx =>
    Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩, rfl⟩
  set A := cutArc hc o arc k t₀ t₁
  let inc : {T // T ∈ X} → Finset (Fin (k + 1)) := fun T => incident hc o k a b γ χ T.1
  have hoff : ∀ T : {T // T ∈ X}, T.1 ⊆ S \ cutCircles a b γ := fun T => by
    obtain ⟨x, -, e⟩ := hX T
    exact e ▸ cornerRegion_subset χ x
  have hcomp : ∀ (T : {T // T ∈ X}), ∀ y ∈ T.1, region S (cutCircles a b γ) y = T.1 :=
    fun T y hy => by
    obtain ⟨x, -, e⟩ := hX T
    rw [← e] at hy ⊢
    exact (connectedComponentIn_eq hy).symm
  have hclT : ∀ (T : {T // T ∈ X}) y, y ∈ S \ cutCircles a b γ → y ∈ closure T.1 → y ∈ T.1 := by
    intro T y hy hcl
    obtain ⟨x, -, e⟩ := hX T
    rw [← e] at hcl ⊢
    exact R.mem_region_cut_of_mem_closure hy hcl
  have hside : ∀ (T : {T // T ∈ X}) (e : Fin (k + 1)), ∀ y ∈ A e, y ∈ closure T.1 → e ∈ inc T := by
    intro T e y hy hcl
    obtain ⟨x, -, ex⟩ := hX T
    rw [← ex] at hcl
    refine mem_incident.2 ?_
    rcases R.tile_eq_of_mem_closure hχ hy hcl with q | q
    exacts [Or.inl (q.symm.trans ex), Or.inr (q.symm.trans ex)]
  have hsides : ∀ (T : {T // T ∈ X}) (e : Fin (k + 1)), e ∈ inc T →
      D (corner hc o e 0) ≠ 0 ∧ D (corner hc o ((e : ℕ) + 1) 2) ≠ 0 := by
    intro T e he
    obtain ⟨x, hx, ex⟩ := hX T
    rw [R.flat_side hd hD (Nat.lt_succ_iff.1 e.2), and_self]
    rcases mem_incident.1 he with q | q
    · rw [R.flat_of_tile_eq hd hD hχ hx (ex.trans q.symm)]
      exact hx
    · rw [← R.flat_side hd hD (Nat.lt_succ_iff.1 e.2),
        R.flat_of_tile_eq hd hD hχ hx (ex.trans q.symm)]
      exact hx
  obtain ⟨C, huC, hclosed, ⟨f⟩⟩ := Surface.exists_disc_of_tiles
    (R := fun T : {T // T ∈ X} => T.1) (A := A) (inc := inc)
    (fun T T' hne => disjoint_left.2 fun y hy hy' => hne (Subtype.ext ((hcomp T y
      (hclT T y (hoff T' hy') hy)).symm.trans (hcomp T' y hy'))))
    (fun T e he => disjoint_left.2 fun y hy hy' => he (hside T e y hy' hy))
    (fun e T => disjoint_left.2 fun y hy hy' => by
      obtain ⟨t, ht, rfl⟩ := R.closure_cutArc e hy
      have := R.cells.arc_mem (pos hc o e) t ht
      rw [(colour_pos hc o e).trans R.strip.colour] at this
      exact (hoff T hy').2 (Or.inl (Or.inl this)))
    (fun e e' he => R.disjoint_cutArc he)
    (fun T e he => by
      obtain ⟨h0', h1'⟩ := hsides T e he
      have hne := R.side_ne hd hD hχ (Nat.lt_succ_iff.1 e.2) h0'
      let T₀ : {T // T ∈ X} := ⟨_, hmem _ h0'⟩
      let T₁ : {T // T ∈ X} := ⟨_, hmem _ h1'⟩
      rcases mem_incident.1 he with q | q
      · refine ⟨T₁, fun q' => hne (q.trans (congrArg Subtype.val q').symm), fun l => ?_⟩
        rw [mem_incident, Subtype.ext_iff, Subtype.ext_iff, ← q]
        exact or_congr eq_comm eq_comm
      · refine ⟨T₀, fun q' => hne ((congrArg Subtype.val q').trans q.symm), fun l => ?_⟩
        rw [mem_incident, Subtype.ext_iff, Subtype.ext_iff, ← q, or_comm]
        exact or_congr eq_comm eq_comm)
    (fun T => by
      obtain ⟨x, hx, ex⟩ := hX T
      show (incident hc o k a b γ χ T.1).card ≤ 2
      rw [← ex]
      exact R.card_incident_two hd hD hχ hx)
    (fun T hT => by
      obtain ⟨x, hx, ex⟩ := hX T
      have hsq : x ∉ square hc o k 1 := fun h => by
        rcases R.square_tile_cases hχ h with ⟨-, -, q⟩ | ⟨-, -, q⟩ <;> rw [ex] at q <;>
          exact Finset.singleton_ne_empty _ (q.symm.trans hT)
      obtain ⟨y, hy, hball⟩ := R.cells.readOff.disc x (notMem_base hd hD hx)
      rw [R.cells.readOff.cornerSet_subset_iff] at hy
      rw [← hy] at hball
      show Nonempty (T.1 ≃ₜ _)
      rwa [← ex, R.tile_eq_region hχ fun q => hsq (R.mem_square_iff_region.2 q)])
    (fun T e hT => by
      obtain ⟨x, hx, ex⟩ := hX T
      show Surface.IsCap T.1 (cutArc hc o arc k t₀ t₁ e)
      have hT' : incident hc o k a b γ χ (tile a b γ χ x) = {e} := by rw [ex]; exact hT
      rw [← ex]
      by_cases hsq : x ∈ square hc o k 1
      · exact R.isCap_square hχ hsq hT'
      obtain ⟨Q, A', B', hQ, hfib, hopen, h1, h2, h3, hbot, -⟩ :=
        R.exists_tileChart hd hD hχ hx hsq (hT'.symm ▸ Finset.mem_singleton_self e)
      rw [← hopen, ← hbot]
      exact Surface.isCap_image hQ h1 h2 h3 fun z hz z' hz' q =>
        hfib z ⟨Ioo_subset_Icc_self hz.2.1, by linarith [hz.1.1], by linarith [hz.1.2]⟩
          hz.2.1 z' hz' q)
    (fun T e e' hne hT => by
      obtain ⟨x, hx, ex⟩ := hX T
      show Surface.IsBand T.1 (cutArc hc o arc k t₀ t₁ e) (cutArc hc o arc k t₀ t₁ e')
      have hT' : incident hc o k a b γ χ (tile a b γ χ x) = {e, e'} := by rw [ex]; exact hT
      rw [← ex]
      have hsq : x ∉ square hc o k 1 := fun h => by
        rcases R.square_tile_cases hχ h with ⟨-, -, q⟩ | ⟨-, -, q⟩ <;> rw [hT'] at q <;>
          simpa [Finset.card_pair hne] using congrArg Finset.card q
      obtain ⟨Q, A', B', hQ, hfib, hopen, h1, h2, h3, hbot, htop⟩ :=
        R.exists_tileChart hd hD hχ hx hsq (e := e) (by rw [hT']; simp)
      obtain ⟨A'', B'', h4, h5, h6, htop⟩ := htop e' (by rw [hT']; simp) hne.symm
      rw [← hopen, ← hbot, ← htop]
      exact Surface.isBand_image hQ h1 h2 h3 h4 h5 h6 fun z hz z' hz' q =>
        hfib z ⟨Ioo_subset_Icc_self hz.2.1, by linarith [hz.1.1], by linarith [hz.1.2]⟩
          hz.2.1 z' hz' q)
    (i₀ := ⟨_, hmem u h0⟩) (R.card_incident_one hd hD hχ hu hk h0)
  set U := Surface.tileUnion (fun T : {T // T ∈ X} => T.1) A inc C
  have hUmem : ∀ y, y ∈ U ↔ ∃ T ∈ C, y ∈ T.1 ∨ ∃ e ∈ inc T, y ∈ A e := fun y => by
    simp [U, Surface.tileUnion]
  have hUF : U ⊆ S \ newCircles hc o a b arc k γ t₀ t₁ := fun y hy => by
    obtain ⟨T, -, hy | ⟨e, -, hy⟩⟩ := (hUmem y).1 hy
    · exact ⟨(hoff T hy).1, fun q => (hoff T hy).2 (newCircles_subset q)⟩
    · exact R.cutArc_subset e hy
  have hopen : ∀ z ∈ U, U ∈ 𝓝[S \ newCircles hc o a b arc k γ t₀ t₁] z := by
    intro z hz
    obtain ⟨T, hT, hz' | ⟨e, he, hz'⟩⟩ := (hUmem z).1 hz
    · have hn := R.region_cut_mem_nhds (hoff T hz')
      rw [hcomp T z hz'] at hn
      exact mem_of_superset (nhdsWithin_mono _ sdiff_subset hn) fun y hy =>
        (hUmem y).2 ⟨T, hT, Or.inl hy⟩
    filter_upwards [nhdsWithin_mono _ sdiff_subset (R.eventually_side hχ hz'),
      self_mem_nhdsWithin] with y hy hyF
    rcases hy hyF with q | q | q
    · exact (hUmem y).2 ⟨T, hT, Or.inr ⟨e, he, q⟩⟩
    · exact (hUmem y).2 ⟨⟨_, hmem _ (hsides T e he).1⟩,
        hclosed T hT e he _ (mem_incident.2 (Or.inl rfl)), Or.inl q⟩
    · exact (hUmem y).2 ⟨⟨_, hmem _ (hsides T e he).2⟩,
        hclosed T hT e he _ (mem_incident.2 (Or.inr rfl)), Or.inl q⟩
  have hcl : closure U ∩ (S \ newCircles hc o a b arc k γ t₀ t₁) ⊆ U := by
    rintro z ⟨hz, hzF⟩
    have hz' := Surface.closure_tileUnion_subset C hz
    simp only [mem_iUnion, mem_union, exists_prop] at hz'
    obtain ⟨T, hT, q | ⟨e, he, q⟩⟩ := hz'
    · refine (hUmem z).2 ⟨T, hT, ?_⟩
      rcases R.cut_cases hzF with hK | ⟨e, he⟩
      · exact Or.inl (hclT T z hK q)
      · exact Or.inr ⟨e, hside T e z he q, he⟩
    · exact (hUmem z).2 ⟨T, hT, Or.inr ⟨e, he, R.closure_cutArc_inter e ⟨q, hzF⟩⟩⟩
  have hpt : (((χ u.1).symm (cornerDir u.2) : S) : Y) ∈ U :=
    (hUmem _).2 ⟨_, huC, Or.inl
      (R.cornerSet_subset_tile hχ u (cornerDir_mem_cornerSet χ u))⟩
  have : PreconnectedSpace (ball (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (convex_ball (0 : ℂ) 1).isPreconnected
  have hpre : IsPreconnected U := by
    have h := isPreconnected_range (continuous_subtype_val.comp f.symm.continuous)
    rwa [f.symm.surjective.range_comp, Subtype.range_coe] at h
  have hreg : cornerRegion (newCircles hc o a b arc k γ t₀ t₁) χ u = U :=
    connectedComponentIn_eq_of_isClopen hpre hUF hpt hopen hcl
  refine ⟨fun hw => ?_, hreg ▸ ⟨f⟩⟩
  rw [hreg, hUmem] at hw
  obtain ⟨T, -, hw | ⟨e, -, hw⟩⟩ := hw
  · obtain ⟨x, hx, ex⟩ := hX T
    refine notMem_base hd hD hx ((R.cells.readOff.mem_base_iff x).2 ?_)
    exact connectedComponentIn_eq (R.tile_subset_region hχ x (ex.symm ▸ hw))
  · exact R.base_mem_cut.2 (Or.inl (Or.inl (R.cutArc_subset_lower e hw)))

end Disc

/-- **A region with no side on the first arc is unchanged.** -/
theorem cornerRegion_unchanged {x : Fin m × ZMod 4} (hxP : x ∉ P)
    (hno : ∀ d ∈ faceOf edge x, ¬ IsFirstArc hc o k d) :
    cornerRegion (newCircles hc o a b arc k γ t₀ t₁) χ x =
      cornerRegion (range a ∪ range b) c x := by
  have hsq : x ∉ square hc o k 1 := fun h => hno (corner hc o 1 2) (by
    rw [← R.faceOf_square.1] at h
    rw [CodeDarts.faceOf_eq_of_mem hc.edge_edge h, R.faceOf_square.1]
    simp [square]) ⟨0, Nat.zero_le k, Or.inr rfl⟩
  have hne : cornerRegion (range a ∪ range b) c x ≠
      cornerRegion (range a ∪ range b) c (corner hc o k 0) :=
    fun q => hsq (R.mem_square_iff_region.2 q)
  rw [← R.tile_eq_region hχ hne]
  refine connectedComponentIn_eq_of_isClopen isPreconnected_connectedComponentIn
    ((cornerRegion_subset χ x).trans (sdiff_subset_sdiff_right newCircles_subset))
    (R.cornerSet_subset_tile hχ x (cornerDir_mem_cornerSet χ x)) (fun z hz => ?_) ?_
  · have hn := R.region_cut_mem_nhds (cornerRegion_subset χ x hz)
    rw [region, ← connectedComponentIn_eq hz] at hn
    exact nhdsWithin_mono _ sdiff_subset hn
  · rintro z ⟨hz, hzF⟩
    rcases R.cut_cases hzF with hK | ⟨e, he⟩
    · exact R.mem_region_cut_of_mem_closure hK hz
    · exfalso
      obtain ⟨s, hs, hse, -⟩ := R.exists_side hχ hsq hxP (e := e) (mem_incident.2
        ((R.tile_eq_of_mem_closure hχ he hz).imp Eq.symm Eq.symm))
      exact hno s hs ⟨e, Nat.lt_succ_iff.1 e.2, hse⟩

end IsResolution

end FloerAnalysis.BDC
