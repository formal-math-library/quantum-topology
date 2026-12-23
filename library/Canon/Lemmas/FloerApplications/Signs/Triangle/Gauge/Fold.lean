/-
A representative on the triangle is, near each point, a representative on the strip.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Corner
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Reparam
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.GaugeExists

/-!
# Folds of a triangle

Precompose a representative on the triangle with a smooth map of the strip into the triangle that
is the identity on a window and follows, at both ends, one end of the triangle, the second time
backwards.  The result lies over a class of disks from that corner to itself, so what is known of
representatives on the strip holds on the window.  The windows cover the triangle, and a window
in the coordinates of the middle corner covers that end.

## Main definitions

* `FarFloer.Signs.foldTime`, `FarFloer.Signs.leftFold`, `FarFloer.Signs.rightFold`,
  `FarFloer.Signs.cornerFold`: the maps.

## Main results

* `FarFloer.Signs.exists_isOver_leftFold`, `FarFloer.Signs.exists_isOver_rightFold`,
  `FarFloer.Signs.exists_isOver_cornerFold`: the folded representatives.
* `FarFloer.Signs.exists_window`: the windows.
* `FarFloer.Signs.contDiffWithinAt_triangleFrameInChart`: the frame in a chart is smooth.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis.Orientation
open FloerAnalysis.Transverse (endMap endMap_apply)
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerRep IsOverTriangle)

noncomputable section

namespace FarFloer.Signs

/-! ### The maps -/

/-- The time folded below `-δ`: the time up to `-2 δ`, its negative from `2 δ` on. -/
def foldTime (δ t : ℝ) : ℝ :=
  -2 * δ + Real.smoothTransition ((-t - δ) / δ) * (t + 2 * δ) +
    Real.smoothTransition ((t - δ) / δ) * (2 * δ - t)

/-- The time folded above one: the time up to one, its negative from two on. -/
def lateFoldTime (t : ℝ) : ℝ :=
  t - Real.smoothTransition (t - 1) * (2 * t)

/-- Folded time is smooth. -/
theorem contDiff_foldTime (δ : ℝ) : ContDiff ℝ ∞ (foldTime δ) :=
  (contDiff_const.add ((Real.smoothTransition.contDiff.comp
    ((contDiff_id.neg.sub contDiff_const).div_const _)).mul (contDiff_id.add contDiff_const))).add
    ((Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
      (contDiff_const.sub contDiff_id))

variable {δ t : ℝ}

/-- Early times stay. -/
theorem foldTime_of_le (hδ : 0 < δ) (h : t ≤ -(2 * δ)) : foldTime δ t = t := by
  simp [foldTime,
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (show δ ≤ -t - δ by linarith)),
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (show t - δ ≤ 0 by linarith) hδ.le)]

/-- Late times are reflected. -/
theorem foldTime_of_ge (hδ : 0 < δ) (h : 2 * δ ≤ t) : foldTime δ t = -t := by
  simp [foldTime,
    Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (show δ ≤ t - δ by linarith)),
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (show -t - δ ≤ 0 by linarith) hδ.le)]
  ring

/-- Folded times are before `-δ`. -/
theorem foldTime_le (hδ : 0 < δ) (t : ℝ) : foldTime δ t ≤ -δ := by
  have a0 := Real.smoothTransition.nonneg ((-t - δ) / δ)
  have a1 := Real.smoothTransition.le_one ((-t - δ) / δ)
  have b0 := Real.smoothTransition.nonneg ((t - δ) / δ)
  have b1 := Real.smoothTransition.le_one ((t - δ) / δ)
  rcases le_total t (-δ) with h | h
  · rw [foldTime, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (show t - δ ≤ 0 by linarith) hδ.le)]
    rcases le_total t (-(2 * δ)) with h' | h'
    · rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))]
      linarith
    · nlinarith
  rw [foldTime, Real.smoothTransition.zero_of_nonpos (x := (-t - δ) / δ)
    (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)]
  rcases le_total t δ with h' | h'
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)]
    linarith
  · rcases le_total t (2 * δ) with h'' | h''
    · nlinarith
    · rw [Real.smoothTransition.one_of_one_le ((one_le_div hδ).2 (by linarith))]
      linarith

/-- The fold to the left end: the time is folded below `-δ` at `s ≤ δ / 2` and above one at
`δ ≤ s`. -/
def leftFold (δ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1, (1 - Real.smoothTransition ((2 * p.1 - δ) / δ)) * foldTime δ p.2 +
    Real.smoothTransition ((2 * p.1 - δ) / δ) * lateFoldTime p.2)

/-- The fold to the right end. -/
def rightFold (δ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  ((leftFold δ (p.1, -p.2)).1, -(leftFold δ (p.1, -p.2)).2)

/-- The fold to the middle corner, in its coordinates. -/
def cornerFold (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1, foldTime 1 q.2)

/-- The left fold is smooth. -/
theorem contDiff_leftFold (δ : ℝ) : ContDiff ℝ ∞ (leftFold δ) := by
  have hl : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition ((2 * p.1 - δ) / δ) :=
    Real.smoothTransition.contDiff.comp
      (((contDiff_const.mul contDiff_fst).sub contDiff_const).div_const _)
  have hg : ContDiff ℝ ∞ lateFoldTime := contDiff_id.sub ((Real.smoothTransition.contDiff.comp
    (contDiff_id.sub contDiff_const)).mul (contDiff_const.mul contDiff_id))
  exact contDiff_fst.prodMk (((contDiff_const.sub hl).mul
    ((contDiff_foldTime δ).comp contDiff_snd)).add (hl.mul (hg.comp contDiff_snd)))

/-- The right fold is smooth. -/
theorem contDiff_rightFold (δ : ℝ) : ContDiff ℝ ∞ (rightFold δ) :=
  ((contDiff_leftFold δ).comp (contDiff_fst.prodMk contDiff_snd.neg)).fst.prodMk
    ((contDiff_leftFold δ).comp (contDiff_fst.prodMk contDiff_snd.neg)).snd.neg

/-- The left fold maps the strip into the triangle. -/
theorem leftFold_mem (hδ : 0 < δ) {p : ℝ × ℝ} (hp : p ∈ strip) :
    leftFold δ p ∈ triangleStrip := by
  refine ⟨⟨hp.1, mem_univ _⟩, fun h => ?_⟩
  have h0 := mem_singleton_iff.1 h
  have h1 : p.1 = 0 := congrArg Prod.fst h0
  have h2 := congrArg Prod.snd h0
  simp only [leftFold, h1, Real.smoothTransition.zero_of_nonpos
    (show (2 * (0 : ℝ) - δ) / δ ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le),
    sub_zero, one_mul, zero_mul, add_zero, Prod.snd_zero] at h2
  linarith [foldTime_le hδ p.2]

/-- The right fold maps the strip into the triangle. -/
theorem rightFold_mem (hδ : 0 < δ) {p : ℝ × ℝ} (hp : p ∈ strip) :
    rightFold δ p ∈ triangleStrip := by
  obtain ⟨h1, h2⟩ := leftFold_mem hδ (p := (p.1, -p.2)) ⟨hp.1, mem_univ _⟩
  refine ⟨⟨h1.1, mem_univ _⟩, fun h => h2 ?_⟩
  have h0 := mem_singleton_iff.1 h
  exact mem_singleton_iff.2 (Prod.ext (congrArg Prod.fst h0 :)
    (neg_eq_zero.1 (congrArg Prod.snd h0 :)))

/-- The corner fold maps the strip to early times. -/
theorem cornerFold_mem {q : ℝ × ℝ} (hq : q ∈ strip) :
    cornerFold q ∈ strip ∧ (cornerFold q).2 < 0 :=
  ⟨⟨hq.1, mem_univ _⟩, (foldTime_le one_pos q.2).trans_lt (by norm_num)⟩

/-- The left fold on its window and at its two ends. -/
theorem leftFold_eq (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (p : ℝ × ℝ) :
    ((p.2 ≤ -(2 * δ) ∨ (δ ≤ p.1 ∧ p.2 ≤ 1)) → leftFold δ p = p) ∧
      (2 ≤ p.2 → leftFold δ p = (p.1, -p.2)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rcases h with h | ⟨h, h'⟩
    · simp [leftFold, foldTime_of_le hδ h, lateFoldTime,
        Real.smoothTransition.zero_of_nonpos (show p.2 - 1 ≤ 0 by linarith)]
      ext <;> simp
      ring
    · simp [leftFold, Real.smoothTransition.one_of_one_le
        ((one_le_div hδ).2 (show δ ≤ 2 * p.1 - δ by linarith)), lateFoldTime,
        Real.smoothTransition.zero_of_nonpos (show p.2 - 1 ≤ 0 by linarith)]
  · simp [leftFold, foldTime_of_ge hδ (show 2 * δ ≤ p.2 by linarith), lateFoldTime,
      Real.smoothTransition.one_of_one_le (show 1 ≤ p.2 - 1 by linarith)]
    ring

/-- The left fold keeps the edge `s = 0` before the origin. -/
theorem leftFold_zero (hδ : 0 < δ) (t : ℝ) :
    (leftFold δ (0, t)).1 = 0 ∧ (leftFold δ (0, t)).2 < 0 := by
  refine ⟨rfl, ?_⟩
  simp only [leftFold, Real.smoothTransition.zero_of_nonpos
    (show (2 * (0 : ℝ) - δ) / δ ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le),
    sub_zero, one_mul, zero_mul, add_zero]
  linarith [foldTime_le hδ t]

/-- The right fold on its window and at its two ends. -/
theorem rightFold_eq (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) (p : ℝ × ℝ) :
    ((2 * δ ≤ p.2 ∨ (δ ≤ p.1 ∧ -1 ≤ p.2)) → rightFold δ p = p) ∧
      (p.2 ≤ -2 → rightFold δ p = (p.1, -p.2)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [rightFold, (leftFold_eq hδ hδ1 (p.1, -p.2)).1
      (h.imp (fun h => by simpa using h) fun h => ⟨h.1, by simpa using neg_le.1 h.2⟩)]
    simp
  · rw [rightFold, (leftFold_eq hδ hδ1 (p.1, -p.2)).2 (by simp; linarith)]
    simp

/-- The edges of the middle corner: `σ = 0` after the origin and `σ = 1` before it. -/
theorem cornerPoint_edge {τ : ℝ} (hτ : τ < 0) :
    ((cornerPoint (0, τ)).1 = 0 ∧ 0 < (cornerPoint (0, τ)).2) ∧
      (cornerPoint (1, τ)).1 = 0 ∧ (cornerPoint (1, τ)).2 < 0 := by
  have key : ∀ σ : ℝ, ∀ x : ℝ, 0 < x →
      (ContactIndependence.halfPlanePoint (σ, τ) - 1) /
        (ContactIndependence.halfPlanePoint (σ, τ) + 1) = (x : ℂ) →
      (cornerPoint (σ, τ)).1 = 0 ∧ (cornerPoint (σ, τ)).2 = -(Real.log x / Real.pi) := by
    intro σ x hx h
    rw [cornerPoint, h]
    exact ⟨by rw [fst_equivRealProd_log, Complex.arg_ofReal_of_nonneg hx.le, zero_div],
      by rw [snd_equivRealProd_log, Complex.norm_real, Real.norm_of_nonneg hx.le]⟩
  have hw : 1 < Real.exp (-(Real.pi * τ)) := Real.one_lt_exp_iff.2 (by nlinarith [Real.pi_pos])
  set w := Real.exp (-(Real.pi * τ))
  have h0 : ContactIndependence.halfPlanePoint (0, τ) = (w : ℂ) := by
    rw [ContactIndependence.halfPlanePoint, Complex.ofReal_exp]
    congr 1
    push_cast
    linear_combination (Real.pi : ℂ) * τ * Complex.I_mul_I
  have h1 : ContactIndependence.halfPlanePoint (1, τ) = ((-w : ℝ) : ℂ) := by
    rw [ContactIndependence.halfPlanePoint, Complex.ofReal_neg, Complex.ofReal_exp,
      show Complex.I * Real.pi * ((1 : ℝ) + Complex.I * τ) =
        Real.pi * Complex.I + ((-(Real.pi * τ) : ℝ) : ℂ) by
          push_cast; linear_combination (Real.pi : ℂ) * τ * Complex.I_mul_I,
      Complex.exp_add, Complex.exp_pi_mul_I, neg_one_mul]
  constructor
  · obtain ⟨e1, e2⟩ := key 0 ((w - 1) / (w + 1)) (div_pos (by linarith) (by linarith))
      (by rw [h0]; push_cast; rfl)
    refine ⟨e1, e2 ▸ neg_pos.2 (div_neg_of_neg_of_pos
      (Real.log_neg (div_pos (by linarith) (by linarith)) ?_) Real.pi_pos)⟩
    rw [div_lt_one (by linarith)]
    linarith
  · obtain ⟨e1, e2⟩ := key 1 ((-w - 1) / (-w + 1))
      (div_pos_of_neg_of_neg (by linarith) (by linarith)) (by rw [h1]; push_cast; rfl)
    refine ⟨e1, e2 ▸ neg_lt_zero.2 (div_pos (Real.log_pos ?_) Real.pi_pos)⟩
    rw [lt_div_iff_of_neg (by linarith)]
    linarith

/-! ### Folded representatives -/

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X} {r : StripRep d X}
  {K : FloerAnalysis.EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
  {ψ : FloerAnalysis.TriangleClass Tα Tβ Tγ x y v}

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- The corners of a triangle lie on their two subsets. -/
theorem mem_inter_of_isWhitneyTriangle {u : C(Metric.closedBall (0 : ℂ) 1, X)}
    (h : FloerAnalysis.IsWhitneyTriangle Tα Tβ Tγ x y v u) :
    x ∈ Tα ∩ Tβ ∧ y ∈ Tβ ∩ Tγ ∧ v ∈ Tα ∩ Tγ := by
  obtain ⟨hx, hy, hv, hα, hβ, hγ⟩ := h
  let zx : Metric.closedBall (0 : ℂ) 1 := ⟨-Complex.I, by simp⟩
  let zy : Metric.closedBall (0 : ℂ) 1 := ⟨-1, by simp⟩
  let zv : Metric.closedBall (0 : ℂ) 1 := ⟨Complex.I, by simp⟩
  have ex : u zx = x := hx zx rfl
  have ey : u zy = y := hy zy rfl
  have ev : u zv = v := hv zv rfl
  exact ⟨⟨ex ▸ hα zx (by simp [zx]) (by simp [zx]),
      ex ▸ hβ zx (by simp [zx]) (by simp [zx]) (by simp [zx])⟩,
    ⟨ey ▸ hβ zy (by simp [zy]) (by simp [zy]) (by simp [zy]),
      ey ▸ hγ zy (by simp [zy]) (by simp [zy]) (by simp [zy])⟩,
    ev ▸ hα zv (by simp [zv]) (by simp [zv]),
      ev ▸ hγ zv (by simp [zv]) (by simp [zv]) (by simp [zv])⟩

/-- The corners of a representative lie on their two subsets. -/
theorem mem_inter_of_isOverTriangle (hr : IsOverTriangle r K ψ) :
    x ∈ Tα ∩ Tβ ∧ y ∈ Tβ ∩ Tγ ∧ v ∈ Tα ∩ Tγ :=
  have ⟨_, h, _, _⟩ := hr.1
  mem_inter_of_isWhitneyTriangle h

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] in
/-- A smooth representative stays one in smoothly changed coordinates. -/
theorem contMDiffOn_reparam [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {r' : StripRep d X}
    {ι : ℝ × ℝ → ℝ × ℝ} {S : Set (ℝ × ℝ)}
    (h : ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨r'.map a.1, r'.frame a.1 a.2⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (S ×ˢ univ)) {D : Set (ℝ × ℝ)} (hι : ContDiffOn ℝ ∞ ι D) (hmem : MapsTo ι D S) :
    ContMDiffOn 𝓘(ℝ, (ℝ × ℝ) × (Fin d → ℂ)) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a => (⟨(reparam r' ι).map a.1, (reparam r' ι).frame a.1 a.2⟩ :
        TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) (D ×ˢ univ) :=
  h.comp (f := fun a : (ℝ × ℝ) × (Fin d → ℂ) => (ι a.1, a.2))
    (contMDiffOn_iff_contDiffOn.2 ((hι.comp contDiff_fst.contDiffOn fun _ ha => ha.1).prodMk
      contDiff_snd.contDiffOn)) fun _ ha => ⟨hmem ha.1, mem_univ _⟩

/-- The left fold of a representative lies over a class of disks from the left corner to
itself. -/
theorem exists_isOver_leftFold (hr : IsOverTriangle r K ψ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ φ : WhitneyClass Tα Tβ x x, (reparam r (leftFold δ)).IsOver φ := by
  have hm : ∀ p ∈ strip, leftFold δ p ∈ triangleStrip := fun p hp => leftFold_mem hδ hp
  refine exists_isOver_of_ends (fun p hp => hr.2.1 _ (hm p hp))
    (contMDiffOn_reparam hr.2.2.1 (contDiff_leftFold δ).contDiffOn hm)
    (hr.2.2.2.1.comp (contDiff_leftFold δ).contDiffOn hm) (fun t => ⟨?_, ?_⟩)
    (hasEnd_of_endMap (ε := 1) (T := 1) (by simpa using hr.2.2.2.2.2.1) fun p _ hT => ?_)
    (hasEnd_of_endMap (ε := -1) (T := 2) (by simpa using hr.2.2.2.2.2.1) fun p _ hT => ?_)
    (mem_inter_of_isOverTriangle hr).1 (mem_inter_of_isOverTriangle hr).1
  · exact (hr.2.2.2.2.1 (leftFold δ (1, t)).2).1
  · obtain ⟨-, h2⟩ := leftFold_zero hδ t
    show r.frame (leftFold δ (0, t)) '' _ = tangentVectors Tβ (r.map (leftFold δ (0, t)))
    rw [show leftFold δ (0, t) = (0, (leftFold δ (0, t)).2) from rfl]
    exact (hr.2.2.2.2.1 _).2.1 h2
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
    simp [reparam, StripRep.map, StripRep.frame, StripRep.potential, endMap_apply,
      (leftFold_eq hδ hδ1 p).1 (Or.inl (by linarith))]
  · simp only [Units.val_one, Int.cast_one, one_mul] at hT
    simp [reparam, StripRep.map, StripRep.frame, StripRep.potential, endMap_apply,
      (leftFold_eq hδ hδ1 p).2 hT]

/-- The right fold of a representative lies over a class of disks from the right corner to
itself. -/
theorem exists_isOver_rightFold (hr : IsOverTriangle r K ψ) (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    ∃ φ : WhitneyClass Tα Tγ v v, (reparam r (rightFold δ)).IsOver φ := by
  have hm : ∀ p ∈ strip, rightFold δ p ∈ triangleStrip := fun p hp => rightFold_mem hδ hp
  refine exists_isOver_of_ends (fun p hp => hr.2.1 _ (hm p hp))
    (contMDiffOn_reparam hr.2.2.1 (contDiff_rightFold δ).contDiffOn hm)
    (hr.2.2.2.1.comp (contDiff_rightFold δ).contDiffOn hm) (fun t => ⟨?_, ?_⟩)
    (hasEnd_of_endMap (ε := -1) (T := 2) (by simpa using hr.2.2.2.2.2.2.1) fun p _ hT => ?_)
    (hasEnd_of_endMap (ε := 1) (T := 1) (by simpa using hr.2.2.2.2.2.2.1) fun p _ hT => ?_)
    (mem_inter_of_isOverTriangle hr).2.2 (mem_inter_of_isOverTriangle hr).2.2
  · exact (hr.2.2.2.2.1 (rightFold δ (1, t)).2).1
  · obtain ⟨-, h2⟩ := leftFold_zero hδ (-t)
    show r.frame (rightFold δ (0, t)) '' _ = tangentVectors Tγ (r.map (rightFold δ (0, t)))
    rw [show rightFold δ (0, t) = (0, -(leftFold δ (0, -t)).2) from rfl]
    exact (hr.2.2.2.2.1 _).2.2 (neg_pos.2 h2)
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
    simp [reparam, StripRep.map, StripRep.frame, StripRep.potential, endMap_apply,
      (rightFold_eq hδ hδ1 p).2 (by linarith)]
  · simp only [Units.val_one, Int.cast_one, one_mul] at hT
    simp [reparam, StripRep.map, StripRep.frame, StripRep.potential, endMap_apply,
      (rightFold_eq hδ hδ1 p).1 (Or.inl (by linarith))]

/-- **Windows.** Near every point of the triangle a representative agrees with a folded one,
whose pair of subsets is `(Tα, Tβ)` before the origin, `(Tα, Tγ)` after it. -/
theorem exists_window (hr : IsOverTriangle r K ψ) {p : ℝ × ℝ} (hp : p ∈ triangleStrip) :
    ∃ (Tδ : Set X) (w : X) (ι : ℝ × ℝ → ℝ × ℝ) (φ : WhitneyClass Tα Tδ w w),
      (reparam r ι).IsOver φ ∧ (∀ᶠ q in 𝓝 p, ι q = q) ∧
      (p.2 < 0 → Tδ = Tβ) ∧ (0 < p.2 → Tδ = Tγ) := by
  rcases lt_trichotomy p.2 0 with h | h | h
  · have hδ : 0 < min (1 / 2) (-p.2 / 4) := lt_min (by norm_num) (by linarith)
    obtain ⟨φ, hφ⟩ := exists_isOver_leftFold hr hδ (min_le_left _ _)
    refine ⟨Tβ, x, _, φ, hφ, ?_, fun _ => rfl, fun h' => absurd h' (not_lt.2 h.le)⟩
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds
      (show p.2 < -(2 * min (1 / 2) (-p.2 / 4)) by linarith [min_le_right (1 / 2) (-p.2 / 4)])]
      with q hq
    exact (leftFold_eq hδ (min_le_left _ _) q).1 (Or.inl (le_of_lt hq))
  · have hs : 0 < p.1 := lt_of_le_of_ne hp.1.1.1 fun e => hp.2 (Prod.ext e.symm h)
    have hδ : 0 < min (1 / 2) (p.1 / 2) := lt_min (by norm_num) (by linarith)
    obtain ⟨φ, hφ⟩ := exists_isOver_leftFold hr hδ (min_le_left _ _)
    refine ⟨Tβ, x, _, φ, hφ, ?_, fun _ => rfl, fun h' => absurd h' (not_lt.2 h.le)⟩
    filter_upwards [(isOpen_lt continuous_snd continuous_const).mem_nhds (show p.2 < 1 by linarith),
      (isOpen_lt continuous_const continuous_fst).mem_nhds
        (show min (1 / 2) (p.1 / 2) < p.1 by linarith [min_le_right (1 / 2 : ℝ) (p.1 / 2)])]
      with q hq hq'
    exact (leftFold_eq hδ (min_le_left _ _) q).1 (Or.inr ⟨le_of_lt hq', le_of_lt hq⟩)
  · have hδ : 0 < min (1 / 2) (p.2 / 4) := lt_min (by norm_num) (by linarith)
    obtain ⟨φ, hφ⟩ := exists_isOver_rightFold hr hδ (min_le_left _ _)
    refine ⟨Tγ, v, _, φ, hφ, ?_, fun h' => absurd h' (not_lt.2 h.le), fun _ => rfl⟩
    filter_upwards [(isOpen_lt continuous_const continuous_snd).mem_nhds
      (show 2 * min (1 / 2) (p.2 / 4) < p.2 by linarith [min_le_right (1 / 2 : ℝ) (p.2 / 4)])]
      with q hq
    exact (rightFold_eq hδ (min_le_left _ _) q).1 (Or.inl (le_of_lt hq))

/-- The frame in a chart is smooth on the triangle and the map stays in the chart nearby. -/
theorem contDiffWithinAt_triangleFrameInChart (hr : IsOverTriangle r K ψ) {z : X} {p : ℝ × ℝ}
    (hp : p ∈ triangleStrip) (hz : r.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source) :
    ContDiffWithinAt ℝ ∞ (r.frameInChart z) triangleStrip p ∧
      ∀ᶠ q in 𝓝[triangleStrip] p, r.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) z).source := by
  obtain ⟨Tδ, w, ι, φ, hι, hev, -⟩ := exists_window hr hp
  have e : ι p = p := hev.self_of_nhds
  obtain ⟨h1, h2⟩ := contDiffWithinAt_frameInChart hι (z := z) hp.1
    (show r.map (ι p) ∈ _ by rw [e]; exact hz)
  refine ⟨(h1.mono sdiff_subset).congr_of_eventuallyEq ?_ ?_, ?_⟩
  · filter_upwards [nhdsWithin_le_nhds hev] with q hq
    show _ = chartDeriv z (r.map (ι q)) ∘L r.frame (ι q)
    rw [hq]
    rfl
  · show _ = chartDeriv z (r.map (ι p)) ∘L r.frame (ι p)
    rw [e]
    rfl
  · filter_upwards [nhdsWithin_mono p sdiff_subset h2, nhdsWithin_le_nhds hev] with q hq hq'
    simpa [reparam, StripRep.map, hq'] using hq

/-- The fold of the middle corner, read in its coordinates, lies over a class of disks from that
corner to itself; the edge `σ = 1` is that of `Tβ`. -/
theorem exists_isOver_cornerFold (hr : IsOverTriangle r K ψ)
    (hpot : ContDiffOn ℝ ∞ (cornerRep r K).potential (strip ∩ {q | q.2 < 0})) :
    ∃ φ : WhitneyClass Tβ Tγ y y, (reparam (cornerRep r K) cornerFold).IsOver φ := by
  set D : Set (ℝ × ℝ) := strip ∩ {q | q.2 < 0}
  have hm : ∀ q ∈ strip, cornerFold q ∈ D := fun q hq => cornerFold_mem hq
  have hs : ContDiff ℝ ∞ cornerFold :=
    contDiff_fst.prodMk ((contDiff_foldTime 1).comp contDiff_snd)
  have hc : MapsTo cornerPoint D triangleStrip := fun q hq => (cornerPoint_mem hq.1 hq.2).1
  refine exists_isOver_of_ends (fun q hq => hr.2.1 _ (hc (hm q hq))) ?_
    (hpot.comp hs.contDiffOn hm) (fun t => ?_)
    (hasEnd_of_endMap (ε := 1) (T := 2) (by simpa using hr.2.2.2.2.2.2.2) fun p _ hT => ?_)
    (hasEnd_of_endMap (ε := -1) (T := 2) (by simpa using hr.2.2.2.2.2.2.2) fun p _ hT => ?_)
    (mem_inter_of_isOverTriangle hr).2.1 (mem_inter_of_isOverTriangle hr).2.1
  · exact contMDiffOn_reparam (ι := cornerPoint ∘ cornerFold) hr.2.2.1
      (contDiffOn_cornerPoint.comp hs.contDiffOn fun q hq => (hm q hq).2)
      fun q hq => hc (hm q hq)
  · obtain ⟨⟨a0, a1⟩, b0, b1⟩ := cornerPoint_edge
      ((foldTime_le one_pos t).trans_lt (by norm_num : -(1 : ℝ) < 0))
    refine ⟨?_, ?_⟩
    · show r.frame (cornerPoint (1, foldTime 1 t)) '' _ =
        tangentVectors Tβ (r.map (cornerPoint (1, foldTime 1 t)))
      rw [show cornerPoint (1, foldTime 1 t) = (0, (cornerPoint (1, foldTime 1 t)).2) from
        Prod.ext b0 rfl]
      exact (hr.2.2.2.2.1 _).2.1 b1
    · show r.frame (cornerPoint (0, foldTime 1 t)) '' _ =
        tangentVectors Tγ (r.map (cornerPoint (0, foldTime 1 t)))
      rw [show cornerPoint (0, foldTime 1 t) = (0, (cornerPoint (0, foldTime 1 t)).2) from
        Prod.ext a0 rfl]
      exact (hr.2.2.2.2.1 _).2.2 a1
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul] at hT
    simp [reparam, cornerRep, StripRep.map, StripRep.frame, StripRep.potential, endMap_apply,
      cornerFold, foldTime_of_le one_pos (show p.2 ≤ -(2 * 1) by linarith)]
  · simp only [Units.val_one, Int.cast_one, one_mul] at hT
    simp [reparam, cornerRep, StripRep.map, StripRep.frame, StripRep.potential, endMap_apply,
      cornerFold, foldTime_of_ge one_pos (show (2 : ℝ) * 1 ≤ p.2 by linarith)]

end FarFloer.Signs
