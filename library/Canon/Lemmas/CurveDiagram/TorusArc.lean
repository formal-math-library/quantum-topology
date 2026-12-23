/-
An arc between two marked points of the torus.
-/
import Canon.Lemmas.CurveDiagram.KinkedArc
import Canon.Lemmas.CurveDiagram.RimLoop
import Canon.Lemmas.CurveDiagram.TorusLoop

/-!
# An arc between two marked points of the torus

On the torus `Circle × Circle`, a compact oriented surface, with the two marked points `(1, 1)`
and `(-1, 1)`, the upper half of the circle `Circle × {1}` is an arc from the first marked point
to the second.

* `CurveDiagram.torusArcMarks` : the two marked points.
* `CurveDiagram.torusArcPath` : the curve `s ↦ (exp (i π s), 1)`.
* `CurveDiagram.torusArc` : this curve on the unit interval, as a curve diagram with one arc.
* `CurveDiagram.cross_torusArc`, `CurveDiagram.complexity_torusArc` : the arc has no crossing
  and no reducible component. The real part of the first coordinate is injective on the closed
  half circle that holds the arc, so that no circle is embedded in it
  (`CurveDiagram.not_isReducibleComponent_of_injOn`).
-/

open Set Topology
open scoped Manifold ContDiff Real

namespace CurveDiagram

/-- The point `exp (i π) = -1` of the circle is not the point `1`. -/
theorem circleExp_pi_ne_one : Circle.exp π ≠ 1 := fun h ↦ by
  have h1 := congrArg (fun w : Circle ↦ (w : ℂ)) h
  simp only [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at h1
  norm_num at h1

/-- The two marked points `(1, 1)` and `(-1, 1)` of the torus. -/
noncomputable def torusArcMarks : Finset (Circle × Circle) :=
  Finset.cons (Circle.exp π, 1) {(1, 1)} fun h ↦
    circleExp_pi_ne_one (congrArg Prod.fst (Finset.mem_singleton.1 h))

/-- The curve `s ↦ (exp (i π s), 1)` in the torus: on the unit interval it runs along the upper
half of the circle `Circle × {1}`, from `(1, 1)` to `(-1, 1)`. -/
noncomputable def torusArcPath (s : ℝ) : Circle × Circle := (Circle.exp (π * s), 1)

/-- The curve is injective on the unit interval. -/
theorem torusArcPath_injOn : InjOn torusArcPath (Icc 0 1) := fun s hs t ht h ↦ by
  have hpi := Real.pi_pos
  have h1 : π * s = π * t := by
    refine eq_of_circleExp_eq (congrArg Prod.fst h) ?_
    rw [abs_lt]
    constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2]
  exact mul_left_cancel₀ hpi.ne' h1

/-- The curve is smooth. -/
theorem contMDiff_torusArcPath : ContMDiff 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) ∞ torusArcPath := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun s : ℝ => π * s := ContDiff.contMDiff (by fun_prop)
  exact (contMDiff_circleExp.comp h1).prodMk contMDiff_const

/-- The velocity of the curve does not vanish. -/
theorem mfderiv_torusArcPath_ne_zero (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) torusArcPath s ≠ 0 := by
  have hd : HasDerivAt (fun s : ℝ => π * s) π s := by
    simpa using (hasDerivAt_id s).const_mul π
  have hA := (Manifold.mdifferentiableAt_circleExp _).hasMFDerivAt.comp s
    hd.hasFDerivAt.hasMFDerivAt
  have hB : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 1) (fun _ : ℝ => (1 : Circle)) s
      (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)) := hasMFDerivAt_const (1 : Circle) s
  intro h
  have e : torusArcPath = fun s : ℝ => ((Circle.exp ∘ fun s : ℝ => π * s) s, (1 : Circle)) := rfl
  rw [e, (hA.prodMk hB).mfderiv] at h
  have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (Circle.exp ∘ fun s : ℝ => π * s) s (1 : ℝ) = 0 := by
    rw [hA.mfderiv]
    exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) =>
      (L (1 : ℝ)).1) h
  rw [mfderiv_circleExp_comp_apply hd] at h1
  rcases smul_eq_zero.1 h1 with h' | h'
  · exact Real.pi_pos.ne' h'
  · exact Manifold.circleExpVelocity_ne_zero _ h'

/-- The curve begins at the marked point `(1, 1)`. -/
theorem torusArcPath_zero : torusArcPath 0 = (1, 1) := by
  rw [torusArcPath, mul_zero, Circle.exp_zero]

/-- The curve is at the marked point `(-1, 1)` at the time `1`. -/
theorem torusArcPath_one : torusArcPath 1 = (Circle.exp π, 1) := by
  rw [torusArcPath, mul_one]

/-- Between its ends the curve meets no marked point. -/
theorem torusArcPath_notMem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : torusArcPath s ∉ torusArcMarks := by
  intro h
  have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
  rcases Finset.mem_cons.1 h with h | h
  · rw [← torusArcPath_one] at h
    exact hs.2.ne (torusArcPath_injOn hs' ⟨zero_le_one, le_rfl⟩ h)
  · rw [Finset.mem_singleton, ← torusArcPath_zero] at h
    exact hs.1.ne' (torusArcPath_injOn hs' ⟨le_rfl, zero_le_one⟩ h)

/-- Two parameters of the arc, between its ends, at which the curve is at the same point are
equal. -/
theorem eq_of_torusArcPath_eq (x y : (Fin 1 ⊕ Fin 0) × ℝ) (hx : x.2 ∈ openDom x.1)
    (hy : y.2 ∈ openDom y.1) (h : torusArcPath x.2 = torusArcPath y.2) : x = y :=
  eq_of_snd_eq_of_arc x y (torusArcPath_injOn
    (Ioo_subset_Icc_self (mem_Ioo_of_mem_openDom_of_arc x hx))
    (Ioo_subset_Icc_self (mem_Ioo_of_mem_openDom_of_arc y hy)) h)

/-- The arc from the marked point `(1, 1)` to the marked point `(-1, 1)` of the torus along the
upper half of the circle `Circle × {1}`, as a curve diagram: one arc and no loop. -/
noncomputable def torusArc :
    CurveDiagram ((𝓡 1).prod (𝓡 1)) (Circle × Circle) torusArcMarks where
  nA := 1
  nL := 0
  path _ := torusArcPath
  contMDiffOn _ := contMDiff_torusArcPath.contMDiffOn
  mfderivWithin_ne_zero c s hs := by
    rcases c with i | j
    swap
    · exact j.elim0
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
      (uniqueDiffOn_Icc_zero_one s hs).uniqueMDiffWithinAt
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) torusArcPath s :=
      contMDiff_torusArcPath.mdifferentiableAt (by simp)
    change mfderivWithin 𝓘(ℝ, ℝ) ((𝓡 1).prod (𝓡 1)) torusArcPath (Icc 0 1) s ≠ 0
    rw [mfderivWithin_eq_mfderiv hu hd]
    exact mfderiv_torusArcPath_ne_zero s
  periodic j := j.elim0
  end_mem _ := by
    refine ⟨?_, ?_⟩
    · rw [torusArcPath_zero]
      exact Finset.mem_cons.2 (Or.inr (Finset.mem_singleton_self _))
    · rw [torusArcPath_one]
      exact Finset.mem_cons_self _ _
  notMem c s hs := by
    rcases c with i | j
    swap
    · exact j.elim0
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty, empty_union]
    exact torusArcPath_notMem hs
  simple x y _ hx hy _ hxy _ := Or.inl (eq_of_torusArcPath_eq x y hx hy hxy)
  transverse x y hx hy hne hxy := absurd (eq_of_torusArcPath_eq x y hx hy hxy) hne
  doublePoints_finite := finite_empty.subset fun _ ⟨x, y, hne, hx, hy, hxa, hya⟩ ↦
    hne (eq_of_torusArcPath_eq x y hx hy (hxa.trans hya.symm))

/-- The arc of the torus has one component. -/
theorem connected_torusArc : torusArc.Connected := rfl

/-- The arc of the torus has no crossing. -/
theorem cross_torusArc : torusArc.cross = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨x, y, hne, hx, hy, hxa, hya⟩ ↦
    hne (eq_of_torusArcPath_eq x y hx hy (hxa.trans hya.symm))

/-- The arc of the torus lies in the closed upper half of the circle `Circle × {1}`. -/
theorem support_torusArc_subset :
    torusArc.support ⊆ {p : Circle × Circle | p.2 = 1 ∧ 0 ≤ ((p.1 : Circle) : ℂ).im} := by
  intro p hp
  obtain ⟨c, hc⟩ := mem_iUnion.1 hp
  obtain ⟨s, hs, rfl⟩ := hc
  rcases c with i | j
  swap
  · exact j.elim0
  have h0 : (0 : ℝ) ≤ s := hs.1
  have h1 : s ≤ 1 := hs.2
  refine ⟨rfl, ?_⟩
  change 0 ≤ ((Circle.exp (π * s) : Circle) : ℂ).im
  rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])

/-- The arc of the torus has complexity `(0, 0)`: it has no crossing, and no reducible
component, since the real part of the first coordinate is injective on the closed half circle
which holds the arc. -/
theorem complexity_torusArc : torusArc.complexity = toLex (0, 0) := by
  have hφ : Continuous fun p : Circle × Circle ↦ ((p.1 : Circle) : ℂ).re :=
    Complex.continuous_re.comp (continuous_subtype_val.comp continuous_fst)
  have hinj : InjOn (fun p : Circle × Circle ↦ ((p.1 : Circle) : ℂ).re)
      {p : Circle × Circle | p.2 = 1 ∧ 0 ≤ ((p.1 : Circle) : ℂ).im} := by
    rintro ⟨a, b⟩ ⟨hb, ha⟩ ⟨a', b'⟩ ⟨hb', ha'⟩ h
    have h1 : (a : ℂ).re = (a' : ℂ).re := h
    have h2 : (a : ℂ).re ^ 2 + (a : ℂ).im ^ 2 = 1 := by
      have := Complex.sq_norm (a : ℂ)
      rw [Circle.norm_coe, Complex.normSq_apply] at this
      nlinarith
    have h3 : (a' : ℂ).re ^ 2 + (a' : ℂ).im ^ 2 = 1 := by
      have := Complex.sq_norm (a' : ℂ)
      rw [Circle.norm_coe, Complex.normSq_apply] at this
      nlinarith
    have h4 : (a : ℂ).im = (a' : ℂ).im := by
      have ha0 : 0 ≤ (a : ℂ).im := ha
      have ha0' : 0 ≤ (a' : ℂ).im := ha'
      have h5 : (a : ℂ).im ^ 2 = (a' : ℂ).im ^ 2 := by
        rw [h1] at h2
        linarith
      exact (pow_left_inj₀ ha0 ha0' two_ne_zero).1 h5
    have hb1 : b = 1 := hb
    have hb1' : b' = 1 := hb'
    rw [hb1, hb1', Circle.ext (Complex.ext h1 h4)]
  change toLex (torusArc.cross.ncard, torusArc.reducibleCount) = toLex (0, 0)
  rw [cross_torusArc, ncard_empty, reducibleCount_eq_zero fun c ↦
    not_isReducibleComponent_of_injOn support_torusArc_subset hφ.continuousOn hinj c]

end CurveDiagram
