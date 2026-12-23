/-
A class of triangles on a closed surface with its multiplicities.
-/
import Canon.Lemmas.FloerAnalysis.Triangle.Multiplicity
import Canon.Lemmas.FloerAnalysis.Triangle.PlaneSym

/-!
# The class of the triangle on the torus

For the three straight circles on the torus of two angles the projected triangle is a Whitney
triangle in the first symmetric product; its multiplicity is `1` inside and `0` outside.

## Main results

* `FloerAnalysis.TorusTriangle.triangleClass`: the class.
* `FloerAnalysis.TorusTriangle.isTriangleMultiplicity_inside`,
  `FloerAnalysis.TorusTriangle.isTriangleMultiplicity_outside`: its multiplicities.
-/

noncomputable section

open scoped Manifold ContDiff Topology Real

open Complex Metric Set Filter
open HeegaardFloer HeegaardFloer.AngleTorus HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel

namespace FloerAnalysis

namespace TorusTriangle

open PlaneTriangle TriangleModel

/-- The triangle on the torus is a Whitney triangle. -/
theorem isWhitneyTriangle_torusDisk :
    IsWhitneyTriangle (torus (single meridian)) (torus (single longitude))
      (torus (single antidiagonal)) (torusPt 0) (torusPt (π * I)) (torusPt π)
      ((torusSym.toHomeomorph : C(Fin 1 → AngleTorus,
          SymmetricProductSpace AngleTorus 1)).comp torusDisk) := by
  refine ⟨fun z hz => congrArg SymmetricProductSpace.mk ((torusDisk_corners z).1 hz),
    fun z hz => congrArg SymmetricProductSpace.mk ((torusDisk_corners z).2.2 hz),
    fun z hz => congrArg SymmetricProductSpace.mk ((torusDisk_corners z).2.1 hz),
    fun z hz h => (mk_mem_torus_single_iff _).2 ((torusDisk_mem z hz).1 h),
    fun z hz h hi => (mk_mem_torus_single_iff _).2 ((torusDisk_mem z hz).2.2 h hi),
    fun z hz h hi => (mk_mem_torus_single_iff _).2 ((torusDisk_mem z hz).2.1 h hi)⟩

/-- The class of the triangle on the torus. -/
def triangleClass : TriangleClass (torus (single meridian)) (torus (single longitude))
    (torus (single antidiagonal)) (torusPt 0) (torusPt (π * I)) (torusPt π) :=
  Quot.mk _ ⟨_, isWhitneyTriangle_torusDisk⟩

/-- A point of the plane with coordinates in `[-π, π]` is the only one of them over its image,
up to the two sides of the square. -/
theorem eq_of_proj_eq {a b : ℂ} (hre : |a.re - b.re| < 2 * π) (him : |a.im - b.im| < 2 * π)
    (h : proj a = proj b) : a = b := by
  have key : ∀ s t : ℝ, |s - t| < 2 * π → Circle.exp s = Circle.exp t → s = t := by
    intro s t hst he
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he
    obtain ⟨h1, h2⟩ := abs_lt.1 hst
    have hπ := Real.pi_pos
    have hn1 : (n : ℝ) < 1 := by nlinarith
    have hn2 : -1 < (n : ℝ) := by nlinarith
    have hn0 : n = 0 := by
      have i1 : n < 1 := by exact_mod_cast hn1
      have i2 : -1 < n := by exact_mod_cast hn2
      omega
    simp [hn0] at hn
    exact hn
  exact Complex.ext (key _ _ hre (congrArg Prod.fst h)) (key _ _ him (congrArg Prod.snd h))

/-- The images of the plane triangle have coordinates between `0` and `1`. -/
theorem triangleMap_mem {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    (triangleMap z).re ∈ Icc (0 : ℝ) 1 ∧ (triangleMap z).im ∈ Icc (0 : ℝ) 1 := by
  have h1 : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans (mem_closedBall_zero_iff.1 hz)
  have h2 : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz)
  simp only [triangleMap]
  refine ⟨⟨add_nonneg (le_max_right _ _) (div_nonneg (le_min (by linarith) (le_max_right _ _))
    zero_le_two), ?_⟩, le_min (by linarith) (le_max_right _ _), ?_⟩
  · have a1 : max z.im 0 ≤ |z.im| := max_le (le_abs_self _) (abs_nonneg _)
    have a2 := min_le_left (1 - |z.im|) (max z.re 0)
    linarith
  · exact (min_le_left _ _).trans (by linarith [abs_nonneg z.im])

/-- The extension of the projected triangle. -/
theorem diskExtension_torusDisk {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    diskExtension torusDisk z = fun _ => proj (π * diskExtension triangleDisk z) := by
  unfold diskExtension
  rw [dif_pos hz, dif_pos hz]
  rfl

/-- Multiplicities on the torus are counted in its first power. -/
theorem hasMultiplicity_torusSym_iff {w : AngleTorus} {n : ℤ} :
    HasMultiplicity SymmetricProductSpace.mk w
        ((torusSym.toHomeomorph : C(Fin 1 → AngleTorus,
          SymmetricProductSpace AngleTorus 1)).comp torusDisk) n ↔
      HasMultiplicity (fun p : Fin 1 → AngleTorus => p) w torusDisk n :=
  ComplexTransport.hasMultiplicity_comp_iff torusSym.toHomeomorph.injective (fun _ => rfl) w _ n

/-- The class of the triangle on the torus has multiplicity `1`, and no other, at the image of a
point inside the plane triangle. -/
theorem isTriangleMultiplicity_inside {n : ℤ} :
    IsTriangleMultiplicity (proj (π * ⟨1 / 4, 1 / 4⟩)) triangleClass n ↔ n = 1 := by
  have hπ := Real.pi_pos
  set a : ℂ := ⟨1 / 4, 1 / 4⟩ with ha
  set w := proj (π * a) with hw
  obtain ⟨Z, ε, hZ, hcr, h1⟩ := PlaneModel.hasMultiplicity_iff.1
    ((hasMultiplicity_iff_one (w := a) (by norm_num [ha]) (by norm_num [ha])
      (by norm_num [ha])).2 rfl)
  have hpre : ∀ z ∈ closedBall (0 : ℂ) 1,
      proj (π * diskExtension triangleDisk z) = w ↔ diskExtension triangleDisk z = a := by
    intro z hz
    refine ⟨fun h => ?_, fun h => by rw [h]⟩
    have e : diskExtension triangleDisk z = triangleMap z := dif_pos hz
    obtain ⟨⟨r0, r1⟩, i0, i1⟩ := triangleMap_mem hz
    rw [e] at h ⊢
    refine mul_left_cancel₀ (by exact_mod_cast hπ.ne') (eq_of_proj_eq ?_ ?_ h) <;>
    · rw [ha, abs_lt]
      constructor <;> simp <;> nlinarith
  have hex : HasMultiplicity (fun p : Fin 1 → AngleTorus => p) w torusDisk 1 := by
    refine ⟨Z, ε, fun z hz => ?_, fun z₀ hz₀ => ⟨(hcr z₀ hz₀).1, ?_⟩, h1⟩
    · rw [← hZ z hz, ← hpre z hz, diskExtension_torusDisk hz]
      exact ⟨fun ⟨p, hp, k, hk⟩ => by
        have := congrFun hp k
        exact this.symm.trans hk, fun h => ⟨_, rfl, 0, h⟩⟩
    · obtain ⟨hn, L, hL, hε, hdet⟩ := hcr z₀ hz₀
      have hzb : z₀ ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hn.le
      have he : diskExtension triangleDisk z₀ = a := (hZ z₀ hzb).2 hz₀
      have hπL : HasFDerivAt (fun z => (π : ℂ) * diskExtension triangleDisk z)
          ((π : ℂ) • L) z₀ := hL.const_mul _
      obtain ⟨c, hc⟩ := AngleTorus.eventually_chart_proj w (π * a) (mem_chart_source ℂ w)
      have hd : HasFDerivAt (fun z => chartAt ℂ w (proj (π * diskExtension triangleDisk z)))
          ((π : ℂ) • L) z₀ := by
        refine (hπL.add_const c).congr_of_eventuallyEq ?_
        have hcont : Tendsto (fun z => (π : ℂ) * diskExtension triangleDisk z) (𝓝 z₀)
            (𝓝 (π * a)) := by
          rw [← he]
          exact hπL.continuousAt
        exact (hcont.eventually hc).mono fun z hz => hz
      refine ⟨fun p hp => ?_, fun z => proj (π * diskExtension triangleDisk z), (π : ℂ) • L,
        by show proj _ = w; rw [he], continuous_proj.continuousAt.comp hπL.continuousAt, ?_, hd, hε, ?_⟩
      · rw [diskExtension_torusDisk hzb] at hp
        refine ⟨0, ?_, fun k _ => Subsingleton.elim _ _⟩
        rw [hw, ← he]
        exact congrFun hp 0
      · filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hn)] with z hz
        exact ⟨_, (diskExtension_torusDisk (ball_subset_closedBall hz)).symm, 0, rfl⟩
      · rw [clm_det_smul, Complex.normSq_ofReal]
        have : (ε z₀ : ℝ) * (π * π * L.det) = π * π * (ε z₀ * L.det) := by ring
        rw [this]
        positivity
  have hw0 : ∀ k : Fin 1, w ∉ single meridian k ∧ w ∉ single longitude k ∧
      w ∉ single antidiagonal k := by
    have e1 : ∀ {s t : ℝ}, |s - t| < 2 * π → s ≠ t → Circle.exp s ≠ Circle.exp t :=
      fun {s t} hst hne he => hne (congrArg Complex.re (eq_of_proj_eq (a := (s : ℂ)) (b := (t : ℂ))
        (by simpa using hst) (by simpa using by positivity) (by simp [proj, he])))
    have q : Circle.exp (π / 4) ≠ Circle.exp 0 :=
      e1 (by rw [abs_lt]; constructor <;> linarith) (by linarith)
    have q' : Circle.exp (π / 2) ≠ Circle.exp π :=
      e1 (by rw [abs_lt]; constructor <;> linarith) (by linarith)
    rw [Circle.exp_zero] at q
    refine fun _ => ⟨fun h => q ?_, fun h => q ?_, fun h => q' ?_⟩
    · exact (congrArg Circle.exp (by simp [ha]; ring)).trans (h : Circle.exp (π * a : ℂ).im = 1)
    · exact (congrArg Circle.exp (by simp [ha]; ring)).trans (h : Circle.exp (π * a : ℂ).re = 1)
    · have h' : Circle.exp (π * a : ℂ).re * Circle.exp (π * a : ℂ).im = Circle.exp π := h
      rw [← Circle.exp_add] at h'
      exact (congrArg Circle.exp (by simp [ha]; ring)).trans h'
  have hclass : IsTriangleMultiplicity w triangleClass 1 :=
    ⟨_, isWhitneyTriangle_torusDisk, rfl, hasMultiplicity_torusSym_iff.2 hex⟩
  exact ⟨fun h => isTriangleMultiplicity_unique hw0 h hclass, fun h => h ▸ hclass⟩

/-- The class of the triangle on the torus has multiplicity `0`, and no other, at the image of a
point outside. -/
theorem isTriangleMultiplicity_outside {n : ℤ} :
    IsTriangleMultiplicity (proj (π * ⟨3 / 2, 1 / 2⟩)) triangleClass n ↔ n = 0 := by
  have hπ := Real.pi_pos
  set a : ℂ := ⟨3 / 2, 1 / 2⟩ with ha
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ p : Fin 1 → AngleTorus,
      p = diskExtension torusDisk z → ∀ k, p k ≠ proj (π * a) := by
    rintro z hz p rfl k hk
    rw [diskExtension_torusDisk hz] at hk
    have e : diskExtension triangleDisk z = triangleMap z := dif_pos hz
    obtain ⟨⟨r0, r1⟩, i0, i1⟩ := triangleMap_mem hz
    rw [e] at hk
    have := congrArg Complex.re (mul_left_cancel₀ (by exact_mod_cast hπ.ne')
      (eq_of_proj_eq (by rw [ha, abs_lt]; constructor <;> simp <;> nlinarith)
        (by rw [ha, abs_lt]; constructor <;> simp <;> nlinarith) hk))
    simp [ha] at this
    linarith
  have hex : HasMultiplicity (fun p : Fin 1 → AngleTorus => p) (proj (π * a)) torusDisk 0 :=
    ⟨∅, fun _ => 0, fun z hz => by
      simp only [Finset.notMem_empty, iff_false]
      exact fun ⟨p, hp, k, hk⟩ => hne z hz p hp k hk, by simp, by simp⟩
  have hw0 : ∀ k : Fin 1, proj (π * a) ∉ single meridian k ∧ proj (π * a) ∉ single longitude k ∧
      proj (π * a) ∉ single antidiagonal k := by
    have e1 : ((Circle.exp (π * a : ℂ).re : Circle) : ℂ) = -I := by
      rw [show (π * a : ℂ).re = 3 * π / 2 by simp [ha]; ring, Circle.coe_exp, ← coe_circlePt,
        coe_circlePt_three_pi_div_two]
    have e2 : ((Circle.exp (π * a : ℂ).im : Circle) : ℂ) = I := by
      rw [show (π * a : ℂ).im = π / 2 by simp [ha]; ring, Circle.coe_exp, ← coe_circlePt,
        coe_circlePt_pi_div_two]
    refine fun _ => ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · have h2 : ((Circle.exp (π * a : ℂ).im : Circle) : ℂ) = ((1 : Circle) : ℂ) :=
        congrArg Subtype.val h
      rw [e2, Circle.coe_one] at h2
      simp [Complex.ext_iff] at h2
    · have h2 : ((Circle.exp (π * a : ℂ).re : Circle) : ℂ) = ((1 : Circle) : ℂ) :=
        congrArg Subtype.val h
      rw [e1, Circle.coe_one] at h2
      simp [Complex.ext_iff] at h2
    · have h2 : ((Circle.exp (π * a : ℂ).re * Circle.exp (π * a : ℂ).im : Circle) : ℂ) =
          ((Circle.exp π : Circle) : ℂ) := congrArg Subtype.val h
      rw [Circle.coe_mul, e1, e2, Circle.coe_exp, Complex.exp_pi_mul_I] at h2
      norm_num at h2
  have hclass : IsTriangleMultiplicity (proj (π * a)) triangleClass 0 :=
    ⟨_, isWhitneyTriangle_torusDisk, rfl, hasMultiplicity_torusSym_iff.2 hex⟩
  exact ⟨fun h => isTriangleMultiplicity_unique hw0 h hclass, fun h => h ▸ hclass⟩

end TorusTriangle

end FloerAnalysis
