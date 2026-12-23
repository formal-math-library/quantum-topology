/-
Coordinate circles on the torus of two angles.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.TorusBigon

/-!
# Coordinate circles of the torus of two angles

A meridian `y = c` and a longitude `x = c` of the torus of two angles, as smoothly embedded
circles.  A meridian and a longitude make the standard diagram of `S³`; two different longitudes
make a diagram of `S² × S¹` which is not admissible for a basepoint in one of the two annuli.

## Main results

* `FloerAnalysis.TorusCircles.mem_compl_meridian`, `mem_compl_longitude`: the torus without one
  of these circles is connected.
* `FloerAnalysis.TorusCircles.not_isAdmissibleDiagram`: two parallel longitudes are not
  admissible.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter HeegaardFloer

namespace FloerAnalysis.TorusCircles

/-- The circle `y = arg c`, parametrised by the first angle. -/
noncomputable def meridianCurve (c : Circle) (_ : Fin 1) (u : Circle) : AngleTorus :=
  AngleTorus.mk u c

/-- The circle `x = arg c`, parametrised by the second angle. -/
noncomputable def longitudeCurve (c : Circle) (_ : Fin 1) (u : Circle) : AngleTorus :=
  AngleTorus.mk c u

/-- The velocity of a meridian is `1`. -/
theorem velocity_meridianCurve (c : Circle) (i : Fin 1) (s : Circle) :
    HeegaardFloer.velocity (meridianCurve c i) s = 1 :=
  AngleTorus.deriv_chartAt_fst c s

/-- The velocity of a longitude is `i`. -/
theorem velocity_longitudeCurve (c : Circle) (i : Fin 1) (s : Circle) :
    HeegaardFloer.velocity (longitudeCurve c i) s = Complex.I :=
  AngleTorus.deriv_chartAt_snd c s

/-- A meridian and a longitude cross with independent velocities. -/
theorem velocity_cross (c c' : Circle) (i j : Fin 1) (s t : Circle) :
    (starRingEnd ℂ (HeegaardFloer.velocity (meridianCurve c i) s) *
      HeegaardFloer.velocity (longitudeCurve c' j) t).im ≠ 0 := by
  rw [velocity_meridianCurve, velocity_longitudeCurve]
  simp

/-- A meridian is a smoothly embedded circle. -/
theorem isSmoothEmbedding_meridianCurve (c : Circle) (i : Fin 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (meridianCurve c i) :=
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real _
  SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
    (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl)
    (fun _ _ h => congrArg Prod.fst h)
    (AngleTorus.contMDiff_of_eq_proj (c := meridianCurve c i)
      (φ := fun θ : ℝ => ((0 + 1 * θ : ℝ) : ℂ) + (((c : ℂ).arg + 0 * θ : ℝ) : ℂ) * Complex.I)
      (fun θ => by
        rw [AngleTorus.proj_ofReal_add, zero_add, one_mul, zero_mul, add_zero, Circle.exp_arg]
        rfl)
      (AngleTorus.contDiff_affine 0 (c : ℂ).arg 1 0))
    fun s => by
      show HeegaardFloer.velocity (meridianCurve c i) s ≠ 0
      rw [velocity_meridianCurve]
      exact one_ne_zero

/-- A longitude is a smoothly embedded circle. -/
theorem isSmoothEmbedding_longitudeCurve (c : Circle) (i : Fin 1) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (longitudeCurve c i) :=
  haveI : IsManifold 𝓘(ℝ, ℂ) ∞ AngleTorus := SmoothEmbedding.isManifold_real _
  SmoothEmbedding.isSmoothEmbedding_comp_circle (ι := id) contMDiff_id
    (fun x => by rw [mfderiv_id]; exact fun _ _ h => h) (fun _ => rfl)
    (fun _ _ h => congrArg Prod.snd h)
    (AngleTorus.contMDiff_of_eq_proj (c := longitudeCurve c i)
      (φ := fun θ : ℝ => (((c : ℂ).arg + 0 * θ : ℝ) : ℂ) + ((0 + 1 * θ : ℝ) : ℂ) * Complex.I)
      (fun θ => by
        rw [AngleTorus.proj_ofReal_add, zero_add, one_mul, zero_mul, add_zero, Circle.exp_arg]
        rfl)
      (AngleTorus.contDiff_affine (c : ℂ).arg 0 0 1))
    fun s => by
      show HeegaardFloer.velocity (longitudeCurve c i) s ≠ 0
      rw [velocity_longitudeCurve]
      exact Complex.I_ne_zero

/-- The points of a meridian. -/
theorem mem_meridian {c : Circle} {q : AngleTorus} :
    q ∈ Manifold3.circleSet (meridianCurve c) ↔ q.2 = c := by
  rw [Manifold3.mem_circleSet]
  exact ⟨fun ⟨_, _, h⟩ => h ▸ rfl, fun h => ⟨0, q.1, Prod.ext rfl h.symm⟩⟩

/-- The points of a longitude. -/
theorem mem_longitude {c : Circle} {q : AngleTorus} :
    q ∈ Manifold3.circleSet (longitudeCurve c) ↔ q.1 = c := by
  rw [Manifold3.mem_circleSet]
  exact ⟨fun ⟨_, _, h⟩ => h ▸ rfl, fun h => ⟨0, q.2, Prod.ext h.symm rfl⟩⟩

/-- The points of one meridian curve. -/
theorem mem_range_meridianCurve {c : Circle} {i : Fin 1} {q : AngleTorus} :
    q ∈ range (meridianCurve c i) ↔ q.2 = c :=
  ⟨fun ⟨_, h⟩ => h ▸ rfl, fun h => ⟨q.1, Prod.ext rfl h.symm⟩⟩

/-- The points of one longitude curve. -/
theorem mem_range_longitudeCurve {c : Circle} {i : Fin 1} {q : AngleTorus} :
    q ∈ range (longitudeCurve c i) ↔ q.1 = c :=
  ⟨fun ⟨_, h⟩ => h ▸ rfl, fun h => ⟨q.2, Prod.ext h.symm rfl⟩⟩

/-- A circle without a point is preconnected. -/
theorem isPreconnected_circle_compl (c : Circle) : IsPreconnected ({c}ᶜ : Set Circle) := by
  have h : ({c}ᶜ : Set Circle) = Circle.exp '' Ioo (c : ℂ).arg ((c : ℂ).arg + 2 * π) := by
    ext u
    constructor
    · intro hu
      obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Ico (c : ℂ).arg ((c : ℂ).arg + 2 * π), Circle.exp x = u := by
        have h1 : Circle.exp (toIcoMod Real.two_pi_pos (c : ℂ).arg (u : ℂ).arg) =
            Circle.exp (u : ℂ).arg :=
          Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos (c : ℂ).arg (u : ℂ).arg, by
            rw [toIcoMod, zsmul_eq_mul]
            push_cast
            ring⟩
        exact ⟨_, toIcoMod_mem_Ico Real.two_pi_pos _ _, h1.trans (Circle.exp_arg u)⟩
      rcases hx.1.lt_or_eq with h | h
      · exact ⟨x, ⟨h, hx.2⟩, rfl⟩
      · exact absurd (mem_singleton_iff.2 (by rw [← h, Circle.exp_arg])) hu
    · rintro ⟨x, hx, rfl⟩ he
      rw [mem_singleton_iff, ← Circle.exp_arg c, Circle.exp_eq_exp] at he
      obtain ⟨n, hn⟩ := he
      have hn0 : (0 : ℝ) < n := by nlinarith [hx.1, Real.pi_pos]
      have hn1 : (n : ℝ) < 1 := by nlinarith [hx.2, Real.pi_pos]
      have h2 : (0 : ℤ) < n := by exact_mod_cast hn0
      have h3 : n < (1 : ℤ) := by exact_mod_cast hn1
      omega
  rw [h]
  exact isPreconnected_Ioo.image _ Circle.exp.continuous.continuousOn

/-- The torus without a meridian is connected. -/
theorem mem_compl_meridian {c : Circle} {p q : AngleTorus} (hp : p.2 ≠ c) (hq : q.2 ≠ c) :
    p ∈ connectedComponentIn (Manifold3.circleSet (meridianCurve c))ᶜ q := by
  refine ((isPreconnected_univ.prod (isPreconnected_circle_compl c)).image
    (fun a : Circle × Circle => AngleTorus.mk a.1 a.2)
    (AngleTorus.continuous_mk _root_.continuous_fst _root_.continuous_snd).continuousOn
    ).subset_connectedComponentIn ⟨(q.1, q.2), ⟨mem_univ _, hq⟩, rfl⟩ ?_
    ⟨(p.1, p.2), ⟨mem_univ _, hp⟩, rfl⟩
  rintro _ ⟨a, ⟨-, ha⟩, rfl⟩ h
  exact ha (mem_meridian.1 h)

/-- The torus without a longitude is connected. -/
theorem mem_compl_longitude {c : Circle} {p q : AngleTorus} (hp : p.1 ≠ c) (hq : q.1 ≠ c) :
    p ∈ connectedComponentIn (Manifold3.circleSet (longitudeCurve c))ᶜ q := by
  refine (((isPreconnected_circle_compl c).prod isPreconnected_univ).image
    (fun a : Circle × Circle => AngleTorus.mk a.1 a.2)
    (AngleTorus.continuous_mk _root_.continuous_fst _root_.continuous_snd).continuousOn
    ).subset_connectedComponentIn ⟨(q.1, q.2), ⟨hq, mem_univ _⟩, rfl⟩ ?_
    ⟨(p.1, p.2), ⟨hp, mem_univ _⟩, rfl⟩
  rintro _ ⟨a, ⟨ha, -⟩, rfl⟩ h
  exact ha (mem_longitude.1 h)

/-- The two longitudes `x = 0` and `x = π` with a basepoint at `x = π / 2` are not admissible:
the annulus `π < x < 2π` is a periodic domain without a negative coefficient. -/
theorem not_isAdmissibleDiagram :
    ¬ Manifold3.IsAdmissibleDiagram univ (longitudeCurve 1) (longitudeCurve (Circle.exp π))
      {AngleTorus.mk (Circle.exp (π / 2)) 1} := by
  intro h
  have hy : AngleTorus.mk (Circle.exp (-(π / 2))) 1 ∈ univ \
      (Manifold3.circleSet (longitudeCurve 1) ∪
        Manifold3.circleSet (longitudeCurve (Circle.exp π))) := by
    refine ⟨mem_univ _, ?_⟩
    rw [mem_union, not_or, mem_longitude, mem_longitude]
    constructor <;> intro he <;>
      · have h' : Circle.exp (-(π / 2)) = _ := he
        have h'' := congrArg (fun u : Circle => (u : ℂ).im) h'
        simp [Circle.coe_exp] at h''
  refine h.not_disjoint_of_inter_eq_empty ?_ hy (disjoint_singleton_right.2 fun hw => ?_)
  · refine Set.eq_empty_of_forall_notMem fun q ⟨h1, h2⟩ => ?_
    rw [mem_longitude] at h1 h2
    have h'' := congrArg (fun u : Circle => (u : ℂ).re) (h1.symm.trans h2)
    simp [Circle.coe_exp] at h''
    norm_num at h''
  · have hcont : ContinuousOn (fun q : AngleTorus => if (q.1 : ℂ).im < 0 then (1 : ℤ) else 0)
        (connectedComponentIn (univ \ (Manifold3.circleSet (longitudeCurve 1) ∪
          Manifold3.circleSet (longitudeCurve (Circle.exp π))))
          (AngleTorus.mk (Circle.exp (-(π / 2))) 1)) := by
      intro q hq
      have hq' := (connectedComponentIn_subset _ _ hq).2
      rw [mem_union, not_or, mem_longitude, mem_longitude] at hq'
      have hne : (q.1 : ℂ).im ≠ 0 := by
        intro h0
        have h1 : (q.1 : ℂ).re * (q.1 : ℂ).re = 1 := by
          have := Circle.normSq_coe q.1
          rw [Complex.normSq_apply, h0] at this
          linarith
        rcases mul_self_eq_one_iff.1 h1 with h2 | h2
        · exact hq'.1 (Circle.ext (Complex.ext (by simpa using h2) (by simpa using h0)))
        · exact hq'.2 (Circle.ext (Complex.ext (by simpa [Circle.coe_exp] using h2)
            (by simpa [Circle.coe_exp] using h0)))
      have hc : ContinuousAt (fun q : AngleTorus => (q.1 : ℂ).im) q :=
        (Complex.continuous_im.comp (continuous_subtype_val.comp
          AngleTorus.continuous_fst)).continuousAt
      rcases lt_or_gt_of_ne hne with h0 | h0
      · refine ((continuousAt_const (y := (1 : ℤ))).congr ?_).continuousWithinAt
        filter_upwards [hc.eventually_lt_const h0] with z hz
        rw [if_pos hz]
      · refine ((continuousAt_const (y := (0 : ℤ))).congr ?_).continuousWithinAt
        filter_upwards [hc.eventually_const_lt h0] with z hz
        rw [if_neg hz.not_gt]
    have hconst := isPreconnected_connectedComponentIn.constant hcont hw
      (mem_connectedComponentIn hy)
    simp [AngleTorus.mk, Circle.coe_exp] at hconst

end FloerAnalysis.TorusCircles
