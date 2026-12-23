/-
The winding function of the core of the standard solid torus along the curves at the other
slots of a node, and along the meridian of the other solid torus of the edge.
-/
import Canon.Clasper.Graph
import Canon.Lemmas.Topology.CircleDegree
import Canon.Lemmas.Clasper.CoreLinking
import Canon.Lemmas.Clasper.ClaspSweep
import Canon.Lemmas.Clasper.StdTube
import Canon.Lemmas.Clasper.CoreWinding

/-!
# The winding around a core along the curves of the other slots

The three cores at a node of the standard model of a graph clasper form Borromean rings: any
two of them are unlinked.  Accordingly the winding function `Clasper.coreWinding` of the core at
one slot has degree `0` along the parallel and along the meridian of the solid torus at another
slot.  It also has degree `0` along the meridian of the other solid torus of its edge.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Clasper

/-- The winding function of the core at a slot has degree `0` along the parallel of the solid
torus at another slot of a node. -/
theorem degree_coreWinding_slotRot_parallel {n : Fin 3} (hn : n ≠ 0) (f : C(Circle, Circle))
    (hf : ∀ z : Circle, f z = coreWinding (slotRot n (stdTube ((z : ℂ).arg, 1)))) :
    Circle.degree f = 0 := by
  -- the core at the slot `n`, as a curve on the circle
  have hγ : Continuous fun z : Circle => slotRot n (stdTube ((z : ℂ).arg, 0)) :=
    (contDiff_slotRot n).continuous.comp'
      (continuous_stdTube_arg continuous_id continuous_const)
  have hmiss : ∀ (z : Circle) (t : ℝ) {w : ℂ}, ‖w‖ ≤ 2 →
      slotRot n (stdTube ((z : ℂ).arg, w)) ≠ stdTube (t, 0) := fun z t w hw h => by
    rw [← slotRot_zero_apply (stdTube (t, 0))] at h
    exact slotRot_stdTube_ne_of_ne hn _ _ hw (by simp) h
  let g : C(Circle, Circle) := ⟨fun z => coreWinding (slotRot n (stdTube ((z : ℂ).arg, 0))),
    continuousOn_coreWinding.comp_continuous hγ fun z t => hmiss z t (by simp)⟩
  -- the parallel moves to the core inside the solid torus at the slot `n`
  have hA : Circle.degree f = Circle.degree g := by
    have hH : Continuous fun x : ℝ × Circle =>
        slotRot n (stdTube ((x.2 : ℂ).arg, ((1 - x.1 : ℝ) : ℂ))) :=
      (contDiff_slotRot n).continuous.comp'
        (continuous_stdTube_arg continuous_snd (by fun_prop))
    refine degree_coreWinding_eq_of_family hH (fun u hu z t => hmiss z t ?_) f g
      (fun z => by simp [hf]) (fun z => by simp [g])
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hu.1, hu.2]
  -- the core at the slot `n` passes on one side of the core at the slot `0`
  obtain ⟨c, hc, hcross⟩ : ∃ c : ℝ, |c| = 3 / 8 ∧ ∀ (z : Circle) (t : ℝ),
      (slotRot n (stdTube ((z : ℂ).arg, 0))).2 = (stdTube (t, 0)).2 →
        ∀ u ∈ Set.Icc (0 : ℝ) 1,
          (1 - u) * (stdTube ((z : ℂ).arg, 0)).1 + u * c ≠ (stdTube (t, 0)).1 := by
    rcases slotDir_eq_mul_of_ne (Ne.symm hn) with h | h
    · refine ⟨-(3 / 8), by norm_num, fun z t hz u hu => ?_⟩
      have h1 := slotRot_stdTube_core_height h (t := t) (t' := (z : ℂ).arg)
        (by rw [slotRot_zero_apply]; exact hz.symm)
      nlinarith [hu.1, hu.2, h1.1, h1.2]
    · have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      have hω : (⟨-1 / 2, -(Real.sqrt 3 / 2)⟩ : ℂ) * ⟨-1 / 2, Real.sqrt 3 / 2⟩ = 1 := by
        apply Complex.ext
        · simp
          nlinarith
        · simp
          ring
      have h' : slotDir 0 = slotDir n * ⟨-1 / 2, Real.sqrt 3 / 2⟩ := by
        rw [h, mul_assoc, hω, mul_one]
      refine ⟨3 / 8, by norm_num, fun z t hz u hu => ?_⟩
      have h1 := slotRot_stdTube_core_height h' (t := (z : ℂ).arg) (t' := t)
        (by rw [slotRot_zero_apply]; exact hz)
      nlinarith [hu.1, hu.2, h1.1, h1.2]
  -- its heights move to the constant `c`, where the winding function is `1`
  have hB : Circle.degree g = Circle.degree (ContinuousMap.const Circle 1) := by
    have hH : Continuous fun x : ℝ × Circle =>
        ((1 - x.1) * (slotRot n (stdTube ((x.2 : ℂ).arg, 0))).1 + x.1 * c,
          (slotRot n (stdTube ((x.2 : ℂ).arg, 0))).2) := by
      have h1 : Continuous fun x : ℝ × Circle => slotRot n (stdTube ((x.2 : ℂ).arg, 0)) :=
        hγ.comp continuous_snd
      exact (((continuous_const.sub continuous_fst).mul (continuous_fst.comp h1)).add
        (continuous_fst.mul continuous_const)).prodMk (continuous_snd.comp h1)
    refine degree_coreWinding_eq_of_family hH (fun u hu z t h => ?_) g
      (ContinuousMap.const Circle 1) (fun z => by simp [g]) (fun z => ?_)
    · have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact hcross z t h2 u hu h1
    · rw [ContinuousMap.const_apply]
      refine (coreWinding_eq_one fun h => ?_).symm
      have h2 := h.2
      simp only [sub_self, zero_mul, zero_add, one_mul] at h2
      rw [hc] at h2
      exact lt_irrefl _ h2
  rw [hA, hB, Circle.degree_const]

/-- The winding function of the core at a slot has degree `0` along the meridian of the solid
torus at another slot of a node. -/
theorem degree_coreWinding_slotRot_meridian {n : Fin 3} (hn : n ≠ 0) (f : C(Circle, Circle))
    (hf : ∀ z : Circle, f z = coreWinding (slotRot n (stdTube (0, z)))) :
    Circle.degree f = 0 := by
  have hre : (slotDir n).re = -1 / 2 := by
    rw [slotDir_eq_cases]
    fin_cases n
    · exact absurd rfl hn
    · simp
    · simp
  have h1 : ∀ z : Circle, coreWinding (slotRot n (stdTube (0, z))) = 1 := fun z => by
    refine coreWinding_eq_one fun h => ?_
    have hz := abs_le.1 ((Complex.abs_re_le_norm (z : ℂ)).trans (Circle.norm_coe z).le)
    have h2 : ((slotRot n (stdTube (0, z))).2 - 1).re = -(3 + (z : ℂ).re / 20) / 2 - 1 := by
      simp [slotRot, stdTube, hre]
      ring
    have h3 := Complex.abs_re_le_norm ((slotRot n (stdTube (0, z))).2 - 1)
    rw [h2, abs_of_neg (by linarith)] at h3
    linarith [h.1]
  have hf1 : f = ContinuousMap.const Circle 1 := ContinuousMap.ext fun z => by
    rw [hf, h1, ContinuousMap.const_apply]
  rw [hf1, Circle.degree_const]

/-- The winding function of the core has degree `0` along the meridian of the other solid torus
of the edge. -/
theorem degree_coreWinding_stdFlip_meridian (b : Bool) (f : C(Circle, Circle))
    (hf : ∀ z : Circle, f z = coreWinding (stdFlip b (stdTube (0, z)))) :
    Circle.degree f = 0 := by
  have hflip : Continuous (stdFlip b) := by
    cases b
    · have h : stdFlip false = fun p : ℝ × ℂ => (p.1, 26 / 5 - p.2) :=
        funext fun p => by simp [stdFlip]
      rw [h]
      fun_prop
    · have h : stdFlip true = fun p : ℝ × ℂ => (-p.1, 26 / 5 - (starRingEnd ℂ) p.2) :=
        funext fun p => by simp [stdFlip]
      rw [h]
      fun_prop
  have hH : Continuous fun x : ℝ × Circle =>
      stdFlip b (stdTube (0, ((1 - x.1 : ℝ) : ℂ) * (x.2 : ℂ))) :=
    hflip.comp' (contDiff_stdTube.continuous.comp' (by fun_prop))
  have h := degree_coreWinding_eq_of_family hH (fun u hu z t h => by
      refine stdTube_ne_stdFlip_stdTube b t 0 (w := 0) (w' := ((1 - u : ℝ) : ℂ) * (z : ℂ))
        (by simp) ?_ h.symm
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hu.1, hu.2]) f
    (ContinuousMap.const Circle (coreWinding (stdFlip b (stdTube (0, 0)))))
    (fun z => by simp [hf]) (fun z => by simp)
  rw [h, Circle.degree_const]

end Clasper
