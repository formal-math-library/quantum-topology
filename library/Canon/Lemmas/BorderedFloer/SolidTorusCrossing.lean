/-
The crossing of the standard diagram of the solid torus, with a chart.
-/
import Canon.HeegaardFloer.Hat
import Canon.Lemmas.BorderedFloer.DiagramModels
import Canon.Lemmas.BorderedFloer.TorusDiagrams

/-!
# The crossing of the diagram of the solid torus

The one crossing `(1, -1)` of the standard diagram is a generator and has a crossing chart, the
coordinates of the torus with the two axes exchanged.  Crossing charts are topological, and this
one reverses the orientation.
-/

noncomputable section

open Set HeegaardFloer BorderedFloer.DiagramModels
open scoped Real

namespace BorderedFloer.SolidTorusCrossing

open AnalyticDiagramTest

/-- The crossing. -/
def point : solidTorus.Surface := AngleTorus.mk 1 (Circle.exp π)

/-- The crossing lies on the second arc and on `β`. -/
theorem point_mem : point ∈ range (solidTorus.arc 1) ∧
    point ∈ range (solidTorus.beta ⟨0, Nat.one_pos⟩) :=
  ⟨⟨Circle.exp π, rfl⟩, ⟨1, rfl⟩⟩

/-- A point of the torus on the first arc has second angle one. -/
theorem mem_arc_iff (i : Fin (2 * 1)) (q : solidTorus.Surface) :
    q ∈ range (solidTorus.arc i) ↔ if i = 0 then q.2 = 1 else q.1 = 1 := by
  fin_cases i
  · exact Set.ext_iff.1 (range_horizontal 1) q
  · exact Set.ext_iff.1 (range_vertical 1) q

/-- The crossing is a generator. -/
theorem isGenerator_point : solidTorus.IsGenerator {point} := by
  refine ⟨fun a (ha : a = point) => ?_, fun j => ?_, fun i => i.elim0, fun i => ?_⟩
  · subst ha
    exact ⟨⟨Or.inr (mem_iUnion.2 ⟨1, point_mem.1⟩),
      fun h => exp_pi_ne_one (congrArg Prod.snd (show point = AngleTorus.mk 1 1 from h))⟩,
      mem_iUnion.2 ⟨_, point_mem.2⟩⟩
  · exact ⟨point, ⟨rfl, ⟨1, rfl⟩⟩, fun _ h => h.1⟩
  · exact subsingleton_singleton.anti inter_subset_left

/-- The generator of the crossing. -/
def gen : solidTorus.Generator := ⟨{point}, isGenerator_point⟩

/-- Exchange of the real and imaginary parts. -/
def flip : ℂ ≃ₜ ℂ :=
  Complex.conjLIE.toHomeomorph.trans (Homeomorph.mulLeft₀ Complex.I Complex.I_ne_zero)

theorem flip_apply (z : ℂ) : flip z = ⟨z.im, z.re⟩ := by
  apply Complex.ext <;> simp [flip]

theorem flip_symm_apply (z : ℂ) : flip.symm z = ⟨z.im, z.re⟩ :=
  flip.injective (by rw [flip.apply_symm_apply, flip_apply])

/-- A crossing chart at the crossing: the coordinates of the torus with the two axes exchanged, so
it reverses the orientation and is not holomorphic. -/
def chart : OpenPartialHomeomorph (univ : Set solidTorus.Surface) ℂ :=
  (Homeomorph.Set.univ solidTorus.Surface).transOpenPartialHomeomorph
    ((discChart (AngleTorus.chart point)).transHomeomorph flip)

theorem chart_symm_apply (z : ℂ) :
    ((chart.symm z : (univ : Set solidTorus.Surface)) : solidTorus.Surface) =
      AngleTorus.mk (Circle.exp z.im) (Circle.exp π * Circle.exp z.re) := by
  show (AngleTorus.chart point).symm (flip.symm z) = _
  rw [flip_symm_apply]
  exact congrArg (fun u : Circle => AngleTorus.mk u (Circle.exp π * Circle.exp z.re))
    (one_mul (Circle.exp z.im))

theorem exp_eq_one_iff {t : ℝ} (ht : |t| < 1) : Circle.exp t = 1 ↔ t = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
  rw [abs_lt] at ht
  have := Real.pi_gt_three
  have h1 : (m : ℝ) < 1 := by nlinarith
  have h2 : (-1 : ℝ) < m := by nlinarith
  have h1' : m < 1 := by exact_mod_cast h1
  have h2' : -1 < m := by exact_mod_cast h2
  rw [hm, show m = 0 by omega]
  simp

/-- It is a crossing chart. -/
theorem isCrossingChart : Manifold3.IsCrossingChart univ solidTorus.alphaSet solidTorus.betaSet
    point chart := by
  refine ⟨?_, ?_, fun z hz => ?_⟩
  · ext z
    show z ∈ flip.symm ⁻¹' (discChart (AngleTorus.chart point)).target ↔ _
    rw [(torus_endChart_spec point).2.2.1, mem_preimage, mem_ball_zero_iff, mem_ball_zero_iff,
      flip_symm_apply, Complex.norm_def, Complex.norm_def]
    simp [Complex.normSq_apply, add_comm]
  · rw [chart_symm_apply]
    simp [point]
    rfl
  · rw [chart_symm_apply]
    have hn := mem_ball_zero_iff.1 hz
    have hre := (Complex.abs_re_le_norm z).trans_lt hn
    have him := (Complex.abs_im_le_norm z).trans_lt hn
    have hπ : Circle.exp π * Circle.exp z.re ≠ 1 := fun h => by
      rw [← Circle.exp_add] at h
      obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h
      rw [abs_lt] at hre
      have := Real.pi_gt_three
      have h1 : (m : ℝ) < 1 := by nlinarith
      have h2 : (0 : ℝ) < m := by nlinarith
      have h1' : m < 1 := by exact_mod_cast h1
      have h2' : (0 : ℤ) < m := by exact_mod_cast h2
      omega
    constructor
    · constructor
      · rintro ((h | h) | h)
        · exact absurd (congrArg Prod.snd (h : _ = AngleTorus.mk 1 1)) hπ
        · obtain ⟨i, -⟩ := mem_iUnion.1 h
          exact i.elim0
        · obtain ⟨i, hi⟩ := mem_iUnion.1 h
          have hi := (mem_arc_iff i _).1 hi
          split at hi
          · exact absurd hi hπ
          · exact (exp_eq_one_iff him).1 hi
      · intro h
        refine Or.inr (mem_iUnion.2 ⟨1, (mem_arc_iff 1 _).2 ?_⟩)
        simp [h, AngleTorus.mk]
    · constructor
      · intro h
        obtain ⟨j, hj⟩ := mem_iUnion.1 h
        have e : Circle.exp π * Circle.exp z.re = Circle.exp π :=
          (Set.ext_iff.1 (range_horizontal (Circle.exp π)) _).1 hj
        exact (exp_eq_one_iff hre).1 (mul_eq_left.1 e)
      · intro h
        refine mem_iUnion.2 ⟨⟨0, Nat.one_pos⟩, ?_⟩
        refine (Set.ext_iff.1 (range_horizontal (Circle.exp π)) _).2 ?_
        show Circle.exp π * Circle.exp z.re = Circle.exp π
        simp [h]

/-- Each corner is inhabited. -/
theorem exists_corners : ∃ q : ZMod 4 → solidTorus.Surface, ∀ j, q j ∈ cornerSet chart j := by
  refine ⟨fun j => ((chart.symm ((1 / 4 + Complex.I / 4) * Complex.I ^ j.val) :
    (univ : Set solidTorus.Surface)) : solidTorus.Surface), fun j => ⟨_, ?_, rfl⟩⟩
  have e : (1 / 4 + Complex.I / 4) * Complex.I ^ j.val * (-Complex.I) ^ j.val =
      1 / 4 + Complex.I / 4 := by
    rw [mul_assoc, ← mul_pow]
    simp
  refine ⟨?_, by rw [e]; simp, by rw [e]; simp⟩
  rw [norm_mul, norm_pow, Complex.norm_I, one_pow, mul_one]
  exact (norm_add_le _ _).trans_lt (by norm_num)

end BorderedFloer.SolidTorusCrossing
