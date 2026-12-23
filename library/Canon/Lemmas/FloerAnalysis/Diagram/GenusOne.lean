/-
Isotopies between diagrams of genus one on the torus of two angles.
-/
import Canon.FloerAnalysis.Moves
import Canon.Lemmas.FloerAnalysis.Diagram.GenusOneDiagrams

/-!
# Isotopies of genus one pointed diagrams

* `FloerAnalysis.GenusOneDiagrams.isIsotopic_crossDiagram`: the upper circle of the diagram of the
  unknot slides from `π` to `3π / 4` off the two basepoints.
* `FloerAnalysis.GenusOneDiagrams.isIsotopic_bigonDiagram`: the admissible diagram is isotopic to
  the inadmissible one.
-/

open scoped Manifold ContDiff Real Topology
open Set HeegaardFloer

namespace FloerAnalysis.GenusOneDiagrams

open PointedDiagram TorusCircles TorusCross

/-- The upper circle of the diagram of the unknot can be translated to the angle `3π/4` without
meeting a basepoint. -/
theorem isIsotopic_crossDiagram :
    (crossDiagram π exp_pi_ne_one).IsIsotopic {secondPoint}
      (crossDiagram (3 * π / 4) exp_three_quarters_ne_one) {secondPoint} := by
  have hπ := Real.pi_pos
  refine ⟨Diffeomorph.refl 𝓘(ℂ) AngleTorus ∞, image_id _, image_id _, ?_, ?_⟩
  · refine ⟨fun i p => meridianCurve (Circle.exp π) i p.2,
      fun i => (isSmoothEmbedding_meridianCurve _ i).contMDiff.comp contMDiff_snd, rfl, rfl,
      fun t _ => ⟨fun i => ⟨isSmoothEmbedding_meridianCurve _ i, ?_⟩,
        fun i j h => absurd (Subsingleton.elim i j) h⟩⟩
    rw [disjoint_left]
    rintro _ ⟨u, rfl⟩ (⟨m, hm⟩ | hm)
    · have h' := congrArg (fun q : AngleTorus => (q.2 : ℂ).im) hm
      simp [meridianCurve, AngleTorus.mk, Circle.coe_exp] at h'
    · have h' := congrArg (fun q : AngleTorus => (q.2 : ℂ).re) (mem_singleton_iff.1 hm)
      simp [meridianCurve, secondPoint, AngleTorus.mk, Circle.coe_exp] at h'
      linarith
  · set g : ℝ → ℝ := fun t => π * (1 - t / 4) with hg
    refine ⟨fun i p => graph (fun _ => g p.1) i p.2,
      fun i => contMDiff_graph_family (g := fun p => g p.1)
        (contDiff_const.mul (contDiff_const.sub (contDiff_fst.div_const _))) i, ?_, ?_,
      fun t ht => ⟨fun i => ⟨isSmoothEmbedding_graph (g := fun _ => g t) contDiff_const i, ?_⟩,
        fun i j h => absurd (Subsingleton.elim i j) h⟩⟩
    · have : g 0 = π := by simp [hg]
      simp only [this]
      rfl
    · have : g 1 = 3 * π / 4 := by rw [hg]; ring
      simp only [this]
      rfl
    · rw [disjoint_left]
      have h1 : 3 * π / 4 ≤ g t := by rw [hg]; nlinarith [ht.2]
      have h2 : g t ≤ π := by rw [hg]; nlinarith [ht.1]
      rintro _ ⟨u, rfl⟩ (⟨m, hm⟩ | hm)
      · exact exp_ne_exp (x := g t) (y := 0) (by linarith)
          (by rw [sub_zero, abs_of_pos (by linarith)]; linarith)
          (by rw [Circle.exp_zero]; exact (congrArg Prod.fst hm).symm)
      · exact exp_ne_exp (x := g t) (y := π / 2) (by linarith)
          (by rw [abs_of_pos (by linarith)]; linarith)
          (congrArg Prod.fst (mem_singleton_iff.1 hm))

/-- The admissible diagram is isotopic to the parallel one: the circle `x = sin y` straightens
and slides down to `x = -π`, away from the basepoint. -/
theorem isIsotopic_bigonDiagram :
    bigonDiagram.IsIsotopic ∅ parallelDiagram ∅ := by
  have hπ := Real.pi_pos
  have h3 := Real.pi_gt_three
  refine ⟨Diffeomorph.refl 𝓘(ℂ) AngleTorus ∞, image_id _, image_id _, ?_, ?_⟩
  · refine ⟨fun i p => longitudeCurve 1 i p.2,
      fun i => (isSmoothEmbedding_longitudeCurve _ i).contMDiff.comp contMDiff_snd, rfl, rfl,
      fun t _ => ⟨fun i => ⟨isSmoothEmbedding_longitudeCurve _ i, ?_⟩,
        fun i j h => absurd (Subsingleton.elim i j) h⟩⟩
    rw [disjoint_left]
    rintro _ ⟨u, rfl⟩ (⟨m, hm⟩ | hm)
    · exact secondPoint_ne_one (congrArg Prod.fst hm)
    · exact hm
  · set g : ℝ × ℂ → ℝ := fun p => -π * p.1 + (1 - p.1) * p.2.im with hg
    have hgd : ContDiff ℝ ∞ g :=
      (contDiff_const.mul contDiff_fst).add
        ((contDiff_const.sub contDiff_fst).mul (Complex.imCLM.contDiff.comp contDiff_snd))
    refine ⟨fun i p => graph (fun q => g (p.1, q)) i p.2,
      fun i => contMDiff_graph_family hgd i, ?_, ?_,
      fun t ht => ⟨fun i => ⟨isSmoothEmbedding_graph (g := fun q => g (t, q))
        (hgd.comp (contDiff_const.prodMk contDiff_id)) i, ?_⟩,
        fun i j h => absurd (Subsingleton.elim i j) h⟩⟩
    · simp only [hg, mul_zero, zero_add, sub_zero, one_mul]
      rfl
    · have he : Circle.exp (-π) = Circle.exp π := Circle.exp_eq_exp.2 ⟨-1, by push_cast; ring⟩
      simp only [hg, mul_one, sub_self, zero_mul, add_zero, graph, he]
      rfl
    · rw [disjoint_left]
      rintro _ ⟨u, rfl⟩ (⟨m, hm⟩ | hm)
      · have hu := abs_le.1 ((Complex.abs_im_le_norm (u : ℂ)).trans_eq (Circle.norm_coe u))
        have h1 : g (t, (u : ℂ)) ≤ 1 := by rw [hg]; nlinarith [ht.1, ht.2, hu.2]
        have h2 : -π ≤ g (t, (u : ℂ)) := by rw [hg]; nlinarith [ht.1, ht.2, hu.1]
        exact exp_ne_exp (x := π / 2) (y := g (t, (u : ℂ))) (by linarith)
          (by rw [abs_of_pos (by linarith)]; linarith) (congrArg Prod.fst hm)
      · exact hm

end FloerAnalysis.GenusOneDiagrams
