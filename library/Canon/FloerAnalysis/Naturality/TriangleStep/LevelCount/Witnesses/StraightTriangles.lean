/-
The holomorphic triangles of the three straight circles of the torus.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep.LevelCount.Witnesses.RightTriangle
import Canon.Lemmas.FloerTheory.TriangleStepTests.FingerTriangle.Points
import Canon.Lemmas.FloerAnalysis.HS.TriangleProduct
import Canon.Lemmas.FloerAnalysis.Triangle.ScaledTriangle

/-!
# Straight triangles are rigid

For the complex structure each class of triangles of the three straight circles of the torus has
one holomorphic triangle: the conformal map onto the right triangle, enlarged and projected.  Two
lifts of triangles of one class have their edges in the same lines, so the fourth power of their
difference is real on the circle.

## Main results

* `FloerAnalysis.ScaledTriangle.exists_triangleModuli_eq`: one holomorphic triangle in each class.
* `FloerAnalysis.ScaledTriangle.natCast_ncard_eq_zero`: over all classes they come in pairs.
-/

open scoped Manifold Real Topology
open Set Metric Complex HeegaardFloer HeegaardFloer.AngleTorus HeegaardFloer.PlaneModel
open FloerTheory.FingerTriangle FloerAnalysis.TriangleModel

noncomputable section

namespace FloerAnalysis.ScaledTriangle

/-- Two lifts that are holomorphic inside and have their edges in the same lines are equal. -/
theorem eq_of_hasStraightEdges {c : ℝ} {L L' : C(closedBall (0 : ℂ) 1, ℂ)}
    (h : HasStraightEdges c L) (h' : HasStraightEdges c L')
    (hd : DifferentiableOn ℂ (diskExtension L) (ball 0 1))
    (hd' : DifferentiableOn ℂ (diskExtension L') (ball 0 1)) : L = L' := by
  obtain ⟨a, b, s⟩ := h
  obtain ⟨a', b', s'⟩ := h'
  set f : ℂ → ℂ := fun z => diskExtension L z - diskExtension L' z with hf
  have hval : ∀ {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1), f z = L ⟨z, hz⟩ - L' ⟨z, hz⟩ :=
    fun hz => by rw [hf]; simp only [diskExtension_of_mem _ hz]
  have key := eqOn_const_of_im_eq_zero_of_norm_eq_one (f := fun z => f z ^ 4)
    (((continuousOn_diskExtension L).sub (continuousOn_diskExtension L')).pow 4)
    ((hd.sub hd').pow 4) fun z hz => by
      have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
      rw [hval hz', show ∀ w : ℂ, (w ^ 4).im = 4 * w.re * w.im * (w.re - w.im) * (w.re + w.im) from
        fun w => by simp [pow_succ]; ring, sub_re, sub_im]
      rcases le_total 0 z.re with hre | hre
      · rw [a ⟨z, hz'⟩ hz hre, a' ⟨z, hz'⟩ hz hre]
        ring
      rcases le_total z.im 0 with him | him
      · rw [b ⟨z, hz'⟩ hz hre him, b' ⟨z, hz'⟩ hz hre him]
        ring
      · have e := (s ⟨z, hz'⟩ hz hre him).trans (s' ⟨z, hz'⟩ hz hre him).symm
        rw [show (L ⟨z, hz'⟩).re - (L' ⟨z, hz'⟩).re + ((L ⟨z, hz'⟩).im - (L' ⟨z, hz'⟩).im) = 0 by
          linarith, mul_zero]
  have hI : (-Complex.I : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  have hfI : f (-Complex.I) = 0 := by
    rw [hval hI]
    refine Complex.ext ?_ ?_
    · rw [sub_re, b _ (by simp) (by simp) (by simp), b' _ (by simp) (by simp) (by simp), sub_self,
        zero_re]
    · rw [sub_im, a _ (by simp) (by simp), a' _ (by simp) (by simp), sub_self, zero_im]
  have h0 : f 0 ^ 4 = 0 := by
    have := key _ hI
    simpa [hfI] using this.symm
  refine ContinuousMap.ext fun z => sub_eq_zero.1 ?_
  have := key z z.2
  rw [h0, hval z.2] at this
  simpa using this

/-- **One triangle in each class**: for the complex structure there is exactly one holomorphic
triangle in each class of triangles of the three straight circles. -/
theorem exists_triangleModuli_eq (m : ℤ) : ∃ u, triangleModuli 𝓘(ℝ, Fin 1 → ℂ)
    (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) (scaledClass m) = {u} := by
  obtain ⟨Ψ, hc, hd, -, -, -, hs⟩ := RightTriangle.exists_conformal_rightTriangle
  obtain ⟨u, hu, hol⟩ := exists_productDisc (S := AngleTorus)
    (Ψ := fun _ : Fin 1 => fun z => proj (scale m * Ψ z))
    (fun _ => continuous_proj.comp_continuousOn (continuousOn_const.mul hc))
    fun _ z hz => ((contMDiff_proj (scale m * Ψ z)).mdifferentiableAt (by simp)).comp z
      (mdifferentiableAt_iff_differentiableAt.2
        ((hd.differentiableAt (isOpen_ball.mem_nhds hz)).const_mul _))
  let L : C(closedBall (0 : ℂ) 1, ℂ) := ⟨fun z => scale m * Ψ z,
    continuous_const.mul (continuousOn_iff_continuous_domRestrict.1 hc)⟩
  have hL : HasStraightEdges (scale m) L := by
    refine ⟨fun z hz h => ?_, fun z hz h hi => ?_, fun z hz h hi => ?_⟩
    · show (scale m * Ψ z : ℂ).im = 0
      rw [im_ofReal_mul, (hs z hz).1 h, mul_zero]
    · show (scale m * Ψ z : ℂ).re = 0
      rw [re_ofReal_mul, (hs z hz).2.2 h hi, mul_zero]
    · show (scale m * Ψ z : ℂ).re + (scale m * Ψ z : ℂ).im = scale m
      rw [re_ofReal_mul, im_ofReal_mul, ← mul_add, (hs z hz).2.1 h hi, mul_one]
  have hLd : DifferentiableOn ℂ (diskExtension L) (ball 0 1) :=
    (hd.const_mul (scale m : ℂ)).congr fun z hz =>
      diskExtension_of_mem L (ball_subset_closedBall hz)
  have hW := isWhitneyTriangle_of_hasStraightEdges hL (U := u) hu
  refine ⟨u, eq_singleton_iff_unique_mem.2 ⟨⟨hW, mk_eq_scaledClass hL hW hu, hol.1, hol.2⟩, ?_⟩⟩
  rintro u' ⟨h', hcl, hs', he'⟩
  obtain ⟨m', L', hL', hu'⟩ := exists_straight_lift h'
  obtain rfl : m' = m := scaledClass_injective ((mk_eq_scaledClass hL' h' hu').symm.trans hcl)
  have := eq_of_hasStraightEdges hL' hL
    (differentiableOn_lift ⟨hs', he'⟩ fun z => by rw [hu']; exact (coord_single _).symm) hLd
  exact ContinuousMap.ext fun z => by rw [hu', this]; exact (hu z).symm

/-- The `m`-th triangle covers the basepoint `m (m + 1) / 2` times. -/
theorem isTriangleMultiplicity_basepoint_iff (m k : ℤ) :
    IsTriangleMultiplicity TorusTriple.basepoint (scaledClass m) k ↔ 2 * k = m * (m + 1) := by
  rw [isTriangleMultiplicity_iff m TorusTriple.basepoint_mem, ← (two_mul_regionCount m).2.1]
  omega

/-- The holomorphic triangles with a given multiplicity at the basepoint come in pairs, the `m`-th
with the one of `-1 - m`. -/
theorem natCast_ncard_eq_zero (n : ℤ) : (({u | ∃ ψ : TriangleClass (torus (range ∘ curveA))
      (torus (range ∘ curveB)) (torus (range ∘ curveC)) (torusPt 0) (torusPt (π * Complex.I))
      (torusPt π),
    (∀ μ, IsTriangleIndex (range ∘ curveA) (range ∘ curveB) (range ∘ curveC) ψ μ ↔ μ = 0) ∧
      (∀ k, IsTriangleMultiplicity TorusTriple.basepoint ψ k ↔ k = n) ∧
        u ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ)
          (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) ψ} :
    Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)).ncard : ZMod 2) = 0 := by
  have hm := isTriangleMultiplicity_basepoint_iff
  by_cases h : ∃ m : ℤ, 2 * n = m * (m + 1)
  · obtain ⟨m, h⟩ := h
    obtain ⟨u, hu⟩ := exists_triangleModuli_eq m
    obtain ⟨u', hu'⟩ := exists_triangleModuli_eq (-1 - m)
    have hne : u ≠ u' := by
      rintro rfl
      obtain ⟨_, h₁, -⟩ := hu.symm.subset (mem_singleton u)
      obtain ⟨_, h₂, -⟩ := hu'.symm.subset (mem_singleton u)
      have := scaledClass_injective (h₁.symm.trans h₂)
      omega
    convert (show ((2 : ℕ) : ZMod 2) = 0 from rfl)
    convert Set.ncard_pair hne using 2
    ext w
    constructor
    · rintro ⟨ψ, -, hk, hw⟩
      obtain ⟨m', rfl⟩ := exists_eq_scaledClass ψ
      have h' := (hm m' n).1 ((hk n).2 rfl)
      have : (m' - m) * (m' + m + 1) = 0 := by linear_combination h - h'
      rcases mul_eq_zero.1 this with e | e
      · exact Or.inl (hu.subset (by rwa [show m = m' by omega]))
      · exact Or.inr (hu'.subset (by rwa [show -1 - m = m' by omega]))
    · rintro (rfl | rfl)
      · exact ⟨_, isTriangleIndex_iff m, fun k => (hm m k).trans (by omega), hu ▸ rfl⟩
      · refine ⟨_, isTriangleIndex_iff (-1 - m), fun k => (hm _ k).trans ?_, hu' ▸ rfl⟩
        rw [show (-1 - m) * (-1 - m + 1) = 2 * n by linear_combination -h]
        omega
  · convert Nat.cast_zero (R := ZMod 2)
    refine (congrArg Set.ncard (Set.eq_empty_of_forall_notMem ?_)).trans (ncard_empty _)
    rintro w ⟨ψ, -, hk, -⟩
    obtain ⟨m, rfl⟩ := exists_eq_scaledClass ψ
    exact h ⟨m, (hm m n).1 ((hk n).2 rfl)⟩

end FloerAnalysis.ScaledTriangle

end
