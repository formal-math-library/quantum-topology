/-
A bent arc parallel to the unit arc.
-/
import Canon.Lemmas.CurveDiagram.MarkedPlanes

/-!
# A bent arc parallel to the unit arc

In the plane `ℂ` with the two marked points `0` and `1`, the unit arc is the segment from `0` to
`1`. The bent arc `t ↦ t + t (1 - t) i` joins the same two marks along a parabola. It is another
diagram, it meets the unit arc at the two marks only, and it is ambient isotopic to the unit arc:
the shears `z ↦ z + s x (1 - x) i`, with `x` the real part of `z`, fix the two marks and move the
unit arc to the bent arc. So the two arcs are one curve of the marked plane up to ambient
isotopy, and they cannot both belong to an integer lamination.

* `CurveDiagram.bentArc` : the bent arc, a curve diagram.
* `CurveDiagram.bendShear` : the shear `z ↦ z + s x (1 - x) i`, a homeomorphism of the plane.
* `CurveDiagram.ambientIsotopic_unitArc_bentArc` : the unit arc is ambient isotopic to the bent
  arc.
* `CurveDiagram.unitArc_ne_bentArc`, `CurveDiagram.support_unitArc_inter_bentArc` : the two
  diagrams are distinct and meet at the marks `0` and `1` only.
-/

open Set Topology Complex
open scoped Manifold ContDiff

namespace CurveDiagram

/-! ### The bent arc -/

/-- The parabola `t ↦ t + t (1 - t) i` through `0` and `1`. -/
noncomputable def bentPath (t : ℝ) : ℂ := (t : ℂ) + ((t * (1 - t) : ℝ) : ℂ) * I

/-- The real part of a point of the parabola is its parameter. -/
theorem bentPath_re (t : ℝ) : (bentPath t).re = t := by simp [bentPath]

/-- The imaginary part of a point of the parabola. -/
theorem bentPath_im (t : ℝ) : (bentPath t).im = t * (1 - t) := by simp [bentPath]

/-- The parabola is injective. -/
theorem bentPath_injective {s t : ℝ} (h : bentPath s = bentPath t) : s = t := by
  rw [← bentPath_re s, h, bentPath_re]

/-- The parabola is smooth. -/
theorem contDiff_bentPath : ContDiff ℝ ∞ bentPath :=
  ofRealCLM.contDiff.add
    ((ofRealCLM.contDiff.comp (contDiff_id.mul (contDiff_const.sub contDiff_id))).mul
      contDiff_const)

/-- The velocity of the parabola at the parameter `t` is `1 + (1 - 2t) i`. -/
theorem mfderiv_bentPath (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) bentPath t (1 : ℝ) = ((1 : ℂ) + ((1 - 2 * t : ℝ) : ℂ) * I : ℂ) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t * (1 - t)) (1 - 2 * t) t :=
    ((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)).congr_deriv (by simp only [id]; ring)
  have h : HasDerivAt bentPath ((1 : ℂ) + ((1 - 2 * t : ℝ) : ℂ) * I) t := by
    have h2 := ((hasDerivAt_id t).ofReal_comp).add (h1.ofReal_comp.mul_const I)
    simp only [id, ofReal_one] at h2
    exact h2
  rw [mfderiv_eq_fderiv, h.hasFDerivAt.fderiv]
  exact one_smul ℝ _

/-- The bent arc: the parabola `t ↦ t + t (1 - t) i` from the mark `0` to the mark `1` of the
plane `ℂ` with the two marked points `0` and `1`. -/
noncomputable def bentArc : CurveDiagram 𝓘(ℝ, ℂ) ℂ ({0, 1} : Finset ℂ) where
  nA := 1
  nL := 0
  path _ t := bentPath t
  contMDiffOn _ := contDiff_bentPath.contMDiff.contMDiffOn
  mfderivWithin_ne_zero c s hs := by
    rcases c with i | j
    swap
    · exact j.elim0
    intro h
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
      (uniqueDiffOn_Icc_zero_one s hs).uniqueMDiffWithinAt
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) bentPath s :=
      contDiff_bentPath.contMDiff.mdifferentiableAt (by simp)
    have h1 := mfderiv_bentPath s
    rw [← mfderivWithin_eq_mfderiv hu hd] at h1
    change mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) bentPath (Icc 0 1) s = 0 at h
    rw [h] at h1
    have h2 : (0 : ℂ).re = ((1 : ℂ) + ((1 - 2 * s : ℝ) : ℂ) * I).re := congrArg re h1
    simp at h2
  periodic j := j.elim0
  end_mem _ := by simp [bentPath]
  notMem c s hs := by
    rcases c with i | j
    swap
    · exact j.elim0
    have h0 : (0 : ℝ) < s := hs.1
    have h1 : s < 1 := hs.2
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty, empty_union]
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff, not_or]
    refine ⟨fun h ↦ h0.ne' ?_, fun h ↦ h1.ne ?_⟩
    · rw [← bentPath_re s, h, zero_re]
    · rw [← bentPath_re s, h, one_re]
  simple x y _ _ _ _ hxy _ := Or.inl (eq_of_snd_eq_of_arc x y (bentPath_injective hxy))
  transverse x y _ _ hne hxy := absurd (eq_of_snd_eq_of_arc x y (bentPath_injective hxy)) hne
  doublePoints_finite := finite_empty.subset fun _ ⟨x, y, hne, _, _, hx, hy⟩ ↦
    hne (eq_of_snd_eq_of_arc x y (bentPath_injective (hx.trans hy.symm)))

/-- The bent arc has one component, an arc. -/
theorem connected_bentArc : bentArc.Connected := rfl

/-- The bent arc covers the part of the parabola `y = x (1 - x)` over the segment `[0, 1]`. -/
theorem mem_support_bentArc (z : ℂ) :
    z ∈ bentArc.support ↔ z.im = z.re * (1 - z.re) ∧ 0 ≤ z.re ∧ z.re ≤ 1 := by
  simp only [support, mem_iUnion, mem_image]
  constructor
  · rintro ⟨c, t, ht, rfl⟩
    rcases c with i | j
    swap
    · exact j.elim0
    change (bentPath t).im = (bentPath t).re * (1 - (bentPath t).re) ∧ 0 ≤ (bentPath t).re ∧
      (bentPath t).re ≤ 1
    rw [bentPath_re, bentPath_im]
    exact ⟨rfl, ht.1, ht.2⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨.inl (0 : Fin 1), z.re, ⟨h2, h3⟩, ?_⟩
    change bentPath z.re = z
    exact Complex.ext (bentPath_re _) (by rw [bentPath_im, h1])

/-- The bent arc has no crossing. -/
theorem cross_bentArc : bentArc.cross = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨x, y, hne, _, _, hx, hy⟩ ↦
    hne (eq_of_snd_eq_of_arc x y (bentPath_injective (hx.trans hy.symm)))

/-- The unit arc and the bent arc meet at the two marks `0` and `1` only. -/
theorem support_unitArc_inter_bentArc : unitArc.support ∩ bentArc.support = {0, 1} := by
  ext z
  rw [mem_inter_iff, mem_support_unitArc, mem_support_bentArc, mem_insert_iff,
    mem_singleton_iff]
  constructor
  · rintro ⟨⟨h1, -, -⟩, h2, -, -⟩
    rw [h1] at h2
    rcases mul_eq_zero.1 h2.symm with h | h
    · exact Or.inl (Complex.ext h h1)
    · exact Or.inr (Complex.ext (by rw [one_re]; linarith) h1)
  · rintro (rfl | rfl) <;> simp

/-- The unit arc and the bent arc are two different diagrams: the point `1 / 2 + i / 4` lies on
the bent arc and not on the unit arc. -/
theorem unitArc_ne_bentArc : unitArc ≠ bentArc := fun h ↦ by
  have h1 : bentPath (1 / 2) ∈ bentArc.support :=
    (mem_support_bentArc _).2 (by rw [bentPath_re, bentPath_im]; norm_num)
  rw [← h, mem_support_unitArc, bentPath_im] at h1
  norm_num at h1

/-! ### The isotopy -/

/-- The shear `z ↦ z + s x (1 - x) i` of the plane, where `x` is the real part of `z`: a
homeomorphism which keeps the real part of every point and fixes the points `0` and `1`. -/
noncomputable def bendShear (s : ℝ) : ℂ ≃ₜ ℂ where
  toFun z := z + ((s * (z.re * (1 - z.re)) : ℝ) : ℂ) * I
  invFun z := z - ((s * (z.re * (1 - z.re)) : ℝ) : ℂ) * I
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- The value of the shear. -/
theorem bendShear_apply (s : ℝ) (z : ℂ) :
    bendShear s z = z + ((s * (z.re * (1 - z.re)) : ℝ) : ℂ) * I := rfl

/-- The unit arc is ambient isotopic to the bent arc: the shears `z ↦ z + s x (1 - x) i`,
`0 ≤ s ≤ 1`, fix the marks `0` and `1`, and the last one maps the point `t` of the unit arc to
the point `t + t (1 - t) i` of the bent arc. -/
theorem ambientIsotopic_unitArc_bentArc : unitArc.AmbientIsotopic bentArc := by
  refine ⟨fun s ↦ bendShear s, ?_, ?_, ?_, Equiv.refl _, Equiv.refl _, fun c ↦ ?_⟩
  · simp only [bendShear_apply]
    fun_prop
  · ext z
    simp [bendShear_apply]
  · intro s x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [bendShear_apply]
  · rcases c with i | j
    swap
    · exact j.elim0
    refine ⟨Homeomorph.refl ℝ, image_id _, fun h ↦ by simp at h, fun t _ ↦ ?_⟩
    change bendShear 1 ((0 + t * (1 - 0) : ℝ) : ℂ) = bentPath t
    simp [bendShear_apply, bentPath]

end CurveDiagram
