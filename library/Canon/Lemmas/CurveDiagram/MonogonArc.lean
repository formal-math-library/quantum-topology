/-
A monogon in the plane with one marked point.
-/
import Canon.Lemmas.CurveDiagram.KinkedArc

/-!
# A monogon in the plane

* `CurveDiagram.PlaneLoop.toArcDiagram` : a closed curve in the plane run once, as a curve
  diagram with one arc from the marked point where it starts back to this point.
* `CurveDiagram.monogonArc` : the circle `s ↦ 1 + exp (2πis)` run once from the marked point
  `2` of the plane back to it: an arc which bounds a disc without marked points, a monogon.
* `CurveDiagram.mem_support_monogonArc`, `CurveDiagram.cross_monogonArc` : it covers the circle
  with centre `1` and radius `1` and has no crossing.
-/

open Set Topology
open scoped Manifold ContDiff

namespace CurveDiagram

/-- A closed curve in the plane run once over `[0, 1]`, as a curve diagram with one arc: it
starts and ends at the marked point `L.curve 0` and meets no marked point in between. -/
noncomputable def PlaneLoop.toArcDiagram {P₀ : Finset ℂ} (L : PlaneLoop P₀) (P : Finset ℂ)
    (h0 : L.curve 0 ∈ P) (hP : ∀ s ∈ Ioo (0 : ℝ) 1, L.curve s ∉ P) :
    CurveDiagram 𝓘(ℝ, ℂ) ℂ P where
  nA := 1
  nL := 0
  path _ := L.curve
  contMDiffOn _ := L.contDiff.contMDiff.contMDiffOn
  mfderivWithin_ne_zero c s hs := by
    rcases c with i | j
    swap
    · exact j.elim0
    intro h
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) (Icc (0 : ℝ) 1) s :=
      (uniqueDiffOn_Icc_zero_one s hs).uniqueMDiffWithinAt
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) L.curve s :=
      L.contDiff.contMDiff.mdifferentiableAt (by simp)
    have h1 := L.mfderiv_curve s
    rw [← mfderivWithin_eq_mfderiv hu hd] at h1
    change mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) L.curve (Icc 0 1) s = 0 at h
    rw [h] at h1
    exact L.velocity_ne_zero s h1.symm
  periodic j := j.elim0
  end_mem _ := by
    have h1 := L.periodic 0
    rw [zero_add] at h1
    rw [h1]
    exact ⟨h0, h0⟩
  notMem c s hs := by
    rcases c with i | j
    swap
    · exact j.elim0
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty, empty_union]
    exact hP s hs
  simple a b d ha hb hd hab had := by
    rcases L.simple a.2 (Ioo_subset_Ico_self (mem_Ioo_of_mem_openDom_of_arc a ha)) b.2
      (Ioo_subset_Ico_self (mem_Ioo_of_mem_openDom_of_arc b hb)) d.2
      (Ioo_subset_Ico_self (mem_Ioo_of_mem_openDom_of_arc d hd)) hab had with h | h | h
    · exact Or.inl (eq_of_snd_eq_of_arc a b h)
    · exact Or.inr (Or.inl (eq_of_snd_eq_of_arc a d h))
    · exact Or.inr (Or.inr (eq_of_snd_eq_of_arc b d h))
  transverse a b ha hb hne hab := by
    rw [PlaneLoop.mfderiv_curve, PlaneLoop.mfderiv_curve]
    exact L.transverse a.2 (Ioo_subset_Ico_self (mem_Ioo_of_mem_openDom_of_arc a ha))
      b.2 (Ioo_subset_Ico_self (mem_Ioo_of_mem_openDom_of_arc b hb))
      (fun h ↦ hne (eq_of_snd_eq_of_arc a b h)) hab
  doublePoints_finite := L.finite.subset fun x ⟨a, b, hne, ha, hb, hxa, hxb⟩ ↦
    ⟨a.2, Ioo_subset_Ico_self (mem_Ioo_of_mem_openDom_of_arc a ha), b.2,
      Ioo_subset_Ico_self (mem_Ioo_of_mem_openDom_of_arc b hb),
      fun h ↦ hne (eq_of_snd_eq_of_arc a b h), hxa, hxb⟩

/-- The arc diagram of a closed curve covers the whole curve. -/
theorem PlaneLoop.support_toArcDiagram {P₀ : Finset ℂ} (L : PlaneLoop P₀) (P : Finset ℂ)
    (h0 : L.curve 0 ∈ P) (hP : ∀ s ∈ Ioo (0 : ℝ) 1, L.curve s ∉ P) :
    (L.toArcDiagram P h0 hP).support = range L.curve := by
  ext x
  simp only [support, mem_iUnion, mem_image, mem_range]
  constructor
  · rintro ⟨-, s, -, rfl⟩
    exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩
    refine ⟨.inl (0 : Fin 1), Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    have h1 := L.periodic.sub_int_mul_eq (x := s) ⌊s⌋
    rw [mul_one] at h1
    exact h1

/-- The arc diagram of a closed curve without double points has no crossing. -/
theorem PlaneLoop.cross_toArcDiagram_eq_empty {P₀ : Finset ℂ} (L : PlaneLoop P₀) (P : Finset ℂ)
    (h0 : L.curve 0 ∈ P) (hP : ∀ s ∈ Ioo (0 : ℝ) 1, L.curve s ∉ P)
    (hinj : ∀ s ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) 1, L.curve s = L.curve t → s = t) :
    (L.toArcDiagram P h0 hP).cross = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨a, b, hne, ha, hb, hxa, hxb⟩ ↦
    hne (eq_of_snd_eq_of_arc a b (hinj a.2
      (Ioo_subset_Ico_self (mem_Ioo_of_mem_openDom_of_arc a ha)) b.2
      (Ioo_subset_Ico_self (mem_Ioo_of_mem_openDom_of_arc b hb)) (hxa.trans hxb.symm)))

/-- The monogon: the circle `s ↦ 1 + exp (2πis)` run once, from the marked point `2` of the
plane back to it. A curve diagram with one arc, which bounds a disc without marked points. -/
noncomputable def monogonArc : CurveDiagram 𝓘(ℝ, ℂ) ℂ ({2} : Finset ℂ) :=
  (circleLoop ∅ 1 1 one_ne_zero fun _ ↦ Finset.notMem_empty _).toArcDiagram {2}
    (by
      change (1 : ℂ) + 1 * Complex.exp (2 * Real.pi * Complex.I * (0 : ℝ)) ∈ ({2} : Finset ℂ)
      rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, Finset.mem_singleton]
      norm_num)
    fun s hs h ↦ by
      have h1 : Complex.exp (2 * Real.pi * Complex.I * s) = 1 := by
        have h2 : (1 : ℂ) + 1 * Complex.exp (2 * Real.pi * Complex.I * s) = 2 :=
          Finset.mem_singleton.1 h
        linear_combination h2
      have h3 := exp_two_pi_I_mul_injOn_Ico (s := s) (t := 0) ⟨hs.1.le, hs.2⟩
        ⟨le_rfl, zero_lt_one⟩ (by simpa using h1)
      exact hs.1.ne' h3

/-- The monogon is the curve `s ↦ 1 + exp (2πis)`. -/
theorem path_monogonArc (c : Fin monogonArc.nA ⊕ Fin monogonArc.nL) (s : ℝ) :
    monogonArc.path c s = 1 + Complex.exp (2 * Real.pi * Complex.I * s) :=
  congrArg (1 + ·) (one_mul _)

/-- The monogon covers the circle with centre `1` and radius `1`. -/
theorem mem_support_monogonArc (x : ℂ) : x ∈ monogonArc.support ↔ ‖x - 1‖ = 1 := by
  rw [monogonArc, PlaneLoop.support_toArcDiagram]
  constructor
  · rintro ⟨s, rfl⟩
    change ‖(1 : ℂ) + 1 * Complex.exp (2 * Real.pi * Complex.I * s) - 1‖ = 1
    rw [add_sub_cancel_left, one_mul, norm_exp_two_pi_I_mul]
  · intro hx
    obtain ⟨s, hs⟩ := exists_exp_two_pi_I_mul_eq hx
    refine ⟨s, ?_⟩
    change (1 : ℂ) + 1 * Complex.exp (2 * Real.pi * Complex.I * s) = x
    rw [hs]
    ring

/-- The monogon has no crossing. -/
theorem cross_monogonArc : monogonArc.cross = ∅ :=
  PlaneLoop.cross_toArcDiagram_eq_empty _ _ _ _ fun _ hs _ ht hst ↦
    exp_two_pi_I_mul_injOn_Ico hs ht (mul_left_cancel₀ one_ne_zero (add_left_cancel hst))

end CurveDiagram
