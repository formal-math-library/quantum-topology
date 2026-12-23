import Canon.Lemmas.Export.Skein.ShiftedUTurn

/-!
# The slide of the U-turn along the boundary

In the half-plane with the marked points `(0, 0)` and `(0, 1)` the band over the U-turn between
them is moved down the boundary line by half a unit.  At every positive time its two ends avoid
the marked points and set out from them in the direction of the boundary; its heights are raised
by a multiple of the time profile.

## Main results

* `Export.UTurnSlide.isSmoothBandDeformation_family`, `isTangleParam_raised`: the family.
* `Export.UTurnSlide.raised`: the stated tangle at its end, with its image in the half-plane.
-/

open Set Filter Skein Skein.MarkedHalfPlane
open scoped Manifold ContDiff Topology

noncomputable section

namespace Export.UTurnSlide

open ShiftedUTurn

/-- The time profile: it is zero up to the time zero and one from the time one on. -/
abbrev profile (u : ℝ) : ℝ := Real.smoothTransition u

/-- The U-turn moved down by half the profile. -/
def core (u : ℝ) : ℝ → EuclideanHalfSpace 2 := arch fun t => t - profile u / 2

/-- The band over it, raised by `k` times the profile. -/
def family (k u : ℝ) (_ : Fin 1) : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ :=
  verticalBand (core u) (fun t => 2 * t + k * profile u) (1 / 2)

/-- No loops. -/
def loops (_ : ℝ) (i : Fin 0) : ℝ × ℝ → EuclideanHalfSpace 2 × ℝ := i.elim0

/-- The family is smooth. -/
theorem isSmoothBandDeformation_family (k : ℝ) :
    IsSmoothBandDeformation ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) loops (family k) := by
  refine ⟨fun i => i.elim0, fun _ => ?_⟩
  have hφ : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => profile q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  refine ContMDiffOn.prodMk ?_ (contMDiffOn_iff_contDiffOn.2 (ContDiff.contDiffOn (by fun_prop)))
  refine Manifold.contMDiffOn_of_model_comp (contMDiffOn_iff_contDiffOn.2 ?_)
  have h : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      (!₂[q.2.1 * (1 - q.2.1), q.2.1 - profile q.1 / 2] : EuclideanSpace ℝ (Fin 2)) := by
    rw [contDiff_euclidean]
    intro i
    fin_cases i
    · show ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 * (1 - q.2.1)
      fun_prop
    · show ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 - profile q.1 / 2
      fun_prop
  refine h.contDiffOn.congr fun q hq => ?_
  have ht : q.2.1 ∈ Icc (0 : ℝ) 1 := hq.2.1
  show (arch (fun t => t - profile q.1 / 2) q.2.1).val = _
  ext i
  fin_cases i
  · exact max_eq_left (mul_nonneg ht.1 (by linarith [ht.2]))
  · rfl

/-- The profile stays between zero and one. -/
theorem profile_mem (u : ℝ) : profile u ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩

/-- The U-turn is simple at every time. -/
theorem injOn_core (u : ℝ) : InjOn (core u) (Icc 0 1) := fun s _ t _ e => by
  have := congrArg (fun y : EuclideanHalfSpace 2 => y.val 1) e
  simp only [core, arch_val_one] at this
  linarith

/-- The band is a tangle with its ends on the boundary. -/
theorem isTangleParam_band (k u : ℝ) :
    IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) (loops u) (family k u) :=
  isTangleParam_verticalArc _ (contMDiffOn_arch (by fun_prop))
    (fun _ h => mfderivWithin_arch_ne_zero (g := fun t => t - profile u / 2) (by fun_prop) h
      (Or.inr (by simp)))
    (by fun_prop) (by norm_num) (injOn_core u)
    (fun _ h => arch_mem_boundary_iff _ h)
    ((arch_mem_boundary_iff _ (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl))
    ((arch_mem_boundary_iff _ (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl))
    fun _ => by norm_num

/-- At a positive time the moved U-turn avoids the marked points. -/
theorem core_mem_opens {u t : ℝ} (hu : 0 < u) (ht : t ∈ Icc (0 : ℝ) 1) : core u t ∈ opens := by
  rw [mem_opens_iff]
  rintro ⟨h0, h1⟩
  obtain ⟨hp0, hp1⟩ := profile_mem u
  have hpos : 0 < profile u := Real.smoothTransition.pos_of_pos hu
  have hb : t = 0 ∨ t = 1 := (arch_mem_boundary_iff (fun t => t - profile u / 2) ht).1
    ((Manifold.mem_boundary_euclideanHalfSpace_iff _).2 h0)
  simp only [core, arch_val_one] at h1
  rcases hb with rfl | rfl <;> rcases h1 with h1 | h1 <;> linarith

/-- At the time zero it is the band over the U-turn, with its ends at the marked points. -/
theorem isTangleParam_zero (k : ℝ) :
    IsTangleParam (𝓡∂ 2) ((opens : Set (EuclideanHalfSpace 2))ᶜ) (loops 0) (family k 0) := by
  rw [compl_opens]
  refine (isTangleParam_band k 0).mono marks_subset_boundary ?_
  rintro j t (rfl | rfl)
  · exact arch_mem_marks (Or.inl rfl) (Or.inl (by simp))
  · exact arch_mem_marks (Or.inr rfl) (Or.inr (by simp))

/-- At a positive time it is a tangle over the punctured half-plane. -/
theorem isTangleParam_pos (k : ℝ) {u : ℝ} (hu : 0 < u) :
    IsTangleParam (𝓡∂ 2)
      ((opens : Set (EuclideanHalfSpace 2)) ∩ (𝓡∂ 2).boundary (EuclideanHalfSpace 2))
      (loops u) (family k u) ∧
      ∀ p ∈ bandSystemSet (loops u) (family k u), p.1 ∈ opens := by
  refine ⟨(isTangleParam_band k u).mono inter_subset_right fun j t ht => ?_, ?_⟩
  · have ht' : t ∈ Icc (0 : ℝ) 1 := by rcases ht with rfl | rfl <;> simp
    exact ⟨core_mem_opens hu ht', (arch_mem_boundary_iff _ ht').2 ht⟩
  · rintro p hp
    rw [show family k u = fun _ : Fin 1 => verticalBand (core u)
      (fun t => 2 * t + k * profile u) (1 / 2) from rfl, bandSystemSet_fin_zero_one] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    exact core_mem_opens hu hq.1

/-- The tangle of the U-turn is the band at the time zero. -/
theorem tangle_bands (k : ℝ) : tangle.1.1 = bandSystemSet (loops 0) (family k 0) := by
  rw [show family k 0 = fun _ : Fin 1 => verticalBand (core 0)
    (fun t => 2 * t + k * profile 0) (1 / 2) from rfl, bandSystemSet_fin_zero_one, tangle,
    uTurnOpens, arcTangle_bands]
  refine image_congr fun p _ => ?_
  simp [verticalBand, core, arch]

/-- The slid U-turn raised by `k`. -/
theorem isTangleParam_raised (k : ℝ) : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary opens)
    (fun i : Fin 0 => i.elim0)
    (fun _ : Fin 1 => verticalBand shift (fun t => 2 * t + k) (1 / 2)) :=
  isTangleParam_verticalArc _ contMDiffOn_shift (fun _ h => mfderivWithin_shift_ne_zero h)
    (by fun_prop) (by norm_num) injOn_shift (fun _ h => shift_mem_boundary_iff h)
    ((shift_mem_boundary_iff (left_mem_Icc.2 zero_le_one)).2 (Or.inl rfl))
    ((shift_mem_boundary_iff (right_mem_Icc.2 zero_le_one)).2 (Or.inr rfl))
    (fun _ => by norm_num)

/-- The slid U-turn raised by `k`, both ends stated `+`. -/
def raised (k : ℝ) : StatedSurfaceTangle (𝓡∂ 2) opens :=
  arcTangle (isTangleParam_raised k) 1 1

/-- It is plus stated. -/
theorem isPlusStated_raised (k : ℝ) : IsPlusStated (raised k) := by
  refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
  obtain ⟨j, s, -, ⟨h, -⟩ | ⟨h, -⟩⟩ := hp <;>
    fin_cases j <;> exact absurd h (by decide)

/-- Its image in the half-plane is the band at the time one. -/
theorem image_raised (k : ℝ) :
    (fun p : opens × ℝ => ((p.1 : EuclideanHalfSpace 2), p.2)) '' (raised k).1.1 =
      bandSystemSet (loops 1) (family k 1) := by
  rw [show family k 1 = fun _ : Fin 1 => verticalBand (core 1)
    (fun t => 2 * t + k * profile 1) (1 / 2) from rfl, bandSystemSet_fin_zero_one, raised,
    arcTangle_bands, image_image]
  refine image_congr fun p hp => ?_
  show ((slid p.1 : EuclideanHalfSpace 2), _) = _
  rw [slid_eq hp.1]
  simp [verticalBand, core]

/-- Both ends set out down the boundary line, in the direction of the boundary. -/
theorem eventually_end_below (k : ℝ) (j : Fin 1) {t : ℝ} (ht : t ∈ ({0, 1} : Set ℝ)) :
    ∃ x ∈ standardHalfDisc, x.1 0 = 0 ∧ x = (family k 0 j (t, 0)).1 ∧
      ∀ᶠ u in 𝓝[>] (0 : ℝ), ∃ y ∈ standardHalfDisc,
        y.1 0 = 0 ∧ y.1 1 < x.1 1 ∧ y = (family k u j (t, 0)).1 := by
  have hmem : ∀ u, core u t ∈ standardHalfDisc ∧ (core u t).1 0 = 0 := fun u => by
    obtain ⟨h0, h1⟩ := profile_mem u
    have h : (core u t).1 0 = 0 := by
      rcases ht with rfl | rfl <;> simp [core, arch_val_zero]
    refine ⟨fun i => ?_, h⟩
    fin_cases i
    · show |(core u t).1 0| ≤ 3
      rw [h]; norm_num
    · show |(core u t).1 1| ≤ 3
      rw [core, arch_val_one, abs_le]
      rcases ht with rfl | rfl <;> constructor <;> linarith
  refine ⟨core 0 t, (hmem 0).1, (hmem 0).2, rfl, eventually_of_mem self_mem_nhdsWithin ?_⟩
  intro u hu
  refine ⟨core u t, (hmem u).1, (hmem u).2, ?_, rfl⟩
  simp only [core, arch_val_one]
  have := Real.smoothTransition.pos_of_pos hu
  simp only [profile, Real.smoothTransition.zero]
  linarith

end Export.UTurnSlide
