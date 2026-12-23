/-
Two Lagrangian cobordisms in genus one which do not commute.
-/
import Canon.Lemmas.FiniteTypeFoundations.Examples.LagrangianCups
import Canon.Lemmas.FiniteTypeFoundations.Examples.MappingCylinder
import Canon.Lemmas.FiniteTypeFoundations.Examples.TunnelCube
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamIsomorphism
import Canon.Lemmas.FiniteTypeFoundations.Topology.SeamKernel

/-!
# Lagrangian cobordisms which do not commute

A handlebody from `F₁` to `F₀` stacked on one from `F₀` to `F₁` is Lagrangian, and at its bottom
it kills a class with the winding of the parallel, not the meridian.  The twist of the handle
moves that class, so this cobordism does not commute with the mapping cylinder of the twist.

## Main results

* `FiniteTypeFoundations.exists_lagrangian_not_commute`.
-/

noncomputable section

namespace FiniteTypeFoundations

open Cobordism Windings HandleTwist SingularHomology

/-- The twist of a handle takes one turn round its core backwards from the parallel. -/
theorem winding_angleMap_handleTwist_parallelClass {g : ℕ} (i : Fin g) :
    winding ((angleMap i).comp (handleTwist i : C(standardSurface g, standardSurface g)))
      (parallelClass i) = -1 := by
  refine winding_loopHomology _ (fun s => parallelAngle i s + extraAngle (s / (2 * Real.pi)))
    ((continuous_parallelAngle i).add (continuous_extraAngle.comp (continuous_id.div_const _)))
    (fun s hs => ?_) (-1) ?_
  · have hs' : 2 * Real.pi * (s / (2 * Real.pi)) = s := by field_simp
    have h := angleMap_handleTwist i ⟨s / (2 * Real.pi),
      div_nonneg hs.1 Real.two_pi_pos.le, div_le_one_of_le₀ hs.2 Real.two_pi_pos.le⟩
    simp only [hs'] at h
    refine h.symm.trans (congrArg (fun x => angleMap i (handleTwist i x)) (Subtype.ext ?_))
    exact congrArg (parallelPoint i) hs'
  · simp [extraAngle, parallelAngle, parallelPoint, Real.pi_pos.ne']
    norm_num
    ring

/-- The twist of a handle turns the meridian by a half turn, so it keeps its winding. -/
theorem winding_angleMap_handleTwist_meridianClass {g : ℕ} (i : Fin g) :
    winding ((angleMap i).comp (handleTwist i : C(standardSurface g, standardSurface g)))
      (meridianClass i) = 1 := by
  refine winding_loopHomology _ (fun s => s + Real.pi) (continuous_id.add continuous_const)
    (fun s _ => ?_) 1 (by simp; ring)
  have hd : coreDistSq g i (meridianPoint i s) = (1 / 12) ^ 2 := by
    rw [coreDistSq_eq, radius_meridianPoint]
    show (1 / 4 + Real.cos s / 12 - 1 / 4) ^ 2 + (Real.sin s / 12) ^ 2 = _
    linear_combination (1 / 144 : ℝ) * Real.sin_sq_add_cos_sq s
  have ha : angle i (meridianPoint i s) = Real.pi := by
    rw [HandleTwist.angle, abs_handleCoord_meridianPoint, zero_div, add_zero, mul_one]
  have hval : (handleTwist i ⟨meridianPoint i s, meridianPoint_mem i s⟩ : Space) =
      turn i ((1 : ℤ) : ℝ) (meridianPoint i s) := by
    show ((HandleTwist.map i 1 _ : standardSurface g) : Space) = _
    rw [HandleTwist.map, dif_pos hd]
  have hp : position i (handleTwist i ⟨meridianPoint i s, meridianPoint_mem i s⟩ : Space) =
      ((1 / 12 : ℝ) : ℂ) * Complex.exp (((s + Real.pi : ℝ) : ℂ) * Complex.I) := by
    rw [hval, position, radius_turn hd]
    apply Complex.ext
    · show turnedRadius i _ _ - 1 / 4 = _
      rw [turnedRadius, ha, radius_meridianPoint, Complex.re_ofReal_mul,
        Complex.exp_ofReal_mul_I_re, Real.cos_add_pi]
      simp
      ring
    · show turnedDepth i _ _ = _
      rw [turnedDepth, ha, radius_meridianPoint, Complex.im_ofReal_mul,
        Complex.exp_ofReal_mul_I_im, Real.sin_add_pi]
      simp
      show Real.sin s / 12 = _
      ring
  apply Subtype.ext
  show Complex.exp _ =
    position i (handleTwist i ⟨meridianPoint i s, meridianPoint_mem i s⟩) /
      (‖position i (handleTwist i ⟨meridianPoint i s, meridianPoint_mem i s⟩)‖ : ℂ)
  rw [hp, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_real, mul_one]
  norm_num

/-- In genus one a class without winding along the handle is a multiple of the meridian. -/
theorem eq_zsmul_meridianClass {x : firstHomology (standardSurface 1)}
    (hx : winding (alongMap (0 : Fin 1)) x = 0) :
    x = winding (angleMap (0 : Fin 1)) x • meridianClass 0 := by
  simpa [hx] using eq_winding_combination x

/-- A Lagrangian cobordism from `F₁` to `F₁` at whose bottom a class with the winding of the
parallel dies and the meridian does not. -/
theorem exists_lagrangian_kills :
    ∃ M : Cobordism 1 1, M.IsLagrangian ∧ ∃ a ∈ surfaceLagrangian 1,
      firstHomologyMap M.bottom (parallelClass 0 - a) = 0 ∧
        firstHomologyMap M.bottom (meridianClass 0) ≠ 0 := by
  obtain ⟨C, hC, -⟩ := exists_lagrangian_cap
  obtain ⟨D, hD, hDα⟩ := exists_lagrangian_cup
  obtain ⟨M, hM⟩ := exists_isComposite C D
  have hL := hC.of_isComposite hM hD
  obtain ⟨i, j, hi, hj, hc, hm, -, hb, -, -⟩ := hM
  have hs := isSeamGluing_of_isComposite hi hj hc hm
  have h0 := subsingleton_firstHomology_surface_zero
  have eM : ∀ x, firstHomologyMap M.bottom x = firstHomologyMap j (firstHomologyMap D.bottom x) :=
    fun x => by
      rw [← firstHomologyMap_comp_apply, show M.bottom = j.comp D.bottom from ContinuousMap.ext hb]
  obtain ⟨y, hy, _, ⟨c, rfl⟩, e⟩ := Submodule.mem_sup.1 (hD.1.symm ▸ Submodule.mem_top :
    firstHomologyMap D.bottom (parallelClass 0) ∈
      (surfaceLagrangian 1).map (firstHomologyMap D.bottom) ⊔
        LinearMap.range (firstHomologyMap D.top))
  obtain ⟨a, ha, rfl⟩ := hy
  rw [Subsingleton.elim c 0, map_zero, add_zero] at e
  refine ⟨M, hL, a, ha, by rw [eM, map_sub, e, sub_self, map_zero], fun h => hDα ?_⟩
  rw [eM] at h
  obtain ⟨z, -, hz⟩ := hs.exists_of_map_eq (u := 0)
    (v := firstHomologyMap D.bottom (meridianClass 0)) ((map_zero _).trans h.symm)
  rw [show z = 0 from @Subsingleton.elim _ h0 z 0, map_zero] at hz
  have hz' : firstHomologyMap D.bottom (meridianClass (0 : Fin 1)) = 0 := hz.symm
  rintro _ ⟨b, hb', rfl⟩
  rw [eq_zsmul_meridianClass (winding_alongMap_eq_zero 0 hb'), map_zsmul, hz']
  exact zsmul_mem (zero_mem _) _

/-- The twist of a handle keeps the winding along it. -/
theorem winding_alongMap_handleTwist {g : ℕ} (i : Fin g) (x : firstHomology (standardSurface g)) :
    winding (alongMap i)
      (firstHomologyMap (handleTwist i : C(standardSurface g, standardSurface g)) x) =
        winding (alongMap i) x := by
  have e : (alongMap i).comp (handleTwist i : C(standardSurface g, standardSurface g)) =
      alongMap i := ContinuousMap.ext (alongMap_handleTwist i i)
  rw [← winding_comp_apply, e]

/-- The twist changes a class with the winding of the parallel by the meridian, which it fixes. -/
theorem firstHomologyMap_handleTwist_one {a : firstHomology (standardSurface 1)}
    (ha : a ∈ surfaceLagrangian 1) :
    firstHomologyMap (handleTwist (0 : Fin 1) : C(standardSurface 1, standardSurface 1))
        (meridianClass 0) = meridianClass 0 ∧
      firstHomologyMap (handleTwist (0 : Fin 1) : C(standardSurface 1, standardSurface 1))
          (parallelClass 0 - a) - (parallelClass 0 - a) = -meridianClass 0 := by
  have hα := winding_angleMap_handleTwist_meridianClass (0 : Fin 1)
  have hβ := winding_angleMap_handleTwist_parallelClass (0 : Fin 1)
  rw [winding_comp_apply] at hα hβ
  set T := firstHomologyMap (handleTwist (0 : Fin 1) : C(standardSurface 1, standardSurface 1))
    with hT
  have halong : ∀ x, winding (alongMap (0 : Fin 1)) (T x) = winding (alongMap 0) x :=
    winding_alongMap_handleTwist (0 : Fin 1)
  clear_value T
  have hTα : T (meridianClass 0) = meridianClass 0 := by
    refine (eq_zsmul_meridianClass ((halong _).trans (along_meridianClass 0 0))).trans ?_
    rw [hα, one_zsmul]
  have hTa : T a = a := by
    rw [eq_zsmul_meridianClass (winding_alongMap_eq_zero 0 ha), map_zsmul, hTα]
  refine ⟨hTα, (eq_zsmul_meridianClass (by rw [map_sub, halong, sub_self])).trans ?_⟩
  rw [map_sub T, hTa, sub_sub_sub_cancel_right, map_sub, hβ, core_parallelClass, sub_zero,
    neg_one_zsmul]

/-- **Two Lagrangian cobordisms from `F₁` to `F₁` whose composites in the two orders differ.** -/
theorem exists_lagrangian_not_commute :
    ∃ M N P Q : Cobordism 1 1, M.IsLagrangian ∧ N.IsLagrangian ∧ IsComposite M N P ∧
      IsComposite N M Q ∧ ¬ P.Equivalent Q := by
  obtain ⟨M, hL, a, ha, hMx, hMα⟩ := exists_lagrangian_kills
  have hφ := fixesRim_handleTwist (0 : Fin 1)
  obtain ⟨hTα, hd⟩ := firstHomologyMap_handleTwist_one ha
  obtain ⟨et, eb⟩ := firstHomologyMap_mappingCylinder hφ
  set N := mappingCylinder (handleTwist (0 : Fin 1)) hφ with hN
  set T := firstHomologyMap (handleTwist (0 : Fin 1) : C(standardSurface 1, standardSurface 1))
  obtain ⟨P, hP⟩ := exists_isComposite M N
  obtain ⟨Q, hQ⟩ := exists_isComposite N M
  refine ⟨M, N, P, Q, hL, (isLagrangian_mappingCylinder_iff hφ).2
    (map_surfaceLagrangian_handleTwist 0), hP, hQ, fun hPQ => hMα ?_⟩
  obtain ⟨F, hF, -⟩ := hPQ.symm
  obtain ⟨i, j, hi, hj, hc, hm, -, hb, -, -⟩ := hP
  obtain ⟨i', j', -, -, -, -, -, hb', -, -⟩ := hQ
  have hs := isSeamGluing_of_isComposite hi hj hc hm
  have hNt : Function.Bijective (firstHomologyMap N.top) := by
    rw [et]
    exact (firstHomologyMap_identity_ends 1).1.comp
      (CategoryTheory.ConcreteCategory.bijective_of_isIso
        (AlgebraicTopology.singularHomologyIsoOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 1
          (handleTwist (0 : Fin 1))).hom)
  have eP : ∀ x, firstHomologyMap P.bottom (T x) =
      firstHomologyMap i (firstHomologyMap M.bottom x) := fun x => by
    rw [show P.bottom = j.comp N.bottom from ContinuousMap.ext hb, firstHomologyMap_comp_apply, eb]
    exact (congrArg _ (LinearMap.congr_fun et x).symm).trans
      (LinearMap.congr_fun hs.map_glue x).symm
  have hPx : firstHomologyMap P.bottom (parallelClass 0 - a) = 0 := by
    rw [show P.bottom = ((F : C(Q.carrier, P.carrier)).comp j').comp M.bottom from
      ContinuousMap.ext fun z => (hF _).symm.trans (congrArg F (hb' z)),
      firstHomologyMap_comp_apply, hMx, map_zero]
  have hPα : firstHomologyMap P.bottom (-meridianClass 0) = 0 := by
    rw [← hd, map_sub, eP, hMx, map_zero, hPx, sub_zero]
  rw [map_neg, neg_eq_zero, ← hTα, eP] at hPα
  exact (hs.bijective_left hNt).1 (hPα.trans (map_zero _).symm)

end FiniteTypeFoundations

end
