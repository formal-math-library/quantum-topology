/-
Tests for the standard surfaces, their handlebodies and the model surface.
-/
import Canon.FiniteTypeFoundations.Cobordism.Surface
import Canon.Lemmas.FiniteTypeFoundations.CylinderLie.Coordinates
import Canon.Lemmas.FiniteTypeFoundations.Examples.CapCobordism
import Canon.Lemmas.FiniteTypeFoundations.Examples.MappingCylinder
import Canon.Lemmas.FiniteTypeFoundations.Examples.TunnelCube
import Canon.Lemmas.FiniteTypeFoundations.Examples.TurnedOver
import Canon.Lemmas.FiniteTypeFoundations.HandlebodyHomology
import Canon.Lemmas.FiniteTypeFoundations.HandlebodyModel
import Canon.Lemmas.FiniteTypeFoundations.HandlebodyWindings
import Canon.Lemmas.FiniteTypeFoundations.StandardHandlebody
import Canon.Lemmas.FiniteTypeFoundations.Topology.Composite
import Canon.Lemmas.FiniteTypeFoundations.Topology.LagrangianTangle
import Canon.Topology.ThreeManifold.HeegaardSplitting

/-!
# Tests for the standard surfaces

The handles stand on the square and their feet are cut out of it; the handlebody is solid, has
the surface in its boundary and only five faces of its box besides; the meridians die in it, the
parallels do not, and the classes of both are independent.  The handlebody is homeomorphic to
`Manifold3.handlebody`, a disc with holes times an interval.
-/

noncomputable section

namespace FiniteTypeFoundations.SurfaceSanity

open Set Topology AlgebraicTopology CategoryTheory TopManifold HandleTwist Windings
open scoped unitInterval TensorProduct

variable {g f : ℕ}

/-- The coordinates of a point given by stretched coordinates. -/
theorem coreDistSq_handlePoint (i : Fin g) (X y z : ℝ) :
    coreDistSq g i (handlePoint i X y z) = (√(X ^ 2 + z ^ 2) - 1 / 4) ^ 2 + y ^ 2 := by
  rw [coreDistSq, handleCoord_handlePoint, sub_self, add_zero]
  rfl

/-- The top of each handle is on the surface, at height one third. -/
theorem handleTop_mem (i : Fin g) : handlePoint i 0 0 (1 / 3) ∈ standardSurface g := by
  refine ⟨abs_handlePoint_zero_le i (by simp) _ _, ?_, ?_, Or.inr ⟨i, ?_⟩⟩
  · show |(0 : ℝ)| ≤ 1
    simp
  · show (0 : ℝ) ≤ 1 / 3
    norm_num
  · rw [coreDistSq_handlePoint, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by norm_num)]
    norm_num

/-- The square under each handle, between the feet, is on the surface. -/
theorem underHandle_mem (i : Fin g) : handlePoint i 0 0 0 ∈ standardSurface g := by
  refine ⟨abs_handlePoint_zero_le i (by simp) _ _, ?_, ?_, Or.inl ⟨rfl, fun j => ?_⟩⟩
  · show |(0 : ℝ)| ≤ 1
    simp
  · show (0 : ℝ) ≤ 0
    rfl
  · rcases eq_or_ne j i with rfl | hj
    · norm_num [coreDistSq_handlePoint]
    · refine (lt_coreDistSq_of_ne hj ?_).le
      rw [handleCoord_handlePoint, sub_self, add_zero]
      norm_num

/-- The centre of a foot is cut out of the surface. -/
theorem footCentre_notMem (i : Fin g) : handlePoint i (1 / 4) 0 0 ∉ standardSurface g := by
  rintro ⟨-, -, -, ⟨-, h⟩ | ⟨j, hj⟩⟩
  · have := h i
    norm_num [coreDistSq_handlePoint] at this
  · rcases eq_or_ne j i with rfl | hji
    · norm_num [coreDistSq_handlePoint] at hj
    · refine absurd hj (lt_coreDistSq_of_ne hji ?_).ne'
      rw [handleCoord_handlePoint, sub_self, add_zero]
      norm_num

/-- The hole through each handle is open: the centre of its core is not on the surface. -/
theorem coreCentre_notMem (i : Fin g) : handlePoint i 0 0 (1 / 8) ∉ standardSurface g := by
  rintro ⟨-, -, -, ⟨h, -⟩ | ⟨j, hj⟩⟩
  · simp [handlePoint] at h
  · rcases eq_or_ne j i with rfl | hji
    · rw [coreDistSq_handlePoint, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by norm_num)] at hj
      norm_num at hj
    · refine absurd hj (lt_coreDistSq_of_ne hji ?_).ne'
      rw [handleCoord_handlePoint, sub_self, add_zero]
      norm_num

/-- Nothing of the surface is above height one third or off the square. -/
theorem standardSurface_bounded {q : Space} (hq : q ∈ standardSurface g) :
    |q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧ 0 ≤ q 2 ∧ q 2 ≤ 1 / 3 := by
  refine ⟨hq.1, hq.2.1, hq.2.2.1, ?_⟩
  rcases hq.2.2.2 with ⟨h, -⟩ | ⟨i, hi⟩
  · linarith
  · exact (le_abs_self _).trans ((Real.abs_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))).trans
      (bounds_of_coreDistSq_le hi.le).2.1)

/-- **`F_g` is a compact connected surface with the rim of the square as boundary.** -/
theorem standardSurface_surface (g : ℕ) :
    CompactSpace (standardSurface g) ∧ PathConnectedSpace (standardSurface g) ∧
      IsTopologicalManifold 2 (standardSurface g) ∧
      boundary 2 (standardSurface g) =
        {x : standardSurface g | max |(x : Space) 0| |(x : Space) 1| = 1} :=
  ⟨inferInstance, inferInstance, isTopologicalManifold_standardSurface g,
    boundary_standardSurface g⟩

/-- With no handle the surface is the square. -/
theorem standardSurface_zero :
    standardSurface 0 = {q : Space | |q 0| ≤ 1 ∧ |q 1| ≤ 1 ∧ q 2 = 0} := by
  ext q
  constructor
  · rintro ⟨h0, h1, -, ⟨h, -⟩ | ⟨i, -⟩⟩
    · exact ⟨h0, h1, h⟩
    · exact i.elim0
  · rintro ⟨h0, h1, h⟩
    exact ⟨h0, h1, h.ge, Or.inl ⟨h, fun i => i.elim0⟩⟩

/-- The core of each handle is in the handlebody. -/
theorem core_mem_standardHandlebody (i : Fin g) :
    handlePoint i 0 0 (1 / 4) ∈ standardHandlebody g := by
  refine ⟨abs_handlePoint_zero_le i (by simp) _ _, ?_, Or.inr ⟨?_, i, ?_⟩⟩
  · show |(0 : ℝ)| ≤ 1
    simp
  · show (0 : ℝ) ≤ 1 / 4
    norm_num
  · rw [coreDistSq_handlePoint, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by norm_num)]
    norm_num

/-- The handlebody has holes: the middle under a handle, above the square, is not in it. -/
theorem underHandle_notMem_standardHandlebody (i : Fin g) :
    handlePoint i 0 0 (1 / 8) ∉ standardHandlebody g := by
  rintro ⟨-, -, h | ⟨-, j, hj⟩⟩
  · simp [handlePoint] at h
    linarith
  · rcases eq_or_ne j i with rfl | hji
    · rw [coreDistSq_handlePoint, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by norm_num)] at hj
      norm_num at hj
    · refine absurd hj (not_le.2 (lt_coreDistSq_of_ne hji ?_))
      rw [handleCoord_handlePoint, sub_self, add_zero]
      norm_num

/-- **`V_g` is a compact 3-manifold and `F_g` lies in its boundary.** -/
theorem standardHandlebody_manifold (g : ℕ) :
    CompactSpace (standardHandlebody g) ∧ IsTopologicalManifold 3 (standardHandlebody g) ∧
      range (handlebodyInclusion g) ⊆ boundary 3 (standardHandlebody g) :=
  ⟨inferInstance, isTopologicalManifold_standardHandlebody g, standardSurface_subset_boundary g⟩

/-- Without handles `V_0` is homeomorphic to the library's model handlebody of genus zero: both
are convex bodies. -/
theorem standardHandlebody_zero_homeomorph :
    Nonempty (standardHandlebody 0 ≃ₜ _root_.standardHandlebody 0) := by
  have h0 : standardHandlebody 0 = lowerBox := by
    ext q
    exact ⟨fun ⟨a, b, h⟩ => ⟨a, b, h.resolve_right fun ⟨_, i, _⟩ => i.elim0⟩,
      fun ⟨a, b, h⟩ => ⟨a, b, Or.inl h⟩⟩
  have h1 : _root_.standardHandlebody 0 = Metric.closedBall (0 : Space) 1 := by
    ext x
    simp [_root_.standardHandlebody]
  have hne : (interior lowerBox).Nonempty :=
    ⟨!₂[0, 0, -1], interior_maximal (fun q (hq : q ∈ lowerBoxInterior) =>
      (⟨hq.1.le, hq.2.1.le, hq.2.2.1.le, hq.2.2.2.le⟩ : q ∈ lowerBox))
      isOpen_lowerBoxInterior (by simp [lowerBoxInterior])⟩
  obtain ⟨h, -, h₂, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    convex_lowerBox hne isBounded_lowerBox
  rw [isClosed_lowerBox.closure_eq] at h₂
  exact ⟨(Homeomorph.setCongr h0).trans ((h.image lowerBox).trans
    (Homeomorph.setCongr (h₂.trans h1.symm)))⟩

/-- **`V_g` is the handlebody of genus `g`**: the cube with `g` handles is homeomorphic to the
product of a disc with `g` holes and an interval. -/
theorem standardHandlebody_homeomorph_handlebody (g : ℕ) :
    Nonempty (standardHandlebody g ≃ₜ Manifold3.handlebody g) :=
  HandlebodyModel.nonempty_homeomorph_handlebody g

/-- The boundary of `V_g` consists of `F_g` and of the five other faces of the box. -/
theorem boundary_standardHandlebody_subset {x : standardHandlebody g}
    (hx : x ∈ boundary 3 (standardHandlebody g)) :
    (x : Space) ∈ standardSurface g ∨ (x : Space) 2 ≤ 0 ∧
      (|(x : Space) 0| = 1 ∨ |(x : Space) 1| = 1 ∨ (x : Space) 2 = -2) := by
  by_contra hne
  push Not at hne
  obtain ⟨hF, hface⟩ := hne
  obtain ⟨h0, h1, h⟩ := x.2
  have key : standardHandlebody g ∈ 𝓝 (x : Space) := by
    rcases lt_or_ge ((x : Space) 2) 0 with hz | hz
    · obtain ⟨n0, n1, n2⟩ := hface hz.le
      have hz2 : -2 < (x : Space) 2 := lt_of_le_of_ne
        (by rcases h with h | ⟨h, -⟩ <;> [exact h.1; linarith]) (Ne.symm n2)
      filter_upwards [isOpen_lowerBoxInterior.mem_nhds
        (x := (x : Space)) ⟨lt_of_le_of_ne h0 n0, lt_of_le_of_ne h1 n1, hz2, hz⟩] with q hq
      exact ⟨hq.1.le, hq.2.1.le, Or.inl ⟨hq.2.2.1.le, hq.2.2.2.le⟩⟩
    · obtain ⟨i, hi⟩ : ∃ i, coreDistSq g i x < (1 / 12) ^ 2 := by
        rcases h with h | ⟨-, i, hi⟩
        · by_contra hc
          push Not at hc
          exact hF ⟨h0, h1, hz, Or.inl ⟨le_antisymm h.2 hz, hc⟩⟩
        · exact ⟨i, lt_of_le_of_ne hi fun e => hF ⟨h0, h1, hz, Or.inr ⟨i, e⟩⟩⟩
      have hX := abs_handleCoord_le_of_coreDistSq_le hi.le
      have hy := (bounds_of_coreDistSq_le hi.le).2.2
      filter_upwards [(isOpen_lt (continuous_coreDistSq i) continuous_const).mem_nhds hi,
        (isOpen_lt (EuclideanSpace.proj (0 : Fin 3)).continuous.abs continuous_const).mem_nhds
          (show |(x : Space) 0| < 1 from abs_zero_lt_one (i := i) (by linarith)),
        (isOpen_lt (EuclideanSpace.proj (1 : Fin 3)).continuous.abs continuous_const).mem_nhds
          (show |(x : Space) 1| < 1 by linarith),
        (isOpen_lt continuous_const (EuclideanSpace.proj (2 : Fin 3)).continuous).mem_nhds
          (show -2 < (x : Space) 2 by linarith)] with q hq hq0 hq1 hq2
      rcases le_total 0 (q 2) with h' | h'
      · exact ⟨le_of_lt hq0, le_of_lt hq1, Or.inr ⟨h', i, le_of_lt hq⟩⟩
      · exact ⟨le_of_lt hq0, le_of_lt hq1, Or.inl ⟨le_of_lt hq2, h'⟩⟩
  obtain ⟨Φ, hΦ⟩ := TopManifold.exists_chart_of_mem_nhds (p := x) finrank_euclideanSpace_fin key
  exact notMem_boundary_of_mem_source Φ hΦ hx

/-- The meridian goes forwards in the second coordinate over the top of the handle. -/
theorem meridianPoint_quarter (i : Fin g) :
    meridianPoint i (Real.pi / 2) 1 = 1 / 12 ∧ meridianPoint i 0 2 = 1 / 3 := by
  constructor
  · show Real.sin (Real.pi / 2) / 12 = _
    rw [Real.sin_pi_div_two]
  · show 1 / 4 + Real.cos 0 / 12 = _
    rw [Real.cos_zero]
    norm_num

/-- The parallel passes over the top of the handle and under it. -/
theorem parallelPoint_quarter (i : Fin g) :
    parallelPoint i (Real.pi / 2) 2 = 1 / 3 ∧ parallelPoint i (-(Real.pi / 2)) 1 = -1 / 3 := by
  constructor
  · show max 0 (Real.sin (Real.pi / 2) / 3) = _
    rw [Real.sin_pi_div_two]
    norm_num
  · show min 0 (Real.sin (-(Real.pi / 2)) / 3) = _
    rw [Real.sin_neg, Real.sin_pi_div_two]
    norm_num

/-- **Meridians die in the handlebody.** -/
theorem meridianClass_mem (i : Fin g) : meridianClass i ∈ surfaceLagrangian g :=
  firstHomologyMap_handlebodyInclusion_meridianClass i

/-- **Parallels survive in the handlebody.** -/
theorem parallelClass_notMem (i : Fin g) : parallelClass i ∉ surfaceLagrangian g := fun h => by
  simpa [along_parallelClass] using winding_alongMap_eq_zero i h

/-- No nonzero combination of parallels dies in the handlebody: `A_g ∩ B_g = 0`. -/
theorem inf_surfaceComplement_eq_bot (g : ℕ) :
    surfaceLagrangian g ⊓ surfaceComplement g = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun x ⟨hA, hB⟩ => ?_
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hB
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := winding_alongMap_eq_zero i hA
  rw [map_sum] at h
  have hc : c i = 0 := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj => ?_] at h
    · simpa [map_zsmul, along_parallelClass] using h
    · simp [along_parallelClass, hj.symm]
  rw [hc]
  exact Module.zero_smul _

/-- The meridians are not in the span of the parallels. -/
theorem meridianClass_notMem_surfaceComplement (i : Fin g) :
    meridianClass i ∉ surfaceComplement g := fun h => by
  have h0 := (Submodule.eq_bot_iff _).1 (inf_surfaceComplement_eq_bot g) _
    ⟨meridianClass_mem i, h⟩
  have := core_meridianClass i i
  rw [h0, map_zero, if_pos rfl] at this
  exact zero_ne_one this

/-- The parallels are in their span. -/
theorem parallelClass_mem_surfaceComplement (i : Fin g) :
    parallelClass i ∈ surfaceComplement g :=
  Submodule.subset_span ⟨i, rfl⟩

/-- A combination of meridians and parallels is in the Lagrangian exactly when it has no
parallel part. -/
theorem combination_mem_iff (a b : Fin g → ℤ) :
    ∑ i, a i • meridianClass i + ∑ i, b i • parallelClass i ∈ surfaceLagrangian g ↔ b = 0 := by
  have ha : ∑ i, a i • meridianClass i ∈ surfaceLagrangian g :=
    Submodule.sum_mem _ fun i _ => zsmul_mem (meridianClass_mem i) _
  constructor
  · intro h
    funext i
    have h' := winding_alongMap_eq_zero i ((Submodule.add_mem_iff_right _ ha).1 h)
    rw [map_sum] at h'
    simp only [map_zsmul, along_parallelClass] at h'
    simpa using h'
  · rintro rfl
    simpa using ha

/-- **The classes of meridians and parallels are independent.** -/
theorem classes_independent (a b : Fin g → ℤ)
    (h : ∑ i, a i • meridianClass i + ∑ i, b i • parallelClass i = 0) : a = 0 ∧ b = 0 := by
  refine ⟨funext fun i => ?_, (combination_mem_iff a b).1 (h ▸ zero_mem _)⟩
  have h' := congrArg (winding (angleMap i)) h
  simp only [map_add, map_sum, map_zsmul, map_zero, core_meridianClass, core_parallelClass] at h'
  simpa using h'

/-- A nowhere vanishing complex function on `F_1` divided by its norm, as a map to the circle. -/
theorem exists_circleMap (w : Space → ℂ) (hw : Continuous w)
    (h : ∀ x : standardSurface 1, w x ≠ 0) :
    ∃ G : C(standardSurface 1, Circle), ∀ x, (G x : ℂ) = w x / ‖w x‖ :=
  ⟨⟨fun x : standardSurface 1 => (⟨w (x : Space) / (‖w (x : Space)‖ : ℂ),
      mem_sphere_zero_iff_norm.2 (by simp [div_self (norm_ne_zero_iff.2 (h x))])⟩ : Circle),
    ((hw.comp continuous_subtype_val).div
      (Complex.continuous_ofReal.comp (hw.comp continuous_subtype_val).norm)
      fun x => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (h x))).subtype_mk _⟩, fun _ => rfl⟩

/-- **The sign of `α`**: on `F_1` the meridian turns once, counterclockwise, about the core of
the tube in the coordinates (distance from the core's centre, second coordinate). -/
theorem meridianClass_turns :
    ∃ G : C(standardSurface 1, Circle),
      (∀ x : standardSurface 1, (G x : ℂ) =
        ((⟨√(handleCoord 1 0 x ^ 2 + (x : Space) 2 ^ 2) - 1 / 4, (x : Space) 1⟩ : ℂ)) /
          ‖(⟨√(handleCoord 1 0 x ^ 2 + (x : Space) 2 ^ 2) - 1 / 4, (x : Space) 1⟩ : ℂ)‖) ∧
      Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ))
        (firstHomologyMap G (meridianClass (0 : Fin 1))) = 1 :=
  ⟨angleMap (0 : Fin 1), fun x => angleMap_apply (0 : Fin 1) x,
    (core_meridianClass (0 : Fin 1) 0).trans (if_pos rfl)⟩

/-- **The sign of `β`**: on `F_1` the parallel turns once, counterclockwise, about the hole of the
handle in the coordinates (first coordinate, height). -/
theorem parallelClass_turns :
    ∃ G : C(standardSurface 1, Circle),
      (∀ x : standardSurface 1, (G x : ℂ) =
        (⟨handleCoord 1 0 x, (x : Space) 2 - 1 / 8⟩ : ℂ) /
          ‖(⟨handleCoord 1 0 x, (x : Space) 2 - 1 / 8⟩ : ℂ)‖) ∧
      Hurewicz.circleHomologyOneEquiv (ULift.moduleEquiv (R := ℤ) (M := ℤ))
        (firstHomologyMap G (parallelClass (0 : Fin 1))) = 1 := by
  let w : Space → ℂ := fun q => ⟨handleCoord 1 0 q, q 2 - 1 / 8⟩
  have hw : Continuous w := Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_handleCoord 0).prodMk (((EuclideanSpace.proj (2 : Fin 3)).continuous).sub
      continuous_const))
  obtain ⟨G, hG⟩ := exists_circleMap w hw fun x hx => by
    have h0 : handleCoord 1 0 (x : Space) = 0 := congrArg Complex.re hx
    have h2 : (x : Space) 2 = 1 / 8 := sub_eq_zero.1 (congrArg Complex.im hx)
    rcases x.2.2.2.2 with ⟨h, -⟩ | ⟨j, hj⟩
    · rw [h] at h2; norm_num at h2
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      rw [coreDistSq, h0, h2, zero_pow two_ne_zero, zero_add, Real.sqrt_sq (by norm_num)] at hj
      nlinarith [sq_nonneg ((x : Space) 1)]
  refine ⟨G, hG, ?_⟩
  -- the position, turned back by the parameter, keeps to the right half plane
  let v : ℝ → ℂ := fun t => w (parallelPoint (0 : Fin 1) t) * Complex.exp (-(t : ℂ) * Complex.I)
  have hv : ∀ t, 0 < (v t).re := fun t => by
    have hc := Real.sin_sq_add_cos_sq t
    have e : (v t).re = Real.cos t / 3 * Real.cos t +
        (max 0 (Real.sin t / 3) - 1 / 8) * Real.sin t := by
      simp only [v, w, parallelPoint, handleCoord_handlePoint, sub_self, add_zero]
      simp [handlePoint, Complex.exp_re, Complex.exp_im]
    rw [e]
    rcases le_total 0 (Real.sin t) with h | h
    · rw [max_eq_right (by linarith)]
      nlinarith [Real.sin_le_one t]
    · rw [max_eq_left (by linarith)]
      rcases eq_or_lt_of_le h with h' | h'
      · rw [h'] at hc ⊢; nlinarith
      · nlinarith [mul_self_nonneg (Real.cos t)]
  refine winding_loopHomology G (fun t => t + Complex.arg (v t))
    (continuous_id.add (continuous_iff_continuousAt.2 fun t =>
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (hv t)))).comp
        (((hw.comp (continuous_parallelPoint (0 : Fin 1))).mul (by fun_prop)).continuousAt)))
    (fun t _ => Subtype.ext ?_) 1 ?_
  · rw [Circle.coe_exp, hG]
    show _ = w (parallelPoint (0 : Fin 1) t) / ‖w (parallelPoint (0 : Fin 1) t)‖
    have hne : v t ≠ 0 := fun h => by have := hv t; simp [h] at this
    have hwv : w (parallelPoint (0 : Fin 1) t) = v t * Complex.exp ((t : ℂ) * Complex.I) := by
      simp only [v]; rw [mul_assoc, ← Complex.exp_add]; simp
    have harg := Complex.norm_mul_exp_arg_mul_I (v t)
    rw [hwv, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, eq_div_iff (by simpa using hne),
      Complex.ofReal_add, add_mul, Complex.exp_add]
    linear_combination (Complex.exp ((t : ℂ) * Complex.I)) * harg
  · have hend : parallelPoint (0 : Fin 1) (2 * Real.pi) = parallelPoint (0 : Fin 1) 0 := by
      simp [parallelPoint]
    have hexp : Complex.exp (-((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [neg_mul, Complex.exp_neg]; simp [Complex.exp_two_pi_mul_I]
    simp only [v, hend, hexp]
    simp
    ring

/-- The classes `α_i` and `β_i` generate the first homology: a class is the combination of them
given by its windings round the cores and along the handles. -/
theorem eq_combination (x : firstHomology (standardSurface g)) :
    x = ∑ i, winding (angleMap i) x • meridianClass i -
      ∑ i, winding (alongMap i) x • parallelClass i :=
  eq_winding_combination x

/-- **The Lagrangian `A_g` is spanned by the meridians**, and with `B_g` it makes up `H₁(F_g)`. -/
theorem surfaceLagrangian_eq_span (g : ℕ) :
    surfaceLagrangian g = Submodule.span ℤ (range (meridianClass (g := g))) ∧
      surfaceLagrangian g ⊔ surfaceComplement g = ⊤ := by
  have hA : ∀ a : Fin g → ℤ, ∑ i, a i • meridianClass i ∈
      Submodule.span ℤ (range (meridianClass (g := g))) := fun a =>
    Submodule.sum_mem _ fun i _ => zsmul_mem (Submodule.subset_span (mem_range_self i)) _
  have hle : Submodule.span ℤ (range (meridianClass (g := g))) ≤ surfaceLagrangian g :=
    Submodule.span_le.2 (range_subset_iff.2 meridianClass_mem)
  refine ⟨le_antisymm (fun x hx => ?_) hle, eq_top_iff.2 fun x _ => ?_⟩
  · rw [eq_combination x]
    simp [fun i => mem_surfaceLagrangian_iff.1 hx i, hA]
  · rw [eq_combination x]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (hle (hA _)))
      (Submodule.mem_sup_right (Submodule.sum_mem _ fun i _ =>
        zsmul_mem (Submodule.subset_span (mem_range_self i)) _))

/-- **`B_g` is the kernel into the cube with tunnels**: the cube less the tubes of the handles,
with `F_g` as its bottom. -/
theorem surfaceComplement_eq_ker (g : ℕ) :
    surfaceComplement g = LinearMap.ker (firstHomologyMap (tunnelInclusion g)) :=
  (ker_tunnelInclusion g).symm

/-- **`A_g` is Lagrangian for the intersection form**: a class pairs to zero with all of `A_g`
exactly when it lies in it. -/
theorem surfaceLagrangian_eq_orthogonal
    {ω : CylinderLie.RationalHomology g →ₗ[ℚ] CylinderLie.RationalHomology g →ₗ[ℚ] ℚ}
    (hω : CylinderLie.IsIntersectionForm ω) (x : firstHomology (standardSurface g)) :
    (∀ a ∈ surfaceLagrangian g, ω ((1 : ℚ) ⊗ₜ[ℤ] x) ((1 : ℚ) ⊗ₜ[ℤ] a) = 0) ↔
      x ∈ surfaceLagrangian g := by
  let T : firstHomology (standardSurface g) →ₗ[ℤ] CylinderLie.RationalHomology g :=
    TensorProduct.mk ℤ ℚ _ 1
  have hα : ∀ i j, ω (T (meridianClass i)) (T (meridianClass j)) = 0 := fun i j => (hω.2 i j).1
  have hβ : ∀ i j, ω (T (parallelClass i)) (T (meridianClass j)) = if j = i then -1 else 0 := by
    intro i j
    have h := hω.1 (T (parallelClass i) + T (meridianClass j))
    simp only [map_add, LinearMap.add_apply, hω.1] at h
    have h' : ω (T (meridianClass j)) (T (parallelClass i)) = if j = i then 1 else 0 :=
      (hω.2 j i).2.2
    split_ifs at h' ⊢ <;> linarith
  show (∀ a ∈ surfaceLagrangian g, ω (T x) (T a) = 0) ↔ _
  rw [mem_surfaceLagrangian_iff]
  constructor
  · intro h k
    have hk := h _ (meridianClass_mem k)
    rw [eq_combination x] at hk
    simpa [map_sum, map_zsmul, hα, hβ] using hk
  · intro h a ha
    rw [eq_combination x, eq_combination a]
    simp [h, mem_surfaceLagrangian_iff.1 ha, map_sum, map_zsmul, hα]

/-- **The mapping cylinders which are Lagrangian**: the twist of a handle keeps `A_g`, so that its
cylinder is Lagrangian, and for positive genus a homeomorphism fixing the rim does not. -/
theorem surfaceLagrangian_kept_and_moved (i : Fin g) :
    ((surfaceLagrangian g).map
        (firstHomologyMap (handleTwist i : C(standardSurface g, standardSurface g))) ≤
          surfaceLagrangian g ∧
      (Cobordism.mappingCylinder (handleTwist i) (fixesRim_handleTwist i)).IsLagrangian) ∧
      ∃ (φ : standardSurface g ≃ₜ standardSurface g) (hφ : FixesRim φ),
        ¬ (surfaceLagrangian g).map
            (firstHomologyMap (φ : C(standardSurface g, standardSurface g))) ≤
              surfaceLagrangian g ∧
          ¬ (Cobordism.mappingCylinder φ hφ).IsLagrangian := by
  obtain ⟨φ, hφ, h⟩ := exists_not_map_surfaceLagrangian_le i
  exact ⟨⟨map_surfaceLagrangian_handleTwist i, (Cobordism.isLagrangian_mappingCylinder_iff _).2
    (map_surfaceLagrangian_handleTwist i)⟩, φ, hφ, h,
    fun H => h ((Cobordism.isLagrangian_mappingCylinder_iff hφ).1 H)⟩

/-- **The mapping cylinder of a homeomorphism is Lagrangian exactly when it sends `A_g` to
itself.** -/
theorem isLagrangian_cylinder_iff {φ : standardSurface g ≃ₜ standardSurface g}
    (hφ : FixesRim φ) :
    (Cobordism.mappingCylinder φ hφ).IsLagrangian ↔
      (surfaceLagrangian g).map (firstHomologyMap (φ : C(standardSurface g, standardSurface g))) ≤
        surfaceLagrangian g :=
  Cobordism.isLagrangian_mappingCylinder_iff hφ

/-- **The supplement in the definition of Lagrangian cobordisms**: given that the top sends `A_g`
into the bottom image of `A_f`, the bottom image of `A_f` and the top one of the whole homology
make up the homology exactly when the bottom image of `A_f` and the top one of `B_g` do. -/
theorem isLagrangian_iff_sup_complement {M : Cobordism g f}
    (h : (surfaceLagrangian g).map (firstHomologyMap M.top) ≤
      (surfaceLagrangian f).map (firstHomologyMap M.bottom)) :
    M.IsLagrangian ↔ (surfaceLagrangian f).map (firstHomologyMap M.bottom) ⊔
      (surfaceComplement g).map (firstHomologyMap M.top) = ⊤ := by
  have e : LinearMap.range (firstHomologyMap M.top) =
      (surfaceLagrangian g).map (firstHomologyMap M.top) ⊔
        (surfaceComplement g).map (firstHomologyMap M.top) := by
    rw [← Submodule.map_sup, (surfaceLagrangian_eq_span g).2, Submodule.map_top]
  rw [Cobordism.IsLagrangian, e, ← sup_assoc, sup_eq_left.2 h]
  exact and_iff_left h

/-- **For the product that supplement gives an isomorphism**: `A_g ⊕ B_g → H₁(F_g × I)`, the first
through the bottom and the second through the top, is bijective. -/
theorem bijective_identity_ends (g : ℕ) :
    Function.Bijective fun p : surfaceLagrangian g × surfaceComplement g =>
      firstHomologyMap (Cobordism.identity g).bottom p.1 +
        firstHomologyMap (Cobordism.identity g).top p.2 := by
  obtain ⟨ht, -, hb⟩ := Cobordism.firstHomologyMap_identity_ends g
  simp only [← hb, ← map_add]
  refine ht.comp ⟨fun p q e => ?_, fun x => ?_⟩
  · have h : (p.1 : firstHomology (standardSurface g)) - q.1 = q.2 - p.2 := by
      rw [sub_eq_sub_iff_add_eq_add]
      exact (show (p.1 : firstHomology (standardSurface g)) + p.2 = q.1 + q.2 from e).trans
        (add_comm _ _)
    have h0 : (p.1 : firstHomology (standardSurface g)) - q.1 = 0 :=
      (Submodule.eq_bot_iff _).1 (inf_surfaceComplement_eq_bot g) _
        ⟨Submodule.sub_mem _ p.1.2 q.1.2, h ▸ Submodule.sub_mem _ q.2.2 p.2.2⟩
    exact Prod.ext (Subtype.ext (sub_eq_zero.1 h0))
      (Subtype.ext (sub_eq_zero.1 (h.symm.trans h0)).symm)
  · obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1
      ((surfaceLagrangian_eq_span g).2.ge (Submodule.mem_top (x := x)))
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), e⟩

/-- The bottom of the model is a tunnel: it rises from height `-1`. -/
theorem tunnel_mem_modelSurface (i : Fin f) :
    handlePoint i 0 0 (1 / 3) - vertical ∈ modelSurface g f :=
  Or.inr ⟨_, handleTop_mem i, rfl⟩

/-- **The model is a closed connected surface**: it is the boundary of a 3-manifold, two
handlebodies stacked, for every `g` and `f`. -/
theorem modelSurface_closedSurface (g f : ℕ) :
    IsTopologicalManifold 2 (modelSurface g f) ∧ boundary 2 (modelSurface g f) = ∅ ∧
      CompactSpace (modelSurface g f) ∧ IsPathConnected (modelSurface g f) := by
  obtain ⟨A, -⟩ := exists_capCobordism g
  obtain ⟨B, -⟩ := exists_capCobordism f
  obtain ⟨B', -⟩ := exists_turnedOver B
  obtain ⟨P, -⟩ := Cobordism.exists_isComposite A B'
  let e : modelSurface g f ≃ₜ boundary 3 P.carrier :=
    P.isEmbedding_param.toHomeomorph.trans (Homeomorph.setCongr P.range_param)
  obtain ⟨h2, hb⟩ := P.isTopologicalManifold.boundary
  exact ⟨h2.of_homeomorph e.symm, by rw [← preimage_boundary e, hb, preimage_empty],
    isCompact_iff_compactSpace.1 (isCompact_modelSurface g f), isPathConnected_modelSurface g f⟩

/-- **Without tunnels the model is the boundary of the cube with handles** on its top, as a set
of points of space: the frontier of `V_g` moved up by one. -/
theorem modelSurface_zero_eq_frontier (g : ℕ) :
    modelSurface g 0 = frontier ((· + vertical) '' standardHandlebody g) := by
  have e : frontier ((· + vertical) '' standardHandlebody g) =
      (· + vertical) '' (standardHandlebody g \ interior (standardHandlebody g)) := by
    rw [show ((· + vertical) : Space → Space) = Homeomorph.addRight vertical from rfl,
      ← Homeomorph.image_frontier, (isClosed_standardHandlebody g).frontier_eq]
  rw [e]
  refine Subset.antisymm (fun q hq => ?_) ?_
  · have hV : q - vertical ∈ standardHandlebody g := by
      rw [← sub_add_cancel q vertical] at hq
      rcases mem_modelSurface_cap.1 hq with h | ⟨h, h2⟩ | ⟨h0, h1, h2⟩
      · exact standardSurface_subset_standardHandlebody g h
      · exact ⟨(le_max_left _ _).trans h.le, (le_max_right _ _).trans h.le, Or.inl h2⟩
      · exact ⟨h0, h1, Or.inl (by rw [h2]; norm_num)⟩
    exact ⟨q - vertical, ⟨hV, (notMem_interior_standardHandlebody_iff hV).2
      (by rwa [sub_add_cancel])⟩, sub_add_cancel _ _⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (notMem_interior_standardHandlebody_iff hq.1).1 hq.2

/-- The middle of a vertical face is on the model. -/
theorem sideMiddle_mem_modelSurface : (!₂[1, 0, 0] : Space) ∈ modelSurface g f :=
  Or.inl (Or.inr ⟨by simp, by simp⟩)

/-- Nothing of the model is below height `-1`, or above height `4/3`. -/
theorem modelSurface_height {q : Space} (hq : q ∈ modelSurface g f) :
    -1 ≤ q 2 ∧ q 2 ≤ 4 / 3 := by
  rcases hq with (⟨x, hx, rfl⟩ | hq) | ⟨x, hx, rfl⟩
  · obtain ⟨-, -, h, h'⟩ := standardSurface_bounded hx
    simp [vertical]
    constructor <;> linarith
  · obtain ⟨h, h'⟩ := abs_le.1 hq.2
    constructor <;> linarith
  · obtain ⟨-, -, h, h'⟩ := standardSurface_bounded hx
    simp [vertical]
    constructor <;> linarith

/-- The origin is not on the model. -/
theorem zero_notMem_modelSurface : (0 : Space) ∉ modelSurface g f := by
  rintro ((⟨x, hx, e⟩ | h) | ⟨x, hx, e⟩)
  · have e2 := congrArg (fun q : Space => q 2) e
    simp [vertical] at e2
    linarith [(standardSurface_bounded hx).2.2.1]
  · simp [sideFaces] at h
  · have e2 := congrArg (fun q : Space => q 2) e
    simp [vertical] at e2
    linarith [(standardSurface_bounded hx).2.2.2]

end FiniteTypeFoundations.SurfaceSanity

end
