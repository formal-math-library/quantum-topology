/-
A Morse function which is the model height on a tube, with a field which is the model field there.
-/
import Canon.Bridge.Proofs.Heegaard.Tunnel.TubeModel
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Knot.AdaptedFunction
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.OfMorse

/-!
# A height explicit on a tube

On a closed manifold the model height of a tube about a knot extends to a Morse function with a
gradient-like field which is, on the closed tube, the image of the model field.

## Main definitions and results

* `Bridge.IsTubeField T X`: the field is the image of the model field on the closed tube;
* `Bridge.exists_isGradientLike_isTubeField`: the Morse function and the field;
* `Bridge.IsTubeField.isLinearZero`: the two zeros on the knot.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Bridge

open Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Canon.ClosedOrientedManifold 3} {L : Knot.Link (𝓡 3) M.carrier 1}
  {T : Knot.Tube L}

/-- The field is the image of the model field over the closed unit disc. -/
def IsTubeField (T : Knot.Tube L) (X : M.carrier → E3) : Prop :=
  ∀ y, radialSq y ≤ 1 →
    X (tubeParam T y) = differential (𝓡 3) (𝓡 3) (tubeParam T) y (modelField y)

/-- The image of the model field does not depend on the period. -/
theorem differential_tubeParam_periodShift (T : Knot.Tube L) (k : ℤ) (y : E3) :
    differential (𝓡 3) (𝓡 3) (tubeParam T) (periodShift k y) (modelField (periodShift k y)) =
      differential (𝓡 3) (𝓡 3) (tubeParam T) y (modelField y) := by
  have hs : HasMFDerivAt (𝓡 3) (𝓡 3) (periodShift k) y (ContinuousLinearMap.id ℝ E3) :=
    ((hasFDerivAt_id y).add_const _).hasMFDerivAt
  have h := (((contMDiff_tubeParam T).mdifferentiableAt (by simp)
    (x := periodShift k y)).hasMFDerivAt.comp y hs).mfderiv
  rw [show tubeParam T ∘ periodShift k = tubeParam T from
    funext (tubeParam_periodShift T k)] at h
  rw [modelField_periodShift]
  exact (DFunLike.congr_fun h (modelField y)).symm

/-- The rate of a function along the image of a vector. -/
theorem differential_apply_image {T : Knot.Tube L} {u : M.carrier → ℝ} {F : E3 → ℝ} {y : E3}
    (hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u (tubeParam T y))
    (h : ∀ᶠ z in 𝓝 y, u (tubeParam T z) = F z) (v : E3) :
    differential (𝓡 3) 𝓘(ℝ, ℝ) u (tubeParam T y) (differential (𝓡 3) (𝓡 3) (tubeParam T) y v) =
      fderiv ℝ F y v := by
  have h1 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F y = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (u ∘ tubeParam T) y :=
    Filter.EventuallyEq.mfderiv_eq (h.mono fun z hz => hz.symm)
  rw [mfderiv_eq_fderiv,
    mfderiv_comp y hu ((contMDiff_tubeParam T).mdifferentiableAt (by simp))] at h1
  exact (DFunLike.congr_fun h1 v).symm

/-- A function which is the model height near a point is critical there only over a zero of the
model. -/
theorem isCriticalPoint_iff_of_eventually_height {u : M.carrier → ℝ} {y : E3}
    (hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u (tubeParam T y))
    (h : ∀ᶠ z in 𝓝 y, u (tubeParam T z) = modelHeight z) :
    IsCriticalPoint (𝓡 3) u (tubeParam T y) ↔ sin (y 0) = 0 ∧ radialSq y = 0 := by
  constructor
  · intro hc
    by_contra hne
    have hpos := modelField_pos (y := y) (by tauto)
    rw [← differential_apply_image hu h (modelField y),
      show differential (𝓡 3) 𝓘(ℝ, ℝ) u (tubeParam T y) = 0 from hc.2] at hpos
    exact lt_irrefl _ hpos
  · rintro ⟨hs, hr⟩
    have hF : fderiv ℝ modelHeight y = 0 := by
      obtain ⟨i, k, hi, e⟩ := exists_periodShift_axisPoint hs hr
      have hd : HasFDerivAt (fun z => modelHeight (axisPoint (i * π)) +
          ∑ l, morseSign i l * axisChart (i * π) z l ^ 2) (0 : E3 →L[ℝ] ℝ) (axisPoint (i * π)) := by
        have h0 : ∀ l, axisChart (i * π) (axisPoint (i * π)) l = 0 := fun l => by
          fin_cases l <;> simp [axisChart_apply, axisPoint_apply]
        have hl : ∀ l : Fin 3, HasFDerivAt
            (fun z => morseSign i l * axisChart (i * π) z l ^ 2) (0 : E3 →L[ℝ] ℝ)
              (axisPoint (i * π)) := fun l => by
          have h1 : DifferentiableAt ℝ (fun z => axisChart (i * π) z l) (axisPoint (i * π)) :=
            ((contDiff_piLp 2).1 (contDiff_axisChart _) l).differentiable (by simp) _
          simpa [h0 l] using (h1.hasFDerivAt.pow 2).const_mul (morseSign i l)
        simpa using (HasFDerivAt.fun_sum (u := Finset.univ) fun l _ => hl l).const_add
          (modelHeight (axisPoint (i * π)))
      rw [← funext (modelHeight_eq_sum hi)] at hd
      have hshift : HasFDerivAt (periodShift (-k)) (ContinuousLinearMap.id ℝ E3) y :=
        (hasFDerivAt_id y).add_const _
      have e' : periodShift (-k) y = axisPoint (i * π) := by
        rw [← e]
        ext l
        fin_cases l <;> simp [periodShift_apply]
      have := (e'.symm ▸ hd : HasFDerivAt modelHeight (0 : E3 →L[ℝ] ℝ)
        (periodShift (-k) y)).comp y hshift
      rw [show modelHeight ∘ periodShift (-k) = modelHeight from
        funext (modelHeight_periodShift _)] at this
      simpa using this.fderiv
    refine ⟨hu, ContinuousLinearMap.ext fun w => ?_⟩
    obtain ⟨v, rfl⟩ := (bijective_differential_tubeParam T y).2 w
    refine (differential_apply_image hu h v).trans ?_
    rw [hF]
    rfl

/-- The chart at the origin or at the saddle of a tube. -/
theorem exists_axisChart (T : Knot.Tube L) (i : ℕ) :
    ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M.carrier,
      ψ.source = tubeParam T '' axisBox (i * π) ∧ ∀ y ∈ axisBox (i * π),
        ψ (tubeParam T y) = axisChart (i * π) y ∧ ∀ v, differential (𝓡 3) (𝓡 3) ψ (tubeParam T y)
          (differential (𝓡 3) (𝓡 3) (tubeParam T) y v) = fderiv ℝ (axisChart (i * π)) y v :=
  exists_chart_of_isLocalDiffeomorph (isLocalDiffeomorph_tubeParam T) (isOpen_axisBox _)
    (injOn_tubeParam T fun y hy => hy.1.trans (by linarith [pi_pos]))
    (contDiff_axisChart _).contDiffOn (injOn_axisChart _) fun _ hy => bijective_fderiv_axisChart hy

/-- A function which is the model height near the core has a Morse chart there in which the image
of the model field is linear. -/
theorem exists_isMorseChart_axis (T : Knot.Tube L) {u : M.carrier → ℝ} {i : ℕ} (hi : i ≤ 1)
    (hu : ∀ z, radialSq z < 25 / 16 → u (tubeParam T z) = modelHeight z) :
    ∃ ψ, IsMorseChart (n := 3) u (tubeParam T (axisPoint (i * π))) i ψ ∧
      ψ.source = tubeParam T '' axisBox (i * π) ∧ ∀ y ∈ axisBox (i * π), ∀ l,
        differential (𝓡 3) (𝓡 3) ψ (tubeParam T y)
          (differential (𝓡 3) (𝓡 3) (tubeParam T) y (modelField y)) l =
            morseSign i l * ψ (tubeParam T y) l := by
  obtain ⟨ψ, hψ, hsrc, hval⟩ := exists_axisChart T i
  have hmem := axisPoint_mem_axisBox (i * π)
  refine ⟨ψ, ⟨hψ, hsrc ▸ mem_image_of_mem _ hmem, ?_, fun x hx => ?_⟩, hsrc, fun y hy l => ?_⟩
  · rw [(hval _ hmem).1]
    ext l
    fin_cases l <;> simp [axisChart_apply, axisPoint_apply]
  · rw [hsrc] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rw [hu _ hy.2, hu _ (hmem.2), (hval _ hy).1]
    exact modelHeight_eq_sum hi y
  · rw [(hval _ hy).2, (hval _ hy).1]
    exact fderiv_axisChart_modelField hi hy l

/-- A field which is the model field on the tube has a zero of index zero and one of index one on
the knot. -/
theorem IsTubeField.isLinearZero {X : M.carrier → E3} (hX : IsTubeField T X) {i : ℕ} (hi : i ≤ 1) :
    IsLinearZero X (tubeParam T (axisPoint (i * π))) i := by
  obtain ⟨ψ, hψ, hsrc, hval⟩ := exists_axisChart T i
  set W := axisBox (i * π) ∩ {y | radialSq y < 1}
  have hW : IsOpen W := (isOpen_axisBox _).inter
    (isOpen_lt (f := fun y : E3 => radialSq y) (by unfold radialSq; fun_prop) continuous_const)
  have hO : IsOpen (tubeParam T '' W) := (isLocalDiffeomorph_tubeParam T).isOpenMap W hW
  have hmem : axisPoint (i * π) ∈ W :=
    ⟨axisPoint_mem_axisBox _, by simp [radialSq, axisPoint_apply]⟩
  refine ⟨by omega, ψ.restr (tubeParam T '' W), restr_mem_maximalAtlas' hψ hO, ?_, ?_,
    fun x hx l => ?_⟩
  · rw [ψ.restr_source' _ hO, hsrc]
    exact ⟨mem_image_of_mem _ hmem.1, mem_image_of_mem _ hmem⟩
  · rw [OpenPartialHomeomorph.restr_apply, (hval _ hmem.1).1]
    ext l
    fin_cases l <;> simp [axisChart_apply, axisPoint_apply]
  · rw [ψ.restr_source' _ hO] at hx
    obtain ⟨y, hy, rfl⟩ := hx.2
    rw [hX y hy.2.le]
    change differential (𝓡 3) (𝓡 3) ψ _ _ l = _ * ψ _ l
    rw [(hval _ hy.1).2, (hval _ hy.1).1]
    exact fderiv_axisChart_modelField hi hy.1 l

/-- The points of the tube within a radius form a closed set. -/
theorem isClosed_image_radialSq_le (T : Knot.Tube L) (R : ℝ) :
    IsClosed (tubeParam T '' {y | radialSq y ≤ R}) := by
  set B : Set E3 := tubeCoords.symm '' (Icc 0 (2 * π) ×ˢ Metric.closedBall (0 : ℂ) (√R))
  have hB : IsCompact B := (isCompact_Icc.prod (isCompact_closedBall _ _)).image
    tubeCoords.symm.continuous
  have : tubeParam T '' {y | radialSq y ≤ R} = tubeParam T '' (B ∩ {y | radialSq y ≤ R}) := by
    refine subset_antisymm ?_ (image_mono inter_subset_right)
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨periodShift (-⌊y 0 / (2 * π)⌋) y, ⟨⟨tubeCoords (periodShift (-⌊y 0 / (2 * π)⌋) y),
      ⟨?_, ?_⟩, tubeCoords.symm_apply_apply _⟩, by simpa using hy⟩, tubeParam_periodShift T _ y⟩
    · have hq := Int.floor_le (y 0 / (2 * π))
      have hq' := Int.lt_floor_add_one (y 0 / (2 * π))
      have e : y 0 / (2 * π) * (2 * π) = y 0 := div_mul_cancel₀ _ two_pi_pos.ne'
      rw [tubeCoords_fst, (periodShift_apply _ _).1]
      push_cast
      constructor <;> nlinarith [two_pi_pos]
    · rw [mem_closedBall_zero_iff]
      refine Real.le_sqrt_of_sq_le ?_
      rw [norm_sq_tubeCoords, radialSq_periodShift]
      exact hy
  rw [this]
  exact ((hB.inter_right (isClosed_le (f := fun y : E3 => radialSq y)
    (by unfold radialSq; fun_prop) continuous_const)).image
      (contMDiff_tubeParam T).continuous).isClosed

/-- Near each point of the tube the image of the model field is a smooth field. -/
theorem exists_localField (T : Knot.Tube L) (y₀ : E3) :
    ∃ W, IsOpen W ∧ y₀ ∈ W ∧ InjOn (tubeParam T) W ∧ ∃ V : M.carrier → E3,
      ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, V x⟩ : TangentBundle (𝓡 3) M.carrier)) (tubeParam T '' W) ∧
      ∀ y ∈ W, V (tubeParam T y) = differential (𝓡 3) (𝓡 3) (tubeParam T) y (modelField y) := by
  set W : Set E3 := {y | |y 0 - y₀ 0| < π}
  have hW : IsOpen W := isOpen_lt (f := fun y : E3 => |y 0 - y₀ 0|) (by fun_prop) continuous_const
  have hinj : InjOn (tubeParam T) W := injOn_tubeParam T fun y hy => hy
  set g := invFunOn (tubeParam T) W
  refine ⟨W, hW, by simp [W, pi_pos], hinj,
    fun x => differential (𝓡 3) (𝓡 3) (tubeParam T) (g x) (modelField (g x)), ?_,
    fun y hy => by simp only [g, hinj.leftInvOn_invFunOn hy]⟩
  have hsec : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun y : E3 => (⟨y, modelField y⟩ : TangentBundle (𝓡 3) E3) :=
    contMDiff_vectorSpace_iff_contDiff.2 contDiff_modelField
  have hmap := ((contMDiff_tubeParam T).contMDiff_tangentMap (m := ∞) le_rfl).comp hsec
  rintro _ ⟨y, hy, rfl⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hg := (contMDiffAt_invFunOn_of_injOn hW hinj hy (isLocalDiffeomorph_tubeParam T y))
  refine ((hmap _).comp _ hg.1).congr_of_eventuallyEq ?_
  filter_upwards [hg.2] with x ⟨z, hz, hzx⟩
  subst hzx
  simp only [comp_apply, tangentMap, g, hinj.leftInvOn_invFunOn hz]
  rfl

/-- A smooth function which is the model height on the middle of the tube is Morse near it and
can be taken with values in the unit interval. -/
theorem exists_height (T : Knot.Tube L) : ∃ g : M.carrier → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g ∧
    (∀ x, g x ∈ Ioo (0 : ℝ) 1) ∧ ∀ y, radialSq y ≤ 9 / 4 → g (tubeParam T y) = modelHeight y := by
  set t : M.carrier → Set ℝ := fun x => {v | v ∈ Ioo (0 : ℝ) 1 ∧
    ∀ y, radialSq y ≤ 9 / 4 → tubeParam T y = x → v = modelHeight y}
  have ht : ∀ x, Convex ℝ (t x) := fun x u hu v hv a b ha hb hab =>
    ⟨convex_Ioo (0 : ℝ) 1 hu.1 hv.1 ha hb hab, fun y hy e => by
      rw [hu.2 y hy e, hv.2 y hy e, ← add_smul, hab, one_smul]⟩
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) (𝓡 3) ht
    fun x₀ => by
    by_cases hx : x₀ ∈ tubeParam T '' {y | radialSq y ≤ 9 / 4}
    · obtain ⟨y₀, hy₀, rfl⟩ := hx
      obtain ⟨W, hW, hyW, hinj, -⟩ := exists_localField T y₀
      set W' := W ∩ {y | radialSq y < 4}
      have hW' : IsOpen W' := hW.inter
        (isOpen_lt (f := fun y : E3 => radialSq y) (by unfold radialSq; fun_prop) continuous_const)
      have hy4 : y₀ ∈ W' := ⟨hyW, show radialSq y₀ < 4 from lt_of_le_of_lt hy₀ (by norm_num)⟩
      have hinj' : InjOn (tubeParam T) W' := hinj.mono inter_subset_left
      refine ⟨tubeParam T '' W',
        ((isLocalDiffeomorph_tubeParam T).isOpenMap W' hW').mem_nhds (mem_image_of_mem _ hy4),
        modelHeight ∘ invFunOn (tubeParam T) W', ?_, ?_⟩
      · rintro _ ⟨y, hy, rfl⟩
        exact (contDiff_modelHeight.contMDiff.contMDiffAt.comp _ (contMDiffAt_invFunOn_of_injOn
          hW' hinj' hy (isLocalDiffeomorph_tubeParam T y)).1).contMDiffWithinAt
      · rintro _ ⟨y, hy, rfl⟩
        simp only [comp_apply, hinj'.leftInvOn_invFunOn hy]
        refine ⟨?_, fun z _ e => ?_⟩
        · have h1 := neg_one_le_cos (y 0)
          have h2 := cos_le_one (y 0)
          have h3 : radialSq y < 4 := hy.2
          have h4 : 0 ≤ radialSq y := by unfold radialSq; positivity
          unfold modelHeight
          constructor <;> linarith
        · obtain ⟨k, rfl⟩ := (tubeParam_eq_iff T).1 e
          exact (modelHeight_periodShift k y).symm
    · exact ⟨_, (isClosed_image_radialSq_le T (9 / 4)).isOpen_compl.mem_nhds hx, fun _ => 1 / 2,
        contMDiffOn_const, fun x hx' => ⟨by norm_num, fun y hy e => absurd ⟨y, hy, e⟩ hx'⟩⟩
  exact ⟨g, g.contMDiff, fun x => (hg x).1, fun y hy => (hg _).2 y hy rfl⟩

/-- Every tube about a knot has a Morse function with a gradient-like field which is the model
field on the closed tube. -/
theorem exists_isGradientLike_isTubeField (T : Knot.Tube L) :
    ∃ (f : M.carrier → ℝ) (X : M.carrier → E3), IsMorseFunction (𝓡 3) f ∧ IsGradientLike f X ∧
      IsTubeField T X ∧
      ∀ p ∈ T.closedTube, IsCriticalPoint (𝓡 3) f p → p = tubeParam T (axisPoint ((0 : ℕ) * π)) ∨
        p = tubeParam T (axisPoint ((1 : ℕ) * π)) := by
  obtain ⟨g, hgs, hgI, hg⟩ := exists_height T
  set C := tubeParam T '' {y | radialSq y ≤ 25 / 16}
  have hC : IsClosed C := isClosed_image_radialSq_le T _
  have hrad : Continuous fun y : E3 => radialSq y := by unfold radialSq; fun_prop
  have near : ∀ {u : M.carrier → ℝ} {R : ℝ} {y : E3}, radialSq y < R →
      (∀ z, radialSq z < R → u (tubeParam T z) = modelHeight z) →
        ∀ᶠ z in 𝓝 y, u (tubeParam T z) = modelHeight z := fun hy hu =>
    eventually_of_mem ((isOpen_lt hrad continuous_const).mem_nhds hy) hu
  have haxis : ∀ {y : E3}, sin (y 0) = 0 → radialSq y = 0 → ∃ i : ℕ, i ≤ 1 ∧
      tubeParam T y = tubeParam T (axisPoint (i * π)) := fun hs hr => by
    obtain ⟨i, k, hi, rfl⟩ := exists_periodShift_axisPoint hs hr
    exact ⟨i, hi, tubeParam_periodShift T k _⟩
  have hnear : ∀ x ∈ C, ∀ᶠ z in 𝓝 x,
      IsCriticalPoint (𝓡 3) g z → IsNondegenerateCriticalPoint (𝓡 3) g z := by
    rintro _ ⟨y, hy, rfl⟩
    refine eventually_of_mem (((isLocalDiffeomorph_tubeParam T).isOpenMap _
      (isOpen_lt hrad continuous_const)).mem_nhds (mem_image_of_mem _
        (show y ∈ {z | radialSq z < 9 / 4} from
          lt_of_le_of_lt (show radialSq y ≤ 25 / 16 from hy) (by norm_num)))) ?_
    rintro _ ⟨z, hz, rfl⟩ hc
    obtain ⟨hs, hr⟩ := (isCriticalPoint_iff_of_eventually_height
      (hgs.mdifferentiableAt (by simp)) (near hz fun w hw => hg w hw.le)).1 hc
    obtain ⟨i, hi, e⟩ := haxis hs hr
    obtain ⟨ψ, hψ, -⟩ := exists_isMorseChart_axis T hi fun w hw => hg w (hw.le.trans (by norm_num))
    rw [e]
    exact hψ.isNondegenerateCriticalPoint (hgs.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))
  obtain ⟨f₁, hf₁, -, hf₁g⟩ := exists_isMorseFunction_eq_near hgs hC
    (by simp [ModelWithCorners.Boundaryless.boundary_eq_empty]) hnear fun x _ => hgI x
  obtain ⟨f, hf, hfC, -, hiff, hcharts⟩ := exists_isMorseFunction_forall_isMorseChart hf₁ hC
  have hfm : ∀ z, radialSq z < 25 / 16 → f (tubeParam T z) = modelHeight z := fun z hz => by
    rw [hfC ⟨z, hz.le, rfl⟩, (hf₁g _ ⟨z, hz.le, rfl⟩).eq_of_nhds]
    exact hg z (hz.le.trans (by norm_num))
  have hcrit : ∀ {y}, radialSq y < 25 / 16 →
      (IsCriticalPoint (𝓡 3) f (tubeParam T y) ↔ sin (y 0) = 0 ∧ radialSq y = 0) := fun hy =>
    isCriticalPoint_iff_of_eventually_height (hf.1.mdifferentiableAt (by simp)) (near hy hfm)
  set t : (x : M.carrier) → Set (TangentSpace (𝓡 3) x) := fun x => {v | ∀ y, radialSq y ≤ 1 →
    tubeParam T y = x → v = differential (𝓡 3) (𝓡 3) (tubeParam T) y (modelField y)}
  have ht : ∀ x, Convex ℝ (t x) := fun x u hu v hv a b _ _ hab y hy e => by
    rw [hu y hy e, hv y hy e]
    exact (add_smul a b _).symm.trans (by rw [hab]; exact one_smul ℝ _)
  have hK : IsClosed T.closedTube := T.isCompact_closedTube.isClosed
  obtain ⟨X, hX, hXt⟩ := exists_isGradientLike_mem_of_forall_isMorseChart hf t ht (fun p hp => by
    by_cases hpC : p ∈ C
    · obtain ⟨y, hy, rfl⟩ := hpC
      rcases (show radialSq y ≤ 25 / 16 from hy).lt_or_eq with hlt | heq
      · obtain ⟨hs, hr⟩ := (hcrit hlt).1 hp
        obtain ⟨i, hi, e⟩ := haxis hs hr
        obtain ⟨ψ, hψ, hsrc, hlin⟩ := exists_isMorseChart_axis T hi hfm
        refine ⟨i, ψ, e ▸ hψ, fun x hx v hv y' _ hy'e => ?_⟩
        rw [hsrc] at hx
        obtain ⟨z, hz, rfl⟩ := hx
        obtain ⟨k, rfl⟩ := (tubeParam_eq_iff T).1 hy'e
        rw [differential_tubeParam_periodShift]
        refine ((isLocalDiffeomorphAt_of_mem_maximalAtlas hψ.1
          (hsrc ▸ mem_image_of_mem _ hz)).mfderivToContinuousLinearEquiv (by simp)).injective
            (hv.trans ?_)
        ext l
        exact (hlin z hz l).symm
      · have h0 := (isCriticalPoint_iff_of_eventually_height (hgs.mdifferentiableAt (by simp))
          (near (R := 9 / 4) (by rw [heq]; norm_num) fun w hw => hg w hw.le)).1
            ((isCriticalPoint_iff_of_eventuallyEq (hf₁g _ ⟨y, hy, rfl⟩)).1 ((hiff _).1 hp))
        linarith [h0.2]
    · obtain ⟨i, φ, hφ⟩ := hcharts p ((hiff p).1 hp) hpC
      have hpK : p ∉ T.closedTube := fun h => by
        obtain ⟨y, hy, rfl⟩ := exists_of_mem_closedTube T h
        exact hpC ⟨y, hy.trans (by norm_num), rfl⟩
      refine ⟨i, _, hφ.restr hK.isOpen_compl hpK fun _ _ => rfl, fun x hx v _ y hy e => ?_⟩
      rw [φ.restr_source' _ hK.isOpen_compl] at hx
      exact absurd (e ▸ (tubeParam_mem_closedTube_iff T).2 hy) hx.2) fun x₀ hx₀ => by
    by_cases hxK : x₀ ∈ T.closedTube
    · obtain ⟨y₀, hy₀, rfl⟩ := exists_of_mem_closedTube T hxK
      obtain ⟨W, hW, hyW, hinj, V, hVs, hV⟩ := exists_localField T y₀
      set W' := W ∩ ({y | radialSq y < 25 / 16} ∩
        {y | 0 < fderiv ℝ modelHeight y (modelField y)})
      have hW' : IsOpen W' := hW.inter ((isOpen_lt hrad continuous_const).inter
        (isOpen_lt continuous_const ((contDiff_modelHeight.continuous_fderiv (by simp)).clm_apply
          contDiff_modelField.continuous)))
      have hy' : radialSq y₀ < 25 / 16 := lt_of_le_of_lt hy₀ (by norm_num)
      refine ⟨tubeParam T '' W', ((isLocalDiffeomorph_tubeParam T).isOpenMap W' hW').mem_nhds
        (mem_image_of_mem _ ⟨hyW, hy', modelField_pos ?_⟩), V,
        hVs.mono (image_mono inter_subset_left), ?_⟩
      · by_contra! h
        exact hx₀ ((hcrit hy').2 h)
      rintro _ ⟨y, hy, rfl⟩
      rw [hV y hy.1]
      refine ⟨?_, fun z _ e => ?_⟩
      · rw [differential_apply_image (hf.1.mdifferentiableAt (by simp)) (near hy.2.1 hfm)]
        exact hy.2.2
      · obtain ⟨k, rfl⟩ := (tubeParam_eq_iff T).1 e
        exact (differential_tubeParam_periodShift T k y).symm
    · obtain ⟨U, hU, V, hV, hpos⟩ := exists_local_field_pos hf.1 hx₀
      exact ⟨U ∩ T.closedTubeᶜ, inter_mem hU (hK.isOpen_compl.mem_nhds hxK), V,
        hV.mono inter_subset_left, fun x hx => ⟨hpos x hx.1, fun y hy e =>
          absurd (e ▸ (tubeParam_mem_closedTube_iff T).2 hy) hx.2⟩⟩
  refine ⟨f, X, hf, hX, fun y hy => hXt _ y hy rfl, fun p hp hc => ?_⟩
  obtain ⟨y, hy, rfl⟩ := exists_of_mem_closedTube T hp
  obtain ⟨hs, hr⟩ := (hcrit (lt_of_le_of_lt hy (by norm_num))).1 hc
  obtain ⟨i, hi, e⟩ := haxis hs hr
  interval_cases i
  exacts [Or.inl e, Or.inr e]

end Bridge

end
