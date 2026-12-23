/-
Surfaces on which the time has no local maximum, and their small shifts.
-/
import Canon.Bridge.Proofs.Knot.Movie.Exist.Existence
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# Small shifts of a surface without local maxima

If at every critical point of the time on a cobordism the second derivative is positive on some
vector, as for a Morse height with critical points of index `0` and `1` only, then so it is after
every small shift, and the time has no local maximum on the shifted surfaces.  So a property of
cobordisms between frames that is closed under the movies without deaths holds of every cobordism
isotopic to such a one.

## Main results

* `Knot.LinkCobordism.exists_forall_isShifted_not_isLocalMaxOn`.
* `Knot.IsMovieClosed.of_isotopicB_of_forall_hessian_pos`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Knot

open Canon (SpaceTime IsSmallShift)

namespace LinkCobordism

variable {n₀ n₁ : ℕ} {L₀ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- The first two derivatives of the time of a shifted point along a line in a parametrization. -/
theorem hasDerivAt_shiftedTime {φ : ℝ × ℝ → SpaceTime} {r : ℝ × ℝ} (hφ : ContDiffAt ℝ ∞ φ r)
    {w : SpaceTime → SpaceTime} (hw : ContDiff ℝ ∞ w) (v : ℝ × ℝ) :
    HasDerivAt (fun s : ℝ => (φ (r + s • v) + w (φ (r + s • v))).2)
        ((fderiv ℝ φ r v).2 + (fderiv ℝ w (φ r) (fderiv ℝ φ r v)).2) 0 ∧
      deriv (deriv fun s : ℝ => (φ (r + s • v) + w (φ (r + s • v))).2) 0 =
        (fderiv ℝ (fun x => fderiv ℝ φ x v) r v).2 +
          ((fderiv ℝ (fderiv ℝ w) (φ r) (fderiv ℝ φ r v) (fderiv ℝ φ r v)).2 +
            (fderiv ℝ w (φ r) (fderiv ℝ (fun x => fderiv ℝ φ x v) r v)).2) := by
  have hline : ∀ s : ℝ, HasDerivAt (fun s : ℝ => r + s • v) v s := fun s => by
    simpa using ((hasDerivAt_id s).smul_const v).const_add r
  have hcd : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 φ (r + s • v) :=
    (Continuous.tendsto' (f := fun s : ℝ => r + s • v) (by fun_prop) 0 r (by simp)).eventually
      ((hφ.of_le (by norm_cast)).eventually (by simp))
  have hd : ∀ s, ContDiffAt ℝ 2 φ (r + s • v) →
      HasDerivAt (fun s : ℝ => φ (r + s • v)) (fderiv ℝ φ (r + s • v) v) s := fun s h =>
    (h.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s (hline s)
  have hw1 : Differentiable ℝ w := hw.differentiable (by simp)
  have hsum : ∀ s, ContDiffAt ℝ 2 φ (r + s • v) →
      HasDerivAt (fun s : ℝ => (φ (r + s • v) + w (φ (r + s • v))).2)
        ((fderiv ℝ φ (r + s • v) v).2 +
          (fderiv ℝ w (φ (r + s • v)) (fderiv ℝ φ (r + s • v) v)).2) s := fun s h =>
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp_hasDerivAt s
      ((hd s h).add ((hw1 _).hasFDerivAt.comp_hasDerivAt s (hd s h))))
  have h0 : ContDiffAt ℝ 2 φ (r + (0 : ℝ) • v) := by
    simpa using hφ.of_le (m := 2) (by norm_cast)
  refine ⟨by simpa using hsum 0 h0, ?_⟩
  have heq : deriv (fun s : ℝ => (φ (r + s • v) + w (φ (r + s • v))).2) =ᶠ[𝓝 0] fun s =>
      (fderiv ℝ φ (r + s • v) v).2 +
        (fderiv ℝ w (φ (r + s • v)) (fderiv ℝ φ (r + s • v) v)).2 :=
    hcd.mono fun s h => (hsum s h).deriv
  rw [heq.deriv_eq]
  have hφ' : DifferentiableAt ℝ (fun x => fderiv ℝ φ x v) (r + (0 : ℝ) • v) :=
    ((h0.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
      (differentiableAt_const _)
  have h1 := hφ'.hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hline 0)
  have h2 := ((hw.fderiv_right (m := 1) (by norm_cast)).differentiable (by simp)
    (φ (r + (0 : ℝ) • v))).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hd 0 h0)
  have h3 := h2.clm_apply h1
  let π := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ
  have h4 := (π.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1).add
    (π.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3)
  simp only [zero_smul, add_zero, Function.comp_apply] at h4
  refine HasDerivAt.deriv ?_
  simp only [map_add, π, ContinuousLinearMap.coe_snd'] at h4
  exact h4

/-- A local maximum is no strict local minimum: the second derivative at it is not positive. -/
theorem not_deriv_deriv_pos_of_isLocalMax {g : ℝ → ℝ} (hmax : IsLocalMax g 0)
    (hc : ContinuousAt g 0) : ¬ 0 < deriv (deriv g) 0 := fun hpos => by
  have hmin := isLocalMin_of_deriv_deriv_pos hpos hmax.deriv_eq_zero hc
  have hconst : g =ᶠ[𝓝 0] fun _ => g 0 := by
    filter_upwards [hmax, hmin] with s h1 h2 using le_antisymm h1 h2
  rw [hconst.deriv.deriv_eq] at hpos
  simp at hpos

/-- If at every critical point of the time in a parametrization the second derivative is positive on
some vector, the time has no local maximum on any small shift of the surface. -/
theorem exists_forall_isShifted_not_isLocalMaxOn (S : LinkCobordism L₀ L₁)
    (h : ∀ V φ, IsPositiveChart S.carrier S.coframe V φ → ∀ q ∈ V,
      fderiv ℝ (fun r => (φ r).2) q = 0 →
        ∃ v, 0 < fderiv ℝ (fderiv ℝ fun r => (φ r).2) q v v) :
    ∃ η > 0, ∀ w, IsSmallShift η w → ∀ T, S.toSlab.IsShifted w T → ∀ p ∈ T.carrier,
      p.2 ∈ Ioo (0 : ℝ) 1 → ¬ IsLocalMaxOn (fun z : SpaceTime => z.2) T.carrier p := by
  suffices key : ∃ η > 0, ∀ w, IsSmallShift η w → ∀ T, S.toSlab.IsShifted w T →
      ∀ p ∈ S.surface, (p + w p).2 ∈ Ioo (0 : ℝ) 1 →
        ¬ IsLocalMaxOn (fun z : SpaceTime => z.2) T.carrier (p + w p) by
    obtain ⟨η, hη, key⟩ := key
    refine ⟨η, hη, fun w hw T hT p hp => ?_⟩
    rw [hT.carrier_eq] at hp
    obtain ⟨p₀, hp₀, rfl⟩ := hp
    exact key w hw T hT p₀ hp₀
  refine IsCompact.induction_on (p := fun A => ∃ η > 0, ∀ w, IsSmallShift η w → ∀ T,
    S.toSlab.IsShifted w T → ∀ p ∈ A, (p + w p).2 ∈ Ioo (0 : ℝ) 1 →
      ¬ IsLocalMaxOn (fun z : SpaceTime => z.2) T.carrier (p + w p)) S.isCompact'
    ⟨1, one_pos, fun _ _ _ _ p hp => hp.elim⟩
    (fun A B hAB ⟨η, hη, hB⟩ => ⟨η, hη, fun w hw T hT p hp => hB w hw T hT p (hAB hp)⟩)
    (fun A B ⟨η, hη, hA⟩ ⟨η', hη', hB⟩ => ⟨min η η', lt_min hη hη', fun w hw T hT p hp =>
      hp.elim (hA w (hw.mono (min_le_left _ _)) T hT p)
        (hB w (hw.mono (min_le_right _ _)) T hT p)⟩) fun p₀ hp₀ => ?_
  obtain ⟨V, φ, hV, q, hq, rfl⟩ := S.exists_chart' p₀ hp₀.1
  have hφ : ∀ r ∈ V, ContDiffAt ℝ ∞ φ r := fun r hr =>
    hV.contDiffOn.contDiffAt (hV.isOpen.mem_nhds hr)
  have hfd : ∀ r ∈ V, fderiv ℝ (fun r => (φ r).2) r =
      (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp (fderiv ℝ φ r) := fun r hr =>
    ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp r
      ((hφ r hr).differentiableAt (by simp)).hasFDerivAt).fderiv
  have hD : ∀ v, ∀ r ∈ V, ContDiffAt ℝ ∞ (fun x => fderiv ℝ φ x v) r := fun v r hr =>
    ((hφ r hr).fderiv_right (by norm_cast)).clm_apply contDiffAt_const
  obtain ⟨v, hv⟩ : ∃ v, (fderiv ℝ φ q v).2 ≠ 0 ∨
      0 < (fderiv ℝ (fun x => fderiv ℝ φ x v) q v).2 := by
    by_cases h0 : fderiv ℝ (fun r => (φ r).2) q = 0
    · obtain ⟨v, hv⟩ := h V φ hV q hq h0
      refine ⟨v, Or.inr ?_⟩
      have hev : (fderiv ℝ fun r => (φ r).2) =ᶠ[𝓝 q] fun r =>
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp (fderiv ℝ φ r) :=
        eventually_of_mem (hV.isOpen.mem_nhds hq) hfd
      have hd := ((hφ q hq).fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp)
      rw [hev.fderiv_eq, fderiv_clm_comp (differentiableAt_const _) hd] at hv
      rw [fderiv_clm_apply hd (differentiableAt_const _)]
      simpa using hv
    · obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ (fun r => (φ r).2) q v ≠ 0 := by
        by_contra hall
        exact h0 (ContinuousLinearMap.ext fun v => by_contra fun hne => hall ⟨v, hne⟩)
      exact ⟨v, Or.inl (by simpa [hfd q hq] using hv)⟩
  let D₁ : ℝ × ℝ → SpaceTime := fun r => fderiv ℝ φ r v
  let D₂ : ℝ × ℝ → SpaceTime := fun r => fderiv ℝ (fun x => fderiv ℝ φ x v) r v
  have hD₁ : ContinuousOn D₁ V := fun r hr => (hD v r hr).continuousAt.continuousWithinAt
  have hD₂ : ContinuousOn D₂ V := fun r hr =>
    (((hD v r hr).fderiv_right (m := 0) (by norm_cast)).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt
  set M := max ‖D₁ q‖ ‖D₂ q‖ + 1
  have hM : 0 < M := by positivity
  obtain ⟨c, hc, hcv⟩ : ∃ c > 0, c < |(D₁ q).2| ∨ c < (D₂ q).2 :=
    hv.elim (fun h => ⟨|(D₁ q).2| / 2, half_pos (abs_pos.2 h),
        Or.inl (half_lt_self (abs_pos.2 h))⟩)
      fun h => ⟨(D₂ q).2 / 2, half_pos h, Or.inr (half_lt_self h)⟩
  let V' := {r ∈ V | ‖D₁ r‖ < M ∧ ‖D₂ r‖ < M ∧ (c < |(D₁ r).2| ∨ c < (D₂ r).2)}
  have hV' : IsOpen V' := by
    refine isOpen_iff_mem_nhds.2 fun r ⟨hr, h1, h2, h3⟩ => ?_
    have hn := hV.isOpen.mem_nhds hr
    have hk : ∀ᶠ x in 𝓝 r, c < |(D₁ x).2| ∨ c < (D₂ x).2 :=
      h3.elim (fun h => (continuousAt_const.eventually_lt
          ((hD₁.continuousAt hn).snd.abs) h).mono fun _ => Or.inl)
        fun h => (continuousAt_const.eventually_lt (hD₂.continuousAt hn).snd h).mono fun _ => Or.inr
    filter_upwards [hn, (hD₁.continuousAt hn).norm.eventually_lt continuousAt_const h1,
      (hD₂.continuousAt hn).norm.eventually_lt continuousAt_const h2, hk] with x a b d e
    exact ⟨a, b, d, e⟩
  have hqV' : q ∈ V' := ⟨hq, lt_add_of_le_of_pos (le_max_left _ _) one_pos,
    lt_add_of_le_of_pos (le_max_right _ _) one_pos, hcv⟩
  obtain ⟨U, hU, himg⟩ := hV.exists_isOpen_image (fun r hr => hr.1) hV'
  have hqU : φ q ∈ U := (himg ▸ mem_image_of_mem φ hqV' : φ q ∈ S.carrier ∩ U).2
  refine ⟨S.surface ∩ U, inter_mem_nhdsWithin _ (hU.mem_nhds hqU), c / (M + M ^ 2),
    by positivity, fun w hw T hT p hp hpI hmax => ?_⟩
  obtain ⟨⟨hpc, hpI₀⟩, hpU⟩ := hp
  obtain ⟨r, ⟨hr, h1, h2, h3⟩, rfl⟩ : p ∈ φ '' V' := himg ▸ ⟨hpc, hpU⟩
  -- the point is inside the slab
  have hin : (φ r).2 ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_le_of_ne hpI₀.1 fun e => ?_, lt_of_le_of_ne hpI₀.2 fun e => ?_⟩
    · rw [hw.apply_eq_zero (Or.inl e.symm)] at hpI
      simp [← e] at hpI
    · rw [hw.apply_eq_zero (Or.inr e)] at hpI
      simp [e] at hpI
  set g : ℝ → ℝ := fun s => (φ (r + s • v) + w (φ (r + s • v))).2
  obtain ⟨hg1, hg2⟩ := hasDerivAt_shiftedTime (hφ r hr) hw.contDiff v
  have hline : Tendsto (fun s : ℝ => r + s • v) (𝓝 0) (𝓝 r) :=
    Continuous.tendsto' (by fun_prop) 0 r (by simp)
  have hcr : ContinuousAt φ r := (hφ r hr).continuousAt
  have hgmax : IsLocalMax g 0 := by
    have hto : Tendsto (fun s : ℝ => φ (r + s • v) + w (φ (r + s • v))) (𝓝 0)
        (𝓝[T.carrier] (φ r + w (φ r))) := by
      refine tendsto_nhdsWithin_iff.2 ⟨((hcr.tendsto.comp hline).add
        ((hw.contDiff.continuous.continuousAt.comp hcr).tendsto.comp hline)), ?_⟩
      filter_upwards [hline.eventually (hV.isOpen.mem_nhds hr),
        hline.eventually ((hcr.snd).preimage_mem_nhds (isOpen_Ioo.mem_nhds hin))] with s hs hs'
      rw [hT.carrier_eq]
      exact mem_image_of_mem _ ⟨hV.mapsTo hs, hs'.1.le, hs'.2.le⟩
    have := hto.eventually hmax
    show ∀ᶠ s in 𝓝 0, g s ≤ g 0
    simpa [g] using this
  have hb1 : |(fderiv ℝ w (φ r) (D₁ r)).2| ≤ c / (M + M ^ 2) * M :=
    (norm_snd_le _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hw.norm_fderiv_le _) h1.le (norm_nonneg _) (by positivity)))
  have hb2 : |(fderiv ℝ w (φ r) (D₂ r)).2| ≤ c / (M + M ^ 2) * M :=
    (norm_snd_le _).trans ((ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hw.norm_fderiv_le _) h2.le (norm_nonneg _) (by positivity)))
  have hb3 : |(fderiv ℝ (fderiv ℝ w) (φ r) (D₁ r) (D₁ r)).2| ≤ c / (M + M ^ 2) * M ^ 2 := by
    refine (norm_snd_le (fderiv ℝ (fderiv ℝ w) (φ r) (D₁ r) (D₁ r))).trans
      ((ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_)
    rw [show ∀ a : ℝ, a * M ^ 2 = a * M * M from fun a => by ring]
    gcongr
    exact hw.norm_fderiv_fderiv_le _
  have hcM : c / (M + M ^ 2) * M + c / (M + M ^ 2) * M ^ 2 = c := by field_simp
  rcases h3 with h3 | h3
  · have h0 := hgmax.hasDerivAt_eq_zero hg1
    have hpos : 0 ≤ c / (M + M ^ 2) * M ^ 2 := by positivity
    have e : |(D₁ r).2| = |(fderiv ℝ w (φ r) (D₁ r)).2| := by
      rw [eq_neg_of_add_eq_zero_left h0, abs_neg]
    linarith
  · refine not_deriv_deriv_pos_of_isLocalMax hgmax hg1.continuousAt ?_
    rw [hg2]
    linarith [neg_le_of_abs_le hb2, neg_le_of_abs_le hb3]

end LinkCobordism

/-- A property of cobordisms between frames that is closed under the movies without deaths holds
of every cobordism isotopic to one with, at every critical point of the time, a second derivative
positive on some vector. -/
theorem IsMovieClosed.of_isotopicB_of_forall_hessian_pos
    {P : ∀ {X Y : Σ P : Diagram.PD, P.Orientation} (F : Frame X) (G : Frame Y),
      LinkCobordism F.link G.link → Prop}
    (hP : IsMovieClosed P False) {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X}
    {G : Frame Y} {S S' : LinkCobordism F.link G.link} (hS : S.IsotopicB S')
    (h : ∀ V φ, IsPositiveChart S'.carrier S'.coframe V φ → ∀ q ∈ V,
      fderiv ℝ (fun r => (φ r).2) q = 0 →
        ∃ v, 0 < fderiv ℝ (fderiv ℝ fun r => (φ r).2) q v v) : P F G S :=
  let ⟨_, hη, hmax⟩ := S'.exists_forall_isShifted_not_isLocalMaxOn h
  hP.isotopic hS.symm (hP.all_of_forall_isShifted F G S' hη
    fun v hv T hT q hq hqI hq' => hmax v hv T hT q hq hqI hq')

end Knot

end
