/-
Maps of a surface to space that are in general position along curves.
-/
import Canon.Lemmas.FloerApplications.Signs.Tangency.GenericParameters
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# General position along curves of a surface

A smooth map of a closed surface to space can be moved, off the zeros of a function, so that
finitely many curves are embedded there and the surface is immersed along them.

## Main results

* `FieldTheoryResults.RTDefect.FlatGraph.exists_generic`
-/

open Set Filter Topology Module Function
open scoped Manifold ContDiff

noncomputable section

namespace FieldTheoryResults.RTDefect.FlatGraph

/-- Evaluation at a vector that is not zero is onto. -/
theorem surjective_apply {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {w : W} (hw : w ≠ 0) :
    Surjective (ContinuousLinearMap.apply ℝ V w) := fun v => by
  obtain ⟨φ, hφ⟩ := SeparatingDual.exists_eq_one (R := ℝ) hw
  exact ⟨φ.smulRight v, by simp [hφ]⟩

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M] {m : ℕ} {e : M → EuclideanSpace ℝ (Fin m)} {χ : M → ℝ}
  {f : M → ℝ × ℝ × ℝ} {a b : ℝ → M}

/-- The map `f` moved by the linear map `L`. -/
def moved (e : M → EuclideanSpace ℝ (Fin m)) (χ : M → ℝ) (f : M → ℝ × ℝ × ℝ)
    (L : EuclideanSpace ℝ (Fin m) × ℝ →L[ℝ] ℝ × ℝ × ℝ) (x : M) : ℝ × ℝ × ℝ :=
  f x + χ x • ((0, 1, 0) + L (e x, 1))

omit [IsManifold (𝓡 2) ∞ M] in
/-- The parameters for which two curves meet in space but not on the surface. -/
theorem dimH_meeting_le (he : ContMDiff (𝓡 2) (𝓡 m) ∞ e) (hei : Injective e)
    (hχ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ χ) (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f)
    (ha : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ a) (hb : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ b) [T2Space M] :
    dimH {L | ∃ p : ℝ × ℝ, (χ (a p.1) ≠ 0 ∧ χ (b p.2) ≠ 0 ∧ a p.1 ≠ b p.2) ∧
      moved e χ f L (a p.1) = moved e χ f L (b p.2)} ≤
        ((finrank ℝ (EuclideanSpace ℝ (Fin m) × ℝ →L[ℝ] ℝ × ℝ × ℝ) - 1 : ℕ) : ENNReal) := by
  have hea : ContDiff ℝ ∞ fun s => (e (a s), (1 : ℝ)) :=
    ((he.comp ha).contDiff).prodMk contDiff_const
  have heb : ContDiff ℝ ∞ fun s => (e (b s), (1 : ℝ)) :=
    ((he.comp hb).contDiff).prodMk contDiff_const
  have hca : ContDiff ℝ ∞ (χ ∘ a) := (hχ.comp ha).contDiff
  have hcb : ContDiff ℝ ∞ (χ ∘ b) := (hχ.comp hb).contDiff
  have hfa : ContDiff ℝ ∞ (f ∘ a) := (hf.comp ha).contDiff
  have hfb : ContDiff ℝ ∞ (f ∘ b) := (hf.comp hb).contDiff
  let w : ℝ × ℝ → EuclideanSpace ℝ (Fin m) × ℝ := fun p =>
    χ (a p.1) • (e (a p.1), 1) - χ (b p.2) • (e (b p.2), 1)
  have hw : ContDiff ℝ 1 w :=
    (((hca.comp contDiff_fst).smul (hea.comp contDiff_fst)).sub
      ((hcb.comp contDiff_snd).smul (heb.comp contDiff_snd))).of_le (by simp)
  have hU : IsOpen {p : ℝ × ℝ | χ (a p.1) ≠ 0 ∧ χ (b p.2) ≠ 0 ∧ a p.1 ≠ b p.2} := by
    refine (isOpen_ne_fun (hca.continuous.comp continuous_fst) continuous_const).inter
      ((isOpen_ne_fun (hcb.continuous.comp continuous_snd) continuous_const).inter
        (isOpen_ne_fun (ha.continuous.comp continuous_fst) (hb.continuous.comp continuous_snd)))
  refine le_trans (dimH_mono ?_) (FarFloer.Signs.dimH_setOf_exists_apply_eq_le hU
    (L := fun p => ContinuousLinearMap.apply ℝ (ℝ × ℝ × ℝ) (w p))
    (b := fun p => f (b p.2) - f (a p.1) + (χ (b p.2) - χ (a p.1)) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)))
    ((ContinuousLinearMap.contDiff _).comp hw).contDiffOn
    (((hfb.comp contDiff_snd).sub (hfa.comp contDiff_fst)).add
      (((hcb.comp contDiff_snd).sub (hca.comp contDiff_fst)).smul contDiff_const)
      |>.of_le (by simp) |>.contDiffOn) (fun p hp => surjective_apply fun h => ?_) (by simp))
  · rintro L ⟨p, hp, h⟩
    refine ⟨p, hp, ?_⟩
    change L (w p) = _
    simp only [moved, smul_add] at h
    simp only [w, map_sub, map_smul, sub_smul]
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (sub_eq_zero.1 h)
    simp only [Prod.smul_snd, smul_eq_mul, mul_one] at h2
    rw [h2] at h1
    exact hp.2.2 (hei (smul_right_injective _ hp.2.1 h1))

/-- A direction in the plane with one coordinate equal to one. -/
def direction (i : Bool) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  if i then !₂[1, t] else !₂[t, 1]

/-- It is not zero. -/
theorem direction_ne_zero (i : Bool) (t : ℝ) : direction i t ≠ 0 := fun h => by
  cases i
  · simpa [direction] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  · simpa [direction] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h

/-- Every vector of the plane is a multiple of one. -/
theorem exists_eq_smul_direction (v : EuclideanSpace ℝ (Fin 2)) :
    ∃ (c : ℝ) (i : Bool) (t : ℝ), v = c • direction i t := by
  by_cases h : v 0 = 0
  · refine ⟨v 1, false, 0, ?_⟩
    ext j
    fin_cases j <;> simp [direction, h]
  · refine ⟨v 0, true, v 1 / v 0, ?_⟩
    ext j
    fin_cases j <;> simp [direction, mul_div_cancel₀ _ h]

/-- They depend smoothly on the parameter. -/
theorem contDiff_direction (i : Bool) : ContDiff ℝ ∞ (direction i) := by
  refine contDiff_euclidean.2 fun j => ?_
  cases i <;> fin_cases j <;> simp [direction] <;> fun_prop

/-- The differential of a map to a vector space in a chart. -/
theorem mfderiv_eq_fderiv_comp {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : M → V}
    {x₀ x : M} (hx : x ∈ (extChartAt (𝓡 2) x₀).source) (hg : ContMDiff (𝓡 2) 𝓘(ℝ, V) ∞ g) :
    mfderiv (𝓡 2) 𝓘(ℝ, V) g x =
      (fderiv ℝ (g ∘ (extChartAt (𝓡 2) x₀).symm) (extChartAt (𝓡 2) x₀ x)).comp
        (mfderiv (𝓡 2) (𝓡 2) (extChartAt (𝓡 2) x₀) x) := by
  have hT := (extChartAt (𝓡 2) x₀).map_source hx
  have hs : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (extChartAt (𝓡 2) x₀).symm (extChartAt (𝓡 2) x₀ x) :=
    (contMDiffOn_extChartAt_symm x₀).contMDiffAt ((isOpen_extChartAt_target x₀).mem_nhds hT)
  have hc : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (extChartAt (𝓡 2) x₀) x :=
    contMDiffAt_extChartAt' (by rwa [extChartAt_source] at hx)
  have h1 : g =ᶠ[𝓝 x] (g ∘ (extChartAt (𝓡 2) x₀).symm) ∘ extChartAt (𝓡 2) x₀ :=
    eventually_of_mem ((isOpen_extChartAt_source x₀).mem_nhds hx) fun y hy =>
      congrArg g ((extChartAt (𝓡 2) x₀).left_inv hy).symm
  rw [h1.mfderiv_eq, mfderiv_comp x ((hg.contMDiffAt.comp _ hs).mdifferentiableAt (by simp))
    (hc.mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  rfl

/-- The parameters for which the map is not immersive at some point of a curve in a chart. -/
theorem dimH_stopping_le (he : ContMDiff (𝓡 2) (𝓡 m) ∞ e)
    (hei : ∀ x, Injective (mfderiv (𝓡 2) (𝓡 m) e x)) (hχ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ χ)
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f) (ha : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ a) (x₀ : M)
    (i : Bool) :
    dimH {L | ∃ p : ℝ × ℝ, (χ (a p.1) ≠ 0 ∧ a p.1 ∈ (extChartAt (𝓡 2) x₀).source) ∧
      fderiv ℝ (moved e χ f L ∘ (extChartAt (𝓡 2) x₀).symm)
        (extChartAt (𝓡 2) x₀ (a p.1)) (direction i p.2) = 0} ≤
        ((finrank ℝ (EuclideanSpace ℝ (Fin m) × ℝ →L[ℝ] ℝ × ℝ × ℝ) - 1 : ℕ) : ENNReal) := by
  set φ := extChartAt (𝓡 2) x₀ with hφ
  have hT : IsOpen φ.target := isOpen_extChartAt_target x₀
  have hS : IsOpen φ.source := isOpen_extChartAt_source x₀
  have hφs : ContMDiffOn (𝓡 2) (𝓡 2) ∞ φ.symm φ.target := contMDiffOn_extChartAt_symm x₀
  have hφc : ContMDiffOn (𝓡 2) (𝓡 2) ∞ φ φ.source := by
    rw [hφ, extChartAt_source]
    exact contMDiffOn_extChartAt
  have hE : ContDiffOn ℝ ∞ (e ∘ φ.symm) φ.target := (he.comp_contMDiffOn hφs).contDiffOn
  have hX : ContDiffOn ℝ ∞ (χ ∘ φ.symm) φ.target := (hχ.comp_contMDiffOn hφs).contDiffOn
  have hF : ContDiffOn ℝ ∞ (f ∘ φ.symm) φ.target := (hf.comp_contMDiffOn hφs).contDiffOn
  let H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin m) × ℝ := fun z =>
    χ (φ.symm z) • (e (φ.symm z), 1)
  have hH : ContDiffOn ℝ ∞ H φ.target := hX.smul (hE.prodMk contDiffOn_const)
  let U : Set (ℝ × ℝ) := {p | χ (a p.1) ≠ 0 ∧ a p.1 ∈ φ.source}
  have hU : IsOpen U :=
    (isOpen_ne_fun ((hχ.continuous.comp ha.continuous).comp continuous_fst)
      continuous_const).inter (hS.preimage (ha.continuous.comp continuous_fst))
  have hz : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => φ (a p.1)) U := by
    refine contMDiffOn_iff_contDiffOn.1 (hφc.comp (t := φ.source)
      (ha.comp contDiff_fst.contMDiff).contMDiffOn fun p hp => hp.2)
  have hzm : MapsTo (fun p : ℝ × ℝ => φ (a p.1)) U φ.target := fun p hp => φ.map_source hp.2
  have hder : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      {g : EuclideanSpace ℝ (Fin 2) → V}, ContDiffOn ℝ ∞ g φ.target →
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ => fderiv ℝ g (φ (a p.1)) (direction i p.2)) U := by
    intro V _ _ g hg
    have h1 := (hg.fderiv_of_isOpen (m := 1) hT (by norm_cast)).comp (hz.of_le (by simp)) hzm
    exact h1.clm_apply (((contDiff_direction i).comp contDiff_snd).of_le (by simp)).contDiffOn
  refine le_trans (dimH_mono ?_) (FarFloer.Signs.dimH_setOf_exists_apply_eq_le hU
    (L := fun p => ContinuousLinearMap.apply ℝ (ℝ × ℝ × ℝ)
      (fderiv ℝ H (φ (a p.1)) (direction i p.2)))
    (b := fun p => -(fderiv ℝ (f ∘ φ.symm) (φ (a p.1)) (direction i p.2) +
      fderiv ℝ (χ ∘ φ.symm) (φ (a p.1)) (direction i p.2) • ((0 : ℝ), (1 : ℝ), (0 : ℝ))))
    ((ContinuousLinearMap.contDiff _).comp_contDiffOn (hder hH))
    ((hder hF).add ((hder hX).smul contDiffOn_const)).neg
    (fun p hp => surjective_apply fun h => ?_) (by simp))
  · rintro L ⟨p, hp, h⟩
    refine ⟨p, hp, ?_⟩
    change L (fderiv ℝ H (φ (a p.1)) (direction i p.2)) = _
    have hz' : φ.target ∈ 𝓝 (φ (a p.1)) := hT.mem_nhds (hzm hp)
    have e1 : moved e χ f L ∘ φ.symm = fun z => f (φ.symm z) +
        (χ (φ.symm z) • ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + L (H z)) := funext fun z => by
      simp only [moved, comp_apply, H, map_smul, smul_add]
    have dF := ((hF.contDiffAt hz').differentiableAt (by simp)).hasFDerivAt
    have dX := ((hX.contDiffAt hz').differentiableAt (by simp)).hasFDerivAt
    have dH := ((hH.contDiffAt hz').differentiableAt (by simp)).hasFDerivAt
    have hd := (dF.add ((dX.smul_const ((0 : ℝ), (1 : ℝ), (0 : ℝ))).add
      (L.hasFDerivAt.comp _ dH))).fderiv
    rw [e1] at h
    have h' := (DFunLike.congr_fun hd (direction i p.2)).symm.trans h
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply] at h'
    rw [neg_eq_iff_eq_neg.symm, neg_eq_iff_add_eq_zero]
    rw [← h']
    abel
  · have hz' : φ.target ∈ 𝓝 (φ (a p.1)) := hT.mem_nhds (hzm hp)
    have dE := ((hE.contDiffAt hz').differentiableAt (by simp)).hasFDerivAt
    have dX := ((hX.contDiffAt hz').differentiableAt (by simp)).hasFDerivAt
    have hd := (dX.smul (dE.prodMk (hasFDerivAt_const (1 : ℝ) _))).fderiv
    have h' := (DFunLike.congr_fun hd (direction i p.2)).symm.trans h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h'
    simp only [comp_apply, φ.left_inv hp.2, add_apply, smul_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.smulRight_apply, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, zero_apply, mul_zero,
      zero_add, smul_eq_mul, mul_one, Prod.fst_zero, Prod.snd_zero] at h1 h2
    rw [h2, zero_smul, add_zero] at h1
    have h3 := (smul_eq_zero.1 h1).resolve_left hp.1
    obtain ⟨w, hw⟩ := (isInvertible_mfderiv_extChartAt (I := 𝓡 2) hp.2).bijective.2
      (direction i p.2)
    refine direction_ne_zero i p.2 ?_
    have h4 : mfderiv (𝓡 2) (𝓡 m) e (a p.1) w = 0 := by
      rw [mfderiv_eq_fderiv_comp hp.2 he]
      exact (congrArg _ hw).trans h3
    rw [← hw, hei _ (h4.trans (map_zero _).symm), map_zero]
    rfl

/-- **Maps in general position.** -/
theorem exists_generic [CompactSpace M] [T2Space M] (hχ : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ χ)
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ f) {E : Type*} [Countable E] {c : E → ℝ → M}
    (hc : ∀ i, ContMDiff 𝓘(ℝ) (𝓡 2) ∞ (c i)) :
    ∃ h : M → ℝ × ℝ × ℝ, ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ h ∧ (∀ x, 0 < (h x).2.1) ∧
      (∀ i j s t, χ (c i s) ≠ 0 → χ (c j t) ≠ 0 →
        f (c i s) + χ (c i s) • h (c i s) = f (c j t) + χ (c j t) • h (c j t) → c i s = c j t) ∧
      ∀ i s, χ (c i s) ≠ 0 →
        Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun x => f x + χ x • h x) (c i s)) := by
  obtain ⟨m, e, he, hei, hed⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 2) (M := M)
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover (fun x : M => (extChartAt (𝓡 2) x).source)
    extChartAt_source_mem_nhds
  obtain ⟨R, hR⟩ := (isCompact_range (f := fun x => (e x, (1 : ℝ)))
    (he.continuous.prodMk continuous_const)).isBounded.exists_norm_le
  have : Nontrivial (EuclideanSpace ℝ (Fin m) × ℝ →L[ℝ] ℝ × ℝ × ℝ) := inferInstance
  have hd := FarFloer.Signs.dense_iInter_compl (ι := (E × E) ⊕ (E × t × Bool))
    (B := Sum.elim (fun i => {L | ∃ p : ℝ × ℝ, (χ (c i.1 p.1) ≠ 0 ∧ χ (c i.2 p.2) ≠ 0 ∧
        c i.1 p.1 ≠ c i.2 p.2) ∧ moved e χ f L (c i.1 p.1) = moved e χ f L (c i.2 p.2)})
      fun i => {L | ∃ p : ℝ × ℝ, (χ (c i.1 p.1) ≠ 0 ∧
        c i.1 p.1 ∈ (extChartAt (𝓡 2) (i.2.1 : M)).source) ∧
          fderiv ℝ (moved e χ f L ∘ (extChartAt (𝓡 2) (i.2.1 : M)).symm)
            (extChartAt (𝓡 2) (i.2.1 : M) (c i.1 p.1)) (direction i.2.2 p.2) = 0})
    (by
      rintro (⟨i, j⟩ | ⟨i, x₀, b⟩)
      · exact dimH_meeting_le he hei.injective hχ hf (hc i) (hc j)
      · exact dimH_stopping_le he hed hχ hf (hc i) x₀ b)
  obtain ⟨L, hL, hLs⟩ := hd.exists_mem_open (U := Metric.ball 0 (1 / (|R| + 1)))
    Metric.isOpen_ball ⟨0, by simp; positivity⟩
  have hsm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun x => ((0 : ℝ), (1 : ℝ), (0 : ℝ)) + L (e x, 1) :=
    contMDiff_const.add (L.contDiff.contMDiff.comp (he.prodMk_space contMDiff_const))
  refine ⟨fun x => (0, 1, 0) + L (e x, 1), hsm, fun x => ?_, fun i j s r hs hr h => ?_,
    fun i s hs => ?_⟩
  · have h1 : ‖L (e x, 1)‖ < 1 := by
      refine (L.le_opNorm_of_le ((hR _ (mem_range_self x)).trans (le_abs_self R))).trans_lt ?_
      rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at hLs
      nlinarith [norm_nonneg L]
    have h2 := (norm_snd_le (L (e x, 1)).2).trans_lt ((norm_snd_le (L (e x, 1))).trans_lt h1)
    have h3 := (norm_fst_le (L (e x, 1)).2).trans_lt ((norm_snd_le (L (e x, 1))).trans_lt h1)
    have := (abs_lt.1 h3).1
    simp only [Prod.snd_add, Prod.fst_add]
    linarith
  · by_contra hne
    exact mem_iInter.1 hL (Sum.inl (i, j)) ⟨(s, r), ⟨hs, hr, hne⟩, h⟩
  · obtain ⟨x₀, hx₀, hx⟩ := mem_iUnion₂.1 (ht.ge (mem_univ (c i s)))
    have hm : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (moved e χ f L) := hf.add (hχ.smul hsm)
    change Injective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) (moved e χ f L) (c i s))
    rw [mfderiv_eq_fderiv_comp hx hm]
    have hi : Injective (fderiv ℝ (moved e χ f L ∘ (extChartAt (𝓡 2) x₀).symm)
        (extChartAt (𝓡 2) x₀ (c i s))) := (injective_iff_map_eq_zero _).2 fun v hv => ?_
    · exact hi.comp (isInvertible_mfderiv_extChartAt hx).bijective.1
    obtain ⟨r, b, τ, rfl⟩ := exists_eq_smul_direction v
    rw [map_smul] at hv
    refine (smul_eq_zero.1 hv).elim (fun h => by rw [h, zero_smul]) fun h => ?_
    exact (mem_iInter.1 hL (Sum.inr (i, ⟨x₀, hx₀⟩, b)) ⟨(s, τ), ⟨hs, hx⟩, h⟩).elim

end FieldTheoryResults.RTDefect.FlatGraph
