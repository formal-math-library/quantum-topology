/-
Concordance of links by smoothly embedded annuli with any behaviour at the ends.
-/
import Canon.Knot.Concordance
import Canon.Knot.LinkConcordance
import Canon.Lemmas.Checks.Knot.AnnulusEnds
import Canon.Lemmas.Knot.Concordance
import Canon.Topology.Knot.Clasper.BandKit
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Concordance without product ends

Two links of a compact manifold `M`, such as the three-sphere, are concordant when they are the two
ends of disjoint annuli `S¹ × [0, 1]` smoothly embedded in `M × [0, 1]`.  The definition of
`Knot.Link.Concordant` asks in addition that the annuli are products near their ends.  We show that
this makes no difference: every family of disjoint smooth embeddings of `S¹ × [0, 1]`, tangent to
the ends or not, can be replaced by one with product ends.

Here a smooth embedding of the compact annulus is an injective smooth map with injective
differentials, for the smooth structures with boundary of `S¹ × [0, 1]` and `M × [0, 1]`.

## Main results

* `Checks.AnnulusEnds.concordant_iff_exists_annuli`: links of a compact manifold.
* `Checks.AnnulusEnds.concordant_iff_exists_annulus`: knots of a compact manifold.
-/

open Set Knot
open scoped ContDiff Manifold

noncomputable section

namespace Checks.AnnulusEnds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The strip winds onto the annulus `S¹ × [0, 1]`. -/
def wind (z : ℝ × ℝ) : Circle × unitInterval := (Circle.exp z.1, projIcc 0 1 zero_le_one z.2)

/-- The lower edge of the strip winds round the lower end of the annulus. -/
theorem wind_zero (t : ℝ) : wind (t, 0) = (Circle.exp t, 0) :=
  Prod.ext rfl (projIcc_left zero_le_one)

/-- The upper edge of the strip winds round the upper end of the annulus. -/
theorem wind_one (t : ℝ) : wind (t, 1) = (Circle.exp t, 1) :=
  Prod.ext rfl (projIcc_right zero_le_one)

/-- The covering of the annulus by the strip is smooth up to the edges. -/
theorem contMDiffOn_wind :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡∂ 1)) ∞ wind strip :=
  (contMDiff_circleExp.comp contDiff_fst.contMDiff).contMDiffOn.prodMk
    ((contMDiffOn_projIcc (x := 0) (y := 1)).comp contDiff_snd.contMDiff.contMDiffOn
      fun _ hz => hz.2)

/-- The annulus `S¹ × [0, 1]` in the space `ℂ × ℝ`. -/
def spaceAnnulus (p : Circle × unitInterval) : ℂ × ℝ := (p.1, p.2)

/-- The annulus lies smoothly in space. -/
theorem contMDiff_spaceAnnulus :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ × ℝ) ∞ spaceAnnulus := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have h : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun z : Circle => (z : ℂ) := contMDiff_coe_sphere
  exact (h.comp contMDiff_fst).prodMk_space (contMDiff_subtypeVal_Icc.comp contMDiff_snd)

/-- The differential of the annulus in space, in the coordinates of the strip. -/
theorem hasFDerivWithinAt_spaceAnnulus_wind {z : ℝ × ℝ} (hz : z ∈ strip) :
    HasFDerivWithinAt (spaceAnnulus ∘ wind)
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Complex.exp (z.1 * Complex.I) * Complex.I)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) strip z := by
  have h2 : HasDerivAt (fun t : ℝ => Complex.exp (t * Complex.I))
      (Complex.exp (z.1 * Complex.I) * Complex.I) z.1 := by
    simpa using ((hasDerivAt_id z.1).ofReal_comp.mul_const Complex.I).cexp
  have h3 : HasFDerivAt (fun z : ℝ × ℝ => (Complex.exp (z.1 * Complex.I), z.2))
      (((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (Complex.exp (z.1 * Complex.I) * Complex.I)).prod
        (ContinuousLinearMap.snd ℝ ℝ ℝ)) z := by
    refine (HasFDerivAt.congr_fderiv (h2.hasFDerivAt.comp z hasFDerivAt_fst) ?_).prodMk
      hasFDerivAt_snd
    ext <;> simp
  refine HasFDerivWithinAt.congr' h3.hasFDerivWithinAt (fun w hw => ?_) hz
  simp only [Function.comp_apply, spaceAnnulus, wind, Circle.coe_exp, projIcc_of_mem _ hw.2]

/-- The strip is immersed in the annulus, up to its boundary. -/
theorem injective_mfderivWithin_wind {z : ℝ × ℝ} (hz : z ∈ strip) :
    Function.Injective (mfderivWithin 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡∂ 1)) wind strip z) := by
  have h2 := mfderiv_comp_mfderivWithin (I' := (𝓡 1).prod (𝓡∂ 1)) (I'' := 𝓘(ℝ, ℂ × ℝ)) z
    (contMDiff_spaceAnnulus.mdifferentiableAt (by simp))
    ((contMDiffOn_wind z hz).mdifferentiableWithinAt (by simp))
    (uniqueDiffOn_strip z hz).uniqueMDiffWithinAt
  rw [mfderivWithin_eq_fderivWithin,
    (hasFDerivWithinAt_spaceAnnulus_wind hz).fderivWithin (uniqueDiffOn_strip z hz)] at h2
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h3 := congrArg (fun A => A v) h2
  simp only [ContinuousLinearMap.comp_apply] at h3
  rw [hv, map_zero] at h3
  obtain ⟨h4, h5⟩ := Prod.mk.inj h3
  exact Prod.ext ((smul_eq_zero.1 h4).resolve_right (by simp)) h5

/-- An injective immersion `j` of `M` gives one of `M × [0, 1]`. -/
theorem injective_mfderiv_prod_val {j : M → V} (hj : ContMDiff I 𝓘(ℝ, V) ∞ j)
    (hj' : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, V) j x)) (p : M × unitInterval) :
    Function.Injective (mfderiv (I.prod (𝓡∂ 1)) 𝓘(ℝ, V × ℝ)
      (fun q : M × unitInterval => (j q.1, (q.2 : ℝ))) p) := by
  have h1 := (hj.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    (hasMFDerivAt_fst (I := I) (I' := 𝓡∂ 1) p)
  have h2 := ((contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    (hasMFDerivAt_snd (I := I) (I' := 𝓡∂ 1) p)
  have h : HasMFDerivAt (I.prod (𝓡∂ 1)) 𝓘(ℝ, V × ℝ)
      (fun q : M × unitInterval => (j q.1, (q.2 : ℝ))) p _ :=
    ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
  rw [h.mfderiv]
  intro v w hvw
  obtain ⟨h3, h4⟩ := Prod.mk.inj hvw
  exact Prod.ext (hj' _ h3) (SmoothBandKit.mfderiv_val_injective _ h4)

/-- The annuli `f i` of `M × [0, 1]` in the space `V × ℝ`, as periodic maps of the strip. -/
def unwound {ι : Type*} (j : M → V) (f : ι → Circle × unitInterval → M × unitInterval) (i : ι)
    (z : ℝ × ℝ) : V × ℝ :=
  (j (f i (wind z)).1, (f i (wind z)).2)

/-- Disjoint smoothly embedded annuli in `M × [0, 1]` are such annuli in `V × [0, 1]`. -/
theorem isAnnuli_unwound {ι : Type*} {f : ι → Circle × unitInterval → M × unitInterval} {j : M → V}
    (hf : ∀ i, ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞ (f i))
    (hf' : ∀ i p, Function.Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) (f i) p))
    (hinj : ∀ i i' p p', f i p = f i' p' → i = i' ∧ p = p')
    (h0 : ∀ i z, (f i (z, 0)).2 = 0) (h1 : ∀ i z, (f i (z, 1)).2 = 1)
    (hj : ContMDiff I 𝓘(ℝ, V) ∞ j) (hji : Function.Injective j)
    (hj' : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, V) j x)) : IsAnnuli (unwound j f) := by
  have hJ : ContMDiff (I.prod (𝓡∂ 1)) 𝓘(ℝ, V × ℝ) ∞
      fun q : M × unitInterval => (j q.1, (q.2 : ℝ)) :=
    (hj.comp contMDiff_fst).prodMk_space (contMDiff_subtypeVal_Icc.comp contMDiff_snd)
  refine ⟨fun i => ?_, fun i t u => ?_, fun i t => ?_, fun i t => ?_,
    fun i z _ => (f i (wind z)).2.2, fun i i' z hz w hw he => ?_, fun i z hz => ?_⟩
  · exact ((hJ.comp (hf i)).comp_contMDiffOn contMDiffOn_wind).contDiffOn.of_le (by simp)
  · simp only [unwound, wind, Circle.periodic_exp t]
  · simp only [unwound, wind_zero, h0, Icc.coe_zero]
  · simp only [unwound, wind_one, h1, Icc.coe_one]
  · obtain ⟨e1, e2⟩ := Prod.mk.inj he
    obtain ⟨h2, h3⟩ := hinj i i' _ _ (Prod.ext (hji e1) (Subtype.ext e2))
    obtain ⟨h4, h5⟩ := Prod.mk.inj h3
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h4
    exact ⟨h2, (strictMonoOn_projIcc zero_le_one).injOn hz.2 hw.2 h5, k, by linarith⟩
  · have hF : MDifferentiableAt ((𝓡 1).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) (f i) (wind z) :=
      (hf i).mdifferentiableAt (by simp)
    have h2 := mfderiv_comp_mfderivWithin (I' := (𝓡 1).prod (𝓡∂ 1)) (I'' := 𝓘(ℝ, V × ℝ)) z
      ((hJ.comp (hf i)).mdifferentiableAt (by simp))
      ((contMDiffOn_wind z hz).mdifferentiableWithinAt (by simp))
      (uniqueDiffOn_strip z hz).uniqueMDiffWithinAt
    rw [mfderivWithin_eq_fderivWithin] at h2
    rw [show fderivWithin ℝ (unwound j f i) strip z = _ from h2]
    have h3 := Annulus.injective_mfderiv_comp hF (hJ.mdifferentiableAt (by simp)) (hf' i _)
      (injective_mfderiv_prod_val hj hj' _)
    exact h3.comp (injective_mfderivWithin_wind hz)

/-- The annulus `f` of `M × [0, 1]`, bent to a product near its ends and continued by products over
its two boundary curves. -/
def bent (φ ψ : ℝ → ℝ) (c : ℝ) (f : Circle × unitInterval → M × unitInterval) (p : ℝ × ℝ) : M × ℝ :=
  ((f (wind (p.1, φ p.2))).1, c * (f (wind (p.1, φ p.2))).2 + ψ p.2)

/-- Disjoint annuli `S¹ × [0, 1]` in `M × [0, 1]` that join two links can be bent to a concordance,
by a change of the height within any distance of their ends, if the manifold has an injective
immersion in a normed space. -/
theorem exists_bent_annuli {n : ℕ} {L L' : Link I M n}
    {f : Fin n → Circle × unitInterval → M × unitInterval} {j : M → V}
    (hf : ∀ i, ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞ (f i))
    (hf' : ∀ i p, Function.Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) (f i) p))
    (hinj : ∀ i i' p p', f i p = f i' p' → i = i' ∧ p = p')
    (h0 : ∀ i t, f i (Circle.exp t, 0) = (L i t, 0))
    (h1 : ∀ i t, f i (Circle.exp t, 1) = (L' i t, 1))
    (hj : ContMDiff I 𝓘(ℝ, V) ∞ j) (hji : Function.Injective j)
    (hj' : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, V) j x)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ ψ c, IsProfile δ φ ψ c ∧
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (bent φ ψ c (f i))) ∧
      (∀ i t u, bent φ ψ c (f i) (t + 2 * Real.pi, u) = bent φ ψ c (f i) (t, u)) ∧
      (∀ i, ∃ ε > 0, ∀ t u, u < ε → bent φ ψ c (f i) (t, u) = (L i t, u)) ∧
      (∀ i, ∃ ε > 0, ∀ t u, 1 - ε < u → bent φ ψ c (f i) (t, u) = (L' i t, u)) ∧
      (∀ i t u, 0 < u → u < 1 →
        0 < (bent φ ψ c (f i) (t, u)).2 ∧ (bent φ ψ c (f i) (t, u)).2 < 1) ∧
      (∀ i i' s t u v, bent φ ψ c (f i) (s, u) = bent φ ψ c (f i') (t, v) →
        i = i' ∧ u = v ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)) ∧
      ∀ i p, Function.Injective
        (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (bent φ ψ c (f i)) p) := by
  have hA := isAnnuli_unwound hf hf' hinj (fun i z => by rw [← Circle.exp_arg z, h0])
    (fun i z => by rw [← Circle.exp_arg z, h1]) hj hji hj'
  obtain ⟨φ, ψ, c, hp, hi, hd⟩ := hA.exists_bent hδ
  have hw : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡∂ 1)) ∞
      fun p : ℝ × ℝ => wind (p.1, φ p.2) :=
    (contMDiff_circleExp.comp contMDiff_fst).prodMk
      ((contMDiffOn_projIcc (x := 0) (y := 1)).comp_contMDiff
        (hp.contDiff_param.contMDiff.comp contMDiff_snd) fun p => hp.mem_Icc p.2)
  have hF : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (bent φ ψ c (f i)) :=
    fun i => (contMDiff_fst.comp ((hf i).comp hw)).prodMk
      (((contDiff_const.mul contDiff_id).contMDiff.comp
        (contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp ((hf i).comp hw)))).add
          (hp.contDiff_height.contMDiff.comp contMDiff_snd))
  refine ⟨φ, ψ, c, hp, hF, fun i t u => ?_, fun i => ⟨1 / 4, by norm_num, fun t u h => ?_⟩,
    fun i => ⟨1 / 4, by norm_num, fun t u h => ?_⟩, fun i t u h2 h3 => ?_,
    fun i i' s t u v he => ?_, fun i p => ?_⟩
  · simp only [bent, wind, Circle.periodic_exp t]
  · obtain ⟨h2, h3⟩ := hp.lower u h.le
    simp [bent, h2, h3, wind_zero, h0]
  · obtain ⟨h2, h3⟩ := hp.upper u (by linarith)
    simp [bent, h2, h3, wind_one, h1]
  · exact hp.height_mem h2 h3 (f i (wind (t, φ u))).2.2
  · obtain ⟨h2, h3⟩ := Prod.mk.inj he
    exact hi i i' s t u v (congrArg j h2) h3
  · obtain ⟨F', hF'i, hF'⟩ := hd i p
    have hJ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, V × ℝ) ∞ fun q : M × ℝ => (j q.1, q.2) :=
      (hj.comp contMDiff_fst).prodMk_space contMDiff_snd
    have h2 := mfderiv_comp p (hJ.mdifferentiableAt (by simp)) ((hF i).mdifferentiableAt (by simp))
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h2 ⊢
    rw [mfderiv_eq_fderiv] at h2
    have h3 : F' = _ := hF'.fderiv.symm.trans h2
    rw [h3] at hF'i
    exact Function.Injective.of_comp hF'i

/-- Links joined by annuli `S¹ × [0, 1]` in `M × [0, 1]` are concordant, if the manifold has an
injective immersion in a normed space. -/
theorem concordant_of_annuli {n : ℕ} {L L' : Link I M n}
    {f : Fin n → Circle × unitInterval → M × unitInterval} {j : M → V}
    (hf : ∀ i, ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞ (f i))
    (hf' : ∀ i p, Function.Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) (f i) p))
    (hinj : ∀ i i' p p', f i p = f i' p' → i = i' ∧ p = p')
    (h0 : ∀ i t, f i (Circle.exp t, 0) = (L i t, 0))
    (h1 : ∀ i t, f i (Circle.exp t, 1) = (L' i t, 1))
    (hj : ContMDiff I 𝓘(ℝ, V) ∞ j) (hji : Function.Injective j)
    (hj' : ∀ x, Function.Injective (mfderiv I 𝓘(ℝ, V) j x)) : L.Concordant L' := by
  obtain ⟨φ, ψ, c, -, h⟩ := exists_bent_annuli hf hf' hinj h0 h1 hj hji hj' one_pos
  exact ⟨fun i => bent φ ψ c (f i), h⟩

/-- The part between the heights `0` and `1` of a concordance of links consists of annuli
`S¹ × [0, 1]` in `M × [0, 1]`. -/
theorem exists_annuli_eq {n : ℕ} {L L' : Link I M n} {F : Fin n → ℝ × ℝ → M × ℝ}
    (hF : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ (F i))
    (hper : ∀ i t u, F i (t + 2 * Real.pi, u) = F i (t, u))
    (hl : ∀ i, ∃ ε > 0, ∀ t u, u < ε → F i (t, u) = (L i t, u))
    (hu : ∀ i, ∃ ε > 0, ∀ t u, 1 - ε < u → F i (t, u) = (L' i t, u))
    (hmid : ∀ i t u, 0 < u → u < 1 → 0 < (F i (t, u)).2 ∧ (F i (t, u)).2 < 1)
    (hinj : ∀ i j s t u v, F i (s, u) = F j (t, v) →
      i = j ∧ u = v ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    (hd : ∀ i p,
      Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (F i) p)) :
    ∃ f : Fin n → Circle × unitInterval → M × unitInterval,
      (∀ i, ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞ (f i)) ∧
      (∀ i p, Function.Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) (f i) p)) ∧
      (∀ i i' p p', f i p = f i' p' → i = i' ∧ p = p') ∧
      (∀ i t, f i (Circle.exp t, 0) = (L i t, 0)) ∧
      (∀ i t, f i (Circle.exp t, 1) = (L' i t, 1)) ∧
      ∀ i, ∀ z ∈ strip, ((f i (wind z)).1, ((f i (wind z)).2 : ℝ)) = F i z := by
  have h0 : ∀ i t, F i (t, 0) = (L i t, 0) := fun i t => by
    obtain ⟨ε, hε, h⟩ := hl i
    exact h t 0 hε
  have h1 : ∀ i t, F i (t, 1) = (L' i t, 1) := fun i t => by
    obtain ⟨ε, hε, h⟩ := hu i
    exact h t 1 (by linarith)
  have hI : ∀ i t (s : unitInterval), (F i (t, s)).2 ∈ Icc (0 : ℝ) 1 := fun i t s => by
    rcases s.2.1.eq_or_lt with h2 | h2
    · rw [← h2, h0]
      simp
    rcases s.2.2.eq_or_lt with h3 | h3
    · rw [h3, h1]
      simp
    · exact ⟨(hmid i t s h2 h3).1.le, (hmid i t s h2 h3).2.le⟩
  set K : Circle × unitInterval → Circle × ℝ := Prod.map id Subtype.val with hK
  have hKs : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ K :=
    contMDiff_id.prodMap contMDiff_subtypeVal_Icc
  have hs : ∀ i, ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (I.prod 𝓘(ℝ, ℝ)) ∞ (Annulus.descent (F i) ∘ K) :=
    fun i => (Annulus.contMDiff_descent (hF i) (hper i)).comp hKs
  let f : Fin n → Circle × unitInterval → M × unitInterval := fun i p =>
    ((Annulus.descent (F i) (K p)).1, ⟨(Annulus.descent (F i) (K p)).2, hI i _ _⟩)
  have hf : ∀ i, ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞ (f i) := fun i =>
    (contMDiff_fst.comp (hs i)).prodMk (contMDiff_iff_comp_subtypeVal_Icc.2
      ⟨Continuous.subtype_mk (continuous_snd.comp (hs i).continuous) _, contMDiff_snd.comp (hs i)⟩)
  refine ⟨f, hf, fun i p => ?_, fun i i' p p' he => ?_, fun i t => ?_, fun i t => ?_,
    fun i z hz => ?_⟩
  · have h2 : Function.Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) K p) := by
      rw [hK, mfderiv_prodMap mdifferentiableAt_id
        (contMDiff_subtypeVal_Icc.mdifferentiableAt (n := ∞) (by simp)), mfderiv_id]
      exact Function.injective_id.prodMap (SmoothBandKit.mfderiv_val_injective _)
    have h3 := Annulus.injective_mfderiv_comp (hKs.mdifferentiableAt (by simp))
      ((Annulus.contMDiff_descent (hF i) (hper i)).mdifferentiableAt (by simp)) h2
      (Annulus.injective_mfderiv_descent (hF i) (hper i) (K p) (hd i _))
    have h4 : ContMDiff (I.prod (𝓡∂ 1)) (I.prod 𝓘(ℝ, ℝ)) ∞
        (Prod.map id Subtype.val : M × unitInterval → M × ℝ) :=
      contMDiff_id.prodMap contMDiff_subtypeVal_Icc
    have h5 := mfderiv_comp p (h4.mdifferentiableAt (by simp)) ((hf i).mdifferentiableAt (by simp))
    rw [show Annulus.descent (F i) ∘ K = Prod.map id Subtype.val ∘ f i from rfl, h5] at h3
    exact Function.Injective.of_comp h3
  · obtain ⟨e1, e2⟩ := Prod.mk.inj he
    obtain ⟨h2, h3, k, hk⟩ := hinj i i' _ _ _ _ (Prod.ext e1 (congrArg Subtype.val e2))
    refine ⟨h2, Prod.ext ?_ (Subtype.ext h3)⟩
    rw [← Circle.exp_arg p.1, ← Circle.exp_arg p'.1]
    exact Circle.exp_eq_exp.2 ⟨k, sub_eq_iff_eq_add'.1 hk⟩
  · have h2 : Annulus.descent (F i) (Circle.exp t, 0) = (L i t, 0) :=
      (Annulus.descent_exp (hper i) t 0).trans (h0 i t)
    have h3 := congrArg Prod.fst h2
    have h4 := congrArg Prod.snd h2
    exact Prod.ext h3 (Subtype.ext h4)
  · have h2 : Annulus.descent (F i) (Circle.exp t, 1) = (L' i t, 1) :=
      (Annulus.descent_exp (hper i) t 1).trans (h1 i t)
    have h3 := congrArg Prod.fst h2
    have h4 := congrArg Prod.snd h2
    exact Prod.ext h3 (Subtype.ext h4)
  · have h2 : K (wind z) = (Circle.exp z.1, z.2) :=
      Prod.ext rfl (congrArg Subtype.val (projIcc_of_mem zero_le_one hz.2))
    show Annulus.descent (F i) (K (wind z)) = _
    rw [h2, Annulus.descent_exp (hper i)]

/-- Concordant links are joined by annuli `S¹ × [0, 1]` in `M × [0, 1]`. -/
theorem exists_annuli_of_concordant {n : ℕ} {L L' : Link I M n} (h : L.Concordant L') :
    ∃ f : Fin n → Circle × unitInterval → M × unitInterval,
      (∀ i, ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞ (f i)) ∧
      (∀ i p, Function.Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) (f i) p)) ∧
      (∀ i i' p p', f i p = f i' p' → i = i' ∧ p = p') ∧
      (∀ i t, f i (Circle.exp t, 0) = (L i t, 0)) ∧
      ∀ i t, f i (Circle.exp t, 1) = (L' i t, 1) := by
  obtain ⟨F, hF, hper, hl, hu, hmid, hinj, hd⟩ := h
  obtain ⟨f, h1, h2, h3, h4, h5, -⟩ := exists_annuli_eq hF hper hl hu hmid hinj hd
  exact ⟨f, h1, h2, h3, h4, h5⟩

variable [FiniteDimensional ℝ E] [CompactSpace M]

/-- **Concordance needs no product ends.**  Two links of a compact manifold `M` are concordant
exactly when disjoint smoothly embedded annuli `S¹ × [0, 1]` in `M × [0, 1]` join their components,
whatever the annuli do near their ends. -/
theorem concordant_iff_exists_annuli {n : ℕ} (L L' : Link I M n) :
    L.Concordant L' ↔ ∃ f : Fin n → Circle × unitInterval → M × unitInterval,
      (∀ i, ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞ (f i)) ∧
      (∀ i p, Function.Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) (f i) p)) ∧
      (∀ i j p q, f i p = f j q → i = j ∧ p = q) ∧
      (∀ i t, f i (Circle.exp t, 0) = (L i t, 0)) ∧
      ∀ i t, f i (Circle.exp t, 1) = (L' i t, 1) := by
  refine ⟨exists_annuli_of_concordant, fun ⟨f, hf, hf', hinj, h0, h1⟩ => ?_⟩
  have := L.isManifold
  have := L.t2Space
  obtain ⟨m, e, he, hei, he'⟩ := exists_embedding_euclidean_of_compact (I := I) (M := M)
  exact concordant_of_annuli hf hf' hinj h0 h1 he hei.injective he'

/-- Two knots of a compact manifold `M` are concordant exactly when they are the two ends of a
smoothly embedded annulus `S¹ × [0, 1]` in `M × [0, 1]`. -/
theorem concordant_iff_exists_annulus (K K' : Link I M 1) :
    Knot.Concordant K K' ↔ ∃ f : Circle × unitInterval → M × unitInterval,
      ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) ∞ f ∧
      (∀ p, Function.Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (I.prod (𝓡∂ 1)) f p)) ∧
      Function.Injective f ∧ (∀ t, f (Circle.exp t, 0) = (K 0 t, 0)) ∧
      ∀ t, f (Circle.exp t, 1) = (K' 0 t, 1) := by
  constructor
  · rintro ⟨F, hc, hp, h0, h1, hm, hi, hd⟩
    obtain ⟨f, hf, hf', hinj, h0, h1⟩ := exists_annuli_of_concordant (L := K) (L' := K')
      ⟨fun _ => F, fun _ => hc, fun _ => hp, Fin.forall_fin_one.2 h0, Fin.forall_fin_one.2 h1,
        fun _ => hm, fun i j s t u v h => ⟨Subsingleton.elim i j, hi s t u v h⟩, fun _ => hd⟩
    exact ⟨f 0, hf 0, hf' 0, fun p q h => (hinj 0 0 p q h).2, h0 0, h1 0⟩
  · rintro ⟨f, hf, hf', hinj, h0, h1⟩
    obtain ⟨F, hc, hp, h0, h1, hm, hi, hd⟩ := (concordant_iff_exists_annuli K K').2
      ⟨fun _ => f, fun _ => hf, fun _ => hf', fun i j p q h => ⟨Subsingleton.elim i j, hinj h⟩,
        Fin.forall_fin_one.2 h0, Fin.forall_fin_one.2 h1⟩
    exact ⟨F 0, hc 0, hp 0, h0 0, h1 0, hm 0, fun s t u v h => (hi 0 0 s t u v h).2, hd 0⟩

end Checks.AnnulusEnds
