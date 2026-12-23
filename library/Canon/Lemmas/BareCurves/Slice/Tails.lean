/-
Lemmas only: complex structures that are given by Laurent tails on small discs.
-/
import Canon.Lemmas.BareCurves.Linear.ChartForms
import Canon.Lemmas.BareCurves.MapFamily.Basic
import Canon.Lemmas.BareCurves.Node.PowerSeries
import Canon.Lemmas.BareCurves.Regluing.Basic

/-!
# Complex structures given by Laurent tails

Small discs of a surface are changed near their rims by maps with given Laurent tails, which are cut
off inside.  The complex structures for which the changed coordinates are holomorphic are those of
the surface near the rims, and they are a smooth family whose parameters are the tails.

## Main results

* `BareCurves.exists_isSurfaceFamily_tailChange`: the family.
-/

open Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

section Plane

/-- Without a tail the disc is not changed. -/
theorem tailChange_zero : tailChange 0 = id := by
  ext s
  simp [tailChange, Series.outer]

/-- The changes of the disc are smooth, also in the tail. -/
theorem contDiff_tailChange :
    ContDiff ℝ ∞ fun x : (Series × Series) × ℂ => tailChange x.1 x.2 := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  rcases lt_or_ge ‖x.2‖ (5 / 8) with h | h
  · refine contDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.norm.eventually_lt continuousAt_const h] with y hy
    rw [tailChange, tailCutoff_of_le hy.le, zero_smul, add_zero]
  · have h1 (a : Series) : ContDiffAt ℝ ∞ (fun y : Series × ℂ => y.1.outer y.2) (a, x.2) :=
      Series.contDiffOn_inner_outer.2.1.contDiffAt
        ((isOpen_univ.prod isClosed_closedBall.isOpen_compl).mem_nhds
          ⟨mem_univ _, by rw [mem_compl_iff, mem_closedBall_zero_iff]; linarith⟩)
    exact contDiffAt_snd.add ((contDiff_tailCutoff.contDiffAt.comp x contDiffAt_snd).smul
      (((h1 _).comp x (contDiffAt_fst.fst.prodMk contDiffAt_snd)).add
        (contDiffAt_const.mul ((h1 _).comp x (contDiffAt_fst.snd.prodMk contDiffAt_snd)))))

/-- The derivatives are smooth, also in the tail. -/
theorem contDiff_fderiv_tailChange :
    ContDiff ℝ ∞ fun x : (Series × Series) × ℂ => fderiv ℝ (tailChange x.1) x.2 :=
  ContDiff.fderiv (f := fun (x : (Series × Series) × ℂ) (s : ℂ) => tailChange x.1 s) (m := ∞)
    (contDiff_tailChange.comp (by fun_prop : ContDiff ℝ ∞
      fun y : ((Series × Series) × ℂ) × ℂ => (y.1.1, y.2))) contDiff_snd (by simp)

/-- The changes of the disc with small tails have invertible derivatives. -/
theorem eventually_isInvertible_fderiv_tailChange :
    ∀ᶠ f in 𝓝 (0 : Series × Series), ∀ s : ℂ, ‖s‖ ≤ 1 →
      (fderiv ℝ (tailChange f) s).IsInvertible := by
  have h1 : ∀ s ∈ closedBall (0 : ℂ) 1, ∀ᶠ x in 𝓝 ((0 : Series × Series), s),
      (fderiv ℝ (tailChange x.1) x.2).IsInvertible := fun s _ => by
    have h2 := contDiff_fderiv_tailChange.continuous.tendsto ((0 : Series × Series), s)
    simp only [tailChange_zero, fderiv_id] at h2
    exact h2 (ContinuousLinearEquiv.nhds (.refl ℝ ℂ))
  filter_upwards [(isCompact_closedBall (0 : ℂ) 1).eventually_forall_of_forall_eventually
    (P := fun f s => (fderiv ℝ (tailChange f) s).IsInvertible) h1] with f hf s hs using
      hf s (mem_closedBall_zero_iff.2 hs)

/-- The changes of the disc are holomorphic near the rim. -/
theorem fderiv_tailChange_I_mul (f : Series × Series) {s : ℂ} (hs : 7 / 8 < ‖s‖) (v : ℂ) :
    fderiv ℝ (tailChange f) s (Complex.I * v) = Complex.I * fderiv ℝ (tailChange f) s v := by
  have h1 : (closedBall (0 : ℂ) (1 / 2))ᶜ ∈ 𝓝 s :=
    isClosed_closedBall.isOpen_compl.mem_nhds
      (by rw [mem_compl_iff, mem_closedBall_zero_iff]; linarith)
  have h2 := fun a : Series => (Series.contDiffOn_inner_outer.2.2 a).2.differentiableAt h1
  have h3 : DifferentiableAt ℂ (tailChange f) s := by
    refine (differentiableAt_id.add ((h2 f.1).add ((h2 f.2).const_mul Complex.I)))
      |>.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt hs] with y hy
    rw [tailChange, tailCutoff_of_ge hy.le, one_smul]
    rfl
  rw [h3.fderiv_restrictScalars ℝ]
  exact (fderiv ℂ (tailChange f) s).map_smul Complex.I v

end Plane

section Disc

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {p q : S}

/-- The differentials of the coordinates are invertible. -/
theorem isInvertible_chartDeriv (h : q ∈ (extChartAt (𝓡∂ 2) p).source) :
    (chartDeriv p q).IsInvertible := by
  refine .comp ⟨planeEquiv, rfl⟩ ?_
  have h1 := isInvertible_mfderiv_extChartAt h
  rw [extChartAt_source] at h
  rwa [(hasMFDerivAt_extChartAt h).mfderiv, mfderiv_chartAt_eq_tangentCoordChange h] at h1

/-- Smooth families of tangent vectors, in the chart at `p`. -/
theorem contMDiffAt_vectors_of_chartDeriv {G H N : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace H] {K : ModelWithCorners ℝ G H} [TopologicalSpace N] [ChartedSpace H N]
    {g : N → S} {w : N → EuclideanSpace ℝ (Fin 2)} {x : N} (hg : ContMDiffAt K (𝓡∂ 2) ∞ g x)
    (hx : g x ∈ (extChartAt (𝓡∂ 2) p).source)
    (hw : ContMDiffAt K 𝓘(ℝ, ℂ) ∞ (fun x => chartDeriv p (g x) (w x)) x) :
    ContMDiffAt K (𝓡∂ 2).tangent ∞ (fun x => (⟨g x, w x⟩ : TangentBundle (𝓡∂ 2) S)) x := by
  refine (Bundle.Trivialization.contMDiffAt_iff (e := trivializationAt
    (EuclideanSpace ℝ (Fin 2)) (TangentSpace (𝓡∂ 2)) p) ?_).2 ⟨hg, ?_⟩
  · rw [Bundle.Trivialization.mem_source]
    exact (extChartAt_source (𝓡∂ 2) p ▸ hx :)
  · refine (planeEquiv.symm.contDiff.contMDiff.contMDiffAt.comp x hw).congr_of_eventuallyEq
      (.of_forall fun y => ?_)
    exact (planeEquiv.symm_apply_apply _).symm

/-- The differential of the changed coordinate, times `ρ`. -/
def tailDeriv (p : S) (ρ : ℝ) (f : Series × Series) (q : S) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  (fderiv ℝ (tailChange f) (chartDiscCoord p ρ q)).comp (chartDeriv p q)

/-- The complex structure for which the changed coordinate is holomorphic. -/
def tailTurn (p : S) (ρ : ℝ) (f : Series × Series) (q : S) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (tailDeriv p ρ f q).inverse.comp
    ((ContinuousLinearMap.mul ℝ ℂ Complex.I).comp (tailDeriv p ρ f q))

variable {ρ : ℝ} {f : Series × Series} (h : q ∈ (extChartAt (𝓡∂ 2) p).source)
  (hf : (fderiv ℝ (tailChange f) (chartDiscCoord p ρ q)).IsInvertible)
include h hf

/-- The structure is multiplication by `i` in the changed coordinate. -/
theorem tailDeriv_tailTurn (v : EuclideanSpace ℝ (Fin 2)) :
    tailDeriv p ρ f q (tailTurn p ρ f q v) = Complex.I * tailDeriv p ρ f q v :=
  (hf.comp (isInvertible_chartDeriv h)).self_apply_inverse _

/-- The differentials of the changed coordinates are injective. -/
theorem injective_tailDeriv : Injective (tailDeriv p ρ f q) :=
  (hf.comp (isInvertible_chartDeriv h)).injective

/-- The structure is a complex structure. -/
theorem tailTurn_tailTurn (v : EuclideanSpace ℝ (Fin 2)) :
    tailTurn p ρ f q (tailTurn p ρ f q v) = -v := by
  refine injective_tailDeriv h hf ?_
  rw [tailDeriv_tailTurn h hf, tailDeriv_tailTurn h hf, map_neg, ← mul_assoc, Complex.I_mul_I,
    neg_one_mul]

/-- Near the rim the complex structure is not changed. -/
theorem tailTurn_eq_turn (hs : f = 0 ∨ 7 / 8 < ‖chartDiscCoord p ρ q‖) :
    tailTurn p ρ f q = turn := by
  refine ContinuousLinearMap.ext fun v => injective_tailDeriv h hf ?_
  rw [tailDeriv_tailTurn h hf]
  change _ = fderiv ℝ (tailChange f) _ (chartDeriv p q (turn v))
  rw [chartDeriv_turn h]
  rcases hs with rfl | hs
  · rw [tailDeriv, tailChange_zero, fderiv_id]
    rfl
  · exact (fderiv_tailChange_I_mul f hs _).symm

/-- The complex structures are smooth, also in the tail. -/
theorem contMDiffAt_tailTurn {v : TangentBundle (𝓡∂ 2) S} (hv : v.1 = q) :
    ContMDiffAt (𝓘(ℝ, Series × Series).prod (𝓡∂ 2).tangent) (𝓡∂ 2).tangent ∞
      (fun x : (Series × Series) × TangentBundle (𝓡∂ 2) S =>
        (⟨x.2.1, tailTurn p ρ x.1 x.2.1 x.2.2⟩ : TangentBundle (𝓡∂ 2) S)) (f, v) := by
  subst hv
  have h0 : ContMDiffAt (𝓘(ℝ, Series × Series).prod (𝓡∂ 2).tangent) (𝓡∂ 2) ∞
      (fun x : (Series × Series) × TangentBundle (𝓡∂ 2) S => x.2.1) (f, v) :=
    (contMDiff_tangentProj _).comp _ contMDiffAt_snd
  have h1 : ContMDiffAt (𝓘(ℝ, Series × Series).prod (𝓡∂ 2).tangent) 𝓘(ℝ, ℂ) ∞
      (fun x : (Series × Series) × TangentBundle (𝓡∂ 2) S => chartDiscCoord p ρ x.2.1) (f, v) :=
    ((contDiff_id.sub contDiff_const).const_smul ρ⁻¹).contMDiff.contMDiffAt.comp _
      ((contMDiffAt_chartCoord h).comp (f, v) h0)
  have h2 := contDiff_fderiv_tailChange.contMDiff.contMDiffAt.comp (f, v)
    (contMDiffAt_fst.prodMk_space h1)
  have h3 : ContDiffAt ℝ ∞ (fun y : (ℂ →L[ℝ] ℂ) × ℂ => y.1.inverse (Complex.I * y.1 y.2))
      (fderiv ℝ (tailChange f) (chartDiscCoord p ρ v.1), chartDeriv p v.1 v.2) :=
    (ContDiffAt.comp (f := Prod.fst) (g := ContinuousLinearMap.inverse) _
      hf.contDiffAt_map_inverse contDiffAt_fst).clm_apply
        (contDiffAt_const.mul (contDiffAt_fst.clm_apply contDiffAt_snd))
  refine contMDiffAt_vectors_of_chartDeriv (p := p) h0 h ((h3.contMDiffAt.comp (f, v)
    (h2.prodMk_space ((contMDiffAt_chartDeriv h).comp (f, v) contMDiffAt_snd)))
      |>.congr_of_eventuallyEq ?_)
  filter_upwards [h0.continuousAt.preimage_mem_nhds ((isOpen_extChartAt_source p).mem_nhds h),
    h2.continuousAt.preimage_mem_nhds (ContinuousLinearEquiv.isOpen.mem_nhds hf)] with x hx hx'
  replace hx' : (fderiv ℝ (tailChange x.1) (chartDiscCoord p ρ x.2.1)).IsInvertible := hx'
  exact hx'.injective ((tailDeriv_tailTurn hx hx' _).trans (hx'.self_apply_inverse _).symm)

/-- The changed coordinate is holomorphic. -/
theorem mfderiv_tailChange_tailTurn (v : EuclideanSpace ℝ (Fin 2)) :
    let d : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
      mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (tailChange f ∘ chartDiscCoord p ρ) q
    d (tailTurn p ρ f q v) = Complex.I * d v := by
  intro d
  have h1 : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) (chartDiscCoord p ρ) q (ρ⁻¹ • chartDeriv p q) :=
    (((hasFDerivAt_id _).sub_const _).const_smul ρ⁻¹).hasMFDerivAt.comp q
      (hasMFDerivAt_chartCoord h)
  have h2 : DifferentiableAt ℝ (tailChange f) (chartDiscCoord p ρ q) :=
    (contDiff_tailChange.comp (contDiff_prodMk_right f)).differentiable (by simp) _
  have hd : d = ρ⁻¹ • tailDeriv p ρ f q := (h2.hasFDerivAt.hasMFDerivAt.comp q h1).mfderiv.trans
    (ContinuousLinearMap.comp_smul _ _ _)
  rw [hd, smul_apply, smul_apply, tailDeriv_tailTurn h hf, mul_smul_comm]

end Disc

section Family

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- **The complex structures given by Laurent tails** are a smooth family. -/
theorem exists_isSurfaceFamily_tailChange [BorderedRiemannSurface S] (A : Finset S) :
    ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∃ i : (A → Series × Series) → S →
      EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2), IsSurfaceFamily i ∧
        ∀ᶠ f in 𝓝 0, (∀ q ∉ ⋃ p ∈ A, chartDisc p ρ, i f q = turn) ∧
          ∀ p : A, ∀ q ∈ chartDisc p.1 ρ,
            let d : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
              mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) (tailChange (f p) ∘ chartDiscCoord p.1 ρ) q
            ∀ v, d (i f q v) = Complex.I * d v := by
  obtain ⟨U, hU, hU'⟩ := A.finite_toSet.t2_separation
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((Finset.eventually_all A).2 fun p _ =>
      eventually_chartDisc_subset ((hU p).2.mem_nhds (hU p).1)),
    nhdsWithin_le_nhds ((Finset.eventually_all A).2 fun p _ =>
      eventually_closedBall_subset ((isOpen_chartRegion p).mem_nhds
        (chartCoord_mem (mem_extChartAt_source p))))] with ρ h0 h1 h2
  replace h0 : 0 < ρ := h0
  have h3 (f : A → Series × Series) (q : S) : ∃ J : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2), (∀ p : A, q ∈ chartDisc p.1 ρ → J = tailTurn p.1 ρ (f p) q) ∧
        ((∀ p : A, q ∉ chartDisc p.1 ρ) → J = turn) := by
    by_cases h : ∃ p : A, q ∈ chartDisc p.1 ρ
    · obtain ⟨p, hp⟩ := h
      refine ⟨tailTurn p.1 ρ (f p) q, fun p' hp' => ?_, fun h => (h p hp).elim⟩
      rw [← show p = p' from Subtype.ext (hU'.elim_set p.2 p'.2 q (h1 _ p.2 hp) (h1 _ p'.2 hp'))]
    · exact ⟨turn, fun p hp => (h ⟨p, hp⟩).elim, fun _ => rfl⟩
  choose i hi hi' using h3
  obtain ⟨O, hO, hO', hO''⟩ := _root_.eventually_nhds_iff.1 (eventually_all.2 fun p : A =>
    ((continuous_apply p).tendsto (0 : A → Series × Series)).eventually
      eventually_isInvertible_fderiv_tailChange)
  have h4 (p q : S) : ‖chartDiscCoord p ρ q‖ = ρ⁻¹ * ‖chartCoord p q - chartCoord p p‖ :=
    (norm_smul _ _).trans (by rw [Real.norm_of_nonneg (inv_nonneg.2 h0.le)]; rfl)
  have h5 (f) (hf : f ∈ O) (p : A) (q : S) (hq : q ∈ chartDisc p.1 ρ) :=
    hO f hf p (chartDiscCoord p.1 ρ q) (by
      rw [h4]
      exact (inv_mul_lt_one₀ h0).2 hq.2 |>.le)
  have h6 (p : A) (q : S) (hq : q ∈ chartDisc p.1 ρ) : q ∈ (extChartAt (𝓡∂ 2) p.1).source := by
    rw [extChartAt_source]
    exact hq.1
  refine ⟨i, ⟨fun q => ?_, O, hO'.mem_nhds hO'', fun f hf q v => ?_, ?_⟩, ?_⟩
  · by_cases h : ∃ p : A, q ∈ chartDisc p.1 ρ
    · obtain ⟨p, hp⟩ := h
      rw [hi 0 q p hp]
      exact tailTurn_eq_turn (h6 p q hp) (h5 0 hO'' p q hp) (.inl rfl)
    · exact hi' 0 q (not_exists.1 h)
  · by_cases h : ∃ p : A, q ∈ chartDisc p.1 ρ
    · obtain ⟨p, hp⟩ := h
      rw [hi f q p hp]
      exact tailTurn_tailTurn (h6 p q hp) (h5 f hf p q hp) v
    · rw [hi' f q (not_exists.1 h), turn_turn]
  · rintro ⟨f, v⟩ ⟨hf, -⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h7 : ContinuousAt (fun x : (A → Series × Series) × TangentBundle (𝓡∂ 2) S => x.2.1)
        (f, v) := (contMDiff_tangentProj v).continuousAt.comp continuousAt_snd
    by_cases h : ∃ p : A, v.1 ∈ chartDisc p.1 ρ
    · obtain ⟨p, hp⟩ := h
      refine ((contMDiffAt_tailTurn (h6 p _ hp) (h5 f hf p _ hp) rfl).comp (f, v)
        (((ContinuousLinearMap.proj (R := ℝ) p).contDiff.contMDiff.contMDiffAt.comp _
          contMDiffAt_fst).prodMk contMDiffAt_snd)).congr_of_eventuallyEq ?_
      filter_upwards [h7.preimage_mem_nhds ((isOpen_chartDisc p.1 ρ).mem_nhds hp)] with x hx
      exact congrArg (fun J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
        (⟨x.2.1, J x.2.2⟩ : TangentBundle (𝓡∂ 2) S)) (hi x.1 x.2.1 p hx)
    · refine (contMDiff_turn.contMDiffAt.comp (f, v) contMDiffAt_snd).congr_of_eventuallyEq ?_
      have h8 (p : A) : ((extChartAt (𝓡∂ 2) p.1).source ∩
          chartCoord p.1 ⁻¹' closedBall (chartCoord p.1 p.1) (15 / 16 * ρ))ᶜ ∈ 𝓝 v.1 :=
        (isCompact_chartCoord_preimage p.1 (isCompact_closedBall _ _)
          ((closedBall_subset_closedBall (by linarith)).trans (h2 p.1 p.2))).isClosed.isOpen_compl
            |>.mem_nhds fun h' => h ⟨p, extChartAt_source (𝓡∂ 2) p.1 ▸ h'.1,
              (mem_closedBall_iff_norm.1 h'.2).trans_lt (by linarith)⟩
      filter_upwards [continuousAt_fst.preimage_mem_nhds (hO'.mem_nhds hf),
        h7.preimage_mem_nhds (Filter.iInter_mem.2 h8)] with x hx hx'
      refine congrArg (fun J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) =>
        (⟨x.2.1, J x.2.2⟩ : TangentBundle (𝓡∂ 2) S)) ?_
      by_cases h : ∃ p : A, x.2.1 ∈ chartDisc p.1 ρ
      · obtain ⟨p, hp⟩ := h
        rw [hi x.1 _ p hp]
        refine tailTurn_eq_turn (h6 p _ hp) (h5 x.1 hx p _ hp) (.inr ?_)
        have h9 := mem_iInter.1 hx' p
        rw [mem_compl_iff, mem_inter_iff, not_and, mem_preimage, mem_closedBall_iff_norm,
          not_le] at h9
        rw [h4, lt_inv_mul_iff₀ h0]
        linarith [h9 (h6 p _ hp)]
      · exact hi' x.1 _ (not_exists.1 h)
  · filter_upwards [hO'.mem_nhds hO''] with f hf
    refine ⟨fun q hq => hi' f q fun p hp => hq (mem_biUnion p.2 hp), fun p q hq => ?_⟩
    rw [hi f q p hq]
    exact mfderiv_tailChange_tailTurn (h6 p q hq) (h5 f hf p q hq)

end Family

end BareCurves
