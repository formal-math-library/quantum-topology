/-
Finitely many perturbations of the path of structures make the linearised equation onto.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ChartEquation
import Canon.Lemmas.FloerAnalysis.LP.Embedding
import Canon.Lemmas.FloerAnalysis.TR.InjectivePoints
import Canon.Lemmas.FloerAnalysis.TR.Perturbation
import Canon.HeegaardFloer.Holomorphic.StripOperator
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# Perturbation terms of the linearised equation

In a chart family `Φ` along the strip, a path `Y` of endomorphisms changes the equation at the
disc `u = Φ (·, ξ₀)` in the direction `chartPerturbation`, the pull back to the fibre of
`[Y, J] ∂u/∂t`.  At an injective point of `u` outside a closed set `C` such directions, with `Y`
zero on `C`, take every value and are supported arbitrarily close to the point.  So an operator
with closed range of finite codimension becomes onto after adding finitely many of them, once
functionals that kill all of them and the range vanish.

## Main results

* `FloerAnalysis.exists_finite_augmentation`: finitely many vectors complete a closed range of
  finite codimension.
* `FloerAnalysis.exists_perturbationValue`: the perturbation terms at an injective point.
* `FloerAnalysis.exists_finite_perturbations`: finitely many of them make the range everything.
-/

open MeasureTheory Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal
open HeegaardFloer.PathCoefficients (coefficients coefficients_self)
open FloerAnalysis.GLUB (fibreDeriv flatPath flatDeriv)

noncomputable section

namespace FloerAnalysis

/-- A family of vectors that no non-zero functional vanishing on a closed subspace of finite
codimension kills has a finite subfamily spanning a complement. -/
theorem exists_finite_augmentation {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {R : Submodule ℝ F} (hR : IsClosed (R : Set F)) (hfin : R.CoFG) {ι : Type*} (v : ι → F)
    (h : ∀ l : F →L[ℝ] ℝ, (∀ x ∈ R, l x = 0) → (∀ i, l (v i) = 0) → l = 0) :
    ∃ (m : ℕ) (i : Fin m → ι), ∀ y, ∃ x ∈ R, ∃ c : Fin m → ℝ, x + ∑ k, c k • v (i k) = y := by
  have : Module.Finite ℝ (F ⧸ R) := hfin
  have : IsClosed (R : Set F) := hR
  set q : ι → F ⧸ R := fun i => R.mkQ (v i)
  have htop : Submodule.span ℝ (Set.range q) = ⊤ := by
    by_contra hne
    obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    refine hφ (LinearMap.ext fun z => ?_)
    obtain ⟨x, rfl⟩ := R.mkQ_surjective z
    refine DFunLike.congr_fun (h (φ.toContinuousLinearMap.comp R.mkQL) (fun x hx => ?_)
      fun i => ?_) x
    · show φ (R.mkQ x) = 0
      rw [R.mkQ_apply, (Submodule.Quotient.mk_eq_zero R).2 hx, map_zero]
    · exact hle (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent ℝ (Set.range q)
  rw [htop] at hspan
  choose g hg using hs
  have : Finite s := Set.Finite.to_subtype
    (LinearIndependent.setFinite hli)
  let e := Finite.equivFin s
  refine ⟨Nat.card s, fun k => g (e.symm k).2, fun y => ?_⟩
  have hy : R.mkQ y ∈ Submodule.span ℝ (Set.range fun k => ((e.symm k : s) : F ⧸ R)) := by
    have : (Set.range fun k => ((e.symm k : s) : F ⧸ R)) = s := by
      ext z
      constructor
      · rintro ⟨k, rfl⟩
        exact (e.symm k).2
      · exact fun hz => ⟨e ⟨z, hz⟩, congrArg Subtype.val (e.symm_apply_apply ⟨z, hz⟩)⟩
    rw [this, hspan]
    trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hy
  refine ⟨y - ∑ k, c k • v (g (e.symm k).2), ?_, c, sub_add_cancel _ _⟩
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_sub, ← hc, map_sum,
    sub_eq_zero]
  exact Finset.sum_congr rfl fun k _ =>
    (congrArg (c k • ·) (hg (e.symm k).2).symm).trans (map_smul R.mkQ (c k) _).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The direction in which the path `Y` changes the equation at `u = Φ (·, ξ₀)`, read in the
fibre of the chart family. -/
def chartPerturbation (Φ : (ℝ × ℝ) × E → X) (J Y : HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) X)
    (u : ℝ × ℝ → X) (ξ₀ : ℝ × ℝ → E) (x : ℝ × ℝ) : E :=
  (fibreDeriv Φ (x, ξ₀ x)).inverse
    ((flatPath Y x.1 (u x)).comp (flatPath J x.1 (u x)) (flatDeriv u x (0, 1)) -
      (flatPath J x.1 (u x)).comp (flatPath Y x.1 (u x)) (flatDeriv u x (0, 1)))

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- The perturbation term in a chart of the manifold. -/
theorem chartPerturbation_eq {Φ : (ℝ × ℝ) × E → X}
    {J Y : HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) X} {u : ℝ × ℝ → X} {ξ₀ : ℝ × ℝ → E}
    {x : ℝ × ℝ} {x₀ : X} (hu : Φ (x, ξ₀ x) = u x) (hud : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u x)
    (hΦ : MDifferentiableAt 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) Φ (x, ξ₀ x))
    (hf : (fibreDeriv Φ (x, ξ₀ x)).IsInvertible) (hx : u x ∈ (chartAt E x₀).source) :
    chartPerturbation Φ J Y u ξ₀ x =
      ((fderiv ℝ (extChartAt 𝓘(ℝ, E) x₀ ∘ Φ) (x, ξ₀ x)).comp
          (ContinuousLinearMap.inr ℝ (ℝ × ℝ) E)).inverse
        (((coefficients Y x₀ (x.1, extChartAt 𝓘(ℝ, E) x₀ (u x))).comp
            (coefficients J x₀ (x.1, extChartAt 𝓘(ℝ, E) x₀ (u x))) -
          (coefficients J x₀ (x.1, extChartAt 𝓘(ℝ, E) x₀ (u x))).comp
            (coefficients Y x₀ (x.1, extChartAt 𝓘(ℝ, E) x₀ (u x))))
          (fderiv ℝ (fun x => extChartAt 𝓘(ℝ, E) x₀ (u x)) x (0, 1))) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set L : E →L[ℝ] E := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀) (u x) with hL
  have hco : ∀ (A : HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) X) (v : E),
      coefficients A x₀ (x.1, extChartAt 𝓘(ℝ, E) x₀ (u x)) (L v) =
        L (flatPath A x.1 (u x) v) := by
    intro A v
    have hs : (extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ (u x)) = u x :=
      (extChartAt 𝓘(ℝ, E) x₀).left_inv (by rwa [extChartAt_source])
    show mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀)
        ((extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ (u x)))
        (A x.1 ((extChartAt 𝓘(ℝ, E) x₀).symm (extChartAt 𝓘(ℝ, E) x₀ (u x)))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₀).symm
            (extChartAt 𝓘(ℝ, E) x₀ (u x)) (L v))) = _
    rw [hs]
    exact congrArg (fun w => L (flatPath A x.1 (u x) w))
      (ContinuousLinearMap.ext_iff.1 (mfderiv_extChartAt_symm_comp hx) v)
  have hder : fderiv ℝ (fun x => extChartAt 𝓘(ℝ, E) x₀ (u x)) x (0, 1) =
      L (flatDeriv u x (0, 1)) := by
    have h := mfderiv_comp (I' := 𝓘(ℝ, E)) (I'' := 𝓘(ℝ, E)) x
      (mdifferentiableAt_extChartAt (I := 𝓘(ℝ, E)) hx) hud
    rw [mfderiv_eq_fderiv] at h
    exact DFunLike.congr_fun h ((0, 1) : ℝ × ℝ)
  have hgr : (fderiv ℝ (extChartAt 𝓘(ℝ, E) x₀ ∘ Φ) (x, ξ₀ x)).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) E) = L.comp (fibreDeriv Φ (x, ξ₀ x)) :=
    ContinuousLinearMap.ext fun v => by
      rw [hL, ← hu]
      exact GLUB.fderiv_extChartAt_comp hΦ (hu ▸ hx) _
  have hLinv : L.IsInvertible :=
    isInvertible_mfderiv_extChartAt (I := 𝓘(ℝ, E)) (by rwa [extChartAt_source])
  rw [hgr, hder]
  refine (hLinv.comp hf).bijective.1 ?_
  rw [(hLinv.comp hf).self_apply_inverse]
  simp only [chartPerturbation, ContinuousLinearMap.comp_apply, sub_apply, hf.self_apply_inverse,
    map_sub, hco]

variable [FiniteDimensional ℝ E] [T2Space X]
  {J : HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) X} {u : ℝ × ℝ → X} {x y : X}
  {Φ : (ℝ × ℝ) × E → X} {ξ₀ : ℝ × ℝ → E}

/-- At an injective point of a solution outside the closed set `C`, a smooth path `Y` of
endomorphisms, zero on `C`, gives a perturbation term equal to a prescribed value at the point and
supported in a given neighbourhood of it: the product of a non-negative cut off function with a
map that is continuous at the point and does not depend on the neighbourhood. -/
theorem exists_perturbationValue (h : IsOpenStripSolution J u x y)
    (hΦ : ∀ p ∈ openStrip, ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) ∞ Φ (p, ξ₀ p))
    (hf : ∀ p ∈ openStrip, (fibreDeriv Φ (p, ξ₀ p)).IsInvertible)
    (hu : ∀ p ∈ openStrip, Φ (p, ξ₀ p) = u p) (hξ : ContinuousOn ξ₀ openStrip) {C : Set X}
    (hC : IsClosed C) {z : ℝ × ℝ} (hz : z ∈ openStrip) (hzC : u z ∉ C)
    (ht : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) u z (0, 1) ≠ 0) (hzx : u z ≠ x) (hzy : u z ≠ y)
    (hinj : ∀ t, u (z.1, t) = u z → t = z.2) (v : E) :
    ∃ w : ℝ × ℝ → E, ContinuousAt w z ∧ w z = v ∧ ∀ W ∈ 𝓝 z,
      ∃ (Y : HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) X) (ρ : ℝ × ℝ → ℝ),
      (∀ x₁, ContDiffOn ℝ ∞ (coefficients Y x₁)
        (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₁).target)) ∧
      (∀ s, ∀ q ∈ C, Y s q = 0) ∧
      (∀ p, 0 ≤ ρ p) ∧ 0 < ρ z ∧
      Continuous (fun p => ρ p • w p) ∧ HasCompactSupport (fun p => ρ p • w p) ∧
      tsupport (fun p => ρ p • w p) ⊆ W ∧
      ∀ p ∈ openStrip, ρ p • w p = chartPerturbation Φ J Y u ξ₀ p := by
  set x₀ := u z with hx₀
  set c := extChartAt 𝓘(ℝ, E) x₀ with hc
  set g : (ℝ × ℝ) × E → E := c ∘ Φ with hg
  set G : ℝ × ℝ → E →L[ℝ] E := fun p =>
    ((fderiv ℝ g (p, ξ₀ p)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) E)) with hG
  have hzs : u z ∈ c.source := mem_extChartAt_source _
  have hzs' : u z ∈ (chartAt E x₀).source := mem_chart_source E _
  have hch := h.eventually_chart hz hzs
  have hgz : ∀ᶠ p in 𝓝 z, ContDiffAt ℝ ∞ g (p, ξ₀ p) := by
    filter_upwards [hch] with p hp
    refine ((contMDiffAt_extChartAt' ?_).comp _ (hΦ p hp.1)).contDiffAt
    rw [hu p hp.1, ← extChartAt_source 𝓘(ℝ, E)]
    exact hp.2.1
  have hGc : ∀ᶠ p in 𝓝 z, ContinuousAt (fun p => (G p).inverse) p ∧ (G p).IsInvertible := by
    filter_upwards [hch, hgz, eventually_eventually_nhds.2 hch] with p hp hgp hp'
    have hsrc : Φ (p, ξ₀ p) ∈ (chartAt E x₀).source := by
      rw [hu p hp.1, ← extChartAt_source 𝓘(ℝ, E)]
      exact hp.2.1
    have hmd := (hΦ p hp.1).mdifferentiableAt (by simp)
    have hinv : (G p).IsInvertible :=
      (GLUB.chart_coefficients_eq (J := J) hmd hsrc (hf p hp.1)).1
    refine ⟨?_, hinv⟩
    have h1 : ContinuousAt (fderiv ℝ g) (p, ξ₀ p) :=
      ((hgp.of_le (m := 1) (WithTop.coe_le_coe.2 le_top)).fderiv_right (m := 0)
        le_rfl).continuousAt
    have h2 : ContinuousAt G p :=
      (h1.comp (f := fun p => (p, ξ₀ p)) (continuousAt_id.prodMk
        (hξ.continuousAt (isOpen_openStrip.mem_nhds hp.1)))).clm_comp continuousAt_const
    exact ContinuousAt.comp (g := ContinuousLinearMap.inverse)
      (hinv.contDiffAt_map_inverse (n := (0 : WithTop ℕ∞))).continuousAt h2
  set a : E := fderiv ℝ (fun p => c (u p)) z (0, 1) with ha
  have ha0 : a ≠ 0 := (h.fderiv_chart_eq_zero_iff hz hzs).not.2 ht
  have hopen : IsOpen (Ioo (0 : ℝ) 1 ×ˢ c.target) :=
    isOpen_Ioo.prod (isOpen_extChartAt_target x₀)
  set p₀ : ℝ × E := (z.1, c (u z)) with hp₀
  obtain ⟨L, hL⟩ := exists_commutator_eq (j := coefficients J x₀ p₀)
    (fun e => by
      rw [hp₀, hc, hx₀, coefficients_self J z.1 (u z)]
      exact h.almostComplex.1 z.1 (Ioo_subset_Icc_self hz.1) (u z) e) ha0 (G z v)
  set w : ℝ × ℝ → E := fun p => (G p).inverse ((L.comp (coefficients J x₀ (p.1, c (u p))) -
    (coefficients J x₀ (p.1, c (u p))).comp L) (fderiv ℝ (fun p => c (u p)) p (0, 1))) with hw
  have hwc : ∀ᶠ p in 𝓝 z, ContinuousAt w p := by
    filter_upwards [hch, hGc] with p hpc' hpG
    obtain ⟨-, hpc⟩ := hpc'
    have hJ : ContinuousAt (coefficients J x₀) (p.1, c (u p)) :=
      (h.contDiffOn_coefficients_Ioo x₀).continuousOn.continuousAt (hopen.mem_nhds hpc.2.2.1)
    have hJ' : ContinuousAt (fun p : ℝ × ℝ => coefficients J x₀ (p.1, c (u p))) p :=
      hJ.comp (f := fun p : ℝ × ℝ => (p.1, c (u p))) (continuousAt_fst.prodMk hpc.2.1.continuousAt)
    exact hpG.1.clm_apply (((continuousAt_const.clm_comp hJ').sub
      (hJ'.clm_comp continuousAt_const)).clm_apply
      (((hpc.2.1.of_le (m := 1) (WithTop.coe_le_coe.2 le_top)).fderiv_right (m := 0)
        le_rfl).continuousAt.clm_apply continuousAt_const))
  have hwz : w z = v := by
    rw [hw]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ← hp₀, ← ha, hL]
    exact hGc.self_of_nhds.2.inverse_apply_self v
  refine ⟨w, hwc.self_of_nhds, hwz, fun W hW => ?_⟩
  -- a compact neighbourhood of the point
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff_ball.1
    ((isOpen_openStrip.eventually_mem hz).and
      ((Filter.eventually_mem_set.2 hW).and (hch.and hwc)))
  let χ : ContDiffBump z := ⟨δ / 3, δ / 2, by linarith, by linarith⟩
  obtain ⟨O, hO, hOs⟩ := h.exists_nhds_preimage_subset hz hzx hzy hinj
    (closedBall_mem_nhds z χ.rIn_pos)
  have hg' : ContinuousAt (fun q : ℝ × E => (q.1, c.symm q.2)) p₀ :=
    continuous_fst.continuousAt.prodMk
      ((continuousAt_extChartAt_symm x₀).comp' (f := Prod.snd (α := ℝ)) (x := p₀)
        continuous_snd.continuousAt)
  have hpre : (fun q : ℝ × E => (q.1, c.symm q.2)) ⁻¹' (O ∩ univ ×ˢ Cᶜ) ∩ univ ×ˢ c.target ∈
      𝓝 p₀ := by
    refine inter_mem (hg' ?_) (prod_mem_nhds univ_mem (extChartAt_target_mem_nhds x₀))
    show O ∩ univ ×ˢ Cᶜ ∈ 𝓝 (z.1, c.symm (c (u z)))
    rw [c.left_inv hzs]
    exact inter_mem hO (prod_mem_nhds univ_mem (hC.isOpen_compl.mem_nhds hzC))
  obtain ⟨r, hr, hrsub⟩ := nhds_basis_closedBall.mem_iff.1 hpre
  set f : ContDiffBump p₀ := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩ with hf'
  have hts : tsupport f ⊆ closedBall p₀ r := by rw [f.tsupport_eq]
  set Y := chartEndomorphism x₀ f L with hYdef
  have hY0 : ∀ s y, (s, y) ∉ O ∩ univ ×ˢ Cᶜ → Y s y = 0 := fun s y hy => by
    refine chartEndomorphism_eq_zero fun hys => ?_
    by_contra hne
    have h' := (hrsub (hts (subset_tsupport f hne))).1
    rw [mem_preimage, c.left_inv (by rwa [hc, extChartAt_source])] at h'
    exact hy h'
  have hYs : ∀ x₁, ContDiffOn ℝ ∞ (coefficients Y x₁)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₁).target) :=
    contDiffOn_coefficients_chartEndomorphism f.contDiff f.hasCompactSupport
      (hts.trans fun q hq => (hrsub hq).2) L
  set P : ℝ × ℝ → E := fun p => chartPerturbation Φ J Y u ξ₀ p with hP
  have heq : ∀ p ∈ openStrip, u p ∈ c.source → P p = (G p).inverse
      (((coefficients Y x₀ (p.1, c (u p))).comp (coefficients J x₀ (p.1, c (u p))) -
        (coefficients J x₀ (p.1, c (u p))).comp (coefficients Y x₀ (p.1, c (u p))))
          (fderiv ℝ (fun p => c (u p)) p (0, 1))) := fun p hp hps =>
    chartPerturbation_eq (hu p hp)
      ((h.smooth.contMDiffAt (isOpen_openStrip.mem_nhds hp)).mdifferentiableAt (by simp))
      ((hΦ p hp).mdifferentiableAt (by simp)) (hf p hp)
      (by rwa [← extChartAt_source 𝓘(ℝ, E)])
  set ρ : ℝ × ℝ → ℝ := fun p => χ p * f (p.1, c (u p)) with hρ
  have hzball : z ∈ ball z δ := mem_ball_self hδ
  have hball : ∀ p ∈ ball z δ, P p = f (p.1, c (u p)) • w p := fun p hp => by
    obtain ⟨hpS, -, ⟨-, hpc⟩, -⟩ := hδs p hp
    rw [heq p hpS hpc.1, hYdef, coefficients_chartEndomorphism_self (c.map_source hpc.1)]
    simp [hw, smul_sub]
  have hoff : ∀ p ∈ openStrip, p ∉ closedBall z χ.rIn → P p = 0 := by
    intro p hp hpn
    have hY : Y p.1 (u p) = 0 := hY0 _ _ fun hmem => hpn (hOs p hp hmem.1)
    have hY' : flatPath Y p.1 (u p) = 0 := hY
    simp [hP, chartPerturbation, hY']
  have hρw : ∀ p, p ∈ ball z δ → ρ p • w p = χ p • P p := fun p hp => by
    rw [hball p hp, smul_smul]
  have hout : ∀ p, p ∉ ball z δ → χ p = 0 := fun p hp =>
    image_eq_zero_of_notMem_tsupport fun h' => by
      rw [χ.tsupport_eq] at h'
      exact hp (closedBall_subset_ball (half_lt_self hδ) h')
  have hρts : tsupport (fun p => ρ p • w p) ⊆ tsupport (χ : ℝ × ℝ → ℝ) :=
    (tsupport_smul_subset_left _ _).trans (tsupport_mul_subset_left)
  refine ⟨Y, ρ, hYs, fun s q hq => hY0 s q fun hmem => hmem.2.2 hq,
    fun p => mul_nonneg χ.nonneg f.nonneg, ?_, ?_,
    χ.hasCompactSupport.mul_right.smul_right, ?_, ?_⟩
  · simp only [hρ, ← hp₀, χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le),
      f.one_of_mem_closedBall (mem_closedBall_self f.rIn_pos.le), one_mul, zero_lt_one]
  · refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p ∈ ball z δ
    · obtain ⟨hpS, -, ⟨-, hpc⟩, hpw⟩ := hδs p hp
      exact (χ.continuous.continuousAt.mul (ContinuousAt.comp (g := f)
        f.continuous.continuousAt (continuousAt_fst.prodMk hpc.2.1.continuousAt))).smul hpw
    · refine (continuousAt_const (y := (0 : E))).congr ?_
      have hp' : p ∉ tsupport (χ : ℝ × ℝ → ℝ) := by
        rw [χ.tsupport_eq]
        exact fun h' => hp (closedBall_subset_ball (half_lt_self hδ) h')
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hp'] with q hq
      simp [hρ, hq]
  · refine hρts.trans ?_
    rw [χ.tsupport_eq]
    exact fun p hp => (hδs p (closedBall_subset_ball (half_lt_self hδ) hp)).2.1
  · intro p hp
    by_cases hp' : p ∈ closedBall z χ.rIn
    · rw [hρw p (closedBall_subset_ball (by linarith [show χ.rIn = δ / 3 from rfl]) hp'),
        χ.one_of_mem_closedBall hp', one_smul]
    · by_cases hpb : p ∈ ball z δ
      · rw [hρw p hpb, hoff p hp hp', smul_zero]
        exact (hoff p hp hp').symm
      · simp only [hρ, hout p hpb, zero_mul, zero_smul]
        exact (hoff p hp hp').symm

/-- The restriction of the area to the strip charges the open strip alone. -/
theorem restrict_openStrip :
    (volume : Measure (ℝ × ℝ)).restrict openStrip = volume.restrict HeegaardFloer.strip := by
  rw [HeegaardFloer.strip, ← LP.restrict_interior_strip, interior_prod_eq, interior_Icc,
    interior_univ, openStrip]

/-- For a non-constant solution with a point outside the closed set `C` at a time outside the
closed set `S`, an operator into `L^p` of the strip with closed range of finite codimension becomes
onto after finitely many perturbation terms with paths that are zero on `C` and at the times in `S`
are added, if a functional killing the range and, at the points of an open set, a family of test
functions of every value and small support vanishes. -/
theorem exists_finite_perturbations (h : IsOpenStripSolution J u x y)
    (hnc : ∃ p ∈ openStrip, u p ≠ x)
    (hΦ : ∀ p ∈ openStrip, ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × E) 𝓘(ℝ, E) ∞ Φ (p, ξ₀ p))
    (hf : ∀ p ∈ openStrip, (fibreDeriv Φ (p, ξ₀ p)).IsInvertible)
    (hu : ∀ p ∈ openStrip, Φ (p, ξ₀ p) = u p) (hξ : ContinuousOn ξ₀ openStrip) {C : Set X}
    (hC : IsClosed C) {S : Set ℝ} (hS : IsClosed S) (hoff : ∃ q ∈ openStrip, q.1 ∉ S ∧ u q ∉ C)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {R : Submodule ℝ (Lp E p (volume.restrict HeegaardFloer.strip))}
    (hR : IsClosed (R : Set (Lp E p (volume.restrict HeegaardFloer.strip)))) (hfin : R.CoFG)
    (hcok : ∀ l : Lp E p (volume.restrict HeegaardFloer.strip) →L[ℝ] ℝ, (∀ g ∈ R, l g = 0) →
      (∃ U : Set (ℝ × ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ openStrip ∧ ∀ z ∈ U, ∀ v : E,
        ∃ w : ℝ × ℝ → E, ContinuousAt w z ∧ w z = v ∧ ∀ W ∈ 𝓝 z,
          ∃ ρ : ℝ × ℝ → ℝ, (∀ q, 0 ≤ ρ q) ∧ 0 < ρ z ∧ Continuous (fun q => ρ q • w q) ∧
          HasCompactSupport (fun q => ρ q • w q) ∧ tsupport (fun q => ρ q • w q) ⊆ W ∧
          ∀ hm : MemLp (fun q => ρ q • w q) p (volume.restrict HeegaardFloer.strip),
            l (hm.toLp _) = 0) → l = 0) :
    ∃ (m : ℕ) (Y : Fin m → HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) X),
      (∀ i x₁, ContDiffOn ℝ ∞ (coefficients (Y i) x₁)
        (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₁).target)) ∧
      (∀ i s, ∀ q, s ∈ S ∨ q ∈ C → Y i s q = 0) ∧
      ∃ hm : ∀ i, MemLp (chartPerturbation Φ J (Y i) u ξ₀) p (volume.restrict HeegaardFloer.strip),
        ∀ η, ∃ g ∈ R, ∃ c : Fin m → ℝ, g + ∑ i, c i • (hm i).toLp _ = η := by
  have hopen : IsOpen ((openStrip ∩ u ⁻¹' Cᶜ) ∩ Prod.fst ⁻¹' Sᶜ) :=
    ((h.smooth.continuousOn).isOpen_inter_preimage isOpen_openStrip hC.isOpen_compl).inter
      (hS.isOpen_compl.preimage continuous_fst)
  obtain ⟨q₀, hq₀, hq₀S, hq₀C⟩ := hoff
  obtain ⟨U, hUW, hUo, hUne, hUinj⟩ := h.exists_isOpen_injective hnc hopen
    (inter_subset_left.trans inter_subset_left) ⟨q₀, ⟨hq₀, hq₀C⟩, hq₀S⟩
  let ι := {Y : HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) X //
    (∀ x₁, ContDiffOn ℝ ∞ (coefficients Y x₁)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₁).target)) ∧ (∀ s, ∀ q, s ∈ S ∨ q ∈ C → Y s q = 0) ∧
    MemLp (chartPerturbation Φ J Y u ξ₀) p (volume.restrict HeegaardFloer.strip)}
  suffices key : ∀ l : Lp E p (volume.restrict HeegaardFloer.strip) →L[ℝ] ℝ, (∀ g ∈ R, l g = 0) →
      (∀ Y : ι, l (Y.2.2.2.toLp _) = 0) → l = 0 by
    obtain ⟨m, i, hi⟩ :=
      exists_finite_augmentation hR hfin (fun Y : ι => Y.2.2.2.toLp _) key
    exact ⟨m, fun k => (i k).1, fun k => (i k).2.1, fun k => (i k).2.2.1,
      fun k => (i k).2.2.2, hi⟩
  intro l hl hlY
  refine hcok l hl ⟨U, hUo, hUne, fun z hz => (hUW hz).1.1, fun z hz v => ?_⟩
  obtain ⟨hzt, hzx, hzy, hzinj⟩ := hUinj z hz
  obtain ⟨w, hwc, hwz, hw⟩ :=
    exists_perturbationValue h hΦ hf hu hξ hC (hUW hz).1.1 (hUW hz).1.2 hzt hzx hzy hzinj v
  refine ⟨w, hwc, hwz, fun W hW => ?_⟩
  obtain ⟨Y, ρ, hYs, hYC, hρ, hρz, hc, hcs, hts, heq⟩ := hw W hW
  -- cut off in the time, away from `S`
  obtain ⟨r, hr, hrS⟩ := nhds_basis_closedBall.mem_iff.1 (hS.isOpen_compl.mem_nhds (hUW hz).2)
  let χ : ContDiffBump z.1 := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  set Y' : HeegaardFloer.EndomorphismPath 𝓘(ℝ, E) X := fun s q => χ s • Y s q
  have hcoef : ∀ x₁, coefficients Y' x₁ = fun q => χ q.1 • coefficients Y x₁ q := fun x₁ => by
    funext q
    exact ContinuousLinearMap.ext fun v => (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x₁)
      ((extChartAt 𝓘(ℝ, E) x₁).symm q.2)).map_smul (χ q.1) _
  have hY's : ∀ x₁, ContDiffOn ℝ ∞ (coefficients Y' x₁)
      (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, E) x₁).target) := fun x₁ => by
    rw [hcoef x₁]
    exact ((χ.contDiff.comp contDiff_fst).contDiffOn).smul (hYs x₁)
  have hY'0 : ∀ s, ∀ q, s ∈ S ∨ q ∈ C → Y' s q = 0 := by
    rintro s q (hs | hq)
    · have : χ s = 0 := image_eq_zero_of_notMem_tsupport fun h' => by
        rw [χ.tsupport_eq] at h'
        exact hrS h' hs
      simp [Y', this]
    · simp [Y', hYC s q hq]
  have hmul : (fun p => (χ p.1 * ρ p) • w p) = fun p => χ p.1 • ρ p • w p :=
    funext fun p => mul_smul _ _ _
  refine ⟨fun p => χ p.1 * ρ p, fun p => mul_nonneg χ.nonneg (hρ p),
    mul_pos (χ.pos_of_mem_ball (mem_ball_self hr)) hρz, ?_, ?_, ?_, fun hm => ?_⟩
  · rw [hmul]
    exact (χ.continuous.comp continuous_fst).smul hc
  · rw [hmul]
    exact hcs.smul_left
  · rw [hmul]
    exact (tsupport_smul_subset_right _ _).trans hts
  have hae : (fun q => (χ q.1 * ρ q) • w q) =ᵐ[volume.restrict HeegaardFloer.strip]
      chartPerturbation Φ J Y' u ξ₀ := by
    rw [← restrict_openStrip]
    filter_upwards [ae_restrict_mem isOpen_openStrip.measurableSet] with q hq
    rw [mul_smul, heq q hq]
    simp [chartPerturbation, ← smul_sub,
      show flatPath Y' q.1 (u q) = χ q.1 • flatPath Y q.1 (u q) from rfl]
  rw [MemLp.toLp_congr hm (hm.ae_eq hae) hae]
  exact hlY ⟨Y', hY's, hY'0, hm.ae_eq hae⟩

end FloerAnalysis
