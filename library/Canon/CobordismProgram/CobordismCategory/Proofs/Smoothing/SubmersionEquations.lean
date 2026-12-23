import Canon.Bridge.Proofs.HigherBord.Smoothing.FamilyEquation

/-!
# Submersed families and their joint equations

A set in `ℝ^r × ℝ^k × |Δ^l|_e` is a submanifold submersed onto the extended simplex exactly when,
in the chart of the simplex, it is cut out along the fibres by equations which are smooth jointly
in the point and the parameter.

## Main results

* `CobordismProgram.Smoothing.isSmoothFamilyOn_of_submersion`
* `CobordismProgram.Smoothing.isSubmersiveOnAt_of_isSmoothFamilyOn`
-/

open Set Filter Canon.Bordism HigherBord
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Smoothing

variable {r k l n : ℕ}

/-- A set over the extended simplex in the chart of the simplex. -/
def chartSet (M : Set (Total r k l)) : Set (((Fin r → ℝ) × (Fin k → ℝ)) × (Fin l → ℝ)) :=
  {q | (q.1.1, q.1.2, (ExtSimplex.chart l).symm q.2) ∈ M}

/-- In a chart of the simplex a submersed family has jointly smooth equations. -/
theorem isSmoothFamilyOn_of_submersion {M : Set (Total r k l)}
    (h : ∀ x ∈ M, IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (simplexProj r k l)
      (simplexDirection l) x.toAmbient) :
    IsSmoothFamilyOn n (chartSet M) univ := by
  have hS : IsFibrewiseSubmanifold n (bundleSet M) := isFibrewiseSubmanifold_of_submersion h
  refine isSmoothFamilyOn_of_equations (hS.preimage (ExtSimplex.chart l).symm.continuous)
    fun p hp ↦ ?_
  set y : Total r k l := (p.1.1, p.1.2, (ExtSimplex.chart l).symm p.2) with hy
  have hyM : y ∈ M := hp
  obtain ⟨-, c, F, -, hF, -⟩ := h y hyM
  obtain ⟨U, hU, hyU, hMU⟩ := hF.2.2
  let a : ((Fin r → ℝ) × (Fin k → ℝ)) × (Fin l → ℝ) → Ambient r k l :=
    fun q ↦ (q.1.1, q.1.2, ((ExtSimplex.chart l).symm q.2).1)
  have ha : ContDiff ℝ ∞ a := (contDiff_fst.fst).prodMk
    ((contDiff_fst.snd).prodMk (ExtSimplex.contDiff_chart_symm.comp contDiff_snd))
  refine ⟨Fin c → ℝ, inferInstance, inferInstance, inferInstance, F ∘ a, a ⁻¹' U,
    hU.preimage ha.continuous, hyU, (hF.1.comp ha).contDiffOn, fun q hq hqM ↦ ?_, ?_⟩
  · exact (hMU ▸ (⟨⟨_, hqM, rfl⟩, hq⟩ : a q ∈ Total.toAmbient '' M ∩ U) :
      a q ∈ F ⁻¹' {0} ∩ U).1
  have hd : HasFDerivAt (fun e ↦ (F ∘ a) (e, p.2))
      ((fderiv ℝ F (a p)).comp (fibreIncl r k l)) p.1 := by
    have hin : HasFDerivAt (fun e ↦ a (e, p.2)) (fibreIncl r k l) p.1 := by
      have h1 : HasFDerivAt (fun e : (Fin r → ℝ) × (Fin k → ℝ) ↦
          (e.1, e.2, ((ExtSimplex.chart l).symm p.2).1)) ((ContinuousLinearMap.fst ℝ _ _).prod
            ((ContinuousLinearMap.snd ℝ _ _).prod 0)) p.1 :=
        hasFDerivAt_fst.prodMk (hasFDerivAt_snd.prodMk (hasFDerivAt_const _ _))
      exact h1
    exact ((hF.1.differentiable (by simp)) (a p)).hasFDerivAt.comp p.1 hin
  rw [show fibreDeriv (F ∘ a) p = _ from hd.fderiv]
  refine (Submodule.finrank_mono (t := verticalSpace M y) fun e he ↦ ?_).trans ?_
  · show _ ∈ Submodule.comap _ _
    rw [Submodule.mem_comap, tangentSpace_eq_ker hF ⟨_, hyM, rfl⟩]
    exact he
  · rw [← span_tangentConeAt_eq_verticalSpace hyM (h y hyM)]
    exact (hS.finrank_span_tangentConeAt (p := ((y.1, y.2.1), y.2.2)) hyM).le

/-- A set with jointly smooth equations in the chart of the simplex is submersed onto it. -/
theorem isSubmersiveOnAt_of_isSmoothFamilyOn {M : Set (Total r k l)}
    (h : IsSmoothFamilyOn n (chartSet M) univ) {y : Total r k l} (hy : y ∈ M) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' M) (simplexProj r k l) (simplexDirection l)
      y.toAmbient := by
  set x : ((Fin r → ℝ) × (Fin k → ℝ)) × (Fin l → ℝ) :=
    ((y.1, y.2.1), ExtSimplex.chart l y.2.2) with hx
  have hxS : x ∈ chartSet M := by
    show (y.1, y.2.1, (ExtSimplex.chart l).symm (ExtSimplex.chart l y.2.2)) ∈ M
    rwa [Homeomorph.symm_apply_apply]
  obtain ⟨c, f, W, hW, hxW, hc, hf, hsurj, hfW⟩ := h x hxS trivial
  obtain ⟨χ₀, hχs, -, hχ₀, -, hχx⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (hW.mem_nhds hxW)
  let χ : ((Fin r → ℝ) × (Fin k → ℝ)) × (Fin l → ℝ) → ℝ :=
    fun q ↦ Real.smoothTransition (2 * χ₀ q)
  let g : ((Fin r → ℝ) × (Fin k → ℝ)) × (Fin l → ℝ) → Fin c → ℝ := fun q ↦ χ q • f q
  have hg : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun q ↦ by
    by_cases hq : q ∈ tsupport χ₀
    · exact ((Real.smoothTransition.contDiff.comp (contDiff_const.mul hχ₀)).contDiffAt).smul
        (hf.contDiffAt (hW.mem_nhds (hχs hq)))
    · refine contDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport χ₀).isOpen_compl.mem_nhds hq] with z hz
      simp [g, χ, image_eq_zero_of_notMem_tsupport hz, Real.smoothTransition.zero]
  let O : Set (((Fin r → ℝ) × (Fin k → ℝ)) × (Fin l → ℝ)) := W ∩ χ₀ ⁻¹' Ioi (1 / 2)
  have hO : IsOpen O := hW.inter (isOpen_Ioi.preimage hχ₀.continuous)
  have hxO : x ∈ O := ⟨hxW, by show 1 / 2 < χ₀ x; rw [hχx]; norm_num⟩
  have hgf : EqOn g f O := fun q hq ↦ by
    have h1 : 1 / 2 < χ₀ q := hq.2
    simp [g, χ, Real.smoothTransition.one_of_one_le (show 1 ≤ 2 * χ₀ q by linarith)]
  -- the equation on the ambient space
  let τ : Ambient r k l →L[ℝ] ((Fin r → ℝ) × (Fin k → ℝ)) × (Fin l → ℝ) :=
    (fibrePart r k l).prod (ContinuousLinearMap.pi fun i : Fin l ↦
      (ContinuousLinearMap.proj i.succ).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
  let σ : Ambient r k l →L[ℝ] ℝ := (∑ i : Fin (l + 1), ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))
  let G : Ambient r k l → Fin (c + 1) → ℝ := fun a ↦ Fin.cons (σ a - 1) (g (τ a))
  have hG : ContDiff ℝ ∞ G := contDiff_pi.2 (Fin.cases
    (by simpa [G] using σ.contDiff.sub contDiff_const)
    fun i ↦ by
      simp only [G, Fin.cons_succ]
      exact (contDiff_apply ℝ ℝ i).comp (hg.comp τ.contDiff))
  set D := fderiv ℝ g x with hD
  have hfib : ∀ z, ∃ e, D (e, (0 : Fin l → ℝ)) = z := fun z ↦ by
    obtain ⟨e, he⟩ := hsurj x hxW z
    refine ⟨e, ?_⟩
    have h1 : fibreDeriv g x = fibreDeriv f x :=
      (eventuallyEq_slice_of_eqOn hO hgf hxO).fderiv_eq
    have h2 : fibreDeriv g x = D.comp (ContinuousLinearMap.inl ℝ _ _) :=
      (HasFDerivAt.comp (g := g) x.1 ((hg.differentiable (by simp)) x).hasFDerivAt
        (hasFDerivAt_prodMk_left x.1 x.2)).fderiv
    rw [← he, ← h1, h2]
    rfl
  have hGd : ∀ v, fderiv ℝ G y.toAmbient v = Fin.cons (σ v) (D (τ v)) := by
    intro v
    have hd : ∀ i, HasFDerivAt (fun a ↦ G a i)
        ((Fin.cons σ (fun i ↦ (ContinuousLinearMap.proj i).comp (D.comp τ)) :
          Fin (c + 1) → Ambient r k l →L[ℝ] ℝ) i) y.toAmbient := by
      refine Fin.cases ?_ fun i ↦ ?_
      · simpa [G] using σ.hasFDerivAt.sub_const (1 : ℝ) (x := y.toAmbient)
      · simp only [G, Fin.cons_succ]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin c ↦ ℝ) i).hasFDerivAt.comp
          y.toAmbient (((hg.differentiable (by simp)) x).hasFDerivAt.comp y.toAmbient τ.hasFDerivAt)
    rw [(hasFDerivAt_pi.2 hd).fderiv]
    funext i
    refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp
  refine ⟨⟨y, hy, rfl⟩, c + 1, G, ?_,
    ⟨hG, fun w ↦ ?_, τ ⁻¹' O, hO.preimage τ.continuous, hxO, ?_⟩,
    fun v hv ↦ (mem_simplexDirection _).2 (by
      rw [hGd] at hv
      simpa [σ, simplexProj] using congrFun hv 0), fun w hw ↦ ?_⟩
  · simp only [finrank_ambient]
    rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun] at hc
    omega
  · obtain ⟨e, he⟩ := hfib (Fin.tail w)
    refine ⟨(e.1, e.2, Pi.single 0 (w 0)), ?_⟩
    rw [hGd]
    have h1 : τ (e.1, e.2, Pi.single 0 (w 0)) = (e, (0 : Fin l → ℝ)) :=
      Prod.ext rfl (funext fun i ↦ by simp [τ])
    rw [h1, he]
    refine funext (Fin.cases ?_ fun i ↦ rfl)
    simp [σ]
  · ext a
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, ha⟩
      refine ⟨?_, ha⟩
      have h1 : ∑ i, z.toAmbient.2.2 i = 1 := z.2.2.2
      have hz' : f (τ z.toAmbient) = 0 := by
        refine (hfW _ ha.1).1 ?_
        show (z.1, z.2.1, (ExtSimplex.chart l).symm (ExtSimplex.chart l z.2.2)) ∈ M
        rwa [Homeomorph.symm_apply_apply]
      refine funext (Fin.cases ?_ fun i ↦ ?_)
      · simp [G, σ, h1]
      · simp [G, hgf ha, hz']
    · rintro ⟨ha0, ha⟩
      refine ⟨?_, ha⟩
      have ha0' : G a = 0 := ha0
      have h1 : ∑ i, a.2.2 i = 1 := by
        simpa [G, σ, sub_eq_zero] using congrFun ha0' 0
      let z : Total r k l := (a.1, a.2.1, ⟨a.2.2, h1⟩)
      refine ⟨z, ?_, rfl⟩
      have hf0 : f (τ a) = 0 := funext fun i ↦ by
        simpa [G, hgf ha] using congrFun ha0' i.succ
      have h3 : (z.1, z.2.1, (ExtSimplex.chart l).symm (ExtSimplex.chart l z.2.2)) ∈ M :=
        (hfW _ ha.1).2 hf0
      rwa [Homeomorph.symm_apply_apply] at h3
  · obtain ⟨e, he⟩ := hfib (-(D (τ ((0, 0, w) : Ambient r k l))))
    refine ⟨((0, 0, w) : Ambient r k l) + fibreIncl r k l e, ?_, by simp [simplexProj]⟩
    rw [hGd, map_add τ]
    have h1 : τ (fibreIncl r k l e) = (e, (0 : Fin l → ℝ)) :=
      Prod.ext rfl (funext fun i ↦ by simp [τ])
    rw [h1, map_add D, he, add_neg_cancel]
    refine funext (Fin.cases ?_ fun i ↦ rfl)
    simpa [σ] using (mem_simplexDirection w).1 hw

end CobordismProgram.Smoothing
