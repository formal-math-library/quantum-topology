/-
Families of charts adapted to the deformation of one complex structure of a surface into another.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.Coordinates
import Canon.Lemmas.FloerAnalysis.CONT.Isothermal.WirtingerMap
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Charts of a family of complex structures on one surface

Let `e : S → S'` be a smooth map of Riemann surfaces with positive determinant everywhere and
`τ` a smooth real function with `|τ| ≤ 1`.  At the parameter `t` the complex structure to be put
on `S` is the one whose Beltrami coefficient is `τ t` times that of `e`; it is that of `S` where
`τ = 0` and the one pulled back from `S'` where `τ = 1`.  An adapted chart is a partial
diffeomorphism `(t, p) ↦ (t, f_t p)` all of whose slices `f_t` are coordinates for these
structures.  Adapted charts exist at every point, by isothermal coordinates with a parameter, and
their transition functions are holomorphic in `p`.

## Main results

* `FloerAnalysis.Beltrami.Deformation.exists_isAdapted`: adapted charts exist at every point.
* `FloerAnalysis.Beltrami.Deformation.IsAdapted.differentiableAt_transition`: the transition
  functions are holomorphic.
* `FloerAnalysis.Beltrami.Deformation.IsAdapted.contDiffOn_transition`: they are jointly smooth.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Filter Set

noncomputable section

namespace FloerAnalysis.Beltrami

/-- A map to a second Riemann surface with a weight function: the bookkeeping for the deformation
of the complex structure of the first surface into the pulled back one. -/
structure Deformation (S S' : Type*) [TopologicalSpace S] [ChartedSpace ℂ S] [TopologicalSpace S']
    [ChartedSpace ℂ S'] where
  /-- The map to the second surface. -/
  map : S → S'
  /-- The map is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ map
  /-- The map preserves orientation and has bijective derivatives. -/
  det_pos : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) map p : ℂ →L[ℝ] ℂ).det
  /-- The weight of the pulled back structure at a parameter. -/
  weight : ℝ → ℝ
  /-- The weight is smooth. -/
  contDiff_weight : ContDiff ℝ ∞ weight
  /-- The weight is at most one in absolute value. -/
  abs_weight_le : ∀ t, |weight t| ≤ 1

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S']

/-- The derivative of the slice at `x.1` of a map `E` of `ℝ × S` into `ℝ × ℂ`, at `x.2`. -/
def sliceDeriv (E : ℝ × S → ℝ × ℂ) (x : ℝ × S) : ℂ →L[ℝ] ℂ :=
  mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun p => (E (x.1, p)).2) x.2

/-- The derivative of a function on a Riemann surface in the coordinate of a chart. -/
theorem mfderiv_eq_fderiv_comp_symm {g : S → ℂ} {G : ℂ → ℂ} {p₀ p : S}
    (hp : p ∈ (chartAt ℂ p₀).source) (hG : DifferentiableAt ℝ G (chartAt ℂ p₀ p))
    (heq : g =ᶠ[𝓝 p] G ∘ chartAt ℂ p₀) :
    ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g p v =
      fderiv ℝ G (chartAt ℂ p₀ p) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p₀) p v) := by
  intro v
  rw [heq.mfderiv_eq, mfderiv_comp p hG.mdifferentiableAt (mfderiv_chartAt_apply hp).1,
    mfderiv_eq_fderiv]
  rfl

namespace Deformation

variable (D : Deformation S S')

/-- The Beltrami coefficient of the structure at the parameter `t`, at the point `p`, in the
preferred chart at `p`. -/
def coefficient (t : ℝ) (p : S) : ℂ :=
  D.weight t * (dbarMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) D.map p) /
    dzMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) D.map p))

omit [RiemannSurface S] [RiemannSurface S'] in
/-- The complex linear part of the derivative of the map does not vanish. -/
theorem dzMap_ne_zero (p : S) : dzMap (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) D.map p) ≠ 0 := fun h => by
  have h1 := norm_dbarMap_lt (D.det_pos p)
  rw [h, norm_zero] at h1
  exact not_lt_of_ge (norm_nonneg _) h1

omit [RiemannSurface S] [RiemannSurface S'] in
/-- The Beltrami coefficient has modulus less than one. -/
theorem norm_coefficient_lt (t : ℝ) (p : S) : ‖D.coefficient t p‖ < 1 := by
  rw [coefficient, norm_mul, norm_div, Complex.norm_real]
  refine lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) (D.abs_weight_le t)) ?_
  rw [div_lt_one (norm_pos_iff.2 (D.dzMap_ne_zero p))]
  exact norm_dbarMap_lt (D.det_pos p)

/-- The chart `E` of `ℝ × S` is adapted to the deformation: it preserves the parameter, is a
partial diffeomorphism, and every slice satisfies the Beltrami equation of its parameter. -/
structure IsAdapted (E : OpenPartialHomeomorph (ℝ × S) (ℝ × ℂ)) : Prop where
  /-- The chart preserves the parameter. -/
  fst_eq : ∀ x ∈ E.source, (E x).1 = x.1
  /-- The chart is smooth. -/
  contMDiffOn : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ × ℂ) ∞ E E.source
  /-- The inverse of the chart is smooth. -/
  contMDiffOn_symm : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) ∞ E.symm E.target
  /-- The slices are coordinates for the structures. -/
  beltrami : ∀ x ∈ E.source, dzMap (sliceDeriv E x) ≠ 0 ∧
    dbarMap (sliceDeriv E x) = D.coefficient x.1 x.2 * dzMap (sliceDeriv E x)

omit [RiemannSurface S] [RiemannSurface S'] in
/-- The map read in two charts. -/
theorem writtenIn_eventuallyEq (p₀ : S) {p : S} (hp : p ∈ (chartAt ℂ p₀).source) :
    (chartAt ℂ (D.map p₀) ∘ D.map) =ᶠ[𝓝 p]
      (chartAt ℂ (D.map p₀) ∘ D.map ∘ (chartAt ℂ p₀).symm) ∘ chartAt ℂ p₀ := by
  filter_upwards [(chartAt ℂ p₀).open_source.mem_nhds hp] with p' hp'
  simp [(chartAt ℂ p₀).left_inv hp']

/-- The coefficient at `(t, p)` in the chart at a nearby point `p₀`. -/
theorem coefficient_eq {p₀ p : S} (hp : p ∈ (chartAt ℂ p₀).source)
    (hp' : D.map p ∈ (chartAt ℂ (D.map p₀)).source)
    (hd : DifferentiableAt ℝ (chartAt ℂ (D.map p₀) ∘ D.map ∘ (chartAt ℂ p₀).symm)
      (chartAt ℂ p₀ p))
    {c : ℂ} (hc0 : c ≠ 0)
    (hc : ∀ v : ℂ, mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (chartAt ℂ p₀) p v = c * v) (t : ℝ) :
    let M := fderiv ℝ (chartAt ℂ (D.map p₀) ∘ D.map ∘ (chartAt ℂ p₀).symm) (chartAt ℂ p₀ p)
    dzMap M ≠ 0 ∧ ‖dbarMap M / dzMap M‖ < 1 ∧
      D.coefficient t p = D.weight t * (dbarMap M / dzMap M) * (conj c / c) := by
  intro M
  set de : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) D.map p with hde
  obtain ⟨hmd', c', hc'0, hc'⟩ := mfderiv_chartAt_apply hp'
  have hdem : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) D.map p :=
    D.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have h1 : ∀ v : ℂ, c' * de v = M (c * v) := by
    intro v
    have h2 := mfderiv_eq_fderiv_comp_symm hp hd (D.writtenIn_eventuallyEq p₀ hp) v
    rw [mfderiv_comp p hmd' hdem] at h2
    rw [← hc']
    exact h2.trans (by rw [hc])
  set L : ℂ →L[ℝ] ℂ := c' • de with hL
  have hLr := dz_dbar_of_comp_right (L := L) (M := M) (c := c) fun ζ => by
    simpa [hL] using h1 ζ
  have hLl := dz_dbar_of_comp_left (L := L) (M := de) (c := c') fun ζ => by simp [hL]
  have hdz0 : dzMap de ≠ 0 := D.dzMap_ne_zero p
  have hMz : dzMap M ≠ 0 := fun h0 => by
    have h2 := hLl.1.symm.trans hLr.1
    rw [h0, zero_mul] at h2
    exact mul_ne_zero hc'0 hdz0 h2
  have hz : dzMap M = c' * dzMap de / c := by
    rw [eq_div_iff hc0]; exact hLr.1.symm.trans hLl.1
  have hcc : conj c ≠ 0 := by simpa using hc0
  have hb : dbarMap M = c' * dbarMap de / conj c := by
    rw [eq_div_iff hcc]; exact hLr.2.symm.trans hLl.2
  refine ⟨hMz, ?_, ?_⟩
  · rw [hz, hb]
    simp only [norm_div, norm_mul, Complex.norm_conj]
    have hlt := norm_dbarMap_lt (D.det_pos p)
    rw [← hde] at hlt
    rw [div_div_div_cancel_right₀ (norm_ne_zero_iff.2 hc0),
      mul_div_mul_left _ _ (norm_ne_zero_iff.2 hc'0), div_lt_one (norm_pos_iff.2 hdz0)]
    exact hlt
  · rw [coefficient, ← hde, hz, hb]
    field_simp

/-- **Adapted charts exist at every point.** -/
theorem exists_isAdapted (t₀ : ℝ) (p₀ : S) :
    ∃ E, D.IsAdapted E ∧ (t₀, p₀) ∈ E.source := by
  set φ := chartAt ℂ p₀ with hφ
  set ψ := chartAt ℂ (D.map p₀) with hψ
  set F : ℂ → ℂ := ψ ∘ D.map ∘ φ.symm with hF
  set U : Set ℂ := φ.target ∩ φ.symm ⁻¹' (D.map ⁻¹' ψ.source) with hU
  have hUo : IsOpen U := φ.isOpen_inter_preimage_symm (D.contMDiff.continuous.isOpen_preimage _
    ψ.open_source)
  have hFs : ContDiffOn ℝ ∞ F U := by
    rw [← contMDiffOn_iff_contDiffOn]
    refine (contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞)).comp ?_ fun z hz => hz.2
    exact (D.contMDiff.comp_contMDiffOn (contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞))).mono
      fun z hz => hz.1
  have hdF : ContDiffOn ℝ ∞ (fderiv ℝ F) U := hFs.fderiv_of_isOpen hUo (by simp)
  have hkey : ∀ z ∈ U, dzMap (fderiv ℝ F z) ≠ 0 ∧
      ‖dbarMap (fderiv ℝ F z) / dzMap (fderiv ℝ F z)‖ < 1 := by
    intro z hz
    obtain ⟨-, c, hc0, hc⟩ := mfderiv_chartAt_apply (φ.map_target hz.1)
    have hzz : φ (φ.symm z) = z := φ.right_inv hz.1
    have h := D.coefficient_eq (φ.map_target hz.1) hz.2
      (by rw [hzz]; exact (hFs.differentiableOn (by simp)).differentiableAt (hUo.mem_nhds hz))
      hc0 hc 0
    rw [hzz] at h
    exact ⟨h.1, h.2.1⟩
  set μ : ℝ × ℂ → ℂ := fun x =>
    D.weight x.1 * (dbarMap (fderiv ℝ F x.2) / dzMap (fderiv ℝ F x.2)) with hμ
  have hμs : ContDiffOn ℝ (⊤ : ℕ∞) μ (univ ×ˢ U) := by
    have h2 : MapsTo Prod.snd ((univ : Set ℝ) ×ˢ U) U := fun x hx => hx.2
    have hL : ∀ v : ℂ, ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => fderiv ℝ F x.2 v) (univ ×ˢ U) :=
      fun v => (hdF.comp contDiffOn_snd h2).clm_apply contDiffOn_const
    have hw : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => (D.weight x.1 : ℂ)) (univ ×ˢ U) :=
      (Complex.ofRealCLM.contDiff.comp (D.contDiff_weight.comp contDiff_fst)).contDiffOn
    have hz : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => dzMap (fderiv ℝ F x.2)) (univ ×ˢ U) :=
      ((hL 1).sub (contDiffOn_const.mul (hL Complex.I))).div_const 2
    have hb : ContDiffOn ℝ ∞ (fun x : ℝ × ℂ => dbarMap (fderiv ℝ F x.2)) (univ ×ˢ U) :=
      ((hL 1).add (contDiffOn_const.mul (hL Complex.I))).div_const 2
    simp only [hμ, div_eq_mul_inv]
    exact hw.mul (hb.mul (hz.inv fun x hx => (hkey x.2 hx.2).1))
  have hz₀ : φ p₀ ∈ U := by
    refine ⟨φ.map_source (mem_chart_source ℂ p₀), ?_⟩
    simp [hφ, hψ, (chartAt ℂ p₀).left_inv (mem_chart_source ℂ p₀)]
  have hμ1 : ‖μ (t₀, φ p₀)‖ < 1 := by
    simp only [hμ]
    rw [norm_mul, Complex.norm_real]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (D.abs_weight_le t₀))
      (hkey _ hz₀).2
  obtain ⟨e, he₀, hesub, hes, hesym, he⟩ :=
    exists_isothermal (isOpen_univ.prod hUo) hμs (show (t₀, φ p₀) ∈ univ ×ˢ U from ⟨trivial, hz₀⟩)
      hμ1
  set P := (OpenPartialHomeomorph.refl ℝ).prod φ with hP
  refine ⟨P ≫ₕ e, ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_⟩, ?_⟩
  · exact (he (P x) hx.2).1
  · refine hes.contMDiffOn.comp (((contMDiff_fst.contMDiffOn).prodMk_space
      ((contMDiffOn_chart (I := 𝓘(ℝ, ℂ)) (n := ∞)).comp contMDiff_snd.contMDiffOn
        fun x hx => hx.2)).mono fun x hx => hx.1) fun x hx => hx.2
  · refine ((contDiff_fst.comp_contDiffOn hesym).contMDiffOn.mono inter_subset_left).prodMk
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞)).comp
        ((contDiff_snd.comp_contDiffOn hesym).contMDiffOn.mono inter_subset_left) fun y hy => hy.2.2)
  · obtain ⟨t, p⟩ := x
    have hp : p ∈ φ.source := hx.1.2
    have hPx : (t, φ p) ∈ e.source := hx.2
    obtain ⟨-, c, hc0, hc⟩ := mfderiv_chartAt_apply hp
    obtain ⟨-, -, hdz, hdb⟩ := he _ hPx
    set f := fun q => (e q).2 with hf
    have hfd : DifferentiableAt ℝ f (t, φ p) :=
      ((hes.differentiableOn (by simp)).differentiableAt (e.open_source.mem_nhds hPx)).snd
    set G : ℂ → ℂ := fun z => f (t, z) with hG
    have hin : HasFDerivAt (fun z : ℂ => (t, z)) ((0 : ℂ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℂ))
        (φ p) := (hasFDerivAt_const t (φ p)).prodMk (hasFDerivAt_id (φ p))
    have hGd : HasFDerivAt G ((fderiv ℝ f (t, φ p)).comp
        ((0 : ℂ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℂ))) (φ p) :=
      hfd.hasFDerivAt.comp (φ p) hin
    have hs : ∀ ζ : ℂ, sliceDeriv (P ≫ₕ e) (t, p) ζ = fderiv ℝ f (t, φ p) (0, c * ζ) := by
      intro ζ
      have h := mfderiv_eq_fderiv_comp_symm (g := fun p' => ((P ≫ₕ e) (t, p')).2) (G := G) hp
        hGd.differentiableAt (Eventually.of_forall fun p' => rfl) ζ
      rw [hGd.fderiv, hc] at h
      exact h
    have hdd := dz_dbar_of_eq (L := sliceDeriv (P ≫ₕ e) (t, p))
      (a := dzAt f (t, φ p) * c) (b := dbarAt f (t, φ p) * conj c) fun ζ => by
        rw [hs, fderiv_zero_apply, map_mul]; ring
    have hU' := (hesub hPx).2
    have hco := D.coefficient_eq hp (by simpa [hU, φ.left_inv hp] using hU'.2)
      ((hFs.differentiableOn (by simp)).differentiableAt (hUo.mem_nhds hU')) hc0 hc t
    rw [hdd.1, hdd.2]
    refine ⟨mul_ne_zero hdz hc0, ?_⟩
    rw [hdb, hco.2.2]
    simp only [hμ, hF, hφ, hψ]
    field_simp
  · exact ⟨⟨trivial, mem_chart_source ℂ p₀⟩, he₀⟩

variable {D}

omit [RiemannSurface S] [RiemannSurface S'] in
/-- The slices of an adapted chart are real differentiable. -/
theorem IsAdapted.contMDiffAt_slice {E : OpenPartialHomeomorph (ℝ × S) (ℝ × ℂ)}
    (hE : D.IsAdapted E) {x : ℝ × S} (hx : x ∈ E.source) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun p => (E (x.1, p)).2) x.2 :=
  (contDiff_snd.contMDiff.contMDiffAt).comp x.2
    ((hE.contMDiffOn.contMDiffAt (E.open_source.mem_nhds hx)).comp x.2
      (contMDiffAt_const.prodMk contMDiffAt_id))

omit [RiemannSurface S] [RiemannSurface S'] in
/-- The transition functions of adapted charts are jointly smooth. -/
theorem IsAdapted.contDiffOn_transition {E E' : OpenPartialHomeomorph (ℝ × S) (ℝ × ℂ)}
    (hE : D.IsAdapted E) (hE' : D.IsAdapted E') :
    ContDiffOn ℝ ∞ (E.symm ≫ₕ E') (E.symm ≫ₕ E').source := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact hE'.contMDiffOn.comp (hE.contMDiffOn_symm.mono fun y hy => hy.1) fun y hy => hy.2

omit [RiemannSurface S] [RiemannSurface S'] in
/-- An adapted chart keeps the parameter backwards too. -/
theorem IsAdapted.fst_symm {E : OpenPartialHomeomorph (ℝ × S) (ℝ × ℂ)} (hE : D.IsAdapted E)
    {y : ℝ × ℂ} (hy : y ∈ E.target) : (E.symm y).1 = y.1 := by
  rw [← hE.fst_eq _ (E.map_target hy), E.right_inv hy]

omit [RiemannSurface S] [RiemannSurface S'] in
/-- **The transition functions of adapted charts are holomorphic in the coordinate.** -/
theorem IsAdapted.differentiableAt_transition {E E' : OpenPartialHomeomorph (ℝ × S) (ℝ × ℂ)}
    (hE : D.IsAdapted E) (hE' : D.IsAdapted E') {t : ℝ} {z : ℂ}
    (hz : (t, z) ∈ (E.symm ≫ₕ E').source) :
    DifferentiableAt ℂ (fun ζ => (E' (E.symm (t, ζ))).2) z := by
  set T := fun ζ => (E' (E.symm (t, ζ))).2 with hT
  have hTd : DifferentiableAt ℝ T z :=
    (((hE.contDiffOn_transition hE').differentiableOn (by simp)).differentiableAt
      ((E.symm ≫ₕ E').open_source.mem_nhds hz)).snd.comp z
        ((differentiableAt_const t).prodMk differentiableAt_id)
  refine differentiableAt_complex_of_dbarMap hTd ?_
  set x := E.symm (t, z) with hx
  have hx1 : x.1 = t := hE.fst_symm hz.1
  have hxs : x ∈ E.source := E.map_target hz.1
  obtain ⟨hd, hb⟩ := hE.beltrami x hxs
  obtain ⟨-, hb'⟩ := hE'.beltrami x hz.2
  refine dbarMap_eq_zero_of_comp (D.norm_coefficient_lt x.1 x.2) hb hb' hd fun ζ => ?_
  set g := fun p => (E (x.1, p)).2 with hg
  have hgx : g x.2 = z := by
    show (E x).2 = z
    rw [hx, E.right_inv hz.1]
  have hev : (fun p => (E' (x.1, p)).2) =ᶠ[𝓝 x.2] T ∘ g := by
    have hc : ContinuousAt (fun p : S => (x.1, p)) x.2 := by fun_prop
    filter_upwards [hc.preimage_mem_nhds (E.open_source.mem_nhds hxs)] with p hp
    have h1 : (t, g p) = E (x.1, p) := Prod.ext ((hE.fst_eq _ hp).trans hx1).symm rfl
    simp only [Function.comp_apply, hT, h1, E.left_inv hp]
  show mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun p => (E' (x.1, p)).2) x.2 ζ =
    fderiv ℝ T z (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x.2 ζ)
  have hTg : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) T (g x.2) := by
    rw [hgx]; exact hTd.mdifferentiableAt
  rw [hev.mfderiv_eq, mfderiv_comp x.2 hTg
    ((hE.contMDiffAt_slice hxs).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  show fderiv ℝ T (g x.2) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) g x.2 ζ) = _
  rw [hgx]

end Deformation

end FloerAnalysis.Beltrami
