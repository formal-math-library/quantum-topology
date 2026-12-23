/-
Smooth maps and transverse velocities between the two kinds of charts of a frame.
-/
import Canon.Bridge.Proofs.Sutured.Nice.PairSystem
import Canon.Lemmas.FloerAnalysis.MOV.Transport

/-!
# Between the complex charts and those in the plane

Smoothness for the charts in the plane is smoothness for the complex ones, and two curves that lie
on the two axes of a smooth chart in the plane have independent velocities where they meet.

## Main results

* `Sutured.Nice.Frame.contMDiff_dom_complex`, `Sutured.Nice.Frame.contMDiff_cod_complex`.
* `Sutured.Nice.velocity_independent_of_axes`.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff ComplexConjugate

namespace Sutured.Nice

variable {M : Type*} (F : Frame M)

namespace Frame

/-- The identity is smooth from the plane charts to the complex ones. -/
theorem contMDiff_id_plane_complex :
    ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (id : F.Closed → F.Closed) := by
  intro x
  refine contMDiffAt_iff.2 ⟨continuousAt_id, ?_⟩
  simp only [mfld_simps]
  refine (toPlane.symm.contDiff.contDiffWithinAt
    (x := toPlane (chartAt ℂ x x))).congr_of_eventuallyEq ?_ ?_
  · rw [nhdsWithin_univ]
    filter_upwards [(toPlane.symm.continuous.tendsto' _ _ (toPlane.symm_apply_apply _)).eventually
      ((chartAt ℂ x).open_target.mem_nhds ((chartAt ℂ x).map_source (mem_chart_source ℂ x)))]
      with v hv using (chartAt ℂ x).right_inv hv
  · show chartAt ℂ x ((chartAt ℂ x).symm (toPlane.symm (toPlane (chartAt ℂ x x)))) = _
    rw [toPlane.symm_apply_apply, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)]

/-- The identity is smooth from the complex charts to those in the plane. -/
theorem contMDiff_id_complex_plane :
    ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ (id : F.Closed → F.Closed) :=
  fun x => by
    refine contMDiffAt_iff.2 ⟨continuousAt_id, ?_⟩
    simp only [mfld_simps]
    refine (toPlane.contDiff.contDiffWithinAt
      (x := chartAt ℂ x x)).congr_of_eventuallyEq ?_ ?_
    · rw [nhdsWithin_univ]
      filter_upwards [(chartAt ℂ x).open_target.mem_nhds
        ((chartAt ℂ x).map_source (mem_chart_source ℂ x))] with v hv
      show toPlane (chartAt ℂ x ((chartAt ℂ x).symm v)) = toPlane v
      rw [(chartAt ℂ x).right_inv hv]
    · show toPlane (chartAt ℂ x ((chartAt ℂ x).symm (chartAt ℂ x x))) = _
      rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H}

/-- A map smooth into the plane charts is smooth into the complex ones. -/
theorem contMDiff_cod_complex {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
    {f : N → F.Closed} (hf : ContMDiff J (𝓡 2) ∞ f) : ContMDiff J 𝓘(ℝ, ℂ) ∞ f :=
  F.contMDiff_id_plane_complex.comp hf

/-- A family smooth in the plane charts is smooth in the complex ones. -/
theorem contMDiff_dom_complex {f : ℝ × F.Closed → F.Closed}
    (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞ f) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞ f :=
  (F.contMDiff_cod_complex hf).comp
    (contMDiff_id.prodMap F.contMDiff_id_complex_plane : ContMDiff
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ (Prod.map id id))

/-- A diffeomorphism of the plane charts, in the complex charts. -/
def toComplexDiffeomorph (Φ : F.Closed ≃ₘ⟮𝓡 2, 𝓡 2⟯ F.Closed) :
    F.Closed ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ F.Closed where
  toEquiv := Φ.toEquiv
  contMDiff_toFun := F.contMDiff_cod_complex (Φ.contMDiff.comp F.contMDiff_id_complex_plane)
  contMDiff_invFun :=
    F.contMDiff_cod_complex (Φ.symm.contMDiff.comp F.contMDiff_id_complex_plane)

@[simp]
theorem toComplexDiffeomorph_apply (Φ : F.Closed ≃ₘ⟮𝓡 2, 𝓡 2⟯ F.Closed) (z : F.Closed) :
    F.toComplexDiffeomorph Φ z = Φ z := rfl

end Frame

variable {F}

open HeegaardFloer in
/-- Curves that lie on the two axes of a smooth chart in the plane near a common point have
independent velocities there. -/
theorem velocity_independent_of_axes {a b : Circle → F.Closed}
    (ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => a (Circle.exp θ))
    (hb : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => b (Circle.exp θ))
    {θ φ : ℝ} (hab : a (Circle.exp θ) = b (Circle.exp φ))
    (hva : velocity a (Circle.exp θ) ≠ 0) (hvb : velocity b (Circle.exp φ) ≠ 0)
    {d : OpenPartialHomeomorph F.Closed (EuclideanSpace ℝ (Fin 2))}
    (hd : d ∈ IsManifold.maximalAtlas (𝓡 2) ∞ F.Closed) (hmem : a (Circle.exp θ) ∈ d.source)
    (hda : ∀ᶠ u in 𝓝 θ, d (a (Circle.exp u)) 1 = 0)
    (hdb : ∀ᶠ u in 𝓝 φ, d (b (Circle.exp u)) 0 = 0) :
    (conj (velocity a (Circle.exp θ)) * velocity b (Circle.exp φ)).im ≠ 0 := by
  set x := a (Circle.exp θ) with hx
  set κ := chartAt ℂ x
  set V := velocity a (Circle.exp θ)
  set W := velocity b (Circle.exp φ)
  have hA : HasDerivAt (fun u => κ (a (Circle.exp u))) V θ :=
    CurveFamily.hasDerivAt_velocity ha θ
  have hB : HasDerivAt (fun u => κ (b (Circle.exp u))) W φ := by
    rw [show κ = chartAt ℂ (b (Circle.exp φ)) by rw [← hab]]
    exact CurveFamily.hasDerivAt_velocity hb φ
  -- the chart read in the complex one, and back
  set T : ℂ → EuclideanSpace ℝ (Fin 2) := fun w => d (κ.symm w)
  set T' : EuclideanSpace ℝ (Fin 2) → ℂ := fun v => κ (d.symm v)
  have hxs : x ∈ κ.source := mem_chart_source ℂ x
  have hT : DifferentiableAt ℝ T (κ x) := by
    obtain ⟨-, h⟩ := contMDiffAt_iff.1 ((contMDiffAt_of_mem_maximalAtlas hd hmem).comp x
      (F.contMDiff_id_complex_plane x))
    simp only [mfld_simps, contDiffWithinAt_univ] at h
    exact h.differentiableAt (by simp)
  have hT' : DifferentiableAt ℝ T' (d x) := by
    obtain ⟨-, h⟩ := contMDiffAt_iff.1 (ContMDiffAt.comp (d x)
      (F.contMDiff_id_plane_complex (d.symm (d x)))
      (contMDiffAt_symm_of_mem_maximalAtlas hd (d.map_source hmem)))
    simp only [mfld_simps, contDiffWithinAt_univ] at h
    rw [d.left_inv hmem] at h
    exact h.differentiableAt (by simp)
  have hid : T' ∘ T =ᶠ[𝓝 (κ x)] id := by
    filter_upwards [κ.open_target.mem_nhds (κ.map_source hxs), ((κ.continuousAt_symm
      (κ.map_source hxs)).preimage_mem_nhds (d.open_source.mem_nhds
        ((κ.left_inv hxs).symm ▸ hmem)))] with w hw hw'
    show κ (d.symm (d (κ.symm w))) = w
    rw [d.left_inv hw', κ.right_inv hw]
  have hTx : T (κ x) = d x := congrArg d (κ.left_inv hxs)
  have hinj : ∀ v, fderiv ℝ T (κ x) v = 0 → v = 0 := fun v hv => by
    have h := (hTx.symm ▸ hT'.hasFDerivAt : HasFDerivAt T' _ (T (κ x))).comp (κ x) hT.hasFDerivAt
    have h' := h.unique ((hasFDerivAt_id (κ x)).congr_of_eventuallyEq hid)
    simpa [hv] using (DFunLike.congr_fun h' v).symm
  have hkey : ∀ {c : Circle → F.Closed} {u₀ : ℝ} {U : ℂ} {l : Fin 2},
      c (Circle.exp u₀) = x → Continuous (fun u : ℝ => c (Circle.exp u)) →
      HasDerivAt (fun u => κ (c (Circle.exp u))) U u₀ →
      (∀ᶠ u in 𝓝 u₀, d (c (Circle.exp u)) l = 0) → fderiv ℝ T (κ x) U l = 0 := by
    intro c u₀ U l hc hcont hU hax
    have hcomp := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (T (κ x)) l).comp_hasDerivAt_of_eq u₀
      ((hT.hasFDerivAt).comp_hasDerivAt_of_eq u₀ hU (congrArg κ hc.symm))
      (congrArg T (congrArg κ hc.symm))
    refine hcomp.unique ((hasDerivAt_const u₀ (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [hax, hcont.continuousAt.preimage_mem_nhds
      (κ.open_source.mem_nhds (hc ▸ hxs))] with u hu hu'
    show d (κ.symm (κ (c (Circle.exp u)))) l = 0
    rw [κ.left_inv hu', hu]
  have hV1 := hkey rfl ha.continuous hA hda
  have hW0 := hkey hab.symm hb.continuous hB hdb
  intro him
  have hW : W = ((conj V * W).re / Complex.normSq V) • V := by
    have hn : (Complex.normSq V : ℂ) ≠ 0 := by simpa using hva
    rw [Complex.real_smul, Complex.ofReal_div, div_mul_eq_mul_div, eq_div_iff hn,
      show ((conj V * W).re : ℂ) = conj V * W from Complex.ext rfl (by simp [him]),
      Complex.normSq_eq_conj_mul_self]
    ring
  set r := (conj V * W).re / Complex.normSq V
  have h1 : fderiv ℝ T (κ x) W 1 = 0 := by
    rw [hW, map_smul, PiLp.smul_apply, hV1, smul_zero]
  refine hvb (hinj W ?_)
  ext l; fin_cases l
  exacts [hW0, h1]

open HeegaardFloer in
/-- A diffeomorphism keeps velocities from vanishing. -/
theorem velocity_comp_ne_zero {c : Circle → F.Closed}
    (hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => c (Circle.exp θ)) {s : Circle}
    (hv : velocity c s ≠ 0) (Φ : F.Closed ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ F.Closed) :
    velocity (Φ ∘ c) s ≠ 0 := by
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun u => c (Circle.exp θ * Circle.exp u)) 0 := by
    have h : (fun u : ℝ => c (Circle.exp θ * Circle.exp u)) = fun u => c (Circle.exp (θ + u)) :=
      funext fun u => by rw [Circle.exp_add]
    rw [h]
    exact (hc.comp ((contDiff_const (c := θ)).add contDiff_id).contMDiff).mdifferentiableAt
      one_ne_zero
  have hΦ := Φ.contMDiff.mdifferentiableAt (n := ∞) (by simp)
    (x := c (Circle.exp θ * Circle.exp 0))
  have hcomp := mfderiv_comp (0 : ℝ) hΦ hd
  rw [FloerAnalysis.MOV.velocity_eq_mfderiv hd] at hv
  rw [FloerAnalysis.MOV.velocity_eq_mfderiv (c := Φ ∘ c) (hΦ.comp 0 hd)]
  intro h
  refine hv ((FloerAnalysis.MOV.injective_mfderiv Φ _) (Eq.trans ?_ (map_zero _).symm))
  exact (DFunLike.congr_fun hcomp (1 : ℝ)).symm.trans h

end Sutured.Nice
