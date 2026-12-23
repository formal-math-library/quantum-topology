import Canon.CobordismLow.DimensionTwo.Proofs.Framed.ChartJets
import Canon.CobordismLow.DimensionTwo.Proofs.Framed.Normal
import Canon.CobordismLow.DimensionTwo.Proofs.Slices.Critical
import Canon.CobordismLow.Structured.Proofs.Generic.MoveFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.MovedFraming

/-!
# Critical data from a smooth extension of the frame

At a critical point of the last time at which the frame extends smoothly along fibres the data of
a frame chart are derivatives along the extension: the Hessian is the derivative of the time
component of one vector along another, and in the kernel the cubic term of the second vector is
its third orbit derivative.

## Main results

* `CobordismLow.DimensionTwo.Framed.IsFrameExtension.exists_chartFields`: a frame chart reads the
  extension.
* `CobordismLow.DimensionTwo.Framed.IsFrameExtension.criticalData_eq`: the data of a frame chart.
* `CobordismLow.DimensionTwo.Framed.IsFrameExtension.hessVV_eq`, `hessXV_eq`, `hessXX_eq`.
* `CobordismLow.DimensionTwo.Framed.IsFrameExtension.cubic_eq_orbitThird`.
-/

open Set Filter Canon.Bordism
open CobordismLow.Generic (IsChartBound)
open CobordismLow.Opens (value)
open scoped ContDiff Topology

noncomputable section

namespace CobordismLow.DimensionTwo.Framed

section Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : E → ℝ} {φ ψ : E → E}

/-- The derivative of the differential of a function on a moving vector. -/
theorem fderiv_fderiv_apply {ξ : E} (hT : ContDiffAt ℝ 2 T ξ) (hφ : ContDiffAt ℝ 1 φ ξ) (w : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ T y (φ y)) ξ w =
      fderiv ℝ (fderiv ℝ T) ξ w (φ ξ) + fderiv ℝ T ξ (fderiv ℝ φ ξ w) := by
  have h := (((hT.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt.clm_apply
    (hφ.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  rw [h]
  simp [add_comm]

/-- At a critical point and on a vector of the kernel of the Hessian the second derivative along
a field of the time component of the field is the third derivative. -/
theorem fderiv_orbitSecond_of_kernel (hT : ContDiffAt ℝ 3 T 0) (hφ : ContDiffAt ℝ 2 φ 0)
    (h₀ : fderiv ℝ T 0 = 0) {v : E} (hv : φ 0 = v)
    (hker : ∀ w, fderiv ℝ (fderiv ℝ T) 0 v w = 0) :
    fderiv ℝ (fun ξ ↦ fderiv ℝ (fun y ↦ fderiv ℝ T y (φ y)) ξ (φ ξ)) 0 v =
      fderiv ℝ (fderiv ℝ (fderiv ℝ T)) 0 v v v := by
  subst hv
  have he : (fun ξ ↦ fderiv ℝ (fun y ↦ fderiv ℝ T y (φ y)) ξ (φ ξ)) =ᶠ[𝓝 0]
      fun ξ ↦ fderiv ℝ (fderiv ℝ T) ξ (φ ξ) (φ ξ) + fderiv ℝ T ξ (fderiv ℝ φ ξ (φ ξ)) := by
    filter_upwards [hT.eventually (by simp), hφ.eventually (by simp)] with ξ h₁ h₂
    exact fderiv_fderiv_apply (h₁.of_le (by norm_num)) (h₂.of_le (by norm_num)) _
  have hd := (hφ.differentiableAt (by simp)).hasFDerivAt
  have h₁ := ((((hT.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
    (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.clm_apply hd).clm_apply hd
  have h₂ := ((hT.fderiv_right (m := 2) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
    |>.clm_apply (((hφ.fderiv_right (m := 1) le_rfl).differentiableAt
      one_ne_zero).hasFDerivAt.clm_apply hd)
  rw [he.fderiv_eq, (h₁.fun_add h₂).fderiv]
  have hsymm := ((hT.of_le (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp)).eq
  simp [h₀, hker, hsymm (fderiv ℝ φ 0 (φ 0)) (φ 0)]

end Analysis

variable {N m : ℕ} {k : Fin 2 → ℕ} {b : SimplexCategory}
  {x : StructuredFamily (fieldStructure labelType) m k b}
  {W : Set (Coords N × Canon.TopologicalSimplex b.len)}
  {f : Coords N × Canon.TopologicalSimplex b.len → Fin 2 → Coords N}
  {q : Coords N × Canon.TopologicalSimplex b.len} {c : ℝ × ℝ → Ambient 2}

/-- An immersion of the plane into a member is, at each point, onto the tangent space of the
member. -/
theorem range_fderiv_eq_span_tangentConeAt (hN : IsChartBound x.family N)
    {p : Canon.TopologicalSimplex b.len} {γ : ℝ × ℝ → Coords N} {ξ : ℝ × ℝ}
    (hγ : DifferentiableAt ℝ γ ξ) (hmem : ∀ᶠ y in 𝓝 ξ, inclPoint N (γ y, p) ∈ x.family.total)
    (hinj : Function.Injective (fderiv ℝ γ ξ)) :
    LinearMap.range (fderiv ℝ γ ξ).toLinearMap =
      Submodule.span ℝ (tangentConeAt ℝ {v | (v, p) ∈ inclPoint N ⁻¹' x.family.total} (γ ξ)) := by
  obtain ⟨hdim, -⟩ :=
    finrank_verticalTangent_of_isFibrewiseSubmanifold hN.zero hN.total hmem.self_of_nhds
  rw [verticalTangent_inclPoint hN.zero, ← LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
    (Function.LeftInverse.injective projLinear_inclLinear) _)] at hdim
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨w, rfl⟩
    refine Submodule.subset_span ?_
    have hw : w ∈ tangentConeAt ℝ {y | inclPoint N (γ y, p) ∈ x.family.total} ξ := by
      rw [tangentConeAt_of_mem_nhds hmem]
      trivial
    exact tangentConeAt_mono (image_subset_iff.2 fun y hy ↦ hy)
      (hγ.hasFDerivAt.hasFDerivWithinAt.mapsTo_tangent_cone hw)
  · rw [LinearMap.finrank_range_of_inj hinj]
    refine Eq.trans ?_ hdim.symm
    simp

/-- A frame chart reads the extension of the frame: the chart in coordinates, and the fields on
the plane which it carries to the vectors of the extension. -/
theorem IsFrameExtension.exists_chartFields (hf : IsFrameExtension x W f)
    (hN : IsChartBound x.family N) (hq : q ∈ W) (hx : inclPoint N q ∈ x.family.total)
    (hc : IsFrameChart (fibre x.family.total (inclPoint N q).2) (inclPoint N q).1
      (value x ⟨_, hx⟩).1 c) :
    ∃ (γ : ℝ × ℝ → Coords N) (φ : Fin 2 → ℝ × ℝ → ℝ × ℝ),
      ContDiffAt ℝ ∞ γ 0 ∧ γ 0 = q.1 ∧
      (∀ w, fderiv ℝ γ 0 w = w.1 • f q 0 + w.2 • f q 1) ∧ (∀ i, ContDiffAt ℝ ∞ (φ i) 0) ∧
      φ 0 0 = (1, 0) ∧ φ 1 0 = (0, 1) ∧ (∀ ξ, (γ ξ).2 = (c ξ).2) ∧
      ∀ᶠ ξ in 𝓝 0, (γ ξ, q.2) ∈ W ∧ ∀ i, fderiv ℝ γ ξ (φ i ξ) = f (γ ξ, q.2) i := by
  have hW := hf.1
  have hfs := hf.2.1
  have hval := hf.2.2
  let γ : ℝ × ℝ → Coords N := fun ξ ↦ projLinear 2 N (c ξ)
  have hγ : ContDiffAt ℝ ∞ γ 0 :=
    (contDiffAt_pi.2 fun j : Fin N ↦ hc.contDiffAt_fst j).prodMk hc.contDiffAt_snd
  have hγ0 : γ 0 = q.1 := by
    simp only [γ, hc.apply_zero, inclPoint_eq, projLinear_inclLinear]
  have hfv : ∀ i, f q i = projLinear 2 N ((value x ⟨_, hx⟩).1 i) := fun i ↦ by
    rw [hval q hq hx i, projLinear_inclLinear]
  have hd : ∀ w, fderiv ℝ γ 0 w = w.1 • f q 0 + w.2 • f q 1 := fun w ↦ by
    have h := (hasFDerivAt_pi.2 fun j : Fin N ↦
      ((hc.contDiffAt_fst j).differentiableAt (by simp)).hasFDerivAt).prodMk
        (hc.contDiffAt_snd.differentiableAt (by simp)).hasFDerivAt
    refine (DFunLike.congr_fun h.fderiv w).trans ?_
    rw [hfv, hfv]
    exact Prod.ext (funext fun j ↦ hc.fderiv_fst j w) (hc.fderiv_snd w)
  have hind : LinearIndependent ℝ (f q) := linearIndependent_extension hf hq hx
  have hinj : Function.Injective (fderiv ℝ γ 0) := (injective_iff_map_eq_zero _).2 fun w hw ↦ by
    rw [hd] at hw
    obtain ⟨h₁, h₂⟩ := LinearIndependent.pair_iff.1 (show LinearIndependent ℝ ![f q 0, f q 1] by
      rwa [show ![f q 0, f q 1] = f q from funext fun i ↦ by fin_cases i <;> rfl]) w.1 w.2 hw
    exact Prod.ext h₁ h₂
  obtain ⟨P₀, hP₀⟩ := (fderiv ℝ γ 0).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 hinj)
  let P : Coords N →L[ℝ] ℝ × ℝ := P₀.toContinuousLinearMap
  let M : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ × ℝ := fun ξ ↦ P.comp (fderiv ℝ γ ξ)
  have hM0 : M 0 = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.ext fun w ↦ LinearMap.congr_fun hP₀ w
  have hMc : ContDiffAt ℝ ∞ M 0 := contDiffAt_const.clm_comp (hγ.fderiv_right le_rfl)
  let φ : Fin 2 → ℝ × ℝ → ℝ × ℝ := fun i ξ ↦ (M ξ).inverse (P (f (γ ξ, q.2) i))
  have hφ : ∀ i, ContDiffAt ℝ ∞ (φ i) 0 := fun i ↦ by
    have hinv : ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (M 0) := by
      rw [hM0]
      exact contDiffAt_map_inverse (ContinuousLinearEquiv.refl ℝ (ℝ × ℝ))
    have hfq : ContDiffAt ℝ ∞ (fun z ↦ f (z, q.2) i) (γ 0) := by
      rw [hγ0]
      exact contDiffAt_pi.1 (hfs.1 q hq) i
    exact (hinv.comp 0 hMc).clm_apply (P.contDiff.contDiffAt.comp 0 (hfq.comp 0 hγ))
  have hφ0 : ∀ i, φ i 0 = P (f q i) := fun i ↦ by
    simp [φ, hM0, hγ0]
  have hPd : ∀ w, P (w.1 • f q 0 + w.2 • f q 1) = w := fun w ↦ by
    rw [← hd]
    exact LinearMap.congr_fun hP₀ w
  refine ⟨γ, φ, hγ, hγ0, hd, hφ, ?_, ?_, fun _ ↦ rfl, ?_⟩
  · rw [hφ0]
    simpa using hPd (1, 0)
  · rw [hφ0]
    simpa using hPd (0, 1)
  -- near the centre the fields lie in the images of the differentials
  have hmemW : ∀ᶠ ξ in 𝓝 (0 : ℝ × ℝ), (γ ξ, q.2) ∈ W :=
    (hγ.continuousAt.prodMk continuousAt_const).eventually
      (hW.mem_nhds (show (γ 0, q.2) ∈ W by rwa [hγ0]))
  have hmemT : ∀ᶠ ξ in 𝓝 (0 : ℝ × ℝ), inclPoint N (γ ξ, q.2) ∈ x.family.total := by
    filter_upwards [hc.eventually_mem] with ξ hξ
    exact Eq.subst (motive := (· ∈ x.family.total))
      (inclPoint_projLinear (p := (c ξ, (inclPoint N q).2)) (hN.zero _ hξ)).symm hξ
  have hMev : ∀ᶠ ξ in 𝓝 (0 : ℝ × ℝ), (M ξ).IsInvertible := by
    have h := (ContinuousLinearEquiv.isOpen (𝕜 := ℝ) (E := ℝ × ℝ) (F := ℝ × ℝ)).mem_nhds
      ⟨ContinuousLinearEquiv.refl ℝ (ℝ × ℝ), hM0.symm⟩
    exact hMc.continuousAt.eventually h
  filter_upwards [hmemW, hmemT.eventually_nhds, hMev, (hγ.of_le (m := 1) (WithTop.coe_le_coe.2
    le_top)).eventually (by simp)] with ξ h₁ h₂ h₃ h₄
  refine ⟨h₁, fun i ↦ ?_⟩
  have hxξ : inclPoint N (γ ξ, q.2) ∈ x.family.total := h₂.self_of_nhds
  have hMinj : Function.Injective (fderiv ℝ γ ξ) := fun u v huv ↦ by
    obtain ⟨e, he⟩ := h₃
    refine e.injective ?_
    rw [← ContinuousLinearEquiv.coe_coe, he]
    exact congrArg P huv
  have hfmem : f (γ ξ, q.2) i ∈ LinearMap.range (fderiv ℝ γ ξ).toLinearMap := by
    rw [range_fderiv_eq_span_tangentConeAt hN (h₄.differentiableAt one_ne_zero) h₂ hMinj]
    exact extension_mem_tangent hN hf h₁ hxξ i
  obtain ⟨y, hy⟩ := hfmem
  have hy' : M ξ y = P (f (γ ξ, q.2) i) := congrArg P hy
  show fderiv ℝ γ ξ ((M ξ).inverse (P (f (γ ξ, q.2) i))) = _
  rw [← hy', h₃.inverse_apply_self y]
  exact hy

/-- The time component of a vector of the extension, read in a frame chart. -/
theorem timeComponent_eq {γ : ℝ × ℝ → Coords N} {φ : ℝ × ℝ → ℝ × ℝ} {ξ : ℝ × ℝ}
    (hγ : DifferentiableAt ℝ γ ξ) (hT : ∀ y, (γ y).2 = (c y).2) {i : Fin 2}
    (h : fderiv ℝ γ ξ (φ ξ) = f (γ ξ, q.2) i) :
    fderiv ℝ (fun y ↦ (c y).2 1) ξ (φ ξ) = (f (γ ξ, q.2) i).2 1 := by
  let p := lastTimeLinear N
  rw [show (fun y ↦ (c y).2 1) = fun y ↦ p (γ y) from funext fun y ↦ congrFun (hT y).symm 1,
    (show HasFDerivAt (fun y ↦ p (γ y)) (p.comp (fderiv ℝ γ ξ)) ξ from
      p.hasFDerivAt.comp ξ hγ.hasFDerivAt).fderiv, ← h]
  rfl

/-- The critical data in terms of the extension: the Hessian, and the cubic term on the second
vector when it lies in the kernel. -/
theorem IsFrameExtension.criticalData_eq (hf : IsFrameExtension x W f)
    (hN : IsChartBound x.family N) (hq : q ∈ W) (hx : inclPoint N q ∈ x.family.total)
    (hcrit : ∀ i, ((value x ⟨_, hx⟩).1 i).2 1 = 0)
    (hc : IsFrameChart (fibre x.family.total (inclPoint N q).2) (inclPoint N q).1
      (value x ⟨_, hx⟩).1 c) (a : ℝ × ℝ) :
    (∀ i j : Fin 2, (criticalData c a).hessian (![((1 : ℝ), (0 : ℝ)), (0, 1)] i)
        (![((1 : ℝ), (0 : ℝ)), (0, 1)] j) = fderiv ℝ (fun z ↦ (f (z, q.2) j).2 1) q.1 (f q i)) ∧
      ((criticalData c a).hessVV = 0 → (criticalData c a).hessXV = 0 →
        (criticalData c a).cubic (0, 1) = orbitThird f q) := by
  obtain ⟨γ, φ, hγ, hγ0, hd, hφ, hφ0, hφ1, hT, hev⟩ := hf.exists_chartFields hN hq hx hc
  let e : Fin 2 → ℝ × ℝ := ![((1 : ℝ), (0 : ℝ)), (0, 1)]
  have hφe : ∀ i, φ i 0 = e i := Fin.forall_fin_two.2 ⟨hφ0, hφ1⟩
  have hde : ∀ i, fderiv ℝ γ 0 (e i) = f q i := Fin.forall_fin_two.2
    ⟨by simp [hd, e], by simp [hd, e]⟩
  have hT₃ := contDiffAt_lastTime hc.contDiffAt_snd
  have hle : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have h₀ : fderiv ℝ (fun y ↦ (c y).2 1) 0 = 0 := (Slices.fderiv_lastTime_eq_zero_iff hc).2 hcrit
  let F : Fin 2 → Coords N → ℝ := fun i z ↦ (f (z, q.2) i).2 1
  have hcomp : ∀ᶠ ξ in 𝓝 (0 : ℝ × ℝ), ∀ i,
      fderiv ℝ (fun y ↦ (c y).2 1) ξ (φ i ξ) = F i (γ ξ) ∧
      fderiv ℝ γ ξ (φ i ξ) = f (γ ξ, q.2) i := by
    filter_upwards [hev, (hγ.of_le hle).eventually (by simp)] with ξ h₁ h₂ i
    exact ⟨timeComponent_eq (h₂.differentiableAt (by simp)) hT (h₁.2 i), h₁.2 i⟩
  have hFd : ∀ᶠ ξ in 𝓝 (0 : ℝ × ℝ), ∀ i, DifferentiableAt ℝ (F i) (γ ξ) := by
    filter_upwards [hev] with ξ h₁ i
    exact (contDiffAt_pi.1 (contDiffAt_pi.1 (hf.2.1.1 _ h₁.1) i).snd 1).differentiableAt (by simp)
  have hchain : ∀ i, fderiv ℝ (fun y ↦ fderiv ℝ (fun η ↦ (c η).2 1) y (φ i y)) =ᶠ[𝓝 0]
      fun ξ ↦ (fderiv ℝ (F i) (γ ξ)).comp (fderiv ℝ γ ξ) := fun i ↦ by
    filter_upwards [hcomp.eventually_nhds, hFd, (hγ.of_le hle).eventually (by simp)] with ξ h₁ h₂ h₃
    rw [Filter.EventuallyEq.fderiv_eq
      (show (fun y ↦ fderiv ℝ (fun η ↦ (c η).2 1) y (φ i y)) =ᶠ[𝓝 ξ] fun y ↦ F i (γ y) from
        h₁.mono fun y hy ↦ (hy i).1)]
    exact fderiv_comp ξ (h₂ i) (h₃.differentiableAt (by simp))
  have hhess : ∀ i j : Fin 2, fderiv ℝ (fderiv ℝ fun η ↦ (c η).2 1) 0 (e i) (e j) =
      fderiv ℝ (F j) q.1 (f q i) := fun i j ↦ by
    have h := fderiv_fderiv_apply (hT₃.of_le (by norm_num)) ((hφ j).of_le (by simp)) (e i)
    rw [(hchain j).eq_of_nhds, h₀, hφe] at h
    simpa [hγ0, hde] using h.symm
  refine ⟨fun i j ↦ ?_, fun hvv hxv ↦ ?_⟩
  · rw [criticalData_eq_ofJet hc.contDiffAt_snd]
    exact hhess i j
  · rw [criticalData_eq_ofJet hc.contDiffAt_snd] at hvv hxv ⊢
    change _ = fderiv ℝ (fun z ↦ orbitSecond f (z, q.2)) q.1 (f q 1)
    have hker : ∀ w, fderiv ℝ (fderiv ℝ fun η ↦ (c η).2 1) 0 (0, 1) w = 0 := fun w ↦ by
      rw [show w = w.1 • ((1 : ℝ), (0 : ℝ)) + w.2 • ((0 : ℝ), (1 : ℝ)) by ext <;> simp, map_add,
        map_smul, map_smul,
        ((hT₃.of_le (m := 2) (by norm_num)).isSymmSndFDerivAt (by simp)).eq (0, 1) (1, 0),
        show fderiv ℝ (fderiv ℝ fun η ↦ (c η).2 1) 0 (0, 1) (0, 1) = 0 from hvv,
        show fderiv ℝ (fderiv ℝ fun η ↦ (c η).2 1) 0 (1, 0) (0, 1) = 0 from hxv]
      simp
    refine (fderiv_orbitSecond_of_kernel hT₃ ((hφ 1).of_le hle) h₀ hφ1 hker).symm.trans ?_
    have he : (fun ξ ↦ fderiv ℝ (fun y ↦ fderiv ℝ (fun η ↦ (c η).2 1) y (φ 1 y)) ξ (φ 1 ξ))
        =ᶠ[𝓝 0] (fun z ↦ orbitSecond f (z, q.2)) ∘ γ := by
      filter_upwards [hchain 1, hcomp] with ξ h₁ h₂
      rw [h₁, ContinuousLinearMap.comp_apply, (h₂ 1).2]
      rfl
    have hO : DifferentiableAt ℝ (fun z ↦ orbitSecond f (z, q.2)) q.1 := by
      have hF : ContDiffAt ℝ ∞ (F 1) q.1 :=
        contDiffAt_pi.1 (contDiffAt_pi.1 (hf.2.1.1 _ hq) 1).snd 1
      exact ((hF.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).clm_apply
        ((contDiffAt_pi.1 (hf.2.1.1 _ hq) 1).of_le (by simp))).differentiableAt one_ne_zero
    rw [he.fderiv_eq, fderiv_comp 0 (by rwa [hγ0]) (hγ.differentiableAt (by simp)), hγ0,
      ContinuousLinearMap.comp_apply, show fderiv ℝ γ 0 (0, 1) = f q 1 from hde 1]

variable (hf : IsFrameExtension x W f) (hN : IsChartBound x.family N) (hq : q ∈ W)
  (hx : inclPoint N q ∈ x.family.total) (hcrit : ∀ i, ((value x ⟨_, hx⟩).1 i).2 1 = 0)
  (hc : IsFrameChart (fibre x.family.total (inclPoint N q).2) (inclPoint N q).1
    (value x ⟨_, hx⟩).1 c) (a : ℝ × ℝ)

include hf hN hq hx hcrit hc

/-- The Hessian on the second vector is the second orbit derivative. -/
theorem IsFrameExtension.hessVV_eq : (criticalData c a).hessVV = orbitSecond f q :=
  (hf.criticalData_eq hN hq hx hcrit hc a).1 1 1

/-- The mixed Hessian is the derivative of either time component along the other vector. -/
theorem IsFrameExtension.hessXV_eq :
    (criticalData c a).hessXV = fderiv ℝ (fun z ↦ (f (z, q.2) 1).2 1) q.1 (f q 0) ∧
      (criticalData c a).hessXV = fderiv ℝ (fun z ↦ (f (z, q.2) 0).2 1) q.1 (f q 1) := by
  refine ⟨(hf.criticalData_eq hN hq hx hcrit hc a).1 0 1, Eq.trans ?_
    ((hf.criticalData_eq hN hq hx hcrit hc a).1 1 0)⟩
  rw [CriticalData.hessXV, criticalData_eq_ofJet hc.contDiffAt_snd]
  exact ((contDiffAt_lastTime hc.contDiffAt_snd).of_le (m := 2) (by norm_num)).isSymmSndFDerivAt
    (by simp) _ _

/-- The Hessian on the first vector. -/
theorem IsFrameExtension.hessXX_eq :
    (criticalData c a).hessXX = fderiv ℝ (fun z ↦ (f (z, q.2) 0).2 1) q.1 (f q 0) :=
  (hf.criticalData_eq hN hq hx hcrit hc a).1 0 0

/-- When the second vector lies in the kernel the cubic term on it is the third orbit
derivative. -/
theorem IsFrameExtension.cubic_eq_orbitThird (hvv : (criticalData c a).hessVV = 0)
    (hxv : (criticalData c a).hessXV = 0) :
    (criticalData c a).cubic (0, 1) = orbitThird f q :=
  (hf.criticalData_eq hN hq hx hcrit hc a).2 hvv hxv

end CobordismLow.DimensionTwo.Framed
