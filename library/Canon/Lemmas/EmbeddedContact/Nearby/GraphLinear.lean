/-
The linear part of the equation of the complex surfaces near a holomorphic curve.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphSmooth
import Canon.Lemmas.EmbeddedContact.Nearby.NormalStructure
import Canon.Lemmas.FloerApplications.Taubes.Frames.Leibniz

/-!
# The linear part of the equation of complex surfaces

The holomorphic curves near an immersed holomorphic curve are the solutions of the equation
`df(Y) + i df(iY) = R (z, f, df)`.  The derivative of `R` at zero is that of the normal operator.

## Main results

* `EmbeddedContact.IsNormalBox.linearisedEquation_graph`: the linearised equation of a graph over
  the curve.
* `EmbeddedContact.hasFDerivAt_graphTerm`: **the linear part** of the equation.
-/

universe u

open Complex EmbeddedContact.Ends FarFloer.Taubes Filter Manifold Manifold3 Metric Set
open GaugeAnalysis (curveDeriv_mul_I normalPart_complexStructure)
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J J' : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v u : Parametrisation M} {e : v.Domain → ℝ × Space}
  {E : TangentBundle (𝓡 3) M → M} {Y : v.Domain → ℂ} {z : v.Domain} {r : ℝ} {x₀ : M}
  {κ : ℂ → v.Domain} {Ω : Set ℂ} {ζ w : ℂ}
  {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}

theorem IsNormalBox.differentiableAt_normalStructure (hα : IsContactForm o α)
    (hJ' : IsCompatibleStructure α J') (h : IsNormalBox α J E v e Y r x₀ κ Ω) (hζ : ζ ∈ Ω)
    (hw : ‖w‖ < r) :
    DifferentiableAt ℝ (normalStructure α J (complexStructure α J') E v e Y (κ ζ)) w :=
  ((((h.contDiffOn_normalStructure ((isStableStructure_of_isContactForm hα
    hJ').contDiffOn_chartStructure x₀)).contDiffAt (h.isOpen.mem_nhds
      (show ((ζ, w) : ℂ × ℂ) ∈ Ω ×ˢ ball 0 r from ⟨hζ, mem_ball_zero_iff.2 hw⟩))).differentiableAt
        (by simp)).hasFDerivAt.comp (f := fun w => (ζ, w)) w
          (hasFDerivAt_prodMk_right ζ w)).differentiableAt

/-- Sections that are differentiable in coordinates are differentiable along the curve. -/
theorem isDifferentiableAlong_of_eventually {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {a : V → ℝ} {Ψ : V → M} {η : v.Domain → ℝ × Space} {w ξ : v.Domain → V} {dw dξ : ℂ →L[ℝ] V}
    (ha : ContDiffAt ℝ ∞ a (w z)) (hΨ : ContMDiffAt 𝓘(ℝ, V) (𝓡 3) ∞ Ψ (w z))
    (hv : ∀ᶠ y in 𝓝 z, v.map y = (a (w y), Ψ (w y)))
    (hη : ∀ᶠ y in 𝓝 z, η y = (fderiv ℝ a (w y) (ξ y), modelDeriv Ψ (w y) (ξ y)))
    (hw : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) w z dw) (hξ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, V) ξ z dξ) :
    IsDifferentiableAlong v η z := by
  obtain ⟨hΘ, hD⟩ := eventually_fderiv_extChartAt_eq ha hΨ
  set Θ : V → ℝ × Space := fun q => (a q, extChartAt (𝓡 3) (Ψ (w z)) (Ψ q))
  have hd : HasFDerivAt (fderiv ℝ Θ) (fderiv ℝ (fderiv ℝ Θ) (w z)) (w z) :=
    ((hΘ.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have hs := (HasFDerivAt.clm_apply (c := fun p : V × V => fderiv ℝ Θ p.1)
    (hd.comp (w z, ξ z) (hasFDerivAt_fst (p := (w z, ξ z))))
    (hasFDerivAt_snd (p := (w z, ξ z)))).hasMFDerivAt.comp z (f := fun y => (w y, ξ y))
      ⟨hw.1.prodMk hξ.1, hw.2.prodMk hξ.2⟩
  refine (hs.congr_of_eventuallyEq ?_).mdifferentiableAt
  filter_upwards [hη, hv, hw.1.eventually hD] with y h1 h2 h3
  have h4 : (v.map z).2 = Ψ (w z) := congrArg Prod.snd hv.self_of_nhds
  simp only [sectionInChart, h1, h2, h4]
  exact (h3.2 (ξ y)).symm

/-- **The linearised equation along a graph** of a section that is normal to the curve below. -/
theorem IsNormalBox.linearisedEquation_graph (hα : IsContactForm o α)
    (hJ' : IsCompatibleStructure α J')
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior)
    (h : IsNormalBox α J E v e Y r x₀ κ Ω) (hζ : ζ ∈ Ω)
    {y : u.Domain} (hy : u.IsHolomorphicAt α J' y) {ψ : u.Domain → v.Domain} (hψy : ψ y = κ ζ)
    {f k : v.Domain → ℂ} (hfr : ‖f (κ ζ)‖ < r) {df dk dψ : ℂ →L[ℝ] ℂ}
    (hψ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ y dψ) (hf : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (κ ζ) df)
    (hk : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k (κ ζ) dk)
    (hu : ∀ᶠ y in 𝓝 y, u.map y = (constantMove α J E v e (f (ψ y))).map (ψ y))
    {η : u.Domain → ℝ × Space}
    (hη : ∀ᶠ y in 𝓝 y, η y = normalDeriv α J E v e Y (ψ y) (f (ψ y)) (0, k (ψ y))) (c : ℂ) {a b : ℂ}
    (ha : dψ c = Y (κ ζ) * a) (hb : dψ (I * c) = Y (κ ζ) * b) :
    let N := normalStructure α J (complexStructure α J') E v e Y (κ ζ)
    IsDifferentiableAlong u η y ∧
      linearisedEquation α J' u η y c = normalDeriv α J E v e Y (κ ζ) (f (κ ζ))
        ((0, dk (Y (κ ζ) * a)) + N (f (κ ζ)) (0, dk (Y (κ ζ) * b)) +
          fderiv ℝ N (f (κ ζ)) (k (κ ζ)) (b, df (Y (κ ζ) * b))) ∧
      (a, df (Y (κ ζ) * a)) + N (f (κ ζ)) (b, df (Y (κ ζ) * b)) = 0 := by
  intro N₀
  obtain ⟨β, hκ, -⟩ := h.exists_isCoordinate
  obtain ⟨Φ, hΦ, hΦs, hΦκ⟩ := hκ.exists_inverse hζ
  set X := complexStructure α J'
  have hX : ContDiffOn ℝ ∞ (chartStructure X x₀) (extChartAt (𝓡 3) x₀).target :=
    (isStableStructure_of_isContactForm hα hJ').contDiffOn_chartStructure x₀
  have hN := h.contDiffOn_normalStructure hX
  set N := fun q : ℂ × ℂ => normalStructure α J X E v e Y (κ q.1) q.2
  set B := Ω ×ˢ ball (0 : ℂ) r
  have hB : IsOpen B := h.isOpen
  have h0 : ((ζ, f (κ ζ)) : ℂ × ℂ) ∈ B := ⟨hζ, mem_ball_zero_iff.2 hfr⟩
  have hG (q : ℂ × ℂ) (hq : q ∈ B) :=
    h.contMDiffAt_constantMove hv hq.1 (mem_ball_zero_iff.1 hq.2)
  have hD (q : ℂ × ℂ) (hq : q ∈ B) (x : ℂ × ℂ) :=
    modelDeriv_constantMove hκ hq.1 ((hG q hq).mdifferentiableAt (by simp)) x
  -- the structure in the coordinates
  let S (β : ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ := (β • ContinuousLinearMap.id ℝ ℂ).prodMap (.id ℝ ℂ)
  let P (q : ℂ × ℂ) : ℂ × ℂ →L[ℝ] ℂ × ℂ := (S (conj (β q.1))⁻¹).comp ((N q).comp (S (conj (β q.1))))
  have hβ (q : ℂ × ℂ) (hq : q ∈ B) : conj (β q.1) ≠ 0 := (map_ne_zero conj).2 (hκ.ne_zero hq.1)
  have hSS (q : ℂ × ℂ) (hq : q ∈ B) (x : ℂ × ℂ) : S (conj (β q.1)) (S (conj (β q.1))⁻¹ x) = x :=
    Prod.ext (mul_inv_cancel_left₀ (hβ q hq) _) rfl
  have hSP (q : ℂ × ℂ) (hq : q ∈ B) (x : ℂ × ℂ) :
      S (conj (β q.1)) (P q x) = N q (S (conj (β q.1)) x) := hSS q hq _
  have hN₀ : DifferentiableAt ℝ N (ζ, f (κ ζ)) :=
    (hN.contDiffAt (hB.mem_nhds h0)).differentiableAt (by simp)
  have hP : DifferentiableAt ℝ P (ζ, f (κ ζ)) := by
    have h1 : DifferentiableAt ℝ (fun q : ℂ × ℂ => conj (β q.1)) (ζ, f (κ ζ)) :=
      conjCLE.differentiableAt.comp (ζ, f (κ ζ)) (((hκ.contDiffOn.contDiffAt
        (hκ.isOpen.mem_nhds hζ)).differentiableAt (by simp)).comp (ζ, f (κ ζ)) differentiableAt_fst)
    have h2 {β : ℂ × ℂ → ℂ} (hβ : DifferentiableAt ℝ β (ζ, f (κ ζ))) :
        DifferentiableAt ℝ (fun q => S (β q)) (ζ, f (κ ζ)) := by
      have h3 (β : ℂ) : S β = β • (ContinuousLinearMap.inl ℝ ℂ ℂ).comp (.fst ℝ ℂ ℂ) +
          (ContinuousLinearMap.inr ℝ ℂ ℂ).comp (.snd ℝ ℂ ℂ) := by ext <;> simp [S]
      simp only [h3]
      exact (hβ.smul_const _).add_const _
    exact (h2 (h1.inv (hβ _ h0))).clm_comp (hN₀.clm_comp (h2 h1))
  -- the graph in the coordinates
  set dΦ : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (κ ζ)
  have hΦ' : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Φ (κ ζ) dΦ :=
    (hΦs.mdifferentiableAt (by simp)).hasMFDerivAt
  have hdΦ (a : ℂ) : dΦ a * (conj (β ζ) * Y (κ ζ)) = a := by
    have h1 := ((hκ.contMDiffOn.contMDiffAt (hκ.isOpen.mem_nhds hζ)).mdifferentiableAt
      (by simp)).hasMFDerivAt
    rw [← hΦ] at h1
    have h2 := hasMFDerivAt_unique ((h1.comp (κ ζ) hΦ').congr_of_eventuallyEq
      (hΦκ.mono fun y hy => hy.symm)) (hasMFDerivAt_id (κ ζ))
    rw [hΦ] at h2
    exact (hκ.mfderiv_apply hζ (dΦ a)).symm.trans (DFunLike.congr_fun h2 a)
  let w (y : u.Domain) : ℂ × ℂ := (Φ (ψ y), f (ψ y))
  have hwy : w y = (ζ, f (κ ζ)) := by simp only [w, hψy, hΦ]
  have hw : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) w y ((dΦ.comp dψ).prod (df.comp dψ)) := by
    rw [← hψy] at hΦ' hf
    have h1 := hΦ'.comp y hψ
    have h2 := hf.comp y hψ
    exact ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
  have hξ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (fun y => ((0, k (ψ y)) : ℂ × ℂ)) y
      ((0 : ℂ →L[ℝ] ℂ).prod (dk.comp dψ)) := by
    rw [← hψy] at hk
    have h1 := hasMFDerivAt_const (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ)) (0 : ℂ) y
    have h2 := hk.comp y hψ
    exact ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩
  have hwB : ∀ᶠ y in 𝓝 y, w y ∈ B := hw.continuousAt.eventually_mem (hwy ▸ hB.mem_nhds h0)
  have hκw : ∀ᶠ y in 𝓝 y, κ (Φ (ψ y)) = ψ y := hψ.continuousAt.eventually (hψy ▸ hΦκ)
  have hGκ : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
      (fun q : ℂ × ℂ => (constantMove α J E v e q.2).map (κ q.1)) (w y) := by
    rw [hwy]
    exact ContMDiffAt.comp (g := fun q : v.Domain × ℂ => (constantMove α J E v e q.2).map q.1)
      (f := fun q : ℂ × ℂ => (κ q.1, q.2)) (ζ, f (κ ζ)) (hG _ h0)
        ((ContMDiffAt.comp (f := Prod.fst) (ζ, f (κ ζ)) (hκ.contMDiffOn.contMDiffAt
          (hκ.isOpen.mem_nhds hζ)) contDiff_fst.contMDiff.contMDiffAt).prodMk
            contDiff_snd.contMDiff.contMDiffAt)
  have ha' : ContDiffAt ℝ ∞ (fun q : ℂ × ℂ => ((constantMove α J E v e q.2).map (κ q.1)).1) (w y) :=
    (contMDiffAt_fst.comp _ hGκ).contDiffAt
  have hΨ' := contMDiffAt_snd.comp _ hGκ
  have hvy : ∀ᶠ y in 𝓝 y, u.map y = (((constantMove α J E v e (w y).2).map (κ (w y).1)).1,
      ((constantMove α J E v e (w y).2).map (κ (w y).1)).2) := by
    filter_upwards [hκw, hu] with y h1 h2
    rw [h2]
    simp only [w, h1]
  have hc : ∀ᶠ q in 𝓝 (w y), ∀ x, X ((constantMove α J E v e q.2).map (κ q.1)).2
      (fderiv ℝ (fun q : ℂ × ℂ => ((constantMove α J E v e q.2).map (κ q.1)).1) q x,
        modelDeriv (fun q : ℂ × ℂ => ((constantMove α J E v e q.2).map (κ q.1)).2) q x) =
      (fderiv ℝ (fun q : ℂ × ℂ => ((constantMove α J E v e q.2).map (κ q.1)).1) q (P q x),
        modelDeriv (fun q : ℂ × ℂ => ((constantMove α J E v e q.2).map (κ q.1)).2) q (P q x)) := by
    filter_upwards [hB.mem_nhds (hwy.symm ▸ h0)] with q hq x
    have h1 := hD q hq x
    have h2 := hD q hq (P q x)
    refine (congrArg (X _) h1).trans (Eq.trans ?_ h2.symm)
    refine Eq.trans ?_ (congrArg (normalDeriv α J E v e Y (κ q.1) q.2) (hSP q hq x)).symm
    exact ((h.isInvertible_normalDeriv hq.1 (mem_ball_zero_iff.1 hq.2)).self_apply_inverse _).symm
  -- the derivative of the graph
  set dw := (dΦ.comp dψ).prod (df.comp dψ)
  have hSw {c a : ℂ} (ha : dψ c = Y (κ ζ) * a) : S (conj (β ζ)) (dw c) = (a, df (Y (κ ζ) * a)) := by
    refine Prod.ext ?_ (congrArg df ha)
    have h1 : conj (β ζ) * dΦ (dψ c) * Y (κ ζ) = a * Y (κ ζ) := by
      linear_combination hdΦ (dψ c) + ha
    exact mul_right_cancel₀ (fun h => one_ne_zero ((hdΦ 1).symm.trans (by simp [h]))) h1
  have hcv (c : ℂ) : curveDeriv u y c =
      normalDeriv α J E v e Y (κ ζ) (f (κ ζ)) (S (conj (β ζ)) (dw c)) := by
    have h1 := ((ha'.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.comp y
      hw).congr_of_eventuallyEq (hvy.mono fun y hy => congrArg Prod.fst hy)
    have h2 := ((hΨ'.mdifferentiableAt (by simp)).hasMFDerivAt.comp y
      hw).congr_of_eventuallyEq (hvy.mono fun y hy => congrArg Prod.snd hy)
    rw [hwy] at h1 h2
    exact (Prod.ext (congrArg (fun L : ℂ →L[ℝ] ℝ => L c) h1.mfderiv)
      (congrArg (fun L : ℂ →L[ℝ] Space => L c) h2.mfderiv)).trans (hD _ h0 (dw c))
  have hi := h.isInvertible_normalDeriv hζ hfr
  have hol (c : ℂ) : S (conj (β ζ)) (dw c) + N (ζ, f (κ ζ)) (S (conj (β ζ)) (dw (I * c))) = 0 := by
    refine hi.injective ?_
    have h1 : normalDeriv α J E v e Y (κ ζ) (f (κ ζ))
        (N (ζ, f (κ ζ)) (S (conj (β ζ)) (dw (I * c)))) =
          X ((constantMove α J E v e (f (κ ζ))).map (κ ζ)).2 (curveDeriv u y (I * c)) := by
      rw [hcv]
      exact hi.self_apply_inverse _
    have h2 : (constantMove α J E v e (f (κ ζ))).map (κ ζ) = u.map y := by
      rw [hu.self_of_nhds, hψy]
    rw [map_add, h1, ← hcv, h2, ← curveDeriv_mul_I hα hJ' hy, ← map_add, map_zero,
      ← mul_assoc, I_mul_I]
    simp
  have hη' : ∀ᶠ y in 𝓝 y, η y =
      (fderiv ℝ (fun q : ℂ × ℂ => ((constantMove α J E v e q.2).map (κ q.1)).1) (w y) (0, k (ψ y)),
        modelDeriv (fun q : ℂ × ℂ => ((constantMove α J E v e q.2).map (κ q.1)).2) (w y)
          (0, k (ψ y))) := by
    filter_upwards [hη, hκw, hwB] with y h1 h2 h3
    refine h1.trans (Eq.trans ?_ (hD _ h3 _).symm)
    simp only [w, h2, mul_zero]
  have hol' (c : ℂ) : dw c + P (w y) (dw (I * c)) = 0 := by
    have h1 : S (conj (β ζ)) (dw c + P (w y) (dw (I * c))) = 0 := by
      rw [map_add, hwy]
      exact (congrArg (S (conj (β ζ)) (dw c) + ·) (hSP _ h0 _)).trans (hol c)
    have h2 := congrArg Prod.fst h1
    have h3 := congrArg Prod.snd h1
    exact Prod.ext ((mul_eq_zero.1 h2).resolve_left (hβ _ h0)) h3
  refine ⟨isDifferentiableAlong_of_eventually ha' hΨ' hvy hη' hw hξ, ?_, ?_⟩
  · have key := linearisedEquation_eq hα hJ' ha' hΨ' (hwy.symm ▸ hP) hc hvy hη' hw hξ hol' c
    rw [hwy] at key
    refine key.trans ((hD _ h0 _).trans (congrArg _ ?_))
    have hN₁ : HasFDerivAt N₀ ((fderiv ℝ N (ζ, f (κ ζ))).comp (.inr ℝ ℂ ℂ)) (f (κ ζ)) :=
      hN₀.hasFDerivAt.comp (f := fun w => (ζ, w)) (f (κ ζ)) (hasFDerivAt_prodMk_right ζ _)
    have h1 := hP.hasFDerivAt.comp (f := fun w => (ζ, w)) (f (κ ζ)) (hasFDerivAt_prodMk_right ζ _)
    have h2 := h1.unique ((hasFDerivAt_const (S (conj (β ζ))⁻¹) (f (κ ζ))).clm_comp
      (hN₁.clm_comp (hasFDerivAt_const (S (conj (β ζ))) (f (κ ζ)))))
    have h3 (x : ℂ × ℂ) : fderiv ℝ P (ζ, f (κ ζ)) (0, k (κ ζ)) x =
        S (conj (β ζ))⁻¹ (fderiv ℝ N₀ (f (κ ζ)) (k (κ ζ)) (S (conj (β ζ)) x)) := by
      have h4 := DFunLike.congr_fun (DFunLike.congr_fun h2 (k (κ ζ))) x
      rw [hN₁.fderiv]
      simpa using h4
    have h4 (c : ℂ) : S (conj (β ζ)) ((0 : ℂ →L[ℝ] ℂ).prod (dk.comp dψ) c) = (0, dk (dψ c)) :=
      Prod.ext (mul_zero _) rfl
    rw [hψy]
    have h5 (p q r : ℂ × ℂ) : S (conj (β ζ)) (p + q + r) =
        S (conj (β ζ)) p + S (conj (β ζ)) q + S (conj (β ζ)) r := by rw [map_add, map_add]
    refine (h5 _ _ _).trans ?_
    rw [h3, h4, hSw hb, ha]
    refine congrArg₂ (· + ·) (congrArg (_ + ·) ((hSP _ h0 _).trans ?_)) (hSS _ h0 _)
    exact congrArg (N (ζ, f (κ ζ))) ((h4 _).trans (by rw [hb]))
  · have h1 := hol c
    rwa [hSw ha, hSw hb] at h1

/-- The linearised equation along a constant multiple of the frame. -/
theorem IsNormalBox.linearisedEquation_eq (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hE : IsLocalAddition E) (hv : IsFramedCurve α J v σ l e Y T A)
    (h : IsNormalBox α J E v e Y r x₀ κ Ω) (hζ : ζ ∈ Ω) (hr : 0 < r) (c : ℂ) :
    linearisedEquation α J v (frameSection α J v e (fun _ => c) ()) (κ ζ) (Y (κ ζ)) =
      normalDeriv α J E v e Y (κ ζ) 0
        (fderiv ℝ (normalStructure α J (complexStructure α J) E v e Y (κ ζ)) 0 c (I, 0)) := by
  obtain ⟨-, -, -, -, hvs, hvJ, -⟩ := hv.isCurve
  obtain ⟨b, hκ, -⟩ := h.exists_isCoordinate
  refine (h.linearisedEquation_graph hα hJ hvs hζ (hvJ _ (hκ.mem_interior hζ)) (ψ := id) (f := 0)
    (k := fun _ => c) rfl (norm_zero.trans_lt hr) (hasMFDerivAt_id _) (hasMFDerivAt_const _ _)
      (hasMFDerivAt_const _ _) (.of_forall fun y => ?_) (.of_forall fun y => ?_) (Y (κ ζ)) (a := 1)
        (b := I) (mul_one _).symm (mul_comm _ _)).2.1.trans (congrArg _ ?_)
  · exact (congrFun (map_constantMove_zero hE) y).symm
  · refine Eq.trans ?_ (normalDeriv_zero hE 0 c).symm
    rw [mul_zero, map_zero, zero_add]
    rfl
  · have h1 (N : ℂ × ℂ →L[ℝ] ℂ × ℂ) (x : ℂ × ℂ) : 0 + N 0 + x = x := by simp
    exact h1 _ _

/-- The normal operator in terms of the structure on the normal discs. -/
theorem IsNormalBox.fderiv_normalStructure_apply (hα : IsContactForm o α)
    (hJ : IsCompatibleStructure α J) (hE : IsLocalAddition E)
    (hv : IsFramedCurve α J v σ l e Y T A) (h : IsNormalBox α J E v e Y r x₀ κ Ω) (hζ : ζ ∈ Ω)
    (hr : 0 < r) (c : ℂ) :
    (fderiv ℝ (normalStructure α J (complexStructure α J) E v e Y (κ ζ)) 0 c (I, 0)).2 =
      T (κ ζ) c := by
  obtain ⟨ψ, k, -, hframe⟩ := hv.exists_isLineFrame
  obtain ⟨-, hT2, -, -, hvs, hvJ, -⟩ := hv.isCurve
  obtain ⟨b, hκ, -⟩ := h.exists_isCoordinate
  have hz := hκ.mem_interior hζ
  set x := fderiv ℝ (normalStructure α J (complexStructure α J) E v e Y (κ ζ)) 0 c (I, 0)
  have h1 := h.linearisedEquation_eq hα hJ hE hv hζ hr c
  have h2 := congrFun (congrFun (hv.normalOperator_eq (fun _ => c) contMDiffOn_const) ()) (κ ζ)
  have h3 := DFunLike.congr_fun h2 (Y (κ ζ))
  have h4 : normalOperator α J (fun _ : Unit => v) 0 (frameSection α J v e fun _ => c) () (κ ζ)
      (Y (κ ζ)) = normalPart α J v (κ ζ) (linearisedEquation α J v
        (frameSection α J v e (fun _ => c) ()) (κ ζ) (Y (κ ζ))) := by
    have hz' : κ ζ ∉ v.punctures := hz
    simp [normalOperator, normalEquation, hz']
  have h5 : surfaceOperator v Y T (fun _ => c) (κ ζ) = T (κ ζ) c := by
    obtain ⟨D, hD, h5⟩ := surfaceOperator_of_mem (X := Y) (T := T) (f := fun _ => c) hz
    have h6 : D = 0 := hD.trans mfderiv_const
    rw [h5, h6]
    simp
  have h6 : frameForm α J v e Y (surfaceOperator v Y T fun _ => c) () (κ ζ) (Y (κ ζ)) =
      complexLine α J (v.map (κ ζ)).2 (e (κ ζ)) (T (κ ζ) c) := by
    rw [← h5]
    refine congrArg (complexLine α J (v.map (κ ζ)).2 (e (κ ζ))) ?_
    have h7 : (Y (κ ζ))⁻¹ * Y (κ ζ) = 1 := inv_mul_cancel₀ (hv.isSurfaceField.ne_zero _ hz)
    change _ * conj ((Y (κ ζ))⁻¹ * Y (κ ζ)) = _
    rw [h7, map_one, mul_one]
  have h7 : curveDeriv v (κ ζ) 1 ≠ 0 := fun h => one_ne_zero
    (hv.injective_curveDeriv _ hz (h.trans (map_zero _).symm))
  have h8 : normalPart α J v (κ ζ) (normalDeriv α J E v e Y (κ ζ) 0 x) =
      complexLine α J (v.map (κ ζ)).2 (e (κ ζ)) x.2 := by
    refine (congrArg _ (normalDeriv_zero hE x.1 x.2)).trans ?_
    rw [map_add, normalPart_curveDeriv hα hJ (hvJ _ hz) h7, zero_add,
      complexLine_apply, map_add, map_smul, map_smul,
      normalPart_complexStructure hα hJ (hvJ _ hz), hframe.apply_eq _ hz]
  rw [h4, h1, h6] at h3
  have h9 := congrArg (quotientMap α J (v.map (κ ζ)).2 (e (κ ζ))) (h8.symm.trans h3)
  rwa [quotientMap_complexLine hα hJ, quotientMap_complexLine hα hJ,
    quotientMap_self hα hJ _ (hframe.ne_zero _ hz), mul_one, mul_one] at h9

theorem hasFDerivAt_planeTerm {N : ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {N' : ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℂ × ℂ}
    (hN : HasFDerivAt N N' 0) (h0 : ∀ x, N 0 x = (I * x.1, I * x.2)) {T : ℂ →L[ℝ] ℂ}
    (hT : ∀ c, I * (N' c (1, 0)).2 = -T c) :
    HasFDerivAt (fun q : ℂ × ℂ × ℂ => planeTerm (N q.1) q.2)
      (-T.comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ))) 0 := by
  have h1 : HasFDerivAt (fun q : ℂ × ℂ × ℂ => N q.1) (N'.comp (.fst ℝ ℂ (ℂ × ℂ))) 0 :=
    HasFDerivAt.comp (f := Prod.fst) (0 : ℂ × ℂ × ℂ) hN hasFDerivAt_fst
  have h2 : HasFDerivAt (fun q : ℂ × ℂ × ℂ => q.2.1)
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ))) 0 :=
    ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ))).hasFDerivAt
  have h3 : HasFDerivAt (fun q : ℂ × ℂ × ℂ => q.2.2)
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ))) 0 :=
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ))).hasFDerivAt
  have h4 := h1.clm_apply ((hasFDerivAt_const (1 : ℂ) (0 : ℂ × ℂ × ℂ)).prodMk h2)
  have h5 := (ofRealCLM.comp reCLM).hasFDerivAt.comp 0 h4.fst
  have h6 := (ofRealCLM.comp imCLM).hasFDerivAt.comp 0 h4.fst
  refine ((h2.add (h3.const_mul I)).add (((h4.snd.sub (h5.mul h2)).sub
    (h6.mul h3)).const_mul I)).congr_fderiv (ContinuousLinearMap.ext fun q => ?_)
  have h7 : q.2.1 + I * q.2.2 + I * (I * q.2.1 + (N' q.1 (1, 0)).2 - q.2.2) = -T q.1 := by
    linear_combination hT q.1 + q.2.1 * I_mul_I
  simpa [h0] using h7

/-- **The linear part of the equation** is the normal operator. -/
theorem hasFDerivAt_graphTerm (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    (hE : IsLocalAddition E) (hv : IsFramedCurve α J v σ l e Y T A) {z : v.Domain}
    (hz : z ∈ v.interior) :
    graphTerm α J (complexStructure α J) E v e Y z 0 = 0 ∧
      HasFDerivAt (graphTerm α J (complexStructure α J) E v e Y z)
        (-(T z).comp (ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ))) 0 := by
  have hvJ := hv.isCurve.2.2.2.2.2.1 z hz
  obtain ⟨r, Ω, hr, h, hU⟩ := exists_isNormalBox_chart hα hJ hE hv hz
  obtain ⟨ζ, hζ, hζz⟩ := mem_of_mem_nhds hU
  have hT := h.fderiv_normalStructure_apply hα hJ hE hv hζ hr
  have hD (w : ℂ) (hw : ‖w‖ < r) := h.isInvertible_normalDeriv hζ hw
  have hN := h.differentiableAt_normalStructure hα hJ hζ (norm_zero.trans_lt hr)
  simp only [hζz] at hT hN hD
  set N := normalStructure α J (complexStructure α J) E v e Y z
  have h0 : ∀ x, N 0 x = (I * x.1, I * x.2) :=
    normalStructure_zero hα hJ hE hvJ (hD 0 (norm_zero.trans_lt hr))
  have h1 (c : ℂ) : I * (fderiv ℝ N 0 c (1, 0)).2 = -T z c := by
    -- the square of the structure is constant
    have h2 : ∀ᶠ w in 𝓝 (0 : ℂ), N w (N w (1, 0)) = -(1, 0) := by
      filter_upwards [ball_mem_nhds 0 hr] with w hw
      have h3 := hD w (mem_ball_zero_iff.1 hw)
      have h4 (x : ℂ × ℂ) := h3.self_apply_inverse
        (complexStructure α J ((constantMove α J E v e w).map z).2 (normalDeriv α J E v e Y z w x))
      refine h3.injective ((h4 _).trans ((congrArg _ (h4 _)).trans ?_))
      rw [complexStructure_apply_apply (isStableStructure_of_isContactForm hα hJ), map_neg]
    have h3 := (hN.hasFDerivAt.clm_apply (hN.hasFDerivAt.clm_apply
      (hasFDerivAt_const ((1, 0) : ℂ × ℂ) 0))).unique
        ((hasFDerivAt_const (-(1, 0) : ℂ × ℂ) 0).congr_of_eventuallyEq h2)
    have h4 : I * (fderiv ℝ N 0 c (1, 0)).2 + (fderiv ℝ N 0 c (I, 0)).2 = 0 := by
      simpa [h0] using congrArg Prod.snd (DFunLike.congr_fun h3 c)
    rwa [hT, add_eq_zero_iff_eq_neg] at h4
  refine ⟨?_, hasFDerivAt_planeTerm hN.hasFDerivAt h0 h1⟩
  simp [graphTerm, planeTerm, N, h0]

end EmbeddedContact
