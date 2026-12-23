/-
The variation of the complex structure at a critical point of a holomorphic section, on a manifold.
-/
import Canon.Lemmas.Disproofs.HitchinConnection.CriticalSection
import Canon.Lemmas.Disproofs.HitchinConnection.SecondOrder
import Canon.Lemmas.Disproofs.HitchinConnection.Slice

/-!
# The factor of Hitchin's operator on a manifold

Let `P` be a circle bundle over `M` with the connection form `θ`, whose curvature is `-2πΩ`, let
`J` be a complex structure on `M` and `J' = GΩ` a variation of it, and let `s` be a holomorphic
section of the `k`-th power.  Suppose that the value `A = G(∇s, ∇s)`
(`Disproofs.IsQuadraticValue`) satisfies `∇_{JY} A - √-1 ∇_Y A = -κ s ∇_{J'Y} s` with
`κ ≠ -8πk`.

* `Disproofs.variation_eq_zero_of_slice`: `J' = 0` below a point where `s ≠ 0` and `∇s = 0`.
* `Disproofs.variation_eq_zero_of_separates`: if this holds for all sections of a space that
  has no common zero and separates the points of `M`, then `J' = 0`.
-/

open Set Filter Module QuantumRep.SUn
open scoped Manifold Topology ContDiff

noncomputable section

namespace Disproofs

section Transport

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bivector moved along an isomorphism of the tangent spaces. -/
def mapBivector (D : E ≃L[ℝ] E) (G : LinearMap.BilinForm ℂ (E →L[ℝ] ℂ)) :
    LinearMap.BilinForm ℂ (E →L[ℝ] ℂ) :=
  let L : (E →L[ℝ] ℂ) →ₗ[ℂ] (E →L[ℝ] ℂ) :=
    { toFun := fun α => α.comp (D.symm : E →L[ℝ] E)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  G.compl₁₂ L L

/-- An isomorphism carries the bivector of a variation to that of the variation it carries. -/
theorem isContractedBivector_mapBivector {J J' K K' : E → E} {Ω B : E →L[ℝ] E →L[ℝ] ℝ}
    {G : LinearMap.BilinForm ℂ (E →L[ℝ] ℂ)}
    (hG : IsContractedBivector J J' (complexCovector Ω) G) (D : E ≃L[ℝ] E)
    (hK : ∀ v, D (K v) = J (D v)) (hK' : ∀ v, D (K' v) = J' (D v))
    (hB : ∀ v w, B v w = Ω (D v) (D w)) :
    IsContractedBivector K K' (complexCovector B) (mapBivector D G) where
  symm α β := hG.symm _ _
  vanish α β h := hG.vanish _ _ fun X => by
    have h1 := h (D.symm X)
    have h2 : K (D.symm X) = D.symm (J X) := D.injective (by simp [hK])
    rw [h2] at h1
    exact h1
  contract α Y := by
    have h1 : (complexCovector B Y).comp (D.symm : E →L[ℝ] E) = complexCovector Ω (D Y) := by
      ext v
      simp [complexCovector, hB]
    have h2 : K' Y = D.symm (J' (D Y)) := D.injective (by simp [hK'])
    have h3 : K (K' Y) = D.symm (J (J' (D Y))) := D.injective (by simp [hK, hK'])
    have h4 := hG.contract (α.comp (D.symm : E →L[ℝ] E)) (D Y)
    rw [h2, ← h2, h3, h2]
    rw [← h1] at h4
    exact h4

end Transport

section Core

variable {F E H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  {I : ModelWithCorners ℝ F H} [NormedAddCommGroup E] [NormedSpace ℝ E] {P M : Type*}
  [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace M] [ChartedSpace E M] {π : P → M}

/-- The function `A` is the value `G(∇s, ∇s)` of the bivector `G` at the derivative of the section
`s` of the `k`-th power: near every point it is `∑ a i j ∇_{W i} s ∇_{W j} s` for Hamiltonian
vectors `W i`, along which the `a i j` decompose `G`. -/
def IsQuadraticValue (I : ModelWithCorners ℝ F H) (π : P → M)
    (θ : Π p : P, TangentSpace I p →L[ℝ] ℝ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (G : M → LinearMap.BilinForm ℂ (E →L[ℝ] ℂ)) (k : ℕ) (s A : P → ℂ) : Prop :=
  ∀ (p : P) (N : ℕ) (a : Fin N → Fin N → M → ℂ) (h : Fin N → M → ℝ) (W : Fin N → P → F),
    (∀ i j, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (a i j)) → (∀ i, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) ∞ (h i)) →
    (∀ᶠ q in 𝓝 p, ∀ i Y, Ω (π q) (rawDeriv I 𝓘(ℝ, E) π q (W i q)) Y =
      rawDeriv 𝓘(ℝ, E) 𝓘(ℝ) (h i) (π q) Y) →
    (∀ᶠ q in 𝓝 p, IsBivectorDecomposition (G (π q)) (complexCovector (Ω (π q)))
      (fun v w => Ω (π q) v w) (fun i j => a i j (π q)) fun i =>
        rawDeriv I 𝓘(ℝ, E) π q (W i q)) →
    (∀ i j, MDifferentiableAt I 𝓘(ℝ, ℂ)
      (fun q => a i j (π q) * covDeriv I θ k s q (W j q)) p) →
    A p = ∑ i, ∑ j, a i j (π p) * covDeriv I θ k s p (W i p) * covDeriv I θ k s p (W j p)

variable {c : OpenPartialHomeomorph M E}

/-- In a chart the field acts as it does on the manifold. -/
theorem rawDeriv_chartEnd (hc : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c c.source)
    (hci : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target) {x : E} (hx : x ∈ c.target)
    (J : M → E → E) (v : E) :
    rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm x (chartEnd c J x v) =
      J (c.symm x) (rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm x v) := by
  obtain ⟨D, hD⟩ := exists_equiv_eq_rawDeriv hc hci hx
  rw [chartEnd, ← hD, ContinuousLinearMap.inverse_equiv]
  exact D.apply_symm_apply _

variable [FiniteDimensional ℝ F] [FiniteDimensional ℝ E] [IsManifold I ∞ P] [T2Space P]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M] {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [FiniteDimensional ℝ W] {e : OpenPartialHomeomorph P (W × E)}

/-- **The factor of Hitchin's operator on a manifold.**  If a holomorphic section `s` of the `k`-th
power has `s ≠ 0` and `∇s = 0` at a point, and the value `A` of the bivector `G` at `∇s ⊗ ∇s`
satisfies `∇_{JY} A - √-1 ∇_Y A = -κ s ∇_{J'Y} s` with `κ ≠ -8πk`, then `J'` is zero below it. -/
theorem variation_eq_zero_of_slice (h : IsAdaptedChart I π e c) (hπ : ContMDiff I 𝓘(ℝ, E) ∞ π)
    {θ : Π p : P, TangentSpace I p →L[ℝ] ℝ}
    (hθ : ∀ X : Π p : P, TangentSpace I p,
      ContMDiff I I.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I P)) →
        ContMDiff I 𝓘(ℝ) ∞ fun p => θ p (X p))
    {Ω : M → E →L[ℝ] E →L[ℝ] ℝ}
    (hΩ : HasCurvatureForm I θ fun p v w =>
      Ω (π p) (rawDeriv I 𝓘(ℝ, E) π p v) (rawDeriv I 𝓘(ℝ, E) π p w))
    (hnd : ∀ m v, (∀ w, Ω m v w = 0) → v = 0) {J J' : M → E → E}
    (hJ : ∀ X : Π m : M, TangentSpace 𝓘(ℝ, E) m,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun m => (⟨m, X m⟩ : TangentBundle 𝓘(ℝ, E) M)) →
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
          (fun m => (⟨m, J m (X m)⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hJ' : ∀ X : Π m : M, TangentSpace 𝓘(ℝ, E) m,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun m => (⟨m, X m⟩ : TangentBundle 𝓘(ℝ, E) M)) →
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
          (fun m => (⟨m, J' m (X m)⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hJJ : ∀ m v, J m (J m v) = -v) (hΩJ : ∀ m v w, Ω m (J m v) (J m w) = Ω m v w)
    {G : M → LinearMap.BilinForm ℂ (E →L[ℝ] ℂ)}
    (hG : ∀ m, IsContractedBivector (J m) (J' m) (complexCovector (Ω m)) (G m)) {k : ℕ} (hk : k ≠ 0)
    {s A : P → ℂ} (hs : ContMDiff I 𝓘(ℝ, ℂ) ∞ s) (hA : ContMDiff I 𝓘(ℝ, ℂ) ∞ A)
    (hol : ∀ q w w', rawDeriv I 𝓘(ℝ, E) π q w' = J (π q) (rawDeriv I 𝓘(ℝ, E) π q w) →
      covDeriv I θ k s q w' = Complex.I * covDeriv I θ k s q w)
    (hval : IsQuadraticValue I π θ Ω G k s A) {κ : ℂ} (hκ : κ ≠ -(8 * Real.pi * k))
    (heq : ∀ q w w' w'', rawDeriv I 𝓘(ℝ, E) π q w' = J (π q) (rawDeriv I 𝓘(ℝ, E) π q w) →
      rawDeriv I 𝓘(ℝ, E) π q w'' = J' (π q) (rawDeriv I 𝓘(ℝ, E) π q w) →
      covDeriv I θ (2 * k) A q w' - Complex.I * covDeriv I θ (2 * k) A q w =
        -(κ * s q * covDeriv I θ k s q w'')) {s₀ : W} {x₁ : E} (hx : (s₀, x₁) ∈ e.target)
    (hs0 : s (e.symm (s₀, x₁)) ≠ 0)
    (hcrit : frameCov (sliceForm θ e s₀) k (fun x => s (e.symm (s₀, x))) x₁ = 0) (Y : E) :
    J' (c.symm x₁) Y = 0 := by
  have hc := h.contMDiffOn_base
  have hci := h.contMDiffOn_base_symm
  set θ₀ := sliceForm θ e s₀ with hθ₀
  set D : E → E →L[ℝ] E := fun x => rawDeriv 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm x with hD
  have hmem : ∀ {x}, (s₀, x) ∈ e.target → x ∈ c.target := fun hx => h.snd_mem_target hx
  have hx1 := hmem hx
  have hsl : ∀ᶠ x in 𝓝 x₁, (s₀, x) ∈ e.target :=
    (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (e.open_target.mem_nhds hx)
  have hDe : ∀ {x}, (s₀, x) ∈ e.target → ∃ L : E ≃L[ℝ] E, (L : E →L[ℝ] E) = D x := fun hx =>
    exists_equiv_eq_rawDeriv hc hci (hmem hx)
  -- the form in the chart
  let B : E → E →L[ℝ] E →L[ℝ] ℝ := fun x =>
    -(2 * Real.pi)⁻¹ • (fderiv ℝ θ₀ x - (fderiv ℝ θ₀ x).flip)
  have hB : ∀ {x}, (s₀, x) ∈ e.target → ∀ v w, B x v w = Ω (c.symm x) (D x v) (D x w) := by
    intro x hx v w
    have h1 := h.fderiv_sliceForm_sub hx hθ hπ hΩ v w
    have h2 : B x v w = -(2 * Real.pi)⁻¹ * (fderiv ℝ θ₀ x v w - fderiv ℝ θ₀ x w v) := rfl
    rw [h2, h1]
    field_simp
    rfl
  have hU : IsOpen {x | (s₀, x) ∈ e.target} :=
    e.open_target.preimage (continuous_const.prodMk continuous_id)
  have hθs : ∀ {x}, (s₀, x) ∈ e.target → ContDiffAt ℝ ∞ θ₀ x := fun hx =>
    h.contDiffAt_sliceForm hx hθ
  have hBs : ContDiffOn ℝ ∞ B {x | (s₀, x) ∈ e.target} := by
    refine contDiffOn_clm_apply.2 fun v => contDiffOn_clm_apply.2 fun w x hx =>
      ContDiffAt.contDiffWithinAt ?_
    have h1 : ContDiffAt ℝ ∞ (fderiv ℝ θ₀) x := (hθs hx).fderiv_right (m := ∞) (by simp)
    have h2 : ∀ v w, ContDiffAt ℝ ∞ (fun x => fderiv ℝ θ₀ x v w) x := fun v w =>
      (h1.clm_apply contDiffAt_const).clm_apply contDiffAt_const
    exact contDiffAt_const.mul ((h2 v w).sub (h2 w v))
  have hskew : ∀ x v w, B x v w = -B x w v := fun x v w => by
    have h2 : ∀ v w, B x v w = -(2 * Real.pi)⁻¹ * (fderiv ℝ θ₀ x v w - fderiv ℝ θ₀ x w v) :=
      fun _ _ => rfl
    rw [h2, h2]
    ring
  have hBnd : ∀ v, (∀ w, B x₁ v w = 0) → v = 0 := fun v hv => by
    obtain ⟨L, hL⟩ := hDe hx
    refine L.map_eq_zero_iff.1 (hnd (c.symm x₁) _ fun w => ?_)
    have h1 := hv (L.symm w)
    rwa [hB hx, ← hL, ContinuousLinearEquiv.coe_coe, L.apply_symm_apply] at h1
  obtain ⟨S, hS, hSB⟩ := exists_contDiffAt_representative (hBs.contDiffAt (hU.mem_nhds hx)) hBnd
  -- Hamiltonian vectors of the coordinates
  let b := finBasis ℝ E
  let ξ : Fin (finrank ℝ E) → E → E := fun i x =>
    S x (LinearMap.toContinuousLinearMap (b.coord i))
  have hξ : ∀ i, ContDiffAt ℝ ∞ (ξ i) x₁ := fun i => hS.clm_apply contDiffAt_const
  have hξB : ∀ᶠ x in 𝓝 x₁, ∀ i w, B x (ξ i x) w = b.coord i w := by
    filter_upwards [hSB] with x hx i w
    rw [hx]
    rfl
  have hcx : Tendsto c (𝓝 (c.symm x₁)) (𝓝 x₁) := by
    have h1 := (c.continuousAt (c.map_target hx1)).tendsto
    rwa [c.right_inv hx1] at h1
  have hcm : ∀ᶠ m in 𝓝 (c.symm x₁), m ∈ c.source := c.open_source.mem_nhds (c.map_target hx1)
  have hext : ∀ {V : Type _} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : E → V),
      ContDiffOn ℝ ∞ f {x | (s₀, x) ∈ e.target} →
      ∃ f' : M → V, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f' ∧ ∀ᶠ m in 𝓝 (c.symm x₁), f' m = f (c m) := by
    intro V _ _ f hf
    refine exists_contMDiff_eventuallyEq_of_eventually (f := fun m => f (c m)) ?_
    filter_upwards [hcx.eventually hsl, hcm] with m hm hms
    exact (hf.contDiffAt (hU.mem_nhds hm)).contMDiffAt.comp m
      (hc.contMDiffAt (c.open_source.mem_nhds hms))
  choose η hη hηe using fun i => hext (fun x => b.coord i x)
    (LinearMap.toContinuousLinearMap (b.coord i)).contDiff.contDiffOn
  -- the coefficients of the bivector
  let A₀ : Fin (finrank ℝ E) → Fin (finrank ℝ E) → E → ℂ := fun i j x =>
    G (c.symm x) (complexCovector (Ω (c.symm x)) (D x (b i)))
      (complexCovector (Ω (c.symm x)) (D x (b j)))
  have hA₀ : ∀ i j, ContDiffOn ℝ ∞ (A₀ i j) {x | (s₀, x) ∈ e.target} := by
    intro i j
    have h1 : ∀ K : M → E → E, (∀ X : Π m : M, TangentSpace 𝓘(ℝ, E) m,
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun m => (⟨m, X m⟩ : TangentBundle 𝓘(ℝ, E) M)) →
          ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
            (fun m => (⟨m, K m (X m)⟩ : TangentBundle 𝓘(ℝ, E) M))) →
        ContDiffOn ℝ ∞ (fun x => (B x (chartEnd c K x (b j)) (b i) : ℂ)) {x | (s₀, x) ∈ e.target} :=
      fun K hK x hx => (Complex.ofRealCLM.contDiff.contDiffAt.comp x
        (((hBs.contDiffAt (hU.mem_nhds hx)).clm_apply
          (contDiffAt_chartEnd hc hci (hmem hx) hK (b j))).clm_apply
            contDiffAt_const)).contDiffWithinAt
    have h2 := contDiffOn_const (c := (1 / 2 : ℂ)) |>.mul ((h1 J' hJ').sub
      (contDiffOn_const (c := Complex.I) |>.mul (h1 (fun m v => J m (J' m v))
        fun X hX => hJ _ (hJ' X hX))))
    refine h2.congr fun x hx => ?_
    rw [hB hx, hB hx, hD, rawDeriv_chartEnd hc hci (hmem hx), rawDeriv_chartEnd hc hci (hmem hx)]
    exact (hG (c.symm x)).contract _ _
  choose a ha hae using fun i j => hext (A₀ i j) (hA₀ i j)
  have hcs : Tendsto c.symm (𝓝 x₁) (𝓝 (c.symm x₁)) := (c.continuousAt_symm hx1).tendsto
  have hηd : ∀ᶠ x in 𝓝 x₁, ∀ i v,
      rawDeriv 𝓘(ℝ, E) 𝓘(ℝ) (η i) (c.symm x) (D x v) = b.coord i v := by
    filter_upwards [hcs.eventually (eventually_all.2 fun i => (hηe i).eventually_nhds), hsl]
      with x hx hxs i v
    have h1 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) c.symm x :=
      (hci.contMDiffAt (c.open_target.mem_nhds (hmem hxs))).mdifferentiableAt (by simp)
    have h2 := (((hη i).mdifferentiableAt (by simp)).hasMFDerivAt.comp x h1.hasMFDerivAt).mfderiv
    have h3 : η i ∘ c.symm =ᶠ[𝓝 x] LinearMap.toContinuousLinearMap (b.coord i) := by
      filter_upwards [(c.continuousAt_symm (hmem hxs)).eventually (hx i),
        c.open_target.mem_nhds (hmem hxs)] with z hz hzt
      rw [Function.comp_apply, hz, c.right_inv hzt]
      rfl
    rw [mfderiv_eq_fderiv, h3.fderiv_eq, ContinuousLinearMap.fderiv] at h2
    exact (congrArg (fun L : E →L[ℝ] ℝ => L v) h2).symm
  let w : Fin (finrank ℝ E) → P → F := fun i q =>
    rawDeriv 𝓘(ℝ, W × E) I e.symm (e q) (0, ξ i (e q).2)
  have hp₁ := e.map_target hx
  have hep : Tendsto (fun q => (e q).2) (𝓝 (e.symm (s₀, x₁))) (𝓝 x₁) := by
    have h1 := (continuous_snd.continuousAt.comp (e.continuousAt hp₁)).tendsto
    rwa [Function.comp_apply, e.right_inv hx] at h1
  have hπe : ∀ {q}, q ∈ e.source → π q = c.symm (e q).2 := fun {q} hq => by
    have h1 := h.proj_symm (e.map_source hq)
    rwa [e.left_inv hq] at h1
  have hwe : ∀ {q}, q ∈ e.source → ∀ i,
      rawDeriv I 𝓘(ℝ, E) π q (w i q) = D (e q).2 (ξ i (e q).2) := fun {q} hq i => by
    have h2 := h.rawDeriv_proj (e.map_source hq) hπ (0, ξ i (e q).2)
    rwa [e.left_inv hq] at h2
  have hw1 : ∀ᶠ q in 𝓝 (e.symm (s₀, x₁)), ∀ i Y, Ω (π q) (rawDeriv I 𝓘(ℝ, E) π q (w i q)) Y =
      rawDeriv 𝓘(ℝ, E) 𝓘(ℝ) (η i) (π q) Y := by
    filter_upwards [e.open_source.mem_nhds hp₁, hep.eventually hηd, hep.eventually hsl,
      hep.eventually hξB] with q hq h1 h2 h3 i Y
    obtain ⟨L, hL⟩ := hDe h2
    obtain ⟨v, rfl⟩ := L.surjective Y
    rw [hwe hq, hπe hq, show L v = D (e q).2 v by rw [← hL]; rfl, ← hB h2, h1, h3]
  have hw2 : ∀ᶠ q in 𝓝 (e.symm (s₀, x₁)), IsBivectorDecomposition (G (π q))
      (complexCovector (Ω (π q))) (fun v w => Ω (π q) v w) (fun i j => a i j (π q)) fun i =>
        rawDeriv I 𝓘(ℝ, E) π q (w i q) := by
    filter_upwards [e.open_source.mem_nhds hp₁, hep.eventually hsl, hep.eventually hξB,
      hep.eventually (hcs.eventually (eventually_all.2 fun i => eventually_all.2 (hae i)))]
      with q hq h2 h3 h4
    obtain ⟨L, hL⟩ := hDe h2
    have hLD : ∀ v, L v = D (e q).2 v := fun v => by rw [← hL]; rfl
    have h5 : ∀ u, (∀ v, Ω (π q) v u = 0) → u = 0 := fun u hu => hnd (π q) u fun v => by
      obtain ⟨u, rfl⟩ := L.surjective u
      obtain ⟨v, rfl⟩ := L.surjective v
      have h6 := hu (L v)
      rw [hπe hq, hLD, hLD, ← hB h2] at h6 ⊢
      rw [hskew, h6, neg_zero]
    have h6 := isBivectorDecomposition_of_coord h5 (G (π q)) (b.map L.toLinearEquiv)
      (X := fun i => rawDeriv I 𝓘(ℝ, E) π q (w i q)) fun i v => by
        obtain ⟨v, rfl⟩ := L.surjective v
        rw [hwe hq, hπe hq, hLD, ← hB h2, h3, ← hLD]
        simp
    convert h6 using 3 with i j
    rw [hπe hq, h4, c.right_inv (hmem h2)]
    simp only [A₀, ← hLD]
    rfl
  have hΘ : ∀ {y}, y ∈ e.target → ContDiffAt ℝ ∞ (pullForm θ e.symm) y := fun hy =>
    (contDiffOn_pullForm hθ h.contMDiffOn h.contMDiffOn_symm).contDiffAt (e.open_target.mem_nhds hy)
  have hse : ∀ {y}, y ∈ e.target → ContDiffAt ℝ ∞ (s ∘ e.symm) y := fun {y} hy =>
    (hs.contMDiffAt.comp y
      (h.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hy))).contDiffAt
  have hξ1 : ∀ᶠ x in 𝓝 x₁, ∀ i, ContDiffAt ℝ 1 (ξ i) x :=
    eventually_all.2 fun i => ((hξ i).of_le (m := 1) (by simp)).eventually (by simp)
  have hw3 : ∀ᶠ q in 𝓝 (e.symm (s₀, x₁)), ∀ i j, MDifferentiableAt I 𝓘(ℝ, ℂ)
      (fun q => a i j (π q) * covDeriv I θ k s q (w j q)) q := by
    filter_upwards [e.open_source.mem_nhds hp₁, hep.eventually hξ1] with q hq h1 i j
    have h2 : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun q => a i j (π q)) q :=
      ((ha i j).comp hπ).mdifferentiableAt (by simp)
    have h3 : ContDiffAt ℝ 1 (fun y => frameCov (pullForm θ e.symm) k (s ∘ e.symm) y (0, ξ j y.2))
        (e q) :=
      (contDiffAt_frameCov ((hΘ (e.map_source hq)).of_le (by simp))
        ((hse (e.map_source hq)).of_le ENat.LEInfty.out)).clm_apply
        (contDiffAt_const.prodMk ((h1 j).comp (e q) contDiffAt_snd))
    have h4 : MDifferentiableAt I 𝓘(ℝ, ℂ) (fun q => covDeriv I θ k s q (w j q)) q := by
      refine ((h3.differentiableAt (by simp)).mdifferentiableAt.comp q
        ((h.contMDiffOn.contMDiffAt (e.open_source.mem_nhds hq)).mdifferentiableAt
          (by simp))).congr_of_eventuallyEq ?_
      filter_upwards [e.open_source.mem_nhds hq] with q' hq'
      have h5 := covDeriv_mfderiv θ (f := s) (y := e q')
        ((h.contMDiffOn_symm.contMDiffAt
          (e.open_target.mem_nhds (e.map_source hq'))).mdifferentiableAt (by simp))
        (hs.mdifferentiableAt (by simp)) k (0, ξ j (e q').2)
      rw [e.left_inv hq'] at h5
      exact h5
    exact (h2.hasMFDerivAt.mul h4.hasMFDerivAt).mdifferentiableAt
  have hw4 : ∀ᶠ q in 𝓝 (e.symm (s₀, x₁)), A q = ∑ i, ∑ j,
      a i j (π q) * covDeriv I θ k s q (w i q) * covDeriv I θ k s q (w j q) := by
    filter_upwards [hw1.eventually_nhds, hw2.eventually_nhds, hw3] with q h1 h2 h3
    exact hval q _ a η w ha hη h1 h2 h3
  -- the slice through the critical point
  have hes : Tendsto (fun x => e.symm (s₀, x)) (𝓝 x₁) (𝓝 (e.symm (s₀, x₁))) :=
    (e.continuousAt_symm hx).tendsto.comp
      (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have hcov : ∀ {f : P → ℂ}, ContMDiff I 𝓘(ℝ, ℂ) ∞ f → ∀ {x}, (s₀, x) ∈ e.target → ∀ (k : ℕ) v,
      covDeriv I θ k f (e.symm (s₀, x)) (rawDeriv 𝓘(ℝ, W × E) I e.symm (s₀, x) (0, v)) =
        frameCov θ₀ k (fun x => f (e.symm (s₀, x))) x v := fun hf x hx k v =>
    h.covDeriv_slice hx θ (hf.mdifferentiableAt (by simp)) k v
  have hlift : ∀ (K : M → E → E) {x}, (s₀, x) ∈ e.target → ∀ v,
      rawDeriv I 𝓘(ℝ, E) π (e.symm (s₀, x))
          (rawDeriv 𝓘(ℝ, W × E) I e.symm (s₀, x) (0, chartEnd c K x v)) =
        K (π (e.symm (s₀, x))) (rawDeriv I 𝓘(ℝ, E) π (e.symm (s₀, x))
          (rawDeriv 𝓘(ℝ, W × E) I e.symm (s₀, x) (0, v))) := fun K x hx v => by
    rw [h.rawDeriv_proj hx hπ, h.rawDeriv_proj hx hπ, h.proj_symm hx]
    exact rawDeriv_chartEnd hc hci (hmem hx) K v
  obtain ⟨L, hL⟩ := hDe hx
  have hLD : ∀ v, L v = D x₁ v := fun v => by rw [← hL]; rfl
  have hLK : ∀ (K : M → E → E) v, L (chartEnd c K x₁ v) = K (c.symm x₁) (L v) := fun K v => by
    rw [hLD, hLD]
    exact rawDeriv_chartEnd hc hci hx1 K v
  have hLB : ∀ v w, B x₁ v w = Ω (c.symm x₁) (L v) (L w) := fun v w => by
    rw [hLD, hLD]
    exact hB hx v w
  have key := variation_eq_zero_of_critical (θ := θ₀) (t := fun x => s (e.symm (s₀, x)))
    (A := fun x => A (e.symm (s₀, x))) (J := chartEnd c J) (J' := chartEnd c J') (Ω := B x₁)
    (G := mapBivector L (G (c.symm x₁))) (a := fun i j x => a i j (c.symm x)) (X := ξ) (c := κ)
    hk ((hθs hx).of_le (by simp))
    (((hse hx).comp x₁ (contDiffAt_const.prodMk contDiffAt_id)).of_le ENat.LEInfty.out) hs0 hcrit
    (fun Y => (contDiffAt_chartEnd hc hci hx1 hJ Y).continuousAt)
    (fun Y => (contDiffAt_chartEnd hc hci hx1 hJ' Y).continuousAt)
    (hsl.mono fun x hx Y => by
      rw [← hcov hs hx, ← hcov hs hx]
      exact hol _ _ _ (hlift J hx Y))
    (fun v w => by
      have h2 : B x₁ v w = -(2 * Real.pi)⁻¹ * (fderiv ℝ θ₀ x₁ v w - fderiv ℝ θ₀ x₁ w v) := rfl
      rw [h2]
      field_simp) hBnd
    (fun v => L.injective (by rw [hLK, hLK, hJJ, map_neg]))
    (fun v w => by rw [hLB, hLB, hLK, hLK, hΩJ])
    (isContractedBivector_mapBivector (hG (c.symm x₁)) L (hLK J) (hLK J') hLB)
    (fun i j => (((ha i j).contMDiffAt.comp x₁
      (hci.contMDiffAt (c.open_target.mem_nhds hx1))).contDiffAt).of_le (by simp))
    (fun i => (hξ i).of_le (by simp)) ?_ ?_ hκ ?_ (L.symm Y)
  · have h1 : L (chartEnd c J' x₁ (L.symm Y)) = 0 := by rw [key, map_zero]
    rwa [hLK, L.apply_symm_apply] at h1
  · have h1 := isBivectorDecomposition_of_coord (fun u hu => hBnd u fun v => by
      rw [hskew, hu, neg_zero]) (mapBivector L (G (c.symm x₁))) b (fun i v => hξB.self_of_nhds i v)
    convert h1 using 3 with i j
    have h2 : ∀ i, (complexCovector (B x₁) (b i)).comp (L.symm : E →L[ℝ] E) =
        complexCovector (Ω (c.symm x₁)) (D x₁ (b i)) := fun i => by
      ext v
      simp [complexCovector, hLB, ← hLD]
    rw [(hae i j).self_of_nhds, c.right_inv hx1]
    simp only [A₀, ← h2]
    rfl
  · filter_upwards [hes.eventually hw4, hsl] with x h1 hx
    have h2 : ∀ i, covDeriv I θ k s (e.symm (s₀, x)) (w i (e.symm (s₀, x))) =
        frameCov θ₀ k (fun x => s (e.symm (s₀, x))) x (ξ i x) := fun i => by
      rw [← hcov hs hx]
      simp only [w, e.right_inv hx]
    rw [h1, h.proj_symm hx]
    simp only [h2]
  · filter_upwards [hsl] with x hx Y
    rw [← hcov hA hx, ← hcov hA hx, ← hcov hs hx]
    exact heq _ _ _ _ (hlift J hx Y) (hlift J' hx Y)

/-- **The variation vanishes.**  Let `V` be a space of holomorphic sections of the `k`-th power
without common zero that separates the points of the base.  If for every `s` in `V` the value `A` of
`G` at `∇s ⊗ ∇s` satisfies `∇_{JY} A - √-1 ∇_Y A = -κ s ∇_{J'Y} s`, where `κ ≠ -8πk`, then
`J' = 0`. -/
theorem variation_eq_zero_of_separates [I.Boundaryless] (hπ : ContMDiff I 𝓘(ℝ, E) ∞ π)
    (hsub : ∀ p, Function.Surjective (mfderiv I 𝓘(ℝ, E) π p))
    {θ : Π p : P, TangentSpace I p →L[ℝ] ℝ}
    (hθ : ∀ X : Π p : P, TangentSpace I p,
      ContMDiff I I.tangent ∞ (fun p => (⟨p, X p⟩ : TangentBundle I P)) →
        ContMDiff I 𝓘(ℝ) ∞ fun p => θ p (X p))
    {Ω : M → E →L[ℝ] E →L[ℝ] ℝ}
    (hΩ : HasCurvatureForm I θ fun p v w =>
      Ω (π p) (rawDeriv I 𝓘(ℝ, E) π p v) (rawDeriv I 𝓘(ℝ, E) π p w))
    (hnd : ∀ m v, (∀ w, Ω m v w = 0) → v = 0) {J J' : M → E → E}
    (hJ : ∀ X : Π m : M, TangentSpace 𝓘(ℝ, E) m,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun m => (⟨m, X m⟩ : TangentBundle 𝓘(ℝ, E) M)) →
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
          (fun m => (⟨m, J m (X m)⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hJ' : ∀ X : Π m : M, TangentSpace 𝓘(ℝ, E) m,
      ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ (fun m => (⟨m, X m⟩ : TangentBundle 𝓘(ℝ, E) M)) →
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞
          (fun m => (⟨m, J' m (X m)⟩ : TangentBundle 𝓘(ℝ, E) M)))
    (hJJ : ∀ m v, J m (J m v) = -v) (hΩJ : ∀ m v w, Ω m (J m v) (J m w) = Ω m v w)
    {G : M → LinearMap.BilinForm ℂ (E →L[ℝ] ℂ)}
    (hG : ∀ m, IsContractedBivector (J m) (J' m) (complexCovector (Ω m)) (G m)) {k : ℕ} (hk : k ≠ 0)
    {V : Submodule ℂ (P → ℂ)} (hV : ∀ s ∈ V, ContMDiff I 𝓘(ℝ, ℂ) ∞ s)
    (hol : ∀ s ∈ V, ∀ q w w', rawDeriv I 𝓘(ℝ, E) π q w' = J (π q) (rawDeriv I 𝓘(ℝ, E) π q w) →
      covDeriv I θ k s q w' = Complex.I * covDeriv I θ k s q w)
    (hnz : ∀ p, ∃ s ∈ V, s p ≠ 0) (hsep : ∀ p q, π p ≠ π q → ∃ s ∈ V, s p = 0 ∧ s q ≠ 0)
    {κ : ℂ} (hκ : κ ≠ -(8 * Real.pi * k))
    (hA : ∀ s ∈ V, ∃ A : P → ℂ, ContMDiff I 𝓘(ℝ, ℂ) ∞ A ∧ IsQuadraticValue I π θ Ω G k s A ∧
      ∀ q w w' w'', rawDeriv I 𝓘(ℝ, E) π q w' = J (π q) (rawDeriv I 𝓘(ℝ, E) π q w) →
        rawDeriv I 𝓘(ℝ, E) π q w'' = J' (π q) (rawDeriv I 𝓘(ℝ, E) π q w) →
        covDeriv I θ (2 * k) A q w' - Complex.I * covDeriv I θ (2 * k) A q w =
          -(κ * s q * covDeriv I θ k s q w'')) (p : P) (Y : E) :
    J' (π p) Y = 0 := by
  obtain ⟨e, hpe, h⟩ := exists_isAdaptedChart hπ (hsub p)
  by_contra hne
  set c := chartAt E (π p)
  have hc := h.contMDiffOn_base
  have hci := h.contMDiffOn_base_symm
  have hx₀ : ((e p).1, (e p).2) ∈ e.target := e.map_source hpe
  have hU : IsOpen {x | ((e p).1, x) ∈ e.target} :=
    e.open_target.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨D, hD⟩ := exists_equiv_eq_rawDeriv hc hci (h.snd_mem_target hx₀)
  have hπp : π p = c.symm (e p).2 := by
    have h1 := h.proj_symm hx₀
    rwa [Prod.mk.eta, e.left_inv hpe] at h1
  let U : Set E := {x | ((e p).1, x) ∈ e.target} ∩ (fun x => chartEnd c J' x (D.symm Y)) ⁻¹' {0}ᶜ
  have hUo : IsOpen U := ContinuousOn.isOpen_inter_preimage (fun x hx =>
    (contDiffAt_chartEnd hc hci (h.snd_mem_target hx) hJ' _).continuousAt.continuousWithinAt) hU
      isOpen_compl_singleton
  have hpU : (e p).2 ∈ U := ⟨hx₀, fun h0 => hne <| by
    have h1 := rawDeriv_chartEnd hc hci (h.snd_mem_target hx₀) J' (D.symm Y)
    have h2 : chartEnd c J' (e p).2 (D.symm Y) = 0 := h0
    rw [h2, map_zero, ← hD, ContinuousLinearEquiv.coe_coe, D.apply_symm_apply] at h1
    rw [hπp, h1]⟩
  let T : V →ₗ[ℂ] (E → ℂ) :=
    { toFun := fun s x => s.1 (e.symm ((e p).1, x))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨x, ⟨hx, hxne⟩, s, hs0, hcrit⟩ := exists_frameCov_eq_zero (θ := sliceForm θ e (e p).1)
    (k := k) (J := chartEnd c J) T hUo ⟨_, hpU⟩
    (fun s x hx => (((hV s.1 s.2).contMDiffAt.comp ((e p).1, x)
      (h.contMDiffOn_symm.contMDiffAt (e.open_target.mem_nhds hx.1))).contDiffAt.comp x
        (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt)
    (fun x _ => let ⟨s, hs, hne⟩ := hnz (e.symm ((e p).1, x)); ⟨⟨s, hs⟩, hne⟩)
    (fun x hx y hy hxy => by
      obtain ⟨s, hs, h1, h2⟩ := hsep (e.symm ((e p).1, x)) (e.symm ((e p).1, y)) (by
        rw [h.proj_symm hx.1, h.proj_symm hy.1]
        exact fun h1 => hxy (c.symm.injOn (h.snd_mem_target hx.1) (h.snd_mem_target hy.1) h1))
      exact ⟨⟨s, hs⟩, h1, h2⟩)
    fun x hx s v => by
      have h1 := fun v => h.covDeriv_slice hx.1 θ ((hV s.1 s.2).mdifferentiableAt (by simp)) k v
      refine (h1 _).symm.trans ((hol s.1 s.2 _ _ _ ?_).trans (congrArg _ (h1 v)))
      rw [h.rawDeriv_proj hx.1 hπ, h.rawDeriv_proj hx.1 hπ, h.proj_symm hx.1]
      exact rawDeriv_chartEnd hc hci (h.snd_mem_target hx.1) J v
  obtain ⟨A, hAs, hAv, hAe⟩ := hA s.1 s.2
  refine hxne ?_
  have h1 := variation_eq_zero_of_slice h hπ hθ hΩ hnd hJ hJ' hJJ hΩJ hG hk (hV s.1 s.2) hAs
    (hol s.1 s.2) hAv hκ hAe hx hs0 hcrit
  change chartEnd c J' x (D.symm Y) = 0
  rw [chartEnd, h1, map_zero]

end Core

end Disproofs

end

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
