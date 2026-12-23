/-
The tangent space of a torus in a model of the symmetric product, read through a map that sends
real vectors into the torus.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ChartEquation
import Canon.Lemmas.HeegaardFloer.ClassMaslov

/-!
# Tangent spaces of tori

Let `g` be a map of `ℂ^d` into a model of the symmetric product, differentiable at `v₀` with
injective derivative, that sends the real vectors near `v₀` into the torus of a family of curves.
Then the derivative sends the real vectors onto the real span of the images, under the derivative
of the quotient map, of the velocities of the curves.

## Main results

* `FloerAnalysis.IndexBridge.exists_hasDerivAt_of_comp`: a continuous path whose image under an
  immersion is differentiable is differentiable.
* `FloerAnalysis.IndexBridge.flatDeriv_real_iff`: the image of the real vectors.
-/

open Set Filter Asymptotics HeegaardFloer HeegaardFloer.ClassMaslov HeegaardFloer.CurveFamily
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerAnalysis.IndexBridge

/-- A path, continuous at `0`, whose image under a map with injective derivative is
differentiable there is differentiable there, and the derivatives correspond. -/
theorem exists_hasDerivAt_of_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] {F : V → W} {A : V →L[ℝ] W}
    {θ : ℝ → V} {w : W} (hF : HasFDerivAt F A (θ 0)) (hA : Function.Injective A)
    (hθ : ContinuousAt θ 0) (hw : HasDerivAt (fun s => F (θ s)) w 0) : ∃ δ, A δ = w := by
  obtain ⟨K, hK, hKA⟩ := A.injective_iff_antilipschitz.1 hA
  have hanti : ∀ δ, ‖δ‖ ≤ K * ‖A δ‖ := fun δ => by simpa using hKA.le_mul_norm (map_zero A) δ
  have hrem : (fun s => F (θ s) - F (θ 0) - A (θ s - θ 0)) =o[𝓝 0] fun s => θ s - θ 0 :=
    (hasFDerivAt_iff_isLittleO.1 hF).comp_tendsto hθ
  have hΔ : (fun s => F (θ s) - F (θ 0)) =O[𝓝 0] fun s : ℝ => s := by
    simpa using hw.hasFDerivAt.isBigO_sub
  have hsmall := hrem.def (c := 1 / (2 * (K : ℝ) + 1)) (by positivity)
  have hθO : (fun s => θ s - θ 0) =O[𝓝 0] fun s => F (θ s) - F (θ 0) := by
    refine IsBigO.of_bound (2 * (K : ℝ)) ?_
    filter_upwards [hsmall] with s hs
    have h1 := hanti (θ s - θ 0)
    have h2 : ‖A (θ s - θ 0)‖ ≤ ‖F (θ s) - F (θ 0)‖ +
        ‖F (θ s) - F (θ 0) - A (θ s - θ 0)‖ := by
      simpa using norm_sub_le (F (θ s) - F (θ 0)) (F (θ s) - F (θ 0) - A (θ s - θ 0))
    have h3 : (K : ℝ) * (1 / (2 * K + 1)) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
      linarith
    nlinarith [mul_le_mul_of_nonneg_left h2 K.2, mul_le_mul_of_nonneg_left hs K.2,
      mul_le_mul_of_nonneg_right h3 (norm_nonneg (θ s - θ 0))]
  have hA' : (fun s : ℝ => A (θ s - θ 0) - s • w) =o[𝓝 0] fun s : ℝ => s := by
    have h1 : (fun s : ℝ => F (θ s) - F (θ 0) - s • w) =o[𝓝 0] fun s : ℝ => s := by
      simpa using hasDerivAt_iff_isLittleO.1 hw
    exact (h1.sub (hrem.trans_isBigO (hθO.trans hΔ))).congr_left fun s => by abel
  -- the range of `A` is closed
  have hfin : FiniteDimensional ℝ (LinearMap.range (A : V →ₗ[ℝ] W)) := inferInstance
  have hcl : IsClosed (LinearMap.range (A : V →ₗ[ℝ] W) : Set W) :=
    Submodule.closed_of_finiteDimensional _
  have hlim : Tendsto (fun s : ℝ => A (s⁻¹ • (θ s - θ 0))) (𝓝[≠] 0) (𝓝 w) := by
    have h := (hA'.mono nhdsWithin_le_nhds (l := 𝓝[≠] (0 : ℝ))).tendsto_inv_smul_nhds_zero
    refine (h.add_const w).congr' ?_ |>.mono_right (by rw [zero_add])
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [map_smul, smul_sub, smul_smul, inv_mul_cancel₀ hs, one_smul, sub_add_cancel]
  exact LinearMap.mem_range.1 (hcl.mem_of_tendsto hlim (Eventually.of_forall fun s => ⟨_, rfl⟩))

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {d : ℕ}
  {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X]
  {q : (Fin d → S) → X}
  (hq : ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) 1 q)
  (hfib : ∀ p p' : Fin d → S, q p = q p' ↔ ∃ σ : Equiv.Perm (Fin d), p' = p ∘ σ)
  (hbij : ∀ p : Fin d → S, Function.Injective p →
    Function.Bijective (mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) q p))

/-- The image under the derivative of `q` of the velocities times the numbers `δ`. -/
def torusVector (q : (Fin d → S) → X) (c : Fin d → Circle → S) (σ : Fin d → Circle)
    (δ : Fin d → ℂ) : Fin d → ℂ :=
  quotientDeriv q (fun j => c j (σ j)) fun k => δ k * velocity (c k) (σ k)

include hbij in
omit [RiemannSurface S] [T2Space X] [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] in
/-- The images of the velocities are independent over `ℂ`. -/
theorem torusVector_injective {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    (σ : Fin d → Circle) : Function.Injective (torusVector q c σ) := by
  have hinj : Function.Injective fun j => c j (σ j) := fun i j hij => by
    by_contra hne
    exact Set.disjoint_left.1 (hc.disjoint hne) ⟨σ i, rfl⟩ ⟨σ j, hij.symm⟩
  intro δ δ' h
  funext k
  exact mul_right_cancel₀ (hc.velocity_ne_zero k _) (congrFun ((hbij _ hinj).1 h) k)

include hq hfib hbij in
omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] in
/-- A vector that is the derivative of a path in the torus is a real combination of the images of
the velocities. -/
theorem exists_torusVector_eq {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    {γ : ℝ → X} {σ₀ : Fin d → Circle} (hσ : q (fun j => c j (σ₀ j)) = γ 0)
    (hγ : ContinuousAt γ 0) (hmem : ∀ᶠ s in 𝓝 0, γ s ∈ torus.model q fun k => range (c k))
    {w : Fin d → ℂ} (hw : HasDerivAt (fun s => chartAt (Fin d → ℂ) (γ 0) (γ s)) w 0) :
    ∃ δ : Fin d → ℝ, torusVector q c σ₀ (fun k => (δ k : ℂ)) = w := by
  classical
  have : IsManifold 𝓘(ℂ) 1 S := IsManifold.of_le (n := ⊤) le_top
  choose θ₀ hθ₀ using fun j => Circle.exp_surjective (σ₀ j)
  set σ : ℝ → Fin d → Circle := fun s =>
    if h : ∃ τ : Fin d → Circle, q (fun j => c j (τ j)) = γ s then h.choose else σ₀ with hσdef
  have hσq : ∀ᶠ s in 𝓝 (0 : ℝ), q (fun j => c j (σ s j)) = γ s := by
    filter_upwards [hmem] with s hs
    obtain ⟨p, hp, hqp⟩ := hs
    choose τ hτ using hp
    have h : ∃ τ : Fin d → Circle, q (fun j => c j (τ j)) = γ s :=
      ⟨τ, by rw [funext hτ]; exact hqp⟩
    simp only [hσdef, dif_pos h]
    exact h.choose_spec
  have hemb := isClosedEmbedding_torus hq hfib hc
  have hσ0 : σ 0 = σ₀ := hemb.injective (hσq.self_of_nhds.trans hσ.symm)
  have hσc : ContinuousAt σ 0 := by
    rw [hemb.isInducing.continuousAt_iff]
    exact hγ.congr (hσq.mono fun _ h => h.symm)
  set θ : ℝ → Fin d → ℝ := fun s j =>
    θ₀ j + Complex.arg ((σ s j / Circle.exp (θ₀ j) : Circle) : ℂ) with hθ
  have hθexp : ∀ s j, Circle.exp (θ s j) = σ s j := fun s j => by
    rw [hθ, Circle.exp_add, Circle.exp_arg, mul_div_cancel]
  have hθ0 : θ 0 = θ₀ := by
    funext j
    simp [hθ, hσ0, hθ₀]
  have hθc : ContinuousAt θ 0 := by
    refine continuousAt_pi.2 fun j => continuousAt_const.add ?_
    refine (Complex.continuousAt_arg (by simp [hσ0, hθ₀, Complex.one_mem_slitPlane])).comp ?_
    exact ((continuous_subtype_val.comp ((continuous_apply j).div' continuous_const)).continuousAt
      (x := σ 0)).comp hσc
  set P : Fin d → S := fun j => c j (σ₀ j) with hP
  set A : (Fin d → ℝ) →L[ℝ] (Fin d → ℂ) := ((quotientDeriv q P).restrictScalars ℝ).comp
    (ContinuousLinearMap.pi fun k =>
      (ContinuousLinearMap.proj k : (Fin d → ℝ) →L[ℝ] ℝ).smulRight (velocity (c k) (σ₀ k))) with hA
  have hAv : ∀ δ, A δ = torusVector q c σ₀ (fun k => (δ k : ℂ)) := fun δ => by
    simp [hA, hP, torusVector, Complex.real_smul]
  set F : (Fin d → ℝ) → Fin d → ℂ := fun φ =>
    chartAt (Fin d → ℂ) (γ 0) (q fun j =>
      (chartAt ℂ (P j)).symm (chartAt ℂ (P j) (c j (Circle.exp (φ j))))) with hF
  have hFd : HasFDerivAt F A θ₀ := by
    have hrange : Set.range (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) = Set.univ :=
      Set.eq_univ_of_forall fun y => ⟨y, rfl⟩
    have hW : HasFDerivWithinAt
        (fun z : Fin d → ℂ => chartAt (Fin d → ℂ) (q P) (q fun k => (chartAt ℂ (P k)).symm (z k)))
        (quotientDeriv q P) (Set.range (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)))
        (fun k => chartAt ℂ (P k) (P k)) :=
      ((hq P).mdifferentiableAt one_ne_zero).hasMFDerivAt.2
    rw [hrange, hasFDerivWithinAt_univ] at hW
    have hin : HasFDerivAt (fun φ : Fin d → ℝ => fun k => chartAt ℂ (P k) (c k (Circle.exp (φ k))))
        (ContinuousLinearMap.pi fun k =>
          (ContinuousLinearMap.proj k : (Fin d → ℝ) →L[ℝ] ℝ).smulRight (velocity (c k) (σ₀ k)))
        θ₀ := by
      refine hasFDerivAt_pi.2 fun k => ?_
      have h1 := hasDerivAt_velocity (hc.contMDiff k) (θ₀ k)
      simp only [hθ₀] at h1
      refine (h1.hasFDerivAt.comp θ₀
        (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin d => ℝ) k θ₀)).congr_fderiv ?_
      ext x
      simp
    rw [show (fun k => chartAt ℂ (P k) (P k)) =
        fun k => chartAt ℂ (P k) (c k (Circle.exp (θ₀ k))) by funext k; simp [hP, hθ₀]] at hW
    have h := (hW.restrictScalars ℝ).comp θ₀ hin
    rw [show q P = γ 0 from hσ] at h
    exact h
  refine (exists_hasDerivAt_of_comp (θ := θ) (hθ0.symm ▸ hFd) (fun δ δ' h => ?_) hθc
    (hw.congr_of_eventuallyEq ?_)).imp fun δ h => (hAv δ).symm.trans h
  · rw [hAv, hAv] at h
    funext k
    exact Complex.ofReal_injective (congrFun (torusVector_injective hbij hc σ₀ h) k)
  · have hev : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ j, c j (σ s j) ∈ (chartAt ℂ (P j)).source :=
      eventually_all.2 fun j => by
        have hcj : ContinuousAt (fun s => c j (σ s j)) 0 :=
          (hc.continuous j).continuousAt.comp ((continuous_apply j).continuousAt.comp hσc)
        exact hcj.preimage_mem_nhds ((chartAt ℂ (P j)).open_source.mem_nhds
          (by simp [hP, hσ0]))
    filter_upwards [hev, hσq] with s hs hsq
    have he : (fun j => (chartAt ℂ (P j)).symm (chartAt ℂ (P j) (c j (Circle.exp (θ s j))))) =
        fun j => c j (σ s j) := funext fun j => by
      rw [hθexp]
      exact (chartAt ℂ (P j)).left_inv (hs j)
    simp only [hF, he, hsq]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]

include hq hfib hbij in
omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] in
/-- **The tangent space of a torus.** A map with injective derivative that sends the real vectors
near `v₀` into the torus sends them, by its derivative, onto the real span of the images of the
velocities. -/
theorem flatDeriv_real_iff {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    {g : (Fin d → ℂ) → X} {v₀ : Fin d → ℂ}
    (hg : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) g v₀)
    (hinj : Function.Injective (GLUB.flatDeriv (E := Fin d → ℂ) g v₀)) (hv₀ : ∀ k, (v₀ k).im = 0)
    (hmem : ∀ᶠ u in 𝓝 v₀, (∀ k, (u k).im = 0) → g u ∈ torus.model q fun k => range (c k))
    {σ₀ : Fin d → Circle} (hσ : q (fun j => c j (σ₀ j)) = g v₀) (w : Fin d → ℂ) :
    (∃ u : Fin d → ℂ, (∀ k, (u k).im = 0) ∧ GLUB.flatDeriv (E := Fin d → ℂ) g v₀ u = w) ↔
      ∃ δ : Fin d → ℝ, torusVector q c σ₀ (fun k => (δ k : ℂ)) = w := by
  have : IsManifold 𝓘(ℝ, Fin d → ℂ) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  set G : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := GLUB.flatDeriv (E := Fin d → ℂ) g v₀ with hG
  have hfwd : ∀ u : Fin d → ℂ, (∀ k, (u k).im = 0) →
      ∃ δ : Fin d → ℝ, torusVector q c σ₀ (fun k => (δ k : ℂ)) = G u := fun u hu => by
    have hd : HasFDerivAt (fun v => chartAt (Fin d → ℂ) (g v₀) (g v)) G v₀ := by
      have h : HasFDerivWithinAt (fun v => chartAt (Fin d → ℂ) (g v₀) (g v)) G
          (Set.range (𝓘(ℝ, Fin d → ℂ) : (Fin d → ℂ) → (Fin d → ℂ))) v₀ :=
        hg.hasMFDerivAt.2
      rwa [modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ] at h
    have hl : HasDerivAt (fun s : ℝ => v₀ + s • u) u 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v₀
    have hl0 : Tendsto (fun s : ℝ => v₀ + s • u) (𝓝 0) (𝓝 v₀) := by
      simpa using hl.continuousAt.tendsto
    refine exists_torusVector_eq (γ := fun s : ℝ => g (v₀ + s • u)) hq hfib hbij hc
      (by simpa using hσ) ?_ ?_ ?_
    · exact ContinuousAt.comp_of_eq hg.continuousAt hl.continuousAt (by simp)
    · filter_upwards [hl0.eventually hmem] with s hs
      exact hs fun k => by simp [hv₀ k, hu k]
    · simp only [zero_smul, add_zero]
      exact hd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩
    exact hfwd u hu
  · rintro ⟨δ, rfl⟩
    -- the real vectors go isomorphically to the real combinations
    choose f hf using fun r : Fin d → ℝ => hfwd (fun k => (r k : ℂ)) fun k => by simp
    have hcast : ∀ a b : Fin d → ℝ, (fun k => (a k : ℂ)) = (fun k => (b k : ℂ)) → a = b :=
      fun a b h => funext fun k => Complex.ofReal_injective (congrFun h k)
    have hlin : ∀ (t : ℝ) (a b : Fin d → ℝ), torusVector q c σ₀ (fun k => ((t • a + b) k : ℂ)) =
        t • torusVector q c σ₀ (fun k => (a k : ℂ)) + torusVector q c σ₀ (fun k => (b k : ℂ)) :=
      fun t a b => by
      simp only [torusVector, ← (quotientDeriv q _).map_smul_of_tower, ← map_add]
      congr 1
      funext k
      simp [add_mul, mul_assoc]
    have hval : ∀ a b : Fin d → ℝ, torusVector q c σ₀ (fun k => (a k : ℂ)) =
        torusVector q c σ₀ (fun k => (b k : ℂ)) → a = b := fun a b h =>
      hcast a b (torusVector_injective hbij hc σ₀ h)
    have hlinf : ∀ (t : ℝ) (a b : Fin d → ℝ), f (t • a + b) = t • f a + f b := fun t a b =>
      hval _ _ (by
        rw [hlin, hf, hf, hf, ← map_smul, ← map_add]
        congr 1
        funext k
        simp)
    have hf0 : f 0 = 0 := by simpa using hlinf 1 0 0
    let T : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := f
        map_add' := fun a b => by simpa using hlinf 1 a b
        map_smul' := fun t a => by simpa [hf0] using hlinf t a 0 }
    have hT : Function.Injective T := fun a b h => by
      refine hcast a b (hinj ?_)
      rw [← hf a, ← hf b]
      exact congrArg (fun e : Fin d → ℝ => torusVector q c σ₀ (fun k => (e k : ℂ))) h
    obtain ⟨r, hr⟩ := LinearMap.surjective_of_injective hT δ
    exact ⟨fun k => (r k : ℂ), fun k => by simp, by rw [← hr]; exact (hf r).symm⟩

include hq hfib hbij in
omit [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] in
/-- The real vectors are totally real for the complex structure carried back by the map. -/
theorem flatDeriv_totallyReal {c : Fin d → Circle → S} (hc : IsCurveFamily c)
    {g : (Fin d → ℂ) → X} {v₀ : Fin d → ℂ}
    (hg : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) g v₀)
    (hinj : Function.Injective (GLUB.flatDeriv (E := Fin d → ℂ) g v₀)) (hv₀ : ∀ k, (v₀ k).im = 0)
    (hmem : ∀ᶠ u in 𝓝 v₀, (∀ k, (u k).im = 0) → g u ∈ torus.model q fun k => range (c k))
    {σ₀ : Fin d → Circle} (hσ : q (fun j => c j (σ₀ j)) = g v₀) {x y : Fin d → ℂ}
    (hx : ∀ k, (x k).im = 0) (hy : ∀ k, (y k).im = 0)
    (h : GLUB.flatDeriv (E := Fin d → ℂ) g v₀ x + Complex.I • GLUB.flatDeriv (E := Fin d → ℂ) g v₀
        y = (0 : Fin d → ℂ)) :
    x = 0 ∧ y = 0 := by
  obtain ⟨a, ha⟩ := (flatDeriv_real_iff hq hfib hbij hc hg hinj hv₀ hmem hσ _).1 ⟨x, hx, rfl⟩
  obtain ⟨b, hb⟩ := (flatDeriv_real_iff hq hfib hbij hc hg hinj hv₀ hmem hσ _).1 ⟨y, hy, rfl⟩
  have key : torusVector q c σ₀ (fun k => (a k : ℂ) + Complex.I * b k) =
      torusVector q c σ₀ 0 := by
    rw [← ha, ← hb] at h
    have h0 : torusVector q c σ₀ 0 = 0 := by
      simp only [torusVector, Pi.zero_apply, zero_mul]
      exact map_zero _
    rw [h0, ← h]
    simp only [torusVector, ← (quotientDeriv q _).map_smul, ← map_add]
    congr 1
    funext k
    simp [add_mul, mul_assoc]
  have hk := torusVector_injective hbij hc σ₀ key
  have h0 : ∀ k, a k = 0 ∧ b k = 0 := fun k =>
    ⟨by simpa using congrArg Complex.re (congrFun hk k),
      by simpa using congrArg Complex.im (congrFun hk k)⟩
  have ht : ∀ e : Fin d → ℝ, (∀ k, e k = 0) → torusVector q c σ₀ (fun k => (e k : ℂ)) = 0 :=
    fun e he => by simp [torusVector, he, ← Pi.zero_def]
  refine ⟨hinj ?_, hinj ?_⟩
  · rw [← ha, ht a fun k => (h0 k).1, map_zero]
  · rw [← hb, ht b fun k => (h0 k).2, map_zero]

end FloerAnalysis.IndexBridge
