/-
The finite part at the puncture of a collar against the parallel functions.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CutSpaces
import Canon.InstantonFloer.Closed.Proofs.Grading.TrivialKernel
import Canon.InstantonFloer.Closed.Proofs.Casson.DiscPeriod
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.TwistedPoincare

/-!
# The top of the cone at the puncture

The divergence of a cut-off multiple of a two-form at the disc of a collar, read in the frames of
the opposite orientation, pairs with a parallel function to minus the mass of the two-form times
the value of the function at the base point.  So for non-zero mass such divergences meet every
parallel function, and against minus the parallel extensions of a negative mass they give a
negative multiple of the identity.

## Main results

* `FarTopology.InstantonClosed.Casson.inner_eq_inner_of_parallel`: parallel functions have constant
  products.
* `FarTopology.InstantonClosed.Casson.CollarLayers.inner_puncture`: the pairing.
* `FarTopology.InstantonClosed.Casson.eq_zero_of_inner_puncture`: they meet every parallel
  function.
* `FarTopology.InstantonClosed.Casson.exists_constantFields_eq`: at the trivial connection
  parallel functions are constant.
* `FarTopology.InstantonClosed.Casson.comp_parallel_eq_smul`: the block against the parallel
  extensions.
-/

open InstantonFloer.Closed MeasureTheory Metric Set Filter
open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Casson

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

section Parallel

variable {e : OrientedFrame o} {A : Form M}

/-- **Parallel functions have constant products** on a preconnected open set. -/
theorem inner_eq_inner_of_parallel (hA : IsConnection A) {U : Set M} (hU : IsOpen U)
    (hc : IsPreconnected U) {γ η : M → ℍ[ℝ]}
    (hγ : ∀ x ∈ U, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) γ x)
    (hη : ∀ x ∈ U, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) η x)
    (hγp : ∀ x ∈ U, ∀ a, covDeriv e A γ a x = 0) (hηp : ∀ x ∈ U, ∀ a, covDeriv e A η a x = 0)
    {x y : M} (hx : x ∈ U) (hy : y ∈ U) : ⟪γ x, η x⟫ = ⟪γ y, η y⟫ := by
  let F : M → ℝ := fun q => ⟪γ q, η q⟫
  have hF : ∀ q ∈ U, MDifferentiableAt (𝓡 3) 𝓘(ℝ) F q := fun q hq =>
    ((innerSL ℝ (E := ℍ[ℝ])).isBoundedBilinearMap.differentiableAt
      (γ q, η q)).mdifferentiableAt.comp q ((hγ q hq).prodMk_space (hη q hq))
  refine Manifold.eq_of_mfderiv_eq_zero_of_isPreconnected hU hc hF (fun q hq => ?_) hx hy
  ext1 v
  rw [show v = ∑ a, e.isFrame.coeff a q v • e.toFun a q from
    (Module.Basis.sum_repr (e.isFrame.toBasisAt (mem_univ q)) v).symm.trans
      (Finset.sum_congr rfl fun a _ => by
        rw [e.isFrame.toBasisAt_coe]
        exact congrArg (· • e.toFun a q)
          (e.isFrame.coeff_apply_of_mem (mem_univ q) (fun _ => v) a).symm), map_sum]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [map_smul]
  have h : mfderiv (𝓡 3) 𝓘(ℝ) F q (e.toFun a q) = 0 :=
    (frameDeriv_inner e a ((hA a).2 q) (hγ q hq) (hη q hq)).trans (by
      rw [hγp q hq a, hηp q hq a, inner_zero_left, inner_zero_right, add_zero]; rfl)
  rw [h, smul_zero]

end Parallel

variable [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

section Fields

variable {e : OrientedFrame o} {A : Form M}

/-- The product of two functions. -/
theorem inner_functionFields_eq_integral (u v : functionFields e) :
    ⟪u, v⟫ =
      ∫ x, ⟪(toPair u.1).1 x, (toPair v.1).1 x⟫ ∂Manifold.frameVolume e.toFun := by
  rw [Submodule.coe_inner, inner_eq_integral_pairInner]
  simp [pairInner, mem_functionFields.1 u.2]

variable [ConnectedSpace M] {F₃ : Type*}

/-- **A puncture with mass meets every parallel function.** -/
theorem eq_zero_of_inner_puncture (hA : IsConnection A) {γ : functionFields e}
    (hd : gaugeEnd hA γ = 0) {Φ₃ : F₃ → functionFields e} {j : F₃ → ℍ[ℝ]}
    (hj : ∀ v : ℍ[ℝ], v.re = 0 → ∃ w, j w = v) {c : ℝ} (hc : c ≠ 0) {x₀ : M}
    (hpair : ∀ w, ⟪γ, Φ₃ w⟫ = c * ⟪(toPair γ.1).1 x₀, j w⟫) (h : ∀ w, ⟪γ, Φ₃ w⟫ = 0) :
    γ = 0 := by
  set f := (toPair γ.1).1
  obtain ⟨hf, hre, -⟩ := isSmoothPair_toPair γ.1
  have hpar : ∀ x a, covDeriv e A f a x = 0 := fun x a => by
    have h2 := toPair_gaugeEnd hA γ
    rw [hd] at h2
    exact (congrFun (congrFun h2 a) x).symm
  have h0 : f x₀ = 0 := by
    obtain ⟨w, hw⟩ := hj (f x₀) (hre x₀)
    have e1 := hpair w
    rw [h, hw, eq_comm, mul_eq_zero, inner_self_eq_zero] at e1
    exact e1.resolve_left hc
  have hall := eqOn_zero_of_covDeriv_eq_zero (e := e) hA isOpen_univ isPreconnected_univ
    (fun x _ => (hf x).mdifferentiableAt (by simp)) (fun x _ a => hpar x a) (mem_univ x₀) h0
  refine Subtype.ext (toPair_injective ?_)
  rw [Submodule.coe_zero, map_zero]
  exact Prod.ext (funext fun x => hall (mem_univ x)) (mem_functionFields.1 γ.2)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- At the trivial connection parallel functions are constant. -/
theorem exists_constantFields_eq {γ : functionFields e}
    (hd : gaugeEnd (e := e) (isConnection_trivial (M := M)) γ = 0) :
    ∃ v, constantFields e v = γ.1 := by
  set f := (toPair γ.1).1
  obtain ⟨hf, hre, -⟩ := isSmoothPair_toPair γ.1
  have hpar : covDeriv e 0 f = 0 := by
    have h2 := toPair_gaugeEnd (e := e) isConnection_trivial γ
    rw [hd] at h2
    exact h2.symm
  obtain ⟨x₀⟩ : Nonempty M := inferInstance
  refine ⟨![(f x₀).imI, (f x₀).imJ, (f x₀).imK], toPair_injective ?_⟩
  rw [toPair_constantFields]
  refine Prod.ext (funext fun x => ?_) (mem_functionFields.1 γ.2).symm
  have hv : imaginaryOfTuple ![(f x₀).imI, (f x₀).imJ, (f x₀).imK] = f x₀ := by
    ext
    · simpa using (hre x₀).symm
    all_goals simp
  exact eqOn_of_covDeriv_eq (e := e) (γ := fun _ => imaginaryOfTuple _) (γ' := f)
    isConnection_trivial isOpen_univ isPreconnected_univ
    (fun _ _ => mdifferentiableAt_const) (fun y _ => (hf y).mdifferentiableAt (by simp))
    (fun y _ a => by
      rw [congrFun (congrFun hpar a) y]
      simp [covDeriv, OrientedFrame.deriv, Manifold.frameDeriv, mfderiv_const, Ring.lie_def]
      exact add_zero 0) (mem_univ x₀) hv (mem_univ x)

end Fields

/-- **The block against the parallel extensions**: for minus the extensions it is minus the mass
times the identity. -/
theorem comp_parallel_eq_smul {V F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] {Φ₀ Φ₃ : F →ₗ[ℝ] V} {Ψ₃ : V →ₗ[ℝ] F}
    (hΨ : ∀ v f, ⟪Ψ₃ v, f⟫ = ⟪v, Φ₃ f⟫) {π : V →ₗ[ℝ] V} (hπ : ∀ a, π (Φ₀ a) = Φ₀ a) {c : ℝ}
    (hpair : ∀ a w, ⟪Φ₀ a, Φ₃ w⟫ = c * ⟪a, w⟫) :
    Ψ₃ ∘ₗ π ∘ₗ Φ₀ = c • LinearMap.id := by
  refine LinearMap.ext fun a => ext_inner_right ℝ fun w => ?_
  simp [hπ, hΨ, hpair, real_inner_smul_left]

namespace CollarLayers

variable [T2Space M] {g : ℕ} (C : CollarLayers o g) {e : OrientedFrame (-o)} {A : Form M}

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The tube over the disc is smooth. -/
theorem contMDiff_discTube :
    ContMDiff 𝓘(ℝ, ℝ × E2) (𝓡 3) ∞ fun s : ℝ × E2 => C.collar (C.disc s.2, s.1) :=
  C.isLocalDiffeomorph.contMDiff.comp ((C.isLocalDiffeomorph_disc.contMDiff.comp
    contDiff_snd.contMDiff).prodMk contDiff_fst.contMDiff)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] [T2Space M] in
/-- The tube over the disc is injective. -/
theorem injective_discTube :
    Function.Injective fun s : ℝ × E2 => C.collar (C.disc s.2, s.1) := fun _ _ h => by
  obtain ⟨h2, h1⟩ := Prod.ext_iff.1 (C.injective h)
  exact Prod.ext h1 (C.injective_disc h2)

/-- **The pairing at the puncture.**  A function which on the open tube is minus the divergence of
`ψ χ du dv ⊗ η`, for `ψ` rising from `0` to `1`, and zero off the closed tube pairs with a parallel
function to minus the mass of `χ` times the product at any point of the preconnected open set on
which both are parallel. -/
theorem inner_puncture (hA : IsConnection A) {U : Set M} (hU : IsOpen U) (hc : IsPreconnected U)
    {a₀ a₁ r : ℝ} (ha : a₀ ≤ a₁)
    (htube : ∀ s ∈ Icc a₀ a₁ ×ˢ closedBall (0 : E2) r, C.collar (C.disc s.2, s.1) ∈ U)
    {γ Φ : functionFields e} (hγ : ∀ x ∈ U, ∀ a, covDeriv e A (toPair γ.1).1 a x = 0)
    {b : Form M} (hb : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (b a))
    {η : M → ℍ[ℝ]} (hη : ∀ x ∈ U, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) η x)
    (hηp : ∀ x ∈ U, ∀ a, covDeriv e A η a x = 0)
    (heq : ∀ s ∈ Ioo a₀ a₁ ×ˢ ball (0 : E2) r,
      (toPair Φ.1).1 (C.collar (C.disc s.2, s.1)) = -covAdjoint e A b (C.collar (C.disc s.2, s.1)))
    (hsupp : ∀ x ∉ (fun s : ℝ × E2 => C.collar (C.disc s.2, s.1)) ''
      (Icc a₀ a₁ ×ˢ closedBall 0 r), (toPair Φ.1).1 x = 0)
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) (h0 : ψ a₀ = 0) (h1 : ψ a₁ = 1) {χ : E2 → ℝ}
    (h12 : ∀ s ∈ Ioo a₀ a₁ ×ˢ ball (0 : E2) r,
      ∑ a, layerMinor e (fun s : ℝ × E2 => C.collar (C.disc s.2, s.1)) s (layerVec 1) (layerVec 2) a
        • b a (C.collar (C.disc s.2, s.1)) = (ψ s.1 * χ s.2) • η (C.collar (C.disc s.2, s.1)))
    (h01 : ∀ s ∈ Ioo a₀ a₁ ×ˢ ball (0 : E2) r,
      ∑ a, layerMinor e (fun s : ℝ × E2 => C.collar (C.disc s.2, s.1)) s (layerVec 0) (layerVec 1) a
        • b a (C.collar (C.disc s.2, s.1)) = 0)
    (h02 : ∀ s ∈ Ioo a₀ a₁ ×ˢ ball (0 : E2) r,
      ∑ a, layerMinor e (fun s : ℝ × E2 => C.collar (C.disc s.2, s.1)) s (layerVec 0) (layerVec 2) a
        • b a (C.collar (C.disc s.2, s.1)) = 0)
    {x₀ : M} (hx₀ : x₀ ∈ U) :
    ⟪γ, Φ⟫ = -(∫ v in closedBall (0 : E2) r, χ v) * ⟪(toPair γ.1).1 x₀, η x₀⟫ := by
  set φ : ℝ × E2 → M := fun s => C.collar (C.disc s.2, s.1)
  set f := (toPair γ.1).1
  obtain ⟨hf, -, -⟩ := isSmoothPair_toPair γ.1
  obtain ⟨hΦ, -, -⟩ := isSmoothPair_toPair Φ.1
  set k := ⟪f x₀, η x₀⟫
  have h12' : ∀ s ∈ Ioo a₀ a₁ ×ˢ ball (0 : E2) r,
      ⟪f (φ s), ∑ a, layerMinor e φ s (layerVec 1) (layerVec 2) a • b a (φ s)⟫ =
        ψ s.1 * (χ s.2 * k) := fun s hs => by
    have hs' : φ s ∈ U := htube s (prod_mono Ioo_subset_Icc_self ball_subset_closedBall hs)
    rw [h12 s hs, real_inner_smul_right, inner_eq_inner_of_parallel hA hU hc
      (fun x _ => (hf x).mdifferentiableAt (by simp)) hη hγ hηp hs' hx₀]
    ring
  have h := integral_inner_covAdjoint_of_area (e := e) C.contMDiff_discTube hA hb hf ha
    C.injective_discTube.injOn (fun s _ => C.layerJacobian_disc_neg e s)
    (fun s hs => hγ _ (htube s hs)) (F := fun x => -(toPair Φ.1).1 x) hΦ.continuous.neg
    (fun s hs => by rw [heq s hs, neg_neg]) (fun x hx => by rw [hsupp x hx, neg_zero]) hψ
    (β := fun v => χ v * k) h12' h01 h02
  simp only [inner_neg_right, integral_neg, h0, h1, sub_zero, one_mul, integral_mul_const] at h
  rw [inner_functionFields_eq_integral]
  linear_combination -h

end CollarLayers

end FarTopology.InstantonClosed.Casson

end
