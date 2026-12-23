/-
The decomposition of closed pairs of fields on the pieces of a cut critical connection.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CutPieces
import Canon.InstantonFloer.Closed.Proofs.Casson.SideDecompose

/-!
# Decompositions on the pieces

The Hessian on forms is the linearised equation of the layers, so by the decomposition on the two
sides a pair of forms it kills on the two pieces is a velocity and a pair of based exact forms,
once the parallel extensions move the base point into the slab.  These are the two hypotheses of
the exactness of the cut complex.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_decomposition`: the decomposition.
-/

open Set Filter InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion Topology

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o o' : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o'} {F₀ F₁ : Type*}
  [AddCommGroup F₀] [Module ℝ F₀] [AddCommGroup F₁] [Module ℝ F₁]

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A parallel extension moves the base point of a decomposition. -/
theorem exists_based_of_parallel {A : Form M} (hA : IsConnection A)
    {val : functionFields e →ₗ[ℝ] F₀} {J : F₀ →ₗ[ℝ] F₁} {vel : F₁ →ₗ[ℝ] formFields e}
    {par : F₀ →ₗ[ℝ] functionFields e} (hval : ∀ c, val (par c) = c) {S : Set M}
    (hpar : ∀ c, ∀ x ∈ S, (gaugeEnd hA (par c)).1 x = (vel (J c)).1 x) {u : formFields e} {f : F₁}
    {γ : functionFields e} (h : ∀ x ∈ S, u.1 x = (gaugeEnd hA γ + vel f).1 x) :
    ∃ f' γ', val γ' = 0 ∧ ∀ x ∈ S, u.1 x = (gaugeEnd hA γ' + vel f').1 x := by
  refine ⟨f + J (val γ), γ - par (val γ), by simp [hval], fun x hx => ?_⟩
  rw [h x hx]
  simp only [map_sub, map_add, Submodule.coe_add, Submodule.coe_sub, FrameFields.coe_add,
    FrameFields.coe_sub, Pi.add_apply, Pi.sub_apply, hpar _ x hx]
  abel

namespace CollarLayers

variable {g N : ℕ} (C : CollarLayers o g) {T : Fin N → SU2Rep.TwistCurve g} {s : Fin N → ℝ}
  {P : PerturbationFamily e} {π : P.Element} {ν : Fin N → Form M → Form M}
  (hν : ∀ k B, IsConnection B →
    IsGradient e ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) B (ν k B))
  (hgrad : ∀ B, IsConnection B → ∀ a x, P.gradient π B a x = ∑ k, s k • ν k B a x)
include hν hgrad

/-- The derivative of the gradient is that of the layers with their times. -/
theorem gradientDeriv_eq_sum {A b : Form M} (hA : IsConnection A) (hb : IsConnection b)
    (a : Fin 3) (x : M) :
    P.gradientDeriv π A b a x = ∑ k, s k • derivAlong (ν k) 1 A b a x := by
  show _root_.deriv (fun r : ℝ => P.gradient π (A + r • b) a x) 0 = _
  rw [show (fun r : ℝ => P.gradient π (A + r • b) a x) =
    fun r => ∑ k, s k • ν k (A + r • b) a x from funext fun r => hgrad _ (hA.add (hb.smul r)) a x]
  exact (HasDerivAt.fun_sum fun k _ =>
    (IsLayer.hasDerivAt_derivAlong_gradient (hν k) hA hb a x).const_smul (s k)).deriv

/-- **The Hessian on forms is the linearised equation of the layers.** -/
theorem formHessian_apply_eq_zero_iff {A : Form M} (hA : IsConnection A) {u : formFields e}
    {x : M} : (formHessian P π hA u).1 x = 0 ↔ ∀ a, starCovCurl e A (toPair u.1).2 a x +
      ∑ k, s k • derivAlong (ν k) 1 A (toPair u.1).2 a x = 0 := by
  have h0 : (toPair u.1).1 = 0 := mem_formFields.1 u.2
  refine (formFields_apply_eq_iff (v := (0 : formFields e))).trans ?_
  rw [toPair_formHessian]
  refine forall_congr' fun a => ?_
  have hz : covDeriv e A (0 : M → ℍ[ℝ]) a x = 0 := by
    have hd : e.deriv a (0 : M → ℍ[ℝ]) x = 0 := by
      simp only [OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const]
      rfl
    rw [covDeriv, hd]
    simp [Ring.lie_def]
  simp only [hessian, extendedHessian, h0, Prod.snd_add, Pi.add_apply, hz, zero_add,
    C.gradientDeriv_eq_sum hν hgrad hA (isSmoothPair_toPair u.1).2.2 a x]
  rfl

variable {A : Form M} (hA : A ∈ criticalSet P π)
include hA

omit [T2Space M] [CompactSpace M] hν in
/-- A critical connection solves the equation of the layers everywhere. -/
private theorem layer_equation_of_mem_criticalSet (x : M) (a : Fin 3) :
    starCurvature e A a x + ∑ k, s k • ν k A a x = 0 := by
  rw [← hgrad A hA.1 a x]
  exact congrFun (congrFun hA.2 a) x

variable {val : functionFields e →ₗ[ℝ] F₀} {J : F₀ →ₗ[ℝ] F₁}
  {velU velV : F₁ →ₗ[ℝ] formFields e} {parU parV : F₀ →ₗ[ℝ] functionFields e}

/-- **Closed pairs are velocities up to based exact forms.**  On the first side with the collar
below `b` and on what is above `a`, a pair of forms killed by the Hessian is a velocity of the
two sides up to based exact forms, when the velocities take all periods where the connection is
flat, the sides move independently and the parallel extensions move them by conjugation. -/
theorem exists_decomposition {l a b : ℝ} (hl0 : 0 < l) (hl : l ≤ 1 / 2) (hlb : l ≤ b)
    (ha0 : 0 ≤ a) (ha : 2 * N - 1 / 2 ≤ a) (xU : C.below l) {ι : Type*} (pU : ι → Path xU xU)
    (hgenU : Subgroup.closure (range fun i =>
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (pU i))) = ⊤)
    (xV : C.above a) {κ : Type*} (pV : κ → Path xV xV)
    (hgenV : Subgroup.closure (range fun i =>
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (pV i))) = ⊤)
    (hvalU : ∀ c, val (parU c) = c) (hvalV : ∀ c, val (parV c) = c)
    (hparU : ∀ c, ∀ x ∈ C.below b, (gaugeEnd hA.1 (parU c)).1 x = (velU (J c)).1 x)
    (hparV : ∀ c, ∀ x ∈ C.above a, (gaugeEnd hA.1 (parV c)).1 x = (velV (J c)).1 x)
    (hsolU : ∀ f, ∀ x ∈ C.below b, (formHessian P π hA.1 (velU f)).1 x = 0)
    (hsolV : ∀ f, ∀ x ∈ C.above a, (formHessian P π hA.1 (velV f)).1 x = 0)
    (hsurjU : ∀ η : ι → ℍ[ℝ], (∀ i, (η i).re = 0) → ∃ f, ∀ i,
      period e A (toPair (velU f).1).2 ((pU i).map continuous_subtype_val) = η i)
    (hsurjV : ∀ η : κ → ℍ[ℝ], (∀ i, (η i).re = 0) → ∃ f, ∀ i,
      period e A (toPair (velV f).1).2 ((pV i).map continuous_subtype_val) = η i)
    (hsplit : ∀ f f', ∃ h, (∀ x ∈ C.below b, (velU h).1 x = (velU f).1 x) ∧
      ∀ x ∈ C.above a, (velV h).1 x = (velV f').1 x)
    (u v : formFields e) (hu : ∀ x ∈ C.below b, (formHessian P π hA.1 u).1 x = 0)
    (hv : ∀ x ∈ C.above a, (formHessian P π hA.1 v).1 x = 0) :
    ∃ γU γV f, val γU = 0 ∧ val γV = 0 ∧
      (∀ x ∈ C.below b, u.1 x = (gaugeEnd hA.1 γU + velU f).1 x) ∧
      ∀ x ∈ C.above a, v.1 x = (gaugeEnd hA.1 γV + velV f).1 x := by
  have : LocallyPathConnectedSpace M :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) M
  have : PathConnectedSpace ↥(C.below l) := isPathConnected_iff_pathConnectedSpace.1
    ((C.isOpen_below hl0).isConnected_iff_isPathConnected.1 (C.isConnected_below hl0))
  have : PathConnectedSpace ↥(C.above a) := isPathConnected_iff_pathConnectedSpace.1
    ((C.isOpen_above a).isConnected_iff_isPathConnected.1 (C.isConnected_above ha0))
  have hcrit := layer_equation_of_mem_criticalSet hgrad hA
  have hfield : ∀ {vel : F₁ →ₗ[ℝ] formFields e} {S : Set M} {w : formFields e} {f : F₁}
      {γ : M → ℍ[ℝ]} (hγ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ γ) (hre : ∀ x, (γ x).re = 0),
      (∀ x ∈ S, ∀ c, (toPair w.1).2 c x = (toPair (vel f).1).2 c x + covDeriv e A γ c x) →
      ∃ γ' : functionFields e, ∀ x ∈ S, w.1 x = (gaugeEnd hA.1 γ' + vel f).1 x :=
    fun {vel S w f γ} hγ hre h => by
      have hs : IsSmoothPair ((γ, 0) : Pair M) :=
        ⟨hγ, hre, fun _ => ⟨contMDiff_const, fun _ => rfl⟩⟩
      have hp := toPair_ofPair (e := e) _ hs
      refine ⟨⟨ofPair e _ hs, mem_functionFields.2 (congrArg Prod.snd hp)⟩, fun x hx => ?_⟩
      refine formFields_apply_eq_iff.2 fun c => ?_
      simp only [Submodule.coe_add, map_add, Prod.snd_add, Pi.add_apply, toPair_gaugeEnd,
        h x hx c]
      rw [hp, add_comm]
  obtain ⟨f, γ, hγ, hre, -, hdU⟩ := C.exists_eq_velocity_add_covDeriv_below T s hν hA.1
    hl0 hl hlb (fun x _ => hcrit x) xU pU hgenU (fun f => (toPair (velU f).1).2)
    (fun f => (isSmoothPair_toPair _).2.2)
    (fun f x hx => (C.formHessian_apply_eq_zero_iff hν hgrad hA.1).1 (hsolU f x hx)) hsurjU
    (isSmoothPair_toPair u.1).2.2
    (fun x hx => (C.formHessian_apply_eq_zero_iff hν hgrad hA.1).1 (hu x hx))
  obtain ⟨γ₁, h₁⟩ := hfield hγ hre hdU
  obtain ⟨f₁, γU, hU0, hU⟩ := exists_based_of_parallel hA.1 hvalU hparU h₁
  obtain ⟨f, γ, hγ, hre, -, hdV⟩ := C.exists_eq_velocity_add_covDeriv_above T s hν hA.1
    ha0 le_rfl ha (fun x _ => hcrit x) xV pV hgenV (fun f => (toPair (velV f).1).2)
    (fun f => (isSmoothPair_toPair _).2.2)
    (fun f x hx => (C.formHessian_apply_eq_zero_iff hν hgrad hA.1).1 (hsolV f x hx)) hsurjV
    (isSmoothPair_toPair v.1).2.2
    (fun x hx => (C.formHessian_apply_eq_zero_iff hν hgrad hA.1).1 (hv x hx))
  obtain ⟨γ₂, h₂⟩ := hfield hγ hre hdV
  obtain ⟨f₂, γV, hV0, hV⟩ := exists_based_of_parallel hA.1 hvalV hparV h₂
  obtain ⟨h, hh₁, hh₂⟩ := hsplit f₁ f₂
  refine ⟨γU, γV, h, hU0, hV0, fun x hx => ?_, fun x hx => ?_⟩
  · rw [hU x hx]
    simp [hh₁ x hx]
  · rw [hV x hx]
    simp [hh₂ x hx]

end CollarLayers

end FarTopology.InstantonClosed.Casson

end
