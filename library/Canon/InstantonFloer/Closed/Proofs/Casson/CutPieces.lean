/-
The pieces of a layer critical connection cut above the layers.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarSides
import Canon.InstantonFloer.Closed.Proofs.Casson.CutAssembly
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerLinear
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.TwistedPoincare

/-!
# The pieces of a layer critical connection

The first side with the collar below a height above all layers and what is above a smaller such
height cover the manifold and meet in a connected slab of the collar.  Where the gradient of a
perturbation is that of the layers with times the Hessian on forms is local on each of them, as a
loop of a layer stays in the first, and on the slab it is the covariant curl.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.below_union_above`,
  `FarTopology.InstantonClosed.Casson.CollarLayers.below_inter_above`: the cover and the slab.
* `FarTopology.InstantonClosed.Casson.CollarLayers.isLocalOn_formHessian_below`,
  `FarTopology.InstantonClosed.Casson.CollarLayers.isLocalOn_formHessian_above`: locality.
* `FarTopology.InstantonClosed.Casson.eq_zero_of_gaugeEnd_eq_zero`: based parallel functions.
-/

open Set Metric Module Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o o' : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o'}

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- Two forms agree at a point when their components do. -/
theorem formFields_apply_eq_iff {u v : formFields e} {x : M} :
    u.1 x = v.1 x ↔ ∀ a, (toPair u.1).2 a x = (toPair v.1).2 a x := by
  refine ⟨fun h a => congrArg (fun w : imaginaryValues => w.1 a.succ) h,
    fun h => Subtype.ext (PiLp.ext (Fin.cases ?_ h))⟩
  exact (congrFun (mem_formFields.1 u.2) x).trans (congrFun (mem_formFields.1 v.2) x).symm

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- A function vanishes at a point when its value does. -/
theorem functionFields_apply_eq_zero_iff {u : functionFields e} {x : M} :
    u.1 x = 0 ↔ (toPair u.1).1 x = 0 := by
  refine ⟨fun h => congrArg (fun w : imaginaryValues => w.1 0) h,
    fun h => Subtype.ext (PiLp.ext (Fin.cases h fun a => ?_))⟩
  exact congrFun (congrFun (mem_functionFields.1 u.2) a) x

variable {A : Form M}

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The gauge action at a point is the covariant derivative. -/
theorem gaugeEnd_apply_eq_iff (hA : IsConnection A) {γ : functionFields e} {b : formFields e}
    {x : M} : (gaugeEnd hA γ).1 x = b.1 x ↔
      ∀ a, covDeriv e A (toPair γ.1).1 a x = (toPair b.1).2 a x := by
  rw [formFields_apply_eq_iff, toPair_gaugeEnd]

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- **Based parallel functions vanish** on a preconnected open set. -/
theorem eq_zero_of_gaugeEnd_eq_zero [T2Space M] (hA : IsConnection A) {U : Set M} (hU : IsOpen U)
    (hc : IsPreconnected U) {γ : functionFields e}
    (hγ : ∀ x ∈ U, (gaugeEnd hA γ).1 x = 0) {x₀ : M} (hx₀ : x₀ ∈ U)
    (h0 : (toPair γ.1).1 x₀ = 0) : ∀ x ∈ U, γ.1 x = 0 := fun x hx =>
  functionFields_apply_eq_zero_iff.2 <| eqOn_zero_of_covDeriv_eq_zero (e := e) hA hU hc
    (fun y _ => ((isSmoothPair_toPair γ.1).1 y).mdifferentiableAt (by simp))
    (fun y hy a => ((gaugeEnd_apply_eq_iff hA (b := 0)).1 (hγ y hy) a).trans (by simp))
    hx₀ h0 hx

namespace CollarLayers

variable {g : ℕ} (C : CollarLayers o g) {a b : ℝ}

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The two pieces cover. -/
theorem below_union_above (hab : a < b) : C.below b ∪ C.above a = univ := by
  refine eq_univ_of_forall fun x => or_iff_not_imp_right.2 fun hx => ?_
  rcases not_not.1 hx with hU | hc
  · exact Or.inl hU
  · obtain ⟨⟨p, h⟩, ⟨-, hh⟩, rfl⟩ := hc
    exact Or.inr (C.collar_mem_heights.2 (hh.2.trans_lt hab))

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- They meet in the slab. -/
theorem below_inter_above (ha : 0 ≤ a) :
    C.below b ∩ C.above a = C.heights (Ioo a b) := by
  refine Subset.antisymm (fun x hx => ?_) ?_
  · rcases hx.1 with hU | ⟨⟨p, h⟩, ⟨-, hh⟩, rfl⟩
    · exact absurd (Or.inl hU) hx.2
    · exact C.collar_mem_heights.2 ⟨(C.collar_mem_above ha).1 hx.2, hh⟩
  · rintro _ ⟨⟨p, h⟩, ⟨-, hh⟩, rfl⟩
    exact ⟨Or.inr (C.collar_mem_heights.2 hh.2), (C.collar_mem_above ha).2 hh.1⟩

variable {N : ℕ} (T : Fin N → SU2Rep.TwistCurve g)

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The discs of the layers are below a height above all of them. -/
theorem layer_subset_below (hb : 2 * N - 1 / 2 < b) (k : Fin N) :
    C.layerMap e (T k) (layerHeight k) '' (univ ×ˢ closedBall 0 (1 / 2)) ⊆ C.below b :=
  fun _ hx => by
    obtain ⟨p, h, rfl, hh⟩ := C.exists_height_of_mem e _ _ hx
    refine Or.inr (C.collar_mem_heights.2 (hh.2.trans_lt ?_))
    have : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
    simp only [layerHeight]
    linarith

omit [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- They do not meet what is above such a height. -/
theorem disjoint_layer_above (ha : 2 * N - 1 / 2 ≤ a) (k : Fin N) :
    Disjoint (C.layerMap e (T k) (layerHeight k) '' (univ ×ˢ closedBall 0 (1 / 2)))
      (C.above a) := by
  refine Set.disjoint_left.2 fun x hx hxa => ?_
  obtain ⟨p, h, rfl, hh⟩ := C.exists_height_of_mem e _ _ hx
  have h0 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  have : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
  simp only [layerHeight] at hh
  have := (C.collar_mem_above (by linarith)).1 hxa
  linarith [hh.2]

variable [T2Space M] {T} {s : Fin N → ℝ} {P : PerturbationFamily e} {π : P.Element}
  {ν : Fin N → Form M → Form M}
  (hν : ∀ k B, IsConnection B →
    IsGradient e ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) B (ν k B))
  (hgrad : ∀ B, IsConnection B → ∀ a x, P.gradient π B a x = ∑ k, s k • ν k B a x)
include hν hgrad

/-- The derivative of the gradient vanishes at a point whose loop in its layer the form does not
see. -/
theorem gradientDeriv_eq_zero (hA : IsConnection A) {b : Form M} (hb : IsConnection b) {x : M}
    (hx : ∀ k t, ‖t.2‖ ≤ 1 / 2 → C.layerMap e (T k) (layerHeight k) t = x →
      ∀ r a, b a (C.layerMap e (T k) (layerHeight k) (t.1 + r, t.2)) = 0) (a : Fin 3) :
    P.gradientDeriv π A b a x = 0 := by
  have key : ∀ r : ℝ, ∀ k, ν k (A + r • b) a x = ν k A a x := fun r k => by
    have hr : IsConnection (A + r • b) := hA.add (hb.smul r)
    by_cases hk : x ∈ C.layerMap e (T k) (layerHeight k) '' (univ ×ˢ closedBall 0 (1 / 2))
    · obtain ⟨t, ⟨-, ht⟩, rfl⟩ := hk
      have ht' : ‖t.2‖ ≤ 1 / 2 := mem_closedBall_zero_iff.1 ht
      have hlt : ‖t.2‖ < 1 := ht'.trans_lt (by norm_num)
      rw [IsLayer.gradient_apply _ hr (hν k _ hr) hlt a,
        IsLayer.gradient_apply _ hA (hν k _ hA) hlt a,
        layerHolonomy_add_of_eq_zero
          (C.isLayer_layerMap e (T k) (layerHeight k)).contMDiff fun u => ?_]
      simp [layerPullback, hx k t ht' rfl u]
    · rw [IsLayer.gradient_eq_zero _ hr (hν k _ hr) hk a,
        IsLayer.gradient_eq_zero _ hA (hν k _ hA) hk a]
  show _root_.deriv (fun r : ℝ => P.gradient π (A + r • b) a x) 0 = 0
  rw [show (fun r : ℝ => P.gradient π (A + r • b) a x) = fun _ => ∑ k, s k • ν k A a x from
    funext fun r => by rw [hgrad _ (hA.add (hb.smul r))]; simp only [key r], deriv_const]

/-- **Off the layers the Hessian on forms is the covariant curl.** -/
theorem formHessian_apply_eq_iff (hA : IsConnection A) {u v : formFields e} {x : M}
    (hx : ∀ k : Fin N, x ∉ C.layerMap e (T k) (layerHeight k) '' (univ ×ˢ closedBall 0 (1 / 2))) :
    (formHessian P π hA u).1 x = v.1 x ↔
      ∀ a, starCovCurl e A (toPair u.1).2 a x = (toPair v.1).2 a x := by
  have hb := (isSmoothPair_toPair u.1).2.2
  have h0 : (toPair u.1).1 = 0 := mem_formFields.1 u.2
  rw [formFields_apply_eq_iff, toPair_formHessian]
  refine forall_congr' fun a => ?_
  simp only [hessian, extendedHessian, h0, Prod.snd_add, Pi.add_apply,
    C.gradientDeriv_eq_zero hν hgrad hA hb
      (fun k t ht he => absurd ⟨t, ⟨mem_univ _, mem_closedBall_zero_iff.2 ht⟩, he⟩ (hx k)) a,
    add_zero]
  have hz : covDeriv e A (0 : M → ℍ[ℝ]) a x = 0 := by
    have hd : e.deriv a (0 : M → ℍ[ℝ]) x = 0 := by
      simp only [OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const]
      rfl
    rw [covDeriv, hd]
    simp [Ring.lie_def]
  rw [hz, zero_add]

/-- The Hessian on forms is local on an open set in which or outside which each layer lies. -/
theorem isLocalOn_formHessian_of_layers (hA : IsConnection A) {S : Set M} (hS : IsOpen S)
    (hlay : ∀ k : Fin N,
      C.layerMap e (T k) (layerHeight k) '' (univ ×ˢ closedBall 0 (1 / 2)) ⊆ S ∨
        Disjoint (C.layerMap e (T k) (layerHeight k) '' (univ ×ˢ closedBall 0 (1 / 2))) S) :
    IsLocalOn (formHessian P π hA) S :=
  isLocalOn_formHessian P π hA hS fun b hb h0 x hx a =>
    C.gradientDeriv_eq_zero hν hgrad hA hb (fun k t ht he r a' => by
      have hm : ∀ r, C.layerMap e (T k) (layerHeight k) (t.1 + r, t.2) ∈
          C.layerMap e (T k) (layerHeight k) '' (univ ×ˢ closedBall 0 (1 / 2)) := fun r =>
        ⟨(t.1 + r, t.2), ⟨mem_univ _, mem_closedBall_zero_iff.2 ht⟩, rfl⟩
      rcases hlay k with h | h
      · exact h0 _ (h (hm r)) a'
      · have h1 := hm 0
        rw [add_zero, he] at h1
        exact absurd hx (Set.disjoint_left.1 h h1)) a

/-- **Locality below**: on the first side with the collar below a height above all layers. -/
theorem isLocalOn_formHessian_below (hA : IsConnection A) (hb0 : 0 < b)
    (hb : 2 * N - 1 / 2 < b) : IsLocalOn (formHessian P π hA) (C.below b) :=
  C.isLocalOn_formHessian_of_layers hν hgrad hA (C.isOpen_below hb0)
    fun k => Or.inl (C.layer_subset_below T hb k)

/-- **Locality above**: on what is above such a height. -/
theorem isLocalOn_formHessian_above (hA : IsConnection A) (ha : 2 * N - 1 / 2 ≤ a) :
    IsLocalOn (formHessian P π hA) (C.above a) :=
  C.isLocalOn_formHessian_of_layers hν hgrad hA (C.isOpen_above a)
    fun k => Or.inr (C.disjoint_layer_above T ha k)

end CollarLayers

end FarTopology.InstantonClosed.Casson

end
