/-
Global forms from forms on the slab above the layers.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.CutPieces
import Canon.InstantonFloer.Closed.Proofs.Casson.FieldExtend
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FlatGluing
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.PeriodMap

/-!
# Forms on the slab in the cut complex

A linear family of forms on a slab of the collar above all layers, cut off inside it, gives
global forms which no layer sees, so that the Hessian takes them to their covariant curl.  Values,
curl and adjoint keep their continuity in parameter and point, and forms told apart by their
periods on loops of the slab stay apart modulo based exact forms.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_slabFields`: the global forms.
* `FarTopology.InstantonClosed.Casson.eq_zero_of_periods`: their periods tell them apart.
-/

open Set Metric Module Filter Topology InstantonFloer.Closed
open scoped Manifold ContDiff Quaternion RealInnerProductSpace

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed.Casson

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o o' : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o'} {Q : Type*} [TopologicalSpace Q]

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The values of forms are continuous when their components are. -/
theorem continuous_formFields_values {b : Q → formFields e}
    (h : ∀ a, Continuous fun p : Q × M => (toPair (b p.1).1).2 a p.2) :
    Continuous fun p : Q × M => (b p.1).1 p.2 := by
  refine continuous_induced_rng.2 ?_
  have hk : ∀ k : Fin 4, Continuous fun p : Q × M => ((b p.1).1 p.2).1 k :=
    Fin.cases (continuous_const (y := (0 : ℍ[ℝ])).congr fun p =>
      (congrFun (mem_formFields.1 (b p.1).2) p.2).symm) h
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi hk)

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- The values of functions are continuous when their component is. -/
theorem continuous_functionFields_values {γ : Q → functionFields e}
    (h : Continuous fun p : Q × M => (toPair (γ p.1).1).1 p.2) :
    Continuous fun p : Q × M => (γ p.1).1 p.2 := by
  refine continuous_induced_rng.2 ?_
  have hk : ∀ k : Fin 4, Continuous fun p : Q × M => ((γ p.1).1 p.2).1 k :=
    Fin.cases h fun a => continuous_const (y := (0 : ℍ[ℝ])).congr fun p =>
      (congrFun (congrFun (mem_functionFields.1 (γ p.1).2) a) p.2).symm
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi hk)

omit [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M] in
/-- **Forms told apart by periods** are based exact only if they are zero. -/
theorem eq_zero_of_periods {A : Form M} (hA : IsConnection A) {S : Set M} (hS : IsOpen S)
    {ι F : Type*} [Zero F] {x₀ : M} (p : ι → Path x₀ x₀) (hp : ∀ i t, p i t ∈ S)
    (cut : F → formFields e) {w : F → Form M}
    (heq : ∀ z, ∀ x ∈ S, ∀ a, (toPair (cut z).1).2 a x = w z a x)
    (hinj : ∀ z, (∀ i, period e A (w z) (p i) = 0) → z = 0) {z : F} {γ : functionFields e}
    (h0 : (toPair γ.1).1 x₀ = 0) (h : ∀ x ∈ S, (gaugeEnd hA γ).1 x = (cut z).1 x) : z = 0 :=
  hinj z fun i => period_eq_zero_of_isPrimitiveOn hA hS (ψ := (toPair γ.1).1)
    (fun x hx => ⟨(isSmoothPair_toPair γ.1).1 x, (isSmoothPair_toPair γ.1).2.1 x, fun a =>
      ((gaugeEnd_apply_eq_iff hA).1 (h x hx) a).trans (heq z x hx a)⟩) (hp i) h0

namespace CollarLayers

variable {g N : ℕ} (C : CollarLayers o g)

omit [MeasurableSpace M] [BorelSpace M] [CompactSpace M] in
/-- **A profile of the height**: a smooth function which on the collar is a given function of the
height with support in an interval, and is supported in the collar over it. -/
theorem exists_heightProfile {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) {a b : ℝ}
    (hsupp : Function.support ψ ⊆ Icc a b) :
    ∃ χ : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ ∧ (∀ p t, χ (C.collar (p, t)) = ψ t) ∧
      tsupport χ ⊆ C.heights (Icc a b) := by
  classical
  set χ := Function.extend C.collar (fun z => ψ z.2) 0
  have hK : IsClosed (C.heights (Icc a b)) :=
    ((isCompact_univ.prod isCompact_Icc).image C.isLocalDiffeomorph.contMDiff.continuous).isClosed
  have hval : ∀ p t, χ (C.collar (p, t)) = ψ t := fun p t =>
    C.injective.extend_apply _ _ (p, t)
  have hzero : ∀ x ∉ C.heights (Icc a b), χ x = 0 := fun x hx => by
    by_cases hr : x ∈ range C.collar
    · obtain ⟨⟨p, t⟩, rfl⟩ := hr
      rw [hval]
      by_contra h
      exact hx (C.collar_mem_heights.2 (hsupp h))
    · exact Function.extend_apply' _ _ _ hr
  refine ⟨χ, fun x => ?_, hval,
    closure_minimal (fun x hx => by_contra fun h => hx (hzero x h)) hK⟩
  by_cases hr : x ∈ range C.collar
  · obtain ⟨z, rfl⟩ := hr
    have hz := C.isLocalDiffeomorph z
    refine ((hψ.contMDiff.comp contMDiff_snd).contMDiffAt.comp (C.collar z)
      hz.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hz.localInverse_eventuallyEq_right] with y hy
    rw [show χ y = χ (C.collar (hz.localInverse y)) from congrArg χ hy.symm]
    exact C.injective.extend_apply _ _ _
  · refine contMDiffAt_const.congr_of_eventuallyEq
      (mem_of_superset (hK.isOpen_compl.mem_nhds fun h => hr (image_subset_range _ _ h))
        fun y hy => hzero y hy)

variable {T : Fin N → SU2Rep.TwistCurve g}
  {P : PerturbationFamily e} {π : Q → P.Element} {s : Q → Fin N → ℝ}
  {ν : Fin N → Form M → Form M}
  (hν : ∀ k B, IsConnection B →
    IsGradient e ((C.isLayer_layerMap e (T k) (layerHeight k)).datum.eval e) B (ν k B))
  (hgrad : ∀ q B, IsConnection B → ∀ a x, P.gradient (π q) B a x = ∑ k, s q k • ν k B a x)
include hν hgrad

/-- **Global forms from forms on the slab**: equal to them near the smaller slab, with the Hessian
their covariant curl there, and continuous with them in parameter and point. -/
theorem exists_slabFields {A : Q → Form M} (hA : ∀ q, IsConnection (A q))
    (hAc : ∀ a, Continuous fun p : Q × M => A p.1 a p.2) {a₁ a b b₁ : ℝ}
    (ha₁ : 2 * N - 1 / 2 ≤ a₁) {χ : M → ℝ} (hχ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ χ)
    (hone : ∀ x ∈ C.heights (Icc a b), χ =ᶠ[𝓝 x] fun _ => 1)
    (hsupp : tsupport χ ⊆ C.heights (Ioo a₁ b₁)) {F : Type*} [AddCommGroup F]
    [Module ℝ F] (w : Q → F →ₗ[ℝ] Form M)
    (hs : ∀ q z c, ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (w q z c) (C.heights (Ioo a₁ b₁)))
    (hre : ∀ q z c, ∀ x ∈ C.heights (Ioo a₁ b₁), (w q z c x).re = 0)
    (hc : ∀ z c, ContinuousOn (fun p : Q × M => w p.1 z c p.2) (univ ×ˢ C.heights (Ioo a₁ b₁)))
    (hd : ∀ z c i, ContinuousOn (fun p : Q × M => e.deriv i (w p.1 z c) p.2)
      (univ ×ˢ C.heights (Ioo a₁ b₁))) :
    ∃ cut : Q → F →ₗ[ℝ] formFields e,
      (∀ q z c x, (toPair (cut q z).1).2 c x = χ x • w q z c x) ∧
      (∀ q z, ∀ x ∈ C.heights (Icc a b),
        (∀ c, (toPair (cut q z).1).2 c x = w q z c x) ∧
        (∀ c, (toPair (formHessian P (π q) (hA q) (cut q z)).1).2 c x =
          starCovCurl e (A q) (w q z) c x) ∧
        (toPair (gaugeAdjoint (hA q) (cut q z)).1).1 x = covAdjoint e (A q) (w q z) x) ∧
      (∀ z, Continuous fun p : Q × M => (cut p.1 z).1 p.2) ∧
      (∀ z, Continuous fun p : Q × M => (formHessian P (π p.1) (hA p.1) (cut p.1 z)).1 p.2) ∧
      ∀ z, Continuous fun p : Q × M => (gaugeAdjoint (hA p.1) (cut p.1 z)).1 p.2 := by
  set O := C.heights (Ioo a₁ b₁)
  have hO : IsOpen O := C.isOpen_heights isOpen_Ioo
  have hb : ∀ q z, IsConnection (fun c x => χ x • w q z c x : Form M) := fun q z c =>
    ⟨contMDiff_cutoff_smul hχ hO hsupp (hs q z c), fun x => by
      by_cases hx : x ∈ O
      · simp [hre q z c x hx]
      · simp [image_eq_zero_of_notMem_tsupport fun h => hx (hsupp h)]⟩
  let cut : Q → F →ₗ[ℝ] formFields e := fun q =>
    { toFun := fun z => toFormFields e _ (hb q z)
      map_add' := fun y z => formFields_ext (by
        simp only [Submodule.coe_add, map_add, toPair_toFormFields, Prod.snd_add]
        exact funext fun c => funext fun x => smul_add (χ x) _ _)
      map_smul' := fun r z => formFields_ext (by
        simp only [SetLike.val_smul, map_smul, toPair_toFormFields, Prod.smul_snd, RingHom.id_apply]
        exact funext fun c => funext fun x => smul_comm (χ x) r _) }
  have hE : ∀ q z, (toPair (cut q z).1).2 = fun c x => χ x • w q z c x := fun q z =>
    congrArg Prod.snd (toPair_toFormFields _ (hb q z))
  -- no layer sees the cut-off forms
  have hP : ∀ q z c x, (toPair (formHessian P (π q) (hA q) (cut q z)).1).2 c x =
      starCovCurl e (A q) (toPair (cut q z).1).2 c x := fun q z c x => by
    have h0 : (toPair (cut q z).1).1 = 0 := mem_formFields.1 (cut q z).2
    have hgd : P.gradientDeriv (π q) (A q) (toPair (cut q z).1).2 c x = 0 :=
      C.gradientDeriv_eq_zero hν (hgrad q) (hA q) (isSmoothPair_toPair _).2.2
        (fun k t ht _ r c' => by
          rw [hE]
          show χ _ • _ = 0
          rw [image_eq_zero_of_notMem_tsupport (f := χ) (fun h => ?_), zero_smul]
          obtain ⟨p, σ, hpσ, hσ⟩ := C.exists_height_of_mem e _ _
            (⟨(t.1 + r, t.2), ⟨mem_univ _, mem_closedBall_zero_iff.2 ht⟩, rfl⟩ :
              _ ∈ C.layerMap e (T k) (layerHeight k) '' (univ ×ˢ closedBall 0 (1 / 2)))
          rw [hpσ] at h
          have h' := (C.collar_mem_heights.1 (hsupp h)).1
          have : ((k : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast k.2
          simp only [layerHeight] at hσ
          linarith [hσ.2]) c
    have hz : covDeriv e (A q) (0 : M → ℍ[ℝ]) c x = 0 := by
      have hd' : e.deriv c (0 : M → ℍ[ℝ]) x = 0 := by
        simp only [OrientedFrame.deriv, Manifold.frameDeriv, Pi.zero_def, mfderiv_const]
        rfl
      rw [covDeriv, hd']
      simp [Ring.lie_def]
    rw [toPair_formHessian]
    simp only [hessian, extendedHessian, h0, Prod.snd_add, Pi.add_apply, hgd, add_zero, hz,
      zero_add]
  have hev : ∀ q z, ∀ x ∈ C.heights (Icc a b), ∀ c,
      (toPair (cut q z).1).2 c =ᶠ[𝓝 x] w q z c := fun q z x hx c =>
    (hone x hx).mono fun y hy => by simp [hE, hy]
  have hval : ∀ z c, Continuous fun p : Q × M => (toPair (cut p.1 z).1).2 c p.2 := fun z c => by
    simp only [hE]
    exact continuous_cutoff_smul (w := fun q => w q z c) hχ.continuous hO hsupp (hc z c)
  have hder : ∀ z c i, Continuous fun p : Q × M => e.deriv i ((toPair (cut p.1 z).1).2 c) p.2 :=
    fun z c i => by
      simp only [hE]
      exact continuous_deriv_cutoff_smul e hχ hO hsupp (fun q => hs q z c) i (hc z c) (hd z c i)
  have hs' : ∀ i j k, Continuous (Manifold.structureFunction e.isFrame i j k) := fun i j k =>
    (Manifold.contMDiff_structureFunction e.isFrame i j k).continuous
  have hdiv : ∀ c, Continuous (Manifold.frameDivergence e.isFrame c) := fun c =>
    Manifold.continuous_frameDivergence e.isFrame c
  refine ⟨cut, fun q z c x => congrFun (congrFun (hE q z) c) x,
    fun q z x hx => ⟨fun c => (hev q z x hx c).eq_of_nhds, fun c => ?_, ?_⟩,
    fun z => continuous_formFields_values (b := fun q => cut q z) (hval z),
    fun z => continuous_formFields_values
      (b := fun q => formHessian P (π q) (hA q) (cut q z)) fun c => ?_,
    fun z => continuous_functionFields_values (γ := fun q => gaugeAdjoint (hA q) (cut q z)) ?_⟩
  · rw [hP]
    simp only [starCovCurl, deriv_congr_germ e _ (hev q z x hx _),
      fun c => (hev q z x hx c).eq_of_nhds]
  · rw [toPair_gaugeAdjoint]
    simp only [covAdjoint, deriv_congr_germ e _ (hev q z x hx _),
      fun c => (hev q z x hx c).eq_of_nhds]
  · simp only [hP, starCovCurl, Ring.lie_def]
    exact (((((hder z _ _).sub (hder z _ _)).sub
      (continuous_finsetSum _ fun k _ => ((hs' _ _ k).comp continuous_snd).smul (hval z k))).add
      (((hAc _).mul (hval z _)).sub ((hval z _).mul (hAc _)))).sub
      (((hAc _).mul (hval z _)).sub ((hval z _).mul (hAc _))))
  · simp only [toPair_gaugeAdjoint, covAdjoint, Ring.lie_def]
    exact (continuous_finsetSum _ fun c _ => ((hder z c c).add
      (((hdiv c).comp continuous_snd).smul (hval z c))).add
      (((hAc c).mul (hval z c)).sub ((hval z c).mul (hAc c)))).neg

end CollarLayers

end FarTopology.InstantonClosed.Casson

end
