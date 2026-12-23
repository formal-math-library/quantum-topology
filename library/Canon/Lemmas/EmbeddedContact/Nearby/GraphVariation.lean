/-
The linearised equation of a holomorphic curve that is a graph over another one.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.GraphLinear
import Canon.Lemmas.EmbeddedContact.Nearby.OnlySolution
import Canon.Lemmas.FloerApplications.Taubes.Frames.FrameOperator
import Canon.Lemmas.FloerApplications.Taubes.Regularity.Carried
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# Variations of a graph

A holomorphic curve near an immersed one is the graph of a function, for another almost complex
structure.  A vector field along it is a function in the frame, up to vectors tangent to the graph.
If the field solves the linearised equation of the curve, then this function solves the linearised
equation of the graph.

## Main definitions

* `EmbeddedContact.graphQuotient`: the vectors at the points of a graph modulo tangent vectors.

## Main results

* `EmbeddedContact.IsNormalBox.contMDiffAt_graphQuotient`: smooth fields give smooth functions.
* `EmbeddedContact.IsNormalBox.surfaceOperator_graphQuotient`: **the linearised equation**.
-/

universe u

open Complex EmbeddedContact.Ends FarFloer.Taubes Filter Manifold Manifold3 Metric Set
open GaugeAnalysis (curveDeriv_mul_I)
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace EmbeddedContact

/-- The derivative of the equation for planes, at a plane that is a complex line. -/
theorem fderiv_planeTerm_eq {N : ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} {N' : ℂ →L[ℝ] ℂ × ℂ →L[ℝ] ℂ × ℂ}
    {w k a c : ℂ} (hN : HasFDerivAt N N' w) {L L' : ℂ →L[ℝ] ℂ} (h1 : (a, L a) + N w (1, L 1) = 0)
    (h2 : (0, L' a) + N w (0, L' 1) + N' k (1, L 1) = (c, L c)) :
    fderiv ℝ (fun q : ℂ × ℂ × ℂ => planeTerm (N q.1) q.2) (w, L 1, L I) (k, L' 1, L' I) =
      L' 1 + I * L' I := by
  have h3 : HasFDerivAt (fun q : ℂ × ℂ × ℂ => N q.1) (N'.comp (.fst ℝ ℂ (ℂ × ℂ))) (w, L 1, L I) :=
    HasFDerivAt.comp (f := Prod.fst) (w, L 1, L I) hN hasFDerivAt_fst
  have h4 : HasFDerivAt (fun q : ℂ × ℂ × ℂ => q.2.1)
      ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ))) (w, L 1, L I) :=
    ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ))).hasFDerivAt
  have h5 : HasFDerivAt (fun q : ℂ × ℂ × ℂ => q.2.2)
      ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ))) (w, L 1, L I) :=
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp (.snd ℝ ℂ (ℂ × ℂ))).hasFDerivAt
  have h6 := h3.clm_apply ((hasFDerivAt_const (1 : ℂ) (w, L 1, L I)).prodMk h4)
  have h7 := (ofRealCLM.comp reCLM).hasFDerivAt.comp (w, L 1, L I) h6.fst
  have h8 := (ofRealCLM.comp imCLM).hasFDerivAt.comp (w, L 1, L I) h6.fst
  have h9 := ((h4.add (h5.const_mul I)).add (((h6.snd.sub (h7.mul h4)).sub
    (h8.mul h5)).const_mul I)).fderiv
  have hL (L : ℂ →L[ℝ] ℂ) (h : ℂ) : L h = h.re * L 1 + h.im * L I := by
    have h1 : h = h.re • (1 : ℂ) + h.im • I := by simp
    conv_lhs => rw [h1, map_add, map_smul, map_smul]
    simp
  have h10 : N w (1, L 1) = -(a, L a) := eq_neg_of_add_eq_zero_right h1
  obtain ⟨h11, h12⟩ := Prod.ext_iff.1 h2
  simp only [Prod.fst_add, Prod.snd_add, zero_add] at h11 h12
  refine (DFunLike.congr_fun h9 (k, L' 1, L' I)).trans ?_
  have h13 := hL L c
  rw [← h11, add_re, add_im, ofReal_add, ofReal_add, h11] at h13
  simp [h10]
  linear_combination h12 + h13 - hL L' a

variable {M : Type u} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

section Definitions

variable (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
  (J : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x)
  (E : TangentBundle (𝓡 3) M → M) (v : Parametrisation M) (e : v.Domain → ℝ × Space)
  (Y f : v.Domain → ℂ)

/-- The complex number `c` for which the vector `w` at a point of the graph of `f` and the vector
of the normal disc with the coordinate `c` differ by a tangent vector of the graph. -/
def graphQuotient (z : v.Domain) : ℝ × Space →L[ℝ] ℂ :=
  let df : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z
  (ContinuousLinearMap.snd ℝ ℂ ℂ - df.comp (Y z • ContinuousLinearMap.fst ℝ ℂ ℂ)).comp
    (normalDeriv α J E v e Y z (f z)).inverse

end Definitions

variable {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {J J' : (x : M) → TangentSpace (𝓡 3) x →L[ℝ] TangentSpace (𝓡 3) x}
  {o : Manifold.Orientation (𝓡 3) M} {v u : Parametrisation M} {e : v.Domain → ℝ × Space}
  {E : TangentBundle (𝓡 3) M → M} {Y f : v.Domain → ℂ} {z : v.Domain} {r : ℝ} {x₀ : M}
  {κ : ℂ → v.Domain} {Ω : Set ℂ} {ζ : ℂ} {φ : v.Domain → u.Domain}
  {ξ : u.Domain → ℝ × Space} {σ : v.Domain → ℤˣ} {l : v.Domain → ℤ} {T : v.Domain → ℂ →L[ℝ] ℂ}
  {A : v.Domain → ℝ → ℂ →L[ℝ] ℂ}

/-- The vectors are multiples of the frame up to tangent vectors. -/
theorem exists_normalDeriv_graphQuotient_add
    (hG : MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 3))
      (fun q : v.Domain × ℂ => (constantMove α J E v e q.2).map q.1) (z, f z))
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z)
    (hD : (normalDeriv α J E v e Y z (f z)).IsInvertible) (w : ℝ × Space) :
    ∃ c, normalDeriv α J E v e Y z (f z) (0, graphQuotient α J E v e Y f z w) +
      curveDeriv (moved E v (frameSection α J v e f ())) z c = w := by
  set c := (normalDeriv α J E v e Y z (f z)).inverse w
  refine ⟨Y z * c.1, ?_⟩
  rw [curveDeriv_moved hG hf, ← map_add]
  refine Eq.trans (congrArg _ ?_) (hD.self_apply_inverse w)
  exact Prod.ext (zero_add _) (sub_add_cancel _ _)

/-- The function is smooth for a smooth vector field along the graph. -/
theorem IsNormalBox.contMDiffAt_graphQuotient [T1Space v.Domain]
    (h : IsNormalBox α J E v e Y r x₀ κ Ω) (hζ : ζ ∈ Ω)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior) (hfr : ‖f (κ ζ)‖ < r)
    (hφ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ v.interior) (hφu : MapsTo φ v.interior u.interior)
    (hu : ∀ z ∈ v.interior, u.map (φ z) = (constantMove α J E v e (f z)).map z)
    (hξ : IsSmoothAlong u ξ u.interior) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z => graphQuotient α J E v e Y f z (ξ (φ z))) (κ ζ) := by
  obtain ⟨β, hκ, -⟩ := h.exists_isCoordinate
  have hfκ := hκ.contDiffOn_comp hf
  set Ω' := Ω ∩ (fun ζ => f (κ ζ)) ⁻¹' ball 0 r
  have hΩ' : IsOpen Ω' := hfκ.continuousOn.isOpen_inter_preimage hκ.isOpen isOpen_ball
  have hζ' : ζ ∈ Ω' := ⟨hζ, mem_ball_zero_iff.2 hfr⟩
  have hx (ζ : ℂ) (hζ : ζ ∈ Ω') : (u.map (φ (κ ζ))).2 ∈ (extChartAt (𝓡 3) x₀).source := by
    rw [hu _ (hκ.mem_interior hζ.1)]
    exact h.mem_source hζ.1 (mem_ball_zero_iff.1 hζ.2)
  have h1 := contDiffOn_lineChange (v := u) (κ := fun ζ => φ (κ ζ)) hξ
    (hφ.comp (hκ.contMDiffOn.mono inter_subset_left) fun ζ hζ => hκ.mem_interior hζ.1)
    (fun ζ hζ => hφu (hκ.mem_interior hζ.1)) hx
  have h2 : ContDiffOn ℝ ∞ (fun ζ => (normalDerivInChart α J E v e Y x₀ (κ ζ) (f (κ ζ))).2.inverse)
      Ω' := h.isBoundedMap_inverse.contDiffOn.comp (f := fun ζ => (ζ, f (κ ζ)))
    (contDiffOn_id.prodMk (hfκ.mono inter_subset_left)) fun ζ hζ => hζ
  have h3 := h2.clm_apply h1
  have h4 : ContDiffOn ℝ ∞ (fderiv ℝ (f ∘ κ)) Ω' :=
    (hfκ.mono inter_subset_left).fderiv_of_isOpen hΩ' le_rfl
  have h5 : ContDiffOn ℝ ∞ (fun ζ => (conj (β ζ))⁻¹) Ω' :=
    (conjCLE.contDiff.comp_contDiffOn (hκ.contDiffOn.mono inter_subset_left)).inv fun ζ hζ =>
      (map_ne_zero conj).2 (hκ.ne_zero hζ.1)
  refine hκ.contMDiffAt hζ (ContDiffOn.contDiffAt (s := Ω') ?_ (hΩ'.mem_nhds hζ'))
  refine (h3.snd.sub (h4.clm_apply (h5.mul h3.fst))).congr fun ζ hζ => ?_
  have hr := mem_ball_zero_iff.1 hζ.2
  have hD := h.isInvertible_normalDeriv hζ.1 hr
  have h6 := (h.isBoundedMap.mapsTo (x := (ζ, f (κ ζ))) ⟨hζ.1, hζ.2⟩).2
  have h7 : (normalDeriv α J E v e Y (κ ζ) (f (κ ζ))).inverse (ξ (φ (κ ζ))) =
      (normalDerivInChart α J E v e Y x₀ (κ ζ) (f (κ ζ))).2.inverse
        (lineChange (u.map (φ (κ ζ))).2 x₀ (u.map (φ (κ ζ))).2 (ξ (φ (κ ζ)))) := by
    refine h6.injective (Eq.trans ?_ (h6.self_apply_inverse _).symm)
    rw [hu _ (hκ.mem_interior hζ.1)]
    exact congrArg (lineChange _ x₀ _) (hD.self_apply_inverse _)
  have h8 : HasFDerivAt (f ∘ κ) ((show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (κ ζ)).comp
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) κ ζ)) ζ :=
    (((hf.contMDiffAt (isOpen_punctured.mem_nhds (hκ.mem_interior hζ.1))).mdifferentiableAt
      (by simp)).hasMFDerivAt.comp ζ ((hκ.contMDiffOn.contMDiffAt
        (hκ.isOpen.mem_nhds hζ.1)).mdifferentiableAt (by simp)).hasMFDerivAt).hasFDerivAt
  have h9 (c : ℂ) : fderiv ℝ (f ∘ κ) ζ ((conj (β ζ))⁻¹ * c) =
      (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (κ ζ)) (Y (κ ζ) * c) := by
    rw [h8.fderiv]
    refine congrArg (show ℂ →L[ℝ] ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (κ ζ))
      ((hκ.mfderiv_apply hζ.1 _).trans ?_)
    have h10 : conj (β ζ) ≠ 0 := (map_ne_zero conj).2 (hκ.ne_zero hζ.1)
    field_simp
  rw [← h7, h9]
  rfl

omit [IsManifold (𝓡 3) ∞ M] in
/-- Where the reparametrised map is an immersion, the reparametrisation is a local
diffeomorphism. -/
theorem isLocalDiffeomorphAt_of_isCarried {w u : Parametrisation M} {φ : w.Domain → u.Domain}
    [T1Space w.Domain] [T1Space u.Domain] [IsManifold 𝓘(ℂ) ω w.Domain] [IsManifold 𝓘(ℂ) ω u.Domain]
    (hφ : IsCarried w u φ)
    (hu : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map u.interior)
    (hw : ∀ z ∈ w.interior, Function.Injective (curveDeriv w z)) {z : w.Domain}
    (hz : z ∈ w.interior) : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ z := by
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ?_
  · filter_upwards [isOpen_punctured.mem_nhds hz] with y hy
    exact hφ.contMDiffAt y ⟨hy, hw y hy⟩
  · exact ⟨fun a b hab => hw z hz ((hφ.curveDeriv_eq hu ⟨hz, hw z hz⟩ a).trans
      ((congrArg (curveDeriv u (φ z)) hab).trans (hφ.curveDeriv_eq hu ⟨hz, hw z hz⟩ b).symm)),
      hφ.surjective_mfderiv hu ⟨hz, hw z hz⟩⟩

/-- **The linearised equation of a graph.** -/
theorem IsNormalBox.surfaceOperator_graphQuotient (hα : IsContactForm o α)
    (hJ' : IsCompatibleStructure α J') (hv : IsFramedCurve α J v σ l e Y T A)
    (h : IsNormalBox α J E v e Y r x₀ κ Ω) (hζ : ζ ∈ Ω)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f v.interior) (hfr : ‖f (κ ζ)‖ < r)
    (hu : u.IsCurve α J') (hφ : IsCarried (moved E v (frameSection α J v e f ())) u φ)
    (hi : ∀ z ∈ v.interior,
      Function.Injective (curveDeriv (moved E v (frameSection α J v e f ())) z))
    (hξ : IsSmoothAlong u ξ u.interior)
    (h0 : ∀ c, normalPart α J' u (φ (κ ζ)) (linearisedEquation α J' u ξ (φ (κ ζ)) c) = 0) :
    let k := fun z => graphQuotient α J E v e Y f z (ξ (φ z))
    surfaceOperator v Y 0 k (κ ζ) = fderiv ℝ (graphTerm α J (complexStructure α J') E v e Y (κ ζ))
      (fieldJet Y f (κ ζ)) (fieldJet Y k (κ ζ)) := by
  intro k
  obtain ⟨-, hT2, -, hman, hvs, -⟩ := hv.isCurve
  obtain ⟨-, hT2', -, hman', hus, huJ, -⟩ := hu
  obtain ⟨β, hκ, -⟩ := h.exists_isCoordinate
  obtain ⟨Φ, hΦ, hΦs, hΦκ⟩ := hκ.exists_inverse hζ
  have hz := hκ.mem_interior hζ
  have hY := hv.isSurfaceField.ne_zero _ hz
  have hD := h.isInvertible_normalDeriv hζ hfr
  set w := moved E v (frameSection α J v e f ())
  have hwT : T1Space w.Domain := inferInstanceAs (T1Space v.Domain)
  have hwM : IsManifold 𝓘(ℂ) ω w.Domain := inferInstanceAs (IsManifold 𝓘(ℂ) ω v.Domain)
  have hl := isLocalDiffeomorphAt_of_isCarried hφ hus hi hz
  let ψ : u.Domain → v.Domain := hl.localInverse
  have hψs : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ (φ (κ ζ)) := hl.localInverse_contMDiffAt
  have hψy : ψ (φ (κ ζ)) = κ ζ := hl.localInverse_left_inv hl.localInverse_mem_target
  have hφψ : ∀ᶠ y in 𝓝 (φ (κ ζ)), φ (ψ y) = y := hl.localInverse_eventuallyEq_right
  have hψφ : ∀ᶠ z in 𝓝 (κ ζ), ψ (φ z) = z := hl.localInverse_eventuallyEq_left
  have hψc : Tendsto ψ (𝓝 (φ (κ ζ))) (𝓝 (κ ζ)) := by
    have h1 := hψs.continuousAt
    rwa [ContinuousAt, hψy] at h1
  -- the points near the given one
  have hnear : ∀ᶠ z in 𝓝 (κ ζ), ∃ ζ ∈ Ω, κ ζ = z ∧ ‖f z‖ < r := by
    have h1 := hΦs.continuousAt.eventually_mem (hΦ.symm ▸ hκ.isOpen.mem_nhds hζ)
    have h2 := (hf.contMDiffAt (isOpen_punctured.mem_nhds hz)).continuousAt.norm.eventually_lt_const
      hfr
    filter_upwards [h1, hΦκ, h2] with z h1 h2 h3
    exact ⟨Φ z, h1, h2, h3⟩
  have huψ : ∀ᶠ y in 𝓝 (φ (κ ζ)), u.map y = (constantMove α J E v e (f (ψ y))).map (ψ y) := by
    filter_upwards [hφψ, hψc.eventually (isOpen_punctured.mem_nhds hz)] with y h1 h2
    exact (congrArg u.map h1).symm.trans (hφ.map_apply _ h2)
  have hfd {z : v.Domain} (hz : z ∈ v.interior) : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z :=
    (hf.contMDiffAt (isOpen_punctured.mem_nhds hz)).mdifferentiableAt (by simp)
  have hk : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k (κ ζ) :=
    (h.contMDiffAt_graphQuotient hζ hf hfr (fun z hz => (hφ.contMDiffAt z
      ⟨hz, hi z hz⟩).contMDiffWithinAt) hφ.mapsTo hφ.map_apply hξ).mdifferentiableAt (by simp)
  set df : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (κ ζ)
  set dk : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) k (κ ζ)
  set dψ : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (φ (κ ζ))
  set dφ : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (κ ζ)
  have hdψ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ψ (φ (κ ζ)) dψ :=
    (hψs.mdifferentiableAt (by simp)).hasMFDerivAt
  have hdφ : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (κ ζ) dφ :=
    ((hφ.contMDiffAt _ ⟨hz, hi _ hz⟩).mdifferentiableAt (by simp)).hasMFDerivAt
  have h1 (a : ℂ) : dψ (dφ a) = a := DFunLike.congr_fun (hasMFDerivAt_unique
    ((hdψ.comp (κ ζ) hdφ).congr_of_eventuallyEq (hψφ.mono fun _ h => h.symm))
      (hasMFDerivAt_id (κ ζ))) a
  have h2 (b : ℂ) : dφ (dψ b) = b := by
    have h2 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (ψ (φ (κ ζ))) dφ := by
      rw [hψy]
      exact hdφ
    exact DFunLike.congr_fun (hasMFDerivAt_unique ((h2.comp _ hdψ).congr_of_eventuallyEq
      (hφψ.mono fun _ h => h.symm)) (hasMFDerivAt_id _)) b
  let η (y : u.Domain) : ℝ × Space := normalDeriv α J E v e Y (ψ y) (f (ψ y)) (0, k (ψ y))
  have h3 (c : ℂ) {a b : ℂ} := h.linearisedEquation_graph hα hJ' hvs hζ (huJ _ (hφ.mapsTo hz)) hψy
    hfr hdψ (hfd hz).hasMFDerivAt hk.hasMFDerivAt huψ (η := η) (.of_forall fun _ => rfl) c (a := a)
      (b := b)
  have hη : IsDifferentiableAlong u η (φ (κ ζ)) :=
    (h3 0 (a := 0) (b := 0) (by simp) (by simp)).1
  -- up to tangent vectors the section is a multiple of the frame
  have h4 : ∀ᶠ y in 𝓝 (φ (κ ζ)), ∃ c, ξ y + (-1 : ℝ) • η y = curveDeriv u y c := by
    filter_upwards [hφψ, hψc.eventually hnear] with y h4 ⟨ζ', hζ', h5, h6⟩
    have hz' : ψ y ∈ v.interior := h5 ▸ hκ.mem_interior hζ'
    obtain ⟨c, hc⟩ := exists_normalDeriv_graphQuotient_add (Y := Y)
      ((h5 ▸ h.contMDiffAt_constantMove hvs hζ' (h5.symm ▸ h6)).mdifferentiableAt (by simp))
      (hfd hz') (h5 ▸ h.isInvertible_normalDeriv hζ' (h5.symm ▸ h6)) (ξ y)
    have h7 : η y + curveDeriv w (ψ y) c = ξ y := by
      refine Eq.trans ?_ hc
      simp only [η, k, h4]
      rfl
    have h8 := hφ.curveDeriv_eq hus ⟨hz', hi _ hz'⟩ c
    rw [h4] at h8
    exact ⟨_, (by rw [← h7]; module : ξ y + (-1 : ℝ) • η y = curveDeriv w (ψ y) c).trans h8⟩
  have h5 (b : ℂ) : curveDeriv u (φ (κ ζ)) b = curveDeriv w (κ ζ) (dψ b) := by
    have h5 := hφ.curveDeriv_eq hus ⟨hz, hi _ hz⟩ (dψ b)
    rw [h5]
    exact congrArg (curveDeriv u (φ (κ ζ))) (h2 b).symm
  have h6 : Function.Injective (curveDeriv u (φ (κ ζ))) := fun a b hab => by
    rw [h5, h5] at hab
    rw [← h2 a, hi _ hz hab, h2]
  have h7 (c : ℂ) : normalPart α J' u (φ (κ ζ)) (linearisedEquation α J' u η (φ (κ ζ)) c) = 0 := by
    choose! Z hZ using fun y (h : ∃ c, ξ y + (-1 : ℝ) • η y = curveDeriv u y c) => h
    let ρ (y : u.Domain) : ℝ × Space := ξ y + (-1 : ℝ) • η y
    have hρ : IsDifferentiableAlong u ρ (φ (κ ζ)) :=
      (IsSmoothAlong.isDifferentiableAlong (isOpen_punctured.mem_nhds (hφ.mapsTo hz)) hξ).add
        (hη.smul mdifferentiableAt_const)
    have h7 := normalPart_linearisedEquation_eq_zero hα hJ' hus huJ (hφ.mapsTo hz) h6 (η := ρ)
      (Y := Z) (h4.mono fun y hy => hZ y hy)
      (((differentiableAt_fst (𝕜 := ℝ)).mdifferentiableAt
        (x := sectionInChart u ρ (φ (κ ζ)) (φ (κ ζ)))).comp _ hρ)
      (((differentiableAt_snd (𝕜 := ℝ)).mdifferentiableAt
        (x := sectionInChart u ρ (φ (κ ζ)) (φ (κ ζ)))).comp _ hρ) c
    have h8 : ξ = fun y => η y + ρ y := funext fun y => by
      simp only [ρ]
      module
    have h9 := h0 c
    rwa [h8, linearisedEquation_add hη hρ, map_add, h7, add_zero] at h9
  have h8 : dψ (I * (-I * dφ (Y (κ ζ)))) = Y (κ ζ) * 1 := by
    rw [← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul, h1, mul_one]
  obtain ⟨-, h9, h10⟩ := h3 _ (mul_div_cancel₀ _ hY).symm h8
  obtain ⟨b, hb⟩ := exists_add_curveDeriv (α := α) (J := J') (v := u) (z := φ (κ ζ))
    (linearisedEquation α J' u η (φ (κ ζ)) (-I * dφ (Y (κ ζ))))
  rw [h7, zero_add, h5] at hb
  have h11 : curveDeriv w (κ ζ) (dψ b) = normalDeriv α J E v e Y (κ ζ) (f (κ ζ))
      (dψ b / Y (κ ζ), df (Y (κ ζ) * (dψ b / Y (κ ζ)))) :=
    (congrArg (curveDeriv w (κ ζ)) (mul_div_cancel₀ _ hY).symm).trans (curveDeriv_moved
      ((h.contMDiffAt_constantMove hvs hζ hfr).mdifferentiableAt (by simp)) (hfd hz) _)
  have h12 := fderiv_planeTerm_eq (h.differentiableAt_normalStructure hα hJ' hζ hfr).hasFDerivAt
    (L := df.comp (Y (κ ζ) • ContinuousLinearMap.id ℝ ℂ))
    (L' := dk.comp (Y (κ ζ) • ContinuousLinearMap.id ℝ ℂ)) (c := dψ b / Y (κ ζ)) h10
    (hD.injective (h9.symm.trans (hb.trans h11)))
  obtain ⟨D, hD', h13⟩ := surfaceOperator_of_mem (X := Y) (T := 0) (f := k) hz
  have h14 (L : ℂ →L[ℝ] ℂ) : L.comp (Y (κ ζ) • ContinuousLinearMap.id ℝ ℂ) 1 = L (Y (κ ζ)) ∧
      L.comp (Y (κ ζ) • ContinuousLinearMap.id ℝ ℂ) I = L (I * Y (κ ζ)) :=
    ⟨congrArg L (mul_one _), congrArg L (mul_comm _ _)⟩
  rw [(h14 df).1, (h14 df).2, (h14 dk).1, (h14 dk).2] at h12
  rw [h13, hD']
  exact (add_zero _).trans h12.symm

end EmbeddedContact
