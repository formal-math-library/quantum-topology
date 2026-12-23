/-
Boxes at the saddles of index two in every universe.
-/
import Canon.Bridge.Proofs.Morse.Boxes
import Canon.Lemmas.Manifold.HomeomorphPullbackMFDeriv
import Canon.Manifold.Orientation.Pullback
import Mathlib.Topology.Instances.Shrink
import Mathlib.Logic.Small.Basic

/-!
# Boxes at the saddles of index two in every universe

A compact Hausdorff manifold has a basis with countably many sets, so it is homeomorphic to a
space in the lowest universe.  Handle orders pull back along such a homeomorphism, and boxes are
pushed forward.

## Main results

* `Manifold.IsHandleOrdered.comp_homeomorph`
* `Manifold.exists_flowBoxes_of_isHandleOrdered_anyUniverse`
-/

noncomputable section

open Filter Set Metric Bundle
open scoped Manifold ContDiff Topology

namespace Manifold

universe u

/-- A compact Hausdorff manifold is small. -/
theorem small_of_compact_chartedSpace {n : ℕ} (M : Type u) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] : Small.{0} M := by
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin n)) M
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis M
  have := hBc.to_subtype
  have : Small.{0} B := Countable.toSmall _
  refine small_of_injective (f := fun (x : M) (U : B) => x ∈ (U : Set M)) fun x y hxy => ?_
  by_contra hne
  obtain ⟨V, hV, hxV, hsub⟩ :=
    hB.exists_subset_of_mem_open (show x ∈ ({y}ᶜ : Set M) from hne) isOpen_compl_singleton
  exact hsub ((congrFun hxy ⟨V, hV⟩).mp hxV) rfl

variable {M : Type*} [TopologicalSpace M] {M' : Type*} [TopologicalSpace M'] (e : M' ≃ₜ M)
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M]

/-- A pseudo-gradient pulls back along a homeomorphism, with the charts pulled back. -/
theorem isPseudoGradient_comp_homeomorph {f : M → ℝ} {X : ∀ x : M, TangentSpace (𝓡 4) x}
    (h : Export.Manifold.IsPseudoGradient 4 f X) :
    letI := e.chartedSpacePullback (H := EuclideanSpace ℝ (Fin 4))
    haveI := e.isManifold_pullback (𝓡 4) ∞
    Export.Manifold.IsPseudoGradient 4 (f ∘ e) (fun x => X (e x)) ∧
      (∀ x, IsCriticalPoint (𝓡 4) (f ∘ e) x ↔ IsCriticalPoint (𝓡 4) f (e x)) ∧
      ∀ x, IsCriticalPoint (𝓡 4) f (e x) →
        morseIndexB (𝓡 4) (f ∘ e) x = morseIndexB (𝓡 4) f (e x) := by
  let _ := e.chartedSpacePullback (H := EuclideanSpace ℝ (Fin 4))
  have := e.isManifold_pullback (𝓡 4) ∞
  have hf := h.isMorseFunction.contMDiff
  let D := e.diffeomorphPullback (𝓡 4) ∞
  have hD : ∀ x, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ e x := D.isLocalDiffeomorph
  have hcrit : ∀ x, IsCriticalPoint (𝓡 4) (f ∘ e) x ↔ IsCriticalPoint (𝓡 4) f (e x) := fun x =>
    isCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hD x) (hf.mdifferentiable (by simp) _)
  have hint : ∀ x : M', (𝓡 4).IsInteriorPoint x := fun x =>
    BoundarylessManifold.isInteriorPoint
  refine ⟨⟨⟨hf.comp (e.contMDiff_pullback (𝓡 4) ∞), fun p hp => ?_⟩, ?_, fun x hx => ?_, ?_⟩,
    hcrit, fun x hx => morseIndex_comp_of_isLocalDiffeomorphAt (hD x) (hf _) hx (hint x)
      BoundarylessManifold.isInteriorPoint⟩
  · exact (isNondegenerateCriticalPoint_comp_iff_of_isLocalDiffeomorphAt (hD p)
      (.of_forall fun y => hf y) (hint p) BoundarylessManifold.isInteriorPoint).2
        (h.isMorseFunction.nondegenerate _ ((hcrit p).1 hp))
  · intro x₀
    have h1 := (contMDiffAt_totalSpace.1 (h.contMDiff_field (e x₀))).2
    refine contMDiffAt_totalSpace.2 ⟨contMDiffAt_id, ?_⟩
    refine (h1.comp x₀ (e.contMDiff_pullback (𝓡 4) ∞ x₀)).congr_of_eventuallyEq
      (.of_forall fun x => ?_)
    exact e.trivializationAt_pullback_snd (𝓡 4) x₀ x (X (e x))
  · have hx' : ¬ IsCriticalPoint (𝓡 4) f (e x) := fun hc => hx ((hcrit x).2 hc)
    have hd : MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℝ) ((f ∘ e) ∘ e.symm) (e x) := by
      simpa [Function.comp_def] using hf.mdifferentiable (by simp) (e x)
    have := e.mfderiv_comp_pullback (𝓡 4) 𝓘(ℝ, ℝ) (f ∘ e) x hd
    rw [show (f ∘ e) ∘ e.symm = f from funext fun y => by simp] at this
    exact (DFunLike.congr_fun this (X (e x))).symm ▸ h.pos (e x) hx'
  · intro p hp
    obtain ⟨χ, hχ, ε, hpe, hpz, hε, hform⟩ := h.normal_form (e p) ((hcrit p).1 hp)
    let χ' := e.toOpenPartialHomeomorph.trans χ
    have hs : ∀ x, x ∈ χ'.source ↔ e x ∈ χ.source := fun x => by simp [χ']
    have hχc : ContMDiffOn (𝓡 4) (𝓡 4) ∞ χ χ.source := contMDiffOn_of_mem_maximalAtlas hχ
    have hmem : χ' ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M' := by
      refine χ'.mem_maximalAtlas_of_contMDiffOn ?_ ?_
      · exact hχc.comp (e.contMDiff_pullback (𝓡 4) ∞).contMDiffOn fun x hx => (hs x).1 hx
      · have : ContMDiffOn (𝓡 4) (𝓡 4) ∞ (e.symm ∘ χ.symm) χ.target :=
          (e.contMDiff_pullback_symm (𝓡 4) ∞).comp_contMDiffOn
            (contMDiffOn_symm_of_mem_maximalAtlas hχ)
        simpa [χ'] using this
    refine ⟨χ', hmem, ε, (hs p).2 hpe, hpz, hε, fun x hx =>
      ⟨(hform (e x) ((hs x).1 hx)).1, ?_⟩⟩
    have hd : MDifferentiableAt (𝓡 4) (𝓡 4) (χ' ∘ e.symm) (e x) := by
      have : (χ' ∘ e.symm : M → _) = χ := funext fun y => by simp [χ']
      rw [this]
      exact (contMDiffAt_of_mem_maximalAtlas hχ ((hs x).1 hx)).mdifferentiableAt (by simp)
    have := e.mfderiv_comp_pullback (𝓡 4) (𝓡 4) χ' x hd
    rw [show (χ' ∘ e.symm : M → _) = χ from funext fun y => by simp [χ']] at this
    exact (DFunLike.congr_fun this (X (e x))).trans (hform (e x) ((hs x).1 hx)).2

/-- A handle order pulls back along a homeomorphism, with the charts pulled back. -/
theorem IsHandleOrdered.comp_homeomorph {f : M → ℝ} {X : ∀ x : M, TangentSpace (𝓡 4) x}
    {φ : ℝ → M → M} {a b : ℝ} (h : IsHandleOrdered f X φ a b) :
    letI := e.chartedSpacePullback (H := EuclideanSpace ℝ (Fin 4))
    haveI := e.isManifold_pullback (𝓡 4) ∞
    IsHandleOrdered (f ∘ e) (fun x => X (e x)) (fun t x => e.symm (φ t (e x))) a b ∧
      ∀ x, X (e x) = 0 → morseIndexB (𝓡 4) (f ∘ e) x = morseIndexB (𝓡 4) f (e x) := by
  let _ := e.chartedSpacePullback (H := EuclideanSpace ℝ (Fin 4))
  have := e.isManifold_pullback (𝓡 4) ∞
  obtain ⟨hpg, hc, hind⟩ := isPseudoGradient_comp_homeomorph e h.isPseudoGradient
  have hidx : ∀ x, X (e x) = 0 → morseIndexB (𝓡 4) (f ∘ e) x = morseIndexB (𝓡 4) f (e x) :=
    fun x hx => hind x <| by
      by_contra hn
      have := h.isPseudoGradient.pos _ hn
      rw [hx, map_zero] at this
      exact lt_irrefl _ this
  have hlim : ∀ (l : Filter ℝ) (x q : M'),
      Tendsto (fun t => e.symm (φ t (e x))) l (𝓝 q) ↔ Tendsto (fun t => φ t (e x)) l (𝓝 (e q)) :=
    fun l x q => by rw [e.isInducing.tendsto_nhds_iff]; simp [Function.comp_def]
  have hsy : ∀ (P : M → Prop) (p : M), P p → P (e (e.symm p)) := fun P p hp => by
    rwa [e.apply_symm_apply]
  have hzero : ∀ p, X p = 0 → X (e (e.symm p)) = 0 := hsy fun y => X y = 0
  have huniq : ∀ k, (∃! p, X p = 0 ∧ morseIndexB (𝓡 4) f p = k) →
      ∃! p, X (e p) = 0 ∧ morseIndexB (𝓡 4) (f ∘ e) p = k := fun k ⟨p, hp, hu⟩ =>
    ⟨e.symm p, ⟨hzero p hp.1,
      (hidx _ (hzero p hp.1)).trans (hsy (fun y => morseIndexB (𝓡 4) f y = k) p hp.2)⟩,
      fun q hq => e.injective ((hu (e q) ⟨hq.1, hidx q hq.1 ▸ hq.2⟩).trans
        (e.apply_symm_apply p).symm)⟩
  refine ⟨⟨hpg, fun x => by simp [h.flow_zero], fun x t => ?_, h.levels_lt,
    fun p hp q hq hpq => e.injective (h.injOn_zeros hp hq hpq),
    fun p hp hi => h.index_low (e p) hp (hidx p hp ▸ hi),
    fun p hp hi => h.index_middle (e p) hp (hidx p hp ▸ hi),
    fun p hp hi => h.index_high (e p) hp (hidx p hp ▸ hi),
    huniq 0 h.existsUnique_minimum, huniq 4 h.existsUnique_maximum,
    fun x q hq hi hne hl => ?_, fun x q hq hi hne hl => ?_⟩, hidx⟩
  · refine hasMFDerivWithinAt_univ.1 ((e.hasMFDerivWithinAt_pullback_iff (𝓡 4) 𝓘(ℝ, ℝ)).2 ?_)
    refine hasMFDerivWithinAt_univ.2 ?_
    have hfun : (e ∘ fun t => e.symm (φ t (e x))) = fun t => φ t (e x) :=
      funext fun t => e.apply_symm_apply _
    rw [hfun]
    exact hsy (fun y => HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 4) (fun t => φ t (e x)) t
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (X y : EuclideanSpace ℝ (Fin 4))))) _
      (h.isMIntegralCurve (e x) t)
  · obtain ⟨p, hp, hpi, hpl⟩ := h.branch_low (e x) (e q) hq (hidx q hq ▸ hi) (e.injective.ne hne)
      ((hlim _ x q).1 hl)
    exact ⟨e.symm p, hzero p hp,
      (hidx _ (hzero p hp)).trans ((congrArg _ (e.apply_symm_apply p)).trans hpi),
      (hlim _ x _).2 (by simpa using hpl)⟩
  · obtain ⟨p, hp, hpi, hpl⟩ := h.branch_high (e x) (e q) hq (hidx q hq ▸ hi) (e.injective.ne hne)
      ((hlim _ x q).1 hl)
    exact ⟨e.symm p, hzero p hp,
      (hidx _ (hzero p hp)).trans ((congrArg _ (e.apply_symm_apply p)).trans hpi),
      (hlim _ x _).2 (by simpa using hpl)⟩

/-- Handle orders have boxes at their zeros of index two, in every universe. -/
theorem exists_flowBoxes_of_isHandleOrdered_anyUniverse {M : Type*} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
    [IsManifold (𝓡 4) ∞ M]
    (o : Orientation (𝓡 4) M) {f : M → ℝ} {X : ∀ x : M, TangentSpace (𝓡 4) x} {φ : ℝ → M → M}
    {a b : ℝ} (h : IsHandleOrdered f X φ a b) {A : Set M} (hA : IsClosed A)
    (hdesc : ∀ p, X p = 0 → morseIndexB (𝓡 4) f p = 2 → ∀ x, x ≠ p →
      Tendsto (fun t => φ t x) atTop (𝓝 p) → ∃ t, f (φ t x) = a ∧ φ t x ∉ A) :
    ∃ (n : ℕ) (c : Fin n → ℂ × ℂ → M),
      (∀ i, IsFlowBox φ (c i)) ∧
      (Pairwise fun i j => Disjoint (c i '' ball 0 2) (c j '' ball 0 2)) ∧
      (∀ p, X p = 0 ∧ morseIndexB (𝓡 4) f p = 2 ↔ ∃ i, c i 0 = p) ∧
      (∀ i, ContinuousOn (c i) (closedBall 0 1 ×ˢ closedBall 0 2)) ∧
      (∀ i, ∀ u w : ℂ, ‖u‖ = 1 → ‖w‖ ≤ 2 →
        ∃ t, f (φ t (c i (u, w))) = a ∧ φ t (c i (u, w)) ∉ A) ∧
      (∀ i j, ∀ p ∈ sphere (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 2,
        ∀ p' ∈ sphere (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 2,
          ∀ t, φ t (c i p) = c j p' → i = j ∧ p = p') ∧
      (∀ i, ∀ y : ℂ, ‖y‖ < 2 → ∀ t q, X q = 0 → morseIndexB (𝓡 4) f q ≤ 1 →
        ¬ Tendsto (fun s => φ s (φ t (c i (0, y)))) atBot (𝓝 q)) ∧
      {x | ∃ q, X q = 0 ∧ morseIndexB (𝓡 4) f q ≤ 1 ∧ Tendsto (fun t => φ t x) atBot (𝓝 q)} ∪
          {x | ∃ i, ∃ y : ℂ, ‖y‖ < 2 ∧ ∃ t, φ t (c i (0, y)) = x} =
        {x | ∃ q, X q = 0 ∧ 3 ≤ morseIndexB (𝓡 4) f q ∧
          Tendsto (fun t => φ t x) atBot (𝓝 q)}ᶜ := by
  have : Small.{0} M := small_of_compact_chartedSpace (n := 4) M
  let e : Shrink.{0} M ≃ₜ M := (Shrink.homeomorph M).symm
  let _ := e.chartedSpacePullback (H := EuclideanSpace ℝ (Fin 4))
  have := e.isManifold_pullback (𝓡 4) ∞
  have : T2Space (Shrink.{0} M) := e.symm.t2Space
  have : CompactSpace (Shrink.{0} M) := e.symm.compactSpace
  let D := e.diffeomorphPullback (𝓡 4) ∞
  let o' : Orientation (𝓡 4) (Shrink.{0} M) :=
    o.comap e ((e.contMDiff_pullback (𝓡 4) 1)) fun x =>
      ((D.isLocalDiffeomorph x).mfderivToContinuousLinearEquiv (by simp)).bijective
  obtain ⟨h', hidx⟩ := h.comp_homeomorph e
  have hlim : ∀ (l : Filter ℝ) (x q : Shrink.{0} M),
      Tendsto (fun t => e.symm (φ t (e x))) l (𝓝 q) ↔ Tendsto (fun t => φ t (e x)) l (𝓝 (e q)) :=
    fun l x q => by rw [e.isInducing.tendsto_nhds_iff]; simp [Function.comp_def]
  have hzero : ∀ p, X p = 0 → X (e (e.symm p)) = 0 := fun p hp => by rwa [e.apply_symm_apply]
  have hindex : ∀ p, X p = 0 →
      morseIndexB (𝓡 4) (f ∘ e) (e.symm p) = morseIndexB (𝓡 4) f p := fun p hp =>
    (hidx _ (hzero p hp)).trans (congrArg _ (e.apply_symm_apply p))
  obtain ⟨n, c, hc, hdisj, hcen, hcont, hside, honce, hcore, hunion⟩ :=
    exists_flowBoxes_of_normalForm o' h' (hA.preimage e.continuous) fun p hp hi x hne hl => by
      obtain ⟨t, ht, ht'⟩ := hdesc (e p) hp (hidx p hp ▸ hi) (e x) (e.injective.ne hne)
        ((hlim _ x p).1 hl)
      exact ⟨t, by simpa using ht, by simpa using ht'⟩
  refine ⟨n, fun i => e ∘ c i, fun i => ⟨fun p hp q hq he => (hc i).injOn hp hq (e.injective he),
    fun p hp => ((hc i).isLocalDiffeomorphAt p hp).comp (hg := D.isLocalDiffeomorph _),
    fun u w t hp hq => by
      simpa using congrArg e ((hc i).flow_eq u w t hp hq)⟩,
    fun i j hij => by
      simp only [image_comp]
      exact (hdisj hij).image e.injective.injOn (subset_univ _) (subset_univ _),
    fun p => ?_, fun i => e.continuous.comp_continuousOn (hcont i),
    fun i u w hu hw => by
      obtain ⟨t, ht, ht'⟩ := hside i u w hu hw
      exact ⟨t, by simpa using ht, by simpa using ht'⟩,
    fun i j p hp p' hp' t ht => honce i j p hp p' hp' t (by simpa using congrArg e.symm ht),
    fun i y hy t q hq hi hl => hcore i y hy t (e.symm q) (hzero q hq)
      (hindex q hq ▸ hi) (by simpa [Function.comp_def] using (e.symm.continuous.tendsto q).comp hl),
    ?_⟩
  · have hback : X (e (e.symm p)) = 0 → X p = 0 := by rw [e.apply_symm_apply]; exact id
    refine Iff.trans ⟨fun hp => ⟨hzero p hp.1, (hindex p hp.1).trans hp.2⟩, fun hp =>
      ⟨hback hp.1, (hindex p (hback hp.1)).symm.trans hp.2⟩⟩
      ((hcen (e.symm p)).trans (exists_congr fun i => ?_))
    exact e.toEquiv.eq_symm_apply
  · ext x
    obtain ⟨x, rfl⟩ := e.surjective x
    have hx := Set.ext_iff.1 hunion x
    have hset : ∀ P : ℕ → Prop, (∃ q, X q = 0 ∧ P (morseIndexB (𝓡 4) f q) ∧
        Tendsto (fun t => φ t (e x)) atBot (𝓝 q)) ↔ ∃ q, X (e q) = 0 ∧
        P (morseIndexB (𝓡 4) (f ∘ e) q) ∧
        Tendsto (fun t => e.symm (φ t (e x))) atBot (𝓝 q) := fun P =>
      ⟨fun ⟨q, hq, hi, hl⟩ => ⟨e.symm q, hzero q hq, (hindex q hq).symm ▸ hi,
        (hlim _ x _).2 (by simpa using hl)⟩,
        fun ⟨q, hq, hi, hl⟩ => ⟨e q, hq, hidx q hq ▸ hi, (hlim _ x q).1 hl⟩⟩
    have hcoc : (∃ i, ∃ y : ℂ, ‖y‖ < 2 ∧ ∃ t, φ t (e (c i (0, y))) = e x) ↔
        ∃ i, ∃ y : ℂ, ‖y‖ < 2 ∧ ∃ t, e.symm (φ t (e (c i (0, y)))) = x :=
      exists_congr fun i => exists_congr fun y => and_congr_right fun _ =>
        exists_congr fun t => e.symm_apply_eq.symm
    simp only [mem_union, mem_compl_iff, mem_ofPred_eq, Function.comp_apply, hset (· ≤ 1),
      hset (3 ≤ ·), hcoc] at hx ⊢
    exact hx

end Manifold

end
