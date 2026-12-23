/-
Real branched covers of the sphere have a limit in the scales of their branch values.
-/
import Canon.Lemmas.BareCurves.ScaleLimit
import Canon.Lemmas.Manifold.LocalDiffeomorphAtInjOn
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Extension
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Limits of branched covers with an involution

In each scale of their branch values covers of the sphere have a limit along an ultrafilter; the
disjoint union of these is the limit in all scales.  Real structures on the covers over the complex
conjugation have a limit too: for each point of the limit one of finitely many points is its image
in almost all covers, and by uniqueness of lifts this choice is continuous.

## Main results

* `BareCurves.exists_jointLimit`: the limit in all scales.
* `BareCurves.exists_isRealStructure_extend`: real structures extend over punctures.
* `BareCurves.exists_isCoverLimit`: the limit with its real structure.
-/

open Filter Function Set Topology
open StableMappingClass.Moduli
open scoped ComplexConjugate Manifold

noncomputable section

namespace BareCurves

section

variable {ι : Type*} {X : ι → Type*} [∀ v, TopologicalSpace (X v)] [∀ v, ChartedSpace ℂ (X v)]
  [∀ v, RiemannSurface (X v)]

attribute [local instance] sigmaChartedSpace riemannSurface_sigma

/-- A map out of a disjoint union is holomorphic at a point when it is so on the summand. -/
theorem mdifferentiableAt_sigma {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    {f : (Σ v, X v) → Y} {v : ι} {x : X v}
    (h : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x => f ⟨v, x⟩) x) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f ⟨v, x⟩ := by
  have : Nonempty (X v) := ⟨x⟩
  have he : IsOpenEmbedding (Sigma.mk v : X v → Σ w, X w) := IsOpenEmbedding.sigmaMk
  have hn : range (Sigma.mk v : X v → Σ w, X w) ∈ 𝓝 (⟨v, x⟩ : Σ w, X w) :=
    he.isOpen_range.mem_nhds (mem_range_self x)
  have hx : invFun (Sigma.mk v) (⟨v, x⟩ : Σ w, X w) = x := leftInverse_invFun he.injective x
  refine (MDifferentiableAt.comp (⟨v, x⟩ : Σ w, X w) (hx.symm ▸ h)
    ((mdifferentiableOn_invFun (mdifferentiable_sigmaMk v) he).mdifferentiableAt hn)
      ).congr_of_eventuallyEq ?_
  filter_upwards [hn] with p hp
  exact congrArg f (invFun_eq (f := Sigma.mk v) hp).symm

end

/-- An antiholomorphic involution of a punctured compact surface extends. -/
theorem exists_isRealStructure_extend {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [CompactSpace X] {Q : Finset X} {σ : X → X}
    (hσ : ∀ y ∉ Q, σ y ∉ Q ∧ σ (σ y) = y ∧ ContinuousAt σ y)
    (hd : ∀ y ∉ Q, ∀ χ : X → ℂ, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) χ (σ y) →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => conj (χ (σ z))) y) :
    ∃ σ' : X → X, IsRealStructure σ' ∧ (∀ y, σ' y ∈ Q ↔ y ∈ Q) ∧ ∀ y ∉ Q, σ' y = σ y := by
  classical
  have hc : ContinuousOn σ (↑Q)ᶜ := fun y hy => (hσ y hy).2.2.continuousWithinAt
  choose q hq hqt using fun x (hx : x ∈ (Q : Set X)) => exists_tendsto_puncture Q.finite_toSet
    Q.finite_toSet hc hc (fun y hy => (hσ y hy).1) (fun y hy => (hσ y hy).2.1) hx
  let σ' : X → X := fun y => if hy : y ∈ Q then q y hy else σ y
  have h1 (y) (hy : y ∉ Q) : σ' y = σ y := dif_neg hy
  have h2 (y) (hy : y ∉ Q) : ∀ᶠ z in 𝓝 y, z ∉ Q := Q.finite_toSet.isClosed.isOpen_compl.mem_nhds hy
  have h3 (y) : ∀ᶠ z in 𝓝[≠] y, z ∉ Q := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((Q.erase y).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp))] with z hz hz'
    exact fun h => hz' (Finset.mem_erase.2 ⟨hz, h⟩)
  have hcont : Continuous σ' := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    by_cases hy : y ∈ Q
    · rw [continuousAt_iff_punctured_nhds, show σ' y = q y hy from dif_pos hy]
      exact (hqt y hy).congr' ((h3 y).mono fun z hz => (h1 z hz).symm)
    · exact (hσ y hy).2.2.congr ((h2 y hy).mono fun z hz => (h1 z hz).symm)
  have hinv : Involutive σ' := congrFun (Continuous.ext_on (dense_compl_of_finite Q.finite_toSet)
    (hcont.comp hcont) continuous_id fun y hy => by
      rw [h1 y hy, h1 _ (hσ y hy).1]
      exact (hσ y hy).2.1)
  have hmem (y) (hy : y ∈ Q) : σ' y ∈ Q := by
    rw [show σ' y = q y hy from dif_pos hy]
    exact hq y hy
  refine ⟨σ', ⟨hinv, hcont, fun p => mdifferentiableAt_of_eventually ?_ ?_⟩,
    fun y => ⟨fun h => hinv y ▸ hmem _ h, hmem y⟩, h1⟩
  · exact Complex.continuous_conj.continuousAt.comp
      (((chartAt ℂ (σ' p)).continuousAt (mem_chart_source ℂ _)).comp hcont.continuousAt)
  · filter_upwards [h3 p, mem_nhdsWithin_of_mem_nhds (hcont.continuousAt.preimage_mem_nhds
      ((chartAt ℂ (σ' p)).open_source.mem_nhds (mem_chart_source ℂ _)))] with y hy hyp
    rw [mem_preimage, h1 y hy] at hyp
    exact (hd y hy _ ((mdifferentiable_chart (σ' p)).mdifferentiableAt hyp)).congr_of_eventuallyEq
      ((h2 y hy).mono fun z hz => by simp only [h1 z hz])

/-- Lifts of a function on a connected set along a locally injective function are equal. -/
theorem eqOn_of_injOn {A X B : Type*} [TopologicalSpace A] [TopologicalSpace X] [T2Space X]
    {f : X → B} {N : Set A} (hN : IsOpen N) (hNc : IsPreconnected N) {g g' : A → X}
    (hg : ContinuousOn g N) (hg' : ContinuousOn g' N) (hf : ∀ y ∈ N, ∃ U ∈ 𝓝 (g y), InjOn f U)
    (h : ∀ y ∈ N, f (g y) = f (g' y)) {y : A} (hy : y ∈ N) (hgy : g y = g' y) : EqOn g g' N := by
  have h1 (y) (hy : y ∈ N) (hgy : g y = g' y) : ∀ᶠ z in 𝓝 y, g z = g' z := by
    obtain ⟨U, hU, hfU⟩ := hf y hy
    filter_upwards [(hg.continuousAt (hN.mem_nhds hy)).preimage_mem_nhds hU,
      (hg'.continuousAt (hN.mem_nhds hy)).preimage_mem_nhds (hgy ▸ hU), hN.mem_nhds hy]
      with z hz hz' hzN
    exact hfU hz hz' (h z hzN)
  refine fun z hz => (hNc.subset_of_closure_inter_subset (isOpen_setOfPred_eventually_nhds
    (p := fun z => g z = g' z)) ⟨y, hy, h1 y hy hgy⟩ ?_ hz).self_of_nhds
  rintro y ⟨hy, hyN⟩
  exact h1 y hyN (tendsto_nhds_unique_of_frequently_eq (hg.continuousAt (hN.mem_nhds hyN))
    (hg'.continuousAt (hN.mem_nhds hyN)) ((mem_closure_iff_frequently.1 hy).mono
      fun z hz => hz.self_of_nhds))

/-- Values in a compact set off the ends are taken in a compact set. -/
theorem isCompact_setOf_mem {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {Q : Finset Y} {m : ℕ}
    {E : Fin m → Finset (OnePoint ℂ)} {t : Y → Fin m} {φ : Y → ℂ} (ht : IsLocallyConstant t)
    (hφ : ∀ y ∉ Q, ContinuousAt φ y)
    (hQ : ∀ q ∈ Q, ∃ e ∈ E (t q), Tendsto (fun y => (φ y : OnePoint ℂ)) (𝓝[≠] q) (𝓝 e)) {i : Fin m}
    {K : Set ℂ} (hK : IsCompactOff (E i) K) : IsCompact {y | y ∉ Q ∧ t y = i ∧ φ y ∈ K} := by
  refine (isOpen_compl_iff.1 (isOpen_iff_eventually.2 fun y hy => ?_)).isCompact
  by_cases hty : t y = i
  · have h : ∀ᶠ z in 𝓝[≠] y, φ z ∉ K := by
      by_cases hyQ : y ∈ Q
      · obtain ⟨e, he, hye⟩ := hQ y hyQ
        have heK : e ∉ (↑) '' K := by
          rintro ⟨v, hv, rfl⟩
          exact hK.2 v hv (hty ▸ he)
        filter_upwards [hye.eventually ((hK.1.image
          OnePoint.continuous_coe).isClosed.isOpen_compl.mem_nhds heK)] with z hz hzK
        exact hz (mem_image_of_mem _ hzK)
      · exact ((hφ y hyQ).eventually (hK.1.isClosed.isOpen_compl.mem_nhds fun h =>
          hy ⟨hyQ, hty, h⟩)).filter_mono nhdsWithin_le_nhds
    filter_upwards [eventually_nhdsWithin_iff.1 h] with z hz hzC
    exact hz (fun hzy => hy (hzy ▸ hzC)) hzC.2.2
  · filter_upwards [ht.eventually_eq y] with z hz hzC
    exact hty (hz ▸ hzC.2.1)

variable {α : Type*} {l : Ultrafilter α} {D : α → Type*} [∀ a, TopologicalSpace (D a)]
  [∀ a, ChartedSpace ℂ (D a)] [∀ a, RiemannSurface (D a)] [∀ a, CompactSpace (D a)]
  [∀ a, Nonempty (D a)] {τ : ∀ a, D a → D a} {f : ∀ a, D a → ℂ} {P : ∀ a, Finset (D a)}
  {Z : α → Finset ℂ} {d m : ℕ} {s : Fin m → Fin m} {c : Fin m → α → ℂ} {r : Fin m → α → ℝ}
  {E : Fin m → Finset (OnePoint ℂ)}

/-- **Branched covers have a limit in all scales.** -/
theorem exists_jointLimit (hs : IsScaling (l : Filter α) Z s c r E)
    (hf : ∀ a, IsBranchedCover (f a) (P a) (Z a) d) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y) (_ : RiemannSurface Y)
      (_ : CompactSpace Y) (Q : Finset Y) (t : Y → Fin m) (φ : Y → ℂ) (ψ : ∀ a, Y → D a),
      IsLocallyConstant t ∧
      (∀ y ∉ Q, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) φ y ∧ (φ y : OnePoint ℂ) ∉ E (t y) ∧
        ∃ h : ℂ → Y, h (φ y) = y ∧ ∀ᶠ v in 𝓝 (φ y), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h v ∧
          φ (h v) = v) ∧
      (∀ q ∈ Q, ∃ e ∈ E (t q), Tendsto (fun y => (φ y : OnePoint ℂ)) (𝓝[≠] q) (𝓝 e)) ∧
      (∀ i, ∀ e ∈ E i, ∃ A ⊆ Q, A.card ≤ d ∧ ∀ W : Y → Set Y, (∀ q ∈ A, W q ∈ 𝓝 q) →
        ∃ U ∈ 𝓝 e, ∀ y ∉ Q, t y = i → (φ y : OnePoint ℂ) ∈ U → ∃ q ∈ A, y ∈ W q) ∧
      ∀ i K, IsCompactOff (E i) K → ∃ O : Set Y, IsOpen O ∧ {y | y ∉ Q ∧ t y = i ∧ φ y ∈ K} ⊆ O ∧
        ∀ᶠ a in l, InjOn (ψ a) O ∧ (∀ y ∈ O, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (ψ a) y ∧ ψ a y ∉ P a ∧
          f a (ψ a y) = c i a + r i a * φ y) ∧
          ∀ x ∉ P a, ∀ v ∈ K, f a x = c i a + r i a * v → ∃ y ∉ Q, t y = i ∧ φ y = v ∧
            ψ a y = x := by
  choose X tX cX rX kX Q φ ψ h1 h2 h3 h4 using fun i => exists_scaleLimit hf
    (hs.eventually_conj.mono fun a ha => (ha i).1) (hs.infty_mem i) (hs.eventually_notMem i)
  let _ : ChartedSpace ℂ (Σ i, X i) := sigmaChartedSpace
  have : RiemannSurface (Σ i, X i) := riemannSurface_sigma
  have he (i) : IsOpenEmbedding (Sigma.mk i : X i → Σ i, X i) := IsOpenEmbedding.sigmaMk
  have hQ (y : Σ i, X i) : y ∈ Finset.univ.sigma Q ↔ y.2 ∈ Q y.1 := by simp
  refine ⟨Σ i, X i, inferInstance, inferInstance, inferInstance, inferInstance,
    Finset.univ.sigma Q, Sigma.fst, fun y => φ y.1 y.2, fun a y => ψ y.1 a y.2, ?_, ?_, ?_, ?_, ?_⟩
  · exact (IsLocallyConstant.iff_continuous _).2 (continuous_sigma fun i => continuous_const)
  · rintro ⟨i, x⟩ hx
    rw [hQ] at hx
    obtain ⟨hd, hE⟩ := h1 i x hx
    refine ⟨mdifferentiableAt_sigma (hd.mdifferentiableAt (by simp)), hE,
      fun v => ⟨i, hd.localInverse v⟩, congrArg _ (hd.localInverse_left_inv
        hd.localInverse_mem_target), ?_⟩
    filter_upwards [hd.localInverse_open_source.mem_nhds hd.localInverse_mem_source] with v hv
    exact ⟨(mdifferentiable_sigmaMk i _).comp v (hd.localInverse.mdifferentiableAt (by simp) hv),
      hd.localInverse_right_inv hv⟩
  · rintro ⟨i, x⟩ hx
    rw [hQ] at hx
    obtain ⟨e, hE, hxe⟩ := h2 i x hx
    refine ⟨e, hE, ?_⟩
    rw [← (he i).map_nhdsWithin_preimage_eq, tendsto_map'_iff,
      show Sigma.mk i ⁻¹' {⟨i, x⟩}ᶜ = ({x}ᶜ : Set (X i)) by ext; simp]
    exact hxe
  · intro i e he'
    obtain ⟨A, hAQ, hA, hW⟩ := h3 i e he'
    refine ⟨A.map ⟨Sigma.mk i, (he i).injective⟩, fun y hy => ?_, by rwa [Finset.card_map],
      fun W hW' => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hy
      exact (hQ _).2 (hAQ hx)
    obtain ⟨U, hU, h5⟩ := hW (fun x => Sigma.mk i ⁻¹' W ⟨i, x⟩) fun x hx =>
      (he i).continuous.continuousAt.preimage_mem_nhds (hW' _ (Finset.mem_map_of_mem _ hx))
    refine ⟨U, hU, ?_⟩
    rintro ⟨_, x⟩ hx rfl hxU
    obtain ⟨q, hq, hxq⟩ := h5 x (fun h => hx ((hQ _).2 h)) hxU
    exact ⟨_, Finset.mem_map_of_mem _ hq, hxq⟩
  · intro i K hK
    obtain ⟨O, hO, hKO, h5⟩ := h4 i K hK
    refine ⟨Sigma.mk i '' O, (he i).isOpenMap _ hO, ?_, h5.mono fun a ha => ⟨?_, ?_, ?_⟩⟩
    · rintro ⟨_, x⟩ ⟨hx, rfl, hxK⟩
      exact mem_image_of_mem _ (hKO ⟨fun h => hx ((hQ _).2 h), hxK⟩)
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨x', hx', rfl⟩ h
      rw [ha.1 hx hx' h]
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨mdifferentiableAt_sigma (ha.2.1 x hx).1, (ha.2.1 x hx).2⟩
    · intro x hx v hv hxv
      obtain ⟨y, hy, hyv, hyx⟩ := ha.2.2 x hx v hv hxv
      exact ⟨⟨i, y⟩, fun h => hy ((hQ _).1 h), rfl, hyv, hyx⟩

/-- **In the scales of their branch values real covers have a limit.** -/
theorem exists_isCoverLimit (hs : IsScaling (l : Filter α) Z s c r E)
    (hτ : ∀ a, IsRealStructure (τ a)) (hf : ∀ a, IsBranchedCover (f a) (P a) (Z a) d)
    (hP : ∀ a x, τ a x ∈ P a ↔ x ∈ P a) (hfτ : ∀ a, ∀ x ∉ P a, f a (τ a x) = conj (f a x)) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace ℂ Y) (_ : RiemannSurface Y)
      (_ : CompactSpace Y) (σ : Y → Y) (Q : Finset Y) (t : Y → Fin m) (φ : Y → ℂ)
      (ψ : ∀ a, Y → D a), IsCoverLimit (l : Filter α) τ σ Q f P d c r E t φ ψ := by
  obtain ⟨Y, tY, cY, rY, kY, Q, t, φ, ψ, ht, hφ, hQ, hA, hψ⟩ := exists_jointLimit hs hf
  have := ChartedSpace.locallyConnectedSpace ℂ Y
  have hoff (v : ℂ) (i) (hv : (v : OnePoint ℂ) ∉ E i) : IsCompactOff (E i) {v} :=
    ⟨isCompact_singleton, by simpa⟩
  have hconj (y) (hy : y ∉ Q) : ((conj (φ y) : ℂ) : OnePoint ℂ) ∉ E (s (t y)) := fun h =>
    (hφ y hy).2.1 (by simpa [hs.involutive (t y)] using hs.conj_mem _ _ h)
  have hval (y) (hy : y ∉ Q) : ∀ᶠ a in l, ψ a y ∉ P a ∧
      f a (ψ a y) = c (t y) a + r (t y) a * φ y := by
    obtain ⟨O, -, hO, h⟩ := hψ (t y) _ (hoff _ _ (hφ y hy).2.1)
    exact h.mono fun a ha => (ha.2.1 y (hO ⟨hy, rfl, rfl⟩)).2
  have hφc (y) (hy : y ∉ Q) : ContinuousAt (fun y => conj (φ y)) y :=
    Complex.continuous_conj.continuousAt.comp (hφ y hy).1.continuousAt
  -- different points of the limit stay apart
  have hne (y) (hy : y ∉ Q) (y') (hy' : y' ∉ Q) (h : ∀ᶠ a in l, ψ a y = ψ a y') : y = y' := by
    have htt : t y = t y' := by
      by_contra htt
      obtain ⟨a, h1, h2, h3, h4⟩ := (h.and ((hval y hy).and ((hval y' hy').and
        (hs.eventually_ne _ _ _ _ htt (hoff _ _ (hφ y hy).2.1)
          (hoff _ _ (hφ y' hy').2.1))))).exists
      exact h4 _ rfl _ rfl (by rw [← h2.2, ← h3.2, h1])
    obtain ⟨O, -, hO, hψO⟩ := hψ (t y) _ (hoff _ _ (hφ y hy).2.1)
    obtain ⟨a, h1, h2, h3, h4, h5⟩ := (h.and ((hval y hy).and ((hval y' hy').and
      (hψO.and hs.eventually_conj)))).exists
    refine h4.1 (hO ⟨hy, rfl, rfl⟩) (hO ⟨hy', htt.symm, ?_⟩) h1
    have h6 := h2.2.symm.trans ((congrArg (f a) h1).trans h3.2)
    rw [← htt, add_right_inj] at h6
    exact (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (h5 _).1.ne') h6).symm
  have hex (y) (hy : y ∉ Q) : ∃ y' ∉ Q, t y' = s (t y) ∧ φ y' = conj (φ y) ∧
      ∀ᶠ a in l, ψ a y' = τ a (ψ a y) := by
    obtain ⟨O, -, hO, hψO⟩ := hψ _ _ (hoff _ _ (hconj y hy))
    have hfin : {y' | y' ∉ Q ∧ t y' = s (t y) ∧ φ y' = conj (φ y)}.Finite := by
      obtain ⟨a, h1, h2⟩ := (hψO.and (hs.eventually_notMem _ _ (hoff _ _ (hconj y hy)))).exists
      refine (finite_of_encard_eq_coe ((hf a).encard_eq _ (h2 _ rfl))).of_injOn (fun y' hy' => ?_)
        (h1.1.mono hO)
      obtain ⟨-, h3, h4⟩ := h1.2.1 y' (hO hy')
      exact ⟨h3, h4.trans (by rw [hy'.2.2])⟩
    have h1 : ∀ᶠ a in l, ∃ y' ∈ {y' | y' ∉ Q ∧ t y' = s (t y) ∧ φ y' = conj (φ y)},
        ψ a y' = τ a (ψ a y) := by
      filter_upwards [hψO, hval y hy, hs.eventually_conj] with a h1 h2 h3
      obtain ⟨y', hy', h4, h5, h6⟩ := h1.2.2 (τ a (ψ a y)) (fun h => h2.1 ((hP a _).1 h)) _ rfl (by
        rw [hfτ a _ h2.1, h2.2, map_add, map_mul, Complex.conj_ofReal, (h3 _).2.1, (h3 _).2.2])
      exact ⟨y', ⟨hy', h4, h5⟩, h6⟩
    obtain ⟨y', hy', h2⟩ := (Ultrafilter.eventually_exists_mem_iff hfin).1 h1
    exact ⟨y', hy'.1, hy'.2.1, hy'.2.2, h2⟩
  choose! σ hσQ hσt hσφ hσψ using hex
  -- near each point the involution is continuous, uniformly in the surfaces
  have hloc (y) (hy : y ∉ Q) : ∃ h : ℂ → Y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h (conj (φ y)) ∧
      (∀ᶠ z in 𝓝 y, σ z = h (conj (φ z))) ∧
      ∀ᶠ p : α × Y in l ×ˢ 𝓝 y, ψ p.1 (σ p.2) = τ p.1 (ψ p.1 p.2) := by
    obtain ⟨-, -, h, hh, hhd⟩ := hφ _ (hσQ y hy)
    rw [hσφ y hy] at hh hhd
    obtain ⟨O, hO, hyO, hψO⟩ := hψ _ _ (hoff _ _ (hφ y hy).2.1)
    obtain ⟨O', hO', hyO', hψO'⟩ := hψ _ _ (hoff _ _ (hconj y hy))
    obtain ⟨K, hK, hKE, hKc⟩ := local_compact_nhds (x := conj (φ y))
      (n := {v | (v : OnePoint ℂ) ∉ E (s (t y))}) (((E (s (t y))).finite_toSet.isClosed.preimage
        OnePoint.continuous_coe).isOpen_compl.mem_nhds (hconj y hy))
    have hQ' (z) (hz : z ∉ Q) : ∀ᶠ z' in 𝓝 z, z' ∉ Q :=
      Q.finite_toSet.isClosed.isOpen_compl.mem_nhds hz
    have hhc : Tendsto h (𝓝 (conj (φ y))) (𝓝 (σ y)) := by
      simpa only [ContinuousAt, hh] using hhd.self_of_nhds.1.continuousAt
    have h0 : ∀ᶠ v in 𝓝 (conj (φ y)), h v ∈ O' ∧ h v ∉ Q := hhc.eventually
      ((hO'.eventually_mem (hyO' ⟨hσQ y hy, hσt y hy, hσφ y hy⟩)).and (hQ' _ (hσQ y hy)))
    obtain ⟨N, ⟨hN, hyN, hNc⟩, hNs⟩ := (LocallyConnectedSpace.open_connected_basis y).mem_iff.1
      (((hφc y hy).eventually (hhd.and ((eventually_mem_set.2 hK).and h0))).and
        ((hO.eventually_mem (hyO ⟨hy, rfl, rfl⟩)).and (hQ' y hy)))
    have h1 : ∀ᶠ a in l, ∀ z ∈ N, ψ a (h (conj (φ z))) = τ a (ψ a z) := by
      filter_upwards [hψO, hψO', hs.eventually_notMem _ K ⟨hKc, hKE⟩, hs.eventually_conj, hσψ y hy]
        with a h1 h2 h3 h4 h5
      have h6 (z) (hz : z ∈ N) : f a (ψ a (h (conj (φ z)))) =
          c (s (t y)) a + r (s (t y)) a * conj (φ z) := by
        obtain ⟨⟨⟨-, h6⟩, -, h7, -⟩, -⟩ := hNs hz
        rw [(h2.2.1 _ h7).2.2, h6]
      refine eqOn_of_injOn (f := f a) hN hNc.isPreconnected (fun z hz => ?_) (fun z hz => ?_)
        (fun z hz => ?_) (fun z hz => ?_) hyN (by rw [hh, h5])
      all_goals obtain ⟨⟨⟨h7, -⟩, h8, h9, -⟩, h10, h11⟩ := hNs hz
      · exact ContinuousAt.continuousWithinAt (ContinuousAt.comp' (h2.2.1 _ h9).1.continuousAt
          (ContinuousAt.comp' h7.continuousAt (hφc z h11)))
      · exact ((hτ a).continuous.continuousAt.comp
          (h1.2.1 z h10).1.continuousAt).continuousWithinAt
      · exact ((hf a).isLocalDiffeomorphAt _ (h2.2.1 _ h9).2.1 (h6 z hz ▸ h3 _ h8)).exists_injOn
      · obtain ⟨-, h12, h13⟩ := h1.2.1 z h10
        rw [h6 z hz, hfτ a _ h12, h13, map_add, map_mul, Complex.conj_ofReal, (h4 _).2.1,
          (h4 _).2.2]
    have h2 (z) (hz : z ∈ N) : σ z = h (conj (φ z)) := by
      obtain ⟨⟨-, -, -, h2⟩, -, h3⟩ := hNs hz
      refine hne _ (hσQ z h3) _ h2 ?_
      filter_upwards [hσψ z h3, h1] with a h4 h5
      exact h4.trans (h5 z hz).symm
    refine ⟨h, hhd.self_of_nhds.1, (hN.eventually_mem hyN).mono h2, ?_⟩
    refine (h1.prod_mk (hN.eventually_mem hyN)).mono fun p hp => ?_
    rw [h2 _ hp.2, hp.1 _ hp.2]
  obtain ⟨σ', hσ', hσQ', hσσ⟩ : ∃ σ' : Y → Y, IsRealStructure σ' ∧ (∀ y, σ' y ∈ Q ↔ y ∈ Q) ∧
      ∀ y ∉ Q, σ' y = σ y := by
    refine exists_isRealStructure_extend (fun y hy => ⟨hσQ y hy, hne _ (hσQ _ (hσQ y hy)) _ hy ?_,
      ?_⟩) fun y hy χ hχ => ?_
    · filter_upwards [hσψ y hy, hσψ _ (hσQ y hy)] with a h1 h2
      rw [h2, h1, (hτ a).involutive]
    all_goals obtain ⟨h, h1, h2, -⟩ := hloc y hy
    · exact (ContinuousAt.comp' (f := fun y => conj (φ y)) h1.continuousAt (hφc y hy)).congr
        (h2.mono fun z hz => hz.symm)
    · have h3 : DifferentiableAt ℂ (fun v => conj (χ (h (conj v)))) (φ y) := by
        refine (differentiableAt_conj_conj_iff (f := χ ∘ h)).2 ?_
        exact mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp _
          (h2.self_of_nhds ▸ hχ) h1)
      refine (MDifferentiableAt.comp y h3.mdifferentiableAt
        (hφ y hy).1).congr_of_eventuallyEq ?_
      exact h2.mono fun z hz => by simp only [hz, comp_apply]
  refine ⟨Y, tY, cY, rY, kY, σ', Q, t, φ, ψ, hσ', hσQ', ht, fun y hy => ⟨(hφ y hy).1.continuousAt,
    (hφ y hy).2.1⟩, hQ, hA, fun i K hK => ?_⟩
  obtain ⟨O, hO, hKO, hψO⟩ := hψ i K hK
  have hC := isCompact_setOf_mem ht (fun y hy => (hφ y hy).1.continuousAt) hQ hK
  obtain ⟨T, hT, U, hU, hTU⟩ := mem_prod_iff.1 (hC.mem_prod_nhdsSet_of_forall
    (s := {p : α × Y | ψ p.1 (σ' p.2) = τ p.1 (ψ p.1 p.2)}) (l := (l : Filter α))
      fun y hy => by
        obtain ⟨h, -, -, h1⟩ := hloc y hy.1
        filter_upwards [h1, tendsto_snd.eventually
          (Q.finite_toSet.isClosed.isOpen_compl.eventually_mem hy.1)] with p hp hpQ
        exact (congrArg _ (hσσ _ hpQ)).trans hp)
  obtain ⟨U', hU', hCU', hUU'⟩ := mem_nhdsSet_iff_exists.1 hU
  refine ⟨O ∩ U', hO.inter hU', subset_inter hKO hCU', ?_⟩
  filter_upwards [hψO, hT] with a h1 h2
  exact ⟨h1.1.mono inter_subset_left, fun y hy => ⟨(h1.2.1 y hy.1).1,
    hTU (mk_mem_prod h2 (hUU' hy.2)), (h1.2.1 y hy.1).2⟩, h1.2.2⟩

end BareCurves
