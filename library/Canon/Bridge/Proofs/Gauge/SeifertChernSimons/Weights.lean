import Canon.Bridge.Proofs.Gauge.SeifertChernSimons.Gluing
import Canon.Other.Proofs.Lemmas.Manifold.ChernSimonsWinding.Degree

/-!
# Computing the invariant where a flat connection does not commute with itself

The density of a flat connection vanishes where its values commute, so its Chern–Simons invariant
is the sum over parametrised pieces whose weights sum to one where they do not.  Weights are
functions on a parameter space invariant on the fibres of the parametrisation.

## Main results

* `Gauge.chernSimons_eq_sum_of_commute`, `Gauge.exists_weight`,
  `Gauge.setIntegral_periodic_strip`.
-/

noncomputable section

open Set Filter Function MeasureTheory
open scoped Manifold ContDiff Topology

namespace Gauge

variable {n : ℕ}

/-- Where the values commute and the curvature vanishes the density vanishes. -/
theorem chernSimonsDensity_of_commute {a : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {t : Fin 3 → ℝ} (hc : ∀ u v, a t u * a t v = a t v * a t u)
    (hflat : ∀ u v, Canon.curvature a t u v = 0) : Canon.chernSimonsDensity a t = 0 := by
  have hd : ∀ u v, Canon.directionalDerivative a t u v = Canon.directionalDerivative a t v u :=
    fun u v => by
    have h := hflat u v
    rw [Canon.curvature, hc u v, sub_self, add_zero] at h
    exact sub_eq_zero.1 h
  rw [Canon.chernSimonsDensity, Canon.ChernSimonsForm.alternation_apply fun i j k =>
    (Matrix.trace (a t (Canon.coordinateVector i) * Canon.directionalDerivative a t
        (Canon.coordinateVector j) (Canon.coordinateVector k) +
      (2 / 3 : ℂ) • (a t (Canon.coordinateVector i) * a t (Canon.coordinateVector j) *
        a t (Canon.coordinateVector k)))).re]
  have s₁ : ∀ u v w, a t u * a t v * a t w = a t v * a t u * a t w := fun u v w => by rw [hc u v]
  have s₂ : ∀ u v w, a t u * a t v * a t w = a t u * a t w * a t v := fun u v w => by
    rw [mul_assoc, hc v w, ← mul_assoc]
  simp only [hd (Canon.coordinateVector 1) (Canon.coordinateVector 0),
    hd (Canon.coordinateVector 2) (Canon.coordinateVector 0),
    hd (Canon.coordinateVector 2) (Canon.coordinateVector 1),
    s₁ (Canon.coordinateVector 1) (Canon.coordinateVector 0) (Canon.coordinateVector 2),
    s₂ (Canon.coordinateVector 0) (Canon.coordinateVector 2) (Canon.coordinateVector 1),
    s₁ (Canon.coordinateVector 2) (Canon.coordinateVector 0) (Canon.coordinateVector 1),
    s₂ (Canon.coordinateVector 1) (Canon.coordinateVector 2) (Canon.coordinateVector 0),
    s₁ (Canon.coordinateVector 2) (Canon.coordinateVector 1) (Canon.coordinateVector 0)]
  ring

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] {o : Canon.ManifoldOrientation I M}

/-- **Weights need only sum to one where the values do not commute.** -/
theorem chernSimons_eq_sum_of_commute [T2Space M] [CompactSpace M]
    {A : Canon.MatrixOneForm I M n} (hA : Canon.IsFlatConnection A) {S : ℝ}
    (h : Canon.IsChernSimonsInvariant o A S) {ι : Type} [Fintype ι]
    {U : ι → Set (Fin 3 → ℝ)} {p : ι → (Fin 3 → ℝ) → M} {ρ : ι → C(M, ℝ)}
    (hU : ∀ i, Canon.IsPositiveParametrisation o (U i) (p i))
    (hρ : ∀ i, tsupport (ρ i) ⊆ p i '' U i)
    (hc : ∀ x, ∑ i, ρ i x ≠ 1 → ∀ u v, A x u * A x v = A x v * A x u) :
    S = ∑ i, Canon.chernSimonsIntegral A (U i) (p i) (ρ i) := by
  obtain ⟨-, -, m, U', p', ρ', hU', hρ', hsum, -⟩ := id h
  let U₂ : ι ⊕ Fin m → Set (Fin 3 → ℝ) := Sum.elim U U'
  let p₂ : ι ⊕ Fin m → (Fin 3 → ℝ) → M := Sum.elim p p'
  let ρ₂ : ι ⊕ Fin m → C(M, ℝ) := Sum.elim ρ fun j => (1 - ∑ i, ρ i) * ρ' j
  have key := h.eq_sum_fintype (U := U₂) (p := p₂) (ρ := ρ₂)
    (Sum.forall.2 ⟨hU, hU'⟩)
    (Sum.forall.2 ⟨fun i => ⟨(isClosed_tsupport _).isCompact, hρ i⟩, fun j =>
      ⟨(isClosed_tsupport _).isCompact, (tsupport_mul_subset_right (f := ⇑(1 - ∑ i, ρ i))
        (g := ⇑(ρ' j))).trans (hρ' j).2⟩⟩)
    (fun x => by
      simp only [Fintype.sum_sum_type, ρ₂, Sum.elim_inl, Sum.elim_inr, ContinuousMap.mul_apply,
        ← Finset.mul_sum, hsum, mul_one, ContinuousMap.sub_apply, ContinuousMap.one_apply,
        ContinuousMap.coe_sum, Finset.sum_apply]
      ring)
  rw [key, Fintype.sum_sum_type]
  have hz : ∀ j, Canon.chernSimonsIntegral A (U₂ (Sum.inr j)) (p₂ (Sum.inr j))
      (ρ₂ (Sum.inr j)) = 0 := by
    intro j
    rw [Canon.chernSimonsIntegral, setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_, mul_zero]
    by_cases h1 : ∑ i, ρ i (p' j t) = 1
    · simp [ρ₂, p₂, h1]
    · refine mul_eq_zero_of_right _ ?_
      exact chernSimonsDensity_of_commute (fun u v => hc _ h1 _ _)
        (hA.curvature_pullback ((hU' j).contMDiffAt ht))
  simp only [hz, Finset.sum_const_zero, add_zero]
  rfl

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- A parametrisation with bijective derivative is open. -/
theorem image_mem_nhds {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {g : V → M} {t : V} (hg : ContMDiffAt 𝓘(ℝ, V) I ∞ g t)
    (hbij : Bijective (mfderiv 𝓘(ℝ, V) I g t)) {s : Set V} (hs : s ∈ 𝓝 t) :
    g '' s ∈ 𝓝 (g t) := by
  set e := extChartAt I (g t)
  have hy : e (g t) ∈ e.target := e.map_source (mem_extChartAt_source _)
  obtain ⟨ψ, hψt, hψ, he⟩ := exists_section_extChartAt hy
    (e.left_inv (mem_extChartAt_source _)).symm hg hbij
  have h1 : ∀ᶠ w in 𝓝 (e (g t)), ψ w ∈ s ∧ e.symm w = g (ψ w) :=
    Filter.Eventually.and (hψ.continuousAt.preimage_mem_nhds (hψt.symm ▸ hs)) he
  filter_upwards [(continuousAt_extChartAt (I := I) (g t)).eventually h1,
    extChartAt_source_mem_nhds (I := I) (g t)] with x hx hxs
  exact ⟨ψ (e x), hx.1, hx.2.symm.trans (e.left_inv hxs)⟩

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- A function on the parameters that is invariant on fibres and supported over a compact set
descends to a weight. -/
theorem exists_weight [T2Space M] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {g : V → M} {W K : Set V} (hW : IsOpen W)
    (hg : ContMDiffOn 𝓘(ℝ, V) I ∞ g W) (hbij : ∀ t ∈ W, Bijective (mfderiv 𝓘(ℝ, V) I g t))
    (hK : IsCompact K) (hKW : K ⊆ W) {F : V → ℝ} (hF : ContinuousOn F W)
    (hinv : ∀ s ∈ W, ∀ t ∈ W, g s = g t → F s = F t)
    (hsupp : ∀ t ∈ W, F t ≠ 0 → g t ∈ g '' K) :
    ∃ ρ : C(M, ℝ), (∀ t ∈ W, ρ (g t) = F t) ∧ tsupport ρ ⊆ g '' K ∧
      ∀ x, ρ x ≠ 0 → ∃ t ∈ K, g t = x ∧ F t ≠ 0 := by
  classical
  let f : M → ℝ := fun x => if h : ∃ t ∈ W, g t = x then F h.choose else 0
  have hf : ∀ t ∈ W, f (g t) = F t := fun t ht => by
    have h : ∃ s ∈ W, g s = g t := ⟨t, ht, rfl⟩
    simp only [f, dif_pos h]
    exact hinv _ h.choose_spec.1 t ht h.choose_spec.2
  have hcl : IsClosed (g '' K) :=
    (hK.image_of_continuousOn (hg.continuousOn.mono hKW)).isClosed
  have hzero : ∀ x ∉ g '' K, f x = 0 := fun x hx => by
    by_cases h : ∃ t ∈ W, g t = x
    · obtain ⟨t, ht, rfl⟩ := h
      rw [hf t ht]
      by_contra hne
      exact hx (hsupp t ht hne)
    · simp only [f, dif_neg h]
  have hc : Continuous f := continuous_iff_continuousAt.2 fun x => by
    by_cases hx : x ∈ g '' K
    · obtain ⟨t, ht, rfl⟩ := hx
      intro s hs
      rw [hf t (hKW ht)] at hs
      have h2 := hF.continuousAt (hW.mem_nhds (hKW ht)) hs
      refine mem_map.2 (mem_of_superset (image_mem_nhds (hg.contMDiffAt (hW.mem_nhds (hKW ht)))
        (hbij t (hKW ht)) (inter_mem (hW.mem_nhds (hKW ht)) h2)) ?_)
      rintro - ⟨t', ⟨ht', ht''⟩, rfl⟩
      rw [mem_preimage, hf t' ht']
      exact ht''
    · exact (continuousAt_const (y := (0 : ℝ))).congr
        ((hcl.isOpen_compl.mem_nhds hx : (g '' K)ᶜ ∈ 𝓝 x) |> fun h =>
          mem_of_superset h fun y hy => (hzero y hy).symm)
  refine ⟨⟨f, hc⟩, hf, closure_minimal (fun x hx => by_contra fun h => hx (hzero x h)) hcl,
    fun x (hx : f x ≠ 0) => ?_⟩
  obtain ⟨t, ht, rfl⟩ : x ∈ g '' K := by_contra fun h => hx (hzero x h)
  exact ⟨t, ht, rfl, hf t (hKW ht) ▸ hx⟩

/-- The integral of a periodic function over a strip of width one does not depend on where the
strip begins, here at `1 / 2`. -/
theorem setIntegral_periodic_strip {F : (Fin 3 → ℝ) → ℝ} {i : Fin 3} {C : Set (Fin 3 → ℝ)}
    (hC : MeasurableSet C) (hCi : ∀ t, t + Pi.single i 1 ∈ C ↔ t ∈ C)
    (hF : ∀ t, F (t + Pi.single i 1) = F t)
    (h₀ : IntegrableOn F (C ∩ {t | t i ∈ Ioo (0 : ℝ) 1}))
    (h₁ : IntegrableOn F (C ∩ {t | t i ∈ Ioo (1 / 2 : ℝ) (3 / 2)})) :
    ∫ t in C ∩ {t | t i ∈ Ioo (1 / 2 : ℝ) (3 / 2)}, F t =
      ∫ t in C ∩ {t | t i ∈ Ioo (0 : ℝ) 1}, F t := by
  set e : Fin 3 → ℝ := Pi.single i 1
  have hm : ∀ a b : ℝ, MeasurableSet (C ∩ {t : Fin 3 → ℝ | t i ∈ Ioo a b}) := fun a b =>
    hC.inter (measurable_pi_apply i measurableSet_Ioo)
  have hnull : ∀ c : ℝ, (volume : Measure (Fin 3 → ℝ)) {t | t i = c} = 0 := fun c => by
    rw [volume_pi]
    exact Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) i c
  have hsplit : ∀ a c b : ℝ, a ≤ c → c ≤ b →
      IntegrableOn F (C ∩ {t | t i ∈ Ioo a b}) →
      ∫ t in C ∩ {t | t i ∈ Ioo a b}, F t = (∫ t in C ∩ {t | t i ∈ Ioo a c}, F t) +
        ∫ t in C ∩ {t | t i ∈ Ioo c b}, F t := by
    intro a c b hac hcb hi
    rw [← setIntegral_union ?_ (hm c b) (hi.mono_set fun t ht => ⟨ht.1, ht.2.1, lt_of_lt_of_le
      ht.2.2 hcb⟩) (hi.mono_set fun t ht => ⟨ht.1, lt_of_le_of_lt hac ht.2.1, ht.2.2⟩)]
    · refine setIntegral_congr_set ?_
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun t ht => ?_) (hnull c), measure_mono_null (fun t ht => ?_)
        (hnull c)⟩
      · obtain ⟨⟨hC', h1, h2⟩, hn⟩ := ht
        simp only [mem_union, mem_inter_iff, hC', true_and, mem_ofPred_eq, mem_Ioo, not_or,
          not_and, not_lt] at hn
        exact le_antisymm (not_lt.1 fun h => absurd h2 (not_lt.2 (hn.2 h))) (hn.1 h1)
      · exfalso
        rcases ht.1 with ⟨hC', h1, h2⟩ | ⟨hC', h1, h2⟩
        · exact ht.2 ⟨hC', h1, lt_of_lt_of_le h2 hcb⟩
        · exact ht.2 ⟨hC', lt_of_le_of_lt hac h1, h2⟩
    · exact disjoint_left.2 fun t h h' => lt_asymm h.2.2 h'.2.1
  rw [hsplit _ 1 _ (by norm_num) (by norm_num) h₁, hsplit 0 (1 / 2) _ (by norm_num) (by norm_num) h₀,
    add_comm]
  refine congrArg₂ (· + ·) ?_ rfl
  have hmp : MeasurePreserving (fun t : Fin 3 → ℝ => t + e) volume volume :=
    measurePreserving_add_right volume e
  rw [← hmp.setIntegral_preimage_emb (MeasurableEquiv.addRight e).measurableEmbedding F]
  simp only [hF]
  congr 2
  ext t
  simp only [mem_preimage, mem_inter_iff, hCi, mem_ofPred_eq, mem_Ioo, Pi.add_apply, e,
    Pi.single_eq_same]
  constructor <;> rintro ⟨h, h', h''⟩ <;> exact ⟨h, by linarith, by linarith⟩

end Gauge

end
