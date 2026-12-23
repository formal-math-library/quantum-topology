/-
A strip of a page made straight at both of its ends.
-/
import Canon.Lemmas.FloerApplications.Contact.StripEnds
import Canon.Lemmas.FloerApplications.Contact.StripSign

/-!
# Straight strips

A strip with a smooth inverse that crosses the closed page is reparametrised by an embedding of
the box into itself so that it is straight in the tubes at both ends, running with the binding
at the end `1` and against it at the end `0`.

## Main results

* `FarFloer.Contact.exists_straightStrip`: the reparametrisation.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Contact

open BandedDisc (stripBox)

/-- A smooth increasing map of the unit interval onto itself with slope `l` near both ends. -/
theorem exists_reparametrisation {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ StrictMono φ ∧ (∀ s, deriv φ s ≠ 0) ∧
      (∀ s ≤ 1 / 4, φ s = l * s) ∧ ∀ s, 3 / 4 ≤ s → φ s = 1 - l * (1 - s) := by
  let σ : ℝ → ℝ := fun s => Real.smoothTransition (2 * s - 1 / 2)
  have hσ : ContDiff ℝ ∞ σ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hσm : Monotone σ := fun a b h => Real.smoothTransition.monotone
      (sub_le_sub (mul_le_mul_of_nonneg_left h zero_le_two) (by norm_num))
  refine ⟨fun s => l * s + (1 - l) * σ s, (contDiff_const.mul contDiff_id).add
    (contDiff_const.mul hσ), fun a b h => ?_, fun s => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · show l * a + _ < l * b + _
    nlinarith [mul_lt_mul_of_pos_left h hl, hσm h.le]
  · have hd : HasDerivAt (fun x => l * x + (1 - l) * σ x) (l + (1 - l) * deriv σ s) s := by
      simpa using ((hasDerivAt_id s).const_mul l).fun_add
        ((hσ.differentiable (by simp) s).hasDerivAt.const_mul (1 - l))
    rw [hd.deriv]
    nlinarith [hσm.deriv_nonneg (x := s)]
  · show l * s + (1 - l) * Real.smoothTransition (2 * s - 1 / 2) = _
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, add_zero]
  · show l * s + (1 - l) * Real.smoothTransition (2 * s - 1 / 2) = _
    rw [Real.smoothTransition.one_of_one_le (by linarith)]
    ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {π : M → ℂ} {T : Knot.Tube L}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P] {j : P → M}

/-- **A strip straight at both ends.**  A strip with a smooth inverse that crosses the closed
page, followed by a suitable embedding of the box, is straight near its two ends and runs with
the binding at the end `1` and against it at the end `0`. -/
theorem exists_straightStrip {o : Manifold.Orientation (𝓡 3) M} (hT : T.PreservesOrientation o)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ))
    (hj : IsEmbedding j) (hjs : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ j)
    (hjd : ∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 3) j x))
    (hrange : range j = (⋃ i, range (L i)) ∪ {q | π q = -1})
    (hbd : (𝓡∂ 2).boundary P = j ⁻¹' ⋃ i, range (L i))
    (hlift : ∀ {g : ℝ × ℝ → P} {s : Set (ℝ × ℝ)},
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (j ∘ g) s → ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ g s)
    {G : ℝ × ℝ → P} {H : P → ℝ × ℝ}
    (hG : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ G stripBox) (ho : IsOpen (G '' stripBox))
    (hH : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ H (G '' stripBox))
    (hHG : ∀ p ∈ stripBox, H (G p) = p)
    (hGb : ∀ p ∈ stripBox, (G p ∈ (𝓡∂ 2).boundary P ↔ p.1 = 0 ∨ p.1 = 1)) :
    ∃ (A : ℝ × ℝ → ℝ × ℝ) (δ : ℝ), 0 < δ ∧ δ ≤ 1 / 4 ∧
      ContinuousOn A (Icc 0 1 ×ˢ Icc (-1) 1) ∧ InjOn A (Icc 0 1 ×ˢ Icc (-1) 1) ∧
      MapsTo A (Icc 0 1 ×ˢ Icc (-1) 1) (Icc 0 1 ×ˢ Ioo (-1) 1) ∧
      StrictMonoOn (fun s => (A (s, 0)).1) (Icc 0 1) ∧ A (0, 0) = (0, 0) ∧ A (1, 0) = (1, 0) ∧
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1,
        π (j (G (A p))) = -1 ∧ j (G (A p)) ∉ ⋃ i, range (L i)) ∧
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun p => j (G (A p))) (Ioo 0 1 ×ˢ Ioo (-1) 1) ∧
      (∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1,
        Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun p => j (G (A p))) p)) ∧
      (∃ (i : Fin n) (t c k : ℝ), 0 < c ∧ 0 < k ∧ k ≤ 1 ∧
        ∀ s ∈ Icc (1 - δ) 1, ∀ u ∈ Icc (-1 : ℝ) 1,
          j (G (A (s, u))) = T i (t + c * u, ((-(k * (1 - s)) : ℝ) : ℂ))) ∧
      ∃ (i : Fin n) (t c k : ℝ), 0 < c ∧ 0 < k ∧ k ≤ 1 ∧
        ∀ s ∈ Icc 0 δ, ∀ u ∈ Icc (-1 : ℝ) 1,
          j (G (A (s, u))) = T i (t - c * u, ((-(k * s) : ℝ) : ℂ)) := by
  obtain ⟨i₁, t₁, c₁, k₁, β₁, r₁, R₁, hc₁, hk₁, hr₁, e₁, f₁, hR₁, s₁, hf₁⟩ :=
    exists_endChart (s₀ := 1) (σ := 1) hπ hj hjs hrange hbd hlift hG ho hH hHG hGb
      (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨i₀, t₀, c₀, k₀, β₀, r₀, R₀, hc₀, hk₀, hr₀, e₀, f₀, hR₀, s₀, hf₀⟩ :=
    exists_endChart (s₀ := 0) (σ := -1) hπ hj hjs hrange hbd hlift hG ho hH hHG hGb
      (Or.inr ⟨rfl, rfl⟩)
  set r := min r₁ r₀ with hr
  have hr' : 0 < r := lt_min hr₁ hr₀
  have hsub : ∀ {x σ t : ℝ}, r ≤ t → endBox x σ r ⊆ endBox x σ t := fun h p hp =>
    ⟨⟨hp.1.1, hp.1.2.trans h⟩, (neg_le_neg h).trans hp.2.1, hp.2.2.trans h⟩
  obtain ⟨E, ε, δ₀, hε, hδ₀, hEc, hEi, hEm, hEb, hEs, hEd, hEmono, hE0, hE1, hEe₁, hEe₀⟩ :=
    exists_straightenedStrip hr' (hR₁.mono (hsub (min_le_left _ _)))
      (hR₀.mono (hsub (min_le_right _ _))) e₁ e₀
      (fun u hu => f₁ u
        ⟨(neg_le_neg (min_le_left r₁ r₀)).trans hu.1, hu.2.trans (min_le_left r₁ r₀)⟩)
      (fun u hu => f₀ u ⟨(neg_le_neg (min_le_right r₁ r₀)).trans hu.1,
        hu.2.trans (min_le_right r₁ r₀)⟩) s₁ s₀ β₁ β₀
  have hbox : Icc (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 ⊆ stripBox := fun p hp =>
    ⟨hp.1, by linarith [hp.2.1], hp.2.2.trans_le one_le_two⟩
  have hend₁ : ∀ p : ℝ × ℝ, p.1 ∈ Icc (1 - δ₀) 1 → |p.2| ≤ ε →
      j (G (E p)) = T i₁ (t₁ + c₁ * p.2, ((-(k₁ * (1 - p.1)) : ℝ) : ℂ)) := fun p hp hu => by
    obtain ⟨hpr, he⟩ := hEe₁ p hp hu
    rw [he, (hf₁ p (hsub (min_le_left _ _) hpr)).2]
    simp
  have hend₀ : ∀ p : ℝ × ℝ, p.1 ∈ Icc 0 δ₀ → |p.2| ≤ ε →
      j (G (E p)) = T i₀ (t₀ - c₀ * p.2, ((-(k₀ * p.1) : ℝ) : ℂ)) := fun p hp hu => by
    obtain ⟨hpr, he⟩ := hEe₀ p hp hu
    rw [he, (hf₀ p (hsub (min_le_right _ _) hpr)).2]
    congr 2 <;> simp [← sub_eq_add_neg]
  have hpage : ∀ p ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-ε) ε,
      π (j (G (E p))) = -1 ∧ j (G (E p)) ∉ ⋃ i, range (L i) := fun p hp => by
    have hp' : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-ε) ε := ⟨Ioo_subset_Icc_self hp.1, hp.2⟩
    have hnb : j (G (E p)) ∉ ⋃ i, range (L i) := fun h => by
      rw [← mem_preimage, ← hbd, hGb _ (hbox (hEm hp'))] at h
      exact h.elim (fun h => hp.1.1.ne' ((hEb p hp').1.1 h)) fun h => hp.1.2.ne ((hEb p hp').2.1 h)
    exact ⟨(hrange.le (mem_range_self _)).resolve_left hnb, hnb⟩
  -- the interior of the box
  let U : Set (ℝ × ℝ) := Ioo 0 1 ×ˢ Ioo (-ε) ε
  have hUo : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hUc : U ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (-ε) ε := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hnhds : ∀ p ∈ U, stripBox ∈ 𝓝 (E p) := fun p hp => by
    have hm := hEm (hUc hp)
    obtain ⟨hb0, hb1⟩ := hEb p (hUc hp)
    refine mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      (show E p ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1 from ⟨⟨?_, ?_⟩, hm.2⟩))
      ((Set.prod_mono Ioo_subset_Icc_self Subset.rfl).trans hbox)
    · exact lt_of_le_of_ne hm.1.1 fun h => hp.1.1.ne' (hb0.1 h.symm)
    · exact lt_of_le_of_ne hm.1.2 fun h => hp.1.2.ne (hb1.1 h)
  have hsmooth : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (fun p => j (G (E p))) U :=
    hjs.comp_contMDiffOn (hG.comp hEs.contMDiffOn fun p hp => hbox (hEm (hUc hp)))
  have himm : ∀ p ∈ U, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun p => j (G (E p))) p) := by
    intro p hp
    have hEd' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) E p :=
      ((hEs.contDiffAt (hUo.mem_nhds hp)).differentiableAt (by simp)).mdifferentiableAt
    have hGd := (hG.contMDiffAt (hnhds p hp)).mdifferentiableAt (by simp)
    have hGi : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) G (E p)) := by
      have hHd := (hH.contMDiffAt (ho.mem_nhds
        (mem_image_of_mem G (mem_of_mem_nhds (hnhds p hp))))).mdifferentiableAt (by simp)
      intro v w hvw
      have hc := fun v => mfderiv_comp_apply (E p) hHd hGd v
      have hid : H ∘ G =ᶠ[𝓝 (E p)] id := by
        filter_upwards [hnhds p hp] with q hq using hHG q hq
      rw [hid.mfderiv_eq, mfderiv_id] at hc
      exact (hc v).trans ((congrArg _ hvw).trans (hc w).symm)
    rw [show (fun p => j (G (E p))) = j ∘ G ∘ E from rfl,
      mfderiv_comp p ((hjs _).mdifferentiableAt (by simp)) (hGd.comp p hEd'),
      mfderiv_comp p hGd hEd', mfderiv_eq_fderiv]
    exact (hjd _).comp (hGi.comp (hEd p hp))
  -- the directions agree
  have hneg : c₁ * -c₀ < 0 := by
    set δ' := min (min δ₀ 1) (1 / (k₁ + k₀)) with hδ'
    have hδ'0 : 0 < δ' := by positivity
    have hkδ : ∀ k, 0 ≤ k → k ≤ k₁ + k₀ → k * δ' ≤ 1 := fun k hk hk' =>
      calc k * δ' ≤ (k₁ + k₀) * (1 / (k₁ + k₀)) :=
            mul_le_mul hk' (min_le_right _ _) hδ'0.le (by positivity)
        _ = 1 := by field_simp
    have hδle : δ' ≤ δ₀ := (min_le_left _ _).trans (min_le_left _ _)
    refine mul_neg_of_straight_ends hT hsm hπ hε hδ'0 ((min_le_left _ _).trans (min_le_right _ _))
      hsmooth himm (fun p hp => hpage p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩) (t₀ := t₀) hc₁
      (neg_ne_zero.2 hc₀) hk₁ hk₀ (hkδ k₁ hk₁.le (le_add_of_nonneg_right hk₀.le)) (hkδ k₀ hk₀.le
          (le_add_of_nonneg_left hk₁.le))
      (i₁ := i₁) (i₀ := i₀) (t₁ := t₁) (fun s hs u hu => ?_) fun s hs u hu => ?_
    · exact (hend₁ (s, u) ⟨(sub_le_sub (by norm_num) hδle).trans hs.1.le, hs.2.le⟩
        (abs_le.2 ⟨hu.1.le, hu.2.le⟩)).trans
        (by simp)
    · exact (hend₀ (s, u) ⟨hs.1.le, hs.2.le.trans hδle⟩ (abs_le.2 ⟨hu.1.le, hu.2.le⟩)).trans
        (by simp [sub_eq_add_neg])
  -- the reparametrisation
  obtain ⟨ν, hν, hν₁⟩ : ∃ ν : ℝ, |ν| = 1 ∧ 0 < c₁ * ν := by
    rcases hc₁.lt_or_gt with h | h
    · exact ⟨-1, by simp, mul_pos_of_neg_of_neg h (by norm_num)⟩
    · exact ⟨1, by simp, mul_pos h zero_lt_one⟩
  have hν₀ : 0 < c₀ * ν := by
    have h : 0 < (c₀ * ν) * (c₁ * ν) := by
      have hνν : ν * ν = 1 := by rw [← abs_mul_abs_self ν, hν, one_mul]
      rw [show c₀ * ν * (c₁ * ν) = c₁ * c₀ * (ν * ν) by ring, hνν, mul_one]
      linarith
    exact (mul_pos_iff_of_pos_right hν₁).1 h
  set l := 1 / (1 + k₁ + k₀) with hldef
  have hl : 0 < l := by positivity
  have hl1 : l ≤ 1 := by rw [hldef, div_le_one (by positivity)]; linarith
  obtain ⟨φ, hφ, hφm, hφd, hφ0, hφ1⟩ := exists_reparametrisation hl hl1
  have φ00 : φ 0 = 0 := by rw [hφ0 0 (by norm_num), mul_zero]
  have φ11 : φ 1 = 1 := by rw [hφ1 1 (by norm_num)]; ring
  let m : ℝ × ℝ → ℝ × ℝ := fun p => (φ p.1, ε * ν * p.2)
  have hεν : ∀ u : ℝ, |ε * ν * u| = ε * |u| := fun u => by
    rw [abs_mul, abs_mul, hν, mul_one, abs_of_pos hε]
  have hφI : MapsTo φ (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨φ00.ge.trans (hφm.monotone hs.1), (hφm.monotone hs.2).trans φ11.le⟩
  have hφo : MapsTo φ (Ioo 0 1) (Ioo 0 1) := fun s hs =>
    ⟨φ00.ge.trans_lt (hφm hs.1), (hφm hs.2).trans_le φ11.le⟩
  have hmu : ∀ {u : ℝ}, u ∈ Icc (-1 : ℝ) 1 → |ε * ν * u| ≤ ε := fun hu => by
    rw [hεν]; exact mul_le_of_le_one_right hε.le (abs_le.2 hu)
  have hm : MapsTo m (Icc 0 1 ×ˢ Icc (-1) 1) (Icc 0 1 ×ˢ Icc (-ε) ε) := fun p hp =>
    ⟨hφI hp.1, abs_le.1 (hmu hp.2)⟩
  have hmo : MapsTo m (Ioo 0 1 ×ˢ Ioo (-1) 1) U := fun p hp => by
    refine ⟨hφo hp.1, abs_lt.1 ?_⟩
    rw [hεν]
    exact mul_lt_of_lt_one_right hε (abs_lt.2 hp.2)
  have hms : ContDiff ℝ ∞ m :=
    (hφ.comp contDiff_fst).prodMk (contDiff_const.mul contDiff_snd)
  have hνne : ε * ν ≠ 0 := mul_ne_zero hε.ne' fun h => by simp [h] at hν
  refine ⟨E ∘ m, min (1 / 4) δ₀, lt_min (by norm_num) hδ₀, min_le_left _ _,
    hEc.comp hms.continuous.continuousOn hm, hEi.comp (fun p _ q _ h => ?_) hm, hEm.comp hm,
    ?_, ?_, ?_, fun p hp => hpage _ ⟨hφo hp.1, abs_le.1 (hmu hp.2)⟩,
    hsmooth.comp hms.contMDiff.contMDiffOn hmo, fun p hp => ?_, ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext (hφm.injective h1) (mul_left_cancel₀ hνne h2)
  · intro s hs t ht hst
    show (E (φ s, ε * ν * 0)).1 < (E (φ t, ε * ν * 0)).1
    rw [mul_zero]
    exact hEmono (hφI hs) (hφI ht) (hφm hst)
  · show E (φ 0, ε * ν * 0) = _
    rw [mul_zero, φ00, hE0]
  · show E (φ 1, ε * ν * 0) = _
    rw [mul_zero, φ11, hE1]
  · have h1 := mfderiv_comp p
      ((hsmooth.contMDiffAt (hUo.mem_nhds (hmo hp))).mdifferentiableAt (by simp))
      ((hms.differentiable (by simp) p).mdifferentiableAt)
    rw [show (fun p => j (G ((E ∘ m) p))) = (fun p => j (G (E p))) ∘ m from rfl, h1,
      mfderiv_eq_fderiv]
    refine (himm _ (hmo hp)).comp ?_
    have hd : HasFDerivAt m (((deriv φ p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((ε * ν) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      (((hφ.differentiable (by simp) p.1).hasDerivAt).comp_hasFDerivAt p hasFDerivAt_fst).prodMk
        (hasFDerivAt_snd.const_mul (ε * ν))
    rw [hd.fderiv]
    intro v w h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext (mul_left_cancel₀ (hφd p.1) h1) (mul_left_cancel₀ hνne h2)
  · refine ⟨i₁, t₁, c₁ * (ε * ν), k₁ * l, by nlinarith, by positivity, ?_, fun s hs u hu => ?_⟩
    · rw [hldef, mul_one_div, div_le_one (by positivity)]; exact le_add_of_le_of_nonneg
        (le_add_of_nonneg_left zero_le_one) hk₀.le
    · have hd' : l * (1 - s) ≤ δ₀ := (mul_le_of_le_one_left (sub_nonneg.2 hs.2) hl1).trans
        ((sub_le_comm.1 hs.1).trans (min_le_right (1 / 4) δ₀))
      have hφs := hφ1 s ((le_sub_comm.1 ((min_le_left (1 / 4) δ₀).trans (by norm_num))).trans hs.1)
      have hd0 : 0 ≤ l * (1 - s) := mul_nonneg hl.le (sub_nonneg.2 hs.2)
      show j (G (E (m (s, u)))) = _
      rw [hend₁ _ ⟨by simp [m, hφs]; exact sub_le_iff_le_add.1 (sub_le_sub (by norm_num) hd'),
          by simp [m, hφs]; exact hd0⟩ (hmu hu)]
      simp [m, hφs]
      ring_nf
  · refine ⟨i₀, t₀, c₀ * (ε * ν), k₀ * l, by nlinarith, by positivity, ?_, fun s hs u hu => ?_⟩
    · rw [hldef, mul_one_div, div_le_one (by positivity)]; exact le_add_of_nonneg_left
        (add_nonneg zero_le_one hk₁.le)
    · have hd' : l * s ≤ δ₀ := (mul_le_of_le_one_left hs.1 hl1).trans
        (hs.2.trans (min_le_right _ _))
      have hφs := hφ0 s (hs.2.trans (min_le_left _ _))
      have hd0 : 0 ≤ l * s := mul_nonneg hl.le hs.1
      show j (G (E (m (s, u)))) = _
      rw [hend₀ _ ⟨by simp [m, hφs]; exact hd0, by simp [m, hφs]; exact hd'⟩ (hmu hu)]
      simp [m, hφs]
      ring_nf

end FarFloer.Contact
