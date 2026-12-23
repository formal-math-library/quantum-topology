/-
The closed page of an open book as an oriented surface with boundary.
-/
import Canon.Lemmas.FloerApplications.Contact.Diagram.Proofs.DoubleSurface
import Canon.Lemmas.FloerApplications.Contact.SuperlevelSurface
import Canon.Lemmas.Topology.FinitePieces

/-!
# The closed page as a bordered surface

In the double of a page the closed page of angle `π` is the part where a second height, that of
the angle turned back by a quarter, is not negative.  So it is a compact oriented surface whose
boundary is the binding, one circle for each component.

## Main results

* `FarFloer.Contact.exists_pageSurface`: the surface.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FarFloer.Contact

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}

/-- A tube with its discs turned by a quarter. -/
def quarterTurnTube (T : Knot.Tube L) : Knot.Tube L where
  toFun i p := T i (p.1, Complex.I * p.2)
  contMDiff' i := (T.contMDiff i).comp (contMDiff_fst.prodMk
    ((((ContinuousLinearMap.mul ℝ ℂ) Complex.I).contDiff.contMDiff).comp contMDiff_snd))
  periodic' i t w := T.periodic i t _
  mfderiv_injective' i p := by
    have hJ : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
        (fun q : ℝ × ℂ => (q.1, Complex.I * q.2)) p
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          (((ContinuousLinearMap.mul ℝ ℂ) Complex.I).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) :=
      (hasMFDerivAt_fst (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) (x := p)).prodMk
        ((((ContinuousLinearMap.mul ℝ ℂ) Complex.I).hasFDerivAt.hasMFDerivAt).comp p
          (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) (x := p)))
    have hT := ((T.contMDiff i) (p.1, Complex.I * p.2)).mdifferentiableAt (by simp)
    rw [show (fun q : ℝ × ℂ => T i (q.1, Complex.I * q.2)) =
        T i ∘ (fun q : ℝ × ℂ => (q.1, Complex.I * q.2)) from rfl,
      (hT.hasMFDerivAt.comp p hJ).mfderiv]
    refine (T.mfderiv_injective i _).comp ?_
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext h1 (mul_left_cancel₀ Complex.I_ne_zero h2)
  injective' i j s t w w' h := by
    obtain ⟨h1, h2, h3⟩ := T.injective h
    exact ⟨h1, mul_left_cancel₀ Complex.I_ne_zero h2, h3⟩
  core' i t := by rw [mul_zero]; exact T.core i t

/-- **The closed page as a bordered surface.**  The binding with the page of angle `π` is a
compact connected oriented surface embedded in the manifold, with boundary the binding, one circle
for each component, into which maps are smooth where they are smooth in the manifold. -/
theorem exists_pageSurface [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (o : Manifold.Orientation (𝓡 3) M) {T : Knot.Tube L} (hn : 0 < n)
    (hsm : ∀ x ∉ ⋃ i, range (L i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π x ∧ ‖π x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x ≠ 0)
    (hπ : ∀ i t (w : ℂ), w ≠ 0 → π (T i (t, w)) = w / (‖w‖ : ℂ)) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : ChartedSpace (EuclideanHalfSpace 2) P)
      (_ : IsManifold (𝓡∂ 2) ∞ P) (_ : CompactSpace P) (_ : T2Space P) (_ : ConnectedSpace P)
      (_ : Manifold.Orientation (𝓡∂ 2) P) (j : P → M),
      IsEmbedding j ∧ ContMDiff (𝓡∂ 2) (𝓡 3) ∞ j ∧
      (∀ x, Injective (mfderiv (𝓡∂ 2) (𝓡 3) j x)) ∧
      range j = (⋃ i, range (L i)) ∪ {q | π q = -1} ∧
      (𝓡∂ 2).boundary P = j ⁻¹' ⋃ i, range (L i) ∧
      Nat.card (ConnectedComponents ((𝓡∂ 2).boundary P)) = n ∧
      ∀ {E H Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
        {J : ModelWithCorners ℝ E H} [TopologicalSpace Z] [ChartedSpace H Z] {g : Z → P}
        {s : Set Z}, ContMDiffOn J (𝓡 3) ∞ (j ∘ g) s → ContMDiffOn J (𝓡∂ 2) ∞ g s := by
  classical
  set B := ⋃ i, range (L i)
  obtain ⟨X, _, _, _, _, _, ι, -, ⟨R⟩, hemb, hι, hιinj, hrange, -, -, -, -, -, hlift⟩ :=
    exists_doubleSurface o hsm hπ
  let π' : M → ℂ := fun x => -Complex.I * π x
  let T' := quarterTurnTube T
  have hπ' : ∀ i t (w : ℂ), w ≠ 0 → π' (T' i (t, w)) = w / (‖w‖ : ℂ) := fun i t w hw => by
    show -Complex.I * π (T i (t, Complex.I * w)) = _
    rw [hπ i t _ (mul_ne_zero Complex.I_ne_zero hw), norm_mul, Complex.norm_I, one_mul,
      ← mul_div_assoc, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hs' : ∀ x ∉ B, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ π' x := fun x hx =>
    ((ContinuousLinearMap.mul ℝ ℂ) (-Complex.I)).contDiff.contMDiff.contMDiffAt.comp x (hsm x hx).1
  set h : X → ℝ := fun y => bookHeight π' T' (ι y) with hh
  have hhs : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ h := (contMDiff_bookHeight hs' hπ').comp hι
  have hcases : ∀ y, ι y ∈ B ∨ π (ι y) = 1 ∨ π (ι y) = -1 := fun y =>
    hrange.le (mem_range_self y)
  have hnonneg : ∀ y, 0 ≤ h y ↔ ι y ∈ B ∨ π (ι y) = -1 := fun y => by
    rw [hh, nonneg_bookHeight_iff]
    refine or_congr_right' fun hB => ?_
    rcases (hcases y).resolve_left hB with he | he <;> simp [π', he]
    norm_num [Complex.ext_iff]
  have hzero : ∀ y, h y = 0 ↔ ι y ∈ B := fun y => by
    rw [hh, bookHeight_eq_zero_iff (π := π') fun x hx => by
      show ‖-Complex.I * π x‖ = 1
      rw [norm_mul, norm_neg, Complex.norm_I, one_mul, (hsm x hx).2.1]]
    refine ⟨fun h0 => h0.elim id fun h1 => ?_, Or.inl⟩
    by_contra hB
    rcases (hcases y).resolve_left hB with he | he <;>
      simp [π', he, Complex.ext_iff] at h1
  have hreg : ∀ y, h y = 0 → Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) h y) := by
    intro y hy
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 ((hzero y).1 hy)
    have : Nonempty X := ⟨y⟩
    let f : ℝ → M := fun r => T i (t, (r : ℂ))
    have hfm : ∀ r, f r ∈ range ι := fun r => by
      rw [hrange]
      rcases lt_trichotomy r 0 with hr | rfl | hr
      · refine Or.inr (Or.inr ?_)
        rw [hπ i t _ (by exact_mod_cast hr.ne), Complex.norm_real, Real.norm_of_nonpos hr.le,
          Complex.ofReal_neg, div_neg, div_self (by exact_mod_cast hr.ne)]
      · exact Or.inl (mem_iUnion.2 ⟨i, t, by simp [f, T.core]⟩)
      · refine Or.inr (Or.inl ?_)
        rw [hπ i t _ (by exact_mod_cast hr.ne'), Complex.norm_real, Real.norm_of_nonneg hr.le,
          div_self (by exact_mod_cast hr.ne')]
    let c : ℝ → X := fun r => invFun ι (f r)
    have hcf : ι ∘ c = f := funext fun r => invFun_eq (hfm r)
    have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ c := contMDiffOn_univ.1 (hlift (by
      rw [hcf]
      exact ((T.contMDiff i).comp
        (contMDiff_const.prodMk Complex.ofRealCLM.contDiff.contMDiff)).contMDiffOn))
    have hc0 : c 0 = y := hemb.injective (by
      rw [← comp_apply (f := ι), hcf, ← ht]
      simp [f, T.core])
    have he : h ∘ c =ᶠ[𝓝 (0 : ℝ)] fun r => -r := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (one_half_pos (α := ℝ))] with r hr
      show bookHeight π' T' ((ι ∘ c) r) = -r
      rw [hcf, show f r = T' i (t, -Complex.I * r) by
        show T i (t, (r : ℂ)) = T i (t, Complex.I * (-Complex.I * r))
        rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul],
        bookHeight_eq_im hπ' i]
      · simp
      · simpa using (mem_ball_zero_iff.1 hr).le
    have h1 := mfderiv_comp_apply (0 : ℝ) ((hhs (c 0)).mdifferentiableAt (by simp))
      ((hc 0).mdifferentiableAt (by simp)) (1 : ℝ)
    rw [he.mfderiv_eq, hc0, mfderiv_eq_fderiv] at h1
    let D : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
      (show EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ from mfderiv (𝓡 2) 𝓘(ℝ, ℝ) h y).toLinearMap
    refine LinearMap.surjective_of_ne_zero (f := D) fun h0 => ?_
    have h2 : fderiv ℝ (fun r : ℝ => -r) 0 1 = 0 := h1.trans (LinearMap.congr_fun h0 _)
    simp at h2
  obtain ⟨_, _, hval, hbij, hbd, ⟨oP⟩, hfac⟩ := exists_superlevelSurface R hhs hreg
  let j : {y | 0 ≤ h y} → M := ι ∘ Subtype.val
  have hjr : range j = B ∪ {q | π q = -1} := by
    ext q
    constructor
    · rintro ⟨y, rfl⟩
      exact (hnonneg y).1 y.2
    · intro hq
      obtain ⟨y, rfl⟩ := hrange.ge (show q ∈ B ∨ π q = 1 ∨ π q = -1 from
        hq.elim Or.inl fun h => Or.inr (Or.inr h))
      exact ⟨⟨y, (hnonneg y).2 hq⟩, rfl⟩
  have hje : IsEmbedding j := hemb.comp IsEmbedding.subtypeVal
  have hconn : IsConnected (B ∪ {q | π q = -1}) := by
    have hp : IsConnected ({q | π q = -1} \ B) := by
      have := (isPathConnected_page hn hsm hπ (-1)).isConnected
      simpa using this
    refine hp.subset_closure (fun q hq => Or.inr hq.1) ?_
    intro q hq
    by_cases hqB : q ∈ B
    · obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hqB
      have hc : Continuous fun r : ℝ => T i (t, ((-r : ℝ) : ℂ)) :=
        (T.contMDiff i).continuous.comp (continuous_const.prodMk
          (Complex.continuous_ofReal.comp continuous_neg))
      refine mem_closure_of_tendsto
        (by simpa [T.core] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      refine ⟨?_, notMem_iUnion_range_of_ne_zero T i t (neg_ne_zero.2 hr0)⟩
      show π _ = -1
      rw [hπ i t _ (neg_ne_zero.2 hr0), norm_neg, Complex.norm_real, Real.norm_of_nonneg hr.le,
        neg_div, div_self hr0]
    · exact subset_closure ⟨hq.resolve_left hqB, hqB⟩
  have : ConnectedSpace {y | 0 ≤ h y} := by
    have : ConnectedSpace (range j) := by
      rw [hjr]
      exact isConnected_iff_connectedSpace.1 hconn
    exact hje.toHomeomorph.symm.surjective.connectedSpace hje.toHomeomorph.symm.continuous
  have hbdj : (𝓡∂ 2).boundary {y | 0 ≤ h y} = j ⁻¹' B := by
    rw [hbd]
    exact Set.ext fun y => hzero y
  refine ⟨{y | 0 ≤ h y}, inferInstance, inferInstance, inferInstance,
    isCompact_iff_compactSpace.1 (isClosed_le continuous_const hhs.continuous).isCompact,
    inferInstance, this, oP, j, hje, hι.comp hval, fun x => ?_, hjr, hbdj, ?_, fun hg => ?_⟩
  · rw [mfderiv_comp x ((hι _).mdifferentiableAt (by simp))
      ((hval x).mdifferentiableAt (by simp))]
    exact (hιinj _).comp (hbij x).1
  · rw [hbdj]
    have hsub : B ⊆ range j := fun q hq => hjr.ge (Or.inl hq)
    have hcpt : ∀ i, IsCompact (range (L i)) := fun i => by
      rw [← (L.periodic i).image_Icc Real.two_pi_pos 0]
      exact isCompact_Icc.image (L.contMDiff i).continuous
    let C : Fin n → Set {y | 0 ≤ h y} := fun i => j ⁻¹' range (L i)
    have hCc : ∀ i, IsConnected (C i) := fun i => by
      have hc : IsConnected (range (L i)) := isConnected_range (L.contMDiff i).continuous
      refine ⟨?_, (hje.isInducing.isPreconnected_image).1 ?_⟩
      · obtain ⟨q, hq⟩ := hc.nonempty
        obtain ⟨y, rfl⟩ := hsub (mem_iUnion.2 ⟨i, hq⟩)
        exact ⟨y, hq⟩
      · rw [image_preimage_eq_of_subset fun q hq => hsub (mem_iUnion.2 ⟨i, hq⟩)]
        exact hc.isPreconnected
    rw [show j ⁻¹' B = ⋃ i, C i from preimage_iUnion,
      FinitePieces.card_connectedComponents hCc
        (fun i => (hcpt i).isClosed.preimage hje.continuous)
        fun i k hik => (show Disjoint (range (L i)) (range (L k)) from disjoint_left.2
          fun _ ⟨s, hs⟩ ⟨t, ht⟩ => hik (L.injective (hs.trans ht.symm)).1).preimage j, Nat.card_fin]
  · exact hfac (hlift hg)

end FarFloer.Contact
