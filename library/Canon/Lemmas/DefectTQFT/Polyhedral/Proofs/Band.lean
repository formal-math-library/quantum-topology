/-
Bands of constant width at a line in a space of dimension three.
-/
import Canon.Lemmas.DefectTQFT.Polyhedral.Tube
import Canon.Lemmas.Manifold3.AxisGerm.Proofs.Straightening

/-!
# Bands at a line

Where two tubes of a line meet, one of them can be changed near their common point so that the two
agree on a half-plane.  So the half-planes of finitely many tubes fit together to a band at a
compact piece of the line, and a narrow band is embedded.

## Main results

* `CutOpen.IsTube.exists_matched`: tubes that agree on a half-plane.
* `CutOpen.IsTube.exists_embedded_band`: embedded bands.
-/

open Set Filter Topology ComplexConjugate

namespace CutOpen.IsTube

universe u

variable {X : Type u} [TopologicalSpace X] {K L : Set X} {f g : ℂ × ℝ → X}

/-- Where two tubes meet on the line, the first can be changed to agree with the second on the
half-plane of real positive numbers. -/
theorem exists_matched (hf : IsTube L f) (hg : IsTube L g) {s t : ℝ}
    (h : f (0, s) = g (0, t)) {U : Set (ℂ × ℝ)} (hU : U ∈ 𝓝 (0, s)) :
    ∃ T : ℂ × ℝ ≃ₜ ℂ × ℝ, (∀ p ∉ U, T p = p) ∧ (∀ x : ℝ, T (0, x) = (0, x)) ∧
      ∀ᶠ q : ℝ × ℝ in 𝓝 (0, s), ∃ t', f (0, q.2) = g (0, t') ∧ f (T (q.1, q.2)) = g (q.1, t') := by
  let F := hf.isOpenEmbedding.toOpenPartialHomeomorph f
  let G := hg.isOpenEmbedding.toOpenPartialHomeomorph g
  have hFs {x : X} : x ∈ range f → f (F.symm x) = x :=
    hf.isOpenEmbedding.toOpenPartialHomeomorph_right_inv
  have hGs {x : X} : x ∈ range g → g (G.symm x) = x :=
    hg.isOpenEmbedding.toOpenPartialHomeomorph_right_inv
  let H := G.trans F.symm
  have hHs (p : ℂ × ℝ) : p ∈ H.source ↔ g p ∈ range f := by
    simp [H, F, G]
  have hHt (p : ℂ × ℝ) : p ∈ H.target ↔ f p ∈ range g := by
    simp [H, F, G]
  have hH {p : ℂ × ℝ} (hp : p ∈ H.source) : f (H p) = g p := hFs ((hHs p).1 hp)
  have hH' {p : ℂ × ℝ} (hp : p ∈ H.target) : g (H.symm p) = f p := hGs ((hHt p).1 hp)
  have hax {x : ℝ} (hx : (0, x) ∈ H.source) : H (0, x) = (0, (H (0, x)).2) :=
    Prod.ext ((hf.mem_iff _).1 (hH hx ▸ (hg.mem_iff _).2 rfl)) rfl
  have hax' {x : ℝ} (hx : (0, x) ∈ H.target) : H.symm (0, x) = (0, (H.symm (0, x)).2) :=
    Prod.ext ((hg.mem_iff _).1 (hH' hx ▸ (hf.mem_iff _).2 rfl)) rfl
  -- the change of the coordinate on the axis
  have hcont : Continuous fun x : ℝ => ((0, x) : ℂ × ℝ) := by fun_prop
  let κ : OpenPartialHomeomorph ℝ ℝ :=
    { toFun := fun x => (H (0, x)).2
      invFun := fun x => (H.symm (0, x)).2
      source := {x | (0, x) ∈ H.source}
      target := {x | (0, x) ∈ H.target}
      map_source' := fun x hx => by
        rw [mem_ofPred_eq, ← hax hx]
        exact H.map_source hx
      map_target' := fun x hx => by
        rw [mem_ofPred_eq, ← hax' hx]
        exact H.map_target hx
      left_inv' := fun x hx => by rw [← hax hx, H.left_inv hx]
      right_inv' := fun x hx => by rw [← hax' hx, H.right_inv hx]
      open_source := H.open_source.preimage hcont
      open_target := H.open_target.preimage hcont
      continuousOn_toFun := continuous_snd.comp_continuousOn
        (H.continuousOn.comp hcont.continuousOn fun x hx => hx)
      continuousOn_invFun := continuous_snd.comp_continuousOn
        (H.symm.continuousOn.comp hcont.continuousOn fun x hx => hx) }
  let τ : ℂ × ℝ ≃ₜ ℂ × ℝ := (Homeomorph.refl ℂ).prodCongr (Homeomorph.addRight s)
  let h₀ := (τ.toOpenPartialHomeomorph.trans
    (((OpenPartialHomeomorph.refl ℂ).prod κ.symm).trans H)).trans τ.symm.toOpenPartialHomeomorph
  have hs₀ (p : ℂ × ℝ) : p ∈ h₀.source ↔
      (0, p.2 + s) ∈ H.target ∧ (p.1, κ.symm (p.2 + s)) ∈ H.source := by
    simp [h₀, τ, κ]
  have hh₀ (p : ℂ × ℝ) : τ (h₀ p) = H (p.1, κ.symm (p.2 + s)) := τ.apply_symm_apply _
  have hκ {x : ℝ} (hx : (0, x) ∈ H.target) : H (0, κ.symm x) = (0, x) := by
    show H (0, (H.symm (0, x)).2) = _
    rw [← hax' hx, H.right_inv hx]
  have hmem : (0, s) ∈ H.target := (hHt _).2 ⟨_, h.symm⟩
  have h0 : 0 ∈ h₀.source := (hs₀ 0).2 (by
    rw [Prod.snd_zero, zero_add]
    exact ⟨hmem, κ.map_target hmem⟩)
  obtain ⟨Φ, hΦx, hΦ⟩ := Manifold3.exists_isotopy_straighten_axis (V := τ ⁻¹' U)
    (h₀.open_source.mem_nhds h0) h₀.continuousOn h₀.injOn
    (fun x hx => τ.injective ((hh₀ _).trans (hκ ((hs₀ _).1 hx).1)))
    (τ.continuous.continuousAt.preimage_mem_nhds (by
      rwa [show τ 0 = (0, s) from Prod.ext rfl (zero_add s)]))
  let T₀ := Φ.slice 1
  refine ⟨τ.symm.trans (T₀.symm.trans τ), fun p hp => ?_, fun x => ?_, ?_⟩
  · have h1 : T₀ (τ.symm p) = τ.symm p := Φ.slice_of_notMem 1 fun h => hp (by simpa using h)
    show τ (T₀.symm (τ.symm p)) = p
    rw [← h1, T₀.symm_apply_apply, τ.apply_symm_apply]
  · show τ (T₀.symm (τ.symm (0, x))) = (0, x)
    rw [show τ.symm (0, x) = (0, x - s) from rfl, ← hΦx 1 (x - s), T₀.symm_apply_apply]
    exact Prod.ext rfl (sub_add_cancel x s)
  · have hc : Continuous fun q : ℝ × ℝ => ((q.1 : ℂ), q.2 - s) := by fun_prop
    have hc0 : Tendsto (fun q : ℝ × ℝ => ((q.1 : ℂ), q.2 - s)) (𝓝 (0, s)) (𝓝 0) :=
      hc.tendsto' _ _ (by simp)
    have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, s), T₀ (h₀ ((q.1 : ℂ), q.2 - s)) = ((q.1 : ℂ), q.2 - s) := by
      rcases hΦ with h | h
      · exact hc0.eventually h
      · filter_upwards [hc0.eventually h] with q hq
        rw [hq, Complex.conj_ofReal]
    filter_upwards [hev, hc0.eventually (h₀.open_source.mem_nhds h0)] with q hq hqs
    obtain ⟨h1, h2⟩ := (hs₀ _).1 hqs
    simp only [sub_add_cancel] at h1 h2
    refine ⟨κ.symm q.2, ?_, ?_⟩
    · rw [← hκ h1]
      exact hH (κ.map_target h1)
    · show f (τ (T₀.symm (τ.symm ((q.1 : ℂ), q.2)))) = _
      rw [show τ.symm ((q.1 : ℂ), q.2) = ((q.1 : ℂ), q.2 - s) from rfl, ← hq, T₀.symm_apply_apply,
        hh₀]
      simp only [sub_add_cancel]
      exact hH h2

/-- **Bands.**  -/
theorem exists_band [T2Space X] (hK : IsCompact K)
    (hKL : K ⊆ L) {g : X → ℂ × ℝ → X} (hg : ∀ x ∈ K, IsTube L (g x) ∧ g x (0, 0) = x ∧
      ((∀ t, g x (0, t) ∈ K) ∨ ∀ t, g x (0, t) ∈ K ↔ 0 ≤ t)) :
    ∃ (b : X → ℝ → X) (ε : ℝ), 0 < ε ∧ ∀ x ∈ K, ∃ F, IsTube L F ∧ F (0, 0) = x ∧
      ((∃ t, g x (0, t) ∉ K) → F = g x) ∧
      ∀ᶠ t : ℝ in 𝓝 0, F (0, t) ∈ K → ∀ r : ℝ, |r| ≤ ε → b (F (0, t)) r = F (r, t) := by
  classical
  obtain ⟨P, J, x, c, e, hP, hPK, _, hPb, hx, hce, hA, hend, hout, hinj, hcov⟩ :=
    exists_arcs hK hKL hg
  -- the tubes of the arcs, changed near their ends
  have hch (i : J) : ∃ f : ℂ × ℝ → X, IsTube L f ∧ (∀ t : ℝ, f (0, t) = g (x i) (0, t)) ∧
      ∀ ν, ν = c i ∨ ν = e i → ∀ᶠ q : ℝ × ℝ in 𝓝 (0, ν), ∃ t : ℝ,
        g (x i) (0, q.2) = g (g (x i) (0, ν)) (0, t) ∧
          f (q.1, q.2) = g (g (x i) (0, ν)) (q.1, t) := by
    have hgi := (hg _ (hx i)).1
    have hgν (ν : ℝ) (hν : g (x i) (0, ν) ∈ P) := hg _ (hPK hν)
    obtain ⟨m, hm1, hm2⟩ := exists_between (hce i)
    have hlow : {p : ℂ × ℝ | p.2 < m} ∈ 𝓝 ((0, c i) : ℂ × ℝ) :=
      (isOpen_lt continuous_snd continuous_const).mem_nhds hm1
    have hhigh : {p : ℂ × ℝ | m < p.2} ∈ 𝓝 ((0, e i) : ℂ × ℝ) :=
      (isOpen_lt continuous_const continuous_snd).mem_nhds hm2
    obtain ⟨T, hT, hT0, hTg⟩ := hgi.exists_matched (hgν _ (hend i).1).1
      (hgν _ (hend i).1).2.1.symm hlow
    obtain ⟨T', hT', hT'0, hT'g⟩ := hgi.exists_matched (hgν _ (hend i).2).1
      (hgν _ (hend i).2).2.1.symm hhigh
    have hax {T : ℂ × ℝ ≃ₜ ℂ × ℝ} (hT0 : ∀ x : ℝ, T (0, x) = (0, x)) (p : ℂ × ℝ) :
        (T p).1 = 0 ↔ p.1 = 0 := by
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h1 : T p = T (0, (T p).2) := (Prod.ext h rfl : T p = (0, (T p).2)).trans (hT0 _).symm
        exact congrArg Prod.fst (T.injective h1)
      · rw [show p = (0, p.2) from Prod.ext h rfl, hT0]
    refine ⟨(g (x i) ∘ T) ∘ T', (hgi.comp (hax hT0)).comp (hax hT'0), fun t => ?_, ?_⟩
    · show g (x i) (T (T' (0, t))) = _
      rw [hT'0, hT0]
    · have hc (ν : ℝ) : Tendsto (fun q : ℝ × ℝ => ((q.1 : ℂ), q.2)) (𝓝 (0, ν)) (𝓝 (0, ν)) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      rintro ν (rfl | rfl)
      · filter_upwards [hTg, (hc _).eventually hlow] with q ⟨t, h1, h2⟩ hq
        refine ⟨t, h1, ?_⟩
        show g (x i) (T (T' (q.1, q.2))) = _
        rw [hT' _ hq.not_gt, h2]
      · have h3 : Tendsto (fun q : ℝ × ℝ => T' ((q.1 : ℂ), q.2)) (𝓝 (0, e i)) (𝓝 (0, e i)) := by
          have := (T'.continuous.tendsto (0, e i)).comp (hc (e i))
          rwa [hT'0] at this
        filter_upwards [hT'g, h3.eventually hhigh] with q ⟨t, h1, h2⟩ hq
        refine ⟨t, h1, ?_⟩
        show g (x i) (T (T' (q.1, q.2))) = _
        rw [hT _ hq.not_gt, h2]
  choose f hf hf0 hfν using hch
  choose i t ht hit using hcov
  let b (y : X) (r : ℝ) : X := if hy : y ∈ K then f (i y hy) (r, t y hy) else y
  -- the axes of the tubes
  have hpt (j : J) {s s' : ℝ} (h : g (x j) (0, s) = g (x j) (0, s')) : s = s' :=
    congrArg Prod.snd ((hg _ (hx j)).1.isOpenEmbedding.injective h)
  have hmem {y : X} (hy : y ∈ K) (hyP : y ∉ P) : t y hy ∈ Ioo (c (i y hy)) (e (i y hy)) := by
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc (ht y hy) with h | h | h
    · exact absurd (hit y hy ▸ h ▸ (hend (i y hy)).1) hyP
    · exact absurd (hit y hy ▸ h ▸ (hend (i y hy)).2) hyP
    · exact h
  have huniq (j : J) (s : ℝ) (hs : s ∈ Ioo (c j) (e j)) (y : X) (hy : y ∈ K)
      (h : y = g (x j) (0, s)) : i y hy = j ∧ t y hy = s := by
    have h1 := (hit y hy).trans h
    have h2 := hinj _ _ _ (hmem hy (h ▸ hout j s hs)) s hs h1
    rw [h2] at h1
    exact ⟨h2, hpt j h1⟩
  -- near the cut points
  have hcut (z : X) (hzP : z ∈ P) : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0),
      g z (0, q.2) ∈ K → b (g z (0, q.2)) q.1 = g z (q.1, q.2) := by
    have hz := hPK hzP
    have hz0 := (hg z hz).2.1
    have hzc : Tendsto (fun q : ℝ × ℝ => g z (0, q.2)) (𝓝 (0, 0)) (𝓝 z) := by
      refine Continuous.tendsto' ?_ _ _ hz0
      exact (hg z hz).1.isOpenEmbedding.continuous.comp (by fun_prop)
    have key (j : J) : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), ∀ s ∈ Icc (c j) (e j),
        g (x j) (0, s) = g z (0, q.2) → f j (q.1, s) = g z (q.1, q.2) := by
      have hgj := (hg _ (hx j)).1.isOpenEmbedding
      by_cases hzA : ∃ ν ∈ Icc (c j) (e j), g (x j) (0, ν) = z
      · obtain ⟨ν, hν, rfl⟩ := hzA
        have hν' : ν = c j ∨ ν = e j := by
          rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hν with h | h | h
          exacts [Or.inl h, Or.inr h, absurd hzP (hout j ν h)]
        let G := hgj.toOpenPartialHomeomorph (g (x j))
        have hG (p : ℂ × ℝ) : G.symm (g (x j) p) = p := hgj.toOpenPartialHomeomorph_left_inv
        have hτ : Tendsto (fun q : ℝ × ℝ => (q.1, (G.symm (g (g (x j) (0, ν)) (0, q.2))).2))
            (𝓝 (0, 0)) (𝓝 (0, ν)) := by
          refine (continuous_fst.tendsto' _ _ rfl).prodMk_nhds ?_
          have h1 := (G.continuousAt_symm (x := g (x j) (0, ν)) ⟨_, trivial, rfl⟩).tendsto.comp hzc
          rw [hG] at h1
          exact (continuous_snd.tendsto _).comp h1
        filter_upwards [hτ.eventually (hfν j ν hν')] with q ⟨t', h1, h2⟩ s hs h
        rw [← h, hG] at h1 h2
        obtain rfl : t' = q.2 := congrArg Prod.snd
          ((hg _ hz).1.isOpenEmbedding.injective (h1.symm.trans h))
        exact h2
      · have hcl : IsClosed ((fun s : ℝ => g (x j) (0, s)) '' Icc (c j) (e j)) :=
          (isCompact_Icc.image (hgj.continuous.comp (by fun_prop))).isClosed
        filter_upwards [hzc.eventually (hcl.isOpen_compl.mem_nhds fun ⟨ν, hν, h⟩ => hzA ⟨ν, hν, h⟩)]
          with q hq s hs h
        exact absurd ⟨s, hs, h⟩ hq
    filter_upwards [eventually_all.2 key] with q hq hqK
    exact (dif_pos hqK).trans (hq _ _ (ht _ hqK) (hit _ hqK))
  have hcut' (z : X) (hzP : z ∈ P) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ t : ℝ in 𝓝 0,
      g z (0, t) ∈ K → ∀ r : ℝ, |r| ≤ ε → b (g z (0, t)) r = g z (r, t) := by
    have h := hcut z hzP
    rw [nhds_prod_eq, eventually_prod_iff] at h
    obtain ⟨p, hp, p', hp', h⟩ := h
    obtain ⟨δ, hδ, hpδ⟩ := Metric.eventually_nhds_iff.1 hp
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    filter_upwards [hp'] with t ht htK r hr
    exact h (hpδ (by simpa using hr.trans_lt hε.2)) ht htK
  obtain ⟨ε, hε, hε0⟩ := (((eventually_all_finite hP).2 hcut').and self_mem_nhdsWithin).exists
  refine ⟨b, ε, hε0, fun z hz => ?_⟩
  by_cases hzP : z ∈ P
  · exact ⟨g z, (hg z hz).1, (hg z hz).2.1, fun _ => rfl, hε z hzP⟩
  · have hs := hmem hz hzP
    set s := t z hz
    let T : ℂ × ℝ ≃ₜ ℂ × ℝ := (Homeomorph.refl ℂ).prodCongr (Homeomorph.addRight s)
    refine ⟨f (i z hz) ∘ T, (hf _).comp fun p => Iff.rfl, ?_, fun h => absurd (hPb z hz h) hzP, ?_⟩
    · show f (i z hz) (0, 0 + s) = z
      rw [zero_add, hf0]
      exact hit z hz
    · have hc : Tendsto (fun t : ℝ => t + s) (𝓝 0) (𝓝 s) :=
        (continuous_id.add continuous_const).tendsto' _ _ (zero_add s)
      filter_upwards [hc.eventually (isOpen_Ioo.mem_nhds hs)] with u hu huK r _
      have h := huniq (i z hz) _ hu _ huK (hf0 _ _)
      refine (dif_pos huK).trans ?_
      rw [h.1, h.2]
      rfl

/-- Near a point of the line its band is the half-plane of a tube. -/
theorem eventually_band_eq (hKL : K ⊆ L) {F : ℂ × ℝ → X} (hF : IsTube L F) {x : X}
    (hx : F (0, 0) = x) {b : X → ℝ → X} {R : Set ℝ}
    (h : ∀ᶠ t : ℝ in 𝓝 0, F (0, t) ∈ K → ∀ r ∈ R, b (F (0, t)) r = F (r, t)) :
    ∃ τ : X → ℝ, ContinuousAt τ x ∧ τ x = 0 ∧
      ∀ᶠ y in 𝓝[K] x, F (0, τ y) = y ∧ ∀ r ∈ R, b y r = F (r, τ y) := by
  let G := hF.isOpenEmbedding.toOpenPartialHomeomorph F
  have hG (p : ℂ × ℝ) : G.symm (F p) = p := hF.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
  have hc : ContinuousAt (fun y => (G.symm y).2) x :=
    continuous_snd.continuousAt.comp (G.continuousAt_symm ⟨(0, 0), trivial, hx⟩)
  have h0 : (G.symm x).2 = 0 := by rw [← hx, hG]
  refine ⟨_, hc, h0, ?_⟩
  have h1 := hc.tendsto
  rw [h0] at h1
  filter_upwards [nhdsWithin_le_nhds (h1.eventually h), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (hF.isOpenEmbedding.isOpen_range.mem_nhds ⟨_, hx⟩)]
    with y hy hyK ⟨⟨z, t⟩, hzt⟩
  obtain rfl : z = 0 := (hF.mem_iff (z, t)).1 (hzt ▸ hKL hyK)
  rw [← hzt, hG] at hy
  rw [← hzt, hG]
  exact ⟨rfl, hy (hzt ▸ hyK)⟩

/-- Near a point of the band the tube meets it in a half-plane. -/
theorem eventually_exists_band_eq_iff (hKL : K ⊆ L) {F : ℂ × ℝ → X} (hF : IsTube L F) {x : X}
    (hx : F (0, 0) = x) (hxK : x ∈ K) {b : X → ℝ → X} {R : Set ℝ}
    (hb : IsEmbedding (fun q : K × R => b q.1 q.2))
    (h : ∀ᶠ t : ℝ in 𝓝 0, F (0, t) ∈ K → ∀ r ∈ R, b (F (0, t)) r = F (r, t)) {r₀ : ℝ}
    (hr₀ : r₀ ∈ R) : ∀ᶠ p : ℂ × ℝ in 𝓝 (r₀, 0), ∀ r ∈ R,
      (∃ y ∈ K, b y r = F p) ↔ F (0, p.2) ∈ K ∧ (r : ℂ) = p.1 := by
  obtain ⟨τ, -, hτ0, hτ⟩ := eventually_band_eq hKL hF hx h
  have h0 : b x r₀ = F (r₀, 0) := by
    obtain ⟨-, h⟩ := hτ.self_of_nhdsWithin hxK
    rw [h r₀ hr₀, hτ0]
  rw [nhdsWithin_eq_map_subtype_coe hxK, eventually_map] at hτ
  have h1 : ∀ᶠ q : K × R in 𝓝 (⟨x, hxK⟩, ⟨r₀, hr₀⟩),
      F (0, τ q.1) = q.1 ∧ ∀ r ∈ R, b q.1 r = F (r, τ q.1) :=
    (continuous_fst.tendsto ((⟨x, hxK⟩, ⟨r₀, hr₀⟩) : K × R)).eventually hτ
  rw [hb.isInducing.nhds_eq_comap, eventually_comap] at h1
  replace h1 : ∀ᶠ y in 𝓝 (F (r₀, 0)), ∀ q : K × R, b q.1 q.2 = y →
      F (0, τ q.1) = q.1 ∧ ∀ r ∈ R, b q.1 r = F (r, τ q.1) := h0 ▸ h1
  filter_upwards [hF.isOpenEmbedding.continuous.continuousAt.eventually h1,
    (continuous_snd.tendsto ((r₀ : ℂ), (0 : ℝ))).eventually h] with p hp hp' r hr
  constructor
  · rintro ⟨y, hy, hyr⟩
    obtain ⟨h2, h3⟩ := hp (⟨y, hy⟩, ⟨r, hr⟩) hyr
    have h4 := hF.isOpenEmbedding.injective ((h3 r hr).symm.trans hyr)
    rw [← h4]
    exact ⟨h2.symm ▸ hy, rfl⟩
  · rintro ⟨h2, h3⟩
    exact ⟨_, h2, by rw [hp' h2 r hr, h3]⟩

/-- **Bands of constant width.** -/
theorem exists_embedded_band [T2Space X] (hK : IsCompact K)
    (hKL : K ⊆ L) {g : X → ℂ × ℝ → X} (hg : ∀ x ∈ K, IsTube L (g x) ∧ g x (0, 0) = x ∧
      ((∀ t, g x (0, t) ∈ K) ∨ ∀ t, g x (0, t) ∈ K ↔ 0 ≤ t)) :
    ∃ (b : X → ℝ → X) (ε : ℝ), 0 < ε ∧ IsEmbedding (fun q : K × Icc 0 ε => b q.1 q.2) ∧
      ∀ x ∈ K, ∃ F, IsTube L F ∧ F (0, 0) = x ∧ ((∃ t, g x (0, t) ∉ K) → F = g x) ∧
      ∀ᶠ t : ℝ in 𝓝 0, F (0, t) ∈ K → ∀ r ∈ Icc 0 ε, b (F (0, t)) r = F (r, t) := by
  obtain ⟨b, ε, hε, hb⟩ := exists_band hK hKL hg
  choose! F hF hFx hFg hFb using hb
  choose! τ hτ hτx hτb using fun x hx => eventually_band_eq hKL (hF x hx) (hFx x hx) (hFb x hx)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let B (q : K × ℝ) : X := b q.1 q.2
  have hBF (x : K) (r : ℝ) (hr : |r| < ε) : ∀ᶠ q : K × ℝ in 𝓝 (x, r), F x (0, τ x q.1) = q.1 ∧
      B q = F x (q.2, τ x q.1) := by
    have h1 := hτb x x.2
    rw [nhdsWithin_eq_map_subtype_coe x.2] at h1
    have h2 : ∀ᶠ r in 𝓝 r, |r| < ε := (isOpen_lt continuous_abs continuous_const).mem_nhds hr
    filter_upwards [continuous_fst.continuousAt.eventually (eventually_map.1 h1),
      continuous_snd.continuousAt.eventually h2] with q hq hq'
    exact ⟨hq.1, hq.2 _ hq'.le⟩
  have hBc (x : K) (r : ℝ) (hr : |r| < ε) : ContinuousAt B (x, r) := by
    refine ContinuousAt.congr ?_ ((hBF x r hr).mono fun q hq => hq.2.symm)
    refine (hF x x.2).isOpenEmbedding.continuous.continuousAt.comp ?_
    refine (Complex.continuous_ofReal.comp continuous_snd).continuousAt.prodMk ?_
    exact ContinuousAt.comp (f := fun q : K × ℝ => (q.1 : X)) (hτ x x.2)
      (continuous_subtype_val.comp continuous_fst).continuousAt
  have hBi (x : K) (r : ℝ) (hr : |r| < ε) : ∃ u ∈ 𝓝 (x, r), InjOn B u := by
    refine ⟨_, hBF x r hr, fun q hq q' hq' h => ?_⟩
    have h1 := (hF x x.2).isOpenEmbedding.injective (hq.2.symm.trans (h.trans hq'.2))
    have h2 : τ x q.1 = τ x q'.1 := congrArg Prod.snd h1
    exact Prod.ext (Subtype.ext (hq.1.symm.trans (h2 ▸ hq'.1)))
      (Complex.ofReal_injective (congrArg Prod.fst h1))
  have hB0 (x : K) : B (x, 0) = x := by
    have h := (hBF x 0 (by simpa using hε)).self_of_nhds
    exact h.2.trans h.1
  obtain ⟨t, ht, hti⟩ := Set.InjOn.exists_mem_nhdsSet (f := B) (s := univ ×ˢ {0})
    (by
      rintro ⟨x, r⟩ ⟨-, rfl : r = 0⟩ ⟨y, r'⟩ ⟨-, rfl : r' = 0⟩ h
      exact Prod.ext (Subtype.ext ((hB0 x).symm.trans (h.trans (hB0 y)))) rfl)
    (isCompact_univ.prod isCompact_singleton)
    (by
      rintro ⟨x, r⟩ ⟨-, rfl : r = 0⟩
      exact hBc x 0 (by simpa using hε))
    (by
      rintro ⟨x, r⟩ ⟨-, rfl : r = 0⟩
      exact hBi x 0 (by simpa using hε))
  rw [isCompact_univ.nhdsSet_prod_eq isCompact_singleton, nhdsSet_univ, nhdsSet_singleton,
    mem_prod_iff] at ht
  obtain ⟨v, hv, w, hw, hvw⟩ := ht
  obtain ⟨δ, hδ, hwδ⟩ := Metric.mem_nhds_iff.1 hw
  obtain ⟨η, hη, hηm⟩ := exists_between (lt_min hε hδ)
  have hηε (r : ℝ) (hr : r ∈ Icc 0 η) : |r| < ε := by
    rw [abs_of_nonneg hr.1]
    exact hr.2.trans_lt (hηm.trans_le (min_le_left _ _))
  refine ⟨b, η, hη, ?_, fun x hx => ⟨F x, hF x hx, hFx x hx, hFg x hx, ?_⟩⟩
  · refine (Continuous.isClosedEmbedding (f := fun q : K × Icc 0 η => b q.1 q.2) ?_ ?_).isEmbedding
    · refine continuous_iff_continuousAt.2 fun q => ?_
      exact ContinuousAt.comp (f := fun q : K × Icc 0 η => (q.1, (q.2 : ℝ)))
        (hBc q.1 q.2 (hηε _ q.2.2)) (by fun_prop)
    · intro q q' h
      have hm (q : K × Icc 0 η) : (q.1, (q.2 : ℝ)) ∈ t := hvw ⟨mem_top.1 hv ▸ trivial, hwδ (by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg q.2.2.1]
        exact q.2.2.2.trans_lt (hηm.trans_le (min_le_right _ _)))⟩
      have := Prod.ext_iff.1 (hti (hm q) (hm q') h)
      exact Prod.ext this.1 (Subtype.ext this.2)
  · exact (hFb x hx).mono fun t ht htK r hr => ht htK r (hηε r hr).le

end CutOpen.IsTube
