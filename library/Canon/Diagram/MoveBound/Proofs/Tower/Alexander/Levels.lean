/-
Parts of tubes about one level.
-/
import Canon.Diagram.MoveBound.Proofs.Tower.Alexander.Cuts

/-!
# Cuts at levels

A part between two heights that are no levels bounds, with its cells, a prism and is the whole
surface if this is connected.  A part with a free inside at a level is either the whole surface,
closed by that inside, or splits off from it as a prism.

## Main statements

* `LowDimensionalTopology.Tower.Layering.body_eq_prism`.
* `LowDimensionalTopology.Tower.Layering.exists_cut_at_level`.
-/

open Set Jordan Metric

noncomputable section

namespace LowDimensionalTopology.Tower.Layering

variable {D : Layering} {σ : Fin D.tubeCount → Option (ℝ × ℝ)} {e : Fin D.tubeCount}
  {q r : ℝ × ℝ} {t c d : ℝ}

/-- Membership in the tubes other than one, with the pieces at some heights. -/
theorem atLevel_mem_rest {z : ℂ} {S : Set ℝ} :
    atLevel t z ∈ ((⋃ e', ⋃ (_ : e' ≠ e),
        ⋃ q ∈ σ e', tubeSet (D.cornerCount e') (D.corner e') q.1 q.2) ∪
      ⋃ h, ⋃ (_ : h ∈ S), atLevel h '' D.cap σ h) ↔
      (∃ e', e' ≠ e ∧ ∃ q ∈ σ e', t ∈ Icc q.1 q.2 ∧ z ∈ D.polygon e' t) ∨
        t ∈ S ∧ z ∈ D.cap σ t := by
  simp only [mem_union, mem_iUnion, atLevel_mem_tubeSet, atLevel_mem_image, exists_prop]
  refine or_congr Iff.rfl ⟨?_, fun h => ⟨t, h.1, rfl, h.2⟩⟩
  rintro ⟨h, hS, rfl, hz⟩
  exact ⟨hS, hz⟩

/-- At a clean height that is no level nothing else meets the polygon of a part, and only the cell
meets it if the part ends there. -/
theorem IsClean.not_mem_rest (hc : D.IsClean σ) (hσ : D.IsSpan σ) (hr : r ∈ σ e)
    (ht : t ∈ Icc r.1 r.2) (hlev : ∀ i, D.level i ≠ t) {z : ℂ} (hz : z ∈ D.polygon e t) :
    (∀ e', e' ≠ e → ∀ q ∈ σ e', t ∈ Icc q.1 q.2 → z ∉ D.polygon e' t) ∧
      (r.1 ≠ t → r.2 ≠ t → z ∉ D.cap σ t) := by
  refine ⟨fun e' he q hq hq' h => (hσ.disjoint_polygon hlev he hq hq' hr ht).le_bot ⟨h, hz⟩,
    fun h₁ h₂ h => (hc.disjoint_cap hσ hlev hr ht ⟨fun h' => ?_, fun h' => ?_⟩).le_bot ⟨h, hz⟩⟩
  · obtain ⟨q, hq, hq'⟩ := D.mem_starts.1 h'
    exact h₁ (Option.mem_unique hq hr ▸ hq')
  · obtain ⟨q, hq, hq'⟩ := D.mem_stops.1 h'
    exact h₂ (Option.mem_unique hq hr ▸ hq')

/-- Where a part ends at a height that is no level, the piece is its cell, free of the others. -/
theorem IsClean.cap_end (hc : D.IsClean σ) (hσ : D.IsSpan σ) (hr : r ∈ σ e)
    (ht : r.1 = t ∨ r.2 = t) (hlev : ∀ i, D.level i ≠ t) :
    D.cap σ t = cell (D.polygon e t) ∧
      ∀ e', e' ≠ e → ∀ q ∈ σ e', t ∈ Icc q.1 q.2 →
        Disjoint (cell (D.polygon e t)) (D.polygon e' t) := by
  have he := ht.imp (fun h => D.mem_starts.2 ⟨r, hr, h⟩) fun h => D.mem_stops.2 ⟨r, hr, h⟩
  obtain ⟨huniq, hdis⟩ := hc t hlev e he
  exact ⟨cap_eq_cell hσ he huniq, hdis⟩

/-- A part between two heights that are no levels is, with its cells, the whole connected
surface. -/
theorem body_eq_prism (hσ : D.IsSpan σ) (hc : D.IsClean σ) (hconn : IsPreconnected (D.body σ))
    (hr : r ∈ σ e) (h₁ : ∀ i, D.level i ≠ r.1) (h₂ : ∀ i, D.level i ≠ r.2) :
    D.body σ = D.prism e r := by
  have hlt := (hσ e r hr).2.1
  obtain ⟨hc₁, hd₁⟩ := hc.cap_end hσ hr (.inl rfl) h₁
  obtain ⟨hc₂, hd₂⟩ := hc.cap_end hσ hr (.inr rfl) h₂
  set R := ((⋃ e', ⋃ (_ : e' ≠ e),
        ⋃ q ∈ σ e', tubeSet (D.cornerCount e') (D.corner e') q.1 q.2) ∪
      ⋃ h, ⋃ (_ : h ∈ ({r.1, r.2}ᶜ : Set ℝ)), atLevel h '' D.cap σ h)
  have hS : IsClosed (D.prism e r) := by
    have hJ : ∀ t ∈ Icc r.1 r.2, IsCompact (atLevel t '' cell (D.polygon e t)) := fun t ht =>
      (isJordanCurve_polygon (hσ.mem_gap hr ht)).isCompact_cell.image (continuous_atLevel_right t)
    exact (((isCompact_tubeSet _ _ _ _).union (hJ _ (left_mem_Icc.2 hlt.le))).union
      (hJ _ (right_mem_Icc.2 hlt.le))).isClosed
  have hsub : D.body σ ⊆ D.prism e r ∪ R := by
    intro x hx
    obtain ⟨h, z, rfl⟩ := exists_atLevel x
    rcases atLevel_mem_body.1 hx with ⟨e', q, hq, hh, hz⟩ | hz
    · by_cases he : e' = e
      · subst he
        cases Option.mem_unique hq hr
        exact .inl (.inl (.inl (atLevel_mem_tubeSet.2 ⟨hh, hz⟩)))
      · exact .inr (atLevel_mem_rest.2 (.inl ⟨e', he, q, hq, hh, hz⟩))
    · by_cases hh₁ : h = r.1
      · subst hh₁
        exact .inl (.inl (.inr ⟨z, hc₁ ▸ hz, rfl⟩))
      by_cases hh₂ : h = r.2
      · subst hh₂
        exact .inl (.inr ⟨z, hc₂ ▸ hz, rfl⟩)
      exact .inr (atLevel_mem_rest.2 (.inr ⟨by simp [hh₁, hh₂], hz⟩))
  have hsub' : D.prism e r ⊆ D.body σ := by
    rintro x ((⟨h, hh, z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩)
    exacts [atLevel_mem_body.2 (.inl ⟨e, r, hr, hh, hz⟩),
      atLevel_mem_body.2 (.inr (hc₁.symm ▸ hz)), atLevel_mem_body.2 (.inr (hc₂.symm ▸ hz))]
  have hd : ∀ x ∈ D.body σ, x ∈ D.prism e r → x ∈ R → False := by
    rintro x - hx hxR
    rcases hx with (⟨h, hh, z, hz, rfl⟩ | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
    · have hlev : ∀ i, D.level i ≠ h := by
        rcases hh.1.lt_or_eq with h' | rfl
        · rcases hh.2.lt_or_eq with h'' | rfl
          exacts [hσ.level_ne hr h' h'', h₂]
        · exact h₁
      obtain ⟨hn₁, hn₂⟩ := hc.not_mem_rest hσ hr hh hlev hz
      rcases atLevel_mem_rest.1 hxR with ⟨e', he, q, hq, hq', hz'⟩ | ⟨hS', hz'⟩
      · exact hn₁ e' he q hq hq' hz'
      · simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hS'
        exact hn₂ (Ne.symm hS'.1) (Ne.symm hS'.2) hz'
    · rcases atLevel_mem_rest.1 hxR with ⟨e', he, q, hq, hq', hz'⟩ | ⟨hS', -⟩
      · exact (hd₁ e' he q hq hq').le_bot ⟨hz, hz'⟩
      · exact hS' (.inl rfl)
    · rcases atLevel_mem_rest.1 hxR with ⟨e', he, q, hq, hq', hz'⟩ | ⟨hS', -⟩
      · exact (hd₂ e' he q hq hq').le_bot ⟨hz, hz'⟩
      · exact hS' (.inr rfl)
  refine ((subset_or_subset hconn hS (isCompact_rest (fun e' => e' ≠ e) _).isClosed hsub
    hd).resolve_right fun hR => ?_).antisymm hsub'
  obtain ⟨z, hz⟩ := (isJordanCurve_polygon (hσ.mem_gap hr (left_mem_Icc.2 hlt.le))).nonempty
  have hmem : atLevel r.1 z ∈ D.prism e r :=
    .inl (.inl (atLevel_mem_tubeSet.2 ⟨left_mem_Icc.2 hlt.le, hz⟩))
  exact hd _ (hsub' hmem) hmem (hR (hsub' hmem))

/-- A part from a level to a height that is no level, with a free inside at the level, is with its
cells the whole surface or splits off as a prism. -/
theorem exists_cut_at_level (hσ : D.IsSpan σ) (hc : D.IsClean σ)
    (hU : Nonempty (D.body σ ≃ₜ sphere (0 : Space3) 1)) (hr : r ∈ σ e)
    (hcd : r = (c, d) ∨ r = (d, c)) (hlevc : ∃ i, D.level i = c) (hd : ∀ i, D.level i ≠ d)
    (hin : ∀ e', ∀ q ∈ σ e', c ∈ Icc q.1 q.2 →
      Disjoint (inside (D.polygon e c)) (D.polygon e' c)) :
    D.body σ = D.prism e r ∨ ∃ τ X₁ X₂,
      (D.IsSpan τ ∧ D.IsClean τ ∧ D.body τ = X₁ ∪ atLevel c '' cell (D.polygon e c) ∧
        IsPartOf τ σ ∧ ∀ q, q ∉ τ e) ∧
      D.prism e r = X₂ ∪ atLevel c '' cell (D.polygon e c) ∧
      IsDiscWithRim X₁ (atLevel c '' D.polygon e c) ∧
      IsDiscWithRim X₂ (atLevel c '' D.polygon e c) ∧
      X₁ ∪ X₂ = D.body σ ∧ X₁ ∩ X₂ = atLevel c '' D.polygon e c ∧
      X₁ ∩ atLevel c '' cell (D.polygon e c) = atLevel c '' D.polygon e c ∧
      X₂ ∩ atLevel c '' cell (D.polygon e c) = atLevel c '' D.polygon e c := by
  classical
  obtain ⟨i₀, hi₀⟩ := hlevc
  have hlt := (hσ e r hr).2.1
  have hcI : c ∈ Icc r.1 r.2 := by rcases hcd with rfl | rfl <;> simp [hlt.le]
  have hdI : d ∈ Icc r.1 r.2 := by rcases hcd with rfl | rfl <;> simp [hlt.le]
  have hde : r.1 = d ∨ r.2 = d := by rcases hcd with rfl | rfl <;> simp
  have hne : d ≠ c := fun h => hd i₀ (hi₀.trans h.symm)
  have hinner : ∀ h ∈ Icc r.1 r.2, h ≠ c → ∀ i, D.level i ≠ h := by
    intro h hh hhc
    by_cases hhd : h = d
    · exact hhd ▸ hd
    have : r.1 ≠ h ∧ r.2 ≠ h := by rcases hcd with rfl | rfl <;> simp [Ne.symm hhc, Ne.symm hhd]
    exact hσ.level_ne hr (lt_of_le_of_ne hh.1 this.1) (lt_of_le_of_ne hh.2 (Ne.symm this.2))
  obtain ⟨hcapd, hdd⟩ := hc.cap_end hσ hr hde hd
  have hJc := isJordanCurve_polygon (hσ.mem_gap hr hcI)
  have hJd := isJordanCurve_polygon (hσ.mem_gap hr hdI)
  set Z := atLevel c '' D.polygon e c with hZdef
  set A := atLevel c '' cell (D.polygon e c) with hAdef
  set S := tubeSet (D.cornerCount e) (D.corner e) r.1 r.2 ∪ atLevel d '' cell (D.polygon e d)
    with hSdef
  set R := ((⋃ e', ⋃ (_ : e' ≠ e),
        ⋃ q ∈ σ e', tubeSet (D.cornerCount e') (D.corner e') q.1 q.2) ∪
      ⋃ h, ⋃ (_ : h ∈ ({d}ᶜ : Set ℝ)), atLevel h '' D.cap σ h)
  have hScl : IsClosed S := ((isCompact_tubeSet _ _ _ _).union
    (hJd.isCompact_cell.image (continuous_atLevel_right d))).isClosed
  have hRcl : IsClosed R := (isCompact_rest (fun e' => e' ≠ e) _).isClosed
  have hprism : D.prism e r = S ∪ A := by
    rcases hcd with rfl | rfl <;> ext x <;> simp only [prism, hSdef, hAdef, mem_union]; tauto
  have hZS : Z ⊆ S := by
    rintro _ ⟨z, hz, rfl⟩
    exact .inl (atLevel_mem_tubeSet.2 ⟨hcI, hz⟩)
  have hbody : D.body σ = S ∪ R := by
    ext x
    obtain ⟨h, z, rfl⟩ := exists_atLevel x
    rw [mem_union, atLevel_mem_body, atLevel_mem_rest]
    refine ⟨?_, ?_⟩
    · rintro (⟨e', q, hq, hh, hz⟩ | hz)
      · by_cases he : e' = e
        · subst he
          cases Option.mem_unique hq hr
          exact .inl (.inl (atLevel_mem_tubeSet.2 ⟨hh, hz⟩))
        · exact .inr (.inl ⟨e', he, q, hq, hh, hz⟩)
      · by_cases hhd : h = d
        · subst hhd
          exact .inl (.inr ⟨z, hcapd ▸ hz, rfl⟩)
        · exact .inr (.inr ⟨hhd, hz⟩)
    · rintro ((hz | hz) | ⟨e', -, hz⟩ | ⟨-, hz⟩)
      · exact .inl ⟨e, r, hr, atLevel_mem_tubeSet.1 hz⟩
      · obtain ⟨rfl, hz'⟩ := atLevel_mem_image.1 hz
        exact .inr (hcapd.symm ▸ hz')
      · exact .inl ⟨e', hz⟩
      · exact .inr hz
  have hSR : ∀ x ∈ S, x ∈ R → x ∈ Z := by
    intro x hxS hxR
    obtain ⟨h, z, rfl⟩ := exists_atLevel x
    rcases hxS with hz | hz
    · obtain ⟨hh, hz⟩ := atLevel_mem_tubeSet.1 hz
      by_cases hhc : h = c
      · exact hhc ▸ ⟨z, hhc ▸ hz, rfl⟩
      obtain ⟨hn₁, hn₂⟩ := hc.not_mem_rest hσ hr hh (hinner h hh hhc) hz
      rcases atLevel_mem_rest.1 hxR with ⟨e', he, q, hq, hq', hz'⟩ | ⟨hhd, hz'⟩
      · exact absurd hz' (hn₁ e' he q hq hq')
      · refine absurd hz' (hn₂ ?_ ?_) <;> rcases hcd with rfl | rfl <;>
          first | exact Ne.symm hhc | exact Ne.symm hhd
    · obtain ⟨rfl, hz⟩ := atLevel_mem_image.1 hz
      rcases atLevel_mem_rest.1 hxR with ⟨e', he, q, hq, hq', hz'⟩ | ⟨hhd, -⟩
      · exact absurd hz' fun hz' => (hdd e' he q hq hq').le_bot ⟨hz, hz'⟩
      · exact absurd rfl hhd
  have hSconn : IsPreconnected (S \ Z) := by
    obtain ⟨I, hI, hI'⟩ : ∃ I : Set ℝ, IsPreconnected I ∧
        ∀ h, h ∈ I ↔ h ∈ Icc r.1 r.2 ∧ h ≠ c := by
      rcases hcd with rfl | rfl
      · exact ⟨Ioc c d, isPreconnected_Ioc, fun h => ⟨fun h' => ⟨⟨h'.1.le, h'.2⟩, h'.1.ne'⟩,
          fun h' => ⟨lt_of_le_of_ne h'.1.1 (Ne.symm h'.2), h'.1.2⟩⟩⟩
      · exact ⟨Ico d c, isPreconnected_Ico, fun h => ⟨fun h' => ⟨⟨h'.1, h'.2.le⟩, h'.2.ne⟩,
          fun h' => ⟨h'.1.1, lt_of_le_of_ne h'.1.2 h'.2⟩⟩⟩
    have heq : S \ Z = {x | ∃ h ∈ I, ∃ z ∈ D.polygon e h, atLevel h z = x} ∪
        atLevel d '' cell (D.polygon e d) := by
      ext x
      obtain ⟨h, z, rfl⟩ := exists_atLevel x
      simp only [mem_sdiff, hSdef, hZdef, mem_union, atLevel_mem_tubeSet, atLevel_mem_image,
        mem_ofPred_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨hh, hz⟩ | h', hn⟩
        · exact .inl ⟨h, (hI' h).2 ⟨hh, fun hhc => hn ⟨hhc, hhc ▸ hz⟩⟩, z, hz, rfl⟩
        · exact .inr h'
      · rintro (⟨h', hh', w, hw, heq⟩ | ⟨h1, hz⟩)
        · obtain ⟨rfl, rfl⟩ := atLevel_injective heq
          exact ⟨.inl ⟨((hI' _).1 hh').1, hw⟩, fun h'' => ((hI' _).1 hh').2 h''.1⟩
        · exact ⟨.inr ⟨h1, hz⟩, fun h'' => hne (h1.symm.trans h''.1)⟩
    rw [heq]
    obtain ⟨z, hz⟩ := hJd.nonempty
    refine IsPreconnected.union (atLevel d z) ⟨d, (hI' d).2 ⟨hdI, hne⟩, z, hz, rfl⟩
      ⟨z, subset_cell _ hz, rfl⟩ (isPreconnected_sweep hI fun h hh =>
        D.isSimple e h (hσ.mem_gap hr ((hI' h).1 hh).1)) ?_
    exact (hJd.cell_eq_closure ▸ hJd.isConnected_inside.isPreconnected.closure).image _
      (continuous_atLevel_right d).continuousOn
  obtain ⟨w₀, hw₀⟩ := hJd.nonempty
  have hw₀S : atLevel d w₀ ∈ S \ Z :=
    ⟨.inl (atLevel_mem_tubeSet.2 ⟨hdI, hw₀⟩), fun h => hne (atLevel_mem_image.1 h).1⟩
  obtain ⟨Y₁, Y₂, hY₁, hY₂, hYun, hYint⟩ := exists_discs_of_isJordanCurve hU
    (hZS.trans (hbody ▸ subset_union_left)) (isJordanCurve_image_polygon (hσ.mem_gap hr hcI))
  have hsidesOf : ∀ Y, IsDiscWithRim Y Z → Y ⊆ D.body σ → Y \ Z ⊆ S ∨ Y \ Z ⊆ R :=
    fun Y hY hYU => subset_or_subset hY.isConnected_diff.1.isPreconnected hScl hRcl
      (sdiff_subset.trans (hbody ▸ hYU)) fun x hx h₁ h₂ => hx.2 (hSR x h₁ h₂)
  obtain ⟨X₁, X₂, hX₁, hX₂, hun, hint, hX₁R, hX₂S⟩ : ∃ X₁ X₂, IsDiscWithRim X₁ Z ∧
      IsDiscWithRim X₂ Z ∧ X₁ ∪ X₂ = D.body σ ∧ X₁ ∩ X₂ = Z ∧ X₁ \ Z ⊆ R ∧ X₂ \ Z ⊆ S := by
    have hboth : ¬ (Y₁ \ Z ⊆ S ∧ Y₂ \ Z ⊆ S) := by
      rintro ⟨h₁, h₂⟩
      have hsd : S \ Z ⊆ Y₁ ∪ Y₂ := fun x hx => hYun.symm.subset (hbody.symm.subset (.inl hx.1))
      rcases subset_or_subset hSconn hY₁.isCompact.isClosed hY₂.isCompact.isClosed hsd
        fun x hx h h' => hx.2 (hYint.subset ⟨h, h'⟩) with h | h
      · obtain ⟨x, hx⟩ := hY₂.isConnected_diff.1.nonempty
        exact hx.2 (hYint.subset ⟨h ⟨h₂ hx, hx.2⟩, hx.1⟩)
      · obtain ⟨x, hx⟩ := hY₁.isConnected_diff.1.nonempty
        exact hx.2 (hYint.subset ⟨hx.1, h ⟨h₁ hx, hx.2⟩⟩)
    have hnone : ¬ (Y₁ \ Z ⊆ R ∧ Y₂ \ Z ⊆ R) := by
      rintro ⟨h₁, h₂⟩
      rcases hYun.symm.subset (hbody.symm.subset (.inl hw₀S.1)) with h | h
      exacts [hw₀S.2 (hSR _ hw₀S.1 (h₁ ⟨h, hw₀S.2⟩)), hw₀S.2 (hSR _ hw₀S.1 (h₂ ⟨h, hw₀S.2⟩))]
    rcases hsidesOf Y₁ hY₁ (hYun ▸ subset_union_left) with h₁ | h₁ <;>
      rcases hsidesOf Y₂ hY₂ (hYun ▸ subset_union_right) with h₂ | h₂
    · exact absurd ⟨h₁, h₂⟩ hboth
    · exact ⟨Y₂, Y₁, hY₂, hY₁, (union_comm Y₂ Y₁).trans hYun, (inter_comm Y₂ Y₁).trans hYint,
        h₂, h₁⟩
    · exact ⟨Y₁, Y₂, hY₁, hY₂, hYun, hYint, h₁, h₂⟩
    · exact absurd ⟨h₁, h₂⟩ hnone
  have hX₂eq : X₂ = S := by
    refine Subset.antisymm (fun x hx => ?_) fun x hx => ?_
    · by_cases hxZ : x ∈ Z
      exacts [hZS hxZ, hX₂S ⟨hx, hxZ⟩]
    · by_cases hxZ : x ∈ Z
      · exact hX₂.rim_subset hxZ
      · exact (hun.symm.subset (hbody.symm.subset (.inl hx))).resolve_left fun h =>
          hxZ (hSR x hx (hX₁R ⟨h, hxZ⟩))
  have hRX₁ : ∀ x ∈ R, x ∈ X₁ := fun x hx => by
    by_cases hxZ : x ∈ Z
    · exact hX₁.rim_subset hxZ
    · exact (hun.symm.subset (hbody.symm.subset (.inr hx))).resolve_right fun h =>
        hxZ (hSR x (hX₂eq ▸ h) hx)
  have hX₁' : ∀ x ∈ X₁, x ∈ R ∨ x ∈ Z := fun x hx => (em (x ∈ Z)).symm.imp_left
    fun h => hX₁R ⟨hx, h⟩
  have hprism' : D.prism e r = X₂ ∪ A := hX₂eq ▸ hprism
  -- the inside at the level is in the piece or off it
  have hcurves : ∀ e', e' ∈ D.starts σ c ∨ e' ∈ D.stops σ c →
      Disjoint (inside (D.polygon e c)) (D.polygon e' c) := fun e' he' => by
    obtain ⟨q, hq, hq', -⟩ := hσ.exists_mem_of_ends he'
    exact hin e' q hq hq'
  have hcapc : cell (D.polygon e c) ⊆ D.cap σ c ∨
      Disjoint (inside (D.polygon e c)) (D.cap σ c) ∧
        levelFill ((D.starts σ c).erase e) ((D.stops σ c).erase e) (fun e => D.polygon e c) =
          D.cap σ c ∪ cell (D.polygon e c) := by
    have hcomp : ∀ i : Fin D.tubeCount, i ∈ D.starts σ c ∨ i ∈ D.stops σ c →
        IsCompact (D.polygon i c) := fun i _ => isCompact_polygon
    rcases hcd with rfl | rfl
    · have hnot : e ∉ D.stops σ c := fun h => by
        obtain ⟨q, hq, hq'⟩ := D.mem_stops.1 h
        cases Option.mem_unique hq hr
        exact hne hq'
      rw [Finset.erase_eq_of_notMem hnot]
      exact levelFill_erase hcomp (D.mem_starts.2 ⟨_, hr, rfl⟩) hJc hcurves
    · have hnot : e ∉ D.starts σ c := fun h => by
        obtain ⟨q, hq, hq'⟩ := D.mem_starts.1 h
        cases Option.mem_unique hq hr
        exact hne hq'
      rw [Finset.erase_eq_of_notMem hnot, cap, levelFill_comm, levelFill_comm (up := D.starts σ c)]
      exact levelFill_erase (fun i hi => hcomp i hi.symm) (D.mem_stops.2 ⟨_, hr, rfl⟩) hJc
        fun i hi => hcurves i hi.symm
  rcases hcapc with hcell | ⟨hdis, hfill⟩
  · -- the surface is the prism
    refine .inl ?_
    have hAR : A ⊆ R := by
      rintro _ ⟨z, hz, rfl⟩
      exact atLevel_mem_rest.2 (.inr ⟨Ne.symm hne, hcell hz⟩)
    set K := ((⋃ e', ⋃ (_ : e' ≠ e),
        ⋃ q ∈ σ e', tubeSet (D.cornerCount e') (D.corner e') q.1 q.2) ∪
      ⋃ h, ⋃ (_ : h ∈ ({d, c}ᶜ : Set ℝ)), atLevel h '' D.cap σ h) ∪
      atLevel c '' (D.cap σ c \ inside (D.polygon e c))
    have hKcl : IsClosed K := ((isCompact_rest (fun e' => e' ≠ e) _).union
      ((isCompact_cap.diff hJc.isOpen_inside).image (continuous_atLevel_right c))).isClosed
    have hAK : ∀ x ∈ A, x ∈ K → x ∈ Z := by
      rintro _ ⟨z, hz, rfl⟩ hxK
      refine ⟨z, hz.resolve_left fun hzin => ?_, rfl⟩
      rcases hxK with hxK | hxK
      · rcases atLevel_mem_rest.1 hxK with ⟨e', -, q, hq, hq', hz'⟩ | ⟨hS', -⟩
        exacts [(hin e' q hq hq').le_bot ⟨hzin, hz'⟩, hS' (.inr rfl)]
      · exact (atLevel_mem_image.1 hxK).2.2 hzin
    have hsubK : X₁ \ Z ⊆ A ∪ K := by
      intro x hx
      obtain ⟨h, z, rfl⟩ := exists_atLevel x
      rcases atLevel_mem_rest.1 (hX₁R hx) with hz | ⟨hhd, hz⟩
      · exact .inr (.inl (atLevel_mem_rest.2 (.inl hz)))
      · by_cases hhc : h = c
        · subst hhc
          by_cases hzin : z ∈ inside (D.polygon e h)
          exacts [.inl ⟨z, .inl hzin, rfl⟩, .inr (.inr ⟨z, ⟨hz, hzin⟩, rfl⟩)]
        · exact .inr (.inl (atLevel_mem_rest.2 (.inr ⟨by simp_all, hz⟩)))
    obtain ⟨z, hz⟩ := hJc.isConnected_inside.nonempty
    have hzA : atLevel c z ∈ A := ⟨z, .inl hz, rfl⟩
    have hzZ : atLevel c z ∉ Z := fun h =>
      (disjoint_inside _).le_bot ⟨hz, (atLevel_mem_image.1 h).2⟩
    have hX₁A : X₁ \ Z ⊆ A := (subset_or_subset hX₁.isConnected_diff.1.isPreconnected
      (hJc.isCompact_cell.image (continuous_atLevel_right c)).isClosed hKcl hsubK
      fun x hx h₁ h₂ => hx.2 (hAK x h₁ h₂)).resolve_right fun h =>
        hzZ (hAK _ hzA (h ⟨hRX₁ _ (hAR hzA), hzZ⟩))
    rw [hbody, hprism]
    refine Subset.antisymm (union_subset subset_union_left fun x hx => ?_)
      (union_subset_union_right S hAR)
    by_cases hxZ : x ∈ Z
    exacts [.inl (hZS hxZ), .inr (hX₁A ⟨hRX₁ x hx, hxZ⟩)]
  · -- the part splits off
    refine .inr ⟨Function.update σ e none, X₁, X₂, ⟨?_, ?_, ?_, ?_, fun q => by simp⟩, hprism',
      hX₁, hX₂, hun, hint, ?_, ?_⟩
    · intro e' q hq
      by_cases he : e' = e
      · simp [he] at hq
      · exact hσ e' q (by simpa [he] using hq)
    · intro h hh e' he'
      have hmem : ∀ e', e' ∈ D.starts (Function.update σ e none) h ∨
          e' ∈ D.stops (Function.update σ e none) h → e' ∈ D.starts σ h ∨ e' ∈ D.stops σ h := by
        intro e' he'
        by_cases he : e' = e <;> simp [he] at he' ⊢
        exact he'
      obtain ⟨h₁, h₂⟩ := hc h hh e' (hmem e' he')
      refine ⟨fun e'' h'' => h₁ e'' (hmem e'' h''), fun e'' hne' q hq hq' => h₂ e'' hne' q ?_ hq'⟩
      by_cases he : e'' = e
      · simp [he] at hq
      · simpa [he] using hq
    · ext x
      obtain ⟨h, z, rfl⟩ := exists_atLevel x
      have htube : (∃ e', ∃ q ∈ Function.update σ e none e', h ∈ Icc q.1 q.2 ∧ z ∈ D.polygon e' h) ↔
          ∃ e', e' ≠ e ∧ ∃ q ∈ σ e', h ∈ Icc q.1 q.2 ∧ z ∈ D.polygon e' h := by
        refine exists_congr fun e' => ?_
        by_cases he : e' = e <;> simp [he]
      have hse : D.starts (Function.update σ e none) h = (D.starts σ h).erase e := by
        ext e'
        by_cases he : e' = e <;> simp [he]
      have hte : D.stops (Function.update σ e none) h = (D.stops σ h).erase e := by
        ext e'
        by_cases he : e' = e <;> simp [he]
      rw [mem_union, atLevel_mem_body, htube, atLevel_mem_image]
      by_cases hhc : h = c
      · subst hhc
        rw [cap, hse, hte, hfill, mem_union]
        refine ⟨?_, ?_⟩
        · rintro (hz | hz | hz)
          exacts [.inl (hRX₁ _ (atLevel_mem_rest.2 (.inl hz))),
            .inl (hRX₁ _ (atLevel_mem_rest.2 (.inr ⟨Ne.symm hne, hz⟩))), .inr ⟨rfl, hz⟩]
        · rintro (hz | ⟨-, hz⟩)
          · rcases hX₁' _ hz with hz' | hz'
            · exact (atLevel_mem_rest.1 hz').imp id fun h' => .inl h'.2
            · exact .inr (.inr (subset_cell _ (atLevel_mem_image.1 hz').2))
          · exact .inr (.inr hz)
      · have hcap : D.cap (Function.update σ e none) h = if h = d then ∅ else D.cap σ h := by
          split_ifs with hhd
          · subst hhd
            have hend : e ∈ D.starts σ h ∨ e ∈ D.stops σ h :=
              hde.imp (fun h' => D.mem_starts.2 ⟨r, hr, h'⟩) fun h' => D.mem_stops.2 ⟨r, hr, h'⟩
            refine cap_eq_empty fun e' => ?_
            rw [hse, hte, Finset.mem_erase, Finset.mem_erase]
            exact ⟨fun h' => h'.1 ((hc h hd e hend).1 e' (.inl h'.2)),
              fun h' => h'.1 ((hc h hd e hend).1 e' (.inr h'.2))⟩
          · have hnot : e ∉ D.starts σ h ∧ e ∉ D.stops σ h := by
              refine ⟨fun h' => ?_, fun h' => ?_⟩
              · obtain ⟨q, hq, hq'⟩ := D.mem_starts.1 h'
                cases Option.mem_unique hq hr
                rcases hcd with rfl | rfl
                exacts [hhc hq'.symm, hhd hq'.symm]
              · obtain ⟨q, hq, hq'⟩ := D.mem_stops.1 h'
                cases Option.mem_unique hq hr
                rcases hcd with rfl | rfl
                exacts [hhd hq'.symm, hhc hq'.symm]
            rw [cap, hse, hte, Finset.erase_eq_of_notMem hnot.1,
              Finset.erase_eq_of_notMem hnot.2, cap]
        rw [hcap]
        refine ⟨?_, ?_⟩
        · rintro (hz | hz)
          · exact .inl (hRX₁ _ (atLevel_mem_rest.2 (.inl hz)))
          · split_ifs at hz with hhd
            · simp at hz
            · exact .inl (hRX₁ _ (atLevel_mem_rest.2 (.inr ⟨hhd, hz⟩)))
        · rintro (hz | ⟨h', -⟩)
          · rcases hX₁' _ hz with hz' | hz'
            · refine (atLevel_mem_rest.1 hz').imp id fun h' => ?_
              rw [if_neg (show h ≠ d from h'.1)]
              exact h'.2
            · exact absurd (atLevel_mem_image.1 hz').1 hhc
          · exact absurd h' hhc
    · intro e' q hq
      by_cases he : e' = e
      · simp [he] at hq
      · exact ⟨q, by simpa [he] using hq, le_rfl, le_rfl⟩
    · refine Subset.antisymm (fun x ⟨hx, hxA⟩ => ?_)
        (subset_inter hX₁.rim_subset (image_mono (subset_cell _)))
      obtain ⟨z, hz, rfl⟩ := hxA
      refine (hX₁' _ hx).elim (fun hxR => ⟨z, hz.resolve_left fun hzin => ?_, rfl⟩) id
      rcases atLevel_mem_rest.1 hxR with ⟨e', -, q, hq, hq', hz'⟩ | ⟨-, hz'⟩
      exacts [(hin e' q hq hq').le_bot ⟨hzin, hz'⟩, hdis.le_bot ⟨hzin, hz'⟩]
    · rw [hX₂eq]
      refine Subset.antisymm (fun x ⟨hx, hxA⟩ => ?_)
        (subset_inter hZS (image_mono (subset_cell _)))
      obtain ⟨z, -, rfl⟩ := hxA
      rcases hx with hx | hx
      · exact ⟨z, (atLevel_mem_tubeSet.1 hx).2, rfl⟩
      · exact absurd (atLevel_mem_image.1 hx).1 (Ne.symm hne)

end LowDimensionalTopology.Tower.Layering
