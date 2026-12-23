/-
Planar diagrams without Morse points that are empty at the top of the square.
-/
import Canon.Geometry.Manifold.Bordism.PlanarDiagram

/-!
# Planar diagrams without Morse points

A surface over the square whose planar diagram has no Morse point, and that is empty over the top
side of the square, has no fold and no cusp. The highest point of the graphic would be a cusp, as
fold curves go on upwards, and the sheet outside the cusp would reach the top.

## Main results

* `ComplementaryLemmas.NoMorse.exists_lt_of_mem_curve`: a fold curve goes on upwards from each of its
  points inside the square.
* `ComplementaryLemmas.NoMorse.locus_eq_empty`: a planar diagram of the square without Morse points, with
  neither folds nor sheets at the top, has an empty graphic.
-/

open GenericMap Set Filter
open scoped Topology

noncomputable section

namespace ComplementaryLemmas.NoMorse

/-- Every region of a neighbourhood of a cusp carries a sheet. -/
theorem nonempty_sheets {L : LocalSheetData} {n : ℕ} (hL : L.kind = .cusp n) (r : L.Region) :
    Nonempty (L.Sheets r) := by
  cases L with
  | folds F => cases hL
  | swallowtail w => cases hL
  | @cusp S S'' c m T h =>
    have hS : Nonempty S := by
      by_contra hS
      rw [not_nonempty_iff] at hS
      have h := c.ncard_inter
      rw [← Subsingleton.elim c.i₀ c.i₁, inter_self, c.ncard₀] at h
      exact absurd h (by decide)
    obtain ⟨s⟩ := hS
    obtain ⟨b, r⟩ := r
    cases b
    exacts [⟨.inl s⟩, ⟨.inl (c.i₀ s)⟩]

/-- The locus of a graphic in a closed region is closed. -/
theorem isClosed_locus {X : Set (Fin 2 → ℝ)} (hX : IsClosed X) (G : Graphic2D X) :
    IsClosed G.locus := by
  refine isClosed_of_closure_subset ?_
  have hc : ∀ c, closure (G.curve c) ⊆ X := fun c => closure_minimal
    ((subset_iUnion G.curve c).trans (subset_union_left.trans (subset_union_left.trans G.subset)))
    hX
  rw [Graphic2D.locus, closure_union, closure_union, closure_iUnion_of_finite,
    G.morse.finite_toSet.isClosed.closure_eq, G.cusp.finite_toSet.isClosed.closure_eq]
  refine union_subset (union_subset (iUnion_subset fun c y hy => ?_)
    (subset_union_right.trans subset_union_left)) subset_union_right
  rcases G.closure_subset c ⟨hy, hc c hy⟩ with (h | h) | h
  exacts [.inl (.inl (mem_iUnion_of_mem c h)), .inl (.inr h), .inr h]

/-- A fold curve goes on upwards from each of its points inside the square and off its vertical
sides. -/
theorem exists_lt_of_mem_curve (G : Graphic2D (Icc (0 : Fin 2 → ℝ) 1)) {c : G.Curve}
    {p : Fin 2 → ℝ} (hp : p ∈ G.curve c) (h0 : p 0 ∈ Ioo 0 1) (h1 : p 1 ∈ Ico 0 1) :
    ∃ q ∈ G.curve c, p 1 < q 1 := by
  obtain ⟨g, hg, U, hU, h⟩ := G.isLocalGraph c p hp
  have hpg : p 0 = g (p 1) := (h.subset ⟨hp, mem_of_mem_nhds hU⟩).1.1
  have hlim : Tendsto (fun t => (![g t, t] : Fin 2 → ℝ)) (𝓝[>] (p 1)) (𝓝 p) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    exacts [(hpg ▸ hg.continuousAt.tendsto).mono_left nhdsWithin_le_nhds,
      tendsto_id.mono_left nhdsWithin_le_nhds]
  have h0' := ((continuous_apply 0).tendsto p).comp hlim
  have h1' := ((continuous_apply 1).tendsto p).comp hlim
  obtain ⟨t, ⟨htU, ht0, ht1⟩, ht⟩ := ((hlim.eventually_mem hU).and ((h0'.eventually_mem
    (Ioo_mem_nhds h0.1 h0.2)).and (h1'.eventually_lt_const h1.2))).and self_mem_nhdsWithin |>.exists
  refine ⟨![g t, t], (h.superset ⟨⟨rfl, htU⟩, fun i => ?_, fun i => ?_⟩).1, ht⟩ <;> fin_cases i
  exacts [ht0.1.le, h1.1.trans (le_of_lt ht), ht0.2.le, ht1.le]

/-- Along a path that misses the graphic there are sheets everywhere or nowhere. -/
theorem nonempty_sheets_iff {X : Set (Fin 2 → ℝ)} (P : PlanarDiagram X) {γ : ℝ → Fin 2 → ℝ}
    {s : Set ℝ} (hs : s.OrdConnected) (hγ : Continuous γ) (h : MapsTo γ s (X \ P.graphic.locus))
    {t u : ℝ} (ht : t ∈ s) (hu : u ∈ s) {k l : P.ι} (hk : γ t ∈ P.cover k \ P.graphic.locus)
    (hl : γ u ∈ P.cover l \ P.graphic.locus) :
    Nonempty ((P.sheetData.loc k).Sheets (P.sheetData.region k (.mk ⟨γ t, hk⟩))) ↔
      Nonempty ((P.sheetData.loc l).Sheets (P.sheetData.region l (.mk ⟨γ u, hl⟩))) := by
  have hcov : ∀ x ∈ s, ∃ k, γ x ∈ P.cover k \ P.graphic.locus := fun x hx => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (P.sheetData.iUnion_eq.superset (h hx).1)
    exact ⟨k, hk, (h hx).2⟩
  have hglue : ∀ (k l : P.ι) y (hk : y ∈ P.cover k \ P.graphic.locus)
      (hl : y ∈ P.cover l \ P.graphic.locus),
      Nonempty ((P.sheetData.loc k).Sheets (P.sheetData.region k (.mk ⟨y, hk⟩))) ↔
        Nonempty ((P.sheetData.loc l).Sheets (P.sheetData.region l (.mk ⟨y, hl⟩))) :=
    fun k l y hk hl => (P.sheetData.glue k l (.mk ⟨y, ⟨hk.1, hl.1⟩, hk.2⟩)).nonempty_congr
  refine hs.isPreconnected.induction₂ (fun t u => ∀ (k l : P.ι)
    (hk : γ t ∈ P.cover k \ P.graphic.locus) (hl : γ u ∈ P.cover l \ P.graphic.locus),
    Nonempty ((P.sheetData.loc k).Sheets (P.sheetData.region k (.mk ⟨γ t, hk⟩))) ↔
      Nonempty ((P.sheetData.loc l).Sheets (P.sheetData.region l (.mk ⟨γ u, hl⟩))))
    (fun x hx => ?_) (fun x y z _ hy _ hxy hyz k l hk hl => ?_)
    (fun x y _ _ hxy k l hk hl => (hxy l k hl hk).symm) ht hu k l hk hl
  · obtain ⟨m, hm⟩ := hcov x hx
    obtain ⟨V, hV, hmV⟩ := P.sheetData.isOpen m
    obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 (hV.preimage hγ) x (hmV.subset hm.1).1
    filter_upwards [inter_mem_nhdsWithin s (Metric.ball_mem_nhds x hε)] with y hy k l hk hl
    have hB : ∀ z ∈ s ∩ Metric.ball x ε, γ z ∈ P.cover m \ P.graphic.locus := fun z hz =>
      ⟨hmV.superset ⟨hεV hz.2, (h hz.1).1⟩, (h hz.1).2⟩
    have : PreconnectedSpace ↥(s ∩ Metric.ball x ε) := Subtype.preconnectedSpace
      (hs.inter (convex_ball x ε).ordConnected).isPreconnected
    have hf : Continuous fun z : ↥(s ∩ Metric.ball x ε) => (ConnectedComponents.mk
        ⟨γ z, hB z z.2⟩ : ConnectedComponents ↥(P.cover m \ P.graphic.locus)) :=
      ConnectedComponents.continuous_coe.comp ((hγ.comp continuous_subtype_val).subtype_mk _)
    have hxy := (isPreconnected_range hf).subsingleton
      (mem_range_self ⟨x, hx, Metric.mem_ball_self hε⟩) (mem_range_self ⟨y, hy⟩)
    refine (hglue k m _ hk hm).trans (Iff.trans ?_ (hglue m l _ (hB y hy) hl))
    exact iff_of_eq (congrArg (fun C => Nonempty ((P.sheetData.loc m).Sheets
      (P.sheetData.region m C))) hxy)
  · obtain ⟨m, hm⟩ := hcov y hy
    exact (hxy k m hk hm).trans (hyz m l hm hl)

/-- **A planar diagram without Morse points that is empty at the top has an empty graphic.** If a
boundary adapted planar diagram of the square has no Morse point, no point of its graphic on the top
side and no sheet there, then its graphic is empty. -/
theorem locus_eq_empty {P : PlanarDiagram (Icc 0 1)} (hP : P.IsBoundaryAdapted)
    (hmorse : P.graphic.morse = ∅) (htop : ∀ y ∈ P.graphic.locus, y 1 ≠ 1)
    (hsheets : ∀ k y (hy : y ∈ P.cover k \ P.graphic.locus), y 1 = 1 →
      IsEmpty ((P.sheetData.loc k).Sheets (P.sheetData.region k (.mk ⟨y, hy⟩)))) :
    P.graphic.locus = ∅ := by
  by_contra hne
  have hX : P.graphic.locus ⊆ Icc 0 1 := P.graphic.subset
  obtain ⟨p, hp, hmax⟩ := (isCompact_Icc.of_isClosed_subset (isClosed_locus isClosed_Icc _)
    hX).exists_isMaxOn (nonempty_iff_ne_empty.2 hne) (continuous_apply 1).continuousOn
  have hp1 : p 1 ∈ Ico 0 1 := ⟨(hX hp).1 1, ((hX hp).2 1).lt_of_ne (htop p hp)⟩
  have hcusp : p ∈ P.graphic.cusp := by
    rcases hp with (hp | hp) | hp
    · obtain ⟨c, hc⟩ := mem_iUnion.1 hp
      have h0 : ¬ (p 0 = 0 ∨ p 0 = 1) := disjoint_left.1 hP.2 (.inl hp)
      rw [not_or] at h0
      obtain ⟨q, hq, hpq⟩ := exists_lt_of_mem_curve P.graphic hc
        ⟨((hX (.inl (.inl hp))).1 0).lt_of_ne' h0.1, ((hX (.inl (.inl hp))).2 0).lt_of_ne h0.2⟩ hp1
      exact absurd (hmax (.inl (.inl (mem_iUnion_of_mem c hq)))) (not_le.2 hpq)
    · rw [hmorse] at hp
      exact absurd hp (Finset.notMem_empty p)
    · exact hp
  have hγ : Continuous fun t : ℝ => (![p 0, t] : Fin 2 → ℝ) :=
    continuous_pi fun i => by
      fin_cases i
      exacts [continuous_const, continuous_id]
  have hγp : (![p 0, p 1] : Fin 2 → ℝ) = p := List.ofFn_inj.1 rfl
  have hγs : MapsTo (fun t : ℝ => (![p 0, t] : Fin 2 → ℝ)) (Ioc (p 1) 1)
      (Icc 0 1 \ P.graphic.locus) := fun t ht => by
    refine ⟨⟨fun i => ?_, fun i => ?_⟩, fun h => absurd (hmax h) (not_le.2 ht.1)⟩ <;> fin_cases i
    exacts [(hX hp).1 0, hp1.1.trans ht.1.le, (hX hp).2 0, ht.2]
  have hcov : ∀ y ∈ Icc (0 : Fin 2 → ℝ) 1, ∃ k, y ∈ P.cover k := fun y hy =>
    mem_iUnion.1 (P.sheetData.iUnion_eq.superset hy)
  obtain ⟨k, hk⟩ := hcov p (hX hp)
  obtain ⟨V, hV, hkV⟩ := P.sheetData.isOpen k
  have hVp : ∀ᶠ t in 𝓝 (p 1), (![p 0, t] : Fin 2 → ℝ) ∈ V :=
    (hV.preimage hγ).mem_nhds (by rw [mem_preimage, hγp]; exact (hkV.subset hk).1)
  obtain ⟨t, htV, ht⟩ := ((hVp.filter_mono nhdsWithin_le_nhds).and
    (Ioc_mem_nhdsGT hp1.2)).exists
  have h1 : (1 : ℝ) ∈ Ioc (p 1) 1 := right_mem_Ioc.2 hp1.2
  obtain ⟨l, hl⟩ := hcov _ (hγs h1).1
  have hkind : (P.sheetData.loc k).kind = .cusp 0 :=
    (P.sheetData.kind_loc k).trans (if_pos ⟨p, hk, hcusp⟩)
  obtain ⟨x⟩ := (nonempty_sheets_iff P ordConnected_Ioc hγ hγs ht h1
    ⟨hkV.superset ⟨htV, (hγs ht).1⟩, (hγs ht).2⟩ ⟨hl, (hγs h1).2⟩).1 (nonempty_sheets hkind _)
  exact (hsheets l _ ⟨hl, (hγs h1).2⟩ rfl).false x

end ComplementaryLemmas.NoMorse

end
