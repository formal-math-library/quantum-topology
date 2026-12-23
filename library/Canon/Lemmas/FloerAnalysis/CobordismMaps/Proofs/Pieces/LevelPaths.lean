/-
Paths of pieces deformed into levels and ends.
-/
import Canon.Lemmas.FloerAnalysis.CobordismMaps.Proofs.Pieces.Interior
import Canon.Lemmas.HandleCalculus.Proofs.Ends.ArcInterior
import Canon.Lemmas.HandleCalculus.Proofs.Ends.SidePaths
import Canon.Lemmas.Manifold.CollarPaths

/-!
# Paths deformed into levels and ends

If a height has no index above two below a regular value, a path below the value with both ends
in the level deforms into the level; dually above the value if it has no index below two there.
Applied to a value near one, paths between points of the outgoing end of a piece with indices at
most two deform into that end, and dually at the incoming end.

## Main results

* `FloerAnalysis.Piece.IsHeight.exists_homotopic_level_of_le`, `exists_homotopic_level_of_ge`;
* `FloerAnalysis.Piece.HasIndices.exists_homotopic_outEnd`, `exists_homotopic_inEnd`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff unitInterval

namespace FloerAnalysis.Piece

open HandleCalculus Canon

variable {X X' : BasedThreeManifold} {P : Piece X X'}

/-- The coordinate of the interval is injective on its open part. -/
private theorem endCoord_injOn {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (h : endCoord s = endCoord t) : s = t := by
  rw [← BordismB.sigmoid_endCoord hs, h, BordismB.sigmoid_endCoord ht]

/-- The coordinate of the interval increases on its open part. -/
private theorem endCoord_lt {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    endCoord s < endCoord t ↔ s < t := by
  conv_rhs => rw [← BordismB.sigmoid_endCoord hs, ← BordismB.sigmoid_endCoord ht]
  exact Real.sigmoid_strictMono.lt_iff_lt.symm

section Interior

variable {U : Type} [TopologicalSpace U] [T2Space U] [SigmaCompactSpace U]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U]
  {ι : U → P.cob.bordism.carrier} (hP : P.IsHeight)
  (hι : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ ι) (he : IsOpenEmbedding ι)
  (hr : range ι = (𝓡∂ 4).interior P.cob.bordism.carrier) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1)
  (hreg : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) P.fn x → P.fn x ≠ v) {a b : U} (γ : Path a b)
  (ha : P.fn (ι a) = v) (hb : P.fn (ι b) = v)
include hP hι he hr hv hreg ha hb

/-- A path of the interior with ends in the level, below the critical values above it. -/
theorem IsHeight.exists_homotopic_interior_level_of_le
    (hidx : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) P.fn x → P.fn x < v →
      Manifold.morseIndexB (𝓡∂ 4) P.fn x ≤ 2)
    (hγ : ∀ t x, Manifold.IsCriticalPoint (𝓡∂ 4) P.fn x → v < P.fn x →
      P.fn (ι (γ t)) < P.fn x) :
    ∃ δ : Path a b, (∀ t, P.fn (ι (δ t)) = v) ∧ γ.Homotopic δ := by
  obtain ⟨E, -, hE⟩ := hP.exists_ends hι he hr
  obtain ⟨Z, φ, hZ, hφ, hlin, hind⟩ := hP.exists_gradient hι hE
  have hmem := hP.apply_mem_Ioo hι
  obtain ⟨δ, hδ, hh⟩ := hZ.exists_homotopic_level_of_le hE hφ hlin (c := endCoord v)
    (fun p hp e => hreg _ ((hP.endCoord_comp hι).2 p hp).1 (endCoord_injOn (hmem p) hv e))
    (fun p i hp hlt => (hind p i hp).2 ▸
      hidx _ (hind p i hp).1 ((endCoord_lt (hmem p) hv).1 hlt))
    γ (congrArg endCoord ha) (congrArg endCoord hb)
    (fun t p hp hlt => (endCoord_lt (hmem _) (hmem p)).2 (hγ t _
      (let ⟨i, hi⟩ := hlin p hp; (hind p i hi).1) ((endCoord_lt hv (hmem p)).1 hlt)))
  exact ⟨δ, fun t => endCoord_injOn (hmem _) hv (hδ t), hh⟩

/-- A path of the interior with ends in the level, above the critical values below it. -/
theorem IsHeight.exists_homotopic_interior_level_of_ge
    (hidx : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) P.fn x → v < P.fn x →
      2 ≤ Manifold.morseIndexB (𝓡∂ 4) P.fn x)
    (hγ : ∀ t x, Manifold.IsCriticalPoint (𝓡∂ 4) P.fn x → P.fn x < v →
      P.fn x < P.fn (ι (γ t))) :
    ∃ δ : Path a b, (∀ t, P.fn (ι (δ t)) = v) ∧ γ.Homotopic δ := by
  obtain ⟨E, -, hE⟩ := hP.exists_ends hι he hr
  obtain ⟨Z, φ, hZ, hφ, hlin, hind⟩ := hP.exists_gradient hι hE
  have hmem := hP.apply_mem_Ioo hι
  obtain ⟨δ, hδ, hh⟩ := hZ.exists_homotopic_level_of_ge hE hφ hlin (c := endCoord v)
    (fun p hp e => hreg _ ((hP.endCoord_comp hι).2 p hp).1 (endCoord_injOn (hmem p) hv e))
    (fun p i hp hlt => (hind p i hp).2 ▸
      hidx _ (hind p i hp).1 ((endCoord_lt hv (hmem p)).1 hlt))
    γ (congrArg endCoord ha) (congrArg endCoord hb)
    (fun t p hp hlt => (endCoord_lt (hmem p) (hmem _)).2 (hγ t _
      (let ⟨i, hi⟩ := hlin p hp; (hind p i hi).1) ((endCoord_lt (hmem p) hv).1 hlt)))
  exact ⟨δ, fun t => endCoord_injOn (hmem _) hv (hδ t), hh⟩

end Interior

section Side

variable (hP : P.IsHeight) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1)
  (hreg : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) P.fn x → P.fn x ≠ v)
  {a b : P.cob.bordism.carrier} (p : Path a b) (ha : P.fn a = v) (hb : P.fn b = v)
include hP hv hreg ha hb

/-- **Paths below a level.**  If the indices below a regular value are at most two, a path with
values at most this value and with ends in the level deforms rel ends into the level. -/
theorem IsHeight.exists_homotopic_level_of_le
    (hidx : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) P.fn x → P.fn x < v →
      Manifold.morseIndexB (𝓡∂ 4) P.fn x ≤ 2)
    (hp : ∀ t, P.fn (p t) ≤ v) : ∃ q : Path a b, (∀ t, P.fn (q t) = v) ∧ p.Homotopic q := by
  have hc := P.cob.bordism.isLocalDiffeomorph_inCollar.isLocalHomeomorph
    |>.isOpenEmbedding_of_injective P.cob.bordism.injective_inCollar
  have hcont := hP.contMDiff.continuous
  -- the values are less than `v` in a shallow collar
  obtain ⟨η, hη, hlow⟩ : ∃ η > 0, ∀ q : EuclideanHalfSpace 1 × X.carrier,
      Manifold.halfLineCoord q.1 ≤ η → P.fn (P.cob.bordism.inCollar q) < v := by
    have hK : IsCompact ({t : EuclideanHalfSpace 1 | Manifold.halfLineCoord t ≤ 1} ×ˢ
        (univ : Set X.carrier) ∩ (P.fn ∘ P.cob.bordism.inCollar) ⁻¹' Ici v) :=
      ((Manifold.isCompact_halfLineCoord_le 1).prod isCompact_univ).inter_right
        (isClosed_Ici.preimage (hcont.comp hc.continuous))
    rcases eq_empty_or_nonempty _ |>.imp_right (fun hne => hK.exists_isMinOn hne
        (Manifold.continuous_halfLineCoord.comp continuous_fst).continuousOn) with h | ⟨m, hm, hmin⟩
    · exact ⟨1, one_pos, fun q hq => not_le.1 fun hle =>
        eq_empty_iff_forall_notMem.1 h q ⟨⟨hq, mem_univ _⟩, hle⟩⟩
    have hm0 : 0 < Manifold.halfLineCoord m.1 :=
        (Manifold.halfLineCoord_nonneg _).lt_of_ne' fun e => by
      have h0 : P.fn (P.cob.bordism.inCollar m) = 0 := (hP.eq_zero_iff _).2 ⟨m.2, by
        show P.cob.bordism.inCollar (Manifold.halfLineMk 0, m.2) = P.cob.bordism.inCollar m
        rw [← e, Manifold.halfLineMk_coord]⟩
      linarith [hv.1, show v ≤ P.fn (P.cob.bordism.inCollar m) from hm.2]
    refine ⟨Manifold.halfLineCoord m.1 / 2, half_pos hm0, fun q hq => not_le.1 fun hle => ?_⟩
    have : Manifold.halfLineCoord m.1 ≤ Manifold.halfLineCoord q.1 :=
      hmin ⟨⟨hq.trans (by linarith [show Manifold.halfLineCoord m.1 ≤ 1 from hm.1.1]),
        mem_univ _⟩, hle⟩
    linarith
  have hoff : ∀ x, P.fn x = v →
      x ∉ P.cob.bordism.inCollar '' {q | Manifold.halfLineCoord q.1 < η} :=
    fun x hx ⟨q, hq, e⟩ => (hlow q (le_of_lt hq)).ne (e.symm ▸ hx)
  obtain ⟨q, hqoff, hqp, hpq⟩ :=
    Manifold.exists_homotopic_off_collar hc p (hoff a ha) (hoff b hb)
  have hqle : ∀ t, P.fn (q t) ≤ v := fun t => by
    rcases hqp t with e | ⟨z, hz, e⟩
    · exact e ▸ hp t
    · exact e ▸ (hlow z hz).le
  have hqint : ∀ t, (𝓡∂ 4).IsInteriorPoint (q t) := fun t =>
    hP.isInteriorPoint_of_mem_Ioo ⟨(hP.mem_Icc _).1.lt_of_ne' fun e => by
      obtain ⟨y, hy⟩ := (hP.eq_zero_iff _).1 e
      exact hqoff t ⟨(Manifold.halfLineMk 0, y), by
        show Manifold.halfLineCoord (Manifold.halfLineMk 0) < η
        rwa [Manifold.halfLineCoord_mk_of_nonneg le_rfl], hy⟩, (hqle t).trans_lt hv.2⟩
  obtain ⟨U, _, _, _, _, _, ι, hι, he, hr⟩ := P.cob.bordism.exists_interior
  choose f hf using fun t => (hr.symm ▸ hqint t : q t ∈ range ι)
  let γ : Path (f 0) (f 1) := ⟨⟨f, he.toIsEmbedding.continuous_iff.2 (by
    rw [show ι ∘ f = q from funext hf]; exact q.continuous)⟩, rfl, rfl⟩
  have h0 : ι (f 0) = a := (hf 0).trans q.source
  have h1 : ι (f 1) = b := (hf 1).trans q.target
  obtain ⟨δ, hδ, hh⟩ := hP.exists_homotopic_interior_level_of_le hι he hr hv hreg γ
    (by rw [h0, ha]) (by rw [h1, hb]) hidx
    fun t x _ hlt => (show P.fn (ι (f t)) ≤ v by rw [hf]; exact hqle t).trans_lt hlt
  refine ⟨(δ.map he.continuous).cast h0.symm h1.symm, fun t => hδ t, hpq.trans ?_⟩
  have hm := (hh.map (⟨ι, he.continuous⟩ : C(U, P.cob.bordism.carrier))).pathCast h0.symm h1.symm
  have e : (γ.map he.continuous).cast h0.symm h1.symm = q := by
    ext t
    exact hf t
  rwa [← e]

/-- **Paths above a level.**  If the indices above a regular value are at least two, a path with
values at least this value and with ends in the level deforms rel ends into the level. -/
theorem IsHeight.exists_homotopic_level_of_ge
    (hidx : ∀ x, Manifold.IsCriticalPoint (𝓡∂ 4) P.fn x → v < P.fn x →
      2 ≤ Manifold.morseIndexB (𝓡∂ 4) P.fn x)
    (hp : ∀ t, v ≤ P.fn (p t)) : ∃ q : Path a b, (∀ t, P.fn (q t) = v) ∧ p.Homotopic q := by
  have hc := P.cob.bordism.isLocalDiffeomorph_outCollar.isLocalHomeomorph
    |>.isOpenEmbedding_of_injective P.cob.bordism.injective_outCollar
  have hcont := hP.contMDiff.continuous
  -- the values are greater than `v` in a shallow collar
  obtain ⟨η, hη, hhigh⟩ : ∃ η > 0, ∀ q : EuclideanHalfSpace 1 × X'.carrier,
      Manifold.halfLineCoord q.1 ≤ η → v < P.fn (P.cob.bordism.outCollar q) := by
    have hK : IsCompact ({t : EuclideanHalfSpace 1 | Manifold.halfLineCoord t ≤ 1} ×ˢ
        (univ : Set X'.carrier) ∩ (P.fn ∘ P.cob.bordism.outCollar) ⁻¹' Iic v) :=
      ((Manifold.isCompact_halfLineCoord_le 1).prod isCompact_univ).inter_right
        (isClosed_Iic.preimage (hcont.comp hc.continuous))
    rcases eq_empty_or_nonempty _ |>.imp_right (fun hne => hK.exists_isMinOn hne
        (Manifold.continuous_halfLineCoord.comp continuous_fst).continuousOn) with h | ⟨m, hm, hmin⟩
    · exact ⟨1, one_pos, fun q hq => not_le.1 fun hle =>
        eq_empty_iff_forall_notMem.1 h q ⟨⟨hq, mem_univ _⟩, hle⟩⟩
    have hm0 : 0 < Manifold.halfLineCoord m.1 :=
        (Manifold.halfLineCoord_nonneg _).lt_of_ne' fun e => by
      have h0 : P.fn (P.cob.bordism.outCollar m) = 1 := (hP.eq_one_iff _).2 ⟨m.2, by
        show P.cob.bordism.outCollar (Manifold.halfLineMk 0, m.2) = P.cob.bordism.outCollar m
        rw [← e, Manifold.halfLineMk_coord]⟩
      linarith [hv.2, show P.fn (P.cob.bordism.outCollar m) ≤ v from hm.2]
    refine ⟨Manifold.halfLineCoord m.1 / 2, half_pos hm0, fun q hq => not_le.1 fun hle => ?_⟩
    have : Manifold.halfLineCoord m.1 ≤ Manifold.halfLineCoord q.1 :=
      hmin ⟨⟨hq.trans (by linarith [show Manifold.halfLineCoord m.1 ≤ 1 from hm.1.1]),
        mem_univ _⟩, hle⟩
    linarith
  have hoff : ∀ x, P.fn x = v →
      x ∉ P.cob.bordism.outCollar '' {q | Manifold.halfLineCoord q.1 < η} :=
    fun x hx ⟨q, hq, e⟩ => (hhigh q (le_of_lt hq)).ne' (e.symm ▸ hx)
  obtain ⟨q, hqoff, hqp, hpq⟩ :=
    Manifold.exists_homotopic_off_collar hc p (hoff a ha) (hoff b hb)
  have hqge : ∀ t, v ≤ P.fn (q t) := fun t => by
    rcases hqp t with e | ⟨z, hz, e⟩
    · exact e ▸ hp t
    · exact e ▸ (hhigh z hz).le
  have hqint : ∀ t, (𝓡∂ 4).IsInteriorPoint (q t) := fun t =>
    hP.isInteriorPoint_of_mem_Ioo ⟨hv.1.trans_le (hqge t), (hP.mem_Icc _).2.lt_of_ne fun e => by
      obtain ⟨y, hy⟩ := (hP.eq_one_iff _).1 e
      exact hqoff t ⟨(Manifold.halfLineMk 0, y), by
        show Manifold.halfLineCoord (Manifold.halfLineMk 0) < η
        rwa [Manifold.halfLineCoord_mk_of_nonneg le_rfl], hy⟩⟩
  obtain ⟨U, _, _, _, _, _, ι, hι, he, hr⟩ := P.cob.bordism.exists_interior
  choose f hf using fun t => (hr.symm ▸ hqint t : q t ∈ range ι)
  let γ : Path (f 0) (f 1) := ⟨⟨f, he.toIsEmbedding.continuous_iff.2 (by
    rw [show ι ∘ f = q from funext hf]; exact q.continuous)⟩, rfl, rfl⟩
  have h0 : ι (f 0) = a := (hf 0).trans q.source
  have h1 : ι (f 1) = b := (hf 1).trans q.target
  obtain ⟨δ, hδ, hh⟩ := hP.exists_homotopic_interior_level_of_ge hι he hr hv hreg γ
    (by rw [h0, ha]) (by rw [h1, hb]) hidx
    fun t x _ hlt => hlt.trans_le (show v ≤ P.fn (ι (f t)) by rw [hf]; exact hqge t)
  refine ⟨(δ.map he.continuous).cast h0.symm h1.symm, fun t => hδ t, hpq.trans ?_⟩
  have hm := (hh.map (⟨ι, he.continuous⟩ : C(U, P.cob.bordism.carrier))).pathCast h0.symm h1.symm
  have e : (γ.map he.continuous).cast h0.symm h1.symm = q := by
    ext t
    exact hf t
  rwa [← e]

end Side

/-- A path between two points at the bottom of a collar of a height, which is homotopic rel ends
to collar segments and a path of the interior, itself homotopic in the interior to a path in the
collar, deforms to the bottom. -/
private theorem exists_homotopic_bottom_of_level {N U W : Type*} [TopologicalSpace N]
    [TopologicalSpace U] [TopologicalSpace W] {c : EuclideanHalfSpace 1 × N → W}
    (hc : IsEmbedding c)
    {ι : U → W} (hι : Continuous ι) {x y : N} {s s' : ℝ} {u u' : U}
    (hu : ι u = c (Manifold.halfLineMk s, x)) (hu' : ι u' = c (Manifold.halfLineMk s', y))
    (γ : Path (c (Manifold.halfLineMk 0, x)) (c (Manifold.halfLineMk 0, y))) {δ ρ : Path u u'}
    (hγ : γ.Homotopic ((((Manifold.collarSegment hc.continuous s x).cast rfl hu).trans
      (δ.map hι)).trans ((Manifold.collarSegment hc.continuous s' y).cast rfl hu').symm))
    (hδ : δ.Homotopic ρ) (hρ : ∀ t, ι (ρ t) ∈ range c) :
    ∃ τ : Path x y, (τ.map (hc.continuous.comp (continuous_const.prodMk continuous_id) :
      Continuous fun z => c (Manifold.halfLineMk 0, z))).Homotopic γ := by
  set γ' := (((Manifold.collarSegment hc.continuous s x).cast rfl hu).trans
      (ρ.map hι)).trans ((Manifold.collarSegment hc.continuous s' y).cast rfl hu').symm
  obtain ⟨τ, hτ⟩ := Manifold.exists_homotopic_bottom hc γ' fun t => by
    have hmem : γ' t ∈ range ((Manifold.collarSegment hc.continuous s x).cast rfl hu) ∪
        range (ρ.map hι) ∪ range ((Manifold.collarSegment hc.continuous s' y).cast rfl hu') := by
      rw [← Path.symm_range ((Manifold.collarSegment hc.continuous s' y).cast rfl hu'),
        ← Path.trans_range, ← Path.trans_range]
      exact mem_range_self t
    rcases hmem with (⟨z, hz⟩ | ⟨z, hz⟩) | ⟨z, hz⟩ <;> rw [← hz]
    exacts [mem_range_self _, hρ z, mem_range_self _]
  exact ⟨τ, (hγ.trans ((((Path.Homotopic.refl _).hcomp (hδ.map ⟨ι, hι⟩)).hcomp
    (Path.Homotopic.refl _)).trans hτ)).symm⟩

/-- **Into the outgoing end.**  If the indices are at most two, a path between two points of the
outgoing end deforms rel ends into it. -/
theorem HasIndices.exists_homotopic_outEnd {Q : Piece X X'} (h : Q.HasIndices {0, 1, 2})
    {x y : X'.carrier} (γ : Path (Q.cob.bordism.outEnd x) (Q.cob.bordism.outEnd y)) :
    ∃ τ : Path x y, (τ.map Q.cob.bordism.outEnd.continuous).Homotopic γ := by
  obtain ⟨hQ, hidx⟩ := h
  have hc := Q.cob.bordism.isLocalDiffeomorph_outCollar.isLocalHomeomorph
    |>.isOpenEmbedding_of_injective Q.cob.bordism.injective_outCollar
  have hcont := hQ.contMDiff.continuous
  obtain ⟨v₀, hv₀, hlevel⟩ := Manifold.exists_level_in_collar hc hcont
    (fun y => (hQ.eq_one_iff _).2 ⟨y, rfl⟩) fun z hz => (hQ.mem_Icc z).2.lt_of_ne fun e => by
      obtain ⟨y, hy⟩ := (hQ.eq_one_iff z).1 e
      exact hz ⟨y, hy⟩
  obtain ⟨v₁, hv₁, hcrit⟩ := Manifold.exists_lt_one_forall_lt hcont
    (Manifold.isClosed_setOf_isCriticalPoint
      (hQ.contMDiff.of_le (WithTop.coe_le_coe.2 le_top))).isCompact fun z hz =>
        (hQ.mem_Ioo_of_isInteriorPoint (hQ.isInteriorPoint z hz)).2
  obtain ⟨v, hv0, hv1⟩ := exists_between (max_lt (max_lt hv₀ hv₁) (zero_lt_one (α := ℝ)))
  simp only [max_lt_iff] at hv0
  have hv : v ∈ Ioo (0 : ℝ) 1 := ⟨hv0.2, hv1⟩
  obtain ⟨hin, hseg⟩ := hlevel v ⟨hv0.1.1, hv1⟩
  obtain ⟨U, _, _, _, _, _, ι, hι, he, hr⟩ := Q.cob.bordism.exists_interior
  have hlift : ∀ z, ∃ (s : ℝ) (u : U),
      ι u = Q.cob.bordism.outCollar (Manifold.halfLineMk s, z) ∧ Q.fn (ι u) = v := fun z => by
    obtain ⟨s, -, hs⟩ := hseg z
    obtain ⟨u, hu⟩ : Q.cob.bordism.outCollar (Manifold.halfLineMk s, z) ∈ range ι :=
      hr ▸ hQ.isInteriorPoint_of_mem_Ioo (hs ▸ hv)
    exact ⟨s, u, hu, hu ▸ hs⟩
  obtain ⟨s, u, hu, huv⟩ := hlift x
  obtain ⟨s', u', hu', huv'⟩ := hlift y
  obtain ⟨δ, hδ⟩ := exists_homotopic_map_of_range_eq_interior he.toIsEmbedding hr γ
    ((Manifold.collarSegment hc.continuous s x).cast rfl hu)
    ((Manifold.collarSegment hc.continuous s' y).cast rfl hu')
  obtain ⟨ρ, hρ, hδρ⟩ := hQ.exists_homotopic_interior_level_of_le hι he hr hv
    (fun z hz => ((hcrit z hz).trans hv0.1.2).ne) δ huv huv'
    (fun z hz _ => by
      rcases hidx z hz with e | e | e <;> simp_all)
    fun t z hz hlt => absurd ((hcrit z hz).trans hv0.1.2) hlt.not_gt
  exact exists_homotopic_bottom_of_level hc.toIsEmbedding he.continuous hu hu' γ hδ hδρ
    fun t => hin _ (hρ t).ge

/-- **Into the incoming end.**  If the indices are at least two, a path between two points of the
incoming end deforms rel ends into it. -/
theorem HasIndices.exists_homotopic_inEnd {Q : Piece X X'} (h : Q.HasIndices {2, 3, 4})
    {x y : X.carrier} (γ : Path (Q.cob.bordism.inEnd x) (Q.cob.bordism.inEnd y)) :
    ∃ τ : Path x y, (τ.map Q.cob.bordism.inEnd.continuous).Homotopic γ := by
  obtain ⟨hQ, hidx⟩ := h
  have hc := Q.cob.bordism.isLocalDiffeomorph_inCollar.isLocalHomeomorph
    |>.isOpenEmbedding_of_injective Q.cob.bordism.injective_inCollar
  have hcont : Continuous fun z => 1 - Q.fn z := continuous_const.sub hQ.contMDiff.continuous
  obtain ⟨v₀, hv₀, hlevel⟩ := Manifold.exists_level_in_collar hc hcont
    (fun y => by
      have h0 : Q.fn (Q.cob.bordism.inEnd y) = 0 := (hQ.eq_zero_iff _).2 ⟨y, rfl⟩
      exact sub_eq_self.2 h0)
    fun z hz => sub_lt_self _ <| (hQ.mem_Icc z).1.lt_of_ne' fun e => by
      obtain ⟨y, hy⟩ := (hQ.eq_zero_iff z).1 e
      exact hz ⟨y, hy⟩
  obtain ⟨v₁, hv₁, hcrit⟩ := Manifold.exists_lt_one_forall_lt hcont
    (Manifold.isClosed_setOf_isCriticalPoint
      (hQ.contMDiff.of_le (WithTop.coe_le_coe.2 le_top))).isCompact fun z hz =>
        sub_lt_self _ (hQ.mem_Ioo_of_isInteriorPoint (hQ.isInteriorPoint z hz)).1
  obtain ⟨w, hw0, hw1⟩ := exists_between (max_lt (max_lt hv₀ hv₁) (zero_lt_one (α := ℝ)))
  simp only [max_lt_iff] at hw0
  have hv : 1 - w ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith [hw0.2]⟩
  have hlt : ∀ z, Manifold.IsCriticalPoint (𝓡∂ 4) Q.fn z → 1 - w < Q.fn z := fun z hz => by
    linarith [hcrit z hz, hw0.1.2]
  obtain ⟨hin, hseg⟩ := hlevel w ⟨hw0.1.1, hw1⟩
  obtain ⟨U, _, _, _, _, _, ι, hι, he, hr⟩ := Q.cob.bordism.exists_interior
  have hlift : ∀ z, ∃ (s : ℝ) (u : U),
      ι u = Q.cob.bordism.inCollar (Manifold.halfLineMk s, z) ∧ Q.fn (ι u) = 1 - w := fun z => by
    obtain ⟨s, -, hs⟩ := hseg z
    have hs' : Q.fn (Q.cob.bordism.inCollar (Manifold.halfLineMk s, z)) = 1 - w := by linarith
    obtain ⟨u, hu⟩ : Q.cob.bordism.inCollar (Manifold.halfLineMk s, z) ∈ range ι :=
      hr ▸ hQ.isInteriorPoint_of_mem_Ioo (hs' ▸ hv)
    exact ⟨s, u, hu, hu ▸ hs'⟩
  obtain ⟨s, u, hu, huv⟩ := hlift x
  obtain ⟨s', u', hu', huv'⟩ := hlift y
  obtain ⟨δ, hδ⟩ := exists_homotopic_map_of_range_eq_interior he.toIsEmbedding hr γ
    ((Manifold.collarSegment hc.continuous s x).cast rfl hu)
    ((Manifold.collarSegment hc.continuous s' y).cast rfl hu')
  obtain ⟨ρ, hρ, hδρ⟩ := hQ.exists_homotopic_interior_level_of_ge hι he hr hv
    (fun z hz => (hlt z hz).ne') δ huv huv'
    (fun z hz _ => by
      rcases hidx z hz with e | e | e <;> simp_all)
    fun t z hz h' => absurd (hlt z hz) h'.not_gt
  exact exists_homotopic_bottom_of_level hc.toIsEmbedding he.continuous hu hu' γ hδ hδρ
    fun t => hin _ (by linarith [hρ t])

end FloerAnalysis.Piece

end
