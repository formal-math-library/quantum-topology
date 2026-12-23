/-
The fills of two crossing traces meet transversally.
-/
import Canon.Bridge.Proofs.EquivariantSphere.Compression

/-!
# Crossing fills

Let two traces cross only inside triangles, as lines do, and give them fill data with the same
markers, with no depth in common and deeper for inner curves also between disjoint curves of the
two.  Near each common point of the fills there are coordinates of space in which they are two
coordinate planes, and every common point is joined within both fills to a crossing of the traces.

## Main definitions

* `EquivariantSphere.IsCrossingPair`: the hypotheses.

## Main results

* `EquivariantSphere.IsCrossingPair.exists_pair_chart`: the coordinates at a common point.
* `EquivariantSphere.IsCrossingPair.exists_joined_crossing`: the connection to a crossing.
-/

open Set Metric Topology

noncomputable section

namespace EquivariantSphere

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {V : Type*}

/-- Two traces crossing as lines inside triangles, with data in one order. -/
structure IsCrossingPair (T : Set (Finset V)) (τ τ' : Set (V → ℝ)) (q : Finset V → V → ℝ)
    (r r' : Finset V → Set (V → ℝ) → ℝ) : Prop where
  isTrace : IsTrace T τ
  isTrace' : IsTrace T τ'
  data : IsFillData T τ q r
  data' : IsFillData T τ' q r'
  avoid_edges : Disjoint (τ ∩ τ') (skeleton T 2)
  chart : ∀ s ∈ T, ∀ x ∈ τ ∩ τ' ∩ rim s, ∃ g : ℝ × ℝ → rim s, IsOpenEmbedding g ∧
    (g 0 : V → ℝ) = x ∧ (∀ p, (g p : V → ℝ) ∈ τ ↔ p.1 = 0) ∧
      ∀ p, (g p : V → ℝ) ∈ τ' ↔ p.2 = 0
  depth_ne : ∀ s ∈ T, ∀ x ∈ τ ∩ rim s, ∀ y ∈ τ' ∩ rim s,
    r s (curveAt τ s x) ≠ r' s (curveAt τ' s y)
  depth_lt_of_disjoint : ∀ s ∈ T, ∀ x ∈ τ ∩ rim s, ∀ y ∈ τ' ∩ rim s,
    Disjoint (curveAt τ s x) (curveAt τ' s y) →
      (curveAt τ s x ∩ region s (curveAt τ' s y) (q s)).Nonempty →
        r' s (curveAt τ' s y) < r s (curveAt τ s x)
  depth_lt_of_disjoint' : ∀ s ∈ T, ∀ x ∈ τ ∩ rim s, ∀ y ∈ τ' ∩ rim s,
    Disjoint (curveAt τ s x) (curveAt τ' s y) →
      (curveAt τ' s y ∩ region s (curveAt τ s x) (q s)).Nonempty →
        r s (curveAt τ s x) < r' s (curveAt τ' s y)

variable {T : Set (Finset V)} {τ τ' : Set (V → ℝ)} {q : Finset V → V → ℝ}
  {r r' : Finset V → Set (V → ℝ) → ℝ} {s : Finset V} {x y z p : V → ℝ}

/-- The hypotheses do not prefer one of the traces. -/
theorem IsCrossingPair.symm (h : IsCrossingPair T τ τ' q r r') :
    IsCrossingPair T τ' τ q r' r where
  isTrace := h.isTrace'
  isTrace' := h.isTrace
  data := h.data'
  data' := h.data
  avoid_edges := inter_comm τ τ' ▸ h.avoid_edges
  chart s hs x hx := by
    obtain ⟨g, hg, hg0, hτ, hτ'⟩ := h.chart s hs x ⟨⟨hx.1.2, hx.1.1⟩, hx.2⟩
    exact ⟨g ∘ Homeomorph.prodComm ℝ ℝ, hg.comp (Homeomorph.isOpenEmbedding _),
      by simpa [Prod.swap, Prod.mk_zero_zero] using hg0, fun p => hτ' _, fun p => hτ _⟩
  depth_ne s hs x hx y hy := (h.depth_ne s hs y hy x hx).symm
  depth_lt_of_disjoint s hs x hx y hy hd hn := h.depth_lt_of_disjoint' s hs y hy x hx hd.symm hn
  depth_lt_of_disjoint' s hs x hx y hy hd hn := h.depth_lt_of_disjoint s hs y hy x hx hd.symm hn

/-- Near a point inside a tetrahedron on a piece the fill is that piece. -/
theorem IsTrace.exists_open_fill_eq_piece (hT : IsManifoldComplex T) (hτ : IsTrace T τ)
    (hd : IsFillData T τ q r) (hs : s ∈ T) (hx : x ∈ τ ∩ rim s) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hz : z ∈ rim s) (hp : radial s t z ∈ piece τ q r s x) :
    ∃ U : Set (V → ℝ), IsOpen U ∧ radial s t z ∈ U ∧
      ∀ w ∈ U, (w ∈ fill T τ q r ↔ w ∈ piece τ q r s x) := by
  let pairs := {a : Finset V × Set (V → ℝ) |
    (a.1 ∈ T ∧ ∃ x ∈ τ ∩ rim a.1, curveAt τ a.1 x = a.2) ∧ a ≠ (s, curveAt τ s x)}
  let K := ⋃ a ∈ pairs, image2 (radial a.1) (Icc (r a.1 a.2) 1) a.2 ∪
    radial a.1 (r a.1 a.2) '' region a.1 a.2 (q a.1)
  have hK : IsClosed K := by
    refine (((hτ.finite_pairs hT).subset fun a ha => ha.1).isCompact_biUnion ?_).isClosed
    rintro ⟨s', c⟩ ⟨⟨hs', y, hy, hc⟩, -⟩
    obtain rfl : curveAt τ s' y = c := hc
    exact hτ.isCompact_piece hT hd hs' hy
  refine ⟨Kᶜ, hK.isOpen_compl, fun h => ?_, fun w hw => ⟨fun h => ?_, mem_fill_of_mem_piece hs hx⟩⟩
  · obtain ⟨⟨s', c⟩, ⟨⟨hs', y, hy, hc⟩, hne⟩, hp'⟩ := mem_iUnion₂.1 h
    obtain rfl : curveAt τ s' y = c := hc
    rcases hτ.eq_or_mem_of_mem_piece hT hd hs hs' hx hy hp hp' with ⟨rfl, he⟩ | ⟨hm, -⟩
    · exact hne (by rw [he])
    · exact radial_notMem_skeleton hT hs hz ht.1.le ht.2
        (hτ.subset_skeleton (curveAt_subset _ _ _ hm).1)
  · obtain ⟨s', hs', h⟩ := mem_iUnion₂.1 h
    obtain ⟨y, hy, h⟩ := mem_iUnion₂.1 h
    by_cases he : (s', curveAt τ s' y) = (s, curveAt τ s x)
    · obtain ⟨rfl, he⟩ := Prod.mk.inj he
      change w ∈ piece τ q r s' y at h
      rwa [piece, he] at h
    · exact absurd (mem_iUnion₂.2 ⟨(s', curveAt τ s' y), ⟨⟨hs', y, hy, rfl⟩, he⟩, h⟩) hw

/-- A point inside a tetrahedron on a fill is on a piece there. -/
theorem exists_mem_piece (hT : IsManifoldComplex T) (hd : IsFillData T τ q r) (hs : s ∈ T)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hz : z ∈ rim s) (hp : radial s t z ∈ fill T τ q r) :
    ∃ x ∈ τ ∩ rim s, radial s t z ∈ piece τ q r s x := by
  obtain ⟨s', hs', hp⟩ := mem_iUnion₂.1 hp
  obtain ⟨x, hx, hp⟩ := mem_iUnion₂.1 hp
  obtain ⟨t', ht', z', hz', he, -⟩ := exists_radial_of_mem_piece hd hs' hx hp
  rcases radial_eq_radial (hT.card_eq s' hs') (hT.card_eq s hs) hz' hz
    ⟨(hd.depth_mem s' hs' x hx).1.trans_le ht'.1, ht'.2⟩ ⟨ht.1, ht.2.le⟩ he with
    ⟨-, h, -⟩ | ⟨rfl, -, -⟩
  · exact absurd h ht.2.ne
  · exact ⟨x, hx, hp⟩

/-- A point outside the tetrahedra's insides on a fill is on the trace, and a point of a fill
inside one is not its barycentre. -/
theorem exists_radial_of_mem_fill (hT : IsManifoldComplex T) (hτ : IsTrace T τ)
    (hd : IsFillData T τ q r) (hp : p ∈ fill T τ q r) :
    p ∈ τ ∨ ∃ s ∈ T, ∃ t ∈ Ioo (0 : ℝ) 1, ∃ z ∈ rim s, radial s t z = p := by
  obtain ⟨s, hs, hp'⟩ := mem_iUnion₂.1 hp
  obtain ⟨x, hx, hp'⟩ := mem_iUnion₂.1 hp'
  obtain ⟨t, ht, z, hz, rfl, -⟩ := exists_radial_of_mem_piece hd hs hx hp'
  rcases ht.2.lt_or_eq with h | rfl
  · exact Or.inr ⟨s, hs, t, ⟨(hd.depth_mem s hs x hx).1.trans_le ht.1, h⟩, z, hz, rfl⟩
  · rw [radial_one] at hp ⊢
    exact Or.inl ((hτ.isRadialNear_fill hT hd).1.subset ⟨hp, rim_subset_skeleton hT hs hz⟩)

/-- Coordinates inside a tetrahedron from a share and coordinates on its rim. -/
theorem exists_cell_coordinates (hT : IsManifoldComplex T) (hs : s ∈ T) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) {g : ℝ × ℝ → rim s} (hg : IsOpenEmbedding g) {U : Set (V → ℝ)}
    (hU : IsOpen U) (hp : radial s t (g 0) ∈ U) {lo hi : ℝ} (hlo : lo < t) (hhi : t < hi) :
    ∃ (ψ : (ℝ × ℝ) × ℝ → polyhedron T) (ι σ : ℝ → ℝ), IsOpenEmbedding ψ ∧ StrictMono σ ∧
      σ 0 = 0 ∧ StrictMono ι ∧ ι 0 = t ∧ (∀ u, ι u ∈ Ioo lo hi ∧ ι u ∈ Ioo (0 : ℝ) 1) ∧
      (∀ v, (ψ v : V → ℝ) ∈ U) ∧
      ∀ v, (ψ v : V → ℝ) = radial s (ι v.2) (g (σ v.1.1, σ v.1.2)) := by
  obtain ⟨σ₁, hσ₁, hmono, hσ₁0, hbd⟩ := exists_shrink_line
    (lt_min (lt_min ht.1 (sub_pos.2 ht.2)) (lt_min (sub_pos.2 hlo) (sub_pos.2 hhi)))
  have hι : ∀ u, t + σ₁ u ∈ Ioo lo hi ∧ t + σ₁ u ∈ Ioo (0 : ℝ) 1 := fun u => by
    have := hbd u
    simp only [lt_min_iff, abs_lt] at this
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  let ι₀ : ℝ → Ioo (0 : ℝ) 1 := fun u => ⟨t + σ₁ u, (hι u).2⟩
  have hι₀ : IsOpenEmbedding ι₀ := IsOpenEmbedding.of_comp _ isOpen_Ioo.isOpenEmbedding_subtypeVal
    ((Homeomorph.addLeft t).isOpenEmbedding.comp hσ₁)
  let ψ₀ : (ℝ × ℝ) × ℝ → polyhedron T := fun v => radialPoint hs (ι₀ v.2, g v.1)
  have hψ₀ : IsOpenEmbedding ψ₀ := (isOpenEmbedding_radial hT hs).comp
    ((hι₀.prodMap hg).comp (Homeomorph.prodComm (ℝ × ℝ) ℝ).isOpenEmbedding)
  have h0 : (ψ₀ 0 : V → ℝ) ∈ U := by
    show radial s (t + σ₁ 0) (g 0) ∈ U
    rwa [hσ₁0, add_zero]
  obtain ⟨σ, hσ, hσm, hσ0, hin⟩ :=
    exists_shrink (hU.preimage (continuous_subtype_val.comp hψ₀.continuous)) h0
  exact ⟨ψ₀ ∘ Prod.map (Prod.map σ σ) σ, fun u => t + σ₁ (σ u), σ,
    hψ₀.comp ((hσ.prodMap hσ).prodMap hσ), hσm, hσ0,
    fun a b h => add_lt_add_right (hmono (hσm h)) t, by simp only [hσ0, hσ₁0, add_zero],
    fun u => hι _, fun v => hin v, fun v => rfl⟩

namespace IsCrossingPair

/-- The coordinates at a common point inside a tetrahedron of a wall of the first fill with the
second one, when the second depth is the larger. -/
theorem exists_pair_chart_cell (h : IsCrossingPair T τ τ' q r r') (hT : IsManifoldComplex T)
    (hs : s ∈ T) (hx : x ∈ τ ∩ rim s) (hy : y ∈ τ' ∩ rim s) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hz : z ∈ rim s) (hp : radial s t z ∈ piece τ q r s x) (hp' : radial s t z ∈ piece τ' q r' s y)
    (hlt : r s (curveAt τ s x) < r' s (curveAt τ' s y)) :
    ∃ ψ : (ℝ × ℝ) × ℝ → polyhedron T, IsOpenEmbedding ψ ∧ (ψ 0 : V → ℝ) = radial s t z ∧
      (∀ v, (ψ v : V → ℝ) ∈ fill T τ q r ↔ v.1.1 = 0) ∧
      ∀ v, (ψ v : V → ℝ) ∈ fill T τ' q r' ↔ v.1.2 = 0 := by
  have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  have hq' := h.data'.marker_mem s hs
  have hP := (radial_mem_piece_iff hT h.data hs hx ht1 hz).1 hp
  have hQ := (radial_mem_piece_iff hT h.data' hs hy ht1 hz).1 hp'
  have hrt : r' s (curveAt τ' s y) ≤ t := hQ.elim (fun e => e.2) fun e => e.2.ge
  have hzc : z ∈ curveAt τ s x := hP.elim (fun e => e.1) fun e => absurd (e.2 ▸ hrt) hlt.not_ge
  obtain ⟨U₁, hU₁, hpU₁, hfill₁⟩ :=
    h.isTrace.exists_open_fill_eq_piece hT h.data hs hx ht hz hp
  obtain ⟨U₂, hU₂, hpU₂, hfill₂⟩ :=
    h.isTrace'.exists_open_fill_eq_piece hT h.data' hs hy ht hz hp'
  -- the wall of the first
  have hwall : ∀ {t' : ℝ} {w : V → ℝ}, r s (curveAt τ s x) < t' → t' ∈ Ioo (0 : ℝ) 1 →
      w ∈ rim s → radial s t' w ∈ U₁ →
        (radial s t' w ∈ fill T τ q r ↔ w ∈ curveAt τ s x) := fun {t' w} hlt' ht' hw hU => by
    rw [hfill₁ _ hU, radial_mem_piece_iff hT h.data hs hx ⟨ht'.1, ht'.2.le⟩ hw]
    exact ⟨fun e => e.elim (fun e => e.1) fun e => absurd e.2 hlt'.ne',
      fun e => Or.inl ⟨e, hlt'.le⟩⟩
  -- on coordinates of the rim the first trace is one curve
  have hcurve : ∀ {g : ℝ × ℝ → rim s}, IsOpenEmbedding g → (g 0 : V → ℝ) = z →
      (∀ p, (g p : V → ℝ) ∈ τ ↔ p.1 = 0) → ∀ p, (g p : V → ℝ) ∈ curveAt τ s x ↔ p.1 = 0 := by
    intro g hg hg0 hgτ p
    refine ⟨fun e => (hgτ p).1 (curveAt_subset _ _ _ e).1, fun e => ?_⟩
    rw [curveAt_eq_of_mem_curveAt hzc]
    exact ((isPreconnected_univ.image (fun b : ℝ => (g (0, b) : V → ℝ))
      (continuous_subtype_val.comp (hg.continuous.comp
        (continuous_const.prodMk continuous_id))).continuousOn).subset_connectedComponentIn
      ⟨0, mem_univ _, by simp only [Prod.mk_zero_zero, hg0]⟩
      (by rintro _ ⟨b, -, rfl⟩; exact ⟨(hgτ _).2 rfl, (g _).2⟩))
      ⟨p.2, mem_univ _, by rw [← e]⟩
  by_cases hzd : z ∈ curveAt τ' s y
  · obtain ⟨g, hg, hg0, hgτ, hgτ'⟩ := h.chart s hs z
      ⟨⟨(curveAt_subset _ _ _ hzc).1, (curveAt_subset _ _ _ hzd).1⟩, hz⟩
    obtain ⟨hline, e, he0, heR⟩ :=
      h.isTrace'.exists_side_of_chart hT hs hy hq' hzd hg hg0 hgτ'
    have he : ∀ {b : ℝ}, e b = 0 ↔ b = 0 := fun {b} =>
      ⟨fun hb => e.injective (hb.trans he0.symm), fun hb => hb ▸ he0⟩
    let g₁ := g ∘ (Homeomorph.refl ℝ).prodCongr e
    have hg₁ : IsOpenEmbedding g₁ := hg.comp (Homeomorph.isOpenEmbedding _)
    have hg₁0 : (g₁ 0 : V → ℝ) = z := by simp [g₁, Prod.map, he0, Prod.mk_zero_zero, hg0]
    have hd₁ : ∀ p, (g₁ p : V → ℝ) ∈ curveAt τ' s y ↔ p.2 = 0 := fun p =>
      ⟨fun hc => he.1 ((hgτ' _).1 (curveAt_subset _ _ _ hc).1), fun hp2 => hline _ (he.2 hp2)⟩
    rcases hrt.lt_or_eq with hr' | hr'
    · -- two walls
      obtain ⟨ψ, ι, σ, hψ, hσ, hσ0, -, hι0, hι, hψU, hψv⟩ := exists_cell_coordinates hT hs ht hg₁
        (hU₁.inter hU₂) (show radial s t (g₁ 0) ∈ U₁ ∩ U₂ by rw [hg₁0]; exact ⟨hpU₁, hpU₂⟩)
        hr' ht.2
      have hσz : ∀ {u : ℝ}, σ u = 0 ↔ u = 0 := fun {u} =>
        ⟨fun e => hσ.injective (e.trans hσ0.symm), fun e => e ▸ hσ0⟩
      refine ⟨ψ, hψ, by rw [hψv]; simp [hι0, hσ0, Prod.mk_zero_zero, hg₁0], fun v => ?_,
        fun v => ?_⟩
      · rw [hψv, hwall (hlt.trans (hι _).1.1) (hι _).2 (g₁ _).2 (hψv v ▸ (hψU v).1)]
        exact (hcurve hg₁ hg₁0 (fun p => hgτ _) _).trans hσz
      · rw [hψv, hfill₂ _ (hψv v ▸ (hψU v).2),
          radial_mem_piece_iff hT h.data' hs hy ⟨(hι _).2.1, (hι _).2.2.le⟩ (g₁ _).2, hd₁, hσz]
        exact ⟨fun e => e.elim (fun e => e.1) fun e => absurd e.2 (hι _).1.1.ne',
          fun e => Or.inl ⟨e, (hι _).1.1.le⟩⟩
    · -- a wall at a rim of a cap
      obtain ⟨ψ, ι, σ, hψ, hσ, hσ0, hιm, hι0, hι, hψU, hψv⟩ := exists_cell_coordinates hT hs ht hg₁
        (hU₁.inter hU₂) (show radial s t (g₁ 0) ∈ U₁ ∩ U₂ by rw [hg₁0]; exact ⟨hpU₁, hpU₂⟩)
        (hlt.trans_le hr'.le) ht.2
      have hσz : ∀ {u : ℝ}, σ u = 0 ↔ u = 0 := fun {u} =>
        ⟨fun e => hσ.injective (e.trans hσ0.symm), fun e => e ▸ hσ0⟩
      let bend : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
        { toFun := fun v => ((v.1.1, (unbend (v.2, v.1.2)).2), (unbend (v.2, v.1.2)).1)
          invFun := fun w =>
            ((w.1.1, (unbend.symm (w.2, w.1.2)).2), (unbend.symm (w.2, w.1.2)).1)
          left_inv := fun v => by simp
          right_inv := fun w => by simp }
      refine ⟨ψ ∘ bend.symm, hψ.comp bend.symm.isOpenEmbedding, ?_, fun v => ?_, fun v => ?_⟩
      · have hb : bend.symm 0 = 0 := by
          refine (bend.symm_apply_eq).2 ?_
          simp [bend, unbend, Prod.ext_iff]
        rw [Function.comp_apply, hb, hψv]
        simp [hι0, hσ0, Prod.mk_zero_zero, hg₁0]
      · obtain ⟨v, rfl⟩ := bend.surjective v
        simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
        rw [hψv, hwall (hι _).1.1 (hι _).2 (g₁ _).2 (hψv v ▸ (hψU v).1)]
        exact (hcurve hg₁ hg₁0 (fun p => hgτ _) _).trans hσz
      · obtain ⟨v, rfl⟩ := bend.surjective v
        simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
        rw [hψv, hfill₂ _ (hψv v ▸ (hψU v).2),
          radial_mem_piece_iff hT h.data' hs hy ⟨(hι _).2.1, (hι _).2.2.le⟩ (g₁ _).2, hd₁, hσz,
          show ((g₁ (σ v.1.1, σ v.1.2) : V → ℝ) ∈ region s (curveAt τ' s y) (q s)) ↔
            0 ≤ σ v.1.2 from heR (σ v.1.1, σ v.1.2)]
        show _ ↔ min v.2 v.1.2 = 0
        have hσle : 0 ≤ σ v.1.2 ↔ 0 ≤ v.1.2 := by
          conv_lhs => rw [← hσ0, hσ.le_iff_le]
        have hιle : t ≤ ι v.2 ↔ 0 ≤ v.2 := by
          conv_lhs => rw [← hι0, hιm.le_iff_le]
        have hιeq : ι v.2 = t ↔ v.2 = 0 := by
          conv_lhs => rw [← hι0, hιm.injective.eq_iff]
        rw [hr', hσle, hιle, hιeq]
        constructor
        · rintro (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩)
          · rw [h₁, min_eq_right h₂]
          · rw [h₂, min_eq_left h₁]
        · intro hm
          rcases le_total v.2 v.1.2 with hl | hl
          · rw [min_eq_left hl] at hm
            exact Or.inr ⟨hm ▸ hl, hm⟩
          · rw [min_eq_right hl] at hm
            exact Or.inl ⟨hm, hm ▸ hl⟩
  · -- a wall through the inside of a cap
    obtain ⟨hzR, htr⟩ := hQ.resolve_left fun e => hzd e.1
    obtain ⟨φ, hφ, hφ0, hφτ⟩ := h.isTrace.exists_chart hT hs ⟨(curveAt_subset _ _ _ hzc).1, hz⟩
    let g := φ ∘ Homeomorph.prodComm ℝ ℝ
    have hg : IsOpenEmbedding g := hφ.comp (Homeomorph.isOpenEmbedding _)
    have hg0 : (g 0 : V → ℝ) = z := by simpa [g, Prod.swap, Prod.mk_zero_zero] using hφ0
    have hgτ : ∀ p, (g p : V → ℝ) ∈ τ ↔ p.1 = 0 := fun p => hφτ _
    set K := connectedComponentIn (rim s \ curveAt τ' s y) (q s)
    have hW : IsOpen {p : ℝ × ℝ | (g p : V → ℝ) ∉ closure K ∧ (g p : V → ℝ) ∉ curveAt τ' s y} :=
      (isClosed_closure.isOpen_compl.preimage (continuous_subtype_val.comp hg.continuous)).inter
        ((isClosed_curveAt (h.isTrace'.isCompact.isClosed.inter (isCompact_rim s).isClosed)
          y).isOpen_compl.preimage (continuous_subtype_val.comp hg.continuous))
    obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hW 0 (show _ ∧ _ by
      rw [hg0]
      exact ⟨notMem_closure_component hz hzd hzR.2, hzd⟩)
    obtain ⟨σ', hσ', hσ'm, hσ'0, hbd⟩ := exists_shrink_line hδ
    let g₁ := g ∘ Prod.map σ' σ'
    have hg₁ : IsOpenEmbedding g₁ := hg.comp (hσ'.prodMap hσ')
    have hg₁0 : (g₁ 0 : V → ℝ) = z := by simp [g₁, Prod.map, hσ'0, Prod.mk_zero_zero, hg0]
    have hgW : ∀ p, (g₁ p : V → ℝ) ∉ closure K ∧ (g₁ p : V → ℝ) ∉ curveAt τ' s y := fun p =>
      hsub (a := (σ' p.1, σ' p.2)) (by simp [Prod.norm_def, hbd])
    obtain ⟨ψ, ι, σ, hψ, hσ, hσ0, hιm, hι0, hι, hψU, hψv⟩ := exists_cell_coordinates hT hs ht hg₁
      (hU₁.inter hU₂) (show radial s t (g₁ 0) ∈ U₁ ∩ U₂ by rw [hg₁0]; exact ⟨hpU₁, hpU₂⟩)
      (hlt.trans_eq htr.symm) ht.2
    let swap : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
      { toFun := fun v => ((v.1.1, v.2), v.1.2)
        invFun := fun v => ((v.1.1, v.2), v.1.2) }
    refine ⟨ψ ∘ swap, hψ.comp swap.isOpenEmbedding, ?_, fun v => ?_, fun v => ?_⟩
    · rw [Function.comp_apply, show swap 0 = 0 from rfl, hψv]
      simp [hι0, hσ0, Prod.mk_zero_zero, hg₁0]
    · rw [Function.comp_apply, hψv,
        hwall (hι _).1.1 (hι _).2 (g₁ _).2 (hψv (swap v) ▸ (hψU _).1)]
      refine (hcurve hg₁ hg₁0 (fun p => (hgτ _).trans
        ⟨fun e => hσ'm.injective (e.trans hσ'0.symm), fun e => (congrArg σ' e).trans hσ'0⟩) _).trans ?_
      exact ⟨fun e => hσ.injective (e.trans hσ0.symm), fun e => by
        show σ v.1.1 = 0
        rw [e, hσ0]⟩
    · rw [Function.comp_apply, hψv, hfill₂ _ (hψv (swap v) ▸ (hψU _).2),
        radial_mem_piece_iff hT h.data' hs hy ⟨(hι _).2.1, (hι _).2.2.le⟩ (g₁ _).2]
      have hR : ∀ p, (g₁ p : V → ℝ) ∈ region s (curveAt τ' s y) (q s) := fun p =>
        ⟨(g₁ p).2, fun e => (hgW p).1 (subset_closure e)⟩
      show _ ↔ v.1.2 = 0
      rw [← hιm.injective.eq_iff (b := (0 : ℝ)), hι0, htr]
      exact ⟨fun e => e.elim (fun e => absurd e.1 (hgW _).2) fun e => e.2,
        fun e => Or.inr ⟨hR _, e⟩⟩

/-- The tetrahedra at a crossing, with coordinates across their common triangle. -/
theorem exists_pair_chart_skeleton (h : IsCrossingPair T τ τ' q r r') (hT : IsManifoldComplex T)
    (hz : z ∈ τ ∩ τ') :
    ∃ ψ : (ℝ × ℝ) × ℝ → polyhedron T, IsOpenEmbedding ψ ∧ (ψ 0 : V → ℝ) = z ∧
      (∀ v, (ψ v : V → ℝ) ∈ fill T τ q r ↔ v.1.1 = 0) ∧
      (∀ v, (ψ v : V → ℝ) ∈ fill T τ' q r' ↔ v.1.2 = 0) ∧
      ∀ v, (ψ v : V → ℝ) ∈ skeleton T 3 ↔ v.2 = 0 := by
  classical
  obtain ⟨s₁, hs₁, hz₁⟩ := exists_mem_rim_of_mem_skeleton hT (h.isTrace.subset_skeleton hz.1)
  obtain ⟨F, hFdef⟩ : ∃ F, F = carrier z := ⟨_, rfl⟩
  have hzF : z ∈ cell F := hFdef ▸ mem_cell_carrier hz₁.1
  have hFs₁ : F ⊆ s₁ := hFdef ▸ carrier_subset hz₁.1
  have hF3 : F.card = 3 := by
    have h4 := card_carrier_lt hz₁
    rw [hT.card_eq s₁ hs₁, ← hFdef] at h4
    have : ¬ F.card ≤ 2 := fun hle => disjoint_left.1 h.avoid_edges hz
      ⟨F, hle, ⟨s₁, hs₁, hFs₁⟩, hzF⟩
    omega
  have hcount : {s ∈ T | F ⊆ s}.ncard ≠ 1 := fun h1 =>
    (h.isTrace.subset_interior hz.1).2 F hF3 h1 hzF
  obtain ⟨s₂, ⟨hs₂, hFs₂⟩, hne⟩ : ∃ s₂ ∈ {s ∈ T | F ⊆ s}, s₂ ≠ s₁ := by
    by_contra! hall
    exact hcount (ncard_eq_one.2 ⟨s₁, eq_singleton_iff_unique_mem.2 ⟨⟨hs₁, hFs₁⟩, hall⟩⟩)
  obtain ⟨g, hg, hg0, hgτ, hgτ'⟩ := h.chart s₁ hs₁ z ⟨hz, hz₁⟩
  -- shrink into the inside of the triangle
  have hO : IsOpen {p : ℝ × ℝ | ∀ v ∈ F, 0 < (g p : V → ℝ) v} := by
    simp only [ofPred_forall]
    exact isOpen_biInter_finset fun v _ => isOpen_lt continuous_const
      ((continuous_apply v).comp (continuous_subtype_val.comp hg.continuous))
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hO 0 (show ∀ v ∈ F, _ by
    intro v hv
    rw [hg0]
    refine pos_of_notMem_rim hzF (fun hr => ?_) hv
    have := card_carrier_lt hr
    rw [← hFdef] at this
    omega)
  obtain ⟨σ', hσ', hσ'm, hσ'0, hbd⟩ := exists_shrink_line hδ
  let g₁ := g ∘ Prod.map σ' σ'
  have hg₁ : IsOpenEmbedding g₁ := hg.comp (hσ'.prodMap hσ')
  have hpos : ∀ p, ∀ v ∈ F, 0 < (g₁ p : V → ℝ) v := fun p =>
    hsub (a := (σ' p.1, σ' p.2)) (by simp [Prod.norm_def, hbd])
  have hcellF : ∀ p, (g₁ p : V → ℝ) ∈ cell F := fun p => by
    obtain ⟨hc, w, hw, hw0⟩ := (g₁ p).2
    refine mem_cell_of_subset hc hFs₁ fun u hu => ?_
    have hwF : w ∉ F := fun hwF => (hpos p w hwF).ne' hw0
    by_cases hus : u ∈ s₁
    · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 (show (s₁ \ F).card = 1 by
        rw [Finset.card_sdiff_of_subset hFs₁, hT.card_eq s₁ hs₁, hF3])
      have h₁ : u = a := Finset.mem_singleton.1 (ha ▸ Finset.mem_sdiff.2 ⟨hus, hu⟩)
      have h₂ : w = a := Finset.mem_singleton.1 (ha ▸ Finset.mem_sdiff.2 ⟨hw, hwF⟩)
      rw [h₁, ← h₂, hw0]
    · exact hc.1 u hus
  have hsubrim : ∀ {s : Finset V}, s ∈ T → F ⊆ s → ∀ p, (g₁ p : V → ℝ) ∈ rim s :=
    fun {s} hs hFs p => by
      obtain ⟨a, ha, haF⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show F.card < s.card by rw [hF3, hT.card_eq s hs]; norm_num)
      exact ⟨cell_mono hFs (hcellF p), a, ha, (hcellF p).1 a haF⟩
  -- the radii at which both fills are radial
  obtain ⟨-, hn⟩ := h.isTrace.isRadialNear_fill hT h.data
  obtain ⟨-, hn'⟩ := h.isTrace'.isRadialNear_fill hT h.data'
  obtain ⟨ρ₁, hρ₁, hr₁⟩ := hn s₁ hs₁
  obtain ⟨ρ₂, hρ₂, hr₂⟩ := hn s₂ hs₂
  obtain ⟨ρ₁', hρ₁', hr₁'⟩ := hn' s₁ hs₁
  obtain ⟨ρ₂', hρ₂', hr₂'⟩ := hn' s₂ hs₂
  obtain ⟨σ, hσ, hσm, hσ0, hσb⟩ := exists_shrink_line (lt_min (lt_min (sub_pos.2 hρ₁.2)
    (sub_pos.2 hρ₂.2)) (lt_min (sub_pos.2 hρ₁'.2) (sub_pos.2 hρ₂'.2)))
  have hb : ∀ u, ρ₁ < 1 - |σ u| ∧ ρ₂ < 1 - |σ u| ∧ ρ₁' < 1 - |σ u| ∧ ρ₂' < 1 - |σ u| := fun u => by
    have := hσb u
    simp only [lt_min_iff] at this
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have hb0 : ∀ u, 1 - |σ u| ∈ Ioc (0 : ℝ) 1 := fun u =>
    ⟨hρ₁.1.trans_lt (hb u).1, by linarith [abs_nonneg (σ u)]⟩
  let S : (ℝ × ℝ) × ℝ → Finset V := fun v => if 0 ≤ v.2 then s₁ else s₂
  have hS : ∀ v, S v ∈ T ∧ F ⊆ S v := fun v => by
    simp only [S]
    split_ifs
    exacts [⟨hs₁, hFs₁⟩, ⟨hs₂, hFs₂⟩]
  have hmemX : ∀ v, radial (S v) (1 - |σ v.2|) (g₁ v.1) ∈ polyhedron T := fun v =>
    cell_subset_polyhedron (hS v).1 (radial_mem_cell (hsubrim (hS v).1 (hS v).2 _).1
      (hb0 _).1.le (hb0 _).2)
  let ψ : (ℝ × ℝ) × ℝ → polyhedron T := fun v => ⟨_, hmemX v⟩
  have hzero : ∀ {u : ℝ}, σ u = 0 ↔ u = 0 := fun {u} =>
    ⟨fun e => hσm.injective (e.trans hσ0.symm), fun e => e ▸ hσ0⟩
  have hcont : Continuous ψ := by
    refine Continuous.subtype_mk ?_ _
    have hbase : ∀ s : Finset V, Continuous fun v : (ℝ × ℝ) × ℝ =>
        radial s (1 - |σ v.2|) (g₁ v.1 : V → ℝ) := fun s => (continuous_radial s).comp
      ((continuous_const.sub (hσ.continuous.comp continuous_snd).abs).prodMk
        (continuous_subtype_val.comp (hg₁.continuous.comp continuous_fst)))
    have e : (fun v : (ℝ × ℝ) × ℝ => radial (S v) (1 - |σ v.2|) (g₁ v.1 : V → ℝ)) = fun v =>
        if 0 ≤ v.2 then radial s₁ (1 - |σ v.2|) (g₁ v.1 : V → ℝ)
          else radial s₂ (1 - |σ v.2|) (g₁ v.1 : V → ℝ) := by
      funext v
      simp only [S]
      split_ifs <;> rfl
    rw [e]
    exact Continuous.if_le (hbase s₁) (hbase s₂) continuous_const continuous_snd fun v hv => by
      simp [← hv, hσ0, radial_one]
  have hinj : Function.Injective ψ := fun v w e => by
    have hrad := congrArg Subtype.val e
    have hS4 : ∀ v, (S v).card = 4 := fun v => hT.card_eq _ (hS v).1
    rcases radial_eq_radial (hS4 v) (hS4 w) (hsubrim (hS v).1 (hS v).2 _)
      (hsubrim (hS w).1 (hS w).2 _) (hb0 _) (hb0 _) hrad with ⟨hv1, hw1, hg⟩ | ⟨hSS, hu, hg⟩
    · have hv2 : v.2 = 0 := hzero.1 (abs_eq_zero.1 (by linarith))
      have hw2 : w.2 = 0 := hzero.1 (abs_eq_zero.1 (by linarith))
      exact Prod.ext (hg₁.injective (Subtype.ext hg)) (hv2.trans hw2.symm)
    · refine Prod.ext (hg₁.injective (Subtype.ext hg)) ?_
      have habs : |σ v.2| = |σ w.2| := by linarith
      have hsgn : (0 ≤ v.2) ↔ (0 ≤ w.2) := by
        simp only [S] at hSS
        split_ifs at hSS with a b <;>
          first | exact absurd hSS hne | exact absurd hSS.symm hne |
            (constructor <;> intro <;> linarith)
      rcases abs_eq_abs.1 habs with e' | e'
      · exact hσm.injective e'
      · rcases le_or_gt 0 v.2 with hv | hv
        · have h1 := hσ0 ▸ hσm.monotone hv
          have h2 := hσ0 ▸ hσm.monotone (hsgn.1 hv)
          exact hσm.injective (by linarith)
        · have h1 : σ v.2 < 0 := hσ0 ▸ hσm hv
          have h2 : σ w.2 < 0 := hσ0 ▸ hσm (not_le.1 (mt hsgn.2 hv.not_ge))
          exact hσm.injective (by linarith)
  have hskel : ∀ v, (ψ v : V → ℝ) ∈ skeleton T 3 ↔ v.2 = 0 := fun v => by
    refine ⟨fun hk => hzero.1 (abs_eq_zero.1 (by_contra fun hne0 => ?_)), fun hv => ?_⟩
    · exact radial_notMem_skeleton hT (hS v).1 (hsubrim (hS v).1 (hS v).2 _) (hb0 _).1.le
        (sub_lt_self _ ((abs_nonneg _).lt_of_ne (Ne.symm hne0))) hk
    · show radial _ _ _ ∈ _
      rw [hv, hσ0, abs_zero, sub_zero, radial_one]
      exact ⟨F, hF3.le, ⟨s₁, hs₁, hFs₁⟩, hcellF _⟩
  have hcharts : ∀ v, ∃ e : E3 → polyhedron T, IsOpenEmbedding e ∧ ψ v ∈ range e := fun v => by
    refine hT.exists_chart (ψ v) ⟨(ψ v).2, fun G hG h1 hG' => ?_⟩
    have hk : (ψ v : V → ℝ) ∈ skeleton T 3 := by
      obtain ⟨s, hs⟩ := ncard_eq_one.1 h1
      have hsG : s ∈ {s ∈ T | G ⊆ s} := hs ▸ rfl
      exact ⟨G, hG.le, ⟨s, hsG.1, hsG.2⟩, hG'⟩
    have hval : (ψ v : V → ℝ) = g₁ v.1 := by
      show radial _ _ _ = _
      rw [(hskel v).1 hk, hσ0, abs_zero, sub_zero, radial_one]
    obtain rfl : F = G := Finset.eq_of_subset_of_card_le (fun w hw => by
      by_contra hwG
      exact (hpos v.1 w hw).ne' (hval ▸ hG'.1 w hwG)) (by rw [hG, hF3])
    exact hcount h1
  have hopen : IsOpenMap ψ := fun O hO => by
    have h := isOpen_image_of_charts (hO.preimage threeLines.continuous)
      (hcont.comp threeLines.continuous).continuousOn
      (hinj.comp threeLines.injective).injOn fun w _ => hcharts _
    rwa [image_comp, image_preimage_eq _ threeLines.surjective] at h
  have hiff : ∀ {σ'' : Set (V → ℝ)} {q'' : Finset V → V → ℝ}
      {r'' : Finset V → Set (V → ℝ) → ℝ},
      (∀ t ∈ Ioc (ρ₁ ⊔ ρ₁') 1, ∀ w ∈ rim s₁, radial s₁ t w ∈ fill T σ'' q'' r'' ↔ w ∈ σ'') →
      (∀ t ∈ Ioc (ρ₂ ⊔ ρ₂') 1, ∀ w ∈ rim s₂, radial s₂ t w ∈ fill T σ'' q'' r'' ↔ w ∈ σ'') →
      ∀ v, (ψ v : V → ℝ) ∈ fill T σ'' q'' r'' ↔ (g₁ v.1 : V → ℝ) ∈ σ'' := by
    intro σ'' q'' r'' h₁ h₂ v
    show radial _ _ _ ∈ _ ↔ _
    simp only [S]
    split_ifs
    · exact h₁ _ ⟨max_lt (hb _).1 (hb _).2.2.1, (hb0 _).2⟩ _ (hsubrim hs₁ hFs₁ _)
    · exact h₂ _ ⟨max_lt (hb _).2.1 (hb _).2.2.2, (hb0 _).2⟩ _ (hsubrim hs₂ hFs₂ _)
  have hz' : ∀ {u : ℝ}, σ' u = 0 ↔ u = 0 := fun {u} =>
    ⟨fun e => hσ'm.injective (e.trans hσ'0.symm), fun e => e ▸ hσ'0⟩
  refine ⟨ψ, .of_continuous_injective_isOpenMap hcont hinj hopen, ?_, fun v => ?_, fun v => ?_,
    hskel⟩
  · show radial _ _ _ = z
    simp [hσ0, radial_one, g₁, Prod.map, hσ'0, Prod.mk_zero_zero, hg0]
  · rw [hiff (fun t ht => hr₁ t ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩)
      (fun t ht => hr₂ t ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩)]
    exact (hgτ _).trans hz'
  · rw [hiff (fun t ht => hr₁' t ⟨(le_max_right _ _).trans_lt ht.1, ht.2⟩)
      (fun t ht => hr₂' t ⟨(le_max_right _ _).trans_lt ht.1, ht.2⟩)]
    exact (hgτ' _).trans hz'

/-- A common point of the two fills is on both traces or inside a tetrahedron on two pieces. -/
theorem cases_of_mem_fills (h : IsCrossingPair T τ τ' q r r') (hT : IsManifoldComplex T)
    (hp : p ∈ fill T τ q r) (hp' : p ∈ fill T τ' q r') :
    p ∈ τ ∩ τ' ∨ ∃ s ∈ T, ∃ t ∈ Ioo (0 : ℝ) 1, ∃ z ∈ rim s, radial s t z = p ∧
      ∃ x ∈ τ ∩ rim s, ∃ y ∈ τ' ∩ rim s, p ∈ piece τ q r s x ∧ p ∈ piece τ' q r' s y := by
  rcases exists_radial_of_mem_fill hT h.isTrace h.data hp with h₁ | ⟨s, hs, t, ht, z, hz, rfl⟩
  · rcases exists_radial_of_mem_fill hT h.isTrace' h.data' hp' with h₂ | ⟨s, hs, t, ht, z, hz, rfl⟩
    · exact Or.inl ⟨h₁, h₂⟩
    · exact absurd (h.isTrace.subset_skeleton h₁) (radial_notMem_skeleton hT hs hz ht.1.le ht.2)
  · obtain ⟨x, hx, hpx⟩ := exists_mem_piece hT h.data hs ht hz hp
    obtain ⟨y, hy, hpy⟩ := exists_mem_piece hT h.data' hs ht hz hp'
    exact Or.inr ⟨s, hs, t, ht, z, hz, rfl, x, hx, y, hy, hpx, hpy⟩

/-- **At a common point the fills are two planes.** -/
theorem exists_pair_chart (h : IsCrossingPair T τ τ' q r r') (hT : IsManifoldComplex T)
    (hp : p ∈ fill T τ q r) (hp' : p ∈ fill T τ' q r') :
    ∃ ψ : (ℝ × ℝ) × ℝ → polyhedron T, IsOpenEmbedding ψ ∧ (ψ 0 : V → ℝ) = p ∧
      (∀ v, (ψ v : V → ℝ) ∈ fill T τ q r ↔ v.1.1 = 0) ∧
      ∀ v, (ψ v : V → ℝ) ∈ fill T τ' q r' ↔ v.1.2 = 0 := by
  rcases h.cases_of_mem_fills hT hp hp' with hτ | ⟨s, hs, t, ht, z, hz, rfl, x, hx, y, hy, hpx, hpy⟩
  · obtain ⟨ψ, hψ, h0, h₁, h₂, -⟩ := h.exists_pair_chart_skeleton hT hτ
    exact ⟨ψ, hψ, h0, h₁, h₂⟩
  rcases (h.depth_ne s hs x hx y hy).lt_or_gt with hlt | hlt
  · exact h.exists_pair_chart_cell hT hs hx hy ht hz hpx hpy hlt
  · obtain ⟨ψ, hψ, h0, h₁, h₂⟩ := h.symm.exists_pair_chart_cell hT hs hy hx ht hz hpy hpx hlt
    let swap : (ℝ × ℝ) × ℝ ≃ₜ (ℝ × ℝ) × ℝ :=
      (Homeomorph.prodComm ℝ ℝ).prodCongr (Homeomorph.refl ℝ)
    exact ⟨ψ ∘ swap, hψ.comp swap.isOpenEmbedding, h0, fun v => h₂ _, fun v => h₁ _⟩

/-- **Every common point is joined to a crossing.** -/
theorem exists_joined_crossing (h : IsCrossingPair T τ τ' q r r') (hT : IsManifoldComplex T)
    (hp : p ∈ fill T τ q r) (hp' : p ∈ fill T τ' q r') :
    ((connectedComponentIn (fill T τ q r ∩ fill T τ' q r') p) ∩ (τ ∩ τ')).Nonempty := by
  rcases h.cases_of_mem_fills hT hp hp' with hτ | ⟨s, hs, t, ht, z, hz, rfl, x, hx, y, hy, hpx, hpy⟩
  · exact ⟨p, mem_connectedComponentIn ⟨hp, hp'⟩, hτ⟩
  wlog hlt : r s (curveAt τ s x) < r' s (curveAt τ' s y) generalizing τ τ' r r' x y
  · have := this h.symm hp' hp y hy x hx hpy hpx
      ((h.depth_ne s hs x hx y hy).lt_or_gt.resolve_left hlt)
    rwa [inter_comm (fill T τ' q r'), inter_comm τ'] at this
  set a' := r' s (curveAt τ' s y)
  have ht1 : t ∈ Ioc (0 : ℝ) 1 := ⟨ht.1, ht.2.le⟩
  have hP := (radial_mem_piece_iff hT h.data hs hx ht1 hz).1 hpx
  have hQ := (radial_mem_piece_iff hT h.data' hs hy ht1 hz).1 hpy
  have hrt : a' ≤ t := hQ.elim (fun e => e.2) fun e => e.2.ge
  have hzc : z ∈ curveAt τ s x := hP.elim (fun e => e.1) fun e => absurd (e.2 ▸ hrt) hlt.not_ge
  obtain ⟨h0', h1'⟩ := h.data'.depth_mem s hs y hy
  -- up a segment over a crossing
  have up : ∀ {w : V → ℝ}, w ∈ curveAt τ s x → w ∈ curveAt τ' s y → ∀ {u : ℝ}, a' ≤ u → u ≤ 1 →
      ∀ {K : Set (V → ℝ)}, IsPreconnected K → K ⊆ fill T τ q r ∩ fill T τ' q r' →
        radial s u w ∈ K → radial s t z ∈ K →
          ((connectedComponentIn (fill T τ q r ∩ fill T τ' q r') (radial s t z)) ∩
            (τ ∩ τ')).Nonempty := by
    intro w hw hw' u hu hu1 K hK hKF hKu hKp
    have hwr := (curveAt_subset _ _ _ hw).2
    have hseg : (fun v => radial s v w) '' Icc u 1 ⊆ fill T τ q r ∩ fill T τ' q r' := by
      rintro _ ⟨v, hv, rfl⟩
      have hv0 : v ∈ Ioc (0 : ℝ) 1 := ⟨h0'.trans_le (hu.trans hv.1), hv.2⟩
      exact ⟨mem_fill_of_mem_piece hs hx ((radial_mem_piece_iff hT h.data hs hx hv0 hwr).2
          (Or.inl ⟨hw, hlt.le.trans (hu.trans hv.1)⟩)),
        mem_fill_of_mem_piece hs hy ((radial_mem_piece_iff hT h.data' hs hy hv0 hwr).2
          (Or.inl ⟨hw', hu.trans hv.1⟩))⟩
    refine ⟨w, ?_, (curveAt_subset _ _ _ hw).1, (curveAt_subset _ _ _ hw').1⟩
    exact (IsPreconnected.union (radial s u w) hKu
      (show radial s u w ∈ (fun v => radial s v w) '' Icc u 1 from ⟨u, left_mem_Icc.2 hu1, rfl⟩) hK
      (isPreconnected_Icc.image _ ((continuous_radial s).comp
        (continuous_id.prodMk continuous_const)).continuousOn)).subset_connectedComponentIn
      (Or.inl hKp) (union_subset hKF hseg) (Or.inr ⟨1, right_mem_Icc.2 hu1, radial_one s w⟩)
  by_cases hzd : z ∈ curveAt τ' s y
  · exact up hzc hzd hrt ht.2.le (isPreconnected_singleton (x := radial s t z))
      (singleton_subset_iff.2 ⟨hp, hp'⟩) rfl rfl
  obtain ⟨hzR, htr⟩ := hQ.resolve_left fun e => hzd e.1
  -- along the curve to the first crossing
  obtain ⟨y', hy', hy'd⟩ : (curveAt τ s x ∩ curveAt τ' s y).Nonempty := by
    by_contra hne
    refine lt_asymm hlt (h.depth_lt_of_disjoint s hs x hx y hy ?_ ⟨z, hzc, hzR⟩)
    exact disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 hne)
  obtain ⟨f, hf, -, hfc⟩ := h.isTrace.isJordanCurve_curveAt hT hs hx
  obtain ⟨ζ, rfl⟩ := hfc.superset hzc
  obtain ⟨ζ', rfl⟩ := hfc.superset hy'
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, Circle.exp θ = ζ⁻¹ * ζ' :=
    ⟨_, Circle.exp_arg _⟩
  let k : ℝ → V → ℝ := fun u => f (ζ * Circle.exp (u * θ))
  have hk : Continuous k :=
    hf.comp (continuous_const.mul (Circle.exp.continuous.comp (continuous_id.mul continuous_const)))
  have hk0 : k 0 = f ζ := by simp [k]
  have hk1 : k 1 = f ζ' := by simp [k, hθ]
  have hkc : ∀ u, k u ∈ curveAt τ s x := fun u => hfc.subset (mem_range_self _)
  have hdc : IsClosed (curveAt τ' s y) :=
    isClosed_curveAt (h.isTrace'.isCompact.isClosed.inter (isCompact_rim s).isClosed) y
  set A := Icc (0 : ℝ) 1 ∩ k ⁻¹' curveAt τ' s y
  have hA : IsClosed A := isClosed_Icc.inter (hdc.preimage hk)
  have hA1 : (1 : ℝ) ∈ A := ⟨right_mem_Icc.2 zero_le_one, by rw [mem_preimage, hk1]; exact hy'd⟩
  have hAb : BddBelow A := ⟨0, fun u hu => hu.1.1⟩
  obtain ⟨hu0, hud⟩ := hA.csInf_mem ⟨1, hA1⟩ hAb
  set u₀ := sInf A
  have hoff : ∀ u ∈ Ico (0 : ℝ) u₀, k u ∉ curveAt τ' s y := fun u hu hk' =>
    (csInf_le hAb ⟨⟨hu.1, hu.2.le.trans hu0.2⟩, hk'⟩).not_gt hu.2
  have hin : ∀ u ∈ Icc (0 : ℝ) u₀, k u ∈ region s (curveAt τ' s y) (q s) := by
    intro u hu
    rcases hu.2.lt_or_eq with hlt' | rfl
    · refine ⟨(curveAt_subset _ _ _ (hkc u)).2, fun hK => hzR.2 ?_⟩
      rw [connectedComponentIn_eq hK]
      refine (isPreconnected_Icc.image k hk.continuousOn (s := Icc 0 u)).subset_connectedComponentIn
        (mem_image_of_mem k (right_mem_Icc.2 hu.1)) ?_ ⟨0, left_mem_Icc.2 hu.1, hk0⟩
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨(curveAt_subset _ _ _ (hkc v)).2, hoff v ⟨hv.1, hv.2.trans_lt hlt'⟩⟩
    · exact curveAt_subset_region _ _ _ _ hud
  refine up (hkc u₀) hud (le_refl a') h1'.le
    (K := (fun u => radial s t (k u)) '' Icc 0 u₀)
    (isPreconnected_Icc.image _ ((continuous_radial s).comp
      (continuous_const.prodMk hk)).continuousOn) ?_ ?_ ⟨0, left_mem_Icc.2 hu0.1, by simp only [hk0]⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨mem_fill_of_mem_piece hs hx ((radial_mem_piece_iff hT h.data hs hx ht1
        (curveAt_subset _ _ _ (hkc u)).2).2 (Or.inl ⟨hkc u, htr ▸ hlt.le⟩)),
      mem_fill_of_mem_piece hs hy ((radial_mem_piece_iff hT h.data' hs hy ht1 (hin u hu).1).2
        (Or.inr ⟨hin u hu, htr⟩))⟩
  · exact ⟨u₀, right_mem_Icc.2 hu0.1, by simp only [htr, a']⟩

end IsCrossingPair

end EquivariantSphere
