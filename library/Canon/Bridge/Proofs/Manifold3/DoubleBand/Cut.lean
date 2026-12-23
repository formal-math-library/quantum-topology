/-
The two sides of a locally bicollared subset of a compact space.
-/
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface
import Mathlib.Topology.ExtendFrom

/-!
# A space cut along a locally bicollared subset

Finitely many bands over open pieces of a subset `S`, with weights, record on which side of `S` a
nearby point lies: each band gives its weight with the sign of the height in it.  The closure of
the graph of this record over the complement of `S` is the space cut along `S`: over a point
outside it has one point, over a point of `S` two points, exchanged by changing all signs, and
each band gives two half-open collars of them.

## Main definitions

* `Canon.BandAtlas`: finitely many bands over a subset, with subordinate functions;
* `Canon.BandAtlas.cut`: the space cut along the subset;
* `Canon.BandAtlas.halfBand`: the two halves of a band in the cut space.

## Main results

* `Canon.BandAtlas.exists_halfBand_eq`: the halves of a band cover the cut space over the band;
* `Canon.BandAtlas.eq_or_eq_neg`: over a point of the subset there are two opposite points.
-/

open Set Filter Topology

noncomputable section

namespace Canon

universe u

/-- Finitely many bands over open pieces of a subset, each with a weight carried by it and a part
of unity carried where the weight is positive. -/
structure BandAtlas {M : Type u} [TopologicalSpace M] (S : Set M) (ι : Type) [Fintype ι] where
  /-- The bands. -/
  band : ι → OpenPartialHomeomorph (S × ℝ) M
  /-- The pieces of the subset under the bands. -/
  dom : ι → Set S
  isOpen_dom : ∀ i, IsOpen (dom i)
  source_eq : ∀ i, (band i).source = dom i ×ˢ Ioo (-1 : ℝ) 1
  band_zero : ∀ i, ∀ u ∈ dom i, band i (u, 0) = u
  band_mem_iff : ∀ i, ∀ q ∈ (band i).source, band i q ∈ S ↔ q.2 = 0
  /-- The weights. -/
  weight : ι → C(M, ℝ)
  weight_nonneg : ∀ i x, 0 ≤ weight i x
  weight_le_one : ∀ i x, weight i x ≤ 1
  tsupport_weight : ∀ i, tsupport (weight i) ⊆ (band i).target
  /-- The parts of unity. -/
  part : ι → C(M, ℝ)
  part_nonneg : ∀ i x, 0 ≤ part i x
  tsupport_part : ∀ i, tsupport (part i) ⊆ {x | 0 < weight i x}
  sum_part : ∀ s ∈ S, ∑ i, part i s = 1

namespace BandAtlas

variable {M : Type u} [TopologicalSpace M] {S : Set M} {ι : Type} [Fintype ι] (B : BandAtlas S ι)

theorem exists_weight_pos {s : M} (hs : s ∈ S) : ∃ i, 0 < B.weight i s := by
  by_contra h
  have h0 : ∀ i, B.part i s = 0 := fun i => by
    by_contra hne
    exact h ⟨i, B.tsupport_part i (subset_tsupport _ hne)⟩
  simpa [h0] using B.sum_part s hs

theorem mem_target {i : ι} {x : M} (h : 0 < B.weight i x) : x ∈ (B.band i).target :=
  B.tsupport_weight i (subset_tsupport _ h.ne')

theorem mem_source {i : ι} {q : S × ℝ} :
    q ∈ (B.band i).source ↔ q.1 ∈ B.dom i ∧ q.2 ∈ Ioo (-1 : ℝ) 1 := by
  rw [B.source_eq i, mem_prod]

theorem mk_zero_mem_source {i : ι} {u : S} (hu : u ∈ B.dom i) : (u, 0) ∈ (B.band i).source :=
  B.mem_source.2 ⟨hu, by norm_num, by norm_num⟩

/-- A point of the subset under a band lies in the piece of that band, at height zero. -/
theorem symm_coe {i : ι} {u : S} (hu : (u : M) ∈ (B.band i).target) :
    u ∈ B.dom i ∧ (B.band i).symm u = (u, 0) := by
  have hs := (B.band i).map_target hu
  have ht : ((B.band i).symm u).2 = 0 :=
    (B.band_mem_iff i _ hs).1 (by rw [(B.band i).right_inv hu]; exact u.2)
  have he : (B.band i).symm u = (((B.band i).symm u).1, 0) := Prod.ext rfl ht
  have h1 := B.band_zero i _ (B.mem_source.1 hs).1
  rw [← he, (B.band i).right_inv hu] at h1
  have h2 : ((B.band i).symm u).1 = u := (Subtype.ext h1).symm
  exact ⟨h2 ▸ (B.mem_source.1 hs).1, Prod.ext h2 ht⟩

/-- The height in a band. -/
def height (i : ι) (x : M) : ℝ := ((B.band i).symm x).2

theorem height_band {i : ι} {q : S × ℝ} (hq : q ∈ (B.band i).source) :
    B.height i (B.band i q) = q.2 := by
  rw [height, (B.band i).left_inv hq]

theorem height_ne_zero {i : ι} {x : M} (hx : x ∈ (B.band i).target) (hxS : x ∉ S) :
    B.height i x ≠ 0 := fun h => hxS <| by
  rw [← (B.band i).right_inv hx]
  exact (B.band_mem_iff i _ ((B.band i).map_target hx)).2 h

/-- The weights, with the signs of the heights. -/
def record (x : M) : ι → ℝ := fun i => B.weight i x * (B.height i x / |B.height i x|)

theorem continuousAt_record {x : M} (hx : x ∉ S) :
    ContinuousAt B.record x := by
  refine continuousAt_pi.2 fun i => ?_
  by_cases hxt : x ∈ tsupport (B.weight i)
  · have hxT := B.tsupport_weight i hxt
    have hh : ContinuousAt (B.height i) x :=
      continuous_snd.continuousAt.comp ((B.band i).continuousAt_symm hxT)
    exact (B.weight i).continuous.continuousAt.mul
      (hh.div hh.abs (abs_ne_zero.2 (B.height_ne_zero hxT hx)))
  · refine continuousAt_const (y := (0 : ℝ)) |>.congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hxt] with y hy
    simp [record, hy]

/-- The space cut along the subset. -/
def cut : Set (M × (ι → ℝ)) := closure ((fun x => (x, B.record x)) '' Sᶜ)

theorem mk_record_mem_cut {x : M} (hx : x ∉ S) : (x, B.record x) ∈ B.cut :=
  subset_closure ⟨x, hx, rfl⟩

theorem isClosed_cut : IsClosed B.cut := isClosed_closure

theorem isCompact_cut [CompactSpace M] : IsCompact B.cut := by
  refine IsCompact.of_isClosed_subset
    (isCompact_univ.prod (isCompact_univ_pi fun _ : ι => isCompact_Icc (a := (-1 : ℝ)) (b := 1)))
    B.isClosed_cut (closure_minimal ?_ ?_)
  · rintro _ ⟨x, -, rfl⟩
    refine ⟨mem_univ _, fun i _ => abs_le.1 ?_⟩
    have h1 : |B.height i x / (|B.height i x|)| ≤ 1 := by
      rw [abs_div, abs_abs]
      exact div_self_le_one _
    simp only [record, abs_mul, abs_of_nonneg (B.weight_nonneg i x)]
    exact mul_le_one₀ (B.weight_le_one i x) (abs_nonneg _) h1
  · exact isClosed_univ.prod (isClosed_set_pi fun _ _ => isClosed_Icc)

theorem snd_eq_record [T2Space M] {p : M × (ι → ℝ)} (hp : p ∈ B.cut)
    (hx : p.1 ∉ S) : p.2 = B.record p.1 := by
  have : (𝓝[(fun x => (x, B.record x)) '' Sᶜ] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hp
  refine tendsto_nhds_unique (continuous_snd.continuousWithinAt
    (s := (fun x => (x, B.record x)) '' Sᶜ) (x := p)).tendsto ?_
  refine (((B.continuousAt_record hx).comp continuous_fst.continuousAt).continuousWithinAt
    (s := (fun x => (x, B.record x)) '' Sᶜ)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin]
  rintro _ ⟨y, -, rfl⟩
  rfl

theorem eq_mk_record [T2Space M] {p : M × (ι → ℝ)} (hp : p ∈ B.cut)
    (hx : p.1 ∉ S) : p = (p.1, B.record p.1) :=
  Prod.ext rfl (B.snd_eq_record hp hx)

/-- A nonzero coordinate in the cut space needs the band under it. -/
theorem mem_target_of_ne_zero {i : ι} {p : M × (ι → ℝ)} (hp : p ∈ B.cut) (h : p.2 i ≠ 0) :
    p.1 ∈ (B.band i).target := by
  have hc : IsClosed {p : M × (ι → ℝ) | p.2 i = 0 ∨ p.1 ∈ tsupport (B.weight i)} :=
    (isClosed_eq (by fun_prop) continuous_const).union
      ((isClosed_tsupport _).preimage continuous_fst)
  refine B.tsupport_weight i (((closure_minimal ?_ hc) hp).resolve_left h)
  rintro _ ⟨x, -, rfl⟩
  by_cases hw : B.weight i x = 0
  · exact Or.inl (by simp [record, hw])
  · exact Or.inr (subset_tsupport _ hw)

/-- Where two bands overlap their sides agree or are opposite. -/
theorem exists_sign {i j : ι} {u : S} (hi : u ∈ B.dom i) (hj : (u : M) ∈ (B.band j).target) :
    ∃ σ : ℝ, |σ| = 1 ∧ (i = j → σ = 1) ∧ ∀ᶠ q in 𝓝 (u, (0 : ℝ)),
      B.band i q ∈ (B.band j).target ∧ (q.2 ≠ 0 → 0 < σ * q.2 * B.height j (B.band i q)) := by
  set φ := (B.band i).trans (B.band j).symm
  have h0 : (u, (0 : ℝ)) ∈ φ.source := by
    refine ⟨B.mk_zero_mem_source hi, ?_⟩
    show B.band i (u, 0) ∈ (B.band j).target
    rw [B.band_zero i u hi]
    exact hj
  have hφ0 : φ (u, 0) = (u, 0) := by
    simp only [φ, OpenPartialHomeomorph.coe_trans, Function.comp_apply, B.band_zero i u hi]
    exact (B.symm_coe hj).2
  obtain ⟨V, T, hV, hT, huV, hT0, hVT⟩ := isOpen_prod_iff.1 φ.open_source u 0 h0
  obtain ⟨δ, hδ, hδT⟩ := Metric.isOpen_iff.1 hT 0 hT0
  set f : S × ℝ → ℝ := fun q => B.height j (B.band i q)
  have hf : ∀ q : S × ℝ, q ∈ φ.source → ContinuousAt f q := fun q hq =>
    continuous_snd.continuousAt.comp (φ.continuousAt hq)
  have hmem : ∀ v ∈ V, ∀ t : ℝ, |t| < δ → (v, t) ∈ φ.source := fun v hv t ht =>
    hVT ⟨hv, hδT (by simpa [Real.dist_eq] using ht)⟩
  have hne : ∀ v ∈ V, ∀ t : ℝ, |t| < δ → t ≠ 0 → f (v, t) ≠ 0 := fun v hv t ht ht0 h => by
    obtain ⟨h1, h2⟩ := hmem v hv t ht
    refine ht0 ((B.band_mem_iff i _ h1).1 ?_)
    by_contra hx
    exact B.height_ne_zero h2 hx h
  -- on each side the sign is that of one point near `u`
  have hside : ∀ a : ℝ, 0 < |a| → |a| < δ → ∀ᶠ v in 𝓝 u, ∀ t : ℝ, |t| < δ → 0 < a * t →
      0 < f (u, a) * f (v, t) := by
    intro a ha haδ
    have hc : ContinuousAt (fun v => f (u, a) * f (v, a)) u := continuousAt_const.mul
      ((hf _ (hmem u huV a haδ)).comp (f := fun v => (v, a)) (by fun_prop))
    have hpos : 0 < f (u, a) * f (u, a) := mul_self_pos.2 (hne u huV a haδ (abs_pos.1 ha))
    filter_upwards [hV.mem_nhds huV, hc.eventually (lt_mem_nhds hpos)] with v hv hva t ht hat
    by_contra hle
    have hcont : ContinuousOn (fun s => f (u, a) * f (v, s)) (uIcc a t) := fun s hs => by
      have hs' : |s| < δ := by
        rw [abs_lt] at ht haδ ⊢
        rw [mem_uIcc] at hs
        constructor <;> rcases hs with hs | hs <;> linarith [hs.1, hs.2]
      exact (continuousAt_const.mul ((hf _ (hmem v hv s hs')).comp (f := fun s => (v, s))
        (by fun_prop))).continuousWithinAt
    obtain ⟨s, hs, hs0⟩ := intermediate_value_uIcc hcont
      (show (0 : ℝ) ∈ uIcc (f (u, a) * f (v, a)) (f (u, a) * f (v, t)) from
        mem_uIcc.2 (Or.inr ⟨not_lt.1 hle, hva.le⟩))
    rw [mem_uIcc] at hs
    have hs' : |s| < δ ∧ s ≠ 0 := by
      rw [abs_lt] at ht haδ ⊢
      rcases lt_trichotomy a 0 with h | h | h
      · have : t < 0 := by nlinarith
        rcases hs with hs | hs <;> exact ⟨⟨by linarith, by linarith⟩, (by linarith : s < 0).ne⟩
      · simp [h] at ha
      · have : 0 < t := by nlinarith
        rcases hs with hs | hs <;> exact ⟨⟨by linarith, by linarith⟩, (by linarith : 0 < s).ne'⟩
    rcases mul_eq_zero.1 hs0 with h | h
    · exact hne u huV a haδ (abs_pos.1 ha) h
    · exact hne v hv s hs'.1 hs'.2 h
  have hh : 0 < δ / 2 ∧ |δ / 2| < δ ∧ |-(δ / 2)| < δ := by
    rw [abs_neg, abs_of_pos (half_pos hδ)]
    exact ⟨half_pos hδ, by linarith, by linarith⟩
  set p := f (u, δ / 2)
  set m := f (u, -(δ / 2))
  have hp := hne u huV (δ / 2) hh.2.1 hh.1.ne'
  have hm := hne u huV (-(δ / 2)) hh.2.2 (by linarith [hh.1])
  obtain ⟨V', hV'sub, hV', huV'⟩ := eventually_nhds_iff.1
    ((hside (δ / 2) (abs_pos.2 hh.1.ne') hh.2.1).and
      ((hside (-(δ / 2)) (abs_pos.2 (by linarith [hh.1])) hh.2.2).and (hV.eventually_mem huV)))
  have hN : IsOpen (V' ×ˢ Ioo (-δ) δ) := hV'.prod isOpen_Ioo
  have hN0 : (u, (0 : ℝ)) ∈ V' ×ˢ Ioo (-δ) δ := ⟨huV', by linarith, hδ⟩
  have hNs : ∀ q ∈ V' ×ˢ Ioo (-δ) δ, q ∈ φ.source := fun q hq =>
    hmem q.1 (hV'sub q.1 hq.1).2.2 q.2 (abs_lt.2 hq.2)
  -- both sides cannot lie above, since the overlap is an open map
  have hpm : p * m < 0 := by
    by_contra hle
    have hpm0 : 0 < p * m := lt_of_le_of_ne (not_lt.1 hle) (Ne.symm (mul_ne_zero hp hm))
    have himg := φ.isOpen_image_of_subset_source hN hNs
    have hu' : (u, (0 : ℝ)) ∈ φ '' (V' ×ˢ Ioo (-δ) δ) := ⟨_, hN0, hφ0⟩
    obtain ⟨η, hη, hηsub⟩ : ∃ η > 0, ∀ t : ℝ, |t| < η → (u, t) ∈ φ '' (V' ×ˢ Ioo (-δ) δ) := by
      obtain ⟨η, hη, h⟩ := Metric.isOpen_iff.1
        (himg.preimage (Continuous.prodMk_right u)) 0 hu'
      exact ⟨η, hη, fun t ht => h (by simpa [Real.dist_eq] using ht)⟩
    obtain ⟨t, ht, htp⟩ : ∃ t : ℝ, |t| < η ∧ p * t < 0 := by
      rcases hp.lt_or_gt with h | h
      · exact ⟨η / 2, by rw [abs_of_pos (half_pos hη)]; linarith, by nlinarith⟩
      · exact ⟨-(η / 2), by rw [abs_neg, abs_of_pos (half_pos hη)]; linarith, by nlinarith⟩
    obtain ⟨⟨v, s⟩, hvs, he⟩ := hηsub t ht
    have hfs : f (v, s) = t := congrArg Prod.snd he
    have hs : |s| < δ := abs_lt.2 hvs.2
    rcases lt_trichotomy s 0 with h | h | h
    · have := (hV'sub v hvs.1).2.1 s hs (by nlinarith [hh.1])
      rw [hfs] at this
      nlinarith [mul_neg_of_neg_of_pos htp this, mul_nonneg hpm0.le (mul_self_nonneg t)]
    · subst h
      have h1 : f (v, 0) = 0 := by
        obtain ⟨h1, h2⟩ := hNs _ hvs
        by_contra hne0
        have hvS : (B.band i) (v, 0) ∈ S := (B.band_mem_iff i _ h1).2 rfl
        exact hne0 (congrArg Prod.snd (B.symm_coe (u := ⟨_, hvS⟩) h2).2)
      rw [hfs] at h1
      simp [h1] at htp
    · have := (hV'sub v hvs.1).1 s hs (by nlinarith [hh.1])
      rw [hfs] at this
      nlinarith
  refine ⟨p / |p|, by rw [abs_div, abs_abs, div_self (abs_ne_zero.2 hp)], fun hij => ?_, ?_⟩
  · subst hij
    have : p = δ / 2 := B.height_band (hNs _ ⟨huV', by linarith, by linarith⟩).1
    rw [this, abs_of_pos hh.1, div_self hh.1.ne']
  filter_upwards [hN.mem_nhds hN0] with q hq
  refine ⟨(hNs q hq).2, fun hq0 => ?_⟩
  have hq' : |q.2| < δ := abs_lt.2 hq.2
  have hsum := hV'sub q.1 hq.1
  have hab : 0 < |p| := abs_pos.2 hp
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
  refine div_pos ?_ hab
  rcases hq0.lt_or_gt with h | h
  · have := hsum.2.1 q.2 hq' (by nlinarith [hh.1])
    show 0 < p * q.2 * f q
    nlinarith [mul_pos (mul_pos_of_neg_of_neg hpm h) this, mul_self_nonneg m]
  · have := hsum.1 q.2 hq' (mul_pos hh.1 h)
    show 0 < p * q.2 * f q
    nlinarith [show (q.1, q.2) = q from rfl]

/-- A band in coordinates that grow into the side `ε`. -/
def side (i : ι) (ε : ℝ) (q : S × ℝ) : M := B.band i (q.1, ε * q.2)

/-- The half `ε` of a band in the cut space. -/
def halfBand (i : ι) (ε : ℝ) (q : S × ℝ) : M × (ι → ℝ) :=
  (B.side i ε q, extendFrom (B.dom i ×ˢ Ioo (0 : ℝ) 1) (fun q => B.record (B.side i ε q)) q)

variable {B} {i : ι} {ε : ℝ}

theorem side_source (hε : |ε| = 1) {q : S × ℝ} (hq : q ∈ B.dom i ×ˢ Ico (0 : ℝ) 1) :
    (q.1, ε * q.2) ∈ (B.band i).source := by
  refine B.mem_source.2 ⟨hq.1, abs_lt.1 ?_⟩
  rw [abs_mul, hε, one_mul, abs_of_nonneg hq.2.1]
  exact hq.2.2

theorem continuousAt_side (hε : |ε| = 1) {q : S × ℝ} (hq : q ∈ B.dom i ×ˢ Ico (0 : ℝ) 1) :
    ContinuousAt (B.side i ε) q :=
  ((B.band i).continuousAt (side_source hε hq)).comp
    (f := fun q : S × ℝ => (q.1, ε * q.2)) (by fun_prop)

theorem side_zero {u : S} (hu : u ∈ B.dom i) : B.side i ε (u, 0) = u := by
  simp [side, B.band_zero i u hu]

theorem side_notMem (hε : |ε| = 1) {q : S × ℝ} (hq : q ∈ B.dom i ×ˢ Ioo (0 : ℝ) 1) :
    B.side i ε q ∉ S := fun h => by
  have := (B.band_mem_iff i _ (side_source hε ⟨hq.1, hq.2.1.le, hq.2.2⟩)).1 h
  rcases mul_eq_zero.1 this with h' | h'
  · simp [h'] at hε
  · exact hq.2.1.ne' h'

theorem subset_closure_Ioo : B.dom i ×ˢ Ico (0 : ℝ) 1 ⊆ closure (B.dom i ×ˢ Ioo (0 : ℝ) 1) := by
  rw [closure_prod_eq, closure_Ioo zero_ne_one]
  exact prod_mono subset_closure Ico_subset_Icc_self

/-- The coordinate `j` of the record near a point of the subset in a half band. -/
theorem tendsto_record (hε : |ε| = 1) {u : S} (hu : u ∈ B.dom i) (j : ι) {σ : ℝ} (hσ : |σ| = 1)
    (h : (u : M) ∈ (B.band j).target → ∀ᶠ q in 𝓝 (u, (0 : ℝ)),
      B.band i q ∈ (B.band j).target ∧ (q.2 ≠ 0 → 0 < σ * q.2 * B.height j (B.band i q))) :
    Tendsto (fun q => B.record (B.side i ε q) j) (𝓝[B.dom i ×ˢ Ioo (0 : ℝ) 1] (u, 0))
      (𝓝 (σ * ε * B.weight j u)) := by
  have hc : ContinuousAt (fun q => B.weight j (B.side i ε q)) (u, (0 : ℝ)) :=
    (B.weight j).continuous.continuousAt.comp
      (continuousAt_side hε ⟨hu, left_mem_Ico.2 one_pos⟩)
  by_cases hj : (u : M) ∈ tsupport (B.weight j)
  · have ht : Tendsto (fun q => σ * ε * B.weight j (B.side i ε q))
        (𝓝[B.dom i ×ˢ Ioo (0 : ℝ) 1] (u, 0)) (𝓝 (σ * ε * B.weight j u)) := by
      have hc' : ContinuousAt (fun q => σ * ε * B.weight j (B.side i ε q)) (u, (0 : ℝ)) :=
        continuousAt_const.mul hc
      simpa [side_zero hu] using (hc'.continuousWithinAt (s := B.dom i ×ˢ Ioo (0 : ℝ) 1)).tendsto
    have hmap : Tendsto (fun q : S × ℝ => (q.1, ε * q.2)) (𝓝 (u, 0)) (𝓝 (u, 0)) :=
      (by fun_prop : Continuous fun q : S × ℝ => (q.1, ε * q.2)).tendsto' _ _ (by simp)
    refine ht.congr' ?_
    filter_upwards [nhdsWithin_le_nhds (hmap.eventually (h (B.tsupport_weight j hj))),
      self_mem_nhdsWithin] with q hq hqP
    have hpos := hq.2 (mul_ne_zero (fun h' => by simp [h'] at hε) hqP.2.1.ne')
    simp only [record, side]
    set H := B.height j (B.band i (q.1, ε * q.2))
    have hH : σ * ε * H > 0 := by nlinarith [hqP.2.1]
    have hH' : H / |H| = σ * ε := by
      rw [div_eq_iff (abs_ne_zero.2 (fun h' => by simp [h'] at hH))]
      have h1 : |σ * ε * H| = σ * ε * H := abs_of_pos hH
      rw [abs_mul, abs_mul, hσ, hε, one_mul, one_mul] at h1
      rcases eq_or_eq_neg_of_abs_eq hσ with rfl | rfl <;>
        rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl <;> nlinarith
    rw [hH']
    ring
  · have h0 : B.weight j u = 0 := image_eq_zero_of_notMem_tsupport hj
    rw [h0, mul_zero]
    refine tendsto_const_nhds.congr' ?_
    have := (continuousAt_side hε ⟨hu, left_mem_Ico.2 (zero_lt_one' ℝ)⟩).eventually
      ((isClosed_tsupport (B.weight j)).isOpen_compl.eventually_mem
        (by rw [side_zero hu]; exact hj))
    filter_upwards [nhdsWithin_le_nhds this] with q hq
    simp [record, image_eq_zero_of_notMem_tsupport hq]

theorem exists_tendsto_record [T2Space M] (hε : |ε| = 1) {q : S × ℝ}
    (hq : q ∈ B.dom i ×ˢ Ico (0 : ℝ) 1) :
    ∃ g, Tendsto (fun q => B.record (B.side i ε q)) (𝓝[B.dom i ×ˢ Ioo (0 : ℝ) 1] q) (𝓝 g) := by
  obtain ⟨u, t⟩ := q
  rcases hq.2.1.lt_or_eq with ht | ht
  · exact ⟨_, ((B.continuousAt_record (side_notMem hε ⟨hq.1, ht, hq.2.2⟩)).comp
      (continuousAt_side hε hq)).continuousWithinAt.tendsto⟩
  obtain rfl : 0 = t := ht
  have : ∀ j, ∃ a, Tendsto (fun q => B.record (B.side i ε q) j)
      (𝓝[B.dom i ×ˢ Ioo (0 : ℝ) 1] (u, 0)) (𝓝 a) := fun j => by
    by_cases hj : (u : M) ∈ (B.band j).target
    · obtain ⟨σ, hσ, -, h⟩ := B.exists_sign hq.1 hj
      exact ⟨_, tendsto_record hε hq.1 j hσ fun _ => h⟩
    · exact ⟨_, tendsto_record hε hq.1 j (σ := 1) (by simp) fun h => absurd h hj⟩
  choose a ha using this
  exact ⟨a, tendsto_pi_nhds.2 ha⟩

theorem continuousOn_halfBand [T2Space M] (hε : |ε| = 1) :
    ContinuousOn (B.halfBand i ε) (B.dom i ×ˢ Ico (0 : ℝ) 1) :=
  ContinuousOn.prodMk (fun _ hq => (continuousAt_side hε hq).continuousWithinAt)
    (continuousOn_extendFrom subset_closure_Ioo fun _ hq => exists_tendsto_record hε hq)

theorem halfBand_of_pos [T2Space M] (hε : |ε| = 1) {q : S × ℝ}
    (hq : q ∈ B.dom i ×ˢ Ioo (0 : ℝ) 1) :
    B.halfBand i ε q = (B.side i ε q, B.record (B.side i ε q)) :=
  Prod.ext rfl (extendFrom_extends (fun _ hq' =>
    ((B.continuousAt_record (side_notMem hε hq')).comp
      (continuousAt_side hε ⟨hq'.1, hq'.2.1.le, hq'.2.2⟩)).continuousWithinAt) q hq)

theorem halfBand_mem_cut [T2Space M] (hε : |ε| = 1) {q : S × ℝ}
    (hq : q ∈ B.dom i ×ˢ Ico (0 : ℝ) 1) : B.halfBand i ε q ∈ B.cut := by
  have := ((continuousOn_halfBand hε q hq).mono
    (prod_mono Subset.rfl Ioo_subset_Ico_self)).mem_closure_image (subset_closure_Ioo hq)
  refine closure_mono ?_ this
  rintro _ ⟨_, hq', rfl⟩
  rw [halfBand_of_pos hε hq']
  exact ⟨_, side_notMem hε hq', rfl⟩

theorem halfBand_zero_apply [T2Space M] {u : S} (hε : |ε| = 1) (hu : u ∈ B.dom i) (j : ι)
    {σ : ℝ} (hσ : |σ| = 1) (h : (u : M) ∈ (B.band j).target → ∀ᶠ q in 𝓝 (u, (0 : ℝ)),
      B.band i q ∈ (B.band j).target ∧ (q.2 ≠ 0 → 0 < σ * q.2 * B.height j (B.band i q)))
    : (B.halfBand i ε (u, 0)).2 j = σ * ε * B.weight j u := by
  have hq : (u, (0 : ℝ)) ∈ B.dom i ×ˢ Ico (0 : ℝ) 1 := ⟨hu, left_mem_Ico.2 one_pos⟩
  have : (𝓝[B.dom i ×ˢ Ioo (0 : ℝ) 1] (u, (0 : ℝ))).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (subset_closure_Ioo hq)
  exact tendsto_nhds_unique
    (tendsto_pi_nhds.1 (tendsto_extendFrom (exists_tendsto_record hε hq)) j)
    (tendsto_record hε hu j hσ h)

/-- The two halves of a band are opposite over the subset. -/
theorem halfBand_neg_zero [T2Space M] (hε : |ε| = 1) {u : S}
    (hu : u ∈ B.dom i) : B.halfBand i (-ε) (u, 0) = ((u : M), -(B.halfBand i ε (u, 0)).2) := by
  refine Prod.ext (side_zero hu) (funext fun j => ?_)
  have hε' : |-ε| = 1 := by simpa using hε
  by_cases hj : (u : M) ∈ (B.band j).target
  · obtain ⟨σ, hσ, -, h⟩ := B.exists_sign hu hj
    show _ = -(B.halfBand i ε (u, 0)).2 j
    rw [halfBand_zero_apply hε' hu j hσ (fun _ => h),
      halfBand_zero_apply hε hu j hσ (fun _ => h)]
    ring
  · show _ = -(B.halfBand i ε (u, 0)).2 j
    rw [halfBand_zero_apply hε' hu j (σ := 1) (by simp) (fun h => absurd h hj),
      halfBand_zero_apply hε hu j (σ := 1) (by simp) (fun h => absurd h hj)]
    ring

/-- The own coordinate of a half band. -/
theorem halfBand_apply_self [T2Space M] (hε : |ε| = 1) {q : S × ℝ}
    (hq : q ∈ B.dom i ×ˢ Ico (0 : ℝ) 1) :
    (B.halfBand i ε q).2 i = ε * B.weight i (B.side i ε q) := by
  obtain ⟨u, t⟩ := q
  rcases hq.2.1.lt_or_eq with ht | ht
  · rw [halfBand_of_pos hε ⟨hq.1, ht, hq.2.2⟩]
    simp only [record, side]
    rw [B.height_band (side_source hε hq), abs_mul, hε, one_mul, abs_of_pos ht, mul_div_assoc,
      div_self ht.ne']
    ring
  · obtain rfl : 0 = t := ht
    have hi : (u : M) ∈ (B.band i).target := by
      rw [← B.band_zero i u hq.1]
      exact (B.band i).map_source (B.mk_zero_mem_source hq.1)
    obtain ⟨σ, hσ, h1, h⟩ := B.exists_sign hq.1 hi
    rw [halfBand_zero_apply hε hq.1 i hσ (fun _ => h), h1 rfl, one_mul, side_zero hq.1]

theorem exists_halfBand_eq [T2Space M] {p : M × (ι → ℝ)} (hp : p ∈ B.cut)
    (hi : p.1 ∈ (B.band i).target) :
    ∃ ε : ℝ, |ε| = 1 ∧
      ∃ q ∈ B.dom i ×ˢ Ico (0 : ℝ) 1, B.halfBand i ε q = p := by
  set G : ℝ → Set (M × (ι → ℝ)) := fun ε => B.halfBand i ε '' (B.dom i ×ˢ Ioo (0 : ℝ) 1)
  set q : ℝ → M × (ι → ℝ) → S × ℝ :=
    fun ε p => (((B.band i).symm p.1).1, ε * ((B.band i).symm p.1).2)
  have hsub : (fun x => (x, B.record x)) '' Sᶜ ∩ Prod.fst ⁻¹' (B.band i).target ⊆ G 1 ∪ G (-1) := by
    rintro _ ⟨⟨x, hx, rfl⟩, hxT : x ∈ (B.band i).target⟩
    have hs := B.mem_source.1 ((B.band i).map_target hxT)
    have key : ∀ ε : ℝ, |ε| = 1 → 0 < ε * B.height i x → (x, B.record x) ∈ G ε :=
        fun ε hε hpos => by
      have hmem : q ε (x, B.record x) ∈ B.dom i ×ˢ Ioo (0 : ℝ) 1 :=
        ⟨hs.1, hpos, (le_abs_self _).trans_lt
          (by rw [abs_mul, hε, one_mul]; exact abs_lt.2 hs.2)⟩
      refine ⟨_, hmem, ?_⟩
      have hεε : ε * (ε * ((B.band i).symm x).2) = ((B.band i).symm x).2 := by
        rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl <;> ring
      rw [halfBand_of_pos hε hmem]
      simp [side, q, hεε, (B.band i).right_inv hxT]
    rcases (B.height_ne_zero hxT hx).lt_or_gt with h | h
    · exact Or.inr (key (-1) (by simp) (by linarith))
    · exact Or.inl (key 1 (by simp) (by linarith))
  by_cases hpS : p.1 ∈ S
  · have hcl : p ∈ closure (G 1 ∪ G (-1)) := closure_mono hsub
      (((B.band i).open_target.preimage continuous_fst).closure_inter ⟨hp, hi⟩)
    rw [closure_union] at hcl
    have key : ∀ ε : ℝ, |ε| = 1 → p ∈ closure (G ε) →
        ∃ q ∈ B.dom i ×ˢ Ico (0 : ℝ) 1, B.halfBand i ε q = p := by
      intro ε hε hcl
      obtain ⟨hu, hsymm⟩ := B.symm_coe (u := ⟨p.1, hpS⟩) hi
      have hq0 : q ε p = (⟨p.1, hpS⟩, 0) := by simp [q, hsymm]
      have hq0mem : q ε p ∈ B.dom i ×ˢ Ico (0 : ℝ) 1 := by
        rw [hq0]; exact ⟨hu, left_mem_Ico.2 one_pos⟩
      refine ⟨q ε p, hq0mem, ?_⟩
      have : (𝓝[G ε] p).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hcl
      have hGq : ∀ p' ∈ G ε, q ε p' ∈ B.dom i ×ˢ Ico (0 : ℝ) 1 ∧ B.halfBand i ε (q ε p') = p' := by
        rintro _ ⟨a, ha, rfl⟩
        have ha' : a ∈ B.dom i ×ˢ Ico (0 : ℝ) 1 := ⟨ha.1, ha.2.1.le, ha.2.2⟩
        have : q ε (B.halfBand i ε a) = a := by
          simp only [q, halfBand, side, (B.band i).left_inv (side_source hε ha')]
          rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl <;> simp
        rw [this]
        exact ⟨ha', rfl⟩
      have hqc : ContinuousAt (q ε) p := by
        have := ((B.band i).continuousAt_symm hi).comp continuous_fst.continuousAt
        exact (continuous_fst.continuousAt.comp this).prodMk
          (continuousAt_const.mul (continuous_snd.continuousAt.comp this))
      have hlim : Tendsto (fun p' => B.halfBand i ε (q ε p')) (𝓝[G ε] p)
          (𝓝 (B.halfBand i ε (q ε p))) :=
        (continuousOn_halfBand hε _ hq0mem).tendsto.comp
          (tendsto_nhdsWithin_iff.2 ⟨hqc.tendsto.mono_left nhdsWithin_le_nhds,
            eventually_nhdsWithin_of_forall fun p' hp' => (hGq p' hp').1⟩)
      exact tendsto_nhds_unique hlim ((tendsto_id.mono_left nhdsWithin_le_nhds).congr'
        (eventually_nhdsWithin_of_forall fun p' hp' => (hGq p' hp').2.symm))
    rcases hcl with h | h
    · exact ⟨1, by simp, key 1 (by simp) h⟩
    · exact ⟨-1, by simp, key (-1) (by simp) h⟩
  · have hx : p ∈ (fun x => (x, B.record x)) '' Sᶜ := ⟨p.1, hpS, (B.eq_mk_record hp hpS).symm⟩
    rcases hsub ⟨hx, hi⟩ with ⟨a, ha, he⟩ | ⟨a, ha, he⟩
    · exact ⟨1, by simp, a, ⟨ha.1, ha.2.1.le, ha.2.2⟩, he⟩
    · exact ⟨-1, by simp, a, ⟨ha.1, ha.2.1.le, ha.2.2⟩, he⟩

variable (B)

/-- The points of the cut space over the subset. -/
def sides : Set (M × (ι → ℝ)) := B.cut ∩ Prod.fst ⁻¹' S

theorem isCompact_sides [CompactSpace M] (hS : IsClosed S) : IsCompact B.sides :=
  B.isCompact_cut.inter_right (hS.preimage continuous_fst)

variable {B}

theorem exists_halfBand_zero [T2Space M] {e : M × (ι → ℝ)} (he : e ∈ B.sides)
    (hi : e.1 ∈ (B.band i).target) :
    ∃ ε : ℝ, |ε| = 1 ∧ B.halfBand i ε (⟨e.1, he.2⟩, 0) = e := by
  obtain ⟨ε, hε, ⟨u, t⟩, hq, rfl⟩ := exists_halfBand_eq he.1 hi
  refine ⟨ε, hε, ?_⟩
  rcases hq.2.1.lt_or_eq with ht | ht
  · exact absurd he.2 (side_notMem hε ⟨hq.1, ht, hq.2.2⟩)
  · obtain rfl : 0 = t := ht
    have : (⟨(B.halfBand i ε (u, 0)).1, he.2⟩ : S) = u := Subtype.ext (side_zero hq.1)
    rw [this]

theorem neg_mem_sides [T2Space M] {e : M × (ι → ℝ)} (he : e ∈ B.sides) :
    (e.1, -e.2) ∈ B.sides := by
  obtain ⟨j, hj⟩ := B.exists_weight_pos he.2
  obtain ⟨ε, hε, heq⟩ := exists_halfBand_zero he (B.mem_target hj)
  obtain ⟨hu, -⟩ := B.symm_coe (u := ⟨e.1, he.2⟩) (B.mem_target hj)
  have h := halfBand_neg_zero hε hu
  have hn : |-ε| = 1 := by simpa using hε
  rw [heq] at h
  exact ⟨h ▸ halfBand_mem_cut hn ⟨hu, left_mem_Ico.2 one_pos⟩, he.2⟩

theorem snd_ne_zero [T2Space M] {e : M × (ι → ℝ)} (he : e ∈ B.sides) :
    e.2 ≠ 0 := fun h => by
  obtain ⟨j, hj⟩ := B.exists_weight_pos he.2
  obtain ⟨ε, hε, heq⟩ := exists_halfBand_zero he (B.mem_target hj)
  obtain ⟨hu, -⟩ := B.symm_coe (u := ⟨e.1, he.2⟩) (B.mem_target hj)
  have := halfBand_apply_self hε (q := (⟨e.1, he.2⟩, 0)) ⟨hu, left_mem_Ico.2 one_pos⟩
  rw [heq, side_zero hu, h, Pi.zero_apply] at this
  rcases mul_eq_zero.1 this.symm with h' | h'
  · simp [h'] at hε
  · exact hj.ne' h'

theorem eq_or_eq_neg [T2Space M] {e e' : M × (ι → ℝ)} (he : e ∈ B.sides)
    (he' : e' ∈ B.sides) (h : e'.1 = e.1) : e' = e ∨ e' = (e.1, -e.2) := by
  obtain ⟨j, hj⟩ := B.exists_weight_pos he.2
  obtain ⟨ε, hε, heq⟩ := exists_halfBand_zero he (B.mem_target hj)
  obtain ⟨ε', hε', heq'⟩ := exists_halfBand_zero he' (h ▸ B.mem_target hj)
  obtain ⟨hu, -⟩ := B.symm_coe (u := ⟨e.1, he.2⟩) (B.mem_target hj)
  rw [show (⟨e'.1, he'.2⟩ : S) = ⟨e.1, he.2⟩ from Subtype.ext h] at heq'
  rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl <;>
    rcases eq_or_eq_neg_of_abs_eq hε' with rfl | rfl
  · exact Or.inl (heq'.symm.trans heq)
  · exact Or.inr (heq'.symm.trans ((halfBand_neg_zero hε hu).trans (by rw [heq])))
  · refine Or.inr (heq'.symm.trans ?_)
    rw [← neg_neg (1 : ℝ), halfBand_neg_zero hε hu, heq]
  · exact Or.inl (heq'.symm.trans heq)

end BandAtlas

end Canon
