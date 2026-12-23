/-
A band made thin and vertical over an interval of its curves.
-/
import Canon.Bridge.Proofs.Sutured.GoodSurface.Decomposition.Picture
import Canon.Bridge.Proofs.Sutured.GoodSurface.Decomposition.PlaneMoves

/-!
# Straightening a band

Over an interval of its curves the band, continued past its ends by the collar of the frontier of
annuli and band, is squeezed into a thin neighbourhood of the interval, where uniqueness of germs
makes it vertical in given coordinates.  Nothing on the annuli moves.

## Main results

* `Sutured.GoodSurface.Picture.exists_straighten`
-/

open Set Function Topology Filter

noncomputable section

namespace Sutured.GoodSurface

/-- A compactly supported homeomorphism of the plane that fixes the axis keeps its two sides. -/
theorem mem_side_iff_of_fixes_axis {r : ℝ × ℝ ≃ₜ ℝ × ℝ} {C : Set (ℝ × ℝ)} (hC : IsCompact C)
    (hout : ∀ x ∉ C, r x = x) (hax : ∀ u, r (u, 0) = (u, 0)) (x : ℝ × ℝ) :
    (0 ≤ (r x).2 ↔ 0 ≤ x.2) ∧ ((r x).2 ≤ 0 ↔ x.2 ≤ 0) := by
  obtain ⟨ρ, hρ⟩ := hC.isBounded.subset_closedBall 0
  have hfar : ∀ y : ℝ, ρ < |y| → r (0, y) = (0, y) := fun y hy => hout _ fun h => by
    have := mem_closedBall_zero_iff.1 (hρ h)
    rw [Prod.norm_def, norm_zero, Real.norm_eq_abs] at this
    linarith [le_max_right (0 : ℝ) |y|]
  have hne : ∀ y : ℝ × ℝ, y.2 ≠ 0 → (r y).2 ≠ 0 := fun y hy h => by
    have e : r ((r y).1, 0) = r y := by rw [hax]; exact Prod.ext rfl h.symm
    exact hy (congrArg Prod.snd (r.injective e)).symm
  have key : ∀ s : Set ℝ, IsPreconnected s → (0 : ℝ) ∉ s → ∀ y₀ ∈ s, ρ < |y₀| →
      ∀ y : ℝ × ℝ, y.2 ∈ s → (0 < (r y).2 ↔ 0 < y₀) := by
    intro s hs h0 y₀ hy₀ hbig y hy
    have hpre : IsPreconnected ((fun z => (r z).2) '' (univ ×ˢ s)) :=
      (isPreconnected_univ.prod hs).image _ (continuous_snd.comp r.continuous).continuousOn
    have h0' : (0 : ℝ) ∉ (fun z => (r z).2) '' (univ ×ˢ s) := by
      rintro ⟨z, hz, e⟩
      exact hne z (fun h => h0 (h ▸ hz.2)) e
    have hy₀' : y₀ ∈ (fun z => (r z).2) '' (univ ×ˢ s) :=
      ⟨(0, y₀), ⟨mem_univ _, hy₀⟩, by simp [hfar y₀ hbig]⟩
    have hy' : (r y).2 ∈ (fun z => (r z).2) '' (univ ×ˢ s) := ⟨y, ⟨mem_univ _, hy⟩, rfl⟩
    constructor <;> intro h <;> by_contra h'
    · exact h0' (hpre.Icc_subset hy₀' hy' ⟨not_lt.1 h', h.le⟩)
    · exact h0' (hpre.Icc_subset hy' hy₀' ⟨not_lt.1 h', h.le⟩)
  have hρ' : ρ < |(|ρ| + 1)| := by
    rw [abs_of_pos (by positivity : (0 : ℝ) < |ρ| + 1)]
    linarith [le_abs_self ρ]
  rcases lt_trichotomy x.2 0 with h | h | h
  · have hn := (key (Iio 0) isPreconnected_Iio self_notMem_Iio (-(|ρ| + 1))
      (by show -(|ρ| + 1) < 0; linarith [abs_nonneg ρ]) (by rwa [abs_neg]) x h).not.2
      (by linarith [abs_nonneg ρ])
    have := lt_of_le_of_ne (not_lt.1 hn) (hne x h.ne)
    exact ⟨iff_of_false this.not_ge h.not_ge, iff_of_true this.le h.le⟩
  · rw [show x = (x.1, 0) from Prod.ext rfl h, hax]
    simp
  · have := (key (Ioi 0) isPreconnected_Ioi self_notMem_Ioi (|ρ| + 1)
      (by show 0 < |ρ| + 1; positivity) hρ' x h).2 (by positivity)
    exact ⟨iff_of_true this.le h.le, iff_of_false this.not_ge h.not_ge⟩

namespace Picture

variable {X E : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace E]
  (p : Picture X E)

theorem isClosed_band_image {F : Set X} (hF : IsClosed F) :
    IsClosed (p.band '' {a | (a.1 : X) ∈ F}) := by
  have : CompactSpace ↥(p.part 1 ∩ p.part (-1)) :=
    isCompact_iff_compactSpace.1 p.isClosed_curves.isCompact
  exact ((hF.preimage (continuous_subtype_val.comp continuous_fst)).isCompact.image
    p.isEmbedding_band.continuous).isClosed

omit [CompactSpace X] in
/-- A motion in coordinates that keeps the two sides of the curves on the axis keeps the
picture. -/
theorem exists_keeps_axisChart {D : ℝ × ℝ → X} (hD : IsOpenEmbedding D)
    (r : ℝ × ℝ ≃ₜ ℝ × ℝ) {C : Set (ℝ × ℝ)} (hC : IsCompact C) (hout : ∀ x ∉ C, r x = x)
    (hax : ∀ u, r (u, 0) = (u, 0)) {S : Set (ℝ × ℝ)} (hCS : C ⊆ S)
    (hDA : ∀ q ∈ S, D q ∉ p.annuli) (hDc : ∀ q ∈ S, D q ∈ p.curves ↔ q.2 = 0)
    (hSc : ∀ q ∈ S, ∀ q' ∈ S, 0 < q.2 → 0 < q'.2 → JoinedIn (S ∩ {v | 0 < v.2}) q q')
    (hSc' : ∀ q ∈ S, ∀ q' ∈ S, q.2 < 0 → q'.2 < 0 → JoinedIn (S ∩ {v | v.2 < 0}) q q') :
    ∃ ψ : X ≃ₜ X, p.Keeps ψ ∧ (∀ x, ψ (D x) = D (r x)) ∧ ∀ y ∉ D '' C, ψ y = y := by
  have hmem : ∀ x, r x ∈ C ↔ x ∈ C := fun x => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hx
      exact hx (by rwa [hout x hx] at h)
    · by_contra hx
      exact hx (by rwa [r.injective (hout (r x) hx)])
  -- one part on each side
  have hside : ∀ (σ : ℤˣ), ∀ q ∈ S, ∀ q' ∈ S, (0 < q.2 ∧ 0 < q'.2 ∨ q.2 < 0 ∧ q'.2 < 0) →
      (D q ∈ p.part σ ↔ D q' ∈ p.part σ) := by
    intro σ q hq q' hq' hqq
    obtain ⟨T, hTS, hT0, hqq'⟩ : ∃ T, T ⊆ S ∧ (∀ v ∈ T, v.2 ≠ 0) ∧ JoinedIn T q q' := by
      rcases hqq with ⟨a, b⟩ | ⟨a, b⟩
      exacts [⟨_, inter_subset_left, fun v hv => ne_of_gt hv.2, hSc q hq q' hq' a b⟩,
        ⟨_, inter_subset_left, fun v hv => ne_of_lt hv.2, hSc' q hq q' hq' a b⟩]
    obtain ⟨γ, hγ⟩ := hqq'
    have hγ' : ∀ t, D (γ t) ∈ p.part σ ↔ D (γ t) ∉ p.part (-σ) := fun t => by
      have hc : D (γ t) ∉ p.curves := fun h => hT0 _ (hγ t) ((hDc _ (hTS (hγ t))).1 h)
      refine ⟨fun h h' => hc (p.mem_curves h h'), fun h => ?_⟩
      obtain ⟨τ, hτ⟩ := (p.cover (D (γ t))).resolve_left (hDA _ (hTS (hγ t)))
      by_cases hτσ : τ = σ
      · exact hτσ ▸ hτ
      · exact absurd (Int.units_ne_iff_eq_neg.1 hτσ ▸ hτ) h
    have hclopen : IsClopen {t | D (γ t) ∈ p.part σ} := by
      refine ⟨(p.isClosed_part σ).preimage (hD.continuous.comp γ.continuous), ?_⟩
      rw [show {t | D (γ t) ∈ p.part σ} = {t | D (γ t) ∉ p.part (-σ)} from ext hγ']
      exact (p.isClosed_part (-σ)).isOpen_compl.preimage (hD.continuous.comp γ.continuous)
    rcases isClopen_iff.1 hclopen with h | h
    · have a : (0 : unitInterval) ∉ {t | D (γ t) ∈ p.part σ} := by simp [h]
      have b : (1 : unitInterval) ∉ {t | D (γ t) ∈ p.part σ} := by simp [h]
      simp only [Set.mem_ofPred_eq, γ.source, γ.target] at a b
      exact iff_of_false a b
    · have a : (0 : unitInterval) ∈ {t | D (γ t) ∈ p.part σ} := by simp [h]
      have b : (1 : unitInterval) ∈ {t | D (γ t) ∈ p.part σ} := by simp [h]
      simp only [Set.mem_ofPred_eq, γ.source, γ.target] at a b
      exact iff_of_true a b
  refine p.exists_keeps_chart hD r hC hout (fun x => ?_) (fun σ x => ?_) fun x hx => ?_
  · by_cases hx : x ∈ C
    · exact iff_of_false (hDA _ (hCS ((hmem x).2 hx))) (hDA _ (hCS hx))
    · rw [hout x hx]
  · by_cases hx : x ∈ C
    · have hrx := hCS ((hmem x).2 hx)
      obtain ⟨h₁, h₂⟩ := mem_side_iff_of_fixes_axis hC hout hax x
      rcases lt_trichotomy x.2 0 with h | h | h
      · exact hside σ _ hrx _ (hCS hx) (Or.inr ⟨lt_of_not_ge fun h' => (h₁.1 h').not_gt h, h⟩)
      · rw [show x = (x.1, 0) from Prod.ext rfl h, hax]
      · exact hside σ _ hrx _ (hCS hx) (Or.inl ⟨lt_of_not_ge fun h' => (h₂.1 h').not_gt h, h⟩)
    · rw [hout x hx]
  · by_cases hx' : x ∈ C
    · rw [show x = (x.1, 0) from Prod.ext rfl ((hDc x (hCS hx')).1 hx), hax]
    · exact hout x hx'

variable {ℓ : ℝ × ℝ → X} (hℓ : IsOpenEmbedding ℓ) {η : ℝ} (hη : 0 < η)
  (hcur : ∀ q : ℝ × ℝ, |q.2| < η → (ℓ q ∈ p.curves ↔ q.2 = 0))
  (hann : ∀ q : ℝ × ℝ, |q.2| < η → ℓ q ∉ p.annuli)

include hη hcur in
omit [CompactSpace X] [T2Space X] in
theorem axis_mem_curves (u : ℝ) : ℓ (u, 0) ∈ p.part 1 ∩ p.part (-1) :=
  (hcur (u, 0) (by simpa using hη)).2 rfl

include hη hcur in
omit [CompactSpace X] [T2Space X] in
/-- The band over the axis of the coordinates. -/
theorem exists_axisBand (hℓ : IsOpenEmbedding ℓ) :
    ∃ k : ℝ × Icc (-1 : ℝ) 1 → X, IsEmbedding k ∧ (∀ u, k (u, ⟨0, by norm_num⟩) = ℓ (u, 0)) ∧
      (∀ u t, k (u, t) = p.band (⟨ℓ (u, 0), p.axis_mem_curves hη hcur u⟩, t)) ∧
      ∀ a : ↥(p.part 1 ∩ p.part (-1)) × Icc (-1 : ℝ) 1,
        p.band a ∈ range k ↔ (a.1 : X) ∈ ℓ '' (univ ×ˢ {0}) := by
  let z : ℝ → ↥(p.part 1 ∩ p.part (-1)) := fun u =>
    ⟨ℓ (u, 0), p.axis_mem_curves hη hcur u⟩
  have hz : IsEmbedding z := by
    refine (hℓ.isEmbedding.comp (isEmbedding_prodMkLeft 0)).codRestrict _ _
  refine ⟨fun q => p.band (z q.1, q.2), p.isEmbedding_band.comp (hz.prodMap IsEmbedding.id),
    fun u => p.band_zero _, fun u t => rfl, fun a => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨u, t⟩, h⟩
    exact ⟨(u, 0), ⟨mem_univ _, rfl⟩, congrArg (fun b => (b.1 : X)) (p.isEmbedding_band.injective h)⟩
  · rintro ⟨⟨u, _⟩, ⟨-, rfl : _ = (0 : ℝ)⟩, h⟩
    exact ⟨(u, a.2), congrArg p.band (Prod.ext (Subtype.ext h) rfl)⟩

include hℓ hη hcur hann

/-- An end of the band over the axis lies on the frontier of annuli and band. -/
theorem exists_band_end (hchart : ∀ x : X, ∃ f : ℝ × ℝ → X, IsOpenEmbedding f ∧ f 0 = x) (u₀ : ℝ)
    {t₀ : Icc (-1 : ℝ) 1} (ht₀ : |(t₀ : ℝ)| = 1) :
    ∃ e, p.collar (e, 0) = p.band (⟨ℓ (u₀, 0), p.axis_mem_curves hη hcur u₀⟩, t₀) := by
  set x := p.band (⟨ℓ (u₀, 0), p.axis_mem_curves hη hcur u₀⟩, t₀)
  refine (p.frontier_subset x (Or.inr ⟨_, rfl⟩)).resolve_left fun hx => ?_
  obtain ⟨k, hk, -, hkb, hkr⟩ := p.exists_axisBand hη hcur hℓ
  have hxA : x ∉ p.annuli := fun h => hann (u₀, 0) (by simpa using hη) (p.mem_annuli _ h)
  let F : Set X := p.curves \ ℓ '' {q | |q.2| < η}
  have hF : IsClosed F := p.isClosed_curves.sdiff
    (hℓ.isOpenMap _ (isOpen_lt continuous_snd.abs continuous_const))
  have hxF : x ∉ p.band '' {a | (a.1 : X) ∈ F} := by
    rintro ⟨a, ha, e⟩
    rw [p.isEmbedding_band.injective e] at ha
    exact ha.2 ⟨(u₀, 0), by simpa using hη, rfl⟩
  obtain ⟨f, hf, hf0⟩ := hchart x
  have hN : ((p.annuli ∪ range p.band) ∩ (p.annuliᶜ ∩ (p.band '' {a | (a.1 : X) ∈ F})ᶜ)) ∈
      𝓝 (f 0) := by
    rw [hf0]
    exact inter_mem hx (inter_mem (p.isClosed_annuli.isOpen_compl.mem_nhds hxA)
      ((p.isClosed_band_image hF).isOpen_compl.mem_nhds hxF))
  obtain ⟨δ, hδ, hf', hsub⟩ := exists_model_in hf hN
  have hin : ∀ q, (f ∘ squashPlane δ) q ∈ range k := by
    intro q
    obtain ⟨h1, h2, h3⟩ := hsub ⟨q, rfl⟩
    obtain ⟨a, ha⟩ := h1.resolve_left h2
    rw [← ha]
    refine (hkr a).2 ?_
    have hmem : (a.1 : X) ∈ ℓ '' {q | |q.2| < η} := by
      by_contra h
      exact h3 ⟨a, ⟨a.1.2, h⟩, ha⟩
    obtain ⟨q', hq', e⟩ := hmem
    exact ⟨(q'.1, 0), ⟨mem_univ _, rfl⟩, by rw [← e, show q' = (q'.1, 0) from
      Prod.ext rfl ((hcur q' hq').1 (e.symm ▸ a.1.2))]⟩
  choose m hm using hin
  have hmc : Continuous m := by
    rw [hk.isInducing.continuous_iff]
    exact hf'.continuous.congr fun q => (hm q).symm
  let m' : ℝ × ℝ → ℝ × ℝ := fun q => ((m q).1, ((m q).2 : ℝ))
  have hm'i : Injective m' := fun q q' h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    exact hf'.injective ((hm q).symm.trans ((congrArg k (Prod.ext h₁ (Subtype.ext h₂))).trans (hm q')))
  have hm0 : m' 0 = (u₀, (t₀ : ℝ)) := by
    have e : m 0 = (u₀, t₀) := hk.injective (by
      rw [hm 0, hkb, comp_apply, squashPlane_zero, hf0])
    simp [m', e]
  have ho := (Brouwer.isOpenEmbedding_of_injective_of_finrank_eq rfl
    ((continuous_fst.comp hmc).prodMk (continuous_subtype_val.comp (continuous_snd.comp hmc)))
    hm'i).isOpen_range
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ho _ ⟨0, hm0⟩
  obtain ⟨q, hq⟩ := hball (show (u₀, (t₀ : ℝ) * (1 + ε / 2)) ∈ Metric.ball _ ε by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, mul_add, mul_one,
      add_sub_cancel_left, abs_mul, ht₀, one_mul, abs_of_pos (half_pos hε)]
    exact max_lt hε (by linarith))
  have h : |((m q).2 : ℝ)| = |(t₀ : ℝ) * (1 + ε / 2)| := congrArg (fun v : ℝ × ℝ => |v.2|) hq
  rw [abs_mul, ht₀, one_mul, abs_of_pos (show 0 < 1 + ε / 2 by linarith)] at h
  linarith [abs_le.2 (m q).2.2]

/-- The band over the axis continued past its ends by the collar. -/
theorem exists_extendedBand (hX : ∀ f : ℝ × ℝ → X, Continuous f → Injective f → IsOpenEmbedding f)
    (hchart : ∀ x : X, ∃ f : ℝ × ℝ → X, IsOpenEmbedding f ∧ f 0 = x) :
    ∃ D : ℝ × ℝ → X, IsOpenEmbedding D ∧
      (∀ u (t : Icc (-1 : ℝ) 1), D (u, t) =
        p.band (⟨ℓ (u, 0), p.axis_mem_curves hη hcur u⟩, t)) ∧
      (∀ q, D q ∉ p.annuli) ∧ (∀ q, D q ∈ p.curves ↔ q.2 = 0) ∧
      ∀ q : ℝ × ℝ, 1 < |q.2| → D q ∉ range p.band := by
  obtain ⟨k, hk, hk0, hkb, -⟩ := p.exists_axisBand hη hcur hℓ
  choose e he using fun (u : ℝ) (σ : ℤˣ) => p.exists_band_end hℓ hη hcur hann hchart u
    (t₀ := ⟨((σ : ℤ) : ℝ), by rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num⟩)
    (by rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num)
  have hec : ∀ σ, Continuous fun u => e u σ := fun σ => by
    rw [(p.isOpenEmbedding_collar.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))
      ).isInducing.continuous_iff]
    refine (hk.continuous.comp (continuous_id.prodMk
      (continuous_const (y := (⟨((σ : ℤ) : ℝ), by
        rcases Int.units_eq_one_or σ with rfl | rfl <;> norm_num⟩ : Icc (-1 : ℝ) 1))))).congr
      fun u => ?_
    exact (hkb u _).trans (he u σ).symm
  let D : ℝ × ℝ → X := fun q =>
    if q.2 ≤ -1 then p.collar (e q.1 (-1), -1 - q.2)
    else if q.2 ≤ 1 then k (q.1, Set.projIcc (-1) 1 (by norm_num) q.2)
    else p.collar (e q.1 1, q.2 - 1)
  have hDk : ∀ u (t : Icc (-1 : ℝ) 1), D (u, t) = k (u, t) := by
    intro u t
    show (if (t : ℝ) ≤ -1 then _ else _) = _
    split_ifs with h₁ h₂
    · have e₁ : (t : ℝ) = -1 := le_antisymm h₁ t.2.1
      rw [e₁, sub_self, he, hkb]
      congr 2
      exact Subtype.ext (by simp [e₁])
    · rw [projIcc_val]
    · exact absurd t.2.2 h₂
  have hout : ∀ q : ℝ × ℝ, 1 < |q.2| → D q ∉ p.annuli ∪ range p.band := by
    intro q hq
    show (if q.2 ≤ -1 then _ else _) ∉ _
    rcases lt_abs.1 hq with h | h
    · rw [if_neg (by linarith : ¬ q.2 ≤ -1), if_neg (not_le.2 h), p.collar_mem_iff]
      exact not_le.2 (sub_pos.2 h)
    · rw [if_pos (by linarith), p.collar_mem_iff]
      exact not_le.2 (show (0 : ℝ) < -1 - q.2 by linarith)
  have hinner : ∀ q : ℝ × ℝ, |q.2| ≤ 1 → ∃ t : Icc (-1 : ℝ) 1, (t : ℝ) = q.2 ∧ D q = k (q.1, t) :=
    fun q hq => ⟨⟨q.2, abs_le.1 hq⟩, rfl, hDk q.1 ⟨q.2, abs_le.1 hq⟩⟩
  have hDc : Continuous D := by
    refine Continuous.if_le (p.isOpenEmbedding_collar.continuous.comp
      (((hec (-1)).comp continuous_fst).prodMk (continuous_const.sub continuous_snd))) ?_
      continuous_snd continuous_const fun q hq => ?_
    · refine Continuous.if_le (hk.continuous.comp (continuous_fst.prodMk
        (continuous_projIcc.comp continuous_snd))) (p.isOpenEmbedding_collar.continuous.comp
        (((hec 1).comp continuous_fst).prodMk (continuous_snd.sub continuous_const)))
        continuous_snd continuous_const fun q hq => ?_
      rw [hq, sub_self, he, hkb]
      congr 2
      exact Subtype.ext (by simp)
    · rw [if_pos (by linarith), hq, sub_self, he, hkb]
      congr 2
      exact Subtype.ext (by simp)
  have hDi : Injective D := by
    intro q q' h
    rcases le_or_gt |q.2| 1 with a | a <;> rcases le_or_gt |q'.2| 1 with b | b
    · obtain ⟨t, ht, e₁⟩ := hinner q a
      obtain ⟨t', ht', e₂⟩ := hinner q' b
      have := hk.injective (e₁.symm.trans (h.trans e₂))
      exact Prod.ext (congrArg Prod.fst this :) (by
        rw [← ht, ← ht']
        exact congrArg (fun x => ((x.2 : Icc (-1 : ℝ) 1) : ℝ)) this)
    · obtain ⟨t, -, e₁⟩ := hinner q a
      exact absurd (Or.inr (by rw [← h, e₁, hkb]; exact mem_range_self _)) (hout q' b)
    · obtain ⟨t, -, e₁⟩ := hinner q' b
      exact absurd (Or.inr (by rw [h, e₁, hkb]; exact mem_range_self _)) (hout q a)
    · have key : ∀ u u' σ σ', e u σ = e u' σ' → u = u' ∧ σ = σ' := fun u u' σ σ' hee => by
        have := hk.injective ((hkb u _).trans ((he u σ).symm.trans
          ((congrArg (fun x => p.collar (x, (0 : ℝ))) hee).trans
            ((he u' σ').trans (hkb u' _).symm))))
        obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 this
        have h₃ : ((σ : ℤ) : ℝ) = ((σ' : ℤ) : ℝ) := congrArg Subtype.val h₂
        exact ⟨h₁, Units.ext (by exact_mod_cast h₃)⟩
      have hD' : ∀ q : ℝ × ℝ, 1 < |q.2| → ∃ σ : ℤˣ, 0 < ((σ : ℤ) : ℝ) * q.2 ∧
          D q = p.collar (e q.1 σ, ((σ : ℤ) : ℝ) * q.2 - 1) := by
        intro q hq
        rcases lt_abs.1 hq with h | h
        · refine ⟨1, by simpa using lt_trans one_pos h, ?_⟩
          show (if q.2 ≤ -1 then _ else _) = _
          rw [if_neg (by linarith : ¬ q.2 ≤ -1), if_neg (not_le.2 h)]
          simp
        · refine ⟨-1, by simp; linarith, ?_⟩
          show (if q.2 ≤ -1 then _ else _) = _
          rw [if_pos (by linarith)]
          simp
          ring_nf
      obtain ⟨σ, -, e₁⟩ := hD' q a
      obtain ⟨σ', -, e₂⟩ := hD' q' b
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1
        (p.isOpenEmbedding_collar.injective (e₁.symm.trans (h.trans e₂)))
      obtain ⟨hu, rfl⟩ := key _ _ _ _ h₁
      refine Prod.ext hu ?_
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa using h₂
  refine ⟨D, hX D hDc hDi, fun u t => (hDk u t).trans (hkb u t), fun q hq => ?_, fun q => ?_,
    fun q hq h => hout q hq (Or.inr h)⟩
  · rcases le_or_gt |q.2| 1 with a | a
    · obtain ⟨t, -, e₁⟩ := hinner q a
      rw [e₁, hkb] at hq
      exact hann (q.1, 0) (by simpa using hη) (p.mem_annuli _ hq)
    · exact hout q a (Or.inl hq)
  · rcases le_or_gt |q.2| 1 with a | a
    · obtain ⟨t, ht, e₁⟩ := hinner q a
      rw [e₁, hkb, ← ht]
      refine ⟨fun h => p.band_mem_curves h, fun h => ?_⟩
      rw [show t = ⟨0, by norm_num⟩ from Subtype.ext h, p.band_zero]
      exact p.axis_mem_curves hη hcur q.1
    · exact iff_of_false (fun h => hout q a (Or.inr (p.curves_subset_range_band h)))
        (fun h => by rw [h, abs_zero] at a; linarith)

/-- **Straightening.**  Over `|u| ≤ 2` the band becomes the strip of some width in the given
coordinates, by a motion that fixes the annuli and the band over the rest of the curves beyond
`|u| < 4`. -/
theorem exists_straighten (hX : ∀ f : ℝ × ℝ → X, Continuous f → Injective f → IsOpenEmbedding f)
    (hchart : ∀ x : X, ∃ f : ℝ × ℝ → X, IsOpenEmbedding f ∧ f 0 = x) :
    ∃ (κ : ℝ) (e : ℝ), 0 < κ ∧ κ < η ∧ (e = 1 ∨ e = -1) ∧ ∃ ψ, p.Keeps ψ ∧
      (∀ x ∈ p.annuli, ψ x = x) ∧
      (∀ a : ↥(p.part 1 ∩ p.part (-1)) × Icc (-1 : ℝ) 1,
        (a.1 : X) ∉ ℓ '' (Ioo (-4) 4 ×ˢ {0}) → ψ (p.band a) = p.band a) ∧
      ∀ (z : ↥(p.part 1 ∩ p.part (-1))) (u : ℝ), |u| ≤ 2 → (z : X) = ℓ (u, 0) →
        ∀ t : Icc (-1 : ℝ) 1, ψ (p.band (z, t)) = ℓ (u, e * κ * t) := by
  classical
  obtain ⟨k, hk, hk0, hkb, hkr⟩ := p.exists_axisBand hη hcur hℓ
  obtain ⟨D, hD, hDk, hDA, hDc, hDout⟩ := p.exists_extendedBand hℓ hη hcur hann hX hchart
  -- the band read in the coordinates
  let back : X → ℝ × ℝ := invFun ℓ
  have hback : ∀ q, back (ℓ q) = q := leftInverse_invFun hℓ.injective
  have hbackc : ContinuousOn back (range ℓ) := by
    refine continuousOn_open_iff hℓ.isOpen_range |>.2 fun V hV => ?_
    have he : range ℓ ∩ back ⁻¹' V = ℓ '' V := by
      ext y
      constructor
      · rintro ⟨⟨q, rfl⟩, hq⟩
        rw [mem_preimage, hback] at hq
        exact ⟨q, hq, rfl⟩
      · rintro ⟨q, hq, rfl⟩
        exact ⟨⟨q, rfl⟩, by rwa [mem_preimage, hback]⟩
    rw [he]
    exact hℓ.isOpenMap V hV
  let U : Set (ℝ × ℝ) := (D ⁻¹' (ℓ '' {q | |q.2| < η})) ∩ {q | |q.2| < 1}
  have hU : IsOpen U := ((hℓ.isOpenMap _ (isOpen_lt continuous_snd.abs continuous_const)).preimage
    hD.continuous).inter (isOpen_lt continuous_snd.abs continuous_const)
  let g : ℝ × ℝ → ℝ × ℝ := fun q => back (D q)
  have hgℓ : ∀ q ∈ U, ℓ (g q) = D q ∧ |(g q).2| < η := fun q hq => by
    obtain ⟨v, hv, e⟩ := hq.1
    simp only [g, ← e, hback]
    exact ⟨trivial, hv⟩
  have hgc : ContinuousOn g U :=
    hbackc.comp hD.continuous.continuousOn fun q hq => image_subset_range _ _ hq.1
  have hgi : InjOn g U := fun q hq q' hq' h =>
    hD.injective (by rw [← (hgℓ q hq).1, ← (hgℓ q' hq').1, h])
  have hD0 : ∀ u, D (u, 0) = ℓ (u, 0) := fun u =>
    (hDk u ⟨0, by norm_num⟩).trans (p.band_zero _)
  have hax : ∀ u : ℝ, ((u, 0) : ℝ × ℝ) ∈ U := fun u =>
    ⟨⟨(u, 0), by simpa using hη, (hD0 u).symm⟩, by simp⟩
  have hfix : ∀ u, (u, (0 : ℝ)) ∈ U → g (u, 0) = (u, 0) := fun u _ => by
    simp only [g, hD0, hback]
  have hne : ∀ q ∈ U, q.2 ≠ 0 → (g q).2 ≠ 0 := fun q hq h h' =>
    h ((hDc q).1 ((hgℓ q hq).1 ▸ (hcur _ (hgℓ q hq).2).2 h'))
  -- a box around the segment
  obtain ⟨δ₀, hδ₀, hbox⟩ : ∃ δ₀ > 0, Icc (-4 : ℝ) 4 ×ˢ Icc (-δ₀) δ₀ ⊆ U := by
    obtain ⟨u₁, v₁, hu₁, hv₁, hsub₁, hsub₂, hsub⟩ := generalized_tube_lemma
      (isCompact_Icc (a := (-4 : ℝ)) (b := 4)) (isCompact_singleton (x := (0 : ℝ))) hU
      (by rintro ⟨u, s⟩ ⟨-, rfl : s = 0⟩; exact hax u)
    obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv₁ 0 (hsub₂ rfl)
    refine ⟨ε / 2, half_pos hε, fun q hq => hsub ⟨hsub₁ hq.1, hεv ?_⟩⟩
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]
    linarith [abs_le.2 hq.2]
  let B : Set (ℝ × ℝ) := Ioo (-4 : ℝ) 4 ×ˢ Ioo (-δ₀) δ₀
  have hBU : B ⊆ U := (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hbox
  have hsign : ∀ (s : Set ℝ), IsPreconnected s → (0 : ℝ) ∉ s → s ⊆ Ioo (-δ₀) δ₀ →
      ∀ q ∈ Ioo (-4 : ℝ) 4 ×ˢ s, ∀ q' ∈ Ioo (-4 : ℝ) 4 ×ˢ s, 0 < (g q).2 → 0 < (g q').2 := by
    intro s hs h0 hsub q hq q' hq' h
    by_contra h'
    have hpre : IsPreconnected ((fun v => (g v).2) '' (Ioo (-4 : ℝ) 4 ×ˢ s)) :=
      (isPreconnected_Ioo.prod hs).image _ (continuous_snd.comp_continuousOn
        (hgc.mono ((Set.prod_mono subset_rfl hsub).trans hBU)))
    obtain ⟨v, hv, e⟩ := hpre.Icc_subset ⟨q', hq', rfl⟩ ⟨q, hq, rfl⟩
      ⟨not_lt.1 h', h.le⟩
    exact hne v (hBU ⟨hv.1, hsub hv.2⟩) (fun h => h0 (h ▸ hv.2)) e
  have hopen : IsOpen (g '' B) := Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl
    (isOpen_Ioo.prod isOpen_Ioo) (hgc.mono hBU) (hgi.mono hBU)
  -- the orientation of the band
  obtain ⟨e, he, hup⟩ : ∃ e : ℝ, (e = 1 ∨ e = -1) ∧
      (∀ q ∈ B, 0 < e * q.2 → 0 < (g q).2) ∧ ∀ q ∈ B, e * q.2 < 0 → (g q).2 < 0 := by
    have hP : Ioo (0 : ℝ) δ₀ ⊆ Ioo (-δ₀) δ₀ := Ioo_subset_Ioo_left (by linarith)
    have hN : Ioo (-δ₀) 0 ⊆ Ioo (-δ₀) δ₀ := Ioo_subset_Ioo_right hδ₀.le
    have hB0 : ((0 : ℝ), (0 : ℝ)) ∈ B := ⟨by norm_num, by simp [hδ₀]⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen _ ⟨_, hB0, rfl⟩
    rw [hfix 0 (hax 0)] at hball
    obtain ⟨a, ha, ea⟩ := hball (show ((0 : ℝ), ε / 2) ∈ Metric.ball _ ε by
      simp [abs_of_pos hε, Prod.dist_eq]; linarith)
    obtain ⟨b, hb, eb⟩ := hball (show ((0 : ℝ), -(ε / 2)) ∈ Metric.ball _ ε by
      simp [abs_of_pos hε, Prod.dist_eq]; linarith)
    have ha2 : 0 < (g a).2 := by rw [ea]; exact half_pos hε
    have hb2 : (g b).2 < 0 := by rw [eb]; exact neg_lt_zero.2 (half_pos hε)
    have hne0 : ∀ c ∈ B, (g c).2 ≠ 0 → c.2 ≠ 0 := fun c hc h h0 => h (by
      rw [show c = (c.1, 0) from Prod.ext rfl h0, hfix c.1 (hax _)])
    have pos_iff : ∀ c ∈ B, ∀ d ∈ B, (0 < c.2 ∧ 0 < d.2 ∨ c.2 < 0 ∧ d.2 < 0) →
        0 < (g c).2 → 0 < (g d).2 := by
      rintro c hc d hd (⟨h₁, h₂⟩ | ⟨h₁, h₂⟩) h
      · exact hsign _ isPreconnected_Ioo left_notMem_Ioo hP c ⟨hc.1, h₁, hc.2.2⟩ d
          ⟨hd.1, h₂, hd.2.2⟩ h
      · exact hsign _ isPreconnected_Ioo right_notMem_Ioo hN c ⟨hc.1, hc.2.1, h₁⟩ d
          ⟨hd.1, hd.2.1, h₂⟩ h
    have nb := hne0 b hb hb2.ne
    rcases (hne0 a ha ha2.ne').lt_or_gt with h | h
    · have hb' : 0 < b.2 := nb.lt_or_gt.resolve_left fun h' =>
        hb2.not_gt (pos_iff a ha b hb (Or.inr ⟨h, h'⟩) ha2)
      refine ⟨-1, Or.inr rfl, fun q hq hq' => pos_iff a ha q hq (Or.inr ⟨h, by linarith⟩) ha2,
        fun q hq hq' => ?_⟩
      refine lt_of_le_of_ne (not_lt.1 fun h'' => hb2.not_gt
        (pos_iff q hq b hb (Or.inl ⟨by linarith, hb'⟩) h'')) (hne q (hBU hq) (by linarith))
    · have hb' : b.2 < 0 := nb.lt_or_gt.resolve_right fun h' =>
        hb2.not_gt (pos_iff a ha b hb (Or.inl ⟨h, h'⟩) ha2)
      refine ⟨1, Or.inl rfl, fun q hq hq' => pos_iff a ha q hq (Or.inl ⟨h, by linarith⟩) ha2,
        fun q hq hq' => ?_⟩
      refine lt_of_le_of_ne (not_lt.1 fun h'' => hb2.not_gt
        (pos_iff q hq b hb (Or.inr ⟨by linarith, hb'⟩) h'')) (hne q (hBU hq) (by linarith))
  have he2 : e * e = 1 := by rcases he with rfl | rfl <;> norm_num
  have heabs : ∀ t : ℝ, |e * t| = |t| := fun t => by rcases he with rfl | rfl <;> simp
  let φ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1, e * q.2)
  have hφB : ∀ q ∈ B, φ q ∈ B := fun q hq => ⟨hq.1, abs_lt.1 (by
    rw [heabs]; exact abs_lt.2 hq.2)⟩
  have hφi : Injective φ := fun q q' h => Prod.ext (congrArg Prod.fst h :) (mul_left_cancel₀
    (by rcases he with rfl | rfl <;> norm_num) (congrArg Prod.snd h))
  -- where the germ may move
  let F : Set X := p.band '' {a | (a.1 : X) ∈ p.curves \ ℓ '' (Ioo (-4 : ℝ) 4 ×ˢ Ioo (-η) η)}
  have hF : IsClosed F :=
    p.isClosed_band_image (p.isClosed_curves.sdiff (hℓ.isOpenMap _ (isOpen_Ioo.prod isOpen_Ioo)))
  let V : Set (ℝ × ℝ) := (Ioo (-3 : ℝ) 3 ×ˢ Ioo (-η) η) ∩ (ℓ ⁻¹' F)ᶜ
  have hsegV : Icc (-(5 / 2) : ℝ) (5 / 2) ×ˢ {(0 : ℝ)} ⊆ V := by
    rintro ⟨u, s⟩ ⟨hu, rfl : s = 0⟩
    refine ⟨⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, by simp [hη]⟩, ?_⟩
    rintro ⟨a, ha, e'⟩
    have e'' : p.band (⟨ℓ (u, 0), p.axis_mem_curves hη hcur u⟩, ⟨0, by norm_num⟩) = p.band a :=
      (p.band_zero _).trans e'.symm
    rw [← p.isEmbedding_band.injective e''] at ha
    exact ha.2 ⟨(u, 0), ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, by simp [hη]⟩, rfl⟩
  have hhφ : ContinuousOn (g ∘ φ) B :=
    (hgc.mono hBU).comp (continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousOn hφB
  obtain ⟨K, C, hC, hCV, hKout, hKax, δ, hδ, hK⟩ := exists_homeomorph_eqOn_strip
    (U := B) (isOpen_Ioo.prod isOpen_Ioo) hhφ
    (fun q hq q' hq' h => hφi (hgi (hBU (hφB q hq)) (hBU (hφB q' hq')) h))
    (fun u hu => by simp [φ, hfix u (hax u)])
    (fun q hq h => hup.1 (φ q) (hφB q hq) (by simpa [φ, ← mul_assoc, he2] using h))
    (fun q hq h => hup.2 (φ q) (hφB q hq) (by simpa [φ, ← mul_assoc, he2] using h))
    (lo := -(5 / 2)) (hi := 5 / 2) (by norm_num)
    (fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, by
      rw [show q.2 = 0 from hq.2]; simp [hδ₀]⟩)
    (V := V) ((isOpen_Ioo.prod isOpen_Ioo).inter (hF.isOpen_compl.preimage hℓ.continuous)) hsegV
  -- the squeeze
  set μ₀ := min (δ / 2) (min (η / 2) (1 / 2)) with hμ₀def
  have hμ₀ : 0 < μ₀ := lt_min (half_pos hδ) (lt_min (half_pos hη) (by norm_num))
  have hμ₀1 : μ₀ < 1 := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by norm_num)
  let w : ℝ → ℝ := fun u => min 1 (max μ₀ (|u| - 2))
  have hw : ∀ u, μ₀ ≤ w u ∧ w u ≤ 1 := fun u => ⟨le_min hμ₀1.le (le_max_left _ _), min_le_left _ _⟩
  have hwc : Continuous w :=
    continuous_const.min (continuous_const.max (continuous_abs.sub continuous_const))
  obtain ⟨r, hrout, -, -, hr⟩ := exists_lineMove (a := fun _ => (-1 : ℝ)) (b := fun _ => (1 : ℝ))
    (a' := fun u => -w u) (b' := w) continuous_const continuous_const hwc.neg hwc
    (fun _ => by norm_num) (fun u => by linarith [hw u]) (I := Icc (-3) 3) (R := 2)
    (fun u => ⟨by norm_num, by norm_num, by linarith [hw u], by linarith [hw u]⟩)
    (fun u hu => by
      have h : w u = 1 := min_eq_left (le_max_of_le_right (by
        linarith [not_le.1 fun h => hu (abs_le.1 h)]))
      simp [h])
  have hrmul : ∀ u t, |t| ≤ 1 → r (u, t) = (u, w u * t) := fun u t ht => by
    rw [(hr u).2.2 t (abs_le.1 ht)]
    ring_nf
  obtain ⟨ψs, hψs, hψsin, hψsfix⟩ := p.exists_keeps_axisChart hD r
    (isCompact_Icc.prod isCompact_Icc) hrout
    (fun u => by rw [hrmul u 0 (by norm_num), mul_zero]) (S := univ) (subset_univ _)
    (fun q _ => hDA q) (fun q _ => hDc q)
    (fun q _ q' _ h h' => by
      simpa using (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear (0 : ℝ)
        ).isPathConnected ⟨q, h⟩ |>.joinedIn q h q' h')
    (fun q _ q' _ h h' => by
      simpa using (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear (0 : ℝ)
        ).isPathConnected ⟨q, h⟩ |>.joinedIn q h q' h')
  have hKsymm : ∀ x ∉ C, K.symm x = x := fun x hx => K.injective (by
    rw [K.apply_symm_apply, hKout x hx])
  let S₀ : Set (ℝ × ℝ) := Ioo (-3 : ℝ) 3 ×ˢ Ioo (-η) η
  have hS₀c : Convex ℝ S₀ := (convex_Ioo _ _).prod (convex_Ioo _ _)
  obtain ⟨ψ₀, hψ₀, hψ₀in, hψ₀fix⟩ := p.exists_keeps_axisChart hℓ K.symm hC hKsymm
    (fun u => K.injective (by rw [K.apply_symm_apply, hKax])) (S := S₀)
    (fun q hq => (hCV hq).1) (fun q hq => hann q (abs_lt.2 hq.2))
    (fun q hq => hcur q (abs_lt.2 hq.2))
    (fun q hq q' hq' h h' => (hS₀c.inter
      (convex_halfSpace_gt (LinearMap.snd ℝ ℝ ℝ).isLinear (0 : ℝ))).isPathConnected
      ⟨q, hq, h⟩ |>.joinedIn q ⟨hq, h⟩ q' ⟨hq', h'⟩)
    (fun q hq q' hq' h h' => (hS₀c.inter
      (convex_halfSpace_lt (LinearMap.snd ℝ ℝ ℝ).isLinear (0 : ℝ))).isPathConnected
      ⟨q, hq, h⟩ |>.joinedIn q ⟨hq, h⟩ q' ⟨hq', h'⟩)
  refine ⟨μ₀, e, hμ₀, lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hη),
    he, ψs.trans ψ₀, hψs.trans hψ₀, fun x hx => ?_, fun a ha => ?_, fun z u hu hz t => ?_⟩
  · show ψ₀ (ψs x) = x
    rw [hψsfix x (by rintro ⟨q, -, rfl⟩; exact hDA q hx),
      hψ₀fix x (by rintro ⟨q, hq, rfl⟩; exact hann q (abs_lt.2 (hCV hq).1.2) hx)]
  · show ψ₀ (ψs (p.band a)) = p.band a
    have h₁ : p.band a ∉ D '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-2 : ℝ) 2) := by
      rintro ⟨q, hq, e'⟩
      rcases le_or_gt |q.2| 1 with h | h
      · rw [show D q = D (q.1, ((⟨q.2, abs_le.1 h⟩ : Icc (-1 : ℝ) 1) : ℝ)) from rfl, hDk] at e'
        refine ha ⟨(q.1, 0), ⟨⟨?_, ?_⟩, rfl⟩,
          congrArg (fun b => (b.1 : X)) (p.isEmbedding_band.injective e')⟩ <;>
            linarith [hq.1.1, hq.1.2]
      · exact hDout q h ⟨a, e'.symm⟩
    rw [hψsfix _ h₁]
    refine hψ₀fix _ ?_
    rintro ⟨q, hq, e'⟩
    refine (hCV hq).2 ⟨a, ⟨a.1.2, ?_⟩, e'.symm⟩
    rintro ⟨v, hv, ev⟩
    have hv0 := (hcur v (abs_lt.2 hv.2)).1 (ev.symm ▸ a.1.2)
    exact ha ⟨v, ⟨hv.1, hv0⟩, ev⟩
  · show ψ₀ (ψs (p.band (z, t))) = _
    have hwu : w u = μ₀ := by
      simp only [w, max_eq_left (show |u| - 2 ≤ μ₀ by linarith), min_eq_right hμ₀1.le]
    have hD' : p.band (z, t) = D (u, t) := by
      rw [hDk u t, show z = ⟨ℓ (u, 0), p.axis_mem_curves hη hcur u⟩ from Subtype.ext hz]
    rw [hD', hψsin, hrmul u t (abs_le.2 t.2), hwu]
    have ht : |μ₀ * t| ≤ δ := by
      rw [abs_mul, abs_of_pos hμ₀]
      calc μ₀ * |(t : ℝ)| ≤ μ₀ * 1 := mul_le_mul_of_nonneg_left (abs_le.2 t.2) hμ₀.le
        _ ≤ δ := by linarith [min_le_left (δ / 2) (min (η / 2) (1 / 2))]
    have hq : ((u, e * (μ₀ * t)) : ℝ × ℝ) ∈ Icc (-(5 / 2) : ℝ) (5 / 2) ×ˢ Icc (-δ) δ :=
      ⟨⟨by linarith [(abs_le.1 hu).1], by linarith [(abs_le.1 hu).2]⟩, abs_le.1 (by rwa [heabs])⟩
    obtain ⟨hqB, hqK⟩ := hK _ hq
    have hDℓ : D (u, μ₀ * t) = ℓ (g (u, μ₀ * t)) := by
      have hmem : ((u, μ₀ * t) : ℝ × ℝ) ∈ U := by
        have := hBU (hφB _ hqB)
        simpa [φ, ← mul_assoc, he2] using this
      exact (hgℓ _ hmem).1.symm
    have hKq : K (u, e * (μ₀ * t)) = g (u, μ₀ * t) := by
      simpa [φ, ← mul_assoc, he2] using hqK
    rw [hDℓ, hψ₀in, ← hKq, K.symm_apply_apply, mul_assoc]

end Picture

end Sutured.GoodSurface
