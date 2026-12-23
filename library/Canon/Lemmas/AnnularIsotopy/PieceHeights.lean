/-
Heights along the pieces of a curve between neighbouring vertices.
-/
import Canon.Lemmas.AnnularIsotopy.CurveVertices
import Mathlib.Topology.Order.Rolle

/-!
# Heights along the pieces of a curve

A height on a compact curve is injective near all but finitely many points, its turning points.
When these are vertices, the height is strictly monotone on every piece between two neighbours.  So
a vertex at which the height turns has both neighbours on the same side, and every other vertex has
one neighbour above and one below.

## Main results

* `ComparisonTheorems.AnnularIsotopy.IsPiece.ne`: neighbours have different heights.
* `ComparisonTheorems.AnnularIsotopy.IsPiece.lt_of_eventually_le`: the neighbours of a maximum.
* `ComparisonTheorems.AnnularIsotopy.IsPiece.lt_and_lt_or`: the neighbours of another vertex.
-/

open Set Filter Topology

namespace ComparisonTheorems.AnnularIsotopy

/-- A strictly monotone function has no local extremum inside an interval. -/
theorem not_isLocalExtr_of_strictMonoOn {g : ℝ → ℝ} {a b c : ℝ} (hg : StrictMonoOn g (Icc a b))
    (hc : c ∈ Ioo a b) : ¬ IsLocalExtr g c := by
  have hc' := Ioo_subset_Icc_self hc
  rintro (h | h)
  · obtain ⟨s, hs, hs'⟩ := ((h.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsLT hc.1)).exists
    exact hs.not_gt (hg ⟨hs'.1.le, (hs'.2.trans hc.2).le⟩ hc' hs'.2)
  · obtain ⟨s, hs, hs'⟩ := ((h.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hc.2)).exists
    exact hs.not_gt (hg hc' ⟨(hc.1.trans hs'.1).le, hs'.2.le⟩ hs'.1)

variable {K : Type*} [TopologicalSpace K] {γ γ' : ℝ → K} {a b a' b' : ℝ} {f : K → ℝ} {V : Set K}
  {u v w : K}

/-- A height that is injective near every inner point of an arc is strictly monotone on the arc. -/
theorem IsArc.strictMonoOn_or_strictAntiOn (hγ : IsArc γ a b) (hab : a ≤ b) (hf : Continuous f)
    (h : ∀ s ∈ Ioo a b, ∃ U ∈ 𝓝 (γ s), InjOn f U) :
    StrictMonoOn (f ∘ γ) (Icc a b) ∨ StrictAntiOn (f ∘ γ) (Icc a b) := by
  have hc : ContinuousOn (f ∘ γ) (Icc a b) := hf.comp_continuousOn hγ.continuousOn
  refine hc.strictMonoOn_of_injOn_Icc' hab fun x hx y hy e => ?_
  by_contra hne
  wlog hxy : x < y generalizing x y
  · exact this y hy x hx e.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.1 hxy) (Ne.symm hne))
  obtain ⟨c, hc', hce⟩ := exists_isLocalExtr_Ioo hxy (hc.mono (Icc_subset_Icc hx.1 hy.2)) e
  have hcI : c ∈ Ioo a b := ⟨hx.1.trans_lt hc'.1, hc'.2.trans_le hy.2⟩
  obtain ⟨U, hU, hfU⟩ := h c hcI
  have h1 : γ ⁻¹' U ∩ Ioo a b ∈ 𝓝 c := inter_mem
    ((hγ.continuousOn.continuousAt (Icc_mem_nhds hcI.1 hcI.2)) hU) (Ioo_mem_nhds hcI.1 hcI.2)
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 h1
  rw [Real.closedBall_eq_Icc] at hrU
  have hsub : Icc (c - r) (c + r) ⊆ Icc a b := fun s hs => Ioo_subset_Icc_self (hrU hs).2
  have hci : c ∈ Ioo (c - r) (c + r) := ⟨by linarith, by linarith⟩
  rcases (hc.mono hsub).strictMonoOn_of_injOn_Icc' (by linarith) fun s hs t ht e' =>
    hγ.injOn (hsub hs) (hsub ht) (hfU (hrU hs).1 (hrU ht).1 e') with h2 | h2
  · exact not_isLocalExtr_of_strictMonoOn h2 hci hce
  · exact not_isLocalExtr_of_strictMonoOn h2.neg hci hce.neg

/-- Two pieces between neighbours that begin at the same vertex and have another inner point in
common end at the same vertex. -/
theorem IsArc.eq_of_inter [T2Space K] (h : IsArc γ a b) (h' : IsArc γ' a' b')
    (hV : γ '' Icc a b ∩ V = {v, u}) (hV' : γ' '' Icc a' b' ∩ V = {v, w}) (ha : γ a = v)
    (hb : γ b = u) (ha' : γ' a' = v) (hb' : γ' b' = w) {s s' : ℝ} (hs : s ∈ Ioo a b)
    (hs' : s' ∈ Ioo a' b') (e : γ s = γ' s') : u = w := by
  have hab' : a' ≤ b' := (hs'.1.trans hs'.2).le
  have hsub : γ' '' Ioo a' b' ⊆ γ '' Ioo a b := by
    refine subset_of_disjoint_diff (isPreconnected_Ioo.image _ (h'.continuousOn.mono
      Ioo_subset_Icc_self)) h.isOpen (isClosed_image_Icc h.continuousOn le_rfl le_rfl) ?_
      (image_mono Ioo_subset_Icc_self) ⟨γ' s', ⟨s', hs', rfl⟩, s, hs, e⟩
    rw [Set.disjoint_left]
    rintro _ ⟨t, ht, rfl⟩ ⟨⟨r, hr, hrt⟩, hn⟩
    have hr' : γ r ∈ ({v, u} : Set K) := by
      rcases hr.1.eq_or_lt with rfl | h1
      · exact Or.inl ha
      rcases hr.2.eq_or_lt with rfl | h2
      · exact Or.inr hb
      · exact absurd ⟨r, ⟨h1, h2⟩, hrt⟩ hn
    have h3 : γ' t ∈ γ' '' Icc a' b' ∩ V :=
      ⟨⟨t, Ioo_subset_Icc_self ht, rfl⟩, hrt ▸ (hV.symm.subset hr').2⟩
    rw [hV', ← ha', ← hb'] at h3
    rcases h3 with h3 | h3
    · exact ht.1.ne' (h'.injOn (Ioo_subset_Icc_self ht) ⟨le_rfl, hab'⟩ h3)
    · exact ht.2.ne (h'.injOn (Ioo_subset_Icc_self ht) ⟨hab', le_rfl⟩ h3)
  have hcl : γ' '' Icc a' b' ⊆ γ '' Icc a b := by
    have h1 : Icc a' b' ⊆ closure (Ioo a' b') := (closure_Ioo (hs'.1.trans hs'.2).ne).symm.subset
    rintro _ ⟨t, ht, rfl⟩
    refine (isClosed_image_Icc h.continuousOn le_rfl le_rfl).closure_subset_iff.2
      (hsub.trans (image_mono Ioo_subset_Icc_self)) ?_
    exact ((h'.continuousOn t ht).mono Ioo_subset_Icc_self).mem_closure_image (h1 ht)
  have hw : w ∈ γ '' Icc a b ∩ V :=
    ⟨hcl ⟨b', ⟨hab', le_rfl⟩, hb'⟩, (hV'.symm.subset (Or.inr rfl)).2⟩
  rw [hV] at hw
  rcases hw with hw | hw
  · have h3 : γ' b' = γ' a' := hb'.trans (hw.trans ha'.symm)
    exact absurd (h'.injOn ⟨hab', le_rfl⟩ ⟨le_rfl, hab'⟩ h3) (hs'.1.trans hs'.2).ne'
  · exact hw.symm

variable {O : K → Set K}

/-- When the height is injective near every point that is not a vertex, it is strictly monotone on
the pieces between neighbours. -/
theorem IsPiece.exists_isArc (h : IsPiece O V v w) (hf : Continuous f)
    (hV : ∀ p ∉ V, ∃ U ∈ 𝓝 p, InjOn f U) :
    ∃ (γ : ℝ → K) (a b : ℝ), a < b ∧ IsArc γ a b ∧ γ a = v ∧ γ b = w ∧ γ '' Icc a b ∩ V = {v, w} ∧
      (StrictMonoOn (f ∘ γ) (Icc a b) ∨ StrictAntiOn (f ∘ γ) (Icc a b)) := by
  obtain ⟨-, γ, a, b, hab, hγ, hv, hw, hVγ, -⟩ := h
  refine ⟨γ, a, b, hab, hγ, hv, hw, hVγ, hγ.strictMonoOn_or_strictAntiOn hab.le hf fun s hs =>
    hV _ fun hsV => ?_⟩
  have hs' := Ioo_subset_Icc_self hs
  have h1 : γ s ∈ γ '' Icc a b ∩ V := ⟨⟨s, hs', rfl⟩, hsV⟩
  rw [hVγ, ← hv, ← hw] at h1
  rcases h1 with h1 | h1
  · exact hs.1.ne' (hγ.injOn hs' ⟨le_rfl, hab.le⟩ h1)
  · exact hs.2.ne (hγ.injOn hs' ⟨hab.le, le_rfl⟩ h1)

/-- Neighbours have different heights. -/
theorem IsPiece.ne (h : IsPiece O V v w) (hf : Continuous f)
    (hV : ∀ p ∉ V, ∃ U ∈ 𝓝 p, InjOn f U) : f v ≠ f w := by
  obtain ⟨γ, a, b, hab, -, rfl, rfl, -, h | h⟩ := h.exists_isArc hf hV
  · exact (h ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab).ne
  · exact (h ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab).ne'

/-- The neighbours of a local maximum of the height are lower. -/
theorem IsPiece.lt_of_eventually_le (h : IsPiece O V v w) (hf : Continuous f)
    (hV : ∀ p ∉ V, ∃ U ∈ 𝓝 p, InjOn f U) (hv : ∀ᶠ q in 𝓝 v, f q ≤ f v) : f w < f v := by
  obtain ⟨γ, a, b, hab, hγ, rfl, rfl, -, h | h⟩ := h.exists_isArc hf hV
  · have h1 : ∀ᶠ s in 𝓝[>] a, f (γ s) ≤ f (γ a) := by
      have h2 := (hγ.continuousOn a ⟨le_rfl, hab.le⟩).eventually hv
      rw [nhdsWithin_Icc_eq_nhdsGE hab] at h2
      exact h2.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)
    obtain ⟨s, hs, hs'⟩ := (h1.and (Ioo_mem_nhdsGT hab)).exists
    exact absurd (h ⟨le_rfl, hab.le⟩ (Ioo_subset_Icc_self hs') hs'.1) hs.not_gt
  · exact h ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab

/-- The neighbours of a local minimum of the height are higher. -/
theorem IsPiece.lt_of_eventually_ge (h : IsPiece O V v w) (hf : Continuous f)
    (hV : ∀ p ∉ V, ∃ U ∈ 𝓝 p, InjOn f U) (hv : ∀ᶠ q in 𝓝 v, f v ≤ f q) : f v < f w :=
  neg_lt_neg_iff.1 (h.lt_of_eventually_le hf.neg (fun p hp => (hV p hp).imp fun _ h =>
    ⟨h.1, fun _ hx _ hy e => h.2 hx hy (neg_injective e)⟩) (hv.mono fun _ hq => neg_le_neg hq))

/-- The neighbours of a vertex near which the height is injective are not both higher. -/
theorem IsPiece.not_lt [T2Space K] (hu : IsPiece O V v u) (hw : IsPiece O V v w) (huw : u ≠ w)
    (hf : Continuous f) (hV : ∀ p ∉ V, ∃ U ∈ 𝓝 p, InjOn f U) {U : Set K} (hU : U ∈ 𝓝 v)
    (hfU : InjOn f U) : ¬ (f v < f u ∧ f v < f w) := by
  rintro ⟨h1, h2⟩
  obtain ⟨γ, a, b, hab, hγ, hγv, hγu, hγV, hm⟩ := hu.exists_isArc hf hV
  obtain ⟨γ', a', b', hab', hγ', hγv', hγw, hγV', hm'⟩ := hw.exists_isArc hf hV
  have key : ∀ {γ : ℝ → K} {a b : ℝ}, a < b → IsArc γ a b → γ a = v → f v < f (γ b) →
      (StrictMonoOn (f ∘ γ) (Icc a b) ∨ StrictAntiOn (f ∘ γ) (Icc a b)) →
      ∀ᶠ y in 𝓝[>] f v, ∃ s ∈ Ioo a b, γ s ∈ U ∧ f (γ s) = y := by
    rintro γ a b hab hγ rfl h1 (hm | hm)
    · have h2 : γ ⁻¹' U ∩ Ico a b ∈ 𝓝[≥] a := by
        refine inter_mem ?_ (Ico_mem_nhdsGE hab)
        rw [← nhdsWithin_Icc_eq_nhdsGE hab]
        exact hγ.continuousOn a ⟨le_rfl, hab.le⟩ hU
      obtain ⟨c, hc, hcU⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 h2
      have hac : a < c := hc
      have hcb : c < b := (hcU ⟨hac.le, le_rfl⟩).2.2
      filter_upwards [Ioo_mem_nhdsGT (hm ⟨le_rfl, hab.le⟩ ⟨hac.le, hcb.le⟩ hac)] with y hy
      obtain ⟨s, hs, rfl⟩ := intermediate_value_Ioo hac.le ((hf.comp_continuousOn
        hγ.continuousOn).mono (Icc_subset_Icc le_rfl hcb.le)) hy
      exact ⟨s, ⟨hs.1, hs.2.trans hcb⟩, (hcU (Ioo_subset_Icc_self hs)).1, rfl⟩
    · exact absurd (hm ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab) h1.not_gt
  obtain ⟨y, ⟨s, hs, hsU, hsy⟩, s', hs', hsU', hsy'⟩ :=
    ((key hab hγ hγv (hγu ▸ h1) hm).and (key hab' hγ' hγv' (hγw ▸ h2) hm')).exists
  exact huw (hγ.eq_of_inter hγ' hγV hγV' hγv hγu hγv' hγw hs hs'
    (hfU hsU hsU' (hsy.trans hsy'.symm)))

/-- A vertex near which the height is injective has one neighbour below it and one above it. -/
theorem IsPiece.lt_and_lt_or [T2Space K] (hu : IsPiece O V v u) (hw : IsPiece O V v w)
    (huw : u ≠ w) (hf : Continuous f) (hV : ∀ p ∉ V, ∃ U ∈ 𝓝 p, InjOn f U)
    (hv : ∃ U ∈ 𝓝 v, InjOn f U) : f u < f v ∧ f v < f w ∨ f w < f v ∧ f v < f u := by
  obtain ⟨U, hU, hfU⟩ := hv
  have h1 := hu.not_lt hw huw hf hV hU hfU
  have h2 : ¬ (-f v < -f u ∧ -f v < -f w) := hu.not_lt hw huw hf.neg (fun p hp =>
    (hV p hp).imp fun _ h => ⟨h.1, fun _ hx _ hy e => h.2 hx hy (neg_injective e)⟩) hU
    fun _ hx _ hy e => hfU hx hy (neg_injective e)
  rw [neg_lt_neg_iff, neg_lt_neg_iff] at h2
  rcases (hu.ne hf hV).lt_or_gt with h3 | h3 <;> rcases (hw.ne hf hV).lt_or_gt with h4 | h4
  · exact absurd ⟨h3, h4⟩ h1
  · exact Or.inr ⟨h4, h3⟩
  · exact Or.inl ⟨h3, h4⟩
  · exact absurd ⟨h3, h4⟩ h2

/-- Neighbours do not lie on different sides of a height at which all points are vertices. -/
theorem Adjacent.not_lt_and_lt (h : Adjacent V v w) (hf : Continuous f) {y : ℝ}
    (hV : ∀ p, f p = y → p ∈ V) : ¬ (f v < y ∧ y < f w) := by
  rintro ⟨h1, h2⟩
  obtain ⟨-, α, hα, hαV⟩ := h
  have hv : v ∈ α := (hαV.symm.subset (Or.inl rfl)).1
  have hw : w ∈ α := (hαV.symm.subset (Or.inr rfl)).1
  obtain ⟨p, hp, rfl⟩ := hα.intermediate_value hv hw hf.continuousOn ⟨h1.le, h2.le⟩
  have hpV : p ∈ α ∩ V := ⟨hp, hV p rfl⟩
  rw [hαV] at hpV
  rcases hpV with rfl | rfl
  · exact lt_irrefl _ h1
  · exact lt_irrefl _ h2

/-- A height takes a value only finitely often on a compact curve when every point with this value
is isolated among them. -/
theorem finite_setOf_eq [CompactSpace K] (hf : Continuous f) {y : ℝ}
    (h : ∀ p, f p = y → ∀ᶠ q in 𝓝 p, f q = y → q = p) : {p | f p = y}.Finite := by
  have hc : IsCompact {p | f p = y} := (isClosed_eq hf continuous_const).isCompact
  obtain ⟨t, -, ht⟩ := hc.elim_nhds_subcover _ h
  refine t.finite_toSet.subset fun p hp => ?_
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (ht hp)
  have h1 : p = q := hpq hp
  exact h1 ▸ hq

end ComparisonTheorems.AnnularIsotopy
