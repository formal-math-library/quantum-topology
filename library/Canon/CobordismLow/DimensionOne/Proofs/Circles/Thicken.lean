import Canon.CobordismLow.DimensionOne.Proofs.Circles.Valid

/-!
# A cut set compatible with finitely many

Cuts just to the right of the connected unions of the cuts of finitely many sets valid on a family
are regular, miss the grid and are met by every compact piece, so they form a valid cut set whose
union with each of the sets is valid.

## Main results

* `CobordismLow.DimensionOne.exists_thickening`.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open scoped Topology

namespace CobordismLow.DimensionOne

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}

/-- Short intervals to the right of a point miss a closed set not containing it. -/
theorem eventually_right_notMem {K : Set ℝ} (hK : IsClosed K) {b : ℝ} (hb : b ∉ K) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x, b ≤ x → x ≤ b + 2 * r → x ∉ K := by
  obtain ⟨ε, hε, h⟩ := Metric.isOpen_iff.1 hK.isOpen_compl b hb
  refine (gt_mem_nhds (half_pos hε)).mono fun r hr x hx₁ hx₂ => h ?_
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith

variable {σ : BordismFamily 1 m k a.len}

/-- Where a valid cut ends, each interval of the grid has ended or has yet to start. -/
theorem IsValid.hi_le_or_lt_lo {S : CutSet} (h : IsValid S σ) {J : ℝ × ℝ} (hJ : J ∈ S.cuts)
    (s : Canon.TopologicalSimplex a.len) (j : Fin (k 0 + 1)) :
    (σ.intervals 0).hi j s ≤ J.2 ∨ J.2 < (σ.intervals 0).lo j s := by
  rcases h.eq_or_disjoint J hJ s j with e | hd
  · exact Or.inl (congrArg Prod.snd e).ge
  · by_contra hn
    obtain ⟨h₁, h₂⟩ := not_or.1 hn
    exact disjoint_left.1 hd ⟨(S.lt J hJ).le, le_rfl⟩ ⟨not_lt.1 h₂, (not_le.1 h₁).le⟩

/-- Short intervals to the right of the end of a valid cut miss the grid and are regular. -/
theorem IsValid.eventually_right {S : CutSet} (h : IsValid S σ)
    {J : ℝ × ℝ} (hJ : J ∈ S.cuts) :
    ∀ᶠ r in 𝓝 (0 : ℝ), ∀ x, J.2 ≤ x → x ≤ J.2 + 2 * r →
      (∀ s, IsRegularTime σ s x) ∧ ∀ s j, J.2 < x →
        x ∉ Icc ((σ.intervals 0).lo j s) ((σ.intervals 0).hi j s) := by
  have : CompactSpace (Canon.TopologicalSimplex a.len) :=
    isCompact_iff_compactSpace.1 (isCompact_stdSimplex ℝ (Fin (a.len + 1)))
  let Z : Set ℝ := (fun p : Point 1 a.len => p.1.2 0) '' criticalPoints σ
  have hZ : IsClosed Z :=
    ((isCompact_criticalPoints σ).image (continuous_time.comp continuous_fst)).isClosed
  have hJZ : J.2 ∉ Z := by
    rintro ⟨p, hp, hpt⟩
    exact (isRegularTime_iff σ).1 (h.regular J hJ p.2 J.2 ⟨(S.lt J hJ).le, le_rfl⟩) p hp rfl hpt
  let L : Fin (k 0 + 1) → Set ℝ := fun j =>
    (σ.intervals 0).lo j '' {s | J.2 ≤ (σ.intervals 0).lo j s}
  have hL : ∀ j, IsClosed (L j) := fun j => ((isClosed_le continuous_const
    ((σ.intervals 0).continuous_lo j)).isCompact.image ((σ.intervals 0).continuous_lo j)).isClosed
  have hJL : ∀ j, J.2 ∉ L j := by
    rintro j ⟨s, -, hst⟩
    rcases h.hi_le_or_lt_lo hJ s j with h' | h'
    · exact ((σ.intervals 0).lo_lt_hi j s).not_ge (hst ▸ h')
    · exact h'.ne' hst
  filter_upwards [eventually_right_notMem hZ hJZ,
    eventually_all.2 fun j => eventually_right_notMem (hL j) (hJL j)] with r hrZ hrL x hx₁ hx₂
  refine ⟨fun s => (isRegularTime_iff σ).2 fun p hp _ hpt => hrZ x hx₁ hx₂ ⟨p, hp, hpt⟩,
    fun s j hlt hx => ?_⟩
  rcases h.hi_le_or_lt_lo hJ s j with h' | h'
  · exact (hx.2.trans h').not_gt hlt
  · exact hrL j _ h'.le (hx.1.trans hx₂) ⟨s, h'.le, rfl⟩

/-- The time on a compact piece goes on to the right over regular times. -/
theorem exists_mem_piece_Icc {s : Canon.TopologicalSimplex a.len}
    {U : Set (Canon.Bordism.Ambient 1)} (hU : IsOpen U) (hc : IsCompact (U ∩ memberAt σ s))
    {e : Canon.Bordism.Ambient 1} (he : e ∈ U ∩ memberAt σ s) {c d : ℝ} (hec : e.2 0 ≤ c)
    (hcd : c < d) (hreg : ∀ t ∈ Icc (e.2 0) d, IsRegularTime σ s t) :
    ∃ x ∈ U ∩ memberAt σ s, x.2 0 ∈ Icc c d := by
  obtain ⟨x, ⟨hx, hxI⟩, hmax⟩ := (hc.inter_right
    (isClosed_Icc.preimage continuous_time)).exists_isMaxOn
      ⟨e, he, show e.2 0 ∈ Icc (e.2 0) d from ⟨le_rfl, hec.trans hcd.le⟩⟩
      continuous_time.continuousOn
  refine ⟨x, hx, le_of_not_gt fun hlt => ?_, hxI.2⟩
  obtain ⟨⟨y, ⟨⟨hyU, hyd⟩, hyM⟩, hxy⟩, -⟩ := exists_gt_and_lt_of_surjects σ hx.2
    (hreg _ hxI x hx.2 rfl)
    (U := U ∩ (fun e : Canon.Bordism.Ambient 1 => e.2 0) ⁻¹' Iio d)
    ((hU.inter (isOpen_Iio.preimage continuous_time)).mem_nhds ⟨hx.1, hlt.trans hcd⟩)
  exact hxy.not_ge (hmax ⟨⟨hyU, hyM⟩, hxI.1.trans hxy.le, (show y.2 0 < d from hyd).le⟩)

/-- For finitely many cut sets valid on a family there is a valid one whose union with each of
them is valid. -/
theorem exists_thickening (F : Finset CutSet) (hne : F.Nonempty)
    (hF : ∀ f ∈ F, IsValid f σ) :
    ∃ z : CutSet, IsValid z σ ∧
      ∀ f ∈ F, ∃ u : CutSet, u.cuts = f.cuts ∪ z.cuts ∧ IsValid u σ := by
  classical
  let U : Finset (ℝ × ℝ) := F.biUnion CutSet.cuts
  let B : Finset ℝ := U.image Prod.snd
  let E : Finset ℝ := B.filter fun b => ∀ J ∈ U, b < J.2 → b < J.1
  have hU : ∀ J ∈ U, ∃ f ∈ F, J ∈ f.cuts := fun J hJ => Finset.mem_biUnion.1 hJ
  have hend : ∀ b ∈ B, ∃ f ∈ F, ∃ J ∈ f.cuts, J.2 = b := fun b hb => by
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hb
    obtain ⟨f, hf, hJf⟩ := hU J hJ
    exact ⟨f, hf, J, hJf, rfl⟩
  have hrat : ∀ b ∈ B, b ∈ Set.range ((↑) : ℚ → ℝ) := fun b hb => by
    obtain ⟨f, -, J, hJ, rfl⟩ := hend b hb
    exact (f.rational J hJ).2
  have hev : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ b ∈ E,
      (∀ x, b ≤ x → x ≤ b + 2 * r → (∀ s, IsRegularTime σ s x) ∧ ∀ s j, b < x →
        x ∉ Icc ((σ.intervals 0).lo j s) ((σ.intervals 0).hi j s)) ∧
      (∀ J ∈ U, b < J.2 → b + 2 * r < J.1) ∧ ∀ b' ∈ E, b < b' → b + 2 * r < b' := by
    refine (E.finite_toSet.eventually_all).2 fun b hb => ?_
    obtain ⟨hbB, hbE⟩ := Finset.mem_filter.1 hb
    obtain ⟨f, hf, J, hJ, rfl⟩ := hend b hbB
    refine ((hF f hf).eventually_right hJ).and
      (((U.finite_toSet.eventually_all).2 fun J' hJ' => ?_).and
        ((E.finite_toSet.eventually_all).2 fun b' _ => ?_))
    · by_cases h : J.2 < J'.2
      · exact ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually
          (gt_mem_nhds (by simpa using hbE J' hJ' h))).mono fun _ hr _ => hr
      · exact Eventually.of_forall fun _ h' => absurd h' h
    · by_cases h : J.2 < b'
      · exact ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.eventually
          (gt_mem_nhds (by simpa using h))).mono fun _ hr _ => hr
      · exact Eventually.of_forall fun _ h' => absurd h' h
  obtain ⟨ε, hε, hr⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨r, hr0, hrε⟩ := exists_rat_btwn hε
  replace hr := fun b hb => hr (show dist (r : ℝ) 0 < ε by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr0]; exact hrε) b hb
  let cuts : Finset (ℝ × ℝ) := E.image fun b => (b + r, b + 2 * r)
  have hcuts : ∀ J ∈ cuts, ∃ b ∈ E, J = (b + r, b + 2 * r) := fun J hJ => by
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hJ
    exact ⟨b, hb, rfl⟩
  have hmiss : ∀ J ∈ cuts, ∀ J' ∈ U, Disjoint (Icc J.1 J.2) (Icc J'.1 J'.2) := fun J hJ J' hJ' => by
    obtain ⟨b, hb, rfl⟩ := hcuts J hJ
    refine disjoint_left.2 fun x hx hx' => ?_
    rcases le_or_gt J'.2 b with h | h
    · linarith [hx.1, hx'.2]
    · linarith [(hr b hb).2.1 J' hJ' h, hx.2, hx'.1]
  have hpair : (cuts : Set (ℝ × ℝ)).PairwiseDisjoint fun J => Icc J.1 J.2 := by
    intro J hJ J' hJ' hne'
    obtain ⟨b, hb, rfl⟩ := hcuts J hJ
    obtain ⟨b', hb', rfl⟩ := hcuts J' hJ'
    refine disjoint_left.2 fun x hx hx' => ?_
    rcases lt_trichotomy b b' with h | h | h
    · linarith [(hr b hb).2.2 b' hb' h, hx.2, hx'.1]
    · exact hne' (by rw [h])
    · linarith [(hr b' hb').2.2 b hb h, hx'.2, hx.1]
  have hcrat : ∀ J ∈ cuts,
      J.1 ∈ Set.range ((↑) : ℚ → ℝ) ∧ J.2 ∈ Set.range ((↑) : ℚ → ℝ) := fun J hJ => by
    obtain ⟨b, hb, rfl⟩ := hcuts J hJ
    obtain ⟨q, rfl⟩ := hrat b (Finset.mem_filter.1 hb).1
    exact ⟨⟨q + r, by push_cast; ring⟩, q + 2 * r, by push_cast; ring⟩
  let z : CutSet := ⟨cuts, fun J hJ => by
    obtain ⟨b, -, rfl⟩ := hcuts J hJ
    change b + (r : ℝ) < b + 2 * r
    linarith, hpair, hcrat⟩
  have hz : IsValid z σ := by
    refine ⟨fun J hJ s j => Or.inr ?_, fun J hJ s t ht => ?_, fun s V hV hc hVne => ?_⟩
    · obtain ⟨b, hb, rfl⟩ := hcuts J hJ
      exact disjoint_left.2 fun x hx => ((hr b hb).1 x (by linarith [hx.1]) hx.2).2 s j
        (by linarith [hx.1])
    · obtain ⟨b, hb, rfl⟩ := hcuts J hJ
      exact ((hr b hb).1 t (by linarith [ht.1]) ht.2).1 s
    · obtain ⟨f, hf⟩ := hne
      obtain ⟨J, hJ, e, he, heJ⟩ := (hF f hf).meets s V hV hc hVne
      have hJU : J ∈ U := Finset.mem_biUnion.2 ⟨f, hf, hJ⟩
      -- the end of the connected union of cuts containing the time of the point
      let R : Finset ℝ := B.filter fun b => e.2 0 ≤ b ∧ ∀ x ∈ Icc (e.2 0) b,
        ∃ J ∈ U, x ∈ Icc J.1 J.2
      have hR : R.Nonempty := ⟨J.2, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hJU, heJ.2,
        fun x hx => ⟨J, hJU, heJ.1.trans hx.1, hx.2⟩⟩⟩
      obtain ⟨hbB, heb, hcov⟩ := Finset.mem_filter.1 (R.max'_mem hR)
      set b := R.max' hR
      have hbE : b ∈ E := Finset.mem_filter.2 ⟨hbB, fun J' hJ' hlt => lt_of_not_ge fun hle => by
        have : J'.2 ∈ R := Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hJ',
          heb.trans hlt.le, fun x hx => (le_or_gt x b).elim (fun h => hcov x ⟨hx.1, h⟩)
            fun h => ⟨J', hJ', hle.trans h.le, hx.2⟩⟩
        exact (Finset.le_max' R _ this).not_gt hlt⟩
      have hreg : ∀ t ∈ Icc (e.2 0) (b + 2 * r), IsRegularTime σ s t := fun t ht => by
        rcases le_or_gt t b with h | h
        · obtain ⟨J', hJ', htJ⟩ := hcov t ⟨ht.1, h⟩
          obtain ⟨f', hf', hJf'⟩ := hU J' hJ'
          exact (hF f' hf').regular J' hJf' s t htJ
        · exact ((hr b hbE).1 t h.le ht.2).1 s
      obtain ⟨x, hx, hxI⟩ := exists_mem_piece_Icc hV hc he (c := b + r) (d := b + 2 * r)
        (by linarith) (by linarith) hreg
      exact ⟨_, Finset.mem_image_of_mem _ hbE, x, hx, hxI⟩
  refine ⟨z, hz, fun f hf => ?_⟩
  refine ⟨⟨f.cuts ∪ cuts, fun J hJ => (Finset.mem_union.1 hJ).elim (f.lt J) (z.lt J), ?_,
    fun J hJ => (Finset.mem_union.1 hJ).elim (f.rational J) (z.rational J)⟩, rfl,
    ⟨fun J hJ => (Finset.mem_union.1 hJ).elim ((hF f hf).eq_or_disjoint J) (hz.eq_or_disjoint J),
      fun J hJ => (Finset.mem_union.1 hJ).elim ((hF f hf).regular J) (hz.regular J),
      fun s V hV hc hVne => ?_⟩⟩
  · rw [Finset.coe_union, Set.pairwiseDisjoint_union]
    exact ⟨f.disjoint, hpair, fun J hJ J' hJ' _ =>
      (hmiss J' hJ' J (Finset.mem_biUnion.2 ⟨f, hf, hJ⟩)).symm⟩
  · obtain ⟨J, hJ, h⟩ := (hF f hf).meets s V hV hc hVne
    exact ⟨J, Finset.mem_union_left _ hJ, h⟩

end CobordismLow.DimensionOne
