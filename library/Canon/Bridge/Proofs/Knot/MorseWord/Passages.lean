/-
Closed curves of a tangle with a word, run through the windows between regular levels.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.CircleWalk

/-!
# Passages of a drawn word

Between two regular levels around one node every point of a level starts or ends a piece of a
closed curve that stays between them; such a piece is directed into the window where it starts,
and only a piece through a crossing meets another point over its point of the plane.

## Main definitions

* `TangleB.IsLevelList`: the points of a regular level from left to right.

## Main results

* `Kontsevich.CutWalk.exists_isPassage_from`, `Kontsevich.CutWalk.exists_isPassage_through`
* `Kontsevich.CutWalk.exists_box_of_proj_eq`
-/

noncomputable section

open Set Filter Topology Autonomous.WordCat

namespace TangleB

variable {k : ℕ} {T : TangleB 0 k} {y : ℝ} {l : List Bool}
  {js : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))}

/-- The list of the points of a regular level with their velocities, from left to right, with
the directions `l`. -/
def IsLevelList (T : TangleB 0 k) (y : ℝ) (l : List Bool)
    (js : List ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ))) : Prop :=
  (∀ j, j ∈ js ↔ j ∈ T.levelJets 0 T.width y) ∧ js.Pairwise (fun j j' => j.1.1 < j'.1.1) ∧
    (∀ j ∈ js, j.2.2.2 ≠ 0) ∧ l = jetSigns js

theorem IsLevelWord.exists_isLevelList (h : T.IsLevelWord 0 T.width y l) :
    ∃ js, T.IsLevelList y l js :=
  h.2

theorem IsLevelList.isLevelWord (h : T.IsLevelList y l js) : T.IsLevelWord 0 T.width y l :=
  ⟨T.isClearLevel_zero_width y, ⟨js, h⟩⟩

theorem IsLevelList.length_eq (h : T.IsLevelList y l js) : js.length = l.length := by
  rw [h.2.2.2, jetSigns, List.length_map]

/-- A point of a level is on the closed curve at the height of the level, at its place, with its
direction. -/
theorem IsLevelList.exists_param (h : T.IsLevelList y l js) {i : ℕ} (hi : i < js.length) :
    ∃ κ τ, js[i] = (T.circle κ τ, deriv (T.circle κ) τ) ∧ T.circleHeight κ τ = y ∧
      Kontsevich.CutWalk.circlePlace T κ τ = i ∧
      (l[i]'(h.length_eq ▸ hi) = true ↔ (deriv (T.circle κ) τ).2.2 < 0) := by
  obtain ⟨hm, hp, -, rfl⟩ := h
  have hmem := (hm _).1 (List.getElem_mem hi)
  obtain ⟨κ, τ, e⟩ := Kontsevich.CutWalk.exists_circle_of_mem_jets hmem.1
  have hy : T.circleHeight κ τ = y := by
    have := hmem.2.1
    rwa [e] at this
  refine ⟨κ, τ, e, hy, ?_, by simp [jetSigns, e]⟩
  rw [Kontsevich.CutWalk.circlePlace, hy]
  have hset : T.levelJets 0 (T.circle κ τ).1 y = ↑(js.take i).toFinset := by
    ext j
    simp only [List.coe_toFinset, mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      have hj : j ∈ js :=
        (hm j).2 ⟨h1, h2, h3, h4.trans (T.circle_mem_openBox κ τ).2.1⟩
      obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hj
      rw [List.mem_take_iff_getElem]
      refine ⟨n, lt_min ?_ hn, rfl⟩
      by_contra hle
      rcases eq_or_lt_of_le (not_lt.1 hle) with heq | hlt
      · subst heq
        rw [e] at h4
        exact lt_irrefl _ h4
      · have := List.pairwise_iff_getElem.1 hp i n hi hn hlt
        rw [e] at this
        exact lt_asymm h4 this
    · intro hj
      obtain ⟨n, hn, rfl⟩ := List.mem_take_iff_getElem.1 hj
      obtain ⟨h1, h2, h3, -⟩ := (hm _).1 (List.getElem_mem (lt_min_iff.1 hn).2)
      refine ⟨h1, h2, h3, ?_⟩
      have := List.pairwise_iff_getElem.1 hp n i (lt_min_iff.1 hn).2 hi (lt_min_iff.1 hn).1
      rwa [e] at this
  rw [hset, ncard_coe_finset, List.toFinset_card_of_nodup
    ((hp.imp (S := fun a b => a ≠ b) fun hlt e' => hlt.ne (by rw [e'])).sublist
      (List.take_sublist _ _)), List.length_take, min_eq_left hi.le]

/-- Different places of a level hold different points. -/
theorem IsLevelList.ne_of_ne (h : T.IsLevelList y l js) {i i' : ℕ} (hi : i < js.length)
    (hi' : i' < js.length) (hne : i ≠ i') : js[i].1 ≠ js[i'].1 := by
  intro e
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (List.pairwise_iff_getElem.1 h.2.1 i i' hi hi' hlt).ne (by rw [e])
  · exact (List.pairwise_iff_getElem.1 h.2.1 i' i hi' hi hlt).ne (by rw [e])

/-- The point of a curve on a level is the point at its place. -/
theorem IsLevelList.getElem_circlePlace (h : T.IsLevelList y l js) {κ : Fin k} {τ : ℝ}
    (hy : T.circleHeight κ τ = y) :
    ∃ hi : Kontsevich.CutWalk.circlePlace T κ τ < js.length,
      js[Kontsevich.CutWalk.circlePlace T κ τ] = (T.circle κ τ, deriv (T.circle κ) τ) := by
  have hj := Kontsevich.CutWalk.jet_mem_levelJets T κ τ
  rw [hy] at hj
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem ((h.1 _).2 hj)
  obtain ⟨κ', τ', e', hy', hplace, -⟩ := h.exists_param hi
  have hc : T.circle κ' τ' = T.circle κ τ := congrArg Prod.fst (e'.symm.trans e)
  have hpl : Kontsevich.CutWalk.circlePlace T κ τ = i := by
    rw [← hplace, Kontsevich.CutWalk.circlePlace, Kontsevich.CutWalk.circlePlace, hy, hy', hc]
  subst hpl
  exact ⟨hi, e⟩

end TangleB

namespace Kontsevich.CutWalk

open TangleB

variable {k : ℕ} {T : TangleB 0 k} {κ : Fin k} {lo hi ζ t t' : ℝ} {s : Slab RibbonCat.sig}

/-- A curve that runs into a window at one of its sides passes the window from there. -/
theorem exists_isPassage_from (hlh : lo < hi)
    (h : (circleHeight T κ t = lo ∧ 0 < (deriv (T.circle κ) t).2.2) ∨
      (circleHeight T κ t = hi ∧ (deriv (T.circle κ) t).2.2 < 0)) :
    ∃ t', IsPassage T lo hi κ t t' := by
  have hc := (T.contDiff_circleHeight κ).continuous
  -- just after `t` the curve is strictly inside
  have hin : ∀ᶠ τ in 𝓝[>] t, lo < circleHeight T κ τ ∧ circleHeight T κ τ < hi := by
    have hsl := (hasDerivWithinAt_iff_tendsto_slope' (self_notMem_Ioi (a := t))).1
      ((hasDerivAt_circleHeight T κ t).hasDerivWithinAt (s := Ioi t))
    rcases h with ⟨e, hv⟩ | ⟨e, hv⟩
    · filter_upwards [hsl.eventually (eventually_gt_nhds hv), self_mem_nhdsWithin,
        (hc.tendsto' t lo e).eventually_lt_const hlh |>.filter_mono nhdsWithin_le_nhds]
        with τ hs hτ hlt
      refine ⟨?_, hlt⟩
      rw [slope_def_field, e] at hs
      by_contra hle
      exact absurd hs (not_lt.2 (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.2 (not_lt.1 hle)) (sub_nonneg.2 (le_of_lt hτ))))
    · filter_upwards [hsl.eventually (eventually_lt_nhds hv), self_mem_nhdsWithin,
        (hc.tendsto' t hi e).eventually_const_lt hlh |>.filter_mono nhdsWithin_le_nhds]
        with τ hs hτ hgt
      refine ⟨hgt, ?_⟩
      rw [slope_def_field, e] at hs
      by_contra hle
      exact absurd hs (not_lt.2 (div_nonneg
        (sub_nonneg.2 (not_lt.1 hle)) (sub_nonneg.2 (le_of_lt hτ))))
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hin
  let S := Ici δ ∩ circleHeight T κ ⁻¹' {lo, hi}
  have hδ1 : δ ≤ t + 1 := by
    by_contra hgt
    have := hsub ⟨lt_add_one t, not_le.1 hgt⟩
    rw [mem_ofPred_eq, T.circleHeight_periodic κ t] at this
    rcases h with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith [this.1, this.2]
  have hne : (S).Nonempty := ⟨t + 1, hδ1, by
    rw [mem_preimage, T.circleHeight_periodic κ t]
    exact h.elim (fun h => Or.inl h.1) fun h => Or.inr h.1⟩
  have hbdd : BddBelow S := ⟨δ, fun _ hτ => hτ.1⟩
  have hmem : sInf S ∈ S :=
    (isClosed_Ici.inter ((Set.toFinite _).isClosed.preimage hc)).csInf_mem hne hbdd
  have hfree : ∀ τ ∈ Ioo t (sInf S), circleHeight T κ τ ≠ lo ∧ circleHeight T κ τ ≠ hi := by
    intro τ hτ
    by_cases hτδ : τ < δ
    · have := hsub ⟨hτ.1, hτδ⟩
      exact ⟨this.1.ne', this.2.ne⟩
    · constructor <;> intro e <;>
        exact absurd (csInf_le hbdd ⟨not_lt.1 hτδ, by simp [mem_preimage, e]⟩) (not_le.2 hτ.2)
  have htt' : t < sInf S := hδ.trans_le hmem.1
  refine ⟨sInf S, htt', h.elim (fun h => Or.inl h.1) fun h => Or.inr h.1, hmem.2, fun τ hτ => ?_⟩
  obtain ⟨τ₀, hτ₀, hτ₀'⟩ := (Eventually.and (Ioo_mem_nhdsGT htt') hin).exists
  have key : ∀ b, b ∉ circleHeight T κ '' Ioo t (sInf S) →
      (circleHeight T κ τ₀ < b ↔ circleHeight T κ τ < b) := by
    intro b hb
    have ivt := (isPreconnected_Ioo (a := t) (b := sInf S)).image _ hc.continuousOn
    constructor <;> intro hlt <;> by_contra hge
    · exact hb (ivt.Icc_subset ⟨τ₀, hτ₀, rfl⟩ ⟨τ, hτ, rfl⟩ ⟨hlt.le, not_lt.1 hge⟩)
    · exact hb (ivt.Icc_subset ⟨τ, hτ, rfl⟩ ⟨τ₀, hτ₀, rfl⟩ ⟨hlt.le, not_lt.1 hge⟩)
  refine ⟨?_, (key hi fun ⟨u, hu, e⟩ => (hfree u hu).2 e).1 hτ₀'.2⟩
  by_contra hge
  have hlt := lt_of_le_of_ne (not_lt.1 hge) (hfree τ hτ).1
  exact absurd ((key lo fun ⟨u, hu, e⟩ => (hfree u hu).1 e).2 hlt) (not_lt.2 hτ₀'.1.le)

/-- A passage starts into the window and ends out of it. -/
theorem IsPassage.dir_ends (hp : IsPassage T lo hi κ t t')
    (hreg : ∀ y ∈ ({lo, hi} : Set ℝ), ∃ l, T.IsLevelWord 0 T.width y l) :
    ((circleHeight T κ t = lo → 0 < (deriv (T.circle κ) t).2.2) ∧
      (circleHeight T κ t = hi → (deriv (T.circle κ) t).2.2 < 0)) ∧
    (circleHeight T κ t' = lo → (deriv (T.circle κ) t').2.2 < 0) ∧
      (circleHeight T κ t' = hi → 0 < (deriv (T.circle κ) t').2.2) := by
  have hne : ∀ {u y}, circleHeight T κ u = y → y ∈ ({lo, hi} : Set ℝ) →
      (deriv (T.circle κ) u).2.2 ≠ 0 := fun e hy => by
    obtain ⟨l, hl⟩ := hreg _ hy
    exact vert_ne_zero_of_isLevelWord (e ▸ hl)
  have hev : ∀ {u}, ∀ f : ℝ, 0 < (deriv (T.circle κ) u).2.2 * f → ∀ᶠ τ in 𝓝 u, τ ≠ u →
      0 < (circleHeight T κ τ - circleHeight T κ u) * (f * (τ - u)) := fun {u} f hf =>
    eventually_mul_pos ((hasDerivAt_circleHeight T κ u).sub_const _)
      (by simpa using ((hasDerivAt_id u).sub_const u).const_mul f) (sub_self _) (by simp) hf
  have start : ∀ f : ℝ, 0 < (deriv (T.circle κ) t).2.2 * f →
      ∃ τ ∈ Ioo t t', 0 < (circleHeight T κ τ - circleHeight T κ t) * f := by
    intro f hf
    obtain ⟨τ, hτ, hτ'⟩ := (Eventually.and (Ioo_mem_nhdsGT hp.lt)
      ((hev f hf).filter_mono nhdsWithin_le_nhds)).exists
    have h := hτ' hτ.1.ne'
    rw [← mul_assoc] at h
    exact ⟨τ, hτ, (mul_pos_iff_of_pos_right (sub_pos.2 hτ.1)).1 h⟩
  have stop : ∀ f : ℝ, 0 < (deriv (T.circle κ) t').2.2 * f →
      ∃ τ ∈ Ioo t t', (circleHeight T κ τ - circleHeight T κ t') * f < 0 := by
    intro f hf
    obtain ⟨τ, hτ, hτ'⟩ := (Eventually.and (Ioo_mem_nhdsLT hp.lt)
      ((hev f hf).filter_mono nhdsWithin_le_nhds)).exists
    have h := hτ' hτ.2.ne
    rw [← mul_assoc] at h
    exact ⟨τ, hτ, neg_of_mul_pos_left h (sub_neg.2 hτ.2).le⟩
  refine ⟨⟨fun e => ?_, fun e => ?_⟩, fun e => ?_, fun e => ?_⟩
  · refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (hne e (Or.inl rfl)).symm
    obtain ⟨τ, hτ, hf⟩ := start (-1) (by linarith)
    linarith [(hp.inside τ hτ).1]
  · refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (hne e (Or.inr rfl))
    obtain ⟨τ, hτ, hf⟩ := start 1 (by linarith)
    linarith [(hp.inside τ hτ).2]
  · refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (hne e (Or.inl rfl))
    obtain ⟨τ, hτ, hf⟩ := stop 1 (by linarith)
    linarith [(hp.inside τ hτ).1]
  · refine lt_of_le_of_ne (not_lt.1 fun hlt => ?_) (hne e (Or.inr rfl)).symm
    obtain ⟨τ, hτ, hf⟩ := stop (-1) (by linarith)
    linarith [(hp.inside τ hτ).2]

/-- A regular point on the level of the node lies on a passage of the window. -/
theorem exists_isPassage_through {σ : ℝ} (hlo : lo < ζ) (hhi : ζ < hi)
    (hreg : ∀ z ∈ Icc lo hi, z ≠ ζ → ∃ l, T.IsLevelWord 0 T.width z l)
    (hz : circleHeight T κ σ = ζ) (hv : (deriv (T.circle κ) σ).2.2 ≠ 0) :
    ∃ t t', IsPassage T lo hi κ t t' ∧ σ ∈ Ioo t t' := by
  have hc := (T.contDiff_circleHeight κ).continuous
  have hper := T.circleHeight_periodic κ
  let S := circleHeight T κ ⁻¹' ({lo, hi} : Set ℝ)
  have hcl : IsClosed S := (Set.toFinite _).isClosed.preimage hc
  obtain ⟨r, hr⟩ : S.Nonempty := by
    by_contra hno
    have hno' : ∀ τ, circleHeight T κ τ ≠ lo ∧ circleHeight T κ τ ≠ hi := fun τ =>
      ⟨fun e => hno ⟨τ, Or.inl e⟩, fun e => hno ⟨τ, Or.inr e⟩⟩
    have hin : ∀ τ, circleHeight T κ τ ∈ Icc lo hi := by
      intro τ
      have ivt := isPreconnected_univ.image _ hc.continuousOn
      constructor <;> by_contra hlt
      · obtain ⟨u, -, e⟩ := ivt.Icc_subset ⟨τ, mem_univ _, rfl⟩ ⟨σ, mem_univ _, rfl⟩
          ⟨(not_le.1 hlt).le, hz ▸ hlo.le⟩
        exact (hno' u).1 e
      · obtain ⟨u, -, e⟩ := ivt.Icc_subset ⟨σ, mem_univ _, rfl⟩ ⟨τ, mem_univ _, rfl⟩
          ⟨hz ▸ hhi.le, (not_le.1 hlt).le⟩
        exact (hno' u).2 e
    have hcrit : ∀ r, deriv (circleHeight T κ) r = 0 → circleHeight T κ r = ζ := by
      intro r h0
      by_contra hne
      obtain ⟨l, hl⟩ := hreg _ (hin r) hne
      rw [(hasDerivAt_circleHeight T κ r).deriv] at h0
      exact vert_ne_zero_of_isLevelWord hl h0
    obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := σ) (b := σ + 1)).exists_isMaxOn
      (nonempty_Icc.2 (by linarith)) hc.continuousOn
    obtain ⟨b, -, hb⟩ := (isCompact_Icc (a := σ) (b := σ + 1)).exists_isMinOn
      (nonempty_Icc.2 (by linarith)) hc.continuousOn
    have hall : ∀ τ, circleHeight T κ τ ≤ circleHeight T κ a ∧
        circleHeight T κ b ≤ circleHeight T κ τ := fun τ => by
      obtain ⟨u, hu, e⟩ := hper.exists_mem_Ico zero_lt_one τ σ
      rw [e]
      exact ⟨ha (Ico_subset_Icc_self hu), hb (Ico_subset_Icc_self hu)⟩
    have hza := hcrit a (IsLocalMax.deriv_eq_zero (Eventually.of_forall fun τ => (hall τ).1))
    have hzb := hcrit b (IsLocalMin.deriv_eq_zero (Eventually.of_forall fun τ => (hall τ).2))
    refine hv (IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall fun τ => ?_)
      (hasDerivAt_circleHeight T κ σ))
    rw [hz, ← hza]
    exact (hall τ).1
  have hshift : ∀ n : ℤ, r + n ∈ S := fun n => by
    have := (hper.int_mul n) r
    rw [mul_one] at this
    show circleHeight T κ (r + n) ∈ ({lo, hi} : Set ℝ)
    rwa [this]
  have hσ : σ ∉ S := by
    rintro (e | e) <;> linarith [e.symm.trans hz]
  set A := S ∩ Iic σ
  set B := S ∩ Ici σ
  have hA : A.Nonempty := ⟨r + ⌊σ - r⌋, hshift _, by
    show r + (⌊σ - r⌋ : ℝ) ≤ σ; linarith [Int.floor_le (σ - r)]⟩
  have hB : B.Nonempty := ⟨r + ⌈σ - r⌉, hshift _, by
    show σ ≤ r + (⌈σ - r⌉ : ℝ); linarith [Int.le_ceil (σ - r)]⟩
  have ha := (hcl.inter isClosed_Iic).csSup_mem hA ⟨σ, fun _ h => h.2⟩
  have hb := (hcl.inter isClosed_Ici).csInf_mem hB ⟨σ, fun _ h => h.2⟩
  have hlt : sSup A < σ := lt_of_le_of_ne ha.2 fun e => hσ (e ▸ ha.1)
  have hgt : σ < sInf B := lt_of_le_of_ne hb.2 fun e => hσ (e ▸ hb.1)
  refine ⟨sSup A, sInf B, ⟨hlt.trans hgt, ha.1, hb.1, fun τ hτ => ?_⟩, hlt, hgt⟩
  have hfree : ∀ u ∈ Ioo (sSup A) (sInf B), u ∉ S := fun u hu hS => by
    rcases le_total u σ with h | h
    · exact hu.1.not_ge (le_csSup ⟨σ, fun _ h => h.2⟩ ⟨hS, h⟩)
    · exact hu.2.not_ge (csInf_le ⟨σ, fun _ h => h.2⟩ ⟨hS, h⟩)
  have ivt := (isPreconnected_Ioo (a := sSup A) (b := sInf B)).image _ hc.continuousOn
  constructor <;> by_contra hle
  · obtain ⟨u, hu, e⟩ := ivt.Icc_subset ⟨τ, hτ, rfl⟩ ⟨σ, ⟨hlt, hgt⟩, rfl⟩
      ⟨not_lt.1 hle, hz ▸ hlo.le⟩
    exact hfree u hu (Or.inl e)
  · obtain ⟨u, hu, e⟩ := ivt.Icc_subset ⟨σ, ⟨hlt, hgt⟩, rfl⟩ ⟨τ, hτ, rfl⟩
      ⟨hz ▸ hhi.le, not_lt.1 hle⟩
    exact hfree u hu (Or.inr e)

/-- Two points of a window over one point of the plane lie at a crossing. -/
theorem exists_box_of_proj_eq (hlay : T.IsLayerAt 0 T.width ζ s)
    (hreg : ∀ z ∈ Icc lo hi, z ≠ ζ → ∃ l, T.IsLevelWord 0 T.width z l) {κ' : Fin k} {τ τ' : ℝ}
    (hz : circleHeight T κ τ ∈ Icc lo hi) (hne : T.circle κ' τ' ≠ T.circle κ τ)
    (hproj : proj (T.circle κ' τ') = proj (T.circle κ τ)) :
    ∃ b x, s.gen = .box b ∧ circleHeight T κ τ = ζ ∧ T.IsNode (x, ζ) s.gen ∧
      proj (T.circle κ τ) = (x, ζ) := by
  have hz' : circleHeight T κ' τ' = circleHeight T κ τ :=
    (congrArg Prod.snd hproj : (proj (T.circle κ' τ')).2 = (proj (T.circle κ τ)).2)
  have hx' : (T.circle κ' τ').1 = (T.circle κ τ).1 :=
    (congrArg Prod.fst hproj : (proj (T.circle κ' τ')).1 = (proj (T.circle κ τ)).1)
  have hj := jet_mem_levelJets T κ τ
  have hj' := jet_mem_levelJets T κ' τ'
  rw [hz'] at hj'
  have hne' : (T.circle κ' τ', deriv (T.circle κ') τ') ≠ (T.circle κ τ, deriv (T.circle κ) τ) :=
    fun e => hne (congrArg Prod.fst e)
  have hy : circleHeight T κ τ = ζ := by
    by_contra hy
    obtain ⟨l, -, js, hm, hp, -⟩ := hreg _ hz hy
    exact fst_ne_of_pairwise_fst_lt hp ((hm _).2 hj') ((hm _).2 hj) hne' hx'
  rw [hy] at hj hj'
  obtain ⟨x, -, -, -, -, -, -, hn, hL, hR, -⟩ := hlay.exists_windows
  have hxx : (T.circle κ τ).1 = x := by
    rcases lt_trichotomy (T.circle κ τ).1 x with hlt | heq | hgt
    · obtain ⟨js, hm, hpw, -⟩ := hL
      exact absurd hx' (fst_ne_of_pairwise_fst_lt hpw
        ((hm _).2 ⟨hj'.1, hj'.2.1, hj'.2.2.1, hx'.trans_lt hlt⟩)
        ((hm _).2 ⟨hj.1, hj.2.1, hj.2.2.1, hlt⟩) hne')
    · exact heq
    · obtain ⟨js, hm, hpw, -⟩ := hR
      exact absurd hx' (fst_ne_of_pairwise_fst_lt hpw
        ((hm _).2 ⟨hj'.1, hj'.2.1, hgt.trans_eq hx'.symm, hj'.2.2.2⟩)
        ((hm _).2 ⟨hj.1, hj.2.1, hgt, hj.2.2.2⟩) hne')
  have hq : proj (T.circle κ τ) = (x, ζ) := Prod.ext hxx hy
  cases hg : s.gen with
  | box b => exact ⟨b, x, rfl, hy, hg ▸ hn, hq⟩
  | cup b | cap b =>
    rw [hg] at hn
    obtain ⟨κ'', u, -, -, -, -, -, -, hall⟩ := hn
    exact absurd ((hall _ hj'.1 (hproj.trans hq)).trans (hall _ hj.1 hq).symm) hne

end Kontsevich.CutWalk

end
