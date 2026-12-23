import Canon.Lemmas.Tangle.LevelStraighten
import Canon.Lemmas.Tangle.MarkMove
import Canon.Lemmas.Tangle.MarkSum

/-!
# Marks at the points of a regular level

A point of a tangle on a regular level inside the box, counted from the left, carries a mark at
every nearby height, read as curls between the signs on its left and on its right. Hence marks
at finitely many points of one level are read, one above another, just above it.

## Main results

* `FiniteTypeFoundations.exists_marks_near`: one point.
* `FiniteTypeFoundations.exists_marks_at_cut`: the points of a cut.
-/

namespace FiniteTypeFoundations

open Set Filter TangleB
open Autonomous.WordCat (Slab)
open scoped Topology ContDiff

variable {a c : ℕ} {T : TangleB a c}

/-- A point of a regular level carries marks at all nearby heights, read as curls at its place
counted from the left. -/
theorem exists_marks_near {z₀ : ℝ} {l : List Bool} (hl : T.IsLevelWord 0 T.width z₀ l)
    (hz : 0 < z₀ ∧ z₀ < T.height) {κ : Fin a ⊕ Fin c} {t₀ : ℝ}
    (ht₀ : t₀ ∈ familyDomain (a := a) (c := c) κ) (hh : (T.comp κ t₀).2.2 = z₀) {i : ℕ}
    (hi : {q ∈ T.carrier | q.2.2 = z₀ ∧ q.1 < (T.comp κ t₀).1}.ncard = i) (n : ℤ) :
    ∃ ε > 0, ∀ ζ, |ζ - z₀| < ε → ∃ t, T.IsMarkAt 0 T.width ζ ⟨κ, t, n⟩
      (twistSlabs n (l.getD i false) (l.take i) (l.drop (i + 1))) := by
  have hjet := T.comp_mem_jets κ ht₀
  have hj : (T.comp κ t₀, deriv (T.comp κ) t₀) ∈ T.levelJets 0 T.width z₀ :=
    ⟨hjet, hh, (T.fst_mem_Ioo_of_mem_jets hjet).1, (T.fst_mem_Ioo_of_mem_jets hjet).2⟩
  obtain ⟨hclear, hstrand⟩ := hl
  obtain ⟨L, R, rfl, hL, hR⟩ := hstrand.split_of_mem hj
  have hlen : L.length = i := by
    obtain ⟨js, hm, hp, -, rfl⟩ := hL
    have hset : {q ∈ T.carrier | q.2.2 = z₀ ∧ q.1 < (T.comp κ t₀).1} =
        {q | q ∈ js.map Prod.fst} := by
      ext q
      simp only [mem_ofPred_eq, List.mem_map, carrier_eq_image_jets, mem_image]
      constructor
      · rintro ⟨⟨j, hj', rfl⟩, h1, h2⟩
        exact ⟨j, (hm j).2 ⟨hj', h1, (T.fst_mem_Ioo_of_mem_jets hj').1, h2⟩, rfl⟩
      · rintro ⟨j, hj', rfl⟩
        obtain ⟨h1, h2, -, h3⟩ := (hm j).1 hj'
        exact ⟨⟨j, h1, rfl⟩, h2, h3⟩
    rw [← hi, hset, ← List.coe_toFinset, ncard_coe_finset, List.toFinset_card_of_nodup,
      List.length_map, jetSigns, List.length_map]
    exact List.pairwise_map.2 (hp.imp fun hlt e => hlt.ne (congrArg Prod.fst e))
  subst hlen
  obtain ⟨js, hjs, hpw, hreg, -⟩ := hstrand
  have hv := hreg _ ((hjs _).2 hj)
  have hmark : T.IsMarkAt 0 T.width (T.comp κ t₀).2.2 ⟨κ, t₀, n⟩
      (twistSlabs n (decide ((deriv (T.comp κ) t₀).2.2 < 0)) L R) := by
    refine ⟨T.isClearLevel_zero_width _, ht₀, rfl, hj.2.2.1, hj.2.2.2, hv, fun j hj' hp => ?_,
      L, R, hh ▸ hL, hh ▸ hR, rfl⟩
    obtain ⟨hx, hz'⟩ := Prod.ext_iff.1 hp
    have hmem : j ∈ js := (hjs j).2 ⟨hj', hz'.trans hh, (T.fst_mem_Ioo_of_mem_jets hj').1,
      (T.fst_mem_Ioo_of_mem_jets hj').2⟩
    by_contra hne
    exact fst_ne_of_pairwise_fst_lt hpw hmem ((hjs _).2 hj)
      (fun e => hne (congrArg Prod.fst e)) hx
  have hint := T.mem_interior_familyDomain ht₀ (hh ▸ hz)
  have hev : ∀ᶠ t in 𝓝 t₀, T.IsMarkAt 0 T.width (T.comp κ t).2.2 ⟨κ, t, n⟩
      (twistSlabs n (decide ((deriv (T.comp κ) t₀).2.2 < 0)) L R) := by
    filter_upwards [hmark.eventually_param (hh ▸ hz), mem_interior_iff_mem_nhds.1 hint]
      with t h ht using h ht
  have hd : HasStrictDerivAt (fun t => (T.comp κ t).2.2) (deriv (T.comp κ) t₀).2.2 t₀ := by
    have h : ContDiff ℝ ∞ fun t => (T.comp κ t).2.2 := (T.comp_contDiff κ).snd.snd
    have e : deriv (fun t => (T.comp κ t).2.2) t₀ = (deriv (T.comp κ) t₀).2.2 :=
      (Curve.deriv_snd_snd (((T.comp_contDiff κ).differentiable (by simp)) t₀)).symm
    exact e ▸ h.contDiffAt.hasStrictDerivAt (by simp)
  have hnhds := Filter.image_mem_map (m := fun t => (T.comp κ t).2.2) hev
  rw [hd.map_nhds_eq hv, hh] at hnhds
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hnhds
  refine ⟨ε, hε, fun ζ hζ => ?_⟩
  obtain ⟨t, ht, rfl⟩ := hball (show ζ ∈ Metric.ball z₀ ε by rwa [Metric.mem_ball, Real.dist_eq])
  refine ⟨t, ?_⟩
  simpa [List.getD_eq_getElem?_getD] using ht

/-- **Marks at the points of a cut.** Above a window read with marks up to a regular level, marks
at points of this level are inserted one above another, below any height above the level. -/
theorem exists_marks_at_cut {X : Type*} (e : X → Fin a ⊕ Fin c) (i : X → ℕ) (N : X → ℤ)
    (xs : List X) {z₀ hi : ℝ} {l : List Bool} (hl : T.IsLevelWord 0 T.width z₀ l)
    (hz : 0 < z₀ ∧ z₀ < T.height) (hhi : z₀ < hi) {M : List (Mark a c)}
    {w : List (Slab RibbonCat.sig)} (hw : T.IsWordIn 0 T.width 0 z₀ M w)
    (hnd : M.Nodup) {lo : ℝ} (hlo : lo ≤ z₀) (hM : ∀ m ∈ M, lo ≤ m.height T ∧ m.height T < z₀)
    (hxs : ∀ x ∈ xs, ∃ t ∈ familyDomain (a := a) (c := c) (e x), (T.comp (e x) t).2.2 = z₀ ∧
      {q ∈ T.carrier | q.2.2 = z₀ ∧ q.1 < (T.comp (e x) t).1}.ncard = i x) :
    ∃ ζ M', z₀ < ζ ∧ ζ < hi ∧ (∀ z ∈ Icc z₀ ζ, T.IsLevelWord 0 T.width z l) ∧
      T.IsWordIn 0 T.width 0 ζ M' (w ++ xs.flatMap fun x =>
        twistSlabs (N x) (l.getD (i x) false) (l.take (i x)) (l.drop (i x + 1))) ∧
      M'.Nodup ∧ (∀ m ∈ M', lo ≤ m.height T ∧ m.height T < ζ) ∧
      ∀ κ, markSum M' κ =
        markSum M κ + (xs.map fun x => if e x = κ then N x else 0).sum := by
  obtain ⟨δ, ξ, hB, hband⟩ := hl.exists_isLevelBand hz
  -- one radius for all the points
  obtain ⟨ε, hε, hεx⟩ : ∃ ε > 0, ∀ x ∈ xs, ∀ ζ, |ζ - z₀| < ε → ∃ t, T.IsMarkAt 0 T.width ζ
      ⟨e x, t, N x⟩ (twistSlabs (N x) (l.getD (i x) false) (l.take (i x)) (l.drop (i x + 1))) := by
    clear hw hnd
    induction xs with
    | nil => exact ⟨1, one_pos, by simp⟩
    | cons x xs ih =>
      obtain ⟨ε₁, h₁, h⟩ := ih fun y hy => hxs y (List.mem_cons_of_mem _ hy)
      obtain ⟨t, ht, hh, hc⟩ := hxs x List.mem_cons_self
      obtain ⟨ε₂, h₂, h'⟩ := exists_marks_near hl hz ht hh hc (N x)
      refine ⟨min ε₁ ε₂, lt_min h₁ h₂, fun y hy ζ hζ => ?_⟩
      rcases List.mem_cons.1 hy with rfl | hy
      · exact h' ζ (hζ.trans_le (min_le_right _ _))
      · exact h y hy ζ (hζ.trans_le (min_le_left _ _))
  obtain ⟨top, htop, htop1, htop2, htop3⟩ : ∃ top, z₀ < top ∧ top ≤ z₀ + ε ∧ top ≤ z₀ + δ ∧
      top ≤ hi :=
    ⟨min (z₀ + ε) (min (z₀ + δ) hi), lt_min (by linarith) (lt_min (by linarith [hB.pos]) hhi),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hreg : ∀ z, z₀ ≤ z → z < top → T.IsLevelWord 0 T.width z l := fun z h1 h2 =>
    hband z (by rw [abs_of_nonneg (by linarith)]; linarith)
  -- the marks are inserted one above another
  have key : ∀ ys : List X, (∀ x ∈ ys, x ∈ xs) → ∀ (ζ : ℝ) (M : List (Mark a c))
      (w : List (Slab RibbonCat.sig)), z₀ ≤ ζ → ζ < top → T.IsWordIn 0 T.width 0 ζ M w →
      M.Nodup → (∀ m ∈ M, lo ≤ m.height T ∧ m.height T < ζ) →
      ∃ ζ' M', z₀ ≤ ζ' ∧ ζ' < top ∧
        T.IsWordIn 0 T.width 0 ζ' M' (w ++ ys.flatMap fun x =>
          twistSlabs (N x) (l.getD (i x) false) (l.take (i x)) (l.drop (i x + 1))) ∧
        M'.Nodup ∧ (∀ m ∈ M', lo ≤ m.height T ∧ m.height T < ζ') ∧
        ∀ κ, markSum M' κ =
          markSum M κ + (ys.map fun x => if e x = κ then N x else 0).sum := by
    intro ys
    induction ys with
    | nil => exact fun _ ζ M w h1 h2 h3 h4 h5 => ⟨ζ, M, h1, h2, by simpa, h4, h5, by simp⟩
    | cons x ys ih =>
      intro hys ζ M w h1 h2 h3 h4 h5
      obtain ⟨ζm, hζm, hζm'⟩ := exists_between h2
      obtain ⟨ζ', hζ', hζ''⟩ := exists_between hζm'
      obtain ⟨t, ht⟩ := hεx x (hys x List.mem_cons_self) ζm
        (by rw [abs_of_nonneg (by linarith)]; linarith)
      set m : Mark a c := ⟨e x, t, N x⟩
      have hm : m.height T = ζm := ht.2.2.1
      have hgap : ∀ u v, ζ ≤ u → v < top → T.IsWordIn 0 T.width u v M [] := fun u v hu hv =>
        isWordIn_nil fun z hz => ⟨⟨l, hreg z (by linarith [hz.1]) (by linarith [hz.2])⟩,
          fun m' hm' => ((h5 m' hm').2.trans_le (hu.trans hz.1)).ne⟩
      have hw' := IsWordIn.insert_mark (T := T) (m := m) (x₀ := 0) (x₁ := T.width) (a' := 0)
        (b' := ζ') (by rw [hm]; linarith [hz.1]) (by rw [hm]; exact hζ')
        (by rw [hm]; exact h3.append (hz.1.le.trans h1) hζm.le (hgap ζ ζm le_rfl hζm'))
        (by rw [hm]; exact hgap ζm ζ' hζm.le hζ'') (by rw [hm]; exact ht)
      obtain ⟨ζ₁, M', g1, g2, g3, g4, g5, g6⟩ := ih (fun y hy => hys y (List.mem_cons_of_mem _ hy))
        ζ' _ _ (by linarith) hζ'' hw'
        (List.nodup_cons.2 ⟨fun h => absurd (h5 m h).2 (by rw [hm]; linarith), h4⟩)
        (fun m' hm' => by
          rcases List.mem_cons.1 hm' with rfl | hm'
          · rw [hm]; exact ⟨by linarith, hζ'⟩
          · exact ⟨(h5 m' hm').1, by linarith [(h5 m' hm').2]⟩)
      refine ⟨ζ₁, M', g1, g2, ?_, g4, g5, fun κ => ?_⟩
      · simpa only [List.flatMap_cons, List.append_nil, List.append_assoc] using g3
      · rw [g6, markSum_cons, List.map_cons, List.sum_cons]
        ring
  obtain ⟨ζ', M', h1, h2, h3, h4, h5, h6⟩ := key xs (fun _ h => h) z₀ M w le_rfl htop hw hnd hM
  obtain ⟨ζ, hζ, hζ'⟩ := exists_between h2
  refine ⟨ζ, M', h1.trans_lt hζ, hζ'.trans_le htop3,
    fun z hz => hreg z hz.1 (hz.2.trans_lt hζ'), ?_, h4,
    fun m hm => ⟨(h5 m hm).1, (h5 m hm).2.trans hζ⟩, h6⟩
  have := h3.append (hz.1.le.trans h1) hζ.le (isWordIn_nil fun z hz =>
    ⟨⟨l, hreg z (h1.trans hz.1) (hz.2.trans_lt hζ')⟩,
      fun m hm => ((h5 m hm).2.trans_le hz.1).ne⟩)
  rwa [List.append_nil] at this

end FiniteTypeFoundations
