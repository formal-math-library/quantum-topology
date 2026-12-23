/-
Common duals of the curves in the squares and hexagons of disjoint replacements.
-/
import Canon.Bridge.Proofs.Surface.CutSystem.Curves
import Canon.Bridge.Proofs.Surface.CutSystem.Parity
import Canon.Bridge.Proofs.Surface.CutSystem.Reduce
import Canon.Bridge.Proofs.Surface.CutSystem.Resolution
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.CommonDual
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Dual
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.MeetsOnce

/-!
# Common duals

Curves crossing prescribed curves of a configuration once and missing the others, found by surgery
up to replacing some of the prescribed curves by curves of the same classes.

## Main results

* `Canon.exists_parallel_curve`
* `Canon.exists_duals_three`
* `Canon.exists_duals_square`
* `Canon.exists_duals_hexagon`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- A nearby parallel crosses given curves as the curve does, is transverse to others and avoids
given points. -/
theorem exists_parallel_curve (o : ManifoldOrientation (𝓡 2) F) {V : Set F} (hV : IsOpen V)
    {c : SimpleClosedCurve (𝓡 2) F} (hc : c.range ⊆ V) {ι κ : Type*} [Finite ι] [Finite κ]
    {g : ι → SimpleClosedCurve (𝓡 2) F} (hg : ∀ i, c.IsTransverse (g i))
    (G : κ → SimpleClosedCurve (𝓡 2) F) {P : Set F} (hP : P.Finite) :
    ∃ c' : SimpleClosedCurve (𝓡 2) F, c'.range ⊆ V ∧ c'.curveClass = c.curveClass ∧
      Disjoint c.range c'.range ∧ Disjoint P c'.range ∧ (∀ k, c'.IsTransverse (G k)) ∧
      ∀ i, c'.IsTransverse (g i) ∧
        (c'.range ∩ (g i).range).ncard = (c.range ∩ (g i).range).ncard := by
  obtain ⟨f, hf, rfl, hfV⟩ := exists_annularBand_subset o hV hc
  obtain ⟨δ, hδ, hev⟩ := Metric.eventually_nhds_iff.1
    (eventually_all.2 fun i => hf.eventually_ncard_eq o (hg i))
  obtain ⟨s, hsI, hsP, hsG⟩ := hf.exists_isTransverse_parallel G hδ (hP.image (bandHeight f))
  obtain ⟨h, hh, hm⟩ := exists_isIsotopicToIdIn_parallel o hV hf hfV 0 s
  refine ⟨hf.parallel s, (range_subset_iff.2 fun t => ⟨(t, s), rfl⟩ :
    (hf.parallel s).range ⊆ range f).trans hfV, (SimpleClosedCurve.curveClass_eq_of_image
      hh.isCompactlyIsotopicToId ?_).symm, hf.disjoint_parallel hsI.1.ne,
    disjoint_left.2 fun z hz hzs => hsP ⟨z, hz, (hf.mem_range_parallel_iff.1 hzs).2⟩, hsG,
    fun i => hev (by rw [Real.dist_eq, sub_zero, abs_of_pos hsI.1]; exact hsI.2) i⟩
  rw [SimpleClosedCurve.range, SimpleClosedCurve.range, ← range_comp]
  exact congrArg Set.range (funext hm)

/-- If two curves separate only together, a curve crossing the first once and the second at most
twice crosses it once. -/
theorem meetsOnce_of_separating (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a b g : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (hb : b.range ⊆ U)
    (hab : Disjoint a.range b.range) (hna : IsPreconnected (U \ a.range))
    (hnb : IsPreconnected (U \ b.range)) (hsep : ¬ IsPreconnected ((U \ a.range) \ b.range))
    (hg : g.range ⊆ U) (hga : g.MeetsOnce a) (hgb : g.IsTransverse b)
    (h2 : (g.range ∩ b.range).ncard ≤ 2) : g.MeetsOnce b := by
  obtain ⟨r, hr⟩ := even_ncard_add_of_separating o hU ha hb hab hna hnb hsep hg hga.1.symm hgb.symm
  rw [inter_comm a.range, hga.2, inter_comm b.range] at hr
  exact ⟨hgb, by omega⟩

/-- If two curves separate only together, a curve missing the first which crosses the second at
most once misses it. -/
theorem disjoint_of_separating (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a b g : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (hb : b.range ⊆ U)
    (hab : Disjoint a.range b.range) (hna : IsPreconnected (U \ a.range))
    (hnb : IsPreconnected (U \ b.range)) (hsep : ¬ IsPreconnected ((U \ a.range) \ b.range))
    (hg : g.range ⊆ U) (hga : Disjoint g.range a.range) (hgb : g.IsTransverse b)
    (h1 : (g.range ∩ b.range).ncard ≤ 1) : Disjoint g.range b.range := by
  obtain ⟨r, hr⟩ := even_ncard_add_of_separating o hU ha hb hab hna hnb hsep hg
    (SimpleClosedCurve.isTransverse_of_disjoint hga.symm) hgb.symm
  rw [inter_comm a.range, hga.inter_eq, ncard_empty, inter_comm b.range] at hr
  exact disjoint_iff_inter_eq_empty.2 ((ncard_eq_zero (finite_inter_range o hgb)).1 (by omega))

omit [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A curve disjoint from another has no point of it, as a count. -/
private theorem ncard_inter_eq_zero {a b : SimpleClosedCurve (𝓡 2) F}
    (h : Disjoint a.range b.range) : (a.range ∩ b.range).ncard = 0 := by
  rw [h.inter_eq, ncard_empty]

/-- A set with at most one point, given by its count. -/
private theorem subsingleton_inter (o : ManifoldOrientation (𝓡 2) F)
    {a b : SimpleClosedCurve (𝓡 2) F} (ht : a.IsTransverse b)
    (h : (a.range ∩ b.range).ncard ≤ 1) :
    (a.range ∩ ⋃ _ : Unit, b.range).Subsingleton := by
  rw [iUnion_const]
  exact fun y hy z hz => (ncard_le_one (finite_inter_range o ht)).1 h y hy z hz

omit [T2Space F] in
/-- Removing one curve fewer keeps the rest connected. -/
private theorem isPreconnected_diff_diff_of_three {W : Set F} (hW : IsOpen W)
    (a b c : SimpleClosedCurve (𝓡 2) F)
    (h : IsPreconnected (((W \ a.range) \ b.range) \ c.range)) :
    IsPreconnected ((W \ a.range) \ b.range) := by
  have hu : (⋃ i : Fin 3, (![a, b, c] i).range) = a.range ∪ b.range ∪ c.range := by
    ext z
    simp [Fin.exists_fin_succ, or_assoc]
  rw [Set.sdiff_sdiff] at h ⊢
  rw [Set.sdiff_sdiff] at h
  rw [← union_assoc, ← hu] at h
  exact isPreconnected_diff_of_subset_curves hW ![a, b, c] h (hu ▸ subset_union_left)

/-- A curve not separating with one of a pair crossing once has a dual missing both. -/
theorem exists_dual_avoiding_pair (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a e c : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U \ c.range) (he : e.range ⊆ U \ c.range)
    (hc : c.range ⊆ U) (hae : a.MeetsOnce e) (hn : IsPreconnected ((U \ c.range) \ a.range)) :
    ∃ f : SimpleClosedCurve (𝓡 2) F, f.range ⊆ (U \ a.range) \ e.range ∧ f.MeetsOnce c := by
  obtain ⟨ha, hac⟩ := subset_sdiff.1 ha
  obtain ⟨he, hec⟩ := subset_sdiff.1 he
  have hn' : IsPreconnected ((((U \ a.range) \ e.range)) \ c.range) := by
    have := isPreconnected_diff_diff_of_meetsOnce o (hU.sdiff c.isCompact_range.isClosed)
      (subset_sdiff.2 ⟨ha, hac⟩) (subset_sdiff.2 ⟨he, hec⟩) hae.1 hae.2 hn
    simpa only [Set.sdiff_sdiff, union_assoc, union_comm, union_left_comm] using this
  obtain ⟨f, hf, hcf, hcf1⟩ := exists_dual o
    ((hU.sdiff a.isCompact_range.isClosed).sdiff e.isCompact_range.isClosed)
    (subset_sdiff.2 ⟨subset_sdiff.2 ⟨hc, hac.symm⟩, hec.symm⟩) hn'
  exact ⟨f, hf, SimpleClosedCurve.MeetsOnce.symm ⟨hcf, hcf1⟩⟩

/-- Of three disjoint curves of which the first separates with each other one, all are crossed
once by one curve, up to replacing the third by a curve of its class. -/
theorem exists_duals_three (o : ManifoldOrientation (𝓡 2) F) {U : Set F} (hU : IsOpen U)
    {a b c : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ U) (hb : b.range ⊆ U) (hc : c.range ⊆ U)
    (hab : Disjoint a.range b.range) (hac : Disjoint a.range c.range)
    (hbc : Disjoint b.range c.range) (hna : IsPreconnected (U \ a.range))
    (hnb : IsPreconnected (U \ b.range)) (hnc : IsPreconnected (U \ c.range))
    (hsab : ¬ IsPreconnected ((U \ a.range) \ b.range))
    (hsac : ¬ IsPreconnected ((U \ a.range) \ c.range)) :
    ∃ c' d : SimpleClosedCurve (𝓡 2) F, c'.range ⊆ U ∧ c'.curveClass = c.curveClass ∧
      Disjoint a.range c'.range ∧ Disjoint b.range c'.range ∧ d.range ⊆ U ∧
      d.MeetsOnce a ∧ d.MeetsOnce b ∧ d.MeetsOnce c' := by
  obtain ⟨e, heU, hae, hae1⟩ := exists_dual o hU ha hna
  obtain ⟨d, hdU, hda, hda1, hdb, hdb1⟩ := exists_meetsOnce_both o hU hU Subset.rfl ha heU
    hae.symm (by rw [inter_comm, hae1]) b hb hab hnb (by rwa [Set.sdiff_sdiff_comm])
  set O := (U \ a.range) \ b.range
  have hO : IsOpen O := (hU.sdiff a.isCompact_range.isClosed).sdiff b.isCompact_range.isClosed
  obtain ⟨h, c', d', hh, him, hc', hd'U, hd'a, hd'g, -, hd'c, hd'c1, -, -, -⟩ :=
    exists_parallel_reduce o (g := fun _ : Unit => b) (E := fun i : Empty => i.elim) hU hO
      (sdiff_subset.trans sdiff_subset) hdU
      (subset_sdiff.2 ⟨subset_sdiff.2 ⟨hc, hac.symm⟩, hbc.symm⟩) ⟨hda, hda1⟩
      (SimpleClosedCurve.isTransverse_of_disjoint hac.symm)
      (by rw [ncard_inter_eq_zero hac.symm]; exact zero_le_one) (fun _ => hdb)
      (fun _ => disjoint_sdiff_right) (fun j => j.elim) (fun j => j.elim) (by simp)
  obtain ⟨hc'U, hbc'⟩ := subset_sdiff.1 hc'
  obtain ⟨hc'U, hac'⟩ := subset_sdiff.1 hc'U
  have hnc' : IsPreconnected (U \ c'.range) := by
    rwa [← him, hh.isPreconnected_diff_iff (sdiff_subset.trans sdiff_subset)]
  have hsac' : ¬ IsPreconnected ((U \ a.range) \ c'.range) := by
    rwa [← him, hh.isPreconnected_diff_iff sdiff_subset]
  exact ⟨c', d', hc'U,
    (SimpleClosedCurve.curveClass_eq_of_image hh.isCompactlyIsotopicToId him).symm, hac'.symm,
    hbc'.symm, hd'U, hd'a,
    meetsOnce_of_separating o hU ha hb hab hna hnb hsab hd'U hd'a (hd'g ()).1
      ((hd'g ()).2.trans (by omega)),
    meetsOnce_of_separating o hU ha hc'U hac'.symm hna hnc' hsac' hd'U hd'a hd'c
      (hd'c1.trans one_le_two)⟩

/-- Disjoint pairs which separate, two in each place of a pair of places, have disjoint common
duals, one of each pair missing the other pair, up to replacing a curve of each pair by one of its
class. -/
theorem exists_duals_square (o : ManifoldOrientation (𝓡 2) F) {W : Set F} (hW : IsOpen W)
    {a b c e : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ W) (hb : b.range ⊆ W) (hc : c.range ⊆ W)
    (he : e.range ⊆ W) (hab : Disjoint a.range b.range) (hac : Disjoint a.range c.range)
    (hae : Disjoint a.range e.range) (hbc : Disjoint b.range c.range)
    (hbe : Disjoint b.range e.range) (hce : Disjoint c.range e.range)
    (hna : IsPreconnected (W \ a.range)) (hnb : IsPreconnected (W \ b.range))
    (hnc : IsPreconnected (W \ c.range)) (hne : IsPreconnected (W \ e.range))
    (hnac : IsPreconnected ((W \ a.range) \ c.range))
    (hnbc : IsPreconnected ((W \ b.range) \ c.range))
    (hnae : IsPreconnected ((W \ a.range) \ e.range))
    (hsab : ¬ IsPreconnected ((W \ a.range) \ b.range))
    (hsce : ¬ IsPreconnected ((W \ c.range) \ e.range)) :
    ∃ b' e' d f : SimpleClosedCurve (𝓡 2) F, b'.range ⊆ W ∧ e'.range ⊆ W ∧
      b'.curveClass = b.curveClass ∧ e'.curveClass = e.curveClass ∧
      Disjoint a.range b'.range ∧ Disjoint c.range e'.range ∧ Disjoint a.range e'.range ∧
      Disjoint b'.range c.range ∧ Disjoint b'.range e'.range ∧
      d.range ⊆ W ∧ d.MeetsOnce a ∧ d.MeetsOnce b' ∧ Disjoint d.range c.range ∧
      Disjoint d.range e'.range ∧ f.range ⊆ W ∧ f.MeetsOnce c ∧ f.MeetsOnce e' ∧
      Disjoint f.range a.range ∧ Disjoint f.range b'.range ∧ Disjoint d.range f.range := by
  have hUc : IsOpen (W \ c.range) := hW.sdiff c.isCompact_range.isClosed
  have hUa : IsOpen (W \ a.range) := hW.sdiff a.isCompact_range.isClosed
  -- a dual of the first pair, missing the second
  have haC : a.range ⊆ W \ c.range := subset_sdiff.2 ⟨ha, hac⟩
  have hbC : b.range ⊆ W \ c.range := subset_sdiff.2 ⟨hb, hbc⟩
  obtain ⟨d₀, hd₀, had₀, had₀1⟩ := exists_dual o hUc haC (by rwa [Set.sdiff_sdiff_comm])
  obtain ⟨d₁, hd₁, hd₁a, hd₁a1, hd₁b, hd₁b1⟩ := exists_meetsOnce_both o hUc hUc Subset.rfl haC hd₀
    had₀.symm (by rw [inter_comm, had₀1]) b hbC hab (by rwa [Set.sdiff_sdiff_comm]) fun hp =>
      hsab <| isPreconnected_diff_diff_of_three hW a b c <| by
        simpa only [Set.sdiff_sdiff, union_assoc, union_comm, union_left_comm] using hp
  set O₁ := ((W \ c.range) \ a.range) \ b.range
  obtain ⟨h₁, e', d, hh₁, him₁, he', hd, hda, hdg, -, hde, hde1, -, -, -⟩ :=
    exists_parallel_reduce o (g := fun _ : Unit => b) (E := fun i : Empty => i.elim) (O := O₁) hUc
      ((hUc.sdiff a.isCompact_range.isClosed).sdiff b.isCompact_range.isClosed)
      (sdiff_subset.trans sdiff_subset) hd₁
      (subset_sdiff.2 ⟨subset_sdiff.2 ⟨subset_sdiff.2 ⟨he, hce.symm⟩, hae.symm⟩, hbe.symm⟩)
      ⟨hd₁a, hd₁a1⟩ (SimpleClosedCurve.isTransverse_of_disjoint hae.symm)
      (by rw [ncard_inter_eq_zero hae.symm]; exact zero_le_one) (fun _ => hd₁b)
      (fun _ => disjoint_sdiff_right) (fun j => j.elim) (fun j => j.elim) (by simp)
  obtain ⟨he'', hbe'⟩ := subset_sdiff.1 he'
  obtain ⟨he'', hae'⟩ := subset_sdiff.1 he''
  obtain ⟨he'W, hce'⟩ := subset_sdiff.1 he''
  obtain ⟨hdW, hdc⟩ := subset_sdiff.1 hd
  have hne' : IsPreconnected (W \ e'.range) := by
    rwa [← him₁, hh₁.isPreconnected_diff_iff (sdiff_subset.trans (sdiff_subset.trans sdiff_subset))]
  have hsce' : ¬ IsPreconnected ((W \ c.range) \ e'.range) := by
    rwa [← him₁, hh₁.isPreconnected_diff_iff (sdiff_subset.trans sdiff_subset)]
  have hnae' : IsPreconnected ((W \ a.range) \ e'.range) := by
    rwa [← him₁, hh₁.isPreconnected_diff_iff
      (show O₁ ⊆ W \ a.range from fun z hz => ⟨hz.1.1.1, hz.1.2⟩)]
  have hde' : Disjoint d.range e'.range :=
    disjoint_of_separating o hW hc he'W hce'.symm hnc hne' hsce' hdW hdc hde hde1
  -- a dual of the second pair, missing the first and the first dual
  set V := (W \ a.range) \ d.range
  have hcV : c.range ⊆ V := subset_sdiff.2 ⟨subset_sdiff.2 ⟨hc, hac.symm⟩, hdc.symm⟩
  have he'V : e'.range ⊆ V := subset_sdiff.2 ⟨subset_sdiff.2 ⟨he'W, hae'⟩, hde'.symm⟩
  obtain ⟨f₀, hf₀, hf₀c⟩ := exists_dual_avoiding_pair o hW (subset_sdiff.2 ⟨ha, hac⟩)
    (subset_sdiff.2 ⟨hdW, hdc⟩) hc hda.symm (by rwa [Set.sdiff_sdiff_comm])
  obtain ⟨f₁, hf₁, hf₁c, hf₁c1, hf₁e, hf₁e1⟩ := exists_meetsOnce_both o hUa
    (hUa.sdiff d.isCompact_range.isClosed) sdiff_subset hcV hf₀ hf₀c.1 hf₀c.2 e' he'V hce'.symm
    hnae' fun hp => hsce' <| isPreconnected_diff_diff_of_three hW c e' a <| by
      simpa only [Set.sdiff_sdiff, union_assoc, union_comm, union_left_comm] using hp
  set O₂ := ((W \ a.range) \ c.range) \ e'.range
  obtain ⟨hf₁a, hf₁d⟩ := subset_sdiff.1 hf₁
  obtain ⟨h₂, b', f, hh₂, him₂, hb', hfU, hfc, hfg, hfd, hfb, hfb1, -, -, hdb'⟩ :=
    exists_parallel_reduce o (g := fun _ : Unit => e') (E := fun _ : Unit => d) (O := O₂) hUa
      ((hUa.sdiff c.isCompact_range.isClosed).sdiff e'.isCompact_range.isClosed)
      (sdiff_subset.trans sdiff_subset) hf₁a
      (subset_sdiff.2 ⟨subset_sdiff.2 ⟨subset_sdiff.2 ⟨hb, hab.symm⟩, hbc⟩, hbe'.symm⟩)
      ⟨hf₁c, hf₁c1⟩ (SimpleClosedCurve.isTransverse_of_disjoint hbc)
      (by rw [ncard_inter_eq_zero hbc]; exact zero_le_one) (fun _ => hf₁e)
      (fun _ => disjoint_sdiff_right) (fun _ => hf₁d) (fun _ => (hdg ()).1.symm)
      (subsingleton_inter o (hdg ()).1.symm (by
        rw [inter_comm]; exact (hdg ()).2.trans (by omega)))
  obtain ⟨hb'', hb'e'⟩ := subset_sdiff.1 hb'
  obtain ⟨hb'', hb'c⟩ := subset_sdiff.1 hb''
  obtain ⟨hb'W, hab'⟩ := subset_sdiff.1 hb''
  obtain ⟨hfW, hfa⟩ := subset_sdiff.1 hfU
  have hnb' : IsPreconnected (W \ b'.range) := by
    rwa [← him₂, hh₂.isPreconnected_diff_iff (sdiff_subset.trans (sdiff_subset.trans sdiff_subset))]
  have hsab' : ¬ IsPreconnected ((W \ a.range) \ b'.range) := by
    rwa [← him₂, hh₂.isPreconnected_diff_iff (sdiff_subset.trans sdiff_subset)]
  have hd1 : d.MeetsOnce b' := meetsOnce_of_separating o hW ha hb'W hab'.symm hna hnb' hsab' hdW
    hda (hdb' ()).1.symm (by
      rw [inter_comm, (hdb' ()).2, inter_comm]
      exact (hdg ()).2.trans (by omega))
  exact ⟨b', e', d, f, hb'W, he'W,
    (SimpleClosedCurve.curveClass_eq_of_image hh₂.isCompactlyIsotopicToId him₂).symm,
    (SimpleClosedCurve.curveClass_eq_of_image hh₁.isCompactlyIsotopicToId him₁).symm,
    hab'.symm, hce'.symm, hae'.symm, hb'c, hb'e', hdW, hda, hd1, hdc, hde', hfW, hfc,
    meetsOnce_of_separating o hW hc he'W hce'.symm hnc hne' hsce' hfW hfc (hfg ()).1
      ((hfg ()).2.trans (by omega)),
    hfa, disjoint_of_separating o hW ha hb'W hab'.symm hna hnb' hsab' hfW hfa hfb hfb1,
    (hfd ()).symm⟩

/-- Three disjoint curves which separate only all together are completed, up to replacing two of
them by curves of their classes, by three further curves to a cycle of five curves each crossing
its neighbours once, one of the three further crossing the third given curve. -/
theorem exists_duals_hexagon (o : ManifoldOrientation (𝓡 2) F) {W : Set F} (hW : IsOpen W)
    {a c c' : SimpleClosedCurve (𝓡 2) F} (ha : a.range ⊆ W) (hc : c.range ⊆ W)
    (hc' : c'.range ⊆ W) (hac : Disjoint a.range c.range) (hac' : Disjoint a.range c'.range)
    (hcc' : Disjoint c.range c'.range) (hnac : IsPreconnected ((W \ a.range) \ c.range))
    (hnac' : IsPreconnected ((W \ a.range) \ c'.range))
    (hncc' : IsPreconnected ((W \ c.range) \ c'.range))
    (hsep : ¬ IsPreconnected (((W \ a.range) \ c.range) \ c'.range)) :
    ∃ a₂ c₂ d e f : SimpleClosedCurve (𝓡 2) F, a₂.range ⊆ W ∧ c₂.range ⊆ W ∧
      a₂.curveClass = a.curveClass ∧ c₂.curveClass = c.curveClass ∧
      Disjoint a₂.range c₂.range ∧ Disjoint a₂.range c'.range ∧ Disjoint c₂.range c'.range ∧
      d.range ⊆ W ∧ e.range ⊆ W ∧ f.range ⊆ W ∧
      d.MeetsOnce c₂ ∧ d.MeetsOnce c' ∧ Disjoint d.range a₂.range ∧
      e.MeetsOnce a₂ ∧ e.MeetsOnce c₂ ∧ Disjoint e.range c'.range ∧ Disjoint e.range d.range ∧
      f.MeetsOnce a₂ ∧ f.MeetsOnce c' ∧ f.MeetsOnce d ∧ Disjoint f.range c₂.range ∧
      Disjoint f.range e.range := by
  have hUc' : IsOpen (W \ c'.range) := hW.sdiff c'.isCompact_range.isClosed
  have hUa : IsOpen (W \ a.range) := hW.sdiff a.isCompact_range.isClosed
  have haC : a.range ⊆ W \ c'.range := subset_sdiff.2 ⟨ha, hac'⟩
  -- a common dual of the first two missing the third
  obtain ⟨e₀, he₀, hae₀, hae₀1⟩ := exists_dual o hUc' haC (by rwa [Set.sdiff_sdiff_comm])
  obtain ⟨e, he, hea, hea1, hec, hec1⟩ := exists_meetsOnce_both o hUc' hUc' Subset.rfl haC he₀
    hae₀.symm (by rw [inter_comm, hae₀1]) c (subset_sdiff.2 ⟨hc, hcc'⟩) hac
    (by rwa [Set.sdiff_sdiff_comm])
    (by simpa only [Set.sdiff_sdiff, union_assoc, union_comm, union_left_comm] using hsep)
  obtain ⟨heW, hec'⟩ := subset_sdiff.1 he
  -- a common dual of the last two missing the first and the first dual
  obtain ⟨d₀, hd₀, hd₀c'⟩ := exists_dual_avoiding_pair o hW haC he hc' ⟨hea.symm, by
    rw [inter_comm, hea1]⟩ (by rwa [Set.sdiff_sdiff_comm])
  obtain ⟨hd₀a, hd₀e⟩ := subset_sdiff.1 hd₀
  set O₁ := (W \ a.range) \ c'.range
  obtain ⟨h₁, c₂, d₁, hh₁, him₁, hc₂, hd₁, hd₁c', -, hd₁e, hd₁c, hd₁c1, -, -, hec₂⟩ :=
    exists_parallel_reduce o (g := fun i : Empty => i.elim) (E := fun _ : Unit => e) (O := O₁) hUa
      (hUa.sdiff c'.isCompact_range.isClosed) sdiff_subset hd₀a
      (subset_sdiff.2 ⟨subset_sdiff.2 ⟨hc, hac.symm⟩, hcc'⟩) hd₀c'
      (SimpleClosedCurve.isTransverse_of_disjoint hcc')
      (by rw [ncard_inter_eq_zero hcc']; exact zero_le_one) (fun i => i.elim) (fun i => i.elim)
      (fun _ => hd₀e) (fun _ => hec.symm)
      (subsingleton_inter o hec.symm (by rw [inter_comm, hec1]))
  obtain ⟨hc₂', hc₂c'⟩ := subset_sdiff.1 hc₂
  obtain ⟨hc₂W, hc₂a⟩ := subset_sdiff.1 hc₂'
  obtain ⟨hd₁W, hd₁a⟩ := subset_sdiff.1 hd₁
  have hec₂' : e.MeetsOnce c₂ :=
    ⟨(hec₂ ()).1.symm, by rw [inter_comm, (hec₂ ()).2, inter_comm, hec1]⟩
  have hnac₂ : IsPreconnected ((W \ a.range) \ c₂.range) := by
    rwa [← him₁, hh₁.isPreconnected_diff_iff sdiff_subset]
  have hnc₂c' : IsPreconnected ((W \ c'.range) \ c₂.range) := by
    rw [← him₁, hh₁.isPreconnected_diff_iff
      (show O₁ ⊆ W \ c'.range from fun z hz => ⟨hz.1.1, hz.2⟩), Set.sdiff_sdiff_comm]
    exact hncc'
  have hsep₁ : ¬ IsPreconnected (((W \ a.range) \ c'.range) \ c₂.range) := by
    rw [← him₁, hh₁.isPreconnected_diff_iff Subset.rfl, Set.sdiff_sdiff_comm]
    exact hsep
  have hd₁c₂ : d₁.MeetsOnce c₂ := meetsOnce_of_separating o hUa
    (subset_sdiff.2 ⟨hc', hac'.symm⟩) (subset_sdiff.2 ⟨hc₂W, hc₂a⟩) hc₂c'.symm hnac' hnac₂ hsep₁
    hd₁ hd₁c' hd₁c (hd₁c1.trans one_le_two)
  -- the fifth curve, first crossing the first once
  have hUc₂ : IsOpen (W \ c₂.range) := hW.sdiff c₂.isCompact_range.isClosed
  obtain ⟨f₀, hf₀, hf₀c'⟩ := exists_dual_avoiding_pair o hW (subset_sdiff.2 ⟨hc₂W, hc₂c'⟩) he hc'
    hec₂'.symm hnc₂c'
  obtain ⟨hf₀c, hf₀e⟩ := subset_sdiff.1 hf₀
  set O₂ := ((W \ c₂.range) \ c'.range) \ d₁.range
  obtain ⟨h₂, a₂, f₁, hh₂, him₂, ha₂, hf₁, hf₁c', -, hf₁e, hf₁a, hf₁a1, -, -, hea₂⟩ :=
    exists_parallel_reduce o (g := fun i : Empty => i.elim) (E := fun _ : Unit => e) (O := O₂)
      hUc₂ ((hUc₂.sdiff c'.isCompact_range.isClosed).sdiff d₁.isCompact_range.isClosed)
      (sdiff_subset.trans sdiff_subset) hf₀c
      (subset_sdiff.2 ⟨subset_sdiff.2 ⟨subset_sdiff.2 ⟨ha, hc₂a.symm⟩, hac'⟩, hd₁a.symm⟩) hf₀c'
      (SimpleClosedCurve.isTransverse_of_disjoint hac')
      (by rw [ncard_inter_eq_zero hac']; exact zero_le_one) (fun i => i.elim) (fun i => i.elim)
      (fun _ => hf₀e) (fun _ => hea.symm)
      (subsingleton_inter o hea.symm (by rw [inter_comm, hea1]))
  obtain ⟨ha₂', ha₂d⟩ := subset_sdiff.1 ha₂
  obtain ⟨ha₂', ha₂c'⟩ := subset_sdiff.1 ha₂'
  obtain ⟨ha₂W, ha₂c₂⟩ := subset_sdiff.1 ha₂'
  have hea₂' : e.MeetsOnce a₂ :=
    ⟨(hea₂ ()).1.symm, by rw [inter_comm, (hea₂ ()).2, inter_comm, hea1]⟩
  have hsep₂ : ¬ IsPreconnected (((W \ c₂.range) \ c'.range) \ a₂.range) := by
    rw [← him₂, hh₂.isPreconnected_diff_iff sdiff_subset]
    simpa only [Set.sdiff_sdiff, union_assoc, union_comm, union_left_comm] using hsep₁
  have hnc₂a₂ : IsPreconnected ((W \ c₂.range) \ a₂.range) := by
    rw [← him₂, hh₂.isPreconnected_diff_iff (sdiff_subset.trans sdiff_subset),
      Set.sdiff_sdiff_comm]
    exact hnac₂
  -- then the second dual at most once
  set O₃ := (W \ a₂.range) \ e.range
  obtain ⟨hf₁W, hf₁c₂⟩ := subset_sdiff.1 hf₁
  obtain ⟨h₃, d, f₂, -, -, hd, hf₂W, hf₂c', hf₂g, hf₂c₂, hf₂d, hf₂d1, hdc', hdc'1, hdc₂⟩ :=
    exists_parallel_reduce o (g := fun i : Bool => bif i then a₂ else e) (E := fun _ : Unit => c₂)
      (O := O₃) hW ((hW.sdiff a₂.isCompact_range.isClosed).sdiff e.isCompact_range.isClosed)
      (sdiff_subset.trans sdiff_subset) hf₁W
      (subset_sdiff.2 ⟨subset_sdiff.2 ⟨hd₁W, ha₂d.symm⟩, hd₁e ()⟩) hf₁c' hd₁c'.1
      hd₁c'.2.le
      (Bool.rec (SimpleClosedCurve.isTransverse_of_disjoint (hf₁e ())) hf₁a)
      (Bool.rec disjoint_sdiff_right (disjoint_sdiff_right.mono_right sdiff_subset))
      (fun _ => hf₁c₂) (fun _ => hd₁c₂.1) (subsingleton_inter o hd₁c₂.1 hd₁c₂.2.le)
  obtain ⟨hd', hde⟩ := subset_sdiff.1 hd
  obtain ⟨hdW, hda₂⟩ := subset_sdiff.1 hd'
  have hdc₂' : d.MeetsOnce c₂ := ⟨(hdc₂ ()).1, by rw [(hdc₂ ()).2, hd₁c₂.2]⟩
  have hdc'' : d.MeetsOnce c' := ⟨hdc', by rw [hdc'1, hd₁c'.2]⟩
  have hf₂U : f₂.range ⊆ W \ c₂.range := subset_sdiff.2 ⟨hf₂W, hf₂c₂ ()⟩
  have hf₂a : f₂.MeetsOnce a₂ := meetsOnce_of_separating o hUc₂
    (subset_sdiff.2 ⟨hc', hc₂c'.symm⟩) (subset_sdiff.2 ⟨ha₂W, ha₂c₂⟩) ha₂c'.symm
    (by rwa [Set.sdiff_sdiff_comm]) hnc₂a₂ hsep₂ hf₂U hf₂c' (hf₂g true).1
    ((hf₂g true).2.trans (hf₁a1.trans one_le_two))
  have hf₂e : Disjoint f₂.range e.range := by
    refine disjoint_iff_inter_eq_empty.2 ((ncard_eq_zero (finite_inter_range o (hf₂g false).1)).1 ?_)
    exact Nat.eq_zero_of_le_zero
      ((hf₂g false).2.trans (le_of_eq (ncard_inter_eq_zero (hf₁e ()))))
  have hclass₁ := (SimpleClosedCurve.curveClass_eq_of_image hh₁.isCompactlyIsotopicToId him₁).symm
  have hclass₂ := (SimpleClosedCurve.curveClass_eq_of_image hh₂.isCompactlyIsotopicToId him₂).symm
  suffices h : ∃ f : SimpleClosedCurve (𝓡 2) F, f.range ⊆ W ∧ f.MeetsOnce a₂ ∧ f.MeetsOnce c' ∧
      f.MeetsOnce d ∧ Disjoint f.range c₂.range ∧ Disjoint f.range e.range by
    obtain ⟨f, hfW, hfa, hfc', hfd, hfc₂, hfe⟩ := h
    exact ⟨a₂, c₂, d, e, f, ha₂W, hc₂W, hclass₂, hclass₁, ha₂c₂, ha₂c', hc₂c', hdW, heW, hfW,
      hdc₂', hdc'', hda₂, hea₂', hec₂', hec', hde.symm, hfa, hfc', hfd, hfc₂, hfe⟩
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hf₂d1 with h0 | h1
  swap
  · exact ⟨f₂, hf₂W, hf₂a, hf₂c', ⟨hf₂d, h1⟩, hf₂c₂ (), hf₂e⟩
  have hfd0 : Disjoint f₂.range d.range :=
    disjoint_iff_inter_eq_empty.2 ((ncard_eq_zero (finite_inter_range o hf₂d)).1 h0)
  -- add the third given curve to the fifth
  set V := ((W \ a₂.range) \ c₂.range) \ e.range
  obtain ⟨p, hpV, -, hpc', -, -, hp⟩ := exists_parallel_curve o
    (((hW.sdiff a₂.isCompact_range.isClosed).sdiff c₂.isCompact_range.isClosed).sdiff
      e.isCompact_range.isClosed : IsOpen V)
    (subset_sdiff.2 ⟨subset_sdiff.2 ⟨subset_sdiff.2 ⟨hc', ha₂c'.symm⟩, hc₂c'.symm⟩, hec'.symm⟩)
    (g := fun i : Bool => bif i then f₂ else d) (Bool.rec hdc''.1.symm hf₂c'.1.symm)
    (fun i : Empty => (i.elim : SimpleClosedCurve (𝓡 2) F)) finite_empty
  obtain ⟨hp', hpe⟩ := subset_sdiff.1 hpV
  obtain ⟨hp', hpc₂⟩ := subset_sdiff.1 hp'
  obtain ⟨hpW, hpa⟩ := subset_sdiff.1 hp'
  have hfp : f₂.MeetsOnce p := ⟨(hp true).1.symm, by
    rw [inter_comm, show (p.range ∩ f₂.range).ncard = (c'.range ∩ f₂.range).ncard from (hp true).2,
      inter_comm, hf₂c'.2]⟩
  have hpd : p.MeetsOnce d := ⟨(hp false).1, by
    rw [show (p.range ∩ d.range).ncard = (c'.range ∩ d.range).ncard from (hp false).2, inter_comm,
      hdc''.2]⟩
  set K := a₂.range ∪ c₂.range ∪ e.range ∪ (c'.range ∪ d.range)
  obtain ⟨f, hfW, hfK, hft⟩ := exists_resolution o hW hf₂W hpW hfp (K := K)
    (((a₂.isCompact_range.isClosed.union c₂.isCompact_range.isClosed).union
      e.isCompact_range.isClosed).union
      (c'.isCompact_range.isClosed.union d.isCompact_range.isClosed))
    (disjoint_left.2 <| by
      rintro z ⟨hzf, hzp⟩ (((h | h) | h) | (h | h))
      exacts [disjoint_left.1 hpa hzp h, disjoint_left.1 hpc₂ hzp h, disjoint_left.1 hpe hzp h,
        disjoint_left.1 hpc' h hzp, disjoint_left.1 hfd0 hzf h])
  have hres : ∀ S ⊆ K, f.range ∩ S = f₂.range ∩ S ∪ p.range ∩ S := fun S hS => by
    have hk := congrArg (· ∩ S) hfK
    simpa only [inter_assoc, inter_eq_right.2 hS, union_inter_distrib_right] using hk
  have h₁K : a₂.range ⊆ K := fun _ h => .inl (.inl (.inl h))
  have h₂K : c₂.range ⊆ K := fun _ h => .inl (.inl (.inr h))
  have h₃K : e.range ⊆ K := fun _ h => .inl (.inr h)
  have h₄K : c'.range ⊆ K := fun _ h => .inr (.inl h)
  have h₅K : d.range ⊆ K := fun _ h => .inr (.inr h)
  refine ⟨f, hfW, ⟨hft _ h₁K hf₂a.1 (SimpleClosedCurve.isTransverse_of_disjoint hpa), ?_⟩,
    ⟨hft _ h₄K hf₂c'.1 (SimpleClosedCurve.isTransverse_of_disjoint hpc'.symm), ?_⟩,
    ⟨hft _ h₅K hf₂d hpd.1, ?_⟩, ?_, ?_⟩
  · rw [hres _ h₁K, hpa.inter_eq, union_empty, hf₂a.2]
  · rw [hres _ h₄K, hpc'.symm.inter_eq, union_empty, hf₂c'.2]
  · rw [hres _ h₅K, hfd0.inter_eq, empty_union, hpd.2]
  · rw [disjoint_iff_inter_eq_empty, hres _ h₂K, (hf₂c₂ ()).inter_eq, hpc₂.inter_eq, union_empty]
  · rw [disjoint_iff_inter_eq_empty, hres _ h₃K, hf₂e.inter_eq, hpe.inter_eq, union_empty]

end Canon
