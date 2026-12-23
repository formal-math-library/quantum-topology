import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.FingerMove
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Frame

/-!
# Closed edges as point sets

The closed edge at a dart is the arc of its circle up to the next crossing. A connected set of
the family off the crossings which meets the arc lies in it. A finger and a slide change the beta
curves only near points of the closed edge which is pushed or slid.

## Main definitions

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.edgeArc`: the closed edge at a dart.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.CurveFrame.ends_mem_of_mem_edgeArc`: an edge which stayed
  shares its ends with the edge through one of its inner points;
* `Canon.Floer.Heegaard.CurveSystem.FingerChart.IsFingered.eventually_or_mem_edgeArc`;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.eventually_or_mem_edgeArc`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Floer.Heegaard.CurveSystem

open Nice

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k : ℕ} {H H' : CurveSystem S m k} {o : ManifoldOrientation (𝓡 2) S}

namespace CurveFrame

/-- The points of the closed edge of the family `a` which leaves at the dart `d`. -/
def edgeArc (F : H.CurveFrame o) (a : Bool) (d : H.Dart) : Set S :=
  {p | ∃ i t t' σ v, 0 < sgn σ * (t' - t) ∧ F.FreeBetween a i σ t t' ∧ F.DartAt a i t σ v d ∧
    t' ∈ F.times a i ∧ p ∈ F.core a i '' uIcc t t'}

variable {F : H.CurveFrame o} {a : Bool} {d : H.Dart}

theorem edgeArc_eq {i : Fin m} {t t' : ℝ} {σ v : Bool} (hlt : 0 < sgn σ * (t' - t))
    (hfree : F.FreeBetween a i σ t t') (hd : F.DartAt a i t σ v d) (ht' : t' ∈ F.times a i) :
    F.edgeArc a d = F.core a i '' uIcc t t' := by
  refine Subset.antisymm ?_ fun p hp => ⟨i, t, t', σ, v, hlt, hfree, hd, ht', hp⟩
  rintro p ⟨j, s, s', τ, w, hlt', hfree', hd', hs', x, hx, rfl⟩
  obtain ⟨rfl, rfl, rfl, n, rfl⟩ := hd.rep_eq hd'
  have hfree'' : F.FreeBetween a j τ (t + n) (t' + n) := fun y h1 h2 hy => by
    refine hfree (y - n) (by linarith) (by linarith) ?_
    rwa [← F.times_add_int n, sub_add_cancel]
  obtain rfl : t' + n = s' :=
    hfree''.eq hfree' (by linarith) hlt' ((F.times_add_int n).2 ht') hs'
  refine ⟨x - n, ?_, ?_⟩
  · rcases mem_uIcc.1 hx with h | h <;> rw [mem_uIcc]
    exacts [Or.inl ⟨by linarith, by linarith⟩, Or.inr ⟨by linarith, by linarith⟩]
  · show F.band a j (x - n, 0) = F.band a j (x, 0)
    rw [← F.band_add_int a j (x - n) 0 n, sub_add_cancel]

theorem eq_or_mem_uIoo {t t' x : ℝ} (hx : x ∈ uIcc t t') : x = t ∨ x = t' ∨ x ∈ uIoo t t' := by
  by_cases h₁ : x = t
  · exact Or.inl h₁
  by_cases h₂ : x = t'
  · exact Or.inr (Or.inl h₂)
  refine Or.inr (Or.inr ?_)
  rcases le_total t t' with h | h
  · rw [uIcc_of_le h] at hx
    rw [uIoo_of_le h]
    exact ⟨lt_of_le_of_ne hx.1 (Ne.symm h₁), lt_of_le_of_ne hx.2 h₂⟩
  · rw [uIcc_of_ge h] at hx
    rw [uIoo_of_ge h]
    exact ⟨lt_of_le_of_ne hx.1 (Ne.symm h₂), lt_of_le_of_ne hx.2 h₁⟩

variable [T2Space S]

variable (F) in
theorem exists_edgeArc_eq (a : Bool) (d : H.Dart) : ∃ i t t' σ v, 0 < sgn σ * (t' - t) ∧
    F.FreeBetween a i σ t t' ∧ F.DartAt a i t σ v d ∧
      F.DartAt a i t' (!σ) v (F.edgeStep a d) ∧ F.edgeArc a d = F.core a i '' uIcc t t' := by
  obtain ⟨i, t, t', σ, v, hlt, hfree, hd, hd'⟩ := joined_edgeStep (F := F) a d
  exact ⟨i, t, t', σ, v, hlt, hfree, hd, hd', edgeArc_eq hlt hfree hd hd'.mem_times⟩

omit [T2Space S] in
theorem edgeArc_subset_circleUnion : F.edgeArc a d ⊆ H.circleUnion a := by
  rintro p ⟨i, t, t', σ, v, -, -, -, -, x, -, rfl⟩
  exact F.core_mem_circleUnion a i x

theorem isClosed_edgeArc : IsClosed (F.edgeArc a d) := by
  obtain ⟨i, t, t', σ, v, -, -, -, -, he⟩ := F.exists_edgeArc_eq a d
  rw [he]
  exact (isCompact_uIcc.image ((F.continuous_band a i).comp (Continuous.prodMk_left 0))).isClosed

omit [T2Space S] in
theorem notMem_crossings_of_mem_uIoo {i : Fin m} {t t' : ℝ} {σ : Bool}
    (hfree : F.FreeBetween a i σ t t') {x : ℝ} (hx : x ∈ uIoo t t')
    (hlt : 0 < sgn σ * (t' - t)) : F.core a i x ∉ H.crossings := by
  rcases le_total t t' with h | h
  · rw [uIoo_of_le h] at hx
    cases σ <;> simp at hlt <;>
      first | linarith | exact hfree x (by simpa using hx.1) (by simpa using hx.2)
  · rw [uIoo_of_ge h] at hx
    cases σ <;> simp at hlt <;>
      first | linarith | exact hfree x (by simpa using hx.2) (by simpa using hx.1)

/-- The crossings on a closed edge are its ends. -/
theorem eq_or_eq_of_mem_edgeArc {p : S} (hp : p ∈ F.edgeArc a d) (hc : p ∈ H.crossings) :
    p = d.1 ∨ p = (F.edgeStep a d).1 := by
  obtain ⟨i, t, t', σ, v, hlt, hfree, hd, hd', he⟩ := F.exists_edgeArc_eq a d
  obtain ⟨x, hx, rfl⟩ := he ▸ hp
  rcases eq_or_mem_uIoo hx with rfl | rfl | hx
  exacts [Or.inl hd.1.symm, Or.inr hd'.1.symm,
    absurd hc (notMem_crossings_of_mem_uIoo hfree hx hlt)]

theorem isPreconnected_edgeArc_diff : IsPreconnected (F.edgeArc a d \ H.crossings) := by
  obtain ⟨i, t, t', σ, v, hlt, hfree, hd, hd', he⟩ := F.exists_edgeArc_eq a d
  have : F.edgeArc a d \ H.crossings = F.core a i '' uIoo t t' := by
    rw [he]
    refine Subset.antisymm ?_ fun p ⟨x, hx, e⟩ =>
      ⟨⟨x, uIoo_subset_uIcc_self hx, e⟩, e ▸ notMem_crossings_of_mem_uIoo hfree hx hlt⟩
    rintro p ⟨⟨x, hx, rfl⟩, hc⟩
    rcases eq_or_mem_uIoo hx with rfl | rfl | hx
    exacts [absurd hd.mem_times hc, absurd hd'.mem_times hc, mem_image_of_mem _ hx]
  rw [this]
  exact isPreconnected_uIoo.image _
    ((F.continuous_band a i).comp (Continuous.prodMk_left 0)).continuousOn

theorem edgeArc_subset_closure : F.edgeArc a d ⊆ closure (F.edgeArc a d \ H.crossings) := by
  obtain ⟨i, t, t', σ, v, hlt, hfree, hd, hd', he⟩ := F.exists_edgeArc_eq a d
  rw [he]
  have hne : t ≠ t' := by rintro rfl; simp at hlt
  refine (?_ : _ ⊆ closure (F.core a i '' uIoo t t')).trans (closure_mono ?_)
  · rw [show uIcc t t' = closure (uIoo t t') by
      rw [uIoo, closure_Ioo (by simpa [ne_comm] using hne)]; rfl]
    exact image_closure_subset_closure_image
      ((F.continuous_band a i).comp (Continuous.prodMk_left 0))
  · rintro p ⟨x, hx, rfl⟩
    exact ⟨⟨x, uIoo_subset_uIcc_self hx, rfl⟩, notMem_crossings_of_mem_uIoo hfree hx hlt⟩

/-- A connected set of the family off the crossings which meets a closed edge lies in it. -/
theorem subset_edgeArc_of_isPreconnected {L : Set S} (hL : IsPreconnected L)
    (hsub : L ⊆ H.circleUnion a) (hc : ∀ p ∈ L, p ∉ H.crossings)
    (hmeet : (L ∩ F.edgeArc a d).Nonempty) : L ⊆ F.edgeArc a d := by
  obtain ⟨i, t, t', σ, v, hlt, hfree, hd, hd', he⟩ := F.exists_edgeArc_eq a d
  set u := t + sgn σ with hu
  have huT : u ∈ F.times a i := by
    have := (F.times_add_int (a := a) (i := i) (t := t) (if σ then 1 else -1)).2 hd.mem_times
    cases σ <;> simpa [hu] using this
  have htu : sgn σ * (t' - t) ≤ 1 := by
    by_contra! h
    refine hfree u (by cases σ <;> simp [hu]) ?_ huT
    cases σ <;> simp [hu] at h ⊢ <;> linarith
  set Z := (⋃ j : {j // j ≠ i}, H.circle a j) ∪ F.core a i '' uIcc t' u
  have hZ : IsClosed Z := (isClosed_iUnion_of_finite fun j : {j // j ≠ i} =>
    (F.isCompact_circle a j).isClosed).union
      (isCompact_uIcc.image ((F.continuous_band a i).comp (Continuous.prodMk_left 0))).isClosed
  have hcov : L ⊆ F.edgeArc a d ∪ Z := fun p hp => by
    obtain ⟨j, x, rfl⟩ := F.exists_core_eq (hsub hp)
    by_cases hj : j = i
    · subst hj
      obtain ⟨n, hn⟩ : ∃ n : ℤ, x + n ∈ uIcc t u := by
        cases σ
        · refine ⟨⌊t - x⌋, mem_uIcc.2 (Or.inr ?_)⟩
          simp only [hu, sgn_false]
          exact ⟨by linarith [Int.lt_floor_add_one (t - x)], by linarith [Int.floor_le (t - x)]⟩
        · refine ⟨⌈t - x⌉, mem_uIcc.2 (Or.inl ?_)⟩
          simp only [hu, sgn_true]
          exact ⟨by linarith [Int.le_ceil (t - x)], by linarith [Int.ceil_lt_add_one (t - x)]⟩
      have e : F.core a j x = F.core a j (x + n) := (F.band_add_int a j x 0 n).symm
      rw [e, he]
      rcases uIcc_subset_uIcc_union_uIcc (b := t') hn with h | h
      exacts [Or.inl (mem_image_of_mem _ h), Or.inr (Or.inr (mem_image_of_mem _ h))]
    · exact Or.inr (Or.inl (mem_iUnion.2 ⟨⟨j, hj⟩, F.core_mem_circle a j x⟩))
  suffices hdisj : ∀ p ∈ L, p ∈ F.edgeArc a d → p ∉ Z by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1 hL _ Z isClosed_edgeArc hZ hcov
      (eq_empty_iff_forall_notMem.2 fun p hp => hdisj p hp.1 hp.2.1 hp.2.2)).resolve_right
      fun h => ?_
    obtain ⟨p, hp, hpA⟩ := hmeet
    exact hdisj p hp hpA (h hp)
  intro p hp hpA hpZ
  obtain ⟨x, hx, rfl⟩ := he ▸ hpA
  rcases eq_or_mem_uIoo hx with rfl | rfl | hx
  · exact hc _ hp hd.mem_times
  · exact hc _ hp hd'.mem_times
  rcases hpZ with hpZ | ⟨y, hy, e⟩
  · obtain ⟨⟨j, hj⟩, hjp⟩ := mem_iUnion.1 hpZ
    exact Set.disjoint_left.1 (F.disjoint a hj) hjp (F.core_mem_circle a i x)
  · obtain ⟨-, n, rfl⟩ := F.eq_of_core_eq e
    -- both times are in one period from `t`
    rw [uIoo] at hx
    rw [mem_uIcc] at hy
    obtain ⟨hx1, hx2⟩ := hx
    have hn1 : -1 < (n : ℝ) ∧ (n : ℝ) < 1 ∧ (n : ℝ) ≠ 0 := by
      cases σ <;> simp [hu] at hlt htu hx1 hx2 hy <;>
        rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        refine ⟨by grind, by grind, by grind⟩
    have h3 : ((-1 : ℤ) : ℝ) < n := by push_cast; exact hn1.1
    have h4 : (n : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; exact hn1.2.1
    rw [Int.cast_lt] at h3 h4
    exact hn1.2.2 (Int.cast_eq_zero.2 (by omega))

theorem OnEdge.core_mem_edgeArc {i : Fin m} {u : ℝ} {v : Bool} (h : F.OnEdge a i u v d) :
    F.core a i u ∈ F.edgeArc a d := by
  obtain ⟨hu, t, σ, hlt, hfree, hd⟩ := h
  obtain ⟨j, s, s', τ, w, hlt', hfree', hs, hs', he⟩ := F.exists_edgeArc_eq a d
  obtain ⟨rfl, rfl, rfl, n, rfl⟩ := hd.rep_eq hs
  rw [he]
  refine ⟨u + n, ?_, F.band_add_int a j u 0 n⟩
  have : sgn τ * (u + n) ≤ sgn τ * s' := by
    by_contra! hgt
    refine hfree (s' - n) (by linarith) (by linarith) ?_
    rw [← F.times_add_int n, sub_add_cancel]
    exact hs'.mem_times
  rw [mem_uIcc]
  cases τ <;> simp at hlt hlt' this ⊢ <;>
    first | exact Or.inl ⟨by linarith, by linarith⟩ | exact Or.inr ⟨by linarith, by linarith⟩

/-- An edge which stayed on the circles of a changed system shares its ends with the edge there
through one of its inner points. -/
theorem ends_mem_of_mem_edgeArc {y : H.Dart} {G : H'.CurveFrame o} {e : H'.Dart}
    (hα : H'.alphaUnion = H.alphaUnion) (hkeep : F.edgeArc false y ⊆ H'.betaUnion) {p : S}
    (hp : p ∈ F.edgeArc false y) (hpc : p ∉ H'.crossings) (hpe : p ∈ G.edgeArc false e) :
    ((y.1 : S) = e.1 ∨ (y.1 : S) = (G.edgeStep false e).1) ∧
      (((F.edgeStep false y).1 : S) = e.1 ∨
        ((F.edgeStep false y).1 : S) = (G.edgeStep false e).1) := by
  have hcr : ∀ q ∈ F.edgeArc false y, q ∈ H'.crossings ↔ q ∈ H.crossings := fun q hq =>
    ⟨fun h => ⟨hα ▸ h.1, edgeArc_subset_circleUnion hq⟩, fun h => ⟨hα.symm ▸ h.1, hkeep hq⟩⟩
  have hsub : F.edgeArc false y \ H.crossings ⊆ G.edgeArc false e :=
    subset_edgeArc_of_isPreconnected isPreconnected_edgeArc_diff (fun q hq => hkeep hq.1)
      (fun q hq h => hq.2 ((hcr q hq.1).1 h))
      ⟨p, ⟨hp, fun h => hpc ((hcr p hp).2 h)⟩, hpe⟩
  have hall : F.edgeArc false y ⊆ G.edgeArc false e :=
    edgeArc_subset_closure.trans (closure_minimal hsub isClosed_edgeArc)
  obtain ⟨i, t, t', σ, v, -, -, hd, hd', he⟩ := F.exists_edgeArc_eq false y
  have hy : (y.1 : S) ∈ F.edgeArc false y :=
    he ▸ ⟨t, left_mem_uIcc, hd.1.symm⟩
  have hy' : ((F.edgeStep false y).1 : S) ∈ F.edgeArc false y :=
    he ▸ ⟨t', right_mem_uIcc, hd'.1.symm⟩
  exact ⟨eq_or_eq_of_mem_edgeArc (hall hy) ((hcr _ hy).2 y.1.2),
    eq_or_eq_of_mem_edgeArc (hall hy') ((hcr _ hy').2 (F.edgeStep false y).1.2)⟩

/-- A set has the beta curves near all their points but inner points of the edge of the dart
`t`. -/
def EqOffEdge (F : H.CurveFrame o) (U : Set S) (t : H.Dart) : Prop :=
  ∀ p ∈ H.betaUnion, (∀ᶠ q in 𝓝 p, q ∈ U ↔ q ∈ H.betaUnion) ∨
    p ∉ H.crossings ∧ ∃ (G : H.CurveFrame o) (t' : H.Dart),
      (t' = t ∨ t' = F.edgeStep false t) ∧ p ∈ G.edgeArc false t'

end CurveFrame

namespace FingerChart

variable [T2Space S] {c : H.FingerChart o}

/-- A finger changes the beta curves only near inner points of the edge which it pushes. -/
theorem IsFingered.eventually_or_mem_edgeArc (hf : c.IsFingered H') (F : H.CurveFrame o)
    {i : Fin m} {u : ℝ} {v : Bool} {t : H.Dart} (ht : F.OnEdge false i u v t)
    (hu : c.chart.symm !₂[0, 0] = F.core false i u) {p : S} (hp : p ∈ H.betaUnion) :
    (∀ᶠ q in 𝓝 p, q ∈ H'.betaUnion ↔ q ∈ H.betaUnion) ∨
      p ∉ H.crossings ∧ p ∈ F.edgeArc false t := by
  by_cases hs : p ∈ c.chart.source
  swap
  · exact Or.inl (hf.eventually_betaUnion_iff hs)
  have hline : ∀ q ∈ range fun x : ℝ => c.chart.symm !₂[x, 0],
      q ∈ H.betaUnion ∧ q ∉ H.crossings := by
    rintro - ⟨x, rfl⟩
    refine ⟨(c.beta_iff _ (c.symm_mem_source _)).2 (by rw [c.apply_symm]; simp), fun h => ?_⟩
    have := (c.alpha_iff _ (c.symm_mem_source _)).1 h.1
    rw [c.apply_symm] at this
    simp at this
  have hpline : p ∈ range fun x : ℝ => c.chart.symm !₂[x, 0] := by
    refine ⟨c.chart p 0, ?_⟩
    have := (c.beta_iff p hs).1 hp
    show c.chart.symm _ = _
    conv_rhs => rw [← c.chart.left_inv hs]
    refine congrArg c.chart.symm ?_
    ext l; fin_cases l <;> simp [this]
  exact Or.inr ⟨(hline p hpline).2, CurveFrame.subset_edgeArc_of_isPreconnected
    (L := range fun x : ℝ => c.chart.symm !₂[x, 0])
    (isPreconnected_range (c.continuous_symm.comp (by fun_prop)))
    (show _ ⊆ H.circleUnion false from fun q hq => (hline q hq).1)
    (fun q hq => (hline q hq).2) ⟨_, ⟨0, hu⟩, ht.core_mem_edgeArc⟩ hpline⟩

end FingerChart

end Canon.Floer.Heegaard.CurveSystem

namespace Canon.Floer.Heegaard.CurveSystem.SlideSite

open Slide Nice

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {m k : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} (site : H.SlideSite o)

omit [T2Space S] in
theorem map_nhds_eq {q : ℝ × ℝ} (hq : q ∈ bridgeDomain site.width) :
    Filter.map site.map (𝓝 q) = 𝓝 (site.map q) := by
  refine le_antisymm (site.contMDiffAt q hq).continuousAt fun U hU => ?_
  obtain ⟨V, hVU, hV, hqV⟩ := mem_nhds_iff.1 (inter_mem hU ((isOpen_bridgeDomain _).mem_nhds hq))
  exact mem_of_superset ((site.isOpen_image hV fun _ h => (hVU h).2).mem_nhds ⟨q, hqV, rfl⟩)
    (image_subset_iff.2 fun _ h => (hVU h).1)

/-- A slide changes the beta curves only near inner points of the edge which is slid. -/
theorem eventually_or_mem_edgeArc {F : H.CurveFrame o} {t e : H.Dart} (hte : site.AreEnds F t e)
    {p : S} (hp : p ∈ H.betaUnion) :
    (∀ᶠ q in 𝓝 p, q ∈ site.slidSystem.betaUnion ↔ q ∈ H.betaUnion) ∨
      p ∉ H.crossings ∧ p ∈ F.edgeArc false t := by
  have hd : Pairwise (Disjoint on H.beta) := F.disjoint false
  obtain ⟨l, hl⟩ := mem_iUnion.1 hp
  by_cases hls : l = site.src
  swap
  · left
    have h₁ : IsClosed (H.beta site.src) := (F.isCompact_circle false site.src).isClosed
    have h₂ : IsClosed (site.slidSystem.beta site.src) :=
      ((site.slidFrame F).isCompact_circle false site.src).isClosed
    have hp₁ : p ∉ H.beta site.src := Set.disjoint_left.1 (hd hls) hl
    have hp₂ : p ∉ site.slidSystem.beta site.src := by
      simp only [slidSystem, beta_triple, update_self]
      exact fun h => Set.disjoint_left.1 (site.disjoint_slidCircle_beta hd hls) h hl
    filter_upwards [h₁.isOpen_compl.mem_nhds hp₁, h₂.isOpen_compl.mem_nhds hp₂] with q hq₁ hq₂
    simp only [betaUnion, slidSystem, beta_triple, mem_iUnion]
    refine exists_congr fun j => ?_
    by_cases hj : j = site.src
    · subst hj
      simp only [slidSystem, beta_triple, update_self] at hq₂
      rw [update_self]
      exact iff_of_false hq₂ hq₁
    · rw [update_of_ne hj]
  subst hls
  rw [← site.range_src] at hl
  obtain ⟨x, rfl⟩ := hl
  by_cases hoff : ∀ n : ℤ, site.width ≤ |x - n|
  · left
    have e₀ : slideHeight false = 0 := rfl
    have e₁ : footHeight false = 0 := rfl
    have h₁ := site.eventually_betaUnion_iff false x
    have h₂ := site.eventually_betaUnion_slidSystem_iff hd false hoff
    rw [e₁] at h₁
    rw [e₀] at h₂
    show ∀ᶠ q in 𝓝 (site.map (x, 0)), _
    rw [← site.map_nhds_eq (Or.inl (by norm_num))]
    exact eventually_map.2 ((h₁.and h₂).mono fun q h => h.2.trans h.1.symm)
  push Not at hoff
  obtain ⟨n, hn⟩ := hoff
  have hline : ∀ q ∈ (fun s => site.map (s, (0 : ℝ))) '' Metric.ball (n : ℝ) site.width,
      q ∈ H.betaUnion ∧ q ∉ H.crossings := by
    rintro - ⟨s, hs, rfl⟩
    refine ⟨mem_iUnion.2 ⟨_, site.map_mem_beta_src⟩, fun h => ?_⟩
    have := (site.alpha_notMem (s - n) hs).1
    rw [← site.map_add_int (s - n) 0 n, sub_add_cancel] at this
    exact this h.1
  refine Or.inr ⟨(hline _ ⟨x, hn, rfl⟩).2, ?_⟩
  refine CurveFrame.subset_edgeArc_of_isPreconnected
    (L := (fun s => site.map (s, (0 : ℝ))) '' Metric.ball (n : ℝ) site.width) ?_
    (show _ ⊆ H.circleUnion false from fun q hq => (hline q hq).1)
    (fun q hq => (hline q hq).2)
    ⟨site.map ((n : ℝ), 0), ⟨n, Metric.mem_ball_self site.width_pos, rfl⟩, ?_⟩ ⟨x, hn, rfl⟩
  · refine (convex_ball (n : ℝ) site.width).isPreconnected.image _ fun s _ => ?_
    have h : ContinuousAt site.map (s, (0 : ℝ)) :=
      (site.contMDiffAt (s, 0) (Or.inl (by norm_num))).continuousAt
    exact (h.comp (f := fun s : ℝ => (s, (0 : ℝ)))
      (continuous_id.prodMk continuous_const).continuousAt).continuousWithinAt
  · have := hte.onEdge_src.core_mem_edgeArc
    have e : F.core false site.src 0 = site.map (0, 0) :=
      site.core_foot hte.hasFootBands false 0
    rw [e, ← site.map_add_int 0 0 n, zero_add] at this
    exact this

end Canon.Floer.Heegaard.CurveSystem.SlideSite

end
