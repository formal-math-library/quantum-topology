import Canon.CobordismLow.DimensionOne.Proofs.Circles.Valid
import Canon.CobordismLow.DimensionOne.Proofs.Circles.CriticalValues

/-!
# Cut sets valid at a parameter

A member without level pieces has finitely many compact pieces, and the times of each contain an
interval ending at a time outside all intervals of the grid.  The regular times being dense, small
rational intervals around chosen regular times form a cut set valid at the parameter which misses
the grid.

## Main results

* `CobordismLow.DimensionOne.exists_isValidAt`.
-/

open CategoryTheory Set Filter Canon Canon.Bordism
open scoped Topology

namespace CobordismLow.DimensionOne

variable {m : ℕ} {k : Fin 1 → ℕ} {a : SimplexCategory}

/-- A nonempty compact piece of a member. -/
def IsPiece (σ : BordismFamily 1 m k a.len) (s : Canon.TopologicalSimplex a.len)
    (P : Set (Canon.Bordism.Ambient 1)) : Prop :=
  P.Nonempty ∧ IsCompact P ∧ ∃ U, IsOpen U ∧ U ∩ memberAt σ s = P

variable {σ : BordismFamily 1 m k a.len} {s : Canon.TopologicalSimplex a.len}

/-- A member has finitely many compact pieces. -/
theorem finite_setOf_isPiece (σ : BordismFamily 1 m k a.len)
    (s : Canon.TopologicalSimplex a.len) : {P | IsPiece σ s P}.Finite := by
  classical
  have hWs : IsCompact (Prod.fst '' (window σ ∩ Prod.snd ⁻¹' {s})) :=
    ((isCompact_window σ).inter_right (isClosed_singleton.preimage continuous_snd)).image
      continuous_fst
  choose W hW hpW hjoin using fun p : σ.total => exists_nhds_joined σ p.2
  let O : σ.total → Set (Canon.Bordism.Ambient 1) := fun p => {x | (x, s) ∈ W p}
  obtain ⟨t, ht⟩ := hWs.elim_finite_subcover O
    (fun p => (hW p).preimage (Continuous.prodMk_left s)) (by
      rintro _ ⟨p, ⟨hp, hps⟩, rfl⟩
      refine mem_iUnion.2 ⟨⟨p, hp.1⟩, ?_⟩
      change (p.1, s) ∈ W _
      rw [← show p.2 = s from hps]
      exact hpW ⟨p, hp.1⟩)
  refine Set.Finite.of_finite_image
    (f := fun P => t.filter fun p => (O p ∩ P).Nonempty)
    (t.powerset.finite_toSet.subset
      (image_subset_iff.2 fun P _ => Finset.mem_powerset.2 (Finset.filter_subset _ _))) ?_
  suffices h : ∀ {P P'}, IsPiece σ s P → IsPiece σ s P' →
      (t.filter fun p => (O p ∩ P).Nonempty) = (t.filter fun p => (O p ∩ P').Nonempty) → P ⊆ P' by
    exact fun P hP P' hP' e => (h hP hP' e).antisymm (h hP' hP e.symm)
  rintro P P' ⟨-, hPc, U, hU, rfl⟩ ⟨-, hPc', U', hU', rfl⟩ e x hx
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (ht ⟨(x, s), ⟨⟨hx.2, Ioo_subset_Icc_self
    (time_mem_Ioo_of_isCompact_piece σ hU hPc hx)⟩, rfl⟩, rfl⟩)
  obtain ⟨y, hyp, hy⟩ := (Finset.mem_filter.1 (e ▸ Finset.mem_filter.2
    ⟨hp, (⟨x, hxp, hx⟩ : (O p ∩ (U ∩ memberAt σ s)).Nonempty)⟩)).2
  obtain ⟨C, hC, hCM, hxC, hyC⟩ := hjoin p (x, s) hxp hx.2 (y, s) hyp hy.2 rfl
  exact subset_piece σ hU' hPc' hC hCM ⟨y, hyC, hy.1⟩ hxC

/-- The times of a compact piece which is no level piece contain an interval ending at a time
outside all intervals of the grid. -/
theorem exists_Icc_subset_image_piece (h : HasNoLevelPiece σ) {P : Set (Canon.Bordism.Ambient 1)}
    (hP : IsPiece σ s P) :
    ∃ t b, t < b ∧ Icc t b ⊆ (fun e : Canon.Bordism.Ambient 1 => e.2 0) '' P ∧
      ∀ j, b ∉ Icc ((σ.intervals 0).lo j s) ((σ.intervals 0).hi j s) := by
  obtain ⟨hne, hc, U, hU, rfl⟩ := hP
  obtain ⟨e, he, hmax⟩ := hc.exists_isMaxOn hne continuous_time.continuousOn
  have hcrit := mem_criticalPoints_of_isMinMax σ hU he (Or.inl hmax)
  -- some point of greatest time is a limit of points of other times
  obtain ⟨x, hx, hxt, hlim⟩ : ∃ x ∈ U ∩ memberAt σ s, x.2 0 = e.2 0 ∧
      x ∉ interior {y | y ∈ memberAt σ s → y.2 0 = e.2 0} := by
    by_contra hn
    push Not at hn
    let V := U ∩ interior {y : Canon.Bordism.Ambient 1 | y ∈ memberAt σ s → y.2 0 = e.2 0}
    have hV : V ∩ memberAt σ s = (U ∩ memberAt σ s) ∩ {y | y.2 0 = e.2 0} :=
      Subset.antisymm (fun y hy => ⟨⟨hy.1.1, hy.2⟩, interior_subset
        (s := {y | y ∈ memberAt σ s → y.2 0 = e.2 0}) hy.1.2 hy.2⟩)
        fun y hy => ⟨⟨hy.1.1, hn y hy.1 hy.2⟩, hy.1.2⟩
    have hem : e ∈ V ∩ memberAt σ s := hV ▸ ⟨he, rfl⟩
    rw [h s V (hU.inter isOpen_interior)
      (hV ▸ hc.inter_right (isClosed_eq continuous_time continuous_const)) (e.2 0)
      fun y hy => (hV ▸ hy : y ∈ (U ∩ memberAt σ s) ∩ {y | y.2 0 = e.2 0}).2] at hem
    exact hem
  obtain ⟨W, hW, hxW, hjoin⟩ := exists_nhds_joined σ (p := (x, s)) hx.2
  obtain ⟨y, hyW, hyM, hyt⟩ : ∃ y, (y, s) ∈ W ∧ y ∈ memberAt σ s ∧ y.2 0 ≠ e.2 0 := by
    by_contra hn
    push Not at hn
    exact hlim (mem_interior.2 ⟨_, fun y hy hyM => hn y hy hyM,
      hW.preimage (Continuous.prodMk_left s), hxW⟩)
  obtain ⟨C, hC, hCM, hxC, hyC⟩ := hjoin (x, s) hxW hx.2 (y, s) hyW hyM rfl
  have hCP := subset_piece σ hU hc hC hCM ⟨x, hxC, hx.1⟩
  refine ⟨y.2 0, e.2 0, lt_of_le_of_ne (hmax (hCP hyC)) hyt, ?_, fun j =>
    notMem_Icc_of_mem_criticalPoints σ hcrit j⟩
  rw [← hxt]
  exact (hC.intermediate_value hyC hxC continuous_time.continuousOn).trans (image_mono hCP)

/-- The regular times missing all intervals of the grid. -/
def goodTimes (σ : BordismFamily 1 m k a.len) (s : Canon.TopologicalSimplex a.len) : Set ℝ :=
  (criticalTimes σ s ∪ ⋃ j, Icc ((σ.intervals 0).lo j s) ((σ.intervals 0).hi j s))ᶜ

/-- The regular times missing the grid form an open set. -/
theorem isOpen_goodTimes (s : Canon.TopologicalSimplex a.len) :
    IsOpen (goodTimes σ s) :=
  ((isCompact_criticalTimes s).isClosed.union
    (isClosed_iUnion_of_finite fun _ => isClosed_Icc)).isOpen_compl

/-- Below a time outside the grid there are rational regular times missing the grid. -/
theorem exists_rat_mem_goodTimes {t b : ℝ} (htb : t < b)
    (hb : ∀ j, b ∉ Icc ((σ.intervals 0).lo j s) ((σ.intervals 0).hi j s)) :
    ∃ q : ℚ, (q : ℝ) ∈ goodTimes σ s ∧ (q : ℝ) ∈ Icc t b := by
  have hb' : ∀ᶠ x in 𝓝 b, ∀ j, x ∉ Icc ((σ.intervals 0).lo j s) ((σ.intervals 0).hi j s) :=
    eventually_all.2 fun j => isClosed_Icc.isOpen_compl.eventually_mem (hb j)
  obtain ⟨V, hV, hVo, hbV⟩ := eventually_nhds_iff.1 hb'
  have hne : ((V ∩ Ioo t b) ∩ (criticalTimes σ s)ᶜ).Nonempty := by
    by_contra hn
    have hsub : V ∩ Ioo t b ⊆ interior (criticalTimes σ s) :=
      interior_maximal (fun x hx => not_not.1 fun h => hn ⟨x, hx, h⟩) (hVo.inter isOpen_Ioo)
    rw [interior_criticalTimes_eq_empty s] at hsub
    obtain ⟨x, hx, hxV⟩ := mem_closure_iff.1
      (show b ∈ closure (Ioo t b) by rw [closure_Ioo htb.ne]; exact right_mem_Icc.2 htb.le)
      V hVo hbV
    exact hsub ⟨hx, hxV⟩
  obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open
    ((hVo.inter isOpen_Ioo).inter (isCompact_criticalTimes s).isClosed.isOpen_compl) hne
  refine ⟨q, fun h => h.elim hq.2 fun h => ?_, Ioo_subset_Icc_self hq.1.2⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 h
  exact hV _ hq.1.1 j hj

/-- A member without level pieces has a valid cut set which misses the grid. -/
theorem exists_isValidAt (h : HasNoLevelPiece σ)
    (s : Canon.TopologicalSimplex a.len) :
    ∃ S : CutSet, IsValidAt S σ s ∧ ∀ J ∈ S.cuts, ∀ j,
      Disjoint (Icc J.1 J.2) (Icc ((σ.intervals 0).lo j s) ((σ.intervals 0).hi j s)) := by
  classical
  have := (finite_setOf_isPiece σ s).fintype
  have hq : ∀ P : {P | IsPiece σ s P}, ∃ q : ℚ, (q : ℝ) ∈ goodTimes σ s ∧
      (q : ℝ) ∈ (fun e : Canon.Bordism.Ambient 1 => e.2 0) '' P.1 := fun P =>
    let ⟨_, _, htb, hsub, hb⟩ := exists_Icc_subset_image_piece h P.2
    let ⟨q, hq, hqtb⟩ := exists_rat_mem_goodTimes htb hb
    ⟨q, hq, hsub hqtb⟩
  choose q hqG hqP using hq
  let F : Finset ℚ := Finset.univ.image q
  have hsmall : ∀ x ∈ F, ∀ᶠ r in 𝓝 (0 : ℝ),
      Icc ((x : ℝ) - r) (x + r) ⊆ goodTimes σ s ∧ ∀ y ∈ F, y ≠ x → 2 * r < |(x : ℝ) - y| := by
    intro x hx
    obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (isOpen_goodTimes s) _ (hqG P)
    refine ((gt_mem_nhds hε).mono fun r hr z hz => hball ?_).and
      ((F.finite_toSet.eventually_all).2 fun y _ => ?_)
    · rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hz.1, hz.2]
    · rcases eq_or_ne y (q P) with rfl | hne
      · exact Eventually.of_forall fun _ h => absurd rfl h
      · exact ((continuous_const.mul continuous_id).continuousAt.eventually (gt_mem_nhds (by
          simpa using abs_pos.2 (sub_ne_zero.2 fun e =>
              hne (Rat.cast_injective (α := ℝ) e).symm)))).mono
          fun _ hr _ => hr
  obtain ⟨ε, hε, hr⟩ := Metric.eventually_nhds_iff.1 ((F.finite_toSet.eventually_all).2 hsmall)
  obtain ⟨r, hr0, hrε⟩ := exists_rat_btwn hε
  replace hr := fun x hx => hr (show dist (r : ℝ) 0 < ε by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr0]; exact hrε) x hx
  let S : CutSet :=
    { cuts := F.image fun x => (((x - r : ℚ) : ℝ), ((x + r : ℚ) : ℝ))
      lt := fun J hJ => by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hJ
        push_cast
        linarith
      rational := fun J hJ => by
        obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hJ
        exact ⟨⟨_, rfl⟩, _, rfl⟩
      disjoint := by
        intro J hJ J' hJ' hne
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hJ
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hJ'
        have := (hr x hx).2 y hy fun e => hne (by rw [e])
        refine disjoint_left.2 fun z hz hz' => ?_
        push_cast at hz hz'
        rcases abs_choice ((x : ℝ) - y) with h | h <;> rw [h] at this <;>
          linarith [hz.1, hz.2, hz'.1, hz'.2] }
  have hgood : ∀ J ∈ S.cuts, Icc J.1 J.2 ⊆ goodTimes σ s := fun J hJ => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hJ
    push_cast
    exact (hr x hx).1
  have hmiss : ∀ J ∈ S.cuts, ∀ j,
      Disjoint (Icc J.1 J.2) (Icc ((σ.intervals 0).lo j s) ((σ.intervals 0).hi j s)) :=
    fun J hJ j => disjoint_left.2 fun z hz hz' =>
      hgood J hJ hz (Or.inr (mem_iUnion.2 ⟨j, hz'⟩))
  refine ⟨S, ⟨fun J hJ j => Or.inr (hmiss J hJ j), fun J hJ t ht => isRegularTime_iff_notMem.2
    fun hc => hgood J hJ ht (Or.inl hc), fun U hU hc hne => ?_⟩, hmiss⟩
  let P : {P | IsPiece σ s P} := ⟨U ∩ memberAt σ s, hne, hc, U, hU, rfl⟩
  obtain ⟨e, he, het⟩ := hqP P
  refine ⟨_, Finset.mem_image.2 ⟨q P, Finset.mem_image.2 ⟨P, Finset.mem_univ _, rfl⟩, rfl⟩, e,
    he, ?_⟩
  show e.2 0 ∈ _
  simp only at het ⊢
  push_cast
  constructor <;> linarith

end CobordismLow.DimensionOne
