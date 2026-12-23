/-
A collar of the edge of a piece and the push off it.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Band
import Canon.Lemmas.FloerApplications.FibredDetection.SideGerm

/-!
# A collar of the edge and the push off it

The edge of a piece has a collar in which the height is the coordinate.  Along it the piece is
pushed into its open side, and `R₋` into its germ.

## Main results

* `FarFloer.FibredDetection.exists_collar`
* `FarFloer.FibredDetection.exists_push_side`
-/

noncomputable section

open Set Filter Topology Function
open Canon Canon.Sutured
open scoped Manifold ContDiff unitInterval

namespace FarFloer.FibredDetection

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- The collar of the edge with the height as its coordinate. -/
theorem exists_collar (P : Piece N) :
    ∃ (ε : ℝ) (r : N → N) (c : N × ℝ → N) (U : Set N), 0 < ε ∧ IsOpen U ∧ P.edge ⊆ U ∧
      ContinuousOn r U ∧ MapsTo r U P.edge ∧ (∀ y ∈ P.edge, r y = y) ∧
      ContinuousOn c (P.edge ×ˢ Ioo (-ε) ε) ∧ (∀ y ∈ P.edge, c (y, 0) = y) ∧
      (∀ y ∈ P.edge, ∀ t ∈ Ioo (-ε) ε,
        P.height (c (y, t)) = t ∧ r (c (y, t)) = y ∧ c (y, t) ∈ U) ∧
      ∀ x ∈ U, P.height x ∈ Ioo (-ε) ε ∧ c (r x, P.height x) = x := by
  classical
  obtain ⟨ε, r, c, hε, hc, hr, hrc, hmid⟩ := P.isCompactSide.exists_slab_retraction
  have hdiv : ∀ {t}, t ∈ Ioo (-ε) ε → t / ε ∈ Ioo (-1 : ℝ) 1 := fun {t} ht =>
    ⟨by rw [lt_div_iff₀ hε, neg_one_mul]; exact ht.1, (div_lt_one hε).2 ht.2⟩
  let c' : N × ℝ → N := fun p =>
    if h : p.1 ∈ P.edge ∧ p.2 ∈ Ioo (-ε) ε then c (⟨p.1, h.1⟩, ⟨p.2 / ε, hdiv h.2⟩) else p.1
  have he : ∀ y (hy : y ∈ P.edge) t (ht : t ∈ Ioo (-ε) ε),
      c' (y, t) = c (⟨y, hy⟩, ⟨t / ε, hdiv ht⟩) := fun y hy t ht => dif_pos ⟨hy, ht⟩
  have h00 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith, hε⟩
  refine ⟨ε, r, c', range c, hε, hc.isOpen_range, fun y hy => ⟨_, hmid ⟨y, hy⟩⟩, hr.continuousOn,
    ?_, fun y hy => ?_, ?_, fun y hy => ?_, fun y hy t ht => ?_, ?_⟩
  · rintro _ ⟨⟨s, u⟩, rfl⟩
    rw [(hrc s u).1]
    exact s.2
  · exact (congrArg r (hmid ⟨y, hy⟩)).symm.trans (hrc _ _).1
  · refine continuousOn_iff_continuous_domRestrict.2 ?_
    have : Continuous fun p : ↥(P.edge ×ˢ Ioo (-ε) ε) =>
        c (⟨p.1.1, p.2.1⟩, ⟨p.1.2 / ε, hdiv p.2.2⟩) :=
      hc.continuous.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (((continuous_snd.comp continuous_subtype_val).div_const ε).subtype_mk _))
    exact this.congr fun p => (he _ p.2.1 _ p.2.2).symm
  · rw [he y hy 0 h00]
    convert hmid ⟨y, hy⟩ using 3
    simp
  · rw [he y hy t ht, (hrc _ _).2, mul_div_cancel₀ t hε.ne']
    exact ⟨rfl, (hrc _ _).1, mem_range_self _⟩
  · rintro _ ⟨⟨s, u⟩, rfl⟩
    obtain ⟨h1, h2⟩ := hrc s u
    have hu : P.height (c (s, u)) ∈ Ioo (-ε) ε := by
      rw [h2]
      exact ⟨by nlinarith [u.2.1], by nlinarith [u.2.2]⟩
    refine ⟨hu, ?_⟩
    rw [h1, he _ s.2 _ hu]
    congr 2
    refine Subtype.ext ?_
    show P.height (c (s, u)) / ε = u
    rw [h2]
    field_simp

/-- A piece is pushed within itself into its open side, and `R₋` into its germ. -/
theorem exists_push_side (P : Piece N) {η : ℝ} (hη : 0 < η) :
    ∃ Φ : I × N → N, ContinuousOn Φ (univ ×ˢ P.side) ∧ (∀ x ∈ P.side, Φ (0, x) = x) ∧
      (∀ u, ∀ x ∈ P.side, Φ (u, x) ∈ P.side) ∧
      (∀ u x, 0 < P.height x → 0 < P.height (Φ (u, x))) ∧
      (∀ x ∈ P.side, 0 < P.height (Φ (1, x))) ∧
      ∀ u, ∀ x ∈ P.rMinus, Φ (u, x) ∈ sideGerm P.height P.sign η ∪ P.rMinus := by
  classical
  obtain ⟨ε, r, c, U, hε, hU, hEU, hr, hrE, hrid, hc, hc0, hch, hcr⟩ := exists_collar P
  obtain ⟨δ, hδ, hδU⟩ := P.isCompactSide.exists_pos_sub hU hEU
  -- along short fibres the sign moves less than `η`
  have htube : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y ∈ P.edge, y ∈ P.edge → t ∈ Ioo (-ε) ε →
      P.sign (c (y, t)) < P.sign y + η := by
    refine P.isCompact_edge.eventually_forall_of_forall_eventually fun y hy => ?_
    have hg : ContinuousWithinAt (fun z : N × ℝ => P.sign (c z) - P.sign z.1)
        (P.edge ×ˢ Ioo (-ε) ε) (y, 0) :=
      ((P.continuous_sign.comp_continuousOn hc).sub
        (P.continuous_sign.comp continuous_fst).continuousOn) (y, 0)
          ⟨hy, by linarith, hε⟩
    have h := eventually_nhdsWithin_iff.1
      (hg.eventually (Iio_mem_nhds (by simp [hc0 y hy, hη] : P.sign (c (y, 0)) - P.sign y < η)))
    filter_upwards [(continuous_swap.tendsto ((0 : ℝ), y)).eventually h] with z hz hzE hzt
    linarith [show P.sign (c (z.2, z.1)) - P.sign z.2 < η from hz ⟨hzE, hzt⟩]
  obtain ⟨γ, hγ, hball⟩ := Metric.eventually_nhds_iff.1 htube
  set m := min (min δ (η / 2)) (min (ε / 2) (γ / 2))
  have hm : 0 < m := by
    simp only [m, lt_min_iff]
    exact ⟨⟨hδ, by linarith⟩, by linarith, by linarith⟩
  have hmδ : m ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hmη : m < η := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hη)
  have hmε : m < ε := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε)
  have hmγ : m < γ := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hγ)
  have hmU : ∀ {x}, x ∈ P.side → P.height x ≤ m → x ∈ U := fun hx hxm =>
    (hδU m hm.le hmδ).2 ⟨hx, hxm⟩
  let tgt : I × N → ℝ := fun p => max (P.height p.2) (p.1 * m)
  let Φ : I × N → N := fun p => if P.height p.2 ≤ m then c (r p.2, tgt p) else p.2
  have htgtc : Continuous tgt := (P.continuous_height.comp continuous_snd).max
    ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
  have htgt : ∀ {p : I × N}, p.2 ∈ P.side → P.height p.2 ≤ m → tgt p ∈ Icc 0 m :=
    fun {p} hp hpm => ⟨le_trans hp (le_max_left _ _),
      max_le hpm (mul_le_of_le_one_left hm.le p.1.2.2)⟩
  have hlow : ∀ {p : I × N}, p.2 ∈ P.side → P.height p.2 ≤ m →
      Φ p = c (r p.2, tgt p) ∧ P.height (Φ p) = tgt p := fun {p} hp hpm => by
    refine ⟨if_pos hpm, ?_⟩
    rw [show Φ p = _ from if_pos hpm]
    exact (hch _ (hrE (hmU hp hpm)) _
      ⟨by linarith [(htgt hp hpm).1], (htgt hp hpm).2.trans_lt hmε⟩).1
  have hhigh : ∀ {p : I × N}, p.2 ∈ P.side → m ≤ P.height p.2 → Φ p = p.2 := fun {p} hp hpm => by
    rcases hpm.lt_or_eq with h | h
    · exact if_neg h.not_ge
    · rw [(hlow hp h.ge).1, show tgt p = P.height p.2 from
        max_eq_left (h ▸ mul_le_of_le_one_left hm.le p.1.2.2)]
      exact (hcr _ (hmU hp h.ge)).2
  refine ⟨Φ, ?_, fun x hx => ?_, fun u x hx => ?_, fun u x hx => ?_, fun x hx => ?_,
    fun u x hx => ?_⟩
  · have hsplit : (univ : Set I) ×ˢ P.side =
        (univ ×ˢ (P.side ∩ {x | P.height x ≤ m})) ∪ (univ ×ˢ (P.side ∩ {x | m ≤ P.height x})) := by
      rw [← prod_union, ← inter_union_distrib_left]
      congr
      exact (inter_eq_left.2 fun x _ => le_total (P.height x) m).symm
    have hcl := P.isCompact_side.isClosed
    rw [hsplit]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_univ.prod (hcl.inter (isClosed_le P.continuous_height continuous_const)))
      (isClosed_univ.prod (hcl.inter (isClosed_le continuous_const P.continuous_height)))
    · refine ContinuousOn.congr ?_ fun p hp => (hlow hp.2.1 hp.2.2).1
      refine hc.comp ((hr.comp continuousOn_snd fun p hp => hmU hp.2.1 hp.2.2).prodMk
        htgtc.continuousOn) fun p hp => ⟨hrE (hmU hp.2.1 hp.2.2), ?_⟩
      exact ⟨by linarith [(htgt hp.2.1 hp.2.2).1], (htgt hp.2.1 hp.2.2).2.trans_lt hmε⟩
    · exact continuousOn_snd.congr fun p hp => hhigh hp.2.1 hp.2.2
  · rcases le_total (P.height x) m with h | h
    · rw [(hlow (p := (0, x)) hx h).1, show tgt (0, x) = P.height x by
        simp [tgt, show (0 : ℝ) ≤ P.height x from hx]]
      exact (hcr _ (hmU hx h)).2
    · exact hhigh (p := (0, x)) hx h
  · rcases le_total (P.height x) m with h | h
    · show 0 ≤ P.height (Φ (u, x))
      rw [(hlow (p := (u, x)) hx h).2]
      exact (htgt (p := (u, x)) hx h).1
    · rw [hhigh (p := (u, x)) hx h]
      exact hx
  · rcases le_total (P.height x) m with h | h
    · rw [(hlow (p := (u, x)) hx.le h).2]
      exact hx.trans_le (le_max_left _ _)
    · rwa [hhigh (p := (u, x)) hx.le h]
  · rcases le_total (P.height x) m with h | h
    · rw [(hlow (p := (1, x)) hx h).2]
      exact lt_max_of_lt_right (by simp [hm])
    · rw [hhigh (p := (1, x)) hx h]
      linarith
  · have hxs : x ∈ P.side := hx.1.ge
    have hxE : x ∈ P.edge := hx.1
    obtain ⟨h1, h2⟩ := hlow (p := (u, x)) hxs (hx.1.le.trans hm.le)
    have ht : tgt (u, x) = u * m := by
      simp [tgt, show P.height x = 0 from hx.1, mul_nonneg u.2.1 hm.le]
    rw [hrid x hxE, ht] at h1
    rw [ht] at h2
    have hum : (u : ℝ) * m ≤ m := mul_le_of_le_one_left hm.le u.2.2
    have hsgn : P.sign (Φ (u, x)) < η := by
      have hd : dist ((u : ℝ) * m) 0 < γ := by
        rw [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg u.2.1 hm.le)]
        linarith
      rw [h1]
      linarith [hball hd x hxE hxE ⟨by linarith [mul_nonneg u.2.1 hm.le], by linarith⟩, hx.2]
    rcases (mul_nonneg u.2.1 hm.le).eq_or_lt with h | h
    · right
      rw [h1, ← h, hc0 x hxE]
      exact hx
    · exact Or.inl ⟨h2 ▸ h, h2 ▸ hum.trans_lt hmη, hsgn⟩

end FarFloer.FibredDetection

end
