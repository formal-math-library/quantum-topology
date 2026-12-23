/-
The interior part of the adjunction.
-/
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.DiscCount
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.DomainWinding
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.Immersion
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LocalCount
import Canon.Lemmas.BorderedFloer.Strips.Adjunction.LocalIndices

/-!
# The self-incidence inside

The self-incidence of the tautological map of a simple curve along an angular field has finitely
many zeros inside, and none on the circle but at the puncture.  On the circles near the boundary it
winds as often as the field sum of the domain, plus the ramification, plus twice a number that
vanishes exactly for embedded immersed curves.

## Main results

* `BorderedFloer.Strips.Adjunction.selfIncidence_eq_zero_cases`: the zeros.
* `BorderedFloer.Strips.Adjunction.exists_interior_count`: the interior part.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric HeegaardFloer HeegaardFloer.ModelDisk SymmetricProductSpace FloerAnalysis
  FloerAnalysis.IND FloerAnalysis.TransverseField BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips.Adjunction

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ} {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {N : Set H.Surface} {V : H.Surface → ℂ}

/-- At a zero of the glued self-incidence two points coincide or the field vanishes at one. -/
theorem selfIncidence_eq_zero_cases {f : ℂ → SymmetricProductSpace H.Surface H.genus} {FR : ℂ → ℂ}
    {S : Set ℂ} (hFR : IsGlued S f f (fun φ z => selfIncidence V φ.1 (f z)) FR) {z : ℂ} (hz : z ∈ S)
    (h0 : FR z = 0) : ¬ (points (f z)).Nodup ∨ ∃ a ∈ points (f z), V a = 0 := by
  by_contra! hcon
  obtain ⟨hnd, hV0⟩ := hcon
  obtain ⟨φ, hφ, hsrc⟩ := exists_mem_maximalAtlas_forall_mem_source (f z)
  have := (hFR.eq_zero_iff (φ := ⟨φ, hφ⟩) hz ⟨hsrc, hsrc⟩).1 h0
  obtain ⟨p, hp⟩ := mk_surjective (f z)
  rw [← hp] at hsrc hnd hV0
  have hpi : ∀ i, p i ∈ φ.source := fun i => hsrc _ (mem_points_mk.2 ⟨i, rfl⟩)
  simp only [← hp, selfIncidence, fieldProd, pointsProd_mk, discr, offDiagProd_mk, mul_eq_zero,
    Finset.prod_eq_zero_iff] at this
  rcases this with ⟨i, -, j, hj, e⟩ | ⟨i, -, e⟩
  · exact (Finset.mem_erase.1 hj).1 (nodup_points_mk.1 hnd
      (φ.injOn (hpi j) (hpi i) (sub_eq_zero.1 e)))
  · exact component_ne_zero hφ (hpi i) (hV0 _ (mem_points_mk.2 ⟨i, rfl⟩)) e

/-- Over the circle the self-incidence vanishes at the puncture alone. -/
theorem selfIncidence_ne_zero_sphere (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H Pm Pp u v w) (hV : IsAngularField H V) {FR : ℂ → ℂ}
    (hFR : IsGlued (closedBall 0 1) (diskExtension w) (diskExtension w)
      (fun φ z => selfIncidence V φ.1 (diskExtension w z)) FR) {z : ℂ} (hz : ‖z‖ = 1)
    (h0 : FR z = 0) : H.puncture ∈ points (diskExtension w z) := by
  by_contra hp
  have hon : ∀ a ∈ points (diskExtension w z), a ∈ H.alphaSet ∪ H.betaSet := fun a ha =>
    (le_total 0 z.re).elim (fun hr => Or.inl ((h.points_mem hw hz).1 hr a ha))
      fun hr => Or.inr ((h.points_mem hw hz).2 hr a ha)
  rcases selfIncidence_eq_zero_cases hFR (mem_closedBall_zero_iff.2 hz.le) h0 with hd | ⟨a, ha, hVa⟩
  · rcases eq_or_ne z.re 0 with hre | hre
    · obtain ⟨⟨hx, -⟩, hy, -⟩ := h.points_end hw
      have e := Complex.sq_norm z
      rw [hz, Complex.normSq_apply, hre] at e
      rcases mul_self_eq_one_iff.1 (show z.im * z.im = 1 by linarith) with hi | hi
      · exact hd (by rwa [show z = Complex.I from Complex.ext (by simp [hre]) (by simp [hi])])
      · exact hd (by rwa [show z = -Complex.I from Complex.ext (by simp [hre]) (by simp [hi])])
    · obtain ⟨c, s, hside, -, hs, hsw⟩ := h.exists_fibre hw hz hre
      rw [hsw] at hd hp
      refine hd ((Finset.nodup _).map_on fun q hq q' hq' e => ?_)
      refine h.eq_of_edge ((hs q).1 hq).1 ((hs q').1 hq').1 ?_
        (((hs q).1 hq).2.trans ((hs q').1 hq').2.symm) e fun hpe =>
          hp (Multiset.mem_map.2 ⟨q, hq, hpe⟩)
      rw [((hs q).1 hq).2]
      exact hside.symm.imp And.right And.right
  · exact hV.ne_zero (hon a ha) (fun e => hp (e ▸ ha)) hVa

/-- A finite set holds the points of the strip over which the tuple is special. -/
theorem exists_special_points (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H Pm Pp u v w)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hV : IsAngularField H V) {Zs : Finset H.Surface}
    (hZs : ∀ b, b ∈ Zs ↔ V b = 0 ∧ b ≠ H.puncture) :
    ∃ C : Finset ℂ, (∀ c ∈ C, c.re ∈ Ioo (0 : ℝ) 1) ∧
      ∀ c : ℂ, c.re ∈ Ioo (0 : ℝ) 1 → c ∉ C →
        {p | p ∉ Pm ∪ Pp ∧ v p = c}.ncard = H.genus ∧
        InjOn u {p | p ∉ Pm ∪ Pp ∧ v p = c} ∧
        (points (diskExtension w (stripMap c))).Nodup ∧
        ∀ a ∈ points (diskExtension w (stripMap c)), V a ≠ 0 ∧ a ∉ Zs := by
  classical
  obtain ⟨B, hB, hBw⟩ := id hw
  set S : Set ℂ := {c | c.re ∈ Icc (0 : ℝ) 1 ∧ {p | p ∉ Pm ∪ Pp ∧ v p = c}.ncard ≠ H.genus} ∪
    (fun p : ℝ × ℝ => (p.1 + p.2 * Complex.I : ℂ)) '' B ∪
    (fun p : X × X => v p.1) '' {p | p.1 ≠ p.2 ∧ p.1 ∉ Pm ∪ Pp ∪ E ∧ p.2 ∉ Pm ∪ Pp ∪ E ∧
      u p.1 = u p.2 ∧ v p.1 = v p.2} ∪ v '' (u ⁻¹' ↑Zs)
  have hS : S.Finite := by
    refine ((h.fibre_bounds.2.2.union (hB.image _)).union (h.simple.image _)).union
      (Finite.image _ ?_)
    have := h.source.1
    have := h.source.2
    exact Zs.finite_toSet.preimage' fun b hb => h.finite_fibre hJ fun hm =>
      hV.ne_zero hm ((hZs b).1 hb).2 ((hZs b).1 hb).1
  refine ⟨(hS.inter_of_left {c | c.re ∈ Ioo (0 : ℝ) 1}).toFinset,
    fun c hc => ((Finite.mem_toFinset _).1 hc).2, fun c hc hnc => ?_⟩
  have hnS : c ∉ S := fun hh => hnc ((Finite.mem_toFinset _).2 ⟨hh, hc⟩)
  have hn1 := fun hh => hnS (Or.inl (Or.inl (Or.inl hh)))
  have hn2 := fun hh => hnS (Or.inl (Or.inl (Or.inr hh)))
  have hn3 := fun hh => hnS (Or.inl (Or.inr hh))
  have hn4 := fun hh => hnS (Or.inr hh)
  have hE : ∀ p, p ∉ Pm ∪ Pp → v p = c → p ∉ Pm ∪ Pp ∪ E := fun p hp hv hh =>
    hh.elim hp fun hpE => by
      have := h.re_east hpE
      rw [hv] at this
      exact hc.2.ne this
  have hinj : InjOn u {p | p ∉ Pm ∪ Pp ∧ v p = c} := fun p hp p' hp' e => by
    by_contra hne
    exact hn3 ⟨(p, p'), ⟨hne, hE p hp.1 hp.2, hE p' hp'.1 hp'.2, e, hp.2.trans hp'.2.symm⟩, hp.2⟩
  refine ⟨by_contra fun hne => hn1 ⟨Ioo_subset_Icc_self hc, hne⟩, hinj, ?_⟩
  obtain ⟨s, hs, hsw⟩ := hBw (c.re, c.im) (fun hp => hn2 ⟨_, hp, by simp⟩) hc
  simp only [Complex.re_add_im] at hs
  simp only [stripForm, Complex.re_add_im] at hsw
  rw [hsw]
  refine ⟨(Finset.nodup _).map_on fun p hp p' hp' e => hinj ((hs p).1 hp) ((hs p').1 hp') e,
    fun a ha => ?_⟩
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 ha
  obtain ⟨hp1, hp2⟩ := (hs p).1 hp
  have hnZ : u p ∉ Zs := fun hm => hn4 ⟨p, hm, hp2⟩
  exact ⟨fun h0 => hnZ ((hZs _).2 ⟨h0, fun e => hE p hp1 hp2 (Or.inr ((h.eq_puncture_iff p).1 e))⟩),
    hnZ⟩

/-- **The interior part of the adjunction**, with the counts over discs that it comes from. -/
theorem exists_interior_count (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (hw : IsTautological H Pm Pp u v w)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver N)
    (hV : IsAngularField H V) {n : H.Surface → ℤ} (hn : H.IsDomain u n) {FR : ℂ → ℂ}
    (hFRc : ContinuousOn FR (closedBall 0 1))
    (hFR : IsGlued (closedBall 0 1) (diskExtension w) (diskExtension w)
      (fun φ z => selfIncidence V φ.1 (diskExtension w z)) FR) :
    ∃ (ρ₀ : ℝ) (W : ℤ) (C : Finset ℂ) (δ : ℂ → ℕ), ρ₀ < 1 ∧
      HasLocalCounts H V Pm Pp v w C δ ∧
      (∀ z : ℂ, ρ₀ ≤ ‖z‖ → ‖z‖ ≤ 1 → FR z = 0 →
        ‖z‖ = 1 ∧ H.puncture ∈ points (diskExtension w z)) ∧
      (∀ ρ ∈ Ico ρ₀ 1, HasWinding (fun z => FR (ρ * z)) W) ∧
      W = fieldSum H V n + ramification H Pm Pp v {c | c.re ∈ Ioo (0 : ℝ) 1} + 2 * ∑ c ∈ C, δ c ∧
      (∑ c ∈ C, δ c = 0 ↔ InjOn (fun q => (u q, v q)) (Pm ∪ Pp ∪ E)ᶜ ∧
        ∀ c : ℂ, c.re ∈ Ioo (0 : ℝ) 1 → IsImmersedOver u v c) := by
  classical
  have := h.source.1
  have := h.source.2
  have hZf : {b : H.Surface | V b = 0 ∧ b ≠ H.puncture}.Finite :=
    hV.finite_zeros.subset fun b hb => hb.1
  set Zs := hZf.toFinset
  have hZs : ∀ b, b ∈ Zs ↔ V b = 0 ∧ b ≠ H.puncture := fun b => hZf.mem_toFinset
  have hoff : ∀ b ∈ Zs, b ∉ H.alphaSet ∪ H.betaSet := fun b hb hm =>
    hV.ne_zero hm ((hZs b).1 hb).2 ((hZs b).1 hb).1
  have hw' : ContinuousOn (diskExtension w) (closedBall 0 1) :=
    MultiplicityUnique.continuousOn_diskExtension w
  choose Fb hFbc hFb using fun b : H.Surface => exists_isGlued_resultant
    (isCompact_closedBall (0 : ℂ) 1) (fun z hz t ht =>
      (convex_closedBall (0 : ℂ) 1).smul_mem_of_zero_mem (mem_closedBall_self zero_le_one) hz ht)
    hw' (continuousOn_const (c := SymmetricProductSpace.mk fun _ : Fin 1 => b))
  obtain ⟨C, hC, hCout⟩ := exists_special_points h hw hJ hV hZs
  have hloc : ∀ c ∈ C, ∃ (δ : ℕ) (P : H.Surface → ℤ),
      (∀ b ∈ Zs, HasOrder (Fb b) (stripMap c) (P b)) ∧
      HasOrder FR (stripMap c) (((H.genus - {p | p ∉ Pm ∪ Pp ∧ v p = c}.ncard + 2 * δ : ℕ) : ℤ) +
        ∑ b ∈ Zs, fieldDegree V b * P b) ∧
      (δ = 0 ↔ InjOn u {p | p ∉ Pm ∪ Pp ∧ v p = c} ∧ IsImmersedOver u v c) := by
    intro c hc
    obtain ⟨r, K, q, m, Φ, hs⟩ := exists_cycles h hJ (hC c hc)
    obtain ⟨δ, P, hP, hF, hδ⟩ := hs.exists_local_count h hw hJ hV (hC c hc) hFRc hFR hZs
      (fun b _ => hFbc b) fun b _ => hFb b
    refine ⟨δ, P, hP, hF, hδ.trans (and_congr ?_ (hs.isImmersedCycles_iff h (hC c hc)))⟩
    rw [hs.fibre_eq.2]
    exact ⟨by rintro hi _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ e; exact congrArg q (hi e),
      fun hi i j e => hs.fibre_eq.1 (hi ⟨i, rfl⟩ ⟨j, rfl⟩ e)⟩
  choose! δc P hP hF hδc using hloc
  -- the zeros inside
  set D := C.image stripMap with hDdef
  have hD : ∀ z ∈ D, ‖z‖ < 1 := fun z hz => by
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hz
    exact norm_stripMap_lt (hC c hc).1 (hC c hc).2
  have hinjC : InjOn stripMap ↑C := fun a ha b hb e => by
    rw [← stripInv_stripMap (Ioo_subset_Icc_self (hC a ha)), e,
      stripInv_stripMap (Ioo_subset_Icc_self (hC b hb))]
  have hgood : ∀ z : ℂ, ‖z‖ < 1 → z ∉ D →
      FR z ≠ 0 ∧ ∀ b ∈ Zs, Fb b z ≠ 0 := by
    intro z hz hzD
    have hzs : stripMap (stripInv z) = z := FloerAnalysis.StripDisc.stripMap_stripInv
      (fun e => by simp [e] at hz) fun e => by simp [e] at hz
    obtain ⟨-, -, hnd, hpts⟩ := hCout (stripInv z) ⟨re_stripInv_pos hz, re_stripInv_lt_one hz⟩
      fun hc => hzD (Finset.mem_image.2 ⟨_, hc, hzs⟩)
    rw [hzs] at hnd hpts
    have hzK : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    refine ⟨fun h0 => ?_, fun b hb h0 => ?_⟩
    · rcases selfIncidence_eq_zero_cases hFR hzK h0 with h1 | ⟨a, ha, h1⟩
      · exact h1 hnd
      · exact (hpts a ha).1 h1
    · obtain ⟨ψ, hψ, h₁, h₂⟩ := exists_chart_two (diskExtension w z)
        (SymmetricProductSpace.mk fun _ : Fin 1 => b)
      obtain ⟨a, ha, ha'⟩ := (resultant_eq_zero_iff (φ := ψ) h₁ h₂).1
        (((hFb b).eq_zero_iff (φ := ⟨ψ, hψ⟩) hzK ⟨h₁, h₂⟩).1 h0)
      obtain ⟨i, rfl⟩ := mem_points_mk.1 ha'
      exact (hpts b ha).2 hb
  -- the domain at the zeros
  have hnb : ∀ b ∈ Zs, n b = ∑ c ∈ C, P c b := by
    intro b hb
    have h1 := (hasWindingAt_iff_of_isGlued (hFb b)).1 (hasWindingAt_domain h hw hJ hn (hoff b hb))
    have h2 := hasWinding_sum_order D hD (fun z => P (stripInv z) b) (g := Fb b) (fun z hz hzD => by
        refine ⟨hFbc b z hz, ?_⟩
        rcases (mem_closedBall_zero_iff.1 hz).lt_or_eq with hlt | heq
        · exact (hgood z hlt hzD).2 b hb
        · intro h0
          obtain ⟨ψ, hψ, h₁, h₂⟩ := exists_chart_two (diskExtension w z)
            (SymmetricProductSpace.mk fun _ : Fin 1 => b)
          obtain ⟨a, ha, ha'⟩ := (resultant_eq_zero_iff (φ := ψ) h₁ h₂).1
            (((hFb b).eq_zero_iff (φ := ⟨ψ, hψ⟩) hz ⟨h₁, h₂⟩).1 h0)
          obtain ⟨i, rfl⟩ := mem_points_mk.1 ha'
          exact notMem_points_sphere h hw (hoff b hb) heq ha) fun z hz => by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hz
        rw [stripInv_stripMap (Ioo_subset_Icc_self (hC c hc))]
        exact hP c hc b hb
    rw [h1.unique h2, hDdef, Finset.sum_image hinjC]
    exact Finset.sum_congr rfl fun c hc => by
      rw [stripInv_stripMap (Ioo_subset_Icc_self (hC c hc))]
  -- a radius beyond all zeros
  obtain ⟨ρ₀, hρ0, hρ1, hρD⟩ : ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 1 ∧ ∀ z ∈ D, ‖z‖ < ρ₀ := by
    obtain ⟨ε, hε, hεD⟩ := Metric.eventually_nhds_iff.1
      ((Finset.eventually_all D).2 fun z hz => eventually_gt_nhds (hD z hz))
    refine ⟨max (1 / 2) (1 - ε / 2), lt_max_of_lt_left (by norm_num),
      max_lt (by norm_num) (by linarith), fun z hz => ?_⟩
    exact (hεD (y := 1 - ε / 2) (by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hε)]
      linarith) z hz).trans_le (le_max_right _ _)
  refine ⟨ρ₀, ∑ c ∈ C, (((H.genus - {p | p ∉ Pm ∪ Pp ∧ v p = c}.ncard + 2 * δc c : ℕ) : ℤ) +
      ∑ b ∈ Zs, fieldDegree V b * P c b), C, δc, hρ1,
    hasLocalCounts_of_orders hFRc hFR hZs (fun b _ => hFbc b) (fun b _ => hFb b) hC
      (fun c hc hnc => (hCout c hc hnc).1) hgood hP hF, fun z hz hz1 h0 => ?_, fun ρ hρ => ?_,
    ?_, ?_⟩
  · have hz' : ‖z‖ = 1 := hz1.antisymm <| not_lt.1 fun hlt =>
      (hgood z hlt fun hD' => ((hρD z hD').trans_le hz).false).1 h0
    exact ⟨hz', selfIncidence_ne_zero_sphere h hw hV hFR hz' h0⟩
  · have hin : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ.2
    have hres := hasWinding_sum_order_disc (hρ0.trans_le hρ.1) D
      (fun a => ((H.genus - {p | p ∉ Pm ∪ Pp ∧ v p = stripInv a}.ncard +
          2 * δc (stripInv a) : ℕ) : ℤ) + ∑ b ∈ Zs, fieldDegree V b * P (stripInv a) b)
      (G := FR) (a := 0) (fun z hz => mem_ball_zero_iff.2 ((hρD z hz).trans_le hρ.1))
      (fun z hz hzD =>
        ⟨(hFRc.continuousAt (closedBall_mem_nhds_of_mem (hin hz))).continuousWithinAt,
        (hgood z (mem_ball_zero_iff.1 (hin hz)) hzD).1⟩) fun a ha => by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 ha
        rw [stripInv_stripMap (Ioo_subset_Icc_self (hC c hc))]
        exact hF c hc
    simp only [zero_add] at hres
    rw [hDdef, Finset.sum_image hinjC] at hres
    rwa [Finset.sum_congr rfl (g := fun c => ((H.genus - {p | p ∉ Pm ∪ Pp ∧ v p = c}.ncard +
        2 * δc c : ℕ) : ℤ) + ∑ b ∈ Zs, fieldDegree V b * P c b) fun c hc => by
      rw [stripInv_stripMap (Ioo_subset_Icc_self (hC c hc))]] at hres
  · have hfs : fieldSum H V n = ∑ c ∈ C, ∑ b ∈ Zs, fieldDegree V b * P c b := by
      rw [fieldSum, finsum_mem_eq_finite_toFinset_sum _ hZf, Finset.sum_comm]
      exact Finset.sum_congr rfl fun b hb => by rw [hnb b hb, Finset.mul_sum]
    have hram : ramification H Pm Pp v {c | c.re ∈ Ioo (0 : ℝ) 1} =
        ∑ c ∈ C, (H.genus - {p | p ∉ Pm ∪ Pp ∧ v p = c}.ncard) := by
      refine finsum_mem_eq_sum_of_subset _ ?_ fun c hc => hC c hc
      rintro c ⟨hc, hne⟩
      by_contra hcC
      exact hne (Nat.sub_eq_zero_of_le (hCout c hc hcC).1.ge)
    rw [hfs, hram]
    push_cast
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
    ring
  · simp only [Finset.sum_eq_zero_iff]
    constructor
    · intro h0
      refine ⟨fun p hp p' hp' e => ?_, fun c hc => ?_⟩
      · obtain ⟨eu, ev⟩ := Prod.ext_iff.1 e
        have hpP : p ∉ Pm ∪ Pp := fun hh => hp (Or.inl hh)
        have hpP' : p' ∉ Pm ∪ Pp := fun hh => hp' (Or.inl hh)
        by_cases hre : (v p).re ∈ Ioo (0 : ℝ) 1
        · by_cases hc : v p ∈ C
          · exact ((hδc _ hc).1 (h0 _ hc)).1 ⟨hpP, rfl⟩ ⟨hpP', ev.symm⟩ eu
          · exact (hCout _ hre hc).2.1 ⟨hpP, rfl⟩ ⟨hpP', ev.symm⟩ eu
        · refine h.eq_of_edge hpP hpP' ?_ ev eu fun he => hp (Or.inr ((h.eq_puncture_iff p).1 he))
          have hI := h.strip p hpP
          by_contra! hne
          exact hre ⟨hI.1.lt_of_ne' hne.1, hI.2.lt_of_ne hne.2⟩
      · by_cases hcC : c ∈ C
        · exact ((hδc c hcC).1 (h0 c hcC)).2
        · obtain ⟨r, K, q, m, Φ, hs⟩ := exists_cycles h hJ hc
          refine (hs.isImmersedCycles_iff h hc).1 fun j hj => ?_
          have hcard := (hCout c hc hcC).1
          have hsum := hs.sum_pred
          rw [hcard, Nat.sub_self] at hsum
          have := (Finset.sum_eq_zero_iff.1 hsum) j (Finset.mem_univ j)
          omega
    · rintro ⟨hinj, himm⟩ c hc
      refine (hδc c hc).2 ⟨fun p hp p' hp' e => ?_, himm c (hC c hc)⟩
      refine hinj ?_ ?_ (Prod.ext e (hp.2.trans hp'.2.symm))
      · exact fun hh => hh.elim hp.1 fun hE => by
          have := h.re_east hE; rw [hp.2] at this; exact (hC c hc).2.ne this
      · exact fun hh => hh.elim hp'.1 fun hE => by
          have := h.re_east hE; rw [hp'.2] at this; exact (hC c hc).2.ne this

end BorderedFloer.Strips.Adjunction
