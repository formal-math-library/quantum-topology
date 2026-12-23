/-
The branch discs carry all the ramification of nearby curves.
-/
import Canon.Lemmas.Analysis.Complex.LocalFibres
import Canon.Lemmas.BorderedFloer.Strips.Ramification.Basic
import Canon.Lemmas.BorderedFloer.Strips.Source.Approximation
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Where nearby curves branch

The branch discs of an embedded curve carry all its ramification.  A lift of the unfolded power to a
nearby curve carries the same amount, at the critical points of the polynomial.  So if the nearby
curves have the Euler characteristic of the curve, late ones are unbranched over every point away
from the branch values.

## Main results

* `HolomorphicLocalFibres.eventually_exists_finset`: the preimages near a critical point.
* `BorderedFloer.Strips.IsSimpleCurve.ncard_add_sum_le`: what given preimages take from the sheets.
* `BorderedFloer.Strips.IsEmbeddedApproximation.eventually_unbranched`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Metric

noncomputable section

namespace HolomorphicLocalFibres

/-- Near a zero of order `k` of the derivative every nearby value is taken at least `k + 1`
times. -/
theorem eventually_exists_finset {f S : ℂ → ℂ} {z : ℂ} {k : ℕ} (hf : AnalyticAt ℂ f z)
    (hS : AnalyticAt ℂ S z) (hS0 : S z ≠ 0)
    (hd : ∀ᶠ a in 𝓝 z, deriv f a = (a - z) ^ k * S a) {U : Set ℂ} (hU : U ∈ 𝓝 z) :
    ∀ᶠ w in 𝓝[≠] f z, ∃ s : Finset ℂ, s.card = k + 1 ∧ ↑s ⊆ U ∧ ∀ a ∈ s, f a = w := by
  classical
  have hne : ¬ ∀ᶠ a in 𝓝 z, f a = f z := fun hc => by
    have h0 : ∀ᶠ a in 𝓝 z, deriv f a = 0 := by
      filter_upwards [hc.eventually_nhds] with a ha
      rw [Filter.EventuallyEq.deriv_eq (f := fun _ => f z) ha, deriv_const]
    obtain ⟨a, ⟨h1, h2, h3⟩, hne⟩ := (((h0.and (hd.and (hS.continuousAt.eventually_ne hS0))
      ).filter_mono (nhdsWithin_le_nhds (s := {z}ᶜ))).and self_mem_nhdsWithin).exists
    exact mul_ne_zero (pow_ne_zero _ (sub_ne_zero.2 hne)) h3 (h2.symm.trans h1)
  obtain ⟨n, φ, hn, hφ, hφ0, hdφ, hfφ⟩ := exists_coordinate_pow hf hne
  -- the exponent
  have hnk : n = k + 1 := by
    have h1 : analyticOrderAt (deriv f) z = k :=
      (hf.deriv.analyticOrderAt_eq_natCast).2 ⟨S, hS, hS0, by simpa [smul_eq_mul] using hd⟩
    have hord : analyticOrderAt φ z = 1 := by
      simpa [hφ0] using (hφ.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hdφ)
    have h2 : analyticOrderAt (deriv f) z = (n - 1 : ℕ) := by
      have hev : deriv f =ᶠ[𝓝 z] fun a => (φ a) ^ (n - 1) * ((n : ℂ) * deriv φ a) := by
        filter_upwards [hfφ.eventually_nhds, hφ.eventually_analyticAt] with a ha ha'
        rw [Filter.EventuallyEq.deriv_eq (f := fun b => f z + φ b ^ n) ha,
          deriv_const_add', deriv_fun_pow ha'.differentiableAt]
        ring
      rw [analyticOrderAt_congr hev]
      rw [show (fun a => φ a ^ (n - 1) * ((n : ℂ) * deriv φ a)) =
        φ ^ (n - 1) * ((fun _ => (n : ℂ)) * deriv φ) from rfl]
      rw [analyticOrderAt_mul (hφ.pow _) (analyticAt_const.mul hφ.deriv), analyticOrderAt_pow hφ,
        hord, ((analyticAt_const (v := (n : ℂ))).mul hφ.deriv).analyticOrderAt_eq_zero.2
          (mul_ne_zero (Nat.cast_ne_zero.2 hn.ne') hdφ)]
      simp
    rw [h1, Nat.cast_inj] at h2
    omega
  subst hnk
  -- the coordinate takes the roots of small increments
  have hs := hφ.hasStrictDerivAt.hasStrictFDerivAt_equiv hdφ
  set e := hs.toOpenPartialHomeomorph φ
  have he : (e : ℂ → ℂ) = φ := hs.toOpenPartialHomeomorph_coe
  obtain ⟨W, hWsub, hWo, hzW⟩ := _root_.mem_nhds_iff.1 (inter_mem hU (inter_mem
    (e.open_source.mem_nhds hs.mem_toOpenPartialHomeomorph_source) hfφ))
  have hW' : IsOpen (e '' W) := e.isOpen_image_of_subset_source hWo fun a ha => (hWsub ha).2.1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW' 0 ⟨z, hzW, by rw [he, hφ0]⟩
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (f z) (pow_pos hε (k + 1))),
    self_mem_nhdsWithin] with w hw hwne
  set a := w - f z
  have ha0 : a ≠ 0 := sub_ne_zero.2 hwne
  have hroot := Complex.isPrimitiveRoot_exp (k + 1) (Nat.succ_ne_zero k)
  obtain ⟨r, hr⟩ : ∃ r : ℂ, r ^ (k + 1) = a := ⟨_, Complex.cpow_nat_inv_pow a (Nat.succ_ne_zero k)⟩
  set roots := (Polynomial.nthRoots (k + 1) a).toFinset
  have hcard : roots.card = k + 1 := by
    rw [Multiset.toFinset_card_of_nodup (hroot.nthRoots_nodup ha0), hroot.card_nthRoots,
      if_pos ⟨r, hr⟩]
  have hlift : ∀ c ∈ roots, ∃ b ∈ W, φ b = c ∧ f b = w := fun c hc => by
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots (Nat.succ_pos k)] at hc
    have hcε : ‖c‖ < ε := by
      refine lt_of_pow_lt_pow_left₀ (k + 1) hε.le ?_
      rw [← norm_pow, hc]
      exact mem_ball_iff_norm.1 hw
    obtain ⟨b, hb, hbc⟩ := hball (mem_ball_zero_iff.2 hcε)
    rw [he] at hbc
    exact ⟨b, hb, hbc, by rw [(hWsub hb).2.2, hbc, hc]; simp [a]⟩
  choose! g hgW hgφ hgf using hlift
  refine ⟨roots.image g, ?_, fun b hb => ?_, fun b hb => ?_⟩
  · rw [Finset.card_image_of_injOn fun c hc c' hc' h => by rw [← hgφ c hc, h, hgφ c' hc'], hcard]
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
    exact (hWsub (hgW c hc)).1
  · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hb
    exact hgf c hc

end HolomorphicLocalFibres

namespace Polynomial

/-- The zeros of the derivative of a monic polynomial of degree `m` with small lower coefficients
are near zero, and their orders add up to `m - 1`. -/
theorem eventually_exists_critical {m : ℕ} (hm : 0 < m) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ b in 𝓝 (0 : Fin (m - 1) → ℂ), ∃ (C : Finset ℂ) (k : ℂ → ℕ),
      ∑ z ∈ C, k z = m - 1 ∧ ∀ z ∈ C, ‖z‖ < r ∧ ∃ S : ℂ → ℂ, AnalyticAt ℂ S z ∧ S z ≠ 0 ∧
        ∀ a, deriv (fun t : ℂ => t ^ m + ∑ j : Fin (m - 1), b j * t ^ (j : ℕ)) a =
          (a - z) ^ k z * S a := by
  classical
  have hsmall : ∀ᶠ b in 𝓝 (0 : Fin (m - 1) → ℂ),
      ∑ j : Fin (m - 1), ‖b j‖ * (j : ℕ) / r ^ (m - (j : ℕ)) < m := by
    refine Tendsto.eventually_lt_const (v := (0 : ℝ)) (by exact_mod_cast hm) ?_
    have hc : Continuous fun b : Fin (m - 1) → ℂ =>
        ∑ j : Fin (m - 1), ‖b j‖ * (j : ℕ) / r ^ (m - (j : ℕ)) := by fun_prop
    simpa using hc.tendsto 0
  filter_upwards [hsmall] with b hb
  set p : ℂ[X] := X ^ m + ∑ j : Fin (m - 1), Polynomial.C (b j) * X ^ (j : ℕ)
  have hlow : (∑ j : Fin (m - 1), Polynomial.C (b j) * X ^ (j : ℕ)).degree <
    ((m : ℕ) : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt ((Finset.sup_lt_iff (WithBot.bot_lt_coe m)).2 fun j _ => ?_)
    refine (degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact WithBot.coe_lt_coe.2 (show (j : ℕ) < m by omega)
  have hpd : p.natDegree = m :=
    natDegree_eq_of_degree_eq_some
      (by rw [degree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), degree_X_pow])
  set q := derivative p
  have hqd : q.natDegree = m - 1 := by rw [natDegree_derivative, hpd]
  have hqe : ∀ a, q.eval a = (m : ℂ) * a ^ (m - 1) +
      ∑ j : Fin (m - 1), b j * ((j : ℕ) : ℂ) * a ^ ((j : ℕ) - 1) := fun a => by
    simp [q, p, derivative_X_pow, eval_finsetSum, mul_assoc]
  have hderiv : ∀ a, deriv (fun t : ℂ => t ^ m + ∑ j : Fin (m - 1), b j * t ^ (j : ℕ)) a =
    q.eval a := fun a => by
    rw [← p.deriv]
    congr 1
    funext t
    simp [p, eval_finsetSum]
  have hq0 : q ≠ 0 := fun h0 => by
    have h1 := derivative_eq_zero.1 h0
    rw [hpd] at h1
    omega
  have hroot : ∀ z ∈ q.roots, ‖z‖ < r := fun z hz => by
    by_contra hle
    rw [not_lt] at hle
    have hz0 : 0 < ‖z‖ := hr.trans_le hle
    have h0 : q.eval z = 0 := (mem_roots hq0).1 hz
    rw [hqe, add_eq_zero_iff_eq_neg] at h0
    have h1 := congrArg norm h0
    rw [norm_neg, norm_mul, norm_pow, Complex.norm_natCast] at h1
    have h2 : ‖∑ j : Fin (m - 1), b j * ((j : ℕ) : ℂ) * z ^ ((j : ℕ) - 1)‖ ≤
        ‖z‖ ^ (m - 1) * ∑ j : Fin (m - 1), ‖b j‖ * (j : ℕ) / r ^ (m - (j : ℕ)) := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
      rcases Nat.eq_zero_or_pos (j : ℕ) with hj | hj
      · simp [hj]
      · have hexp : ‖z‖ ^ (m - 1) = ‖z‖ ^ ((j : ℕ) - 1) * ‖z‖ ^ (m - (j : ℕ)) := by
          rw [← pow_add]
          congr 1
          omega
        rw [mul_div_assoc', le_div_iff₀ (pow_pos hr _), hexp]
        calc ‖b j‖ * (j : ℕ) * ‖z‖ ^ ((j : ℕ) - 1) * r ^ (m - (j : ℕ))
            ≤ ‖b j‖ * (j : ℕ) * ‖z‖ ^ ((j : ℕ) - 1) * ‖z‖ ^ (m - (j : ℕ)) := by gcongr
          _ = _ := by ring
    rw [← h1, mul_comm] at h2
    exact (not_lt.2 (le_of_mul_le_mul_left h2 (pow_pos hz0 _))) hb
  refine ⟨q.roots.toFinset, fun z => q.rootMultiplicity z, ?_, fun z hz => ?_⟩
  · simp_rw [← count_roots]
    rw [Multiset.toFinset_sum_count_eq, IsAlgClosed.card_roots_eq_natDegree, hqd]
  · obtain ⟨S, hS, hSz⟩ := q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hq0 z
    refine ⟨hroot z (Multiset.mem_toFinset.1 hz), fun a => S.eval a, ?_, fun h => hSz
      (dvd_iff_isRoot.2 h), fun a => ?_⟩
    · exact S.differentiable.analyticAt z
    · rw [hderiv]
      conv_lhs => rw [hS]
      simp

end Polynomial

open HeegaardFloer DiscBranchedCover EuclideanHalfSpace AlgebraicTopology

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {J : H.StructureFamily} {Jn : ℕ → H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

namespace IsSimpleCurve

/-- Nearby values of the strip go to nearby values of the disc other than the one at the point. -/
theorem tendsto_toDisc_punctured {c : ℂ} (hc : c.re ∈ Ioo (0 : ℝ) 1) :
    Tendsto StripCover.toDisc (𝓝[≠] c) (𝓝[≠] StripCover.toDisc c) ∧
      ∀ᶠ c' in 𝓝[≠] c, c'.re ∈ Ioo (0 : ℝ) 1 := by
  have hev : ∀ᶠ c' in 𝓝[≠] c, c'.re ∈ Ioo (0 : ℝ) 1 :=
    nhdsWithin_le_nhds ((isOpen_Ioo.preimage Complex.continuous_re).mem_nhds hc)
  refine ⟨tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩, hev⟩
  · have : ContinuousAt StripCover.toDisc c := ContinuousAt.div (by fun_prop) (by fun_prop)
      (StripCover.exp_add_I_ne_zero (Ioo_subset_Icc_self hc))
    exact this.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [hev, self_mem_nhdsWithin] with c' h1 h2 h
    exact h2 (StripCover.toDisc_inj (Ioo_subset_Icc_self h1) (Ioo_subset_Icc_self hc) h)

/-- **Preimages take sheets.** If near each of some preimages of a point there are `k j + 1`
preimages of each nearby point, they miss `∑ k j` of the sheets. -/
theorem ncard_add_sum_le (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {c : ℂ}
    (hc : c.re ∈ Ioo (0 : ℝ) 1) {α : Type*} (A : Finset α) {p : α → X} (hp : InjOn p A)
    (hv : ∀ a ∈ A, p a ∉ Pm ∪ Pp ∧ v (p a) = c) {n : α → ℕ}
    (hn : ∀ a ∈ A, ∀ U ∈ 𝓝 (p a), ∀ᶠ c' in 𝓝[≠] c, ∃ s : Finset X, s.card = n a + 1 ∧ ↑s ⊆ U ∧
      ∀ q ∈ s, q ∉ Pm ∪ Pp ∧ v q = c') :
    {q | q ∉ Pm ∪ Pp ∧ v q = c}.ncard + ∑ a ∈ A, n a ≤ H.genus := by
  classical
  have := h.source.1
  have := h.source.2
  obtain ⟨hle, -, -⟩ := h.fibre_bounds
  obtain ⟨htend, hstrip⟩ := tendsto_toDisc_punctured hc
  have hfin := (hle c (Ioo_subset_Icc_self hc)).1
  set F := hfin.toFinset
  have hF : ∀ q, q ∈ F ↔ q ∉ Pm ∪ Pp ∧ v q = c := fun q => hfin.mem_toFinset
  have hone : ∀ q ∈ F, ∀ U ∈ 𝓝 q, ∀ᶠ c' in 𝓝[≠] c, ∃ s : Finset X, s.card = 1 ∧ ↑s ⊆ U ∧
      ∀ q ∈ s, q ∉ Pm ∪ Pp ∧ v q = c' := by
    intro q hq U hU
    obtain ⟨m, hm, hfib⟩ :=
      h.isStripMap.isDiscMap.exists_local_fibres h.isStripMap.isNowhereConstant q
    obtain ⟨U', hU', -, -, -, -, hev⟩ := hfib U hU
    rw [StripCover.IsStripMap.completion_of_notMem ((hF q).1 hq).1, ((hF q).1 hq).2] at hev
    filter_upwards [htend.eventually (nhdsWithin_le_nhds hev),
      htend.eventually self_mem_nhdsWithin, hstrip] with c' h1 h2 h3
    have hcard := (h1 (StripCover.norm_toDisc_le (Ioo_subset_Icc_self h3)) h2).1
    obtain ⟨r, hr, hrv⟩ := nonempty_of_ncard_ne_zero (hcard.trans_ne hm.ne')
    refine ⟨{r}, Finset.card_singleton r, by simpa using hU' hr, fun r' hr' => ?_⟩
    rw [Finset.mem_singleton.1 hr']
    exact (h.isStripMap.completion_fibre (Ioo_subset_Icc_self h3)).subset hrv
  set k' : X → ℕ := fun q => ∑ a ∈ A with p a = q, n a
  have hk : ∀ q ∈ F, ∀ U ∈ 𝓝 q, ∀ᶠ c' in 𝓝[≠] c, ∃ s : Finset X, s.card = k' q + 1 ∧ ↑s ⊆ U ∧
      ∀ q ∈ s, q ∉ Pm ∪ Pp ∧ v q = c' := by
    intro q hq U hU
    by_cases hqA : ∃ a ∈ A, p a = q
    · obtain ⟨a, ha, rfl⟩ := hqA
      have : k' (p a) = n a := by
        show ∑ a' ∈ A with p a' = p a, n a' = n a
        rw [show A.filter (fun a' => p a' = p a) = {a} from Finset.eq_singleton_iff_unique_mem.2
          ⟨Finset.mem_filter.2 ⟨ha, rfl⟩, fun a' ha' =>
            hp (Finset.mem_filter.1 ha').1 ha (Finset.mem_filter.1 ha').2⟩, Finset.sum_singleton]
      rw [this]
      exact hn a ha U hU
    · have : k' q = 0 := Finset.sum_eq_zero fun a ha =>
        absurd ⟨a, (Finset.mem_filter.1 ha).1, (Finset.mem_filter.1 ha).2⟩ hqA
      rw [this]
      exact hone q hq U hU
  obtain ⟨O, hO, hdisj⟩ := hfin.t2_separation
  obtain ⟨c', hs, hc'⟩ := (((Finset.eventually_all F).2 fun q hq =>
    hk q hq (O q) ((hO q).2.mem_nhds (hO q).1)).and hstrip).exists
  choose! s hcard hsub hsv using hs
  have hsdisj : (F : Set X).PairwiseDisjoint s := fun q hq q' hq' hne =>
    Finset.disjoint_left.2 fun r hr hr' => disjoint_left.1
      (hdisj ((hF q).1 hq) ((hF q').1 hq') hne) (hsub q hq hr) (hsub q' hq' hr')
  have hunion : (F.biUnion s).card ≤ H.genus := by
    obtain ⟨hfin', hle'⟩ := hle c' (Ioo_subset_Icc_self hc')
    refine le_trans ?_ hle'
    rw [← ncard_coe_finset]
    refine ncard_le_ncard (fun r hr => ?_) hfin'
    obtain ⟨q, hq, hrq⟩ := Finset.mem_biUnion.1 hr
    exact hsv q hq r hrq
  rw [Finset.card_biUnion hsdisj, Finset.sum_congr rfl hcard, Finset.sum_add_distrib,
    Finset.sum_const, smul_eq_mul, mul_one] at hunion
  have hmaps : ∀ a ∈ A, p a ∈ F := fun a ha => (hF _).2 (hv a ha)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps n, ncard_eq_toFinset_card _ hfin, add_comm]
  exact hunion

variable {ι κ : Type*} [Fintype ι]

open Classical in
/-- The branch discs hold all the ramification of a simple curve. -/
theorem genus_le_ncard_add (h : IsSimpleCurve H J x y ρs Pm Pp E u v)
    (D : DeformationData v ι κ) {c : ℂ} (hc : c.re ∈ Ioo (0 : ℝ) 1) :
    H.genus ≤ {q | q ∉ Pm ∪ Pp ∧ v q = c}.ncard +
      ∑ i ∈ Finset.univ.filter (fun i => D.value i = c), (D.order i - 1) := by
  have := h.source.1
  have := h.source.2
  obtain ⟨hle, -, hbad⟩ := h.fibre_bounds
  obtain ⟨htend, hstrip⟩ := tendsto_toDisc_punctured hc
  have hfin := (hle c (Ioo_subset_Icc_self hc)).1
  set F := hfin.toFinset
  have hF : ∀ q, q ∈ F ↔ q ∉ Pm ∪ Pp ∧ v q = c := fun q => hfin.mem_toFinset
  set f := StripCover.completion v Pm Pp
  set bd : X → ℕ := fun q =>
    1 + ∑ i ∈ Finset.univ.filter (fun i => (D.disc i).symm 0 = q), (D.order i - 1)
  have hloc : ∀ q ∈ F, ∃ U : Set X, IsOpen U ∧ q ∈ U ∧ ∀ c' ≠ c,
      {p | p ∈ U ∧ p ∉ Pm ∪ Pp ∧ v p = c'}.ncard ≤ bd q := by
    intro q hq
    obtain ⟨hqP, hqv⟩ := (hF q).1 hq
    have hqb : q ∉ (𝓡∂ 2).boundary X := fun hb => by
      rcases h.isStripMap.boundary q hb hqP with h' | h' <;> rw [hqv] at h'
      · exact hc.1.ne' h'
      · exact hc.2.ne h'
    by_cases hi : ∃ i, (D.disc i).symm 0 = q
    · obtain ⟨i, rfl⟩ := hi
      set Φ := D.disc i
      have h0 : (0 : ℂ) ∈ Φ.target :=
        D.closedBall_subset i (mem_closedBall_self (D.cut i).rOut_pos.le)
      have hvi : D.value i = c := by
        rw [← hqv, D.eq_pow i _ (Φ.map_target h0), Φ.right_inv h0,
          zero_pow (D.order_pos i).ne', add_zero]
      refine ⟨Φ.source, Φ.open_source, Φ.map_target h0, fun c' hc' => ?_⟩
      have hm : D.order i ≤ bd (Φ.symm 0) := by
        have := Finset.single_le_sum (f := fun j => D.order j - 1) (fun j _ => Nat.zero_le _)
          (show i ∈ Finset.univ.filter (fun j => (D.disc j).symm 0 = Φ.symm 0) by simp [Φ])
        simp only [bd]
        omega
      refine le_trans ?_ hm
      refine (ncard_le_ncard_of_injOn Φ (t := ↑(Polynomial.nthRoots (D.order i) (c' - c)).toFinset)
        (fun p hp => ?_) (Φ.injOn.mono fun p hp => hp.1)).trans ?_
      · simp [Polynomial.mem_nthRoots (D.order_pos i), ← hp.2.2, D.eq_pow i p hp.1, hvi, Φ]
      · rw [ncard_coe_finset]
        exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
    · set e := chartAt (EuclideanHalfSpace 2) q
      have he : e ∈ atlas (EuclideanHalfSpace 2) X := chart_mem_atlas _ q
      have hqe : q ∈ e.source := mem_chart_source _ q
      have hpos : 0 < (coord e q).im := (coord_im_nonneg e q).lt_of_ne' fun h' =>
        hqb ((coord_im_eq_zero_iff he hqe).1 h')
      have ht : ofComplex (coord e q) ∈ e.target := (coord_mem_half e hqe).2
      have hd : deriv (fun a => v (param e a)) (coord e q) ≠ 0 := fun h0 => by
        obtain ⟨i, hi1, hi2⟩ := D.critical e he _ hpos ht h0
        rw [param_coord e hqe] at hi1 hi2
        exact hi ⟨i, by rw [← hi2, (D.disc i).left_inv hi1]⟩
      obtain ⟨W, hW, hinj⟩ := HolomorphicLocalFibres.exists_injOn_of_deriv_ne_zero
        ((h.isStripMap.holomorphic e he).analyticAt
          (((isOpen_lt continuous_const Complex.continuous_im).inter
            (isOpen_preimage_target e)).mem_nhds ⟨hpos, ht⟩)) hd
      refine ⟨e.source ∩ coord e ⁻¹' interior W,
        (continuousOn_coord e).isOpen_inter_preimage e.open_source isOpen_interior,
        ⟨hqe, mem_interior_iff_mem_nhds.2 hW⟩, fun c' _ => ?_⟩
      refine le_trans ?_ (Nat.le_add_right 1 _)
      refine ((ncard_le_one ?_).2 fun a ha b hb => ?_)
      · exact ((h.isStripMap.isDiscMap.finite_fibre h.isStripMap.isNowhereConstant
          (StripCover.toDisc c')).subset fun p hp => by
            show f p = _
            rw [show f p = StripCover.toDisc (v p) from
              StripCover.IsStripMap.completion_of_notMem hp.2.1, hp.2.2])
      · rw [← param_coord e ha.1.1, hinj (interior_subset ha.1.2) (interior_subset hb.1.2)
          ((congrArg v (param_coord e ha.1.1)).trans ((ha.2.2.trans hb.2.2.symm).trans
            (congrArg v (param_coord e hb.1.1)).symm)),
          param_coord e hb.1.1]
  choose! U hUo hqU hUle using hloc
  set O := ⋃ q ∈ F, U q
  have hclosed : IsClosed (f '' Oᶜ) := ((isOpen_biUnion hUo).isClosed_compl.isCompact.image
    h.isStripMap.continuous_completion).isClosed
  have hmiss : StripCover.toDisc c ∈ (f '' Oᶜ)ᶜ := by
    rintro ⟨p, hp, hpc⟩
    have hpF : p ∈ F :=
      (hF p).2 ((h.isStripMap.completion_fibre (Ioo_subset_Icc_self hc)).subset hpc)
    exact hp (mem_biUnion hpF (hqU p hpF))
  have hgood : ∀ᶠ c' in 𝓝[≠] c, {q | q ∉ Pm ∪ Pp ∧ v q = c'}.ncard = H.genus := by
    filter_upwards [hstrip, nhdsWithin_le_nhds
      ((hbad.sdiff (t := {c})).isClosed.isOpen_compl.mem_nhds
      fun hh => hh.2 rfl), self_mem_nhdsWithin] with c' h1 h2 h3
    by_contra hne
    exact h2 ⟨⟨Ioo_subset_Icc_self h1, hne⟩, h3⟩
  obtain ⟨c', hc', hout, hne, hstr⟩ := (hgood.and ((htend.eventually
    (nhdsWithin_le_nhds (hclosed.isOpen_compl.mem_nhds hmiss))).and
      (eventually_mem_nhdsWithin.and hstrip))).exists
  have hcover : {q | q ∉ Pm ∪ Pp ∧ v q = c'} ⊆ ⋃ q ∈ F, {p | p ∈ U q ∧ p ∉ Pm ∪ Pp ∧ v p = c'} := by
    intro p hp
    have hpO : p ∈ O := by
      by_contra hpO
      exact hout ⟨p, hpO, by
        rw [show f p = StripCover.toDisc (v p) from
          StripCover.IsStripMap.completion_of_notMem hp.1, hp.2]⟩
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 hpO
    exact mem_biUnion hq ⟨hpq, hp⟩
  have hfin' : (⋃ q ∈ F, {p | p ∈ U q ∧ p ∉ Pm ∪ Pp ∧ v p = c'}).Finite :=
    F.finite_toSet.biUnion fun q _ => (hle c' (Ioo_subset_Icc_self hstr)).1.subset fun p hp => hp.2
  calc H.genus = {q | q ∉ Pm ∪ Pp ∧ v q = c'}.ncard := hc'.symm
    _ ≤ ∑ q ∈ F, {p | p ∈ U q ∧ p ∉ Pm ∪ Pp ∧ v p = c'}.ncard :=
        (ncard_le_ncard hcover hfin').trans (Finset.set_ncard_biUnion_le _ _)
    _ ≤ ∑ q ∈ F, bd q := Finset.sum_le_sum fun q hq => hUle q hq c' hne
    _ ≤ _ := by
        simp only [bd, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
        rw [ncard_eq_toFinset_card _ hfin]
        refine Nat.add_le_add_left ?_ _
        rw [← Finset.sum_biUnion fun q _ q' _ hne => Finset.disjoint_left.2 fun i hi hi' =>
          hne ((Finset.mem_filter.1 hi).2.symm.trans (Finset.mem_filter.1 hi').2)]
        refine Finset.sum_le_sum_of_subset fun i hi => ?_
        obtain ⟨q, hq, hiq⟩ := Finset.mem_biUnion.1 hi
        refine Finset.mem_filter.2 ⟨Finset.mem_univ i, ?_⟩
        have h0 : (0 : ℂ) ∈ (D.disc i).target :=
          D.closedBall_subset i (mem_closedBall_self (D.cut i).rOut_pos.le)
        rw [← ((hF q).1 hq).2, ← (Finset.mem_filter.1 hiq).2,
          D.eq_pow i _ ((D.disc i).map_target h0), (D.disc i).right_inv h0,
          zero_pow (D.order_pos i).ne', add_zero]

/-- A simple curve has no more ramification inside than its branch discs hold. -/
theorem ramification_le (h : IsSimpleCurve H J x y ρs Pm Pp E u v) (D : DeformationData v ι κ) :
    ramification H Pm Pp v {w | w.re ∈ Ioo (0 : ℝ) 1} ≤ ∑ i, (D.order i - 1) := by
  classical
  have := h.source.1
  have := h.source.2
  set T := Finset.univ.image D.value
  have hre : ∀ i, (D.value i).re ∈ Ioo (0 : ℝ) 1 := fun i => by
    have h0t : (0 : ℂ) ∈ (D.disc i).target :=
      D.closedBall_subset i (mem_closedBall_self (D.cut i).rOut_pos.le)
    have h1 := h.isStripMap.re_mem_Ioo (D.inside i _ ((D.disc i).map_target h0t))
    rwa [D.eq_pow i _ ((D.disc i).map_target h0t), (D.disc i).right_inv h0t,
      zero_pow (D.order_pos i).ne', add_zero] at h1
  have hzero : ∀ c' : ℂ, c'.re ∈ Ioo (0 : ℝ) 1 → c' ∉ T →
      H.genus - {q | q ∉ Pm ∪ Pp ∧ v q = c'}.ncard = 0 := fun c' hc' hcT => by
    have h' := h.genus_le_ncard_add D hc'
    rw [Finset.filter_false_of_mem (fun i _ hi => hcT
      (Finset.mem_image.2 ⟨i, Finset.mem_univ i, hi⟩)), Finset.sum_empty] at h'
    omega
  rw [ramification, finsum_mem_eq_sum_of_subset _ (t := T) ?_ fun c' hc' => ?_]
  · refine (Finset.sum_le_sum fun c' hc' => ?_).trans_eq
      (Finset.sum_fiberwise_of_maps_to (t := T) (g := D.value)
        (fun i _ => Finset.mem_image.2 ⟨i, Finset.mem_univ i, rfl⟩) fun i => D.order i - 1)
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc'
    have h' := h.genus_le_ncard_add D (hre i)
    omega
  · rintro c' ⟨hc', hne⟩
    by_contra hcT
    exact hne (hzero c' hc' hcT)
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc'
    exact hre i

omit [Fintype ι] in
/-- A simple curve whose ramification is used up on some points inside is unbranched over all
others. -/
theorem ncard_eq_of_ramification_le (h : IsSimpleCurve H J x y ρs Pm Pp E u v) {T : Finset ℂ}
    (hT : ∀ c ∈ T, c.re ∈ Ioo (0 : ℝ) 1)
    (hle : ramification H Pm Pp v {w | w.re ∈ Ioo (0 : ℝ) 1} ≤
      ∑ c ∈ T, (H.genus - {q | q ∉ Pm ∪ Pp ∧ v q = c}.ncard))
    {c : ℂ} (hc : c.re ∈ Icc (0 : ℝ) 1) (hcT : c ∉ T) :
    {q | q ∉ Pm ∪ Pp ∧ v q = c}.ncard = H.genus := by
  classical
  obtain ⟨hle', hline, hbad⟩ := h.fibre_bounds
  rcases hc.1.eq_or_lt' with h0 | h0
  · exact hline c (Or.inl h0)
  rcases hc.2.eq_or_lt with h1 | h1
  · exact hline c (Or.inr h1)
  by_contra hne
  set T' := (hbad.inter_of_left {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1}).toFinset ∪ insert c T
  have hT' : ∀ c' ∈ T', c'.re ∈ Ioo (0 : ℝ) 1 := fun c' hc' => by
    simp only [T', Finset.mem_union, Finite.mem_toFinset, Finset.mem_insert] at hc'
    rcases hc' with h' | rfl | h'
    · exact h'.2
    · exact ⟨h0, h1⟩
    · exact hT c' h'
  have hram : ramification H Pm Pp v {w | w.re ∈ Ioo (0 : ℝ) 1} =
      ∑ c' ∈ T', (H.genus - {q | q ∉ Pm ∪ Pp ∧ v q = c'}.ncard) :=
    finsum_mem_eq_sum_of_subset _ (fun c' ⟨hc', hne'⟩ => Finset.mem_union_left _ <|
      (Finite.mem_toFinset _).2 ⟨⟨Ioo_subset_Icc_self hc', fun heq => hne' (by
        show H.genus - _ = 0
        rw [heq, Nat.sub_self])⟩, hc'⟩) fun c' hc' => hT' c' hc'
  rw [hram] at hle
  have h2 := Finset.sum_le_sum_of_subset
    (f := fun c' => H.genus - {q | q ∉ Pm ∪ Pp ∧ v q = c'}.ncard)
    (show insert c T ⊆ T' from Finset.subset_union_right)
  rw [Finset.sum_insert hcT] at h2
  have h3 := (hle' c hc).2
  omega

end IsSimpleCurve

namespace IsEmbeddedApproximationOn

variable {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι κ : Type*} [Fintype ι]

/-- **The lifts carry the ramification.**  Late curves lack, over finitely many points near the
branch values, as many sheets as the branch discs hold. -/
theorem eventually_exists_ramified {O' : Set ℂ} {x' y' : H.Generator}
    {ρs' : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hA : IsEmbeddedApproximationOn H O' J Jn x y ρs x' y' ρs' Pm Pp E u v w Pmn Ppn En un vn)
    (D : DeformationData v ι κ) {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) {b : ℕ → ∀ i, Fin (D.order i - 1) → ℂ} (hb : Tendsto b atTop (𝓝 0))
    {Ψ : ∀ (_ : ι) (n : ℕ), ℂ → Xn n}
    (hΨ : ∀ i, ∀ᶠ n in atTop, ContinuousOn (Ψ i n) (closedBall 0 (r i)) ∧
      InjOn (Ψ i n) (closedBall 0 (r i)) ∧ ∀ z ∈ closedBall (0 : ℂ) (r i),
        Ψ i n z ∉ Pmn n ∪ Ppn n ∧
          vn n (Ψ i n z) = D.value i + (z ^ D.order i + ∑ j, b n i j * z ^ (j : ℕ)))
    (hlim : ∀ i, ∀ z ∈ closedBall (0 : ℂ) (r i),
      Tendsto (fun a : ℕ × ℂ => un a.1 (Ψ i a.1 a.2)) (atTop ×ˢ 𝓝[closedBall 0 (r i)] z)
        (𝓝 (u ((D.disc i).symm z))))
    {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ n in atTop, ∃ T : Finset ℂ,
      (∀ c ∈ T, c.re ∈ Ioo (0 : ℝ) 1 ∧ ∃ i, ‖c - D.value i‖ < σ) ∧
      ∑ i, (D.order i - 1) ≤ ∑ c ∈ T, (H.genus - {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = c}.ncard) := by
  classical
  have := hA.borderedRiemannSurface
  have := hA.compactSpace
  have hsc := hA.curve
  have hscn := hA.curves
  set p₀ : ι → X := fun i => (D.disc i).symm 0
  have h0t : ∀ i, (0 : ℂ) ∈ (D.disc i).target := fun i =>
    D.closedBall_subset i (mem_closedBall_self (D.cut i).rOut_pos.le)
  have hvalue : ∀ i, v (p₀ i) = D.value i := fun i => by
    rw [D.eq_pow i _ ((D.disc i).map_target (h0t i)), (D.disc i).right_inv (h0t i),
      zero_pow (D.order_pos i).ne', add_zero]
  have hinside : ∀ i, p₀ i ∉ (𝓡∂ 2).boundary X := fun i =>
    D.inside i _ ((D.disc i).map_target (h0t i))
  have hre : ∀ i, (D.value i).re ∈ Ioo (0 : ℝ) 1 := fun i => hvalue i ▸
    hsc.isStripMap.re_mem_Ioo (hinside i)
  have hval : ∀ i i', i ≠ i' → D.value i = D.value i' → u (p₀ i) ≠ u (p₀ i') := by
    intro i i' hne hv hu
    have hP : ∀ i, p₀ i ∉ Pm ∪ Pp := fun i h =>
      hinside i (hA.curve.punctures.2.1 (.inl h))
    have := eq_of_completion_eq hA.embedded hu (by
      rw [StripCover.IsStripMap.completion_of_notMem (hP i),
        StripCover.IsStripMap.completion_of_notMem (hP i'), hvalue, hvalue, hv])
      fun h => hinside i (hA.curve.punctures.2.1 (.inr h))
    exact disjoint_left.1 (D.disjoint hne) ((D.disc i).map_target (h0t i))
      (this ▸ (D.disc i').map_target (h0t i') : p₀ i ∈ (D.disc i').source)
  obtain ⟨O, hO, hdisj⟩ := (finite_range fun i => u (p₀ i)).t2_separation
  -- the values of late lifts on small discs
  have hO' : ∀ i, ∃ t > 0, t ≤ r i ∧ ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ < t →
      un n (Ψ i n z) ∈ O (u (p₀ i)) := fun i => by
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1
      ((hlim i 0 (mem_closedBall_self (hr i).le)).eventually ((hO _).2.mem_nhds (hO _).1))
    obtain ⟨t, ht, htb⟩ := Metric.mem_nhdsWithin_iff.1 hpb
    refine ⟨min t (r i), lt_min ht (hr i), min_le_right _ _, hpa.mono fun n hn z hz =>
      hab hn (htb ⟨mem_ball_zero_iff.2 (hz.trans_le (min_le_left _ _)),
        mem_closedBall_zero_iff.2 (hz.le.trans (min_le_right _ _))⟩)⟩
  choose t ht htr hOev using hO'
  -- the margin between different values
  obtain ⟨g, hg, hgap⟩ : ∃ g > 0, g ≤ σ ∧ ∀ i, (∀ i', D.value i ≠ D.value i' →
      2 * g ≤ ‖D.value i - D.value i'‖) ∧
      ∀ c, ‖c - D.value i‖ < g → c.re ∈ Ioo (0 : ℝ) 1 := by
    have hev : ∀ᶠ g in 𝓝[>] (0 : ℝ), g ≤ σ ∧ ∀ i, (∀ i', D.value i ≠ D.value i' →
        2 * g ≤ ‖D.value i - D.value i'‖) ∧ ∀ c, ‖c - D.value i‖ < g → c.re ∈ Ioo (0 : ℝ) 1 := by
      refine ((show ∀ᶠ g in 𝓝 (0 : ℝ), g ≤ σ from ge_mem_nhds hσ).filter_mono
        nhdsWithin_le_nhds).and
        (eventually_all.2 fun i => (eventually_all.2 fun i' => ?_).and ?_)
      · by_cases hii : D.value i = D.value i'
        · exact Eventually.of_forall fun g h => absurd hii h
        · exact ((show ∀ᶠ g in 𝓝 (0 : ℝ), g ≤ ‖D.value i - D.value i'‖ / 2 from ge_mem_nhds
            (half_pos (norm_pos_iff.2 (sub_ne_zero.2 hii)))).filter_mono nhdsWithin_le_nhds).mono
              fun g hg _ => by linarith
      · obtain ⟨d, hd, hsub⟩ := Metric.isOpen_iff.1
          (isOpen_Ioo.preimage Complex.continuous_re) (D.value i) (hre i)
        exact ((show ∀ᶠ g in 𝓝 (0 : ℝ), g < d from gt_mem_nhds hd).filter_mono
          nhdsWithin_le_nhds).mono fun g hg c hc =>
          hsub (mem_ball_iff_norm.2 (hc.trans hg))
    obtain ⟨g, hg, h⟩ := (eventually_mem_nhdsWithin.and hev).exists
    exact ⟨g, hg, h⟩
  have hcrit : ∀ i, ∃ t' > 0, t' ≤ t i ∧ ∀ᶠ n in atTop, ∀ z : ℂ, ‖z‖ < t' →
      ‖z ^ D.order i + ∑ j, b n i j * z ^ (j : ℕ)‖ < g := fun i => by
    have hc : Continuous fun a : (Fin (D.order i - 1) → ℂ) × ℂ =>
        a.2 ^ D.order i + ∑ j, a.1 j * a.2 ^ (j : ℕ) := by fun_prop
    have h0 := (hc.norm.tendsto (0, 0)).eventually
      (gt_mem_nhds (show ‖(0 : ℂ) ^ D.order i + ∑ j : Fin (D.order i - 1),
        (0 : Fin (D.order i - 1) → ℂ) j * (0 : ℂ) ^ (j : ℕ)‖ < g by
          simpa [zero_pow (D.order_pos i).ne'] using hg))
    rw [nhds_prod_eq, eventually_prod_iff] at h0
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := h0
    obtain ⟨d, hd, hdb⟩ := Metric.eventually_nhds_iff.1 hpb
    refine ⟨min d (t i), lt_min hd (ht i), min_le_right _ _, ?_⟩
    filter_upwards [(tendsto_pi_nhds.1 hb i).eventually hpa] with n hn z hz
    exact hab hn (hdb (by simpa using hz.trans_le (min_le_left _ _)))
  choose t' ht' htt' hgev using hcrit
  have hpoly : ∀ᶠ n in atTop, ∀ i, ∃ (C : Finset ℂ) (m : ℂ → ℕ), ∑ z ∈ C, m z = D.order i - 1 ∧
      ∀ z ∈ C, ‖z‖ < t' i ∧ ∃ S : ℂ → ℂ, AnalyticAt ℂ S z ∧ S z ≠ 0 ∧
        ∀ a, deriv (fun s : ℂ => s ^ D.order i + ∑ j, b n i j * s ^ (j : ℕ)) a =
          (a - z) ^ m z * S a := eventually_all.2 fun i =>
    (tendsto_pi_nhds.1 hb i).eventually (Polynomial.eventually_exists_critical (D.order_pos i)
      (ht' i))
  filter_upwards [hpoly, eventually_all.2 hΨ, eventually_all.2 hOev,
    eventually_all.2 hgev] with n hC hΨn hOn hgn
  choose C m hCsum hCz using hC
  -- the critical points and their values
  set A := (Finset.univ : Finset ι).sigma C
  set pt : (Σ _ : ι, ℂ) → Xn n := fun a => Ψ a.1 n a.2
  set W : (Σ _ : ι, ℂ) → ℂ := fun a =>
    D.value a.1 + (a.2 ^ D.order a.1 + ∑ j, b n a.1 j * a.2 ^ (j : ℕ))
  have hA' : ∀ a ∈ A, ‖a.2‖ < t' a.1 ∧ a.2 ∈ ball (0 : ℂ) (r a.1) := fun a ha => by
    have h := (hCz a.1 a.2 (Finset.mem_sigma.1 ha).2).1
    exact ⟨h, mem_ball_zero_iff.2 ((h.trans_le (htt' _)).trans_le (htr _))⟩
  have hW : ∀ a ∈ A, ‖W a - D.value a.1‖ < g ∧ pt a ∉ Pmn n ∪ Ppn n ∧ vn n (pt a) = W a :=
    fun a ha => ⟨by simpa [W] using hgn a.1 a.2 (hA' a ha).1,
      (hΨn a.1).2.2 a.2 (ball_subset_closedBall (hA' a ha).2)⟩
  have hinj : InjOn pt A := by
    intro a ha a' ha' haa
    have hi : a.1 = a'.1 := by
      by_contra hne
      have hvv : D.value a.1 = D.value a'.1 := by
        by_contra hvne
        have h3 := (hgap.2 a.1).1 a'.1 hvne
        have hWW : W a = W a' := by rw [← (hW a ha).2.2, ← (hW a' ha').2.2, haa]
        have h4 := norm_sub_le_norm_sub_add_norm_sub (D.value a.1) (W a) (D.value a'.1)
        rw [norm_sub_rev (D.value a.1) (W a)] at h4
        nth_rewrite 2 [hWW] at h4
        linarith [(hW a ha).1, (hW a' ha').1]
      refine disjoint_left.1 (hdisj (mem_range_self a.1) (mem_range_self a'.1)
        (hval _ _ hne hvv)) (hOn a.1 a.2 ((hA' a ha).1.trans_le (htt' _))) ?_
      show un n (pt a) ∈ _
      rw [haa]
      exact hOn a'.1 a'.2 ((hA' a' ha').1.trans_le (htt' _))
    obtain ⟨i, z⟩ := a
    obtain ⟨i', z'⟩ := a'
    subst hi
    exact congrArg _ ((hΨn i).2.1 (ball_subset_closedBall (hA' _ ha).2)
      (ball_subset_closedBall (hA' _ ha').2) haa)
  set num : ℂ → ℕ := fun c' => {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = c'}.ncard
  -- what they take over each value
  have hlow : ∀ c' : ℂ, c'.re ∈ Ioo (0 : ℝ) 1 →
      num c' + ∑ a ∈ A with W a = c', m a.1 a.2 ≤ H.genus := fun c' hc' => by
    refine (hscn n).ncard_add_sum_le hc' _ (hinj.mono fun a ha => (Finset.mem_filter.1 ha).1)
      (fun a ha => ⟨(hW a (Finset.mem_filter.1 ha).1).2.1,
        (hW a (Finset.mem_filter.1 ha).1).2.2.trans (Finset.mem_filter.1 ha).2⟩) ?_
    intro a ha U hU
    obtain ⟨haA, haW⟩ := Finset.mem_filter.1 ha
    obtain ⟨-, S, hS, hS0, hd⟩ := hCz a.1 a.2 (Finset.mem_sigma.1 haA).2
    have hnear : closedBall (0 : ℂ) (r a.1) ∈ 𝓝 a.2 :=
      closedBall_mem_nhds_of_mem (hA' a haA).2
    have hev := HolomorphicLocalFibres.eventually_exists_finset
      (f := fun s : ℂ => D.value a.1 + (s ^ D.order a.1 + ∑ j, b n a.1 j * s ^ (j : ℕ)))
      (Differentiable.analyticAt (by fun_prop) _) hS hS0
      (Eventually.of_forall fun s => by rw [deriv_const_add']; exact hd s)
      (inter_mem hnear (((hΨn a.1).1.continuousAt hnear).preimage_mem_nhds hU))
    rw [show D.value a.1 + (a.2 ^ D.order a.1 + ∑ j, b n a.1 j * a.2 ^ (j : ℕ)) = c'
      from haW] at hev
    filter_upwards [hev] with c'' ⟨s, hs, hsU, hsv⟩
    refine ⟨s.image (Ψ a.1 n), ?_, fun q hq => ?_, fun q hq => ?_⟩
    · rw [Finset.card_image_of_injOn ((hΨn a.1).2.1.mono fun z hz => (hsU hz).1), hs]
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hq
      exact (hsU hz).2
    · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨h1, h2⟩ := (hΨn a.1).2.2 z (hsU hz).1
      exact ⟨h1, h2.trans (hsv z hz)⟩
  refine ⟨A.image W, fun c hc => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
    exact ⟨(hgap.2 a.1).2 _ (hW a ha).1, a.1, (hW a ha).1.trans_le hgap.1⟩
  calc ∑ i, (D.order i - 1) = ∑ c ∈ A.image W, ∑ a ∈ A with W a = c, m a.1 a.2 := by
        rw [Finset.sum_fiberwise_of_maps_to fun a ha => Finset.mem_image_of_mem W ha,
          Finset.sum_sigma]
        exact Finset.sum_congr rfl fun i _ => (hCsum i).symm
    _ ≤ _ := Finset.sum_le_sum fun c hc => by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
        have := hlow (W a) ((hgap.2 a.1).2 _ (hW a ha).1)
        simp only [num] at this
        omega

end IsEmbeddedApproximationOn

namespace IsEmbeddedApproximation

variable {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)]
  {Pmn Ppn En : ∀ n, Set (Xn n)} {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
  {ι κ : Type*} [Fintype ι]

/-- **Late curves of the same Euler characteristic are unbranched away from the branch values.** -/
theorem eventually_unbranched (hA : IsEmbeddedApproximation H J Jn x y ρs Pm Pp E u v w
    Pmn Ppn En un vn)
    (D : DeformationData v ι κ)
    (hχ : ∀ᶠ n in atTop, eulerCharacteristic (Xn n) = eulerCharacteristic X) {r : ι → ℝ}
    (hr : ∀ i, 0 < r i) {b : ℕ → ∀ i, Fin (D.order i - 1) → ℂ} (hb : Tendsto b atTop (𝓝 0))
    {Ψ : ∀ (_ : ι) (n : ℕ), ℂ → Xn n}
    (hΨ : ∀ i, ∀ᶠ n in atTop, ContinuousOn (Ψ i n) (closedBall 0 (r i)) ∧
      InjOn (Ψ i n) (closedBall 0 (r i)) ∧ ∀ z ∈ closedBall (0 : ℂ) (r i),
        Ψ i n z ∉ Pmn n ∪ Ppn n ∧
          vn n (Ψ i n z) = D.value i + (z ^ D.order i + ∑ j, b n i j * z ^ (j : ℕ)))
    (hlim : ∀ i, ∀ z ∈ closedBall (0 : ℂ) (r i),
      Tendsto (fun a : ℕ × ℂ => un a.1 (Ψ i a.1 a.2)) (atTop ×ˢ 𝓝[closedBall 0 (r i)] z)
        (𝓝 (u ((D.disc i).symm z))))
    {σ : ℝ} (hσ : 0 < σ) :
    ∀ᶠ n in atTop, ∀ c : ℂ, c.re ∈ Icc (0 : ℝ) 1 → (∀ i, σ ≤ ‖c - D.value i‖) →
      {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = c}.ncard = H.genus := by
  filter_upwards [hχ, hA.toEmbeddedApproximationOn.eventually_exists_ramified D hr hb hΨ hlim hσ]
    with n hn ⟨T, hT, hsum⟩ c hc hcσ
  refine (hA.curves n).ncard_eq_of_ramification_le (fun c hc => (hT c hc).1) (le_trans ?_ hsum) hc
    fun hcT => ?_
  · have h1 := (hA.curves n).eulerCharacteristic_eq
    rw [hn, hA.curve.eulerCharacteristic_eq] at h1
    have h2 := hA.curve.ramification_le D
    omega
  · obtain ⟨i, hi⟩ := (hT c hcT).2
    exact (hcσ i).not_gt hi

end IsEmbeddedApproximation

end BorderedFloer.Strips
