import Canon.CobordismProgram.Noncompact.Proofs.Maxima.Pushing
import Canon.CobordismProgram.Noncompact.Proofs.Maxima.TangentFields
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Raising a function until every critical point rises

Each critical point of a function on the members lies in an open gap, below the level of the
gap, and is joined inside it to a point above the level.  A logarithm of exponentials of the
function and of pushing functions of the gaps then is a function at least as large, below the
upper end of each gap, equal to the old one over a closed set of parameters where the critical
points rise already, all whose points rise.

## Main results

* `CobordismProgram.Maxima.eventually_exponential_pos`: the choice of the exponent.
* `CobordismProgram.Maxima.exists_raise`: the raised function.
-/

open Set Filter Function Canon.Bordism
open scoped ContDiff Topology

noncomputable section

namespace CobordismProgram.Maxima

/-- For large exponents the second derivative of a sum of exponentials is positive: where the
square of the first derivatives is positive, where the second derivative is, or where a term with
positive coefficient and positive exponent is switched on. -/
theorem eventually_exponential_pos {X : Type} [TopologicalSpace X] {J : Type} [Fintype J]
    {K : Set X} (hK : IsCompact K) {a b lam : X → ℝ} {c g : J → X → ℝ} (ha : Continuous a)
    (hb : Continuous b) (hlam : Continuous lam) (hc : ∀ j, Continuous (c j))
    (hg : ∀ j, Continuous (g j)) (hb0 : ∀ p, 0 ≤ b p) (hlam01 : ∀ p, lam p ∈ Icc (0 : ℝ) 1)
    (hneg : ∀ p ∈ K, ∀ j, c j p < 0 → g j p ≤ 0)
    (hzero : ∀ p ∈ K, b p = 0 → 0 < a p ∨ (lam p = 1 ∧ ∃ j, 0 < c j p ∧ 0 < g j p)) :
    ∀ᶠ κ : ℝ in atTop, ∀ p ∈ K,
      0 < κ * a p + κ ^ 2 * b p + ∑ j, lam p * Real.exp (κ * g j p) * c j p := by
  classical
  refine hK.induction_on (by simp) (fun s u hsu hu ↦ hu.mono fun κ h p hp ↦ h p (hsu hp))
    (fun s u hs hu ↦ (hs.and hu).mono fun κ h p hp ↦ hp.elim (h.1 p) (h.2 p)) fun p hp ↦ ?_
  set M : X → ℝ := fun q ↦ ∑ j, |c j q| with hM
  have hMc : Continuous M := continuous_finsetSum _ fun j _ ↦ (hc j).abs
  have hterm : ∀ κ : ℝ, 0 ≤ κ → ∀ q ∈ K, ∀ j,
      -|c j q| ≤ lam q * Real.exp (κ * g j q) * c j q := fun κ hκ q hq j ↦ by
    have hl := hlam01 q
    rcases le_or_gt 0 (c j q) with h | h
    · exact (neg_nonpos.2 (abs_nonneg _)).trans
        (mul_nonneg (mul_nonneg hl.1 (Real.exp_pos _).le) h)
    · have he : lam q * Real.exp (κ * g j q) ≤ 1 := mul_le_one₀ hl.2 (Real.exp_pos _).le
        (Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hκ (hneg q hq j h)))
      rw [abs_of_neg h, neg_neg]
      nlinarith [mul_le_mul_of_nonpos_right he h.le]
  have hlow : ∀ κ : ℝ, 0 ≤ κ → ∀ q ∈ K,
      -M q ≤ ∑ j, lam q * Real.exp (κ * g j q) * c j q := fun κ hκ q hq ↦ by
    rw [hM, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun j _ ↦ hterm κ hκ q hq j
  set A := |a p| + 1 with hA
  set B := M p + 1 with hB
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun j _ ↦ abs_nonneg _) one_pos
  have hnear : ∀ᶠ q in 𝓝 p, |a q| < A ∧ M q < B :=
    (ha.abs.continuousAt.eventually (gt_mem_nhds (lt_add_one _))).and
      (hMc.continuousAt.eventually (gt_mem_nhds (lt_add_one _)))
  rcases (hb0 p).lt_or_eq with hbp | hbp
  · refine ⟨{q | q ∈ K ∧ (|a q| < A ∧ M q < B) ∧ b p / 2 < b q},
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
        (hnear.and (hb.continuousAt.eventually (lt_mem_nhds (half_lt_self hbp))))), ?_⟩
    filter_upwards [eventually_ge_atTop ((A + B) / (b p / 2)), eventually_ge_atTop 1] with
      κ hκ hκ1 q ⟨hq, ⟨haq, hMq⟩, hbq⟩
    rw [div_le_iff₀ (half_pos hbp)] at hκ
    have h1 : (A + B) * κ ≤ κ * (b p / 2) * κ :=
      mul_le_mul_of_nonneg_right hκ (zero_le_one.trans hκ1)
    nlinarith [hlow κ (zero_le_one.trans hκ1) q hq, abs_lt.1 haq,
      mul_le_mul_of_nonneg_left hbq.le (sq_nonneg κ)]
  rcases hzero p hp hbp.symm with hap | ⟨hlp, j, hcp, hgp⟩
  · refine ⟨{q | q ∈ K ∧ (|a q| < A ∧ M q < B) ∧ a p / 2 < a q},
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
        (hnear.and (ha.continuousAt.eventually (lt_mem_nhds (half_lt_self hap))))), ?_⟩
    filter_upwards [eventually_ge_atTop (B / (a p / 2)), eventually_gt_atTop 0] with
      κ hκ hκ0 q ⟨hq, ⟨_, hMq⟩, haq⟩
    rw [div_le_iff₀ (half_pos hap)] at hκ
    nlinarith [hlow κ hκ0.le q hq, mul_lt_mul_of_pos_left haq hκ0,
      mul_nonneg (sq_nonneg κ) (hb0 q)]
  · refine ⟨{q | q ∈ K ∧ (|a q| < A ∧ M q < B) ∧
        (1 / 2 < lam q ∧ c j p / 2 < c j q ∧ g j p / 2 < g j q)},
      inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (hnear.and
        ((hlam.continuousAt.eventually (lt_mem_nhds (by rw [hlp]; norm_num))).and
        (((hc j).continuousAt.eventually (lt_mem_nhds (half_lt_self hcp))).and
        ((hg j).continuousAt.eventually (lt_mem_nhds (half_lt_self hgp))))))), ?_⟩
    set C := c j p / 4 * (g j p / 2) ^ 2 / 2 with hC
    have hC0 : 0 < C := by positivity
    filter_upwards [eventually_ge_atTop ((A + 2 * B) / C), eventually_ge_atTop 1] with
      κ hκ hκ1 q ⟨hq, ⟨haq, hMq⟩, hlq, hcq, hgq⟩
    have hκ0 : 0 ≤ κ := zero_le_one.trans hκ1
    rw [div_le_iff₀ hC0] at hκ
    have hexp : (κ * (g j p / 2)) ^ 2 / 2 ≤ Real.exp (κ * g j q) := by
      have h := Real.quadratic_le_exp_of_nonneg (x := κ * (g j p / 2)) (by positivity)
      refine le_trans ?_ (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hgq.le hκ0))
      nlinarith [mul_nonneg hκ0 (half_pos hgp).le]
    have hj : C * κ ^ 2 ≤ lam q * Real.exp (κ * g j q) * c j q := by
      refine le_trans (le_of_eq ?_) (mul_le_mul (mul_le_mul hlq.le hexp (by positivity)
        (hlam01 q).1) hcq.le (by positivity)
        (mul_nonneg (hlam01 q).1 (Real.exp_pos _).le))
      rw [hC]
      ring
    have hrest : -M q ≤ ∑ i ∈ Finset.univ.erase j, lam q * Real.exp (κ * g i q) * c i q := by
      refine le_trans ?_ (Finset.sum_le_sum fun i _ ↦ hterm κ hκ0 q hq i)
      rw [Finset.sum_neg_distrib, neg_le_neg_iff]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ abs_nonneg _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have h1 : (A + 2 * B) * κ ≤ κ * C * κ := mul_le_mul_of_nonneg_right hκ hκ0
    nlinarith [abs_lt.1 haq, mul_nonneg (sq_nonneg κ) (hb0 q)]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Type} [TopologicalSpace P]
  {ι : Type} [Fintype ι] {V : ι → E × P → E} {S : Set (E × P)} {d : ℕ}

/-- The second derivative of a combination with coefficients depending on the parameter. -/
theorem secondDeriv_param_sum {J : Type} (u : Finset J)
    (hV : ∀ i, IsSmoothAlongFibres (V i) univ) {c : J → P → ℝ} {φ : J → E × P → ℝ}
    (hc : ∀ j, IsSmoothAlongFibres (fun p : E × P ↦ c j p.2) univ)
    (hφ : ∀ j, IsSmoothAlongFibres (φ j) univ) (q : E × P) :
    secondDeriv V (fun p ↦ ∑ j ∈ u, c j p.2 * φ j p) q =
      ∑ j ∈ u, c j q.2 * secondDeriv V (φ j) q := by
  classical
  induction u using Finset.induction with
  | empty => simpa using secondDeriv_zero V q
  | insert j u hj ih =>
    simp only [Finset.sum_insert hj]
    rw [← ih, ← secondDeriv_param_mul (c j) isOpen_univ hV (hφ j) (mem_univ q)]
    exact secondDeriv_add isOpen_univ hV
      (HigherBord.isSmoothAlongFibres_smul isOpen_univ (hc j) (hφ j))
      (HigherBord.isSmoothAlongFibres_sum u fun i _ ↦
        HigherBord.isSmoothAlongFibres_smul isOpen_univ (hc i) (hφ i)) (mem_univ q)

variable [FiniteDimensional ℝ E] [T2Space P] [CompactSpace P]

/-- **Raising a function.** A function whose critical points on the members lie in disjoint gaps,
below their levels, joined inside them to points above these, and rise over a closed set of
parameters, has a larger one below the upper ends of the gaps, changed only in a compact part of
them over parameters off that closed set, all whose points rise. -/
theorem exists_raise (hS : IsFibrewiseSubmanifold d S) (hd : 0 < d) {t : E × P → ℝ}
    (ht : IsSmoothAlongFibres t univ) {J : Type} [Fintype J] {Ω : J → Set (E × P)}
    (hΩ : ∀ j, IsOpen (Ω j)) (hdisj : Pairwise (Disjoint on Ω)) {L U : J → C(P, ℝ)}
    (hLU : ∀ j s, L j s < U j s) (hU : ∀ j, ∀ p ∈ Ω j, t p < U j p.2)
    {K : Set (E × P)} (hK : IsCompact K) (hKS : K ⊆ S) (hΩK : ∀ j, ∀ p ∈ S, p ∈ Ω j → p ∈ K)
    {Cr : Set (E × P)} (hCr : IsCompact Cr) (hmem : ∀ p, p ∈ Cr ↔ p ∈ S ∧
      ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1), fibreDeriv t p v = 0)
    {B : Set P} (hB : IsClosed B)
    (hBrise : ∀ p ∈ Cr, p.2 ∈ B →
      HasRisingCurve {e | (e, p.2) ∈ S} (fun e ↦ t (e, p.2)) p.1)
    (hgap : ∀ p ∈ Cr, ∃ j, p ∈ Ω j ∧ t p < L j p.2 ∧ ∃ C : Set E, IsPreconnected C ∧ p.1 ∈ C ∧
      (∀ e ∈ C, (e, p.2) ∈ S ∧ (e, p.2) ∈ Ω j) ∧ ∃ e ∈ C, L j p.2 < t (e, p.2)) :
    ∃ h : E × P → ℝ, IsSmoothAlongFibres h univ ∧ IsCompact (tsupport h) ∧
      tsupport h ⊆ (⋃ j, Ω j) ∧
      (∃ P₁ : Set P, IsCompact P₁ ∧ Disjoint P₁ B ∧ ∀ p, h p ≠ 0 → p.2 ∈ P₁) ∧
      (∀ j, ∀ p ∈ Ω j, 0 ≤ h p ∧ t p + h p < U j p.2) ∧
      ∀ p ∈ S, HasRisingCurve {e | (e, p.2) ∈ S} (fun e ↦ t (e, p.2) + h (e, p.2)) p.1 := by
  classical
  have htc : Continuous t := continuousOn_univ.1 ht.continuousOn
  have hCrS : Cr ⊆ S := fun p hp ↦ ((hmem p).1 hp).1
  obtain ⟨ι, _, V, hV, hVT, hspan, hVB⟩ := exists_goodFields hS ht hK hKS
    (hCr.inter_right (hB.preimage continuous_snd)) (inter_subset_left.trans hCrS)
    (fun p hp ↦ ((hmem p).1 hp.1).2) fun p hp ↦ hBrise p hp.1 hp.2
  have hKΩ : ∀ j, ∀ p ∈ S, p ∈ Ω j → Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1) ≤
      Submodule.span ℝ (range fun i ↦ V i p) := fun j p hp hpj ↦ hspan p (hΩK j p hp hpj)
  have hsdc : ∀ {f : E × P → ℝ}, IsSmoothAlongFibres f univ → Continuous (secondDeriv V f) :=
    fun hf ↦ continuousOn_univ.1 (continuousOn_secondDeriv isOpen_univ hV hf)
  let Cb := Cr \ {p | 0 < secondDeriv V t p}
  have hCb : IsCompact Cb := hCr.diff (isOpen_lt continuous_const (hsdc ht))
  have huniq : ∀ {i j p}, p ∈ Ω i → p ∈ Ω j → i = j := fun {i j p} hi hj ↦
    by_contra fun hne ↦ disjoint_left.1 (hdisj hne) hi hj
  have hC₀ : ∀ j, IsCompact (Cb ∩ Ω j) := fun j ↦ by
    have : Cb ∩ Ω j = Cb \ ⋃ i ∈ {i | i ≠ j}, Ω i := by
      ext p
      refine ⟨fun ⟨hp, hpj⟩ ↦ ⟨hp, fun h ↦ ?_⟩, fun ⟨hp, hno⟩ ↦ ⟨hp, ?_⟩⟩
      · obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 h
        exact hi (huniq hpi hpj)
      · obtain ⟨i, hpi, -⟩ := hgap p hp.1
        by_contra hpj
        exact hno (mem_iUnion₂.2 ⟨i, fun e ↦ hpj (e ▸ hpi), hpi⟩)
    rw [this]
    exact hCb.diff (isOpen_biUnion fun i _ ↦ hΩ i)
  let top : J → Set (E × P) := fun j ↦ Ω j ∩ {p | L j p.2 < t p}
  have htop : ∀ j, IsOpen (top j) := fun j ↦
    (hΩ j).inter (isOpen_lt ((L j).continuous.comp continuous_snd) htc)
  choose φ hφ hφpos using fun j ↦ exists_pushing hS hd hV hVT (hΩ j) (hKΩ j) (htop j) (hC₀ j)
    (inter_subset_left.trans (sdiff_subset.trans hCrS))
    (disjoint_left.2 fun p hp hpt ↦ by
      obtain ⟨i, hpi, hlt, -⟩ := hgap p hp.1.1
      obtain rfl := huniq hpi hp.2
      exact hlt.not_gt hpt.2)
    (fun p hp ↦ by
      obtain ⟨i, hpi, -, C, hC, hpC, hCΩ, e, he, hlt⟩ := hgap p hp.1.1
      obtain rfl := huniq hpi hp.2
      exact ⟨C, hC, hpC, hCΩ, e, he, (hCΩ e he).2, hlt⟩)
  -- the cut-off in the parameters
  have hP : IsCompact (Prod.snd '' Cb) := hCb.image continuous_snd
  obtain ⟨Q, hQ, hPQ, hQB⟩ := normal_exists_closure_subset hP.isClosed hB.isOpen_compl (by
    rintro _ ⟨p, hp, rfl⟩ hpB
    exact hp.2 (hVB p ⟨hp.1, hpB⟩))
  obtain ⟨lam, hlam0, hlam1, hlam⟩ := exists_continuous_zero_one_of_isClosed
    hQ.isClosed_compl hP.isClosed (disjoint_compl_left_iff_subset.2 hPQ)
  -- the exponent
  let g : J → E × P → ℝ := fun j p ↦ L j p.2 - t p
  have hgc : ∀ j, Continuous (g j) := fun j ↦ ((L j).continuous.comp continuous_snd).sub htc
  have hsqc : Continuous (fieldSquare V t) :=
    continuousOn_univ.1 (continuousOn_fieldSquare isOpen_univ hV ht)
  have hev := eventually_exponential_pos hK (hsdc ht) hsqc
    (lam.continuous.comp continuous_snd) (fun j ↦ hsdc (hφ j).smooth) hgc
    (fun p ↦ fieldSquare_nonneg V t p) (fun p ↦ hlam p.2) (fun p hp j hneg ↦ ?_) fun p hp h0 ↦ ?_
  rotate_left
  · have hpt : p ∈ top j := by_contra fun h ↦ hneg.not_ge ((hφ j).secondDeriv_nonneg p (hKS hp) h)
    exact (sub_neg.2 hpt.2).le
  · have hpC : p ∈ Cr :=
      (hmem p).2 ⟨hKS hp, (fieldSquare_eq_zero_iff (hKS hp) hVT (hspan p hp)).1 h0⟩
    by_cases hpos : 0 < secondDeriv V t p
    · exact Or.inl hpos
    · obtain ⟨j, hpj, hlt, -⟩ := hgap p hpC
      exact Or.inr ⟨hlam1 ⟨p, ⟨hpC, hpos⟩, rfl⟩, j, hφpos j p ⟨⟨hpC, hpos⟩, hpj⟩, sub_pos.2 hlt⟩
  have hroom : ∀ j, ∃ δ > 0, ∀ p ∈ tsupport (φ j), δ ≤ U j p.2 - max (t p) (L j p.2) := fun j ↦
    (hφ j).isCompact_tsupport.exists_forall_le'
      ((((U j).continuous.comp continuous_snd).sub
        (htc.max ((L j).continuous.comp continuous_snd))).continuousOn)
      fun p hp ↦ sub_pos.2 (max_lt (hU j p ((hφ j).tsupport_subset hp)) (hLU j p.2))
  choose δ hδ hδle using hroom
  choose M hM using fun j ↦ (hφ j).isCompact_tsupport.exists_bound_of_continuousOn
    (continuousOn_univ.1 (hφ j).smooth.continuousOn).continuousOn
  obtain ⟨κ, hκpos, hκ0, hκlog⟩ := (hev.and ((eventually_gt_atTop 0).and (eventually_all.2
    fun j ↦ eventually_gt_atTop (Real.log (1 + |M j|) / δ j)))).exists
  -- the new function
  let c : J → P → ℝ := fun j s ↦ lam s * Real.exp (κ * L j s)
  have hc : ∀ j, IsSmoothAlongFibres (fun p : E × P ↦ c j p.2) univ := fun j ↦
    IsSmoothAlongFibres.of_contDiff_param (g := fun x : E × ℝ ↦ x.2) contDiff_snd
      (lam.continuous.mul (Real.continuous_exp.comp (continuous_const.mul (L j).continuous))) _
  have hc0 : ∀ j s, 0 ≤ c j s := fun j s ↦ mul_nonneg (hlam s).1 (Real.exp_pos _).le
  have hexpt : IsSmoothAlongFibres (fun p ↦ Real.exp (κ * t p)) univ :=
    IsSmoothAlongFibres.comp_contDiff (g := fun x ↦ Real.exp (κ * x))
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)) ht isOpen_univ
  have hsum : IsSmoothAlongFibres (fun p ↦ ∑ j, c j p.2 * φ j p) univ :=
    HigherBord.isSmoothAlongFibres_sum _ fun j _ ↦
      HigherBord.isSmoothAlongFibres_smul isOpen_univ (hc j) (hφ j).smooth
  let G : E × P → ℝ := (fun p ↦ Real.exp (κ * t p)) + fun p ↦ ∑ j, c j p.2 * φ j p
  have hG : IsSmoothAlongFibres G univ := hexpt.add hsum
  have hGpos : ∀ p, 0 < G p := fun p ↦ add_pos_of_pos_of_nonneg (Real.exp_pos _)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hc0 j _) ((hφ j).nonneg p))
  let T : E × P → ℝ := fun p ↦ κ⁻¹ * Real.log (G p)
  have hT : IsSmoothAlongFibres T univ := by
    have hlog : IsSmoothAlongFibres (fun z : ℝ × P ↦ κ⁻¹ * Real.log z.1) (Ioi 0 ×ˢ univ) :=
      isSmoothAlongFibres_iff_forall.2 fun i ↦ IsContDiffAlongFibres.of_contDiffOn
        (g := fun x ↦ κ⁻¹ * Real.log x) isOpen_Ioi (contDiffOn_const.mul
          (Real.contDiffOn_log.mono fun x hx ↦ ne_of_gt hx))
    exact hlog.comp hG isOpen_univ (isOpen_Ioi.prod isOpen_univ) fun p _ ↦ ⟨hGpos p, trivial⟩
  have hGexp : ∀ p, Real.exp (κ * T p) = G p := fun p ↦ by
    simp only [T]
    rw [mul_inv_cancel_left₀ hκ0.ne', Real.exp_log (hGpos p)]
  have hzero : ∀ p, (∀ j, c j p.2 * φ j p = 0) → T p = t p := fun p hp ↦ by
    simp [T, G, hp, Real.log_exp, hκ0.ne']
  have hzero' : ∀ p, p ∉ (⋃ j, tsupport (φ j)) → T p = t p := fun p hp ↦ hzero p fun j ↦
    mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport fun h ↦ hp (mem_iUnion.2 ⟨j, h⟩))
  have hclosed : IsClosed (⋃ j, tsupport (φ j)) :=
    isClosed_iUnion_of_finite fun j ↦ isClosed_tsupport _
  have hsupp : tsupport (T - t) ⊆ ⋃ j, tsupport (φ j) := by
    refine closure_minimal (fun p hp ↦ by_contra fun hno ↦ hp ?_) hclosed
    simp [hzero' p hno]
  refine ⟨T - t, hT.add (IsSmoothAlongFibres.comp_contDiff (g := fun x : ℝ ↦ -x) contDiff_neg ht
      isOpen_univ) |>.congr isOpen_univ fun p _ ↦ by simp [sub_eq_add_neg],
    (isCompact_iUnion fun j ↦ (hφ j).isCompact_tsupport).of_isClosed_subset (isClosed_tsupport _)
      hsupp, hsupp.trans (iUnion_mono fun j ↦ (hφ j).tsupport_subset),
    ⟨closure Q, isClosed_closure.isCompact, disjoint_left.2 fun s hs ↦ hQB hs, fun p hp ↦
      subset_closure (by_contra fun hs ↦ hp ?_)⟩, fun j p hp ↦ ?_, fun p hp ↦ ?_⟩
  · simp [hzero p fun j ↦ by simp [c, hlam0 hs]]
  · have hother : ∀ i, i ≠ j → φ i p = 0 := fun i hi ↦ image_eq_zero_of_notMem_tsupport
      fun h ↦ hi (huniq ((hφ i).tsupport_subset h) hp)
    have hGp : G p = Real.exp (κ * t p) + c j p.2 * φ j p := by
      simp only [G, Pi.add_apply]
      rw [Finset.sum_eq_single j (fun i _ hi ↦ by simp [hother i hi]) (by simp)]
    have hle : κ * t p ≤ κ * T p := by
      rw [← Real.exp_le_exp, hGexp, hGp]
      exact le_add_of_nonneg_right (mul_nonneg (hc0 j _) ((hφ j).nonneg p))
    refine ⟨sub_nonneg.2 (le_of_mul_le_mul_left hle hκ0), ?_⟩
    rw [Pi.sub_apply, add_sub_cancel]
    by_cases hps : p ∈ tsupport (φ j)
    · set m := max (t p) (L j p.2)
      have hφM : φ j p ≤ |M j| := (le_abs_self _).trans ((hM j p hps).trans (le_abs_self _))
      have hGle : G p ≤ Real.exp (κ * m) * (1 + |M j|) := by
        rw [hGp, mul_add, mul_one]
        refine add_le_add (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_max_left _ _) hκ0.le))
          (mul_le_mul ?_ hφM ((hφ j).nonneg p) (Real.exp_pos _).le)
        exact (mul_le_of_le_one_left (Real.exp_pos _).le (hlam p.2).2).trans
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (le_max_right _ _) hκ0.le))
      refine lt_of_mul_lt_mul_left (Real.exp_lt_exp.1 ?_) hκ0.le
      rw [hGexp]
      refine hGle.trans_lt ?_
      have hlog : Real.log (1 + |M j|) < κ * (U j p.2 - m) := by
        have h := (div_lt_iff₀ (hδ j)).1 (hκlog j)
        exact h.trans_le (mul_le_mul_of_nonneg_left (hδle j p hps) hκ0.le)
      rw [show κ * U j p.2 = κ * m + κ * (U j p.2 - m) by ring, Real.exp_add]
      exact mul_lt_mul_of_pos_left ((Real.log_lt_iff_lt_exp (by positivity)).1 hlog)
        (Real.exp_pos _)
    · rw [hzero p fun i ↦ ?_]
      · exact hU j p hp
      · rcases eq_or_ne i j with rfl | hi
        · simp [image_eq_zero_of_notMem_tsupport hps]
        · simp [hother i hi]
  · -- every point rises
    simp only [Pi.sub_apply, add_sub_cancel]
    by_cases hcrit : ∀ v ∈ Submodule.span ℝ (tangentConeAt ℝ {e | (e, p.2) ∈ S} p.1),
        fibreDeriv T p v = 0
    · have hpK : p ∈ K := by
        by_contra hpK
        have hno : p ∉ ⋃ j, tsupport (φ j) := fun h ↦ by
          obtain ⟨j, hj⟩ := mem_iUnion.1 h
          exact hpK (hΩK j p hp ((hφ j).tsupport_subset hj))
        have hnear : ∀ᶠ e in 𝓝 p.1, (e, p.2) ∈ S → T (e, p.2) = t (e, p.2) := by
          filter_upwards [(Continuous.prodMk_left p.2).continuousAt.eventually
            (hclosed.isOpen_compl.eventually_mem hno)] with e he _
          exact hzero' _ he
        obtain ⟨j, hpj, -⟩ := hgap p ((hmem p).2 ⟨hp, fun v hv ↦ by
          rw [← fibreDeriv_apply_eq hT ht (mem_univ p) hp hnear hv]
          exact hcrit v hv⟩)
        exact hpK (hΩK j p hp hpj)
      refine hasRisingCurve_of_secondDeriv_pos hS hT hV hVT hp hcrit ?_
      have h0 : fieldSquare V T p = 0 :=
        (fieldSquare_eq_zero_iff hp hVT (hspan p hpK)).2 hcrit
      have hexp : ContDiff ℝ ∞ fun x : ℝ ↦ Real.exp (κ * x) :=
        Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
      have hd1 : deriv (fun x : ℝ ↦ Real.exp (κ * x)) = fun x ↦ κ * Real.exp (κ * x) :=
        funext fun x ↦ (((hasDerivAt_id x).const_mul κ).exp).deriv.trans (by simp [mul_comm])
      have hd2 : deriv (deriv fun x : ℝ ↦ Real.exp (κ * x)) =
          fun x ↦ κ ^ 2 * Real.exp (κ * x) := by
        rw [hd1]
        exact funext fun x ↦ (((hasDerivAt_id x).const_mul κ).exp.const_mul κ).deriv.trans
          (by simp; ring)
      have e1 : secondDeriv V G p = κ * Real.exp (κ * T p) * secondDeriv V T p := by
        rw [← funext hGexp, secondDeriv_comp hexp isOpen_univ hV hT (mem_univ p), h0, hd1]
        simp
      have e2 : secondDeriv V G p = Real.exp (κ * t p) *
          (κ * secondDeriv V t p + κ ^ 2 * fieldSquare V t p +
            ∑ j, lam p.2 * Real.exp (κ * g j p) * secondDeriv V (φ j) p) := by
        rw [secondDeriv_add isOpen_univ hV hexpt hsum (mem_univ p),
          secondDeriv_param_sum _ hV hc (fun j ↦ (hφ j).smooth) p,
          secondDeriv_comp hexp isOpen_univ hV ht (mem_univ p), hd2, hd1, mul_add, Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [c, g]
          rw [show κ * L j p.2 = κ * t p + κ * (L j p.2 - t p) by ring, Real.exp_add]
          ring
      have := mul_pos (Real.exp_pos (κ * t p)) (hκpos p hpK)
      simp only [comp_apply] at this
      rw [← e2, e1] at this
      exact (mul_pos_iff_of_pos_left (mul_pos hκ0 (Real.exp_pos _))).1 this
    · push Not at hcrit
      obtain ⟨v, hv, hne⟩ := hcrit
      exact hasRisingCurve_of_fibreDeriv_ne hS hT hp hv hne

end CobordismProgram.Maxima
