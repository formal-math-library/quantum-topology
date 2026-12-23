/-
The collar inequality on the weighted Sobolev class of first order.
-/
import Canon.Lemmas.Analysis.NahmPole.WeightedSobolev
import Mathlib.Algebra.Order.Chebyshev

/-!
# The collar inequality on the weighted class

The inequality at a pole holds for functions that vanish outside a compact subset of the collar,
which may meet `t = 0`, and have finite weighted norms of first order: in these norms they are
limits of test functions, and the system is bounded between them.

## Main results

* `NahmPole.PoleData.exists_collar_estimate_weighted`: the inequality.
-/

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace NahmPole

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {ι : Type*} [Fintype ι]

namespace PoleData

variable {t : E →L[ℝ] ℝ} {e : E} {v : ι → E} {A : F →L[ℝ] F} {a : ι → E → F →L[ℝ] F}
  {G : ι → ι → E → ℝ} {m : ℝ}

/-- **The collar inequality on the weighted class.**  Let `u` vanish outside a compact subset
`K₀` of the collar `O ∩ {t < δ}`, have weak derivatives `ge`, `g i` on `t > 0` and finite
weighted norms.  Its image under the system perturbed by a term `b` that is small against `t⁻¹`
has finite weighted norm and bounds those of `u` and its derivatives. -/
theorem exists_collar_estimate_weighted (h : PoleData t e v A a G m) {K : Set E}
    (hK : IsCompact K) {c : ℝ} (hc : 0 < c)
    (hpos : ∀ x ∈ K, ∀ p : ι → F, c * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, G i j x * ⟪p i, p j⟫)
    {lam : ℝ} (hlam : |lam| < m) :
    ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ (O K₀ : Set E) (u ge : E → F) (g : ι → E → F) (b : E → F →L[ℝ] F),
        IsOpen O → O ⊆ K → IsCompact K₀ → K₀ ⊆ O ∩ {x | t x < δ} →
        MemLp (weighted t (-lam - 1 / 2) u) 2 μ → MemLp (weighted t (-lam + 1 / 2) ge) 2 μ →
        (∀ i, MemLp (weighted t (-lam + 1 / 2) (g i)) 2 μ) →
        (∀ x ∉ K₀, u x = 0) → (∀ x ∉ K₀, ge x = 0) → (∀ i, ∀ x ∉ K₀, g i x = 0) →
        (∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ {x | 0 < t x} →
          ∫ x, ⟪fderiv ℝ ψ x e, u x⟫ ∂μ = -∫ x, ⟪ψ x, ge x⟫ ∂μ) →
        (∀ i, ∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ {x | 0 < t x} →
          ∫ x, ⟪fderiv ℝ ψ x (v i), u x⟫ ∂μ = -∫ x, ⟪ψ x, g i x⟫ ∂μ) →
        ContinuousOn b (O ∩ {x | 0 < t x}) →
        (∀ x ∈ O ∩ {x | 0 < t x}, ‖b x‖ ≤ η * (t x)⁻¹) →
        MemLp (weighted t (-lam + 1 / 2) fun x =>
            ge x + (t x)⁻¹ • A (u x) + ∑ i, a i x (g i x) + b x (u x)) 2 μ ∧
          (∫ x, ‖weighted t (-lam - 1 / 2) u x‖ ^ 2 ∂μ) +
              (∫ x, ‖weighted t (-lam + 1 / 2) ge x‖ ^ 2 ∂μ) +
              ∑ i, (∫ x, ‖weighted t (-lam + 1 / 2) (g i) x‖ ^ 2 ∂μ) ≤
            C * ∫ x, ‖weighted t (-lam + 1 / 2) (fun x =>
              ge x + (t x)⁻¹ • A (u x) + ∑ i, a i x (g i x) + b x (u x)) x‖ ^ 2 ∂μ := by
  obtain ⟨δ, hδ, η, hη, C, hC, hest⟩ := h.exists_collar_estimate (μ := μ) hK hc hpos hlam
  refine ⟨δ, hδ, η, hη, C, hC, fun O K₀ u ge g b hO hOK hK₀ hK₀W hu hge hg hu0 hge0 hg0 hde hd
    hb hbη => ?_⟩
  set s : ℝ := -lam + 1 / 2
  have hs : -lam - 1 / 2 = s - 1 := by ring
  rw [hs] at hu ⊢
  set S := {x : E | 0 < t x}
  have hS : IsOpen S := isOpen_lt continuous_const t.continuous
  set vO : Option ι → E := fun o => o.elim e v with hvO
  set gO : Option ι → E → F := fun o => o.elim ge g with hgO
  have mgO : ∀ o, MemLp (weighted t s (gO o)) 2 μ := by rintro (_ | i); exacts [hge, hg i]
  have hgO0 : ∀ o, ∀ x ∉ K₀, gO o x = 0 := by rintro (_ | i); exacts [hge0, hg0 i]
  have hdO : ∀ o, ∀ ψ : E → F, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ S →
      ∫ x, ⟪fderiv ℝ ψ x (vO o), u x⟫ ∂μ = -∫ x, ⟪ψ x, gO o x⟫ ∂μ := by
    rintro (_ | i); exacts [hde, hd i]
  obtain ⟨φ, hφ, hφs, hφW, hφu, hφg⟩ := exists_seq_tendsto_weighted t vO s hK₀
    (hO.inter (isOpen_lt t.continuous continuous_const)) hK₀W hu mgO hu0 hgO0 hdO
  -- the system between the weighted norms
  set T : E → F →L[ℝ] F := (O ∩ S).indicator fun x => A + t x • b x with hTdef
  set aI : ι → E → F →L[ℝ] F := fun i => O.indicator (a i) with haI
  have hMa : ∀ i, ∃ M, ∀ x ∈ K, ‖a i x‖ ≤ M := fun i =>
    hK.exists_bound_of_continuousOn (h.contDiff_symbol i).continuous.continuousOn
  choose Ma hMa using hMa
  set M := ‖A‖ + η + 1 + ∑ i, |Ma i|
  have hM : 0 ≤ M := by positivity
  have hT : ∀ x, ‖T x‖ ≤ M := fun x => by
    by_cases hx : x ∈ O ∩ S
    · rw [hTdef, indicator_of_mem hx]
      refine (norm_add_le _ _).trans ?_
      have : ‖t x • b x‖ ≤ η := by
        rw [norm_smul, Real.norm_of_nonneg hx.2.le]
        calc t x * ‖b x‖ ≤ t x * (η * (t x)⁻¹) := mul_le_mul_of_nonneg_left (hbη x hx) hx.2.le
          _ = η := by rw [mul_comm η, mul_inv_cancel_left₀ hx.2.ne']
      linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (Ma i)]
    · simpa [hTdef, indicator_of_notMem hx] using hM
  have haM : ∀ i x, ‖aI i x‖ ≤ M := fun i x => by
    by_cases hx : x ∈ O
    · simp only [haI, indicator_of_mem hx]
      have := Finset.single_le_sum (f := fun i => |Ma i|) (fun i _ => abs_nonneg _)
        (Finset.mem_univ i)
      linarith [hMa i x (hOK hx), le_abs_self (Ma i), norm_nonneg A]
    · simpa [haI, indicator_of_notMem hx] using hM
  have mT : AEStronglyMeasurable T μ :=
    (aestronglyMeasurable_indicator_iff (hO.inter hS).measurableSet).2
      ((continuousOn_const.add (t.continuous.continuousOn.smul hb)).aestronglyMeasurable
        (hO.inter hS).measurableSet)
  have ma : ∀ i, AEStronglyMeasurable (aI i) μ := fun i =>
    (aestronglyMeasurable_indicator_iff hO.measurableSet).2
      ((h.contDiff_symbol i).continuous.aestronglyMeasurable)
  have mapp : ∀ {B : E → F →L[ℝ] F} {p : E → F}, AEStronglyMeasurable B μ → (∀ x, ‖B x‖ ≤ M) →
      MemLp p 2 μ → MemLp (fun x => B x (p x)) 2 μ := fun {B p} hBm hB hp =>
    hp.of_le_mul (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hBm.prodMk hp.aestronglyMeasurable)) (ae_of_all _ fun x =>
      ((B x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hB x) (norm_nonneg _)))
  set Φ : (E → F) → (Option ι → E → F) → E → F :=
    fun p q x => q none x + T x (p x) + ∑ i, aI i x (q (some i) x) with hΦ
  have mΦ : ∀ {p : E → F} {q : Option ι → E → F}, MemLp p 2 μ → (∀ o, MemLp (q o) 2 μ) →
      MemLp (Φ p q) 2 μ := fun {p q} hp hq =>
    ((hq none).add (mapp mT hT hp)).add
      (memLp_finsetSum Finset.univ fun i _ => mapp (ma i) (haM i) (hq _))
  have hΦf : ∀ (p : E → F) (q : Option ι → E → F), (∀ x ∉ O, p x = 0) →
      (∀ o, ∀ x ∉ O, q o x = 0) →
      Φ (weighted t (s - 1) p) (fun o => weighted t s (q o)) = weighted t s fun x =>
        q none x + (t x)⁻¹ • A (p x) + ∑ i, a i x (q (some i) x) + b x (p x) := by
    intro p q hp hq
    funext x
    by_cases hxO : x ∈ O
    · by_cases hx : x ∈ S
      · have e : t x ^ (s - 1) = t x ^ s * (t x)⁻¹ := by
          rw [Real.rpow_sub_one hx.ne', div_eq_mul_inv]
        simp only [hΦ, weighted, indicator_of_mem (show x ∈ {y | 0 < t y} from hx), hTdef, haI, indicator_of_mem hxO,
          indicator_of_mem (show x ∈ O ∩ S from ⟨hxO, hx⟩), add_apply, smul_apply, map_smul,
          smul_add, Finset.smul_sum, e, smul_smul]
        rw [inv_mul_cancel_right₀ hx.ne']
        abel
      · simp [hΦ, weighted_of_not_pos _ _ hx]
    · simp [hΦ, weighted_eq_zero t _ (hp x hxO), weighted_eq_zero t _ (hq _ x hxO),
        weighted_eq_zero t s (u := fun x => q none x + (t x)⁻¹ • A (p x) +
          ∑ i, a i x (q (some i) x) + b x (p x)) (x := x) (by simp [hp x hxO, hq _ x hxO])]
  set Q := weighted t s fun x => ge x + (t x)⁻¹ • A (u x) + ∑ i, a i x (g i x) + b x (u x)
  have hQ : Φ (weighted t (s - 1) u) (fun o => weighted t s (gO o)) = Q :=
    hΦf u gO (fun x hx => hu0 x fun h' => hx (hK₀W h').1)
      fun o x hx => hgO0 o x fun h' => hx (hK₀W h').1
  have mQ : MemLp Q 2 μ := hQ ▸ mΦ hu mgO
  refine ⟨mQ, ?_⟩
  set p : ℕ → E → F := fun n => weighted t (s - 1) (φ n)
  set q : ℕ → Option ι → E → F := fun n o => weighted t s fun x => fderiv ℝ (φ n) x (vO o)
  set f : ℕ → E → F := fun n x => poleSystem t e v A a (φ n) x + b x (φ n x)
  set P : ℕ → E → F := fun n => weighted t s (f n)
  have hz : ∀ n, ∀ x ∉ tsupport (φ n), φ n x = 0 ∧ ∀ w, fderiv ℝ (φ n) x w = 0 := fun n x hx =>
    ⟨image_eq_zero_of_notMem_tsupport hx, fun w => by simp [fderiv_of_notMem_tsupport ℝ hx]⟩
  have hP : ∀ n, Φ (p n) (q n) = P n := fun n =>
    hΦf (φ n) (fun o x => fderiv ℝ (φ n) x (vO o))
      (fun x hx => (hz n x fun h' => hx (hφW n h').1.1).1)
      fun o x hx => (hz n x fun h' => hx (hφW n h').1.1).2 _
  have hb' : ∀ n : ℕ, ∀ (r : ℝ) (z : E → F), Continuous z → (∀ x ∉ tsupport (φ n), z x = 0) →
      MemLp (weighted t r z) 2 μ := fun n r z hzc hz0 => by
    obtain ⟨M', -, hM'⟩ := exists_weighted_bound (μ := μ) (F := F) (t := t) (hφs n).isCompact
      (fun x hx => (hφW n hx).2) r
    exact (hM' z (hzc.memLp_of_hasCompactSupport (HasCompactSupport.intro (hφs n).isCompact hz0))
      hz0).1
  have mp : ∀ n, MemLp (p n) 2 μ := fun n =>
    hb' n _ _ (hφ n).continuous fun x hx => (hz n x hx).1
  have mq : ∀ n o, MemLp (q n o) 2 μ := fun n o =>
    hb' n _ _ (((hφ n).continuous_fderiv (by simp)).clm_apply continuous_const)
      fun x hx => (hz n x hx).2 _
  have mP : ∀ n, MemLp (P n) 2 μ := fun n => hP n ▸ mΦ (mp n) (mq n)
  have lp : Tendsto (fun n => ∫ x, ‖p n x - weighted t (s - 1) u x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa only [weighted_sub] using hφu
  have lq : ∀ o, Tendsto (fun n => ∫ x, ‖q n o x - weighted t s (gO o) x‖ ^ 2 ∂μ) atTop
      (𝓝 0) := fun o => by simpa only [weighted_sub] using hφg o
  have lP : Tendsto (fun n => ∫ x, ‖P n x - Q x‖ ^ 2 ∂μ) atTop (𝓝 0) := by
    set N : ℝ := (Fintype.card (Option (Option ι)) : ℝ)
    have idp : ∀ n, Integrable (fun x => ‖p n x - weighted t (s - 1) u x‖ ^ 2) μ := fun n =>
      ((mp n).sub hu).norm.integrable_sq
    have idq : ∀ n o, Integrable (fun x => ‖q n o x - weighted t s (gO o) x‖ ^ 2) μ := fun n o =>
      ((mq n o).sub (mgO o)).norm.integrable_sq
    have hpt : ∀ n x, ‖P n x - Q x‖ ^ 2 ≤ N * M ^ 2 * (‖p n x - weighted t (s - 1) u x‖ ^ 2 +
        ∑ o, ‖q n o x - weighted t s (gO o) x‖ ^ 2) := by
      intro n x
      have e1 : P n x - Q x = T x (p n x - weighted t (s - 1) u x) +
          ((q n none x - weighted t s (gO none) x) +
            ∑ i, aI i x (q n (some i) x - weighted t s (gO (some i)) x)) := by
        rw [← hP n, ← hQ]
        simp [hΦ, map_sub, Finset.sum_sub_distrib]
        abel
      have e2 : ‖P n x - Q x‖ ≤ M * (‖p n x - weighted t (s - 1) u x‖ +
          ∑ o, ‖q n o x - weighted t s (gO o) x‖) := by
        rw [e1, Fintype.sum_option, mul_add, mul_add]
        refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
        · exact ((T x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hT x) (norm_nonneg _))
        · refine le_mul_of_one_le_left (norm_nonneg _) ?_
          linarith [norm_nonneg A, Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) =>
            abs_nonneg (Ma i)]
        · rw [Finset.mul_sum]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ((aI i x).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (haM i x) (norm_nonneg _)))
      refine (pow_le_pow_left₀ (norm_nonneg _) e2 2).trans ?_
      rw [mul_pow, mul_comm N, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg M)
      have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Option (Option ι))))
        (f := fun o => o.elim ‖p n x - weighted t (s - 1) u x‖
          fun o => ‖q n o x - weighted t s (gO o) x‖)
      simp only [Fintype.sum_option, Option.elim, Finset.card_univ] at hcs
      simpa [N, Fintype.sum_option] using hcs
    refine squeeze_zero (fun n => integral_nonneg fun x => sq_nonneg _)
      (fun n => (integral_mono ((mP n).sub mQ).norm.integrable_sq
        (((idp n).add (integrable_finsetSum _ fun o _ => idq n o)).const_mul _)
        fun x => hpt n x).trans_eq (integral_const_mul _ _)) ?_
    simp only [Pi.add_apply, fun n => integral_add (idp n)
      (integrable_finsetSum Finset.univ fun o _ => idq n o),
      fun n => integral_finsetSum Finset.univ fun o _ => idq n o]
    simpa using (lp.add (tendsto_finsetSum Finset.univ fun o _ => lq o)).const_mul (N * M ^ 2)
  have lim : ∀ {z : E → F} {w : ℕ → E → F}, MemLp z 2 μ → (∀ n, MemLp (w n) 2 μ) →
      Tendsto (fun n => ∫ x, ‖w n x - z x‖ ^ 2 ∂μ) atTop (𝓝 0) →
      Tendsto (fun n => ∫ x, ‖w n x‖ ^ 2 ∂μ) atTop (𝓝 (∫ x, ‖z x‖ ^ 2 ∂μ)) :=
    fun {z w} hz' hw hl => by
    simpa using tendsto_integral_weight_norm_sq (w := fun _ => (1 : ℝ))
      aestronglyMeasurable_const (M := 1) (fun _ => by simp) hz' hw hl
  have hsq : ∀ n, ∀ (r : ℝ) (z : E → F), (∀ x ∉ tsupport (φ n), z x = 0) →
      ∫ x, ‖weighted t r z x‖ ^ 2 ∂μ = ∫ x, t x ^ (2 * r) * ‖z x‖ ^ 2 ∂μ := fun n r z hz0 => by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    by_cases hx : x ∈ tsupport (φ n)
    · have hT' : 0 < t x := (hφW n hx).2
      simp only [norm_weighted _ _ hT', mul_pow]
      rw [← Real.rpow_natCast (t x ^ r) 2, ← Real.rpow_mul hT'.le, mul_comm r]
      norm_num
    · simp [weighted_eq_zero t r (hz0 x hx), hz0 x hx]
  refine le_of_tendsto_of_tendsto'
    (((lim hu mp lp).add (lim hge (fun n => mq n none) (lq none))).add
      (tendsto_finsetSum Finset.univ fun i _ => lim (hg i) (fun n => mq n (some i)) (lq (some i))))
    ((lim mQ mP lP).const_mul C) fun n => ?_
  have hf0 : ∀ x ∉ tsupport (φ n), f n x = 0 := fun x hx => by
    simp [f, poleSystem_eq_zero hx, (hz n x hx).1]
  have hfc : ∀ x, 0 < t x → ContinuousAt (f n) x := fun x hx => by
    by_cases hxs : x ∈ tsupport (φ n)
    · exact (continuousAt_poleSystem ((hφ n).of_le (by simp)) h.contDiff_symbol hx).add
        ((hb.continuousAt ((hO.inter hS).mem_nhds ⟨(hφW n hxs).1.1, hx⟩)).clm_apply
          (hφ n).continuous.continuousAt)
    · refine (continuousAt_const (y := (0 : F))).congr ?_
      filter_upwards [(isClosed_tsupport (φ n)).isOpen_compl.mem_nhds hxs] with y hy
      exact (hf0 y hy).symm
  have key := hest (φ n) ((hφ n).of_le (WithTop.coe_le_coe.2 le_top))
    (fun x hx => hOK (hφW n hx).1.1) (fun x hx => (hφW n hx).2)
    (fun x hx => (hφW n hx).1.2.le) (f n) hfc hf0 fun x hx => by
      simp only [f, add_sub_cancel_left]
      exact ((b x).le_opNorm _).trans (mul_le_mul_of_nonneg_right
        (hbη x ⟨(hφW n hx).1.1, (hφW n hx).2⟩) (norm_nonneg _))
  simp only [p, q, P, hvO, Option.elim_none, Option.elim_some]
  rw [hsq n (s - 1) (φ n) fun x hx => (hz n x hx).1,
    hsq n s (fun x => fderiv ℝ (φ n) x e) fun x hx => (hz n x hx).2 e,
    Finset.sum_congr rfl fun i _ => hsq n s (fun x => fderiv ℝ (φ n) x (v i))
      fun x hx => (hz n x hx).2 (v i), hsq n s (f n) hf0]
  rwa [show 2 * (s - 1) = -2 * lam - 1 by ring, show 2 * s = -2 * lam + 1 by ring]

end PoleData

end NahmPole
