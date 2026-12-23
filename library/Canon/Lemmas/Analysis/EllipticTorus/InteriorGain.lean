/-
Interior gain of regularity inside a neighbourhood in the cube.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Canon.Lemmas.Analysis.EllipticTorus.Bootstrap
import Canon.Lemmas.Analysis.EllipticTorus.RealCutoff

/-!
# Interior gain

In a neighbourhood `N` of a compact part `K` of the cube there are cut-offs `ψ = 1` near `K` and `θ`
such that a coefficient family of some finite order, whose image under a nearly elliptic system
is of order `k` after cutting off with `θ`, is of order `k + m` after cutting off with `ψ`.  Systems
and cut-offs are continuous in the Sobolev norms, so the hypothesis may be checked on limits.

## Main results

* `EllipticTorus.NearlyElliptic.exists_cutoff_gain`: the gain.
-/

open MeasureTheory Filter Set
open scoped ENNReal ContDiff Topology Manifold

noncomputable section

namespace EllipticTorus

variable {ι : Type*} [Fintype ι]

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

omit [NormedSpace ℂ V] [CompleteSpace V] in
/-- Limits in a Sobolev norm are unique. -/
theorem eq_of_tendsto_sobNorm {β : Type*} {l : Filter β} [l.NeBot] {s : ℤ}
    {u : β → (ι → ℤ) → V} {c d : (ι → ℤ) → V}
    (hc : Tendsto (fun b => sobNorm s (u b - c)) l (𝓝 0))
    (hd : Tendsto (fun b => sobNorm s (u b - d)) l (𝓝 0)) : c = d := by
  refine sub_eq_zero.1 (sobNorm_eq_zero_iff (s := s).1 (nonpos_iff_eq_zero.1
    (ge_of_tendsto' (b := sobNorm s (c - d)) (by simpa using hd.add hc) fun b => ?_)))
  rw [show c - d = u b - d - (u b - c) by abel]
  exact sobNorm_sub_le _ _ _

namespace NearlyElliptic

variable (P : NearlyElliptic ι V W)

omit [CompleteSpace V] [CompleteSpace W] in
/-- A nearly elliptic system loses at most `order` orders. -/
theorem exists_sobNorm_apply_le (s : ℤ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ c, sobNorm s (P.apply c) ≤ C * sobNorm (s + P.order) c := by
  classical
  set K := ENNReal.ofReal ((2 * Real.pi) ^ P.order)
  refine ⟨(∑ α ∈ P.top, kerNorm s.natAbs (Pi.single 0 (P.A α) : (ι → ℤ) → V →L[ℂ] W) +
    ∑ α ∈ P.top, kerNorm s.natAbs (P.e α) + ∑ α ∈ P.low, kerNorm s.natAbs (P.b α)) * K,
    ENNReal.mul_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
      ⟨ENNReal.sum_ne_top.2 fun α _ => kerNorm_single_zero_ne_top _ _,
       ENNReal.sum_ne_top.2 fun α hα => P.rapid_e α hα _⟩,
       ENNReal.sum_ne_top.2 fun α hα => P.rapid_b α hα _⟩) ENNReal.ofReal_ne_top, fun c => ?_⟩
  rw [P.apply_eq, add_mul, add_mul, add_mul, add_mul]
  exact (sobNorm_add_le _ _ _).trans (add_le_add ((sobNorm_add_le _ _ _).trans (add_le_add
    (sobNorm_op_le s (fun α hα => (P.degree_top α hα).le) _ c)
    (sobNorm_op_le s (fun α hα => (P.degree_top α hα).le) _ c)))
    (sobNorm_op_le s (fun α hα => (P.degree_low α hα).le) _ c))

omit [CompleteSpace V] in
/-- A nearly elliptic system is additive on families of finite norm. -/
theorem apply_sub {s : ℤ} {c d : (ι → ℤ) → V} (hc : sobNorm (s + P.order) c ≠ ⊤)
    (hd : sobNorm (s + P.order) d ≠ ⊤) : P.apply (c - d) = P.apply c - P.apply d := by
  classical
  have key : ∀ (S : Finset (ι → ℕ)) (k : (ι → ℕ) → (ι → ℤ) → V →L[ℂ] W),
      (∀ α ∈ S, degree α ≤ P.order) → (∀ α ∈ S, ∀ r, kerNorm r (k α) ≠ ⊤) →
      op S k (c - d) = op S k c - op S k d := fun S k hS hk => by
    rw [op, op, op, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [← conv_sub (hk α hα _) (sobNorm_deriv_ne_top (hS α hα) hc)
      (sobNorm_deriv_ne_top (hS α hα) hd)]
    exact congrArg _ (funext fun n => smul_sub _ _ _)
  have htop : ∀ α ∈ P.top, degree α ≤ P.order := fun α hα => (P.degree_top α hα).le
  rw [P.apply_eq, P.apply_eq, P.apply_eq,
    key _ _ htop fun α _ r => kerNorm_single_zero_ne_top r _, key _ _ htop P.rapid_e,
    key _ _ (fun α hα => (P.degree_low α hα).le) P.rapid_b]
  abel

omit [CompleteSpace V] in
/-- A nearly elliptic system is continuous in the Sobolev norms. -/
theorem tendsto_sobNorm_apply_sub {β : Type*} {l : Filter β} {s : ℤ} {u : β → (ι → ℤ) → V}
    {c : (ι → ℤ) → V} (hu : ∀ b, sobNorm (s + P.order) (u b) ≠ ⊤)
    (hc : sobNorm (s + P.order) c ≠ ⊤)
    (h : Tendsto (fun b => sobNorm (s + P.order) (u b - c)) l (𝓝 0)) :
    Tendsto (fun b => sobNorm s (P.apply (u b) - P.apply c)) l (𝓝 0) := by
  obtain ⟨C, hC, hle⟩ := P.exists_sobNorm_apply_le s
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.const_mul h (Or.inr hC)) (fun b => bot_le) fun b => ?_
  rw [← P.apply_sub (hu b) hc]
  exact hle _

/-- **Interior gain.** -/
theorem exists_cutoff_gain [DecidableEq ι] {N K : Set (ι → ℝ)} (hN : IsOpen N) (hK : IsClosed K)
    (hKN : K ⊆ N) (hcube : N ⊆ openCube ι) :
    ∃ ψ θ : (ι → ℝ) → ℝ, ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ θ ∧ tsupport ψ ⊆ N ∧ tsupport θ ⊆ N ∧
      (∀ x ∈ K, ψ =ᶠ[𝓝 x] fun _ => 1) ∧ ∀ (t k : ℤ) (c : (ι → ℤ) → V), sobNorm t c ≠ ⊤ →
        sobNorm k (conv (scalarKer W (cutKer θ)) (P.apply c)) ≠ ⊤ →
          sobNorm (k + P.order) (conv (scalarKer V (cutKer ψ)) c) ≠ ⊤ := by
  obtain ⟨U, hU, hKU, hUN⟩ := normal_exists_closure_subset hK hN hKN
  obtain ⟨g, hg0, hg1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ι → ℝ) (n := ⊤)
    hU.isClosed_compl hK (disjoint_compl_left_iff_subset.2 hKU)
  have hgd : ContDiff ℝ ∞ g := g.contMDiff.contDiff
  have hgs : tsupport g ⊆ N := (closure_mono fun x hx => by
    by_contra hxU
    exact hx (hg0 hxU)).trans hUN
  -- the step from `a` to `b` after `g`, with support in `g ≥ a` and equal to one where `g ≥ b`
  let χ : ℝ → ℝ → (ι → ℝ) → ℝ := fun a b x => Real.smoothTransition ((g x - a) / (b - a))
  have hχd : ∀ a b, ContDiff ℝ ∞ (χ a b) := fun a b =>
    Real.smoothTransition.contDiff.comp ((hgd.sub contDiff_const).div_const _)
  have hχsupp : ∀ a b, a < b → tsupport (χ a b) ⊆ {x | a ≤ g x} := fun a b hab =>
    closure_minimal (fun x hx => by
      by_contra h
      refine hx (Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ ?_))
      · exact sub_nonpos.2 (not_le.1 h).le
      · exact (sub_pos.2 hab).le) (isClosed_le continuous_const hgd.continuous)
  have hχN : ∀ a b, 0 ≤ a → a < b → tsupport (χ a b) ⊆ N := fun a b ha hab => by
    have hsub : Function.support (χ a b) ⊆ Function.support g := fun x hx h0 => hx <| Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by rw [h0]; linarith) (sub_pos.2 hab).le)
    exact (closure_mono hsub).trans hgs
  have hχone : ∀ a b, a < b → ∀ x, b < g x → χ a b =ᶠ[𝓝 x] fun _ => 1 := fun a b hab x hx => by
    filter_upwards [(hgd.continuous.tendsto x).eventually (lt_mem_nhds hx)] with y hy
    exact Real.smoothTransition.one_of_one_le ((one_le_div (sub_pos.2 hab)).2 (by linarith))
  -- an increasing sequence of levels below `3 / 4`
  let l : ℕ → ℝ := fun j => 3 / 4 - 1 / (2 * j + 4)
  let l' : ℕ → ℝ := fun j => 3 / 4 - 1 / (2 * j + 5)
  have hl : ∀ j, l j < l' j ∧ l' j < l (j + 1) ∧ 1 / 2 ≤ l j ∧ l' j < 3 / 4 := fun j => by
    have h0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    refine ⟨sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) (by linarith)) _,
      sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)) _,
      ?_, sub_lt_self _ (by positivity)⟩
    have : 1 / (2 * (j : ℝ) + 4) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    simp only [l]
    linarith
  let φ : ℕ → (ι → ℝ) → ℝ := fun j => χ (l j) (l' j)
  have hφN : ∀ j, tsupport (φ j) ⊆ N := fun j =>
    hχN _ _ (by linarith [(hl j).2.2.1]) (hl j).1
  have hθN : tsupport (χ (1 / 8) (1 / 4)) ⊆ N := hχN _ _ (by norm_num) (by norm_num)
  have hψN : tsupport (χ (4 / 5) (9 / 10)) ⊆ N := hχN _ _ (by norm_num) (by norm_num)
  refine ⟨χ (4 / 5) (9 / 10), χ (1 / 8) (1 / 4), hχd _ _, hχd _ _, hψN, hθN,
    fun x hx => hχone _ _ (by norm_num) x (by rw [hg1 hx]; norm_num), fun t k c htc hk => ?_⟩
  have hkθ := kerNorm_cutKer_ne_top (hθN.trans hcube) (hχd (1 / 8) (1 / 4))
  have hkψ := kerNorm_cutKer_ne_top (hψN.trans hcube) (hχd (4 / 5) (9 / 10))
  have hker := fun j => kerNorm_cutKer_ne_top ((hφN j).trans hcube) (hχd (l j) (l' j))
  have hloc : ∀ j, Localises V (cutKer (φ (j + 1))) (cutKer (φ j)) := fun j =>
    localises_cutKer ((hφN _).trans hcube) (hχd _ _) ((hφN _).trans hcube) (hχd _ _) fun x hx =>
      hχone _ _ (hl j).1 x ((hl j).2.1.trans_le (hχsupp _ _ (hl (j + 1)).1 hx))
  have h0 : ∀ x : (ι → ℤ) → W, deriv 0 x = x := fun x => funext fun n => by simp [deriv, monomial]
  have h0V : ∀ x : (ι → ℤ) → V, deriv 0 x = x := fun x => funext fun n => by simp [deriv, monomial]
  have hPc : ∀ j, sobNorm k (conv (scalarKer W (cutKer (φ (j + 1)))) (P.apply c)) ≠ ⊤ := fun j => by
    have hlo : Localises W (cutKer (φ (j + 1))) (cutKer (χ (1 / 8) (1 / 4))) :=
      localises_cutKer ((hφN _).trans hcube) (hχd _ _) (hθN.trans hcube) (hχd _ _) fun x hx =>
        hχone _ _ (by norm_num) x ((by linarith [(hl (j + 1)).2.2.1] : (1 / 4 : ℝ) < l (j + 1))
          |>.trans_le (hχsupp _ _ (hl (j + 1)).1 hx))
    have h := hlo.conv_deriv (hker _) hkθ 0 (s := t - P.order)
      (P.sobNorm_apply_ne_top (s := t - P.order) (c := c) (by rwa [sub_add_cancel]))
    simp only [h0] at h
    rw [← h]
    exact sobNorm_conv_ne_top (kerNorm_scalarKer_ne_top (hker _ _)) hk
  set j := (k + P.order - t).toNat
  have hj := P.interior_regularity (fun j => cutKer (φ j)) hker hloc htc hPc j
  have hlo : Localises V (cutKer (χ (4 / 5) (9 / 10))) (cutKer (φ j)) :=
    localises_cutKer (hψN.trans hcube) (hχd _ _) ((hφN _).trans hcube) (hχd _ _) fun x hx =>
      hχone _ _ (hl j).1 x ((by linarith [(hl j).2.2.2] : l' j < 4 / 5).trans_le
        (hχsupp _ _ (by norm_num) hx))
  have h := hlo.conv_deriv hkψ (hker j) 0 htc
  simp only [h0V] at h
  rw [← h]
  refine sobNorm_conv_ne_top (kerNorm_scalarKer_ne_top (hkψ _))
    (ne_top_of_le_ne_top hj (sobNorm_mono ?_ _))
  have := Int.self_le_toNat (k + P.order - t)
  omega

end NearlyElliptic

end EllipticTorus
