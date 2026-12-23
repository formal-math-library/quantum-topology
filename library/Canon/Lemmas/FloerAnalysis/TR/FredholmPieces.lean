/-
Small zeros of a Fredholm family form compact pieces with generic regularity.
-/
import Canon.Lemmas.FloerAnalysis.TR.GenericRegular
import Canon.Lemmas.FloerAnalysis.TR.ParametrisedRegular
import Canon.Lemmas.FloerAnalysis.TR.RegularOpen

/-!
# Pieces from Fredholm maps

A family `F J` of differentiable maps of Banach spaces with continuous derivative, continuous in
the parameter uniformly on a ball, is proper on small balls near a point at which the derivative
has finite dimensional kernel and closed range: the part in the kernel converges along a
subsequence, and the rest is controlled by the values.  So the small zeros, seen through any
continuous map `Φ`, form a family compact over the parameters, with no further estimate.  When
finitely many directions complete the range at the centre, they make the singular parameters null
at every small zero.

## Main results

* `FloerAnalysis.TR.exists_pos_antilipschitz_ker`: the estimate of a map of closed range.
* `FloerAnalysis.TR.exists_fredholmPiece`: the pieces, with the three inputs of genericity.
-/

open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff NNReal

noncomputable section

namespace FloerAnalysis.TR

variable {W L : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [CompleteSpace L]

/-- A map with finite dimensional kernel and closed range bounds below all but the part in the
kernel, taken by some projection `P`. -/
theorem exists_pos_antilipschitz_ker (D : W →L[ℝ] L) [FiniteDimensional ℝ D.ker]
    (hD : IsClosed (range D)) :
    ∃ (P : W →L[ℝ] D.ker) (C : ℝ), 0 < C ∧ ∀ v, ‖v‖ ≤ C * (‖D v‖ + ‖P v‖) := by
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional D.ker
  have hinj : Injective (D.prod P) := (injective_iff_map_eq_zero _).2 fun v hv => by
    obtain ⟨h1, h2⟩ := Prod.mk_eq_zero.1 hv
    exact congrArg Subtype.val ((hP ⟨v, h1⟩).symm.trans h2)
  have hrange : range (D.prod P) = range D ×ˢ (univ : Set D.ker) := by
    refine subset_antisymm (range_subset_iff.2 fun v => ⟨mem_range_self v, mem_univ _⟩) ?_
    rintro ⟨_, k⟩ ⟨⟨v, rfl⟩, -⟩
    refine ⟨v + (k - P v : D.ker), Prod.ext ?_ ?_⟩
    · show D (v + ((k - P v : D.ker) : W)) = D v
      rw [map_add, show D ((k - P v : D.ker) : W) = 0 from (k - P v : D.ker).2, add_zero]
    · show P (v + ((k - P v : D.ker) : W)) = k
      rw [map_add, hP, add_sub_cancel]
  obtain ⟨C, hC⟩ := (D.prod P).antilipschitz_of_injective_of_isClosed_range hinj
    (hrange ▸ hD.prod isClosed_univ)
  refine ⟨P, C + 1, by positivity, fun v => ?_⟩
  have h := hC.le_mul_dist v 0
  simp only [dist_zero_right, map_zero] at h
  refine h.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one) ?_ (norm_nonneg _)
    (by positivity))
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

variable {𝒥 M Y : Type*} [TopologicalSpace 𝒥] [RegularSpace 𝒥] [TopologicalSpace M] [T2Space M]
  [FirstCountableTopology M]

/-- **Pieces from Fredholm maps.**  Near a zero of a family of maps, continuously differentiable
and uniformly continuous in the parameter, whose derivative there has finite dimensional kernel
and closed range and is completed by finitely many directions, the small zeros form a family
compact over the parameters, in which regularity persists and near each member of which finitely
many directions make the singular parameters null. -/
theorem exists_fredholmPiece {F : 𝒥 → W → L} {D : 𝒥 → W → W →L[ℝ] L} {J₀ : 𝒥} {N₀ : Set 𝒥}
    (hN₀ : IsOpen N₀) (hJ₀ : J₀ ∈ N₀) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hd : ∀ J ∈ N₀, ∀ η ∈ ball (0 : W) r₀, HasFDerivAt (F J) (D J η) η)
    (hDc : ∀ J ∈ N₀, ∀ η ∈ ball (0 : W) r₀, ContinuousAt (fun q : 𝒥 × W => D q.1 q.2) (J, η))
    (hFc : ∀ J ∈ N₀, ∀ ε > (0 : ℝ), ∀ᶠ J' in 𝓝 J, ∀ η ∈ ball (0 : W) r₀, ‖F J' η - F J η‖ ≤ ε)
    [FiniteDimensional ℝ (D J₀ 0).ker] (hrange : IsClosed (range (D J₀ 0)))
    (family : 𝒥 → ∀ {m : ℕ}, (Fin m → Y) → EuclideanSpace ℝ (Fin m) → 𝒥)
    (hzero : ∀ J {m : ℕ} (y : Fin m → Y), family J y 0 = J)
    (hcont : ∀ J {m : ℕ} (y : Fin m → Y), ContinuousAt (family J y) 0)
    {B : Y → 𝒥 → W → L}
    (hBc : ∀ a, ∀ J ∈ N₀, ∀ η ∈ ball (0 : W) r₀,
      ContinuousAt (fun q : 𝒥 × W => B a q.1 q.2) (J, η))
    (hsmooth : ∀ J ∈ N₀, ∀ {m : ℕ} (y : Fin m → Y), ∀ η ∈ ball (0 : W) r₀,
      ∃ U : Set (EuclideanSpace ℝ (Fin m) × W), IsOpen U ∧ ((0 : EuclideanSpace ℝ (Fin m)), η) ∈ U ∧
        ContDiffOn ℝ ∞ (fun z => F (family J y z.1) z.2) U ∧
        ∀ (a : EuclideanSpace ℝ (Fin m)) (ξ : W),
          fderiv ℝ (fun z : EuclideanSpace ℝ (Fin m) × W => F (family J y z.1) z.2) (0, η) (a, ξ) =
            D J η ξ + ∑ i, a i • B (y i) J η)
    {m₀ : ℕ} (y₀ : Fin m₀ → Y)
    (hsurj : ∀ l, ∃ (a : Fin m₀ → ℝ) (ξ : W), D J₀ 0 ξ + ∑ i, a i • B (y₀ i) J₀ 0 = l)
    (Φ : W → M) (hΦ : ContinuousOn Φ (ball 0 r₀)) (Reg : 𝒥 → M → Prop)
    (hReg : ∀ J ∈ N₀, ∀ η ∈ ball (0 : W) r₀, F J η = 0 →
      (Reg J (Φ η) ↔ Surjective (D J η))) :
    ∃ N ∈ 𝓝 J₀, ∃ r > 0, r < r₀ ∧ ∀ piece : 𝒥 → Set M,
      (piece = fun J => {w | J ∈ N ∧ ∃ η ∈ closedBall (0 : W) r, F J η = 0 ∧ Φ η = w}) →
      IsSeqCompactFamily piece ∧ IsRegularityOpen piece Reg ∧
      ∀ J, ∀ w ∈ piece J, ∃ Ys : Finset Y, ∃ N' ∈ 𝓝 w, ∀ {m : ℕ} (y : Fin m → Y),
        (↑Ys ⊆ range y) → ∀ w' ∈ piece J ∩ N', IsNullSingularAt piece Reg (family J y) w' := by
  classical
  -- the completed derivative
  let T : 𝒥 × W → (Fin m₀ → ℝ) × W →L[ℝ] L := fun q =>
    (D q.1 q.2).comp (ContinuousLinearMap.snd ℝ (Fin m₀ → ℝ) W) +
      ∑ i, ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m₀ => ℝ) i).smulRight
        (B (y₀ i) q.1 q.2)).comp (ContinuousLinearMap.fst ℝ (Fin m₀ → ℝ) W)
  have hTapply : ∀ q a ξ, T q (a, ξ) = D q.1 q.2 ξ + ∑ i, a i • B (y₀ i) q.1 q.2 := fun q a ξ => by
    simp [T, sum_apply]
  have hTs : Surjective (T (J₀, 0)) := fun l => by
    obtain ⟨a, ξ, h⟩ := hsurj l
    exact ⟨(a, ξ), (hTapply _ a ξ).trans h⟩
  have : FiniteDimensional ℝ
      ((T (J₀, 0)).comp (ContinuousLinearMap.inr ℝ (Fin m₀ → ℝ) W)).ker := by
    rw [show (T (J₀, 0)).comp (ContinuousLinearMap.inr ℝ (Fin m₀ → ℝ) W) = D J₀ 0 from
      ContinuousLinearMap.ext fun ξ => by simp [hTapply]]
    infer_instance
  have := finiteDimensional_ker_of_comp_inr (T (J₀, 0))
  have hTc : ContinuousAt T (J₀, 0) := by
    refine ((ContinuousLinearMap.compL ℝ ((Fin m₀ → ℝ) × W) W L).flip
      (ContinuousLinearMap.snd ℝ (Fin m₀ → ℝ) W)).continuous.continuousAt.comp
      (hDc J₀ hJ₀ 0 (mem_ball_self hr₀)) |>.add (tendsto_finsetSum _ fun i _ => ?_)
    exact (((ContinuousLinearMap.compL ℝ ((Fin m₀ → ℝ) × W) (Fin m₀ → ℝ) L).flip
      (ContinuousLinearMap.fst ℝ (Fin m₀ → ℝ) W)).continuous.comp
      (ContinuousLinearMap.smulRightL ℝ (Fin m₀ → ℝ) L
        (ContinuousLinearMap.proj i)).continuous).continuousAt.comp
      (hBc (y₀ i) J₀ hJ₀ 0 (mem_ball_self hr₀))
  obtain ⟨P, C, hC, hCv⟩ := exists_pos_antilipschitz_ker (D J₀ 0) hrange
  -- the neighbourhood and the radius
  obtain ⟨N₁, hN₁, U₁, hU₁, hprod⟩ := mem_nhds_prod_iff.1 (inter_mem
    (hTc.eventually (eventually_surjective_of_closedComplemented hTs
      (Submodule.ClosedComplemented.of_finiteDimensional _)))
    (Metric.tendsto_nhds.1 (hDc J₀ hJ₀ 0 (mem_ball_self hr₀)) (1 / (2 * C)) (by positivity)))
  obtain ⟨r₁, hr₁, hball⟩ := nhds_basis_closedBall.mem_iff.1 hU₁
  obtain ⟨N, hN, hNcl, hNsub⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem hN₁ (hN₀.mem_nhds hJ₀))
  set r := min r₁ (r₀ / 2)
  have hr : 0 < r := lt_min hr₁ (half_pos hr₀)
  have hrr₀ : r < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀)
  refine ⟨N, hN, r, hr, hrr₀, fun piece hpiece => ?_⟩
  subst hpiece
  have hcb : closedBall (0 : W) r ⊆ ball 0 r₀ := closedBall_subset_ball hrr₀
  have hgood : ∀ J ∈ N, ∀ η ∈ closedBall (0 : W) r,
      Surjective (T (J, η)) ∧ ‖D J η - D J₀ 0‖ < 1 / (2 * C) := fun J hJ η hη => by
    have h := hprod (mk_mem_prod (hNsub hJ).1
      (hball (closedBall_subset_closedBall (min_le_left _ _) hη)))
    exact ⟨h.1, by simpa [dist_eq_norm] using h.2⟩
  have hker : ∀ J ∈ N, ∀ η ∈ closedBall (0 : W) r, FiniteDimensional ℝ (D J η).ker := by
    intro J hJ η hη
    refine Module.Finite.of_injective (P.toLinearMap.comp (D J η).ker.subtype)
      ((injective_iff_map_eq_zero _).2 fun v hv => Subtype.ext ?_)
    have h1 := hCv v
    have h2 : ‖D J₀ 0 (v : W)‖ ≤ 1 / (2 * C) * ‖(v : W)‖ := by
      rw [← norm_neg, show -(D J₀ 0 (v : W)) = (D J η - D J₀ 0) v by simp [show D J η v = 0 from v.2]]
      exact ((D J η - D J₀ 0).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (hgood J hJ η hη).2.le (norm_nonneg _))
    have h3 : P (v : W) = 0 := hv
    rw [h3, norm_zero, add_zero] at h1
    have h4 : C * (1 / (2 * C) * ‖(v : W)‖) = ‖(v : W)‖ / 2 := by field_simp
    have h5 : ‖(v : W)‖ ≤ 0 := by nlinarith [mul_le_mul_of_nonneg_left h2 hC.le]
    exact norm_le_zero_iff.1 h5
  -- properness
  have hest : ∀ J ∈ N, ∀ η ∈ closedBall (0 : W) r, ∀ η' ∈ closedBall (0 : W) r,
      ‖η - η'‖ ≤ 2 * C * (‖F J η - F J η'‖ + ‖P η - P η'‖) := by
    intro J hJ η hη η' hη'
    have hmv : ‖F J η - F J η' - D J₀ 0 (η - η')‖ ≤ 1 / (2 * C) * ‖η - η'‖ :=
      (convex_closedBall (0 : W) r).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (fun z hz => (hd J (hNsub hJ).2 z (hcb hz)).hasFDerivWithinAt)
        (fun z hz => (hgood J hJ z hz).2.le) hη' hη
    have h1 := hCv (η - η')
    rw [map_sub P] at h1
    have h2 : ‖D J₀ 0 (η - η')‖ ≤ ‖F J η - F J η'‖ + 1 / (2 * C) * ‖η - η'‖ :=
      calc ‖D J₀ 0 (η - η')‖ =
          ‖(F J η - F J η') - (F J η - F J η' - D J₀ 0 (η - η'))‖ := by rw [sub_sub_cancel]
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add le_rfl hmv)
    have h3 : C * (1 / (2 * C) * ‖η - η'‖) = ‖η - η'‖ / 2 := by field_simp
    nlinarith [mul_le_mul_of_nonneg_left h2 hC.le]
  have hsub : ∀ (J : ℕ → 𝒥) (J' : 𝒥), Tendsto J atTop (𝓝 J') → ∀ η : ℕ → W,
      (∀ n, J n ∈ N ∧ η n ∈ closedBall (0 : W) r ∧ F (J n) (η n) = 0) →
      ∃ (φ : ℕ → ℕ) (η' : W), StrictMono φ ∧ J' ∈ N ∧ η' ∈ closedBall (0 : W) r ∧ F J' η' = 0 ∧
        Tendsto (η ∘ φ) atTop (𝓝 η') ∧ Tendsto (Φ ∘ η ∘ φ) atTop (𝓝 (Φ η')) := by
    intro J J' hlim η hη
    have hJ' : J' ∈ N := hNcl.mem_of_tendsto hlim (Eventually.of_forall fun n => (hη n).1)
    have : ProperSpace (D J₀ 0).ker := FiniteDimensional.proper_real _
    obtain ⟨p, -, φ, hφ, hp⟩ := (isCompact_closedBall (0 : (D J₀ 0).ker) (‖P‖ * r)).tendsto_subseq
      (x := fun n => P (η n)) fun n => mem_closedBall_zero_iff.2 ((P.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 (hη n).2.1) (norm_nonneg _)))
    have hF0 : Tendsto (fun n => F J' (η (φ n))) atTop (𝓝 0) := by
      refine Metric.tendsto_nhds.2 fun ε hε => ?_
      filter_upwards [(hlim.comp hφ.tendsto_atTop).eventually
        (hFc J' (hNsub hJ').2 (ε / 2) (half_pos hε))] with n hn
      have h := hn (η (φ n)) (hcb (hη _).2.1)
      rw [show F ((J ∘ φ) n) (η (φ n)) = 0 from (hη _).2.2, zero_sub, norm_neg] at h
      exact (dist_zero_right _).trans_lt (h.trans_lt (half_lt_self hε))
    have hcs : CauchySeq (η ∘ φ) := by
      refine Metric.cauchySeq_iff.2 fun ε hε => ?_
      obtain ⟨n₁, hn₁⟩ := Metric.cauchySeq_iff.1 hF0.cauchySeq (ε / (4 * C)) (by positivity)
      obtain ⟨n₂, hn₂⟩ := Metric.cauchySeq_iff.1 hp.cauchySeq (ε / (4 * C)) (by positivity)
      refine ⟨max n₁ n₂, fun a ha b hb => ?_⟩
      have h1 := hn₁ a ((le_max_left _ _).trans ha) b ((le_max_left _ _).trans hb)
      have h2 := hn₂ a ((le_max_right _ _).trans ha) b ((le_max_right _ _).trans hb)
      simp only [Function.comp_apply, dist_eq_norm] at h1 h2 ⊢
      refine (hest J' hJ' _ (hη _).2.1 _ (hη _).2.1).trans_lt ?_
      calc 2 * C * (‖F J' (η (φ a)) - F J' (η (φ b))‖ + ‖P (η (φ a)) - P (η (φ b))‖)
          < 2 * C * (ε / (4 * C) + ε / (4 * C)) :=
            mul_lt_mul_of_pos_left (add_lt_add h1 h2) (by positivity)
        _ = ε := by field_simp; ring
    obtain ⟨η', hη'⟩ := cauchySeq_tendsto_of_complete hcs
    have hmem : η' ∈ closedBall (0 : W) r :=
      isClosed_closedBall.mem_of_tendsto hη' (Eventually.of_forall fun n => (hη _).2.1)
    refine ⟨φ, η', hφ, hJ', hmem, ?_, hη',
      ((hΦ.continuousAt (isOpen_ball.mem_nhds (hcb hmem))).tendsto.comp hη')⟩
    exact tendsto_nhds_unique
      ((hd J' (hNsub hJ').2 η' (hcb hmem)).continuousAt.tendsto.comp hη') hF0
  refine ⟨fun J J' hlim w hw => ?_, fun J J' hlim w w₀ hw hw₀ hwlim hReg₀ => ?_, fun J w hw => ?_⟩
  · -- compactness
    choose hJN η hη hzero' hΦη using hw
    obtain ⟨φ, η', hφ, hJ', hmem, h0, -, hlimΦ⟩ :=
      hsub J J' hlim η fun n => ⟨hJN n, hη n, hzero' n⟩
    exact ⟨φ, Φ η', hφ, ⟨hJ', η', hmem, h0, rfl⟩, hlimΦ.congr fun n => hΦη (φ n)⟩
  · -- regularity persists
    by_contra hev
    obtain ⟨ψ, hψ, hnot⟩ := extraction_of_frequently_atTop (not_eventually.1 hev)
    choose hJN η hη hzero' hΦη using hw
    obtain ⟨φ, η', hφ, hJ', hmem, h0, hlimη, hlimΦ⟩ := hsub (J ∘ ψ) J' (hlim.comp hψ.tendsto_atTop)
      (η ∘ ψ) fun n => ⟨hJN _, hη _, hzero' _⟩
    have hw' : Φ η' = w₀ := tendsto_nhds_unique hlimΦ
      ((hwlim.comp (hψ.comp hφ).tendsto_atTop).congr fun n => (hΦη _).symm)
    have hs : Surjective (D J' η') :=
      (hReg J' (hNsub hJ').2 η' (hcb hmem) h0).1 (hw' ▸ hReg₀)
    have := hker J' hJ' η' hmem
    have hq : Tendsto (fun n => (J (ψ (φ n)), η (ψ (φ n)))) atTop (𝓝 (J', η')) :=
      (hlim.comp (hψ.comp hφ).tendsto_atTop).prodMk_nhds hlimη
    obtain ⟨n, hn⟩ := (((hDc J' (hNsub hJ').2 η' (hcb hmem)).tendsto.comp hq).eventually
      (eventually_surjective_of_closedComplemented hs
        (Submodule.ClosedComplemented.of_finiteDimensional _))).exists
    refine hnot (φ n) ?_
    rw [← hΦη (ψ (φ n))]
    exact (hReg _ (hNsub (hJN _)).2 _ (hcb (hη _)) (hzero' _)).2 hn
  -- null singular parameters
  obtain ⟨hJ, -⟩ := hw
  refine ⟨Finset.univ.image y₀, univ, univ_mem, fun {m} y hy w' hw' => ?_⟩
  set fam := family J y
  have hy' : ∀ i, ∃ j, y j = y₀ i := fun i => hy (by simp)
  choose σ hσ using hy'
  set G := fun z : EuclideanSpace ℝ (Fin m) × W => F (fam z.1) z.2
  have hfam : ∀ᶠ c in 𝓝 (0 : EuclideanSpace ℝ (Fin m)), fam c ∈ N₀ :=
    (hcont J y).eventually_mem (hN₀.mem_nhds (by rw [hzero]; exact (hNsub hJ).2))
  obtain ⟨δ₀, hδ₀, hfam'⟩ := Metric.mem_nhds_iff.1 hfam
  -- near each preimage the singular parameters are null
  have hloc : ∀ η ∈ closedBall (0 : W) r, F J η = 0 → ∃ O : Set (EuclideanSpace ℝ (Fin m) × W),
      IsOpen O ∧ ((0 : EuclideanSpace ℝ (Fin m)), η) ∈ O ∧ volume (Prod.fst '' {z ∈ O | G z = 0 ∧
        fam z.1 ∈ N₀ ∧ z.2 ∈ ball (0 : W) r₀ ∧ ¬ Surjective (D (fam z.1) z.2)}) = 0 := by
    intro η hη hη0
    obtain ⟨U, hUo, hU, hsm, hder⟩ := hsmooth J (hNsub hJ).2 y η (hcb hη)
    have hslice : ∀ z ∈ U, fam z.1 ∈ N₀ → z.2 ∈ ball (0 : W) r₀ →
        (fderiv ℝ G z).comp (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) W) =
          D (fam z.1) z.2 := fun z hz h1 h2 => by
      have hg : HasFDerivAt G (fderiv ℝ G z) (z.1, z.2) :=
        ((hsm.contDiffAt (hUo.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      exact (hg.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).unique (hd _ h1 _ h2)
    have hs : Surjective (fderiv ℝ G (0, η)) := fun l => by
      obtain ⟨⟨a, ξ⟩, hl⟩ := (hgood J hJ η hη).1 l
      rw [hTapply] at hl
      refine ⟨(WithLp.toLp 2 fun j => ∑ i ∈ Finset.univ.filter (σ · = j), a i, ξ), ?_⟩
      rw [hder, ← hl]
      refine congrArg (_ + ·) ?_
      show (∑ j, (∑ i ∈ Finset.univ.filter (σ · = j), a i) • B (y j) J η) = _
      rw [← Finset.sum_fiberwise Finset.univ σ fun i => a i • B (y₀ i) J η]
      refine Finset.sum_congr rfl fun j _ => (Finset.sum_smul ..).trans
        (Finset.sum_congr rfl fun i hi => ?_)
      rw [← hσ i, (Finset.mem_filter.1 hi).2]
    have hk : FiniteDimensional ℝ ((fderiv ℝ G ((0 : EuclideanSpace ℝ (Fin m)), η)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin m)) W)).ker := by
      rw [hslice (0, η) hU (by simp [fam, hzero, (hNsub hJ).2]) (hcb hη),
        show fam (0 : EuclideanSpace ℝ (Fin m)) = J from hzero J y]
      exact hker J hJ η hη
    obtain ⟨O, hO, hzO, hOU, hnull⟩ :=
      exists_nhds_null_singular_parameters volume hUo hsm hU hs
    refine ⟨O, hO, hzO, measure_mono_null (image_mono ?_) hnull⟩
    rintro z ⟨hz, hG, h1, h2, h3⟩
    exact ⟨hz, hG, by rwa [hslice z (hOU hz) h1 h2]⟩
  choose! O hOo hOmem hOnull using hloc
  set Zw := {η | η ∈ closedBall (0 : W) r ∧ F J η = 0 ∧ Φ η = w'}
  have hZ : IsCompact Zw := IsSeqCompact.isCompact fun η hη => by
    obtain ⟨φ, η', hφ, -, hmem, h0, hlimη, hlimΦ⟩ := hsub (fun _ => J) J tendsto_const_nhds η
      fun n => ⟨hJ, (hη n).1, (hη n).2.1⟩
    exact ⟨η', ⟨hmem, h0, tendsto_nhds_unique hlimΦ
      (tendsto_const_nhds.congr fun n => (hη (φ n)).2.2.symm)⟩, φ, hφ, hlimη⟩
  obtain ⟨t, htZ, hcov⟩ := hZ.elim_nhds_subcover
    (fun η => (fun ξ : W => ((0 : EuclideanSpace ℝ (Fin m)), ξ)) ⁻¹' O η)
    fun η hη => ((hOo η hη.1 hη.2.1).preimage (by fun_prop)).mem_nhds (hOmem η hη.1 hη.2.1)
  obtain ⟨b, hb⟩ := (𝓝 w').exists_antitone_basis
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∀ (c : EuclideanSpace ℝ (Fin m)) (η : W), ‖c‖ < 1 / (n + 1) →
      fam c ∈ N → η ∈ closedBall (0 : W) r → F (fam c) η = 0 → Φ η ∈ b n →
      ∃ i ∈ t, (c, η) ∈ O i := by
    by_contra! hcon
    choose c η hc hcN hη h0 hΦb hO using hcon
    have hc0 : Tendsto c atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => (hc n).le) tendsto_one_div_add_atTop_nhds_zero_nat
    have hJlim : Tendsto (fam ∘ c) atTop (𝓝 J) := by
      have h := (hcont J y).tendsto.comp hc0
      rwa [hzero] at h
    obtain ⟨φ, η', hφ, -, hmem, h0', hlimη, hlimΦ⟩ :=
      hsub (fam ∘ c) J hJlim η fun n => ⟨hcN n, hη n, h0 n⟩
    have hw'' : Φ η' = w' :=
      tendsto_nhds_unique hlimΦ ((hb.tendsto hΦb).comp hφ.tendsto_atTop)
    obtain ⟨i, hi, hiO⟩ := mem_iUnion₂.1 (hcov (show η' ∈ Zw from ⟨hmem, h0', hw''⟩))
    obtain ⟨k, hk⟩ := (((hc0.comp hφ.tendsto_atTop).prodMk_nhds hlimη).eventually
      ((hOo i (htZ i hi).1 (htZ i hi).2.1).mem_nhds hiO)).exists
    exact hO (φ k) i hi hk
  refine ⟨b n, hb.mem_of_mem trivial, min δ₀ (1 / ((n : ℝ) + 1)), lt_min hδ₀ Nat.one_div_pos_of_nat,
    measure_mono_null ?_ ((measure_biUnion_null_iff t.countable_toSet).2
      fun i hi => hOnull i (htZ i hi).1 (htZ i hi).2.1)⟩
  rintro c ⟨hc, u, ⟨⟨hcN, η, hη, h0, hu⟩, hun⟩, hnot⟩
  obtain ⟨i, hi, hiO⟩ := hn c η (hc.trans_le (min_le_right _ _)) hcN hη h0 (hu ▸ hun)
  refine mem_biUnion hi ⟨(c, η), ⟨hiO, h0, (hNsub hcN).2, hcb hη, fun hs => hnot ?_⟩, rfl⟩
  rw [← hu]
  exact (hReg _ (hNsub hcN).2 η (hcb hη) h0).2 hs

end FloerAnalysis.TR
