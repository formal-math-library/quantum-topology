/-
Lemmas only: motions of a surface that parametrise the sheets of a path by their first coordinate.
-/
import Canon.Lemmas.BareCurves.Node.NearSheets
import Canon.Lemmas.Covering.EquivariantChart
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Complex.ReImTopology

/-!
# Sheets near the identity

The surfaces of a path that starts at a curve with sheets are near the curve off the centres of the
sheets.  The first coordinates of their sheets are there near the identity of the disc, and
homeomorphisms of the surface make them equal to it.

## Main results

* `BareCurves.exists_homeomorph_add`: maps of the half plane near the identity are homeomorphisms.
* `BareCurves.HasSheets.eventually_exists_homeomorph`: the homeomorphisms of the surface.
-/

open Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff NNReal

noncomputable section

namespace BareCurves

/-- A smooth family that vanishes at `p₀` has small Lipschitz constants near `p₀`. -/
theorem eventually_lipschitzOnWith {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {H K : Set ℂ} (hH : Convex ℝ H) (hH' : UniqueDiffOn ℝ H) (hHc : IsClosed H) (hK : IsCompact K)
    {g : P → ℂ → ℂ} {p₀ : P}
    (hg : ∀ a ∈ K ∩ H, ContDiffWithinAt ℝ 1 (uncurry g) (univ ×ˢ H) (p₀, a))
    (hgK : ∀ p, ∀ a ∉ K, g p a = 0) (hg₀ : ∀ a ∈ H, g p₀ a = 0) {ε : ℝ≥0} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 p₀, LipschitzOnWith ε (g p) H ∧ DifferentiableOn ℝ (g p) H := by
  have h1 : ∀ᶠ p in 𝓝 p₀, ∀ a ∈ K ∩ H,
      DifferentiableWithinAt ℝ (g p) H a ∧ ‖fderivWithin ℝ (g p) H a‖₊ ≤ ε := by
    refine ((hK.inter_right hHc).eventually_forall_of_forall_eventually (x₀ := p₀)
      (P := fun p a => a ∈ H → DifferentiableWithinAt ℝ (g p) H a ∧
        ‖fderivWithin ℝ (g p) H a‖₊ ≤ ε) fun a ha => ?_).mono fun p hp a ha => hp a ha ha.2
    have h2 : ContDiffWithinAt ℝ 0 (fun q : P × ℂ => fderivWithin ℝ (g q.1) H q.2) (univ ×ˢ H)
        (p₀, a) := by
      refine ContDiffWithinAt.fderivWithin (n := 1) (f := fun q : P × ℂ => g q.1) ?_
        contDiffWithinAt_snd hH' (by simp) ⟨trivial, ha.2⟩ fun q hq => hq.2
      exact ContDiffWithinAt.comp (g := uncurry g) (f := fun q : (P × ℂ) × ℂ => (q.1.1, q.2))
        (t := univ ×ˢ H) ((p₀, a), a) (hg a ha)
        (contDiff_fst.fst.prodMk contDiff_snd).contDiffWithinAt fun q hq => ⟨trivial, hq.2⟩
    have h3 : fderivWithin ℝ (g p₀) H a = 0 := by
      rw [fderivWithin_congr hg₀ (hg₀ a ha.2), fderivWithin_const_apply]
    have h4 := (hg a ha).eventually (by simp)
    rw [insert_eq_of_mem (mk_mem_prod (mem_univ p₀) ha.2)] at h4
    have h5 := h2.continuousWithinAt.eventually_mem (s := {L | ‖L‖₊ < ε})
      ((isOpen_lt continuous_nnnorm continuous_const).mem_nhds (by simpa [h3] using hε))
    filter_upwards [eventually_nhdsWithin_iff.1 h4, eventually_nhdsWithin_iff.1 h5] with q hq hq'
      hqH
    refine ⟨?_, le_of_lt (hq' ⟨trivial, hqH⟩)⟩
    exact DifferentiableWithinAt.comp (g := uncurry g) (f := (q.1, ·)) q.2
      ((hq ⟨trivial, hqH⟩).differentiableWithinAt (by simp))
      ((differentiableWithinAt_const q.1).prodMk differentiableWithinAt_id)
      fun b hb => ⟨trivial, hb⟩
  filter_upwards [h1] with p hp
  have h2 (a : ℂ) (ha : a ∈ H) (haK : a ∉ K) : HasFDerivWithinAt (g p) (0 : ℂ →L[ℝ] ℂ) H a :=
    (hasFDerivWithinAt_const 0 a H).congr_of_eventuallyEq (by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hK.isClosed.isOpen_compl.mem_nhds haK)] with b hb
      exact hgK p b hb) (hgK p a haK)
  have h3 : DifferentiableOn ℝ (g p) H := fun a ha => by
    by_cases haK : a ∈ K
    exacts [(hp a ⟨haK, ha⟩).1, (h2 a ha haK).differentiableWithinAt]
  refine ⟨hH.lipschitzOnWith_of_nnnorm_fderivWithin_le h3 fun a ha => ?_, h3⟩
  by_cases haK : a ∈ K
  · exact (hp a ⟨haK, ha⟩).2
  · rw [(h2 a ha haK).fderivWithin (hH' a ha), nnnorm_zero]
    exact hε.le

/-- Maps near the identity of the plane, or of the upper half plane `H`, are homeomorphisms. -/
theorem exists_homeomorph_add {H : Set ℂ} (hH : H = univ ∨ H = {a | 0 ≤ a.im}) {g : ℂ → ℂ} {c : ℝ≥0}
    (hc : c < 1) (hg : LipschitzOnWith c g H) (hgd : DifferentiableOn ℝ g H)
    (hr : ∀ a ∈ frontier H, (g a).im = 0) :
    ∃ Φ : ℂ ≃ₜ ℂ, (∀ a ∈ H, Φ a = a + g a) ∧ (∀ a, Φ a ∈ H ↔ a ∈ H) ∧
      ∀ a ∈ interior H, Injective (fderiv ℝ Φ a) := by
  -- a retraction to `H`
  obtain ⟨π, hπ, hπH, hπi, hπf⟩ : ∃ π : ℂ → ℂ, LipschitzWith 1 π ∧ (∀ a, π a ∈ H) ∧
      (∀ a ∈ H, π a = a) ∧ ∀ a ∉ H, π a ∈ frontier H := by
    rcases hH with rfl | rfl
    · exact ⟨id, LipschitzWith.id, fun _ => trivial, fun _ _ => rfl, fun a ha => (ha trivial).elim⟩
    · refine ⟨fun a => ⟨a.re, max a.im 0⟩, .mk_one fun a b => ?_, fun a => le_max_right a.im 0,
        fun a ha => Complex.ext rfl (max_eq_left ha), fun a ha => ?_⟩
      · rw [Complex.dist_eq_re_im, Complex.dist_eq_re_im]
        refine Real.sqrt_le_sqrt (add_le_add le_rfl (sq_le_sq.2 ?_))
        exact abs_max_sub_max_le_abs a.im b.im 0
      · rw [Complex.frontier_setOfPred_le_im]
        exact max_eq_right (not_le.1 ha).le
  have happ : ApproximatesLinearOn (fun a => a + g (π a))
      (ContinuousLinearEquiv.refl ℝ ℂ : ℂ →L[ℝ] ℂ) univ c := fun a _ b _ => by
    have h := (hg.dist_le_mul _ (hπH a) _ (hπH b)).trans
      (mul_le_mul_of_nonneg_left (hπ.dist_le_mul a b) c.2)
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.id_apply]
    ring
  have hN : c < ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    rwa [show ((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ) = ContinuousLinearMap.id ℝ ℂ
      from rfl, ContinuousLinearMap.nnnorm_id, inv_one]
  let Φ := happ.toHomeomorph _ (Or.inr hN)
  have hΦ (a : ℂ) (ha : a ∈ H) : Φ a = a + g a := congrArg (fun b => a + g b) (hπi a ha)
  have hΦH (a : ℂ) : Φ a ∈ H ↔ a ∈ H := ?_
  · refine ⟨Φ, hΦ, hΦH, fun a ha => ?_⟩
    rw [mem_interior_iff_mem_nhds] at ha
    have h1 : ‖-fderiv ℝ g a‖ < 1 := by
      rw [norm_neg]
      exact (norm_fderiv_le_of_lipschitzOn ℝ ha hg).trans_lt hc
    have h2 : HasFDerivAt Φ (ContinuousLinearEquiv.unitsEquiv ℝ ℂ (Units.oneSub _ h1) : ℂ →L[ℝ] ℂ)
        a := by
      have h3 := (hasFDerivAt_id a).add ((hgd.differentiableAt ha).hasFDerivAt (𝕜 := ℝ))
      refine (h3.congr_of_eventuallyEq ?_).congr_fderiv ?_
      · filter_upwards [ha] with x hx using hΦ x hx
      · ext v
        simp [sub_eq_add_neg]
    exact h2.fderiv ▸ ContinuousLinearEquiv.injective _
  change a + g (π a) ∈ H ↔ a ∈ H
  by_cases ha : a ∈ H
  · refine iff_of_true ?_ ha
    rw [hπi a ha]
    rcases hH with rfl | rfl
    · trivial
    · rw [Complex.frontier_setOfPred_le_im] at hr
      have h1 := hg.dist_le_mul a ha (a.re : ℂ) (by simp)
      have h2 : dist a a.re = a.im := by
        rw [Complex.dist_of_re_eq (Complex.ofReal_re a.re).symm, Complex.ofReal_im,
          Real.dist_0_eq_abs, abs_of_nonneg ha]
      have h3 := (Complex.abs_im_le_norm _).trans (dist_eq_norm (g a) _ ▸ h1)
      rw [h2, Complex.sub_im, hr _ (Complex.ofReal_im _), sub_zero] at h3
      have h4 : c * a.im ≤ a.im := mul_le_of_le_one_left ha (NNReal.coe_le_one.2 hc.le)
      change 0 ≤ a.im + (g a).im
      linarith [(abs_le.1 h3).1]
  · refine iff_of_false (fun h => ?_) ha
    rcases hH with rfl | rfl
    · exact ha trivial
    · rw [mem_ofPred_eq, Complex.add_im, hr _ (hπf a ha), add_zero] at h
      exact ha h

/-- Homeomorphisms of discs in a space are together a homeomorphism of the space. -/
theorem exists_homeomorph_sheets {S : Type*} [TopologicalSpace S] [T2Space S] {n : ℕ} {Ω : Set ℂ}
    {κ : Fin n → ℂ → S} (hκ : ∀ k, IsOpenEmbedding fun a : Ω => κ k a)
    (hd : ∀ k l, k ≠ l → Disjoint (κ k '' Ω) (κ l '' Ω)) {K : Set ℂ} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω) {Φ : Fin n → ℂ ≃ₜ ℂ} (hΦ : ∀ k a, Φ k a ∈ Ω ↔ a ∈ Ω)
    (hΦK : ∀ k, ∀ a ∈ Ω, a ∉ K → Φ k a = a) :
    ∃ Λ : S ≃ₜ S, (∀ k, ∀ a ∈ Ω, Λ (κ k a) = κ k (Φ k a)) ∧
      ∀ x, (∀ k, ∀ a ∈ K, x ≠ κ k a) → Λ x = x := by
  let j (q : Fin n × Ω) : S := κ q.1 q.2
  have hj : IsOpenEmbedding j := .of_continuous_injective_isOpenMap
    (continuous_prod_of_discrete_left.2 fun k => (hκ k).continuous) (fun q q' h => by
      by_cases hk : q.1 = q'.1
      · refine Prod.ext hk ((hκ q.1).injective ?_)
        exact h.trans (by simp only [j, hk])
      · exact ((hd _ _ hk).le_bot ⟨⟨_, q.2.2, rfl⟩, _, q'.2.2, h.symm⟩).elim)
    (isOpenMap_prod_of_discrete_left.2 fun k => (hκ k).isOpenMap)
  let ψ : Fin n × Ω ≃ₜ Fin n × Ω :=
    { toFun := fun q => (q.1, ⟨Φ q.1 q.2, (hΦ _ _).2 q.2.2⟩)
      invFun := fun q => (q.1, ⟨(Φ q.1).symm q.2, (hΦ q.1 _).1 (by simp)⟩)
      left_inv := fun q => by simp
      right_inv := fun q => by simp
      continuous_toFun := continuous_prod_of_discrete_left.2 fun k =>
        continuous_const.prodMk (((Φ k).continuous.comp continuous_subtype_val).subtype_mk _)
      continuous_invFun := continuous_prod_of_discrete_left.2 fun k =>
        continuous_const.prodMk (((Φ k).symm.continuous.comp continuous_subtype_val).subtype_mk _) }
  have hC : IsCompact (univ ×ˢ (Subtype.val ⁻¹' K) : Set (Fin n × Ω)) :=
    isCompact_univ.prod (Subtype.isCompact_iff.2 (by
      rwa [image_preimage_eq_of_subset (by simpa using hKΩ)]))
  let c := hj.isEmbedding.toHomeomorph.symm
  let Λ := Homeomorph.chartExtendHomeomorph hj.isOpen_range c hC ψ fun q hq =>
    Prod.ext rfl (Subtype.ext (hΦK q.1 q.2 q.2.2 fun h => hq ⟨trivial, h⟩))
  have h1 (q : Fin n × Ω) : Λ (j q) = j (ψ q) := by
    refine (Homeomorph.chartExtend_coe c ψ ⟨j q, q, rfl⟩).trans ?_
    have h2 : c ⟨j q, q, rfl⟩ = q := hj.isEmbedding.toHomeomorph.symm_apply_apply q
    rw [h2]
    rfl
  refine ⟨Λ, fun k a ha => h1 (k, ⟨a, ha⟩), fun x hx => ?_⟩
  by_cases h : x ∈ range j
  · obtain ⟨⟨k, a, ha⟩, rfl⟩ := h
    refine (h1 (k, ⟨a, ha⟩)).trans ?_
    change κ k (Φ k a) = κ k a
    rw [hΦK k a ha fun h => hx k a h rfl]
  · exact Homeomorph.chartExtend_of_notMem c ψ h

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [T2Space S] {u : S → X} {M : Type} {J' : ℝ → EndoField E X} {i : M → X} {t₀ : ℝ}
  {φ : ℝ → X → Fin 3 → ℂ} {U : Set (ℝ × X)} {n : ℕ} {Ω : Set ℂ} {κ : Fin n → ℂ → S}

/-- A surface near the sheets is moved by a homeomorphism near the identity such that on the sheets,
off small discs, it is parametrised by the first coordinate. -/
theorem HasSheets.eventually_exists_homeomorph (h : HasSheets J' i t₀ u φ U Ω κ) {t : ℝ → ℝ}
    (ht : Tendsto t (𝓝[>] 0) (𝓝 t₀)) {path : ℝ → S → X} (hp0 : path 0 = u)
    (hps : ∀ p, (∀ k, p ≠ κ k 0) → ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, E) ∞
      (fun q : ℝ × S => path q.1 q.2) (0, p)) {δ : ℝ} (hδ : 0 < δ)
    (hpa : ∀ᶠ r in 𝓝[>] 0, ∀ k, ∀ a ∈ Ω, 7 / 4 < ‖a‖ → ‖a‖ < 15 / 8 →
      φ (t r) (path r (κ k a)) 0 = a)
    (hpb : ∀ᶠ r in 𝓝[>] 0, ∀ k, ∀ a ∈ Ω, δ / 2 ≤ ‖a‖ → a ∉ interior Ω →
      path r (κ k a) ∈ range i) :
    ∀ᶠ r in 𝓝[>] 0, ∃ (Λ : S ≃ₜ S) (Φ : Fin n → ℂ ≃ₜ ℂ),
      (∀ x, (∀ k, ∀ a ∈ Ω, ‖a‖ ≤ 7 / 4 → x ≠ κ k a) → Λ x = x) ∧
      ∀ k, (∀ a, Φ k a ∈ Ω ↔ a ∈ Ω) ∧ ∀ a ∈ Ω, Λ (κ k a) = κ k (Φ k a) ∧ ‖Φ k a‖ ≤ 2 * ‖a‖ ∧
        (δ ≤ ‖a‖ → ‖a‖ < 15 / 8 → (t r, path r (κ k a)) ∈ U ∧ φ (t r) (path r (κ k a)) 0 = Φ k a ∧
          (a ∈ interior Ω → Injective (fderiv ℝ (Φ k) a))) := by
  obtain ⟨H, hH, hΩ⟩ : ∃ H : Set ℂ, (H = univ ∨ H = {a | 0 ≤ a.im}) ∧ Ω = H ∩ ball 0 2 := by
    rcases h.domain with h1 | h1
    · exact ⟨_, .inr rfl, by rw [h1]; ext; simp [halfDisc]⟩
    · exact ⟨_, .inl rfl, by rw [h1, univ_inter]⟩
  have hHc : IsClosed H := by
    rcases hH with rfl | rfl
    exacts [isClosed_univ, isClosed_le continuous_const Complex.continuous_im]
  have hHx : Convex ℝ H := by
    rcases hH with rfl | rfl
    exacts [convex_univ, convex_halfSpace_im_ge 0]
  have hHi : (interior H).Nonempty := by
    rcases hH with rfl | rfl
    · simp
    · refine ⟨Complex.I, mem_interior_iff_mem_nhds.2 ?_⟩
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (by simp : (0 : ℝ) < Complex.I.im)] with a ha using ha.le
  have h0 : (0 : ℂ) ∈ Ω := hΩ ▸ ⟨by rcases hH with rfl | rfl <;> simp, by simp⟩
  let K : Set ℂ := {a | δ / 2 ≤ ‖a‖ ∧ ‖a‖ ≤ 15 / 8}
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) (15 / 8)).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm).inter
      (isClosed_le continuous_norm continuous_const)) fun a ha => mem_closedBall_zero_iff.2 ha.2
  have hKΩ : ∀ a ∈ K ∩ H, a ∈ Ω ∧ a ≠ 0 := fun a ha => by
    refine ⟨hΩ ▸ ⟨ha.2, mem_ball_zero_iff.2 (ha.1.2.trans_lt (by norm_num))⟩, ?_⟩
    exact norm_pos_iff.1 ((half_pos hδ).trans_le ha.1.1)
  obtain ⟨χ, hχ, hχ₀, hχ₁⟩ : ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧
      (∀ a, ‖a‖ ≤ δ / 2 ∨ 29 / 16 ≤ ‖a‖ → χ a = 0) ∧ ∀ a, δ ≤ ‖a‖ → ‖a‖ ≤ 7 / 4 → χ a = 1 := by
    obtain ⟨χ, h1, h2, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, ℂ) (n := ⊤)
      (s := {a : ℂ | ‖a‖ ≤ δ / 2} ∪ {a | 29 / 16 ≤ ‖a‖}) (t := {a | δ ≤ ‖a‖} ∩ {a | ‖a‖ ≤ 7 / 4})
      ((isClosed_le continuous_norm continuous_const).union
        (isClosed_le continuous_const continuous_norm))
      ((isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)) (Set.disjoint_left.2 fun a ha ha' => by
          obtain ⟨h1, h2⟩ : δ ≤ ‖a‖ ∧ ‖a‖ ≤ 7 / 4 := ha'
          rcases ha with (ha : ‖a‖ ≤ δ / 2) | (ha : 29 / 16 ≤ ‖a‖) <;> linarith)
    exact ⟨χ, χ.contMDiff.contDiff, fun a ha => h1 ha, fun a ha ha' => h2 ⟨ha, ha'⟩⟩
  -- the sheets of the path are smooth, with parameters
  have h1 (k : Fin n) (a : ℂ) (ha : a ∈ K ∩ H) : ContMDiffWithinAt 𝓘(ℝ, (ℝ × ℝ) × ℂ)
      (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞ (fun q : (ℝ × ℝ) × ℂ => (q.1.1, path q.1.2 (κ k q.2)))
        (univ ×ˢ H) ((t₀, 0), a) := by
    have h2 : ContMDiffWithinAt 𝓘(ℝ, ℂ) (𝓡∂ 2) ∞ (κ k) H a :=
      (h.contMDiffOn k a (hKΩ a ha).1).mono_of_mem_nhdsWithin <| by
        rw [hΩ]
        exact inter_mem_nhdsWithin _ (isOpen_ball.mem_nhds (hΩ ▸ (hKΩ a ha).1 : a ∈ H ∩ ball 0 2).2)
    have h3 := hps (κ k a) fun l hl => (hKΩ a ha).2 (h.eq_and_eq (hKΩ a ha).1 h0 hl).2
    have h4 : ContMDiffWithinAt 𝓘(ℝ, (ℝ × ℝ) × ℂ) (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) ∞
        (fun q : (ℝ × ℝ) × ℂ => (q.1.2, κ k q.2)) (univ ×ˢ H) ((t₀, 0), a) :=
      (contDiff_fst.snd.contMDiff _).contMDiffWithinAt.prodMk
        (h2.comp ((t₀, 0), a) (contDiff_snd.contMDiff _).contMDiffWithinAt fun q hq => hq.2)
    exact (contDiff_fst.fst.contMDiff _).contMDiffWithinAt.prodMk
      (h3.comp_contMDiffWithinAt (x := ((t₀, 0), a)) h4)
  let γ (k : Fin n) (p : ℝ × ℝ) (a : ℂ) : ℂ := χ a • (φ p.1 (path p.2 (κ k a)) 0 - a)
  have hγ (k : Fin n) (a : ℂ) (ha : a ∈ K ∩ H) :
      ContDiffWithinAt ℝ ∞ (uncurry (γ k)) (univ ×ˢ H) ((t₀, 0), a) := by
    have h2 := (h.isFlatChart.contMDiffOn.contMDiffAt (h.isFlatChart.isOpen.mem_nhds
      (h.mem k a (hKΩ a ha).1).1))
    have h3 := (ContMDiffAt.comp_contMDiffWithinAt (x := ((t₀, 0), a))
      (by simpa only [hp0] using h2) (h1 k a ha)).contDiffWithinAt
    exact (hχ.comp contDiff_snd).contDiffWithinAt.smul
      (((contDiff_apply ℝ ℂ (0 : Fin 3)).contDiffAt.comp_contDiffWithinAt _ h3).sub
        contDiff_snd.contDiffWithinAt)
  have hχK (a : ℂ) (ha : a ∉ K) : χ a = 0 := hχ₀ a <| (not_and_or.1 ha).imp
    (fun h => (not_le.1 h).le) fun h => (by norm_num : (29 / 16 : ℝ) ≤ 15 / 8).trans (not_le.1 h).le
  have h2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, 0), ∀ k, ∀ a ∈ K ∩ H, (p.1, path p.2 (κ k a)) ∈ U := by
    refine eventually_all.2 fun k => ((hK.inter_right hHc).eventually_forall_of_forall_eventually
      (P := fun p a => a ∈ H → (p.1, path p.2 (κ k a)) ∈ U) fun a ha => ?_).mono
        fun p hp a ha => hp a ha ha.2
    have h3 := (h1 k a ha).continuousWithinAt.eventually_mem (h.isFlatChart.isOpen.mem_nhds
      (by simpa only [hp0] using (h.mem k a (hKΩ a ha).1).1))
    exact (eventually_nhdsWithin_iff.1 h3).mono fun q hq hqH => hq ⟨trivial, hqH⟩
  have h3 (k : Fin n) : ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, 0), LipschitzOnWith 2⁻¹ (γ k p) H ∧
      DifferentiableOn ℝ (γ k p) H := by
    refine eventually_lipschitzOnWith hHx (uniqueDiffOn_convex hHx hHi) hHc hK
      (fun a ha => (hγ k a ha).of_le (by simp)) (fun p a ha => ?_) (fun a ha => ?_) (by norm_num)
    · exact (congrArg (· • _) (hχK a ha)).trans (zero_smul _ _)
    · by_cases haK : a ∈ K
      · have h5 := h.apply_zero k a (hKΩ a ⟨haK, ha⟩).1
        exact (congrArg (χ a • ·) (sub_eq_zero.2 (by rwa [hp0]))).trans (smul_zero _)
      · exact (congrArg (· • _) (hχK a haK)).trans (zero_smul _ _)
  have h4 : Tendsto (fun r => (t r, r)) (𝓝[>] 0) (𝓝 (t₀, 0)) :=
    ht.prodMk_nhds (tendsto_id.mono_left nhdsWithin_le_nhds)
  filter_upwards [h4.eventually h2, h4.eventually (eventually_all.2 h3), hpa, hpb]
    with r hrU hrL hra hrb
  choose Φ hΦ hΦH hΦd using fun k => exists_homeomorph_add hH (c := 2⁻¹)
    (inv_lt_one_of_one_lt₀ one_lt_two) (hrL k).1 (hrL k).2 fun a ha => by
      have haH := hHc.frontier_subset ha
      by_cases haK : a ∈ K
      · have h5 := (h.isFlatChart.mem_range_iff _ (hrU k a ⟨haK, haH⟩)).1 (hrb k a
          (hKΩ a ⟨haK, haH⟩).1 haK.1 fun h => ha.2 (interior_mono
            (hΩ.trans_subset inter_subset_left) h)) 0
        have h6 : a.im = 0 := by
          rcases hH with rfl | rfl
          · simp at ha
          · rwa [Complex.frontier_setOfPred_le_im] at ha
        change (χ a • (φ (t r) (path r (κ k a)) 0 - a)).im = 0
        rw [Complex.smul_im, Complex.sub_im, h5, h6, sub_zero, smul_zero]
      · exact congrArg Complex.im ((congrArg (· • _) (hχK a haK)).trans (zero_smul _ _))
  have hΩH {a : ℂ} (ha : a ∈ Ω) : a ∈ H := (hΩ ▸ ha : a ∈ H ∩ ball 0 2).1
  -- far from the centre nothing moves
  have h5 (k : Fin n) (a : ℂ) (ha : a ∈ H) (ha' : 7 / 4 < ‖a‖) : Φ k a = a := by
    refine (hΦ k a ha).trans (add_eq_left.2 ?_)
    by_cases h6 : ‖a‖ < 15 / 8
    · exact (congrArg (χ a • ·) (sub_eq_zero.2 (hra k a (hΩ ▸ ⟨ha, mem_ball_zero_iff.2
        (h6.trans (by norm_num))⟩) ha' h6))).trans (smul_zero _)
    · exact (congrArg (· • _) (hχ₀ a (.inr (by linarith)))).trans (zero_smul _ _)
  have h6 (k : Fin n) (a : ℂ) (ha : a ∈ H) (ha' : ‖a‖ ≤ 7 / 4) : ‖Φ k a‖ ≤ 7 / 4 :=
    not_lt.1 fun h7 => by
      have h8 := (Φ k).injective (h5 k (Φ k a) ((hΦH k a).2 ha) h7)
      rw [h8] at h7
      exact h7.not_ge ha'
  have h7 (k : Fin n) (a : ℂ) : Φ k a ∈ Ω ↔ a ∈ Ω := by
    rw [hΩ, mem_inter_iff, mem_inter_iff, hΦH]
    refine and_congr_right fun ha => ?_
    by_cases h8 : 7 / 4 < ‖a‖
    · rw [h5 k a ha h8]
    · exact iff_of_true (mem_ball_zero_iff.2 ((h6 k a ha (not_lt.1 h8)).trans_lt (by norm_num)))
        (mem_ball_zero_iff.2 ((not_lt.1 h8).trans_lt (by norm_num)))
  obtain ⟨Λ, hΛ, hΛ'⟩ := exists_homeomorph_sheets h.isOpenEmbedding h.disjoint
    (h.isCompact (s := 7 / 4) (by norm_num)) (fun a ha => ha.1) h7 fun k a ha haK =>
      h5 k a (hΩH ha) (not_le.1 fun h => haK ⟨ha, h⟩)
  refine ⟨Λ, Φ, fun x hx => hΛ' x fun k a ha => hx k a ha.1 ha.2, fun k => ⟨h7 k, fun a ha =>
    ⟨hΛ k a ha, ?_, fun h8 h9 => ⟨hrU k a ⟨⟨by linarith, h9.le⟩, hΩH ha⟩, ?_, fun hai => hΦd k a
      (interior_mono (hΩ.trans_subset inter_subset_left) hai)⟩⟩⟩⟩
  · have h8 := (hrL k).1.dist_le_mul a (hΩH ha) 0 (hΩH h0)
    have h9 : γ k (t r, r) 0 = 0 :=
      (congrArg (· • _) (hχ₀ 0 (.inl (by rw [norm_zero]; positivity)))).trans (zero_smul _ _)
    rw [h9, dist_zero_right, dist_zero_right] at h8
    rw [hΦ k a (hΩH ha)]
    refine (norm_add_le _ _).trans ?_
    rw [NNReal.coe_inv, NNReal.coe_ofNat] at h8
    linarith [norm_nonneg a]
  · by_cases h10 : 7 / 4 < ‖a‖
    · exact (hra k a ha h10 h9).trans (h5 k a (hΩH ha) h10).symm
    · rw [hΦ k a (hΩH ha)]
      change _ = a + χ a • (φ (t r) (path r (κ k a)) 0 - a)
      rw [hχ₁ a h8 (not_lt.1 h10), one_smul, add_sub_cancel]

end BareCurves
