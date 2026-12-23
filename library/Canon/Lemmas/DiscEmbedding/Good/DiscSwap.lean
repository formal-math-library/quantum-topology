import Canon.Lemmas.DiscEmbedding.Grope.StageSet
import Canon.Lemmas.DiscEmbedding.Plumbing.Thin

/-!
# Replacing a small disc inside a family of plumbed discs

A small round disc inside one of finitely many plumbed discs is replaced by a thickened immersed
disc which leaves its circle as the given disc does and otherwise misses the family.  The pairs
at the centre of the small disc go, and those of the new disc come.

## Main results

* `DiscEmbedding.PlumbedDiscs.exists_discSwap`: the swap.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

noncomputable section

namespace DiscEmbedding

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {ι : Type*}

/-- The change of coordinates at a double point commutes with real factors. -/
theorem sheetFlip_smul (b : Bool) (t : ℝ) (z : ℂ) : sheetFlip b (t • z) = t • sheetFlip b z := by
  cases b <;> simp [sheetFlip]

namespace PlumbedDiscs

/-- Each preimage of a double point belongs to one pair, on one side. -/
theorem injective_preimage (D : PlumbedDiscs J M ι) :
    Injective fun s : D.pairs × Bool => if s.2 then s.1.1.1 else s.1.1.2 := by
  rintro ⟨⟨z, hz⟩, b⟩ ⟨⟨z', hz'⟩, b'⟩ he
  obtain ⟨h1, h2, h3⟩ := D.separated z hz z' hz'
  have h3' := (D.separated z' hz' z hz).2.2
  have hr := D.radius_pos
  cases b <;> cases b' <;> simp only [Bool.false_eq_true, ↓reduceIte] at he
  · rcases eq_or_ne z z' with rfl | hne
    · rfl
    · have := h2 (congrArg Prod.fst he) hne
      simp only [congrArg Prod.snd he, sub_self, norm_zero] at this
      linarith
  · have := h3' (congrArg Prod.fst he.symm)
    simp only [congrArg Prod.snd he, sub_self, norm_zero] at this
    linarith
  · have := h3 (congrArg Prod.fst he)
    simp only [congrArg Prod.snd he, sub_self, norm_zero] at this
    linarith
  · rcases eq_or_ne z z' with rfl | hne
    · rfl
    · have := h1 (congrArg Prod.fst he) hne
      simp only [congrArg Prod.snd he, sub_self, norm_zero] at this
      linarith

/-- **The swap.**  In plumbed discs `D` let `p` be a point of the open disc `i` whose closed disc
of radius `r` contains no preimage of a double point other than, possibly, `p`.  A thickened
immersed disc `δ` which outside its disc of radius `a < 1` is `D` about the circle of radius `r`
at `p`, and otherwise misses the discs of `D`, takes the place of that small disc. -/
theorem exists_discSwap [T2Space M] [Finite ι]
    (D : PlumbedDiscs J M ι) (δ : PlumbedDiscs J M Unit) (i : ι) (p : ℂ) {r : ℝ} (hr : 0 < r)
    (hp : ‖p‖ + r < 1)
    {a : ℝ} (ha₀ : 0 < a) (ha : a < 1)
    (hgerm : ∃ ε > 0, ∀ y v : ℂ, a ≤ ‖y‖ → ‖y‖ < 1 + ε → ‖v‖ < ε →
      δ.toFun () (y, v) = D.toFun i (p + r • y, r • v))
    (hsep : ∀ z ∈ D.pairs, (z.1.1 = i → z.1.2 = p ∨ r < ‖z.1.2 - p‖) ∧
      (z.2.1 = i → z.2.2 = p ∨ r < ‖z.2.2 - p‖))
    (hmiss : ∀ x : ℂ, ‖x‖ < a → δ.toFun () (x, 0) ∉ D.support) :
    ∃ D' : PlumbedDiscs J M ι, D'.radius ≤ D.radius ∧
      (∀ j, j ≠ i → D'.toFun j = D.toFun j) ∧
      (∀ x v : ℂ, r ≤ ‖x - p‖ → D'.toFun i (x, v) = D.toFun i (x, v)) ∧
      (∀ x v : ℂ, ‖x - p‖ < r → D'.toFun i (x, v) = δ.toFun () (r⁻¹ • (x - p), r⁻¹ • v)) ∧
      (∀ z, z ∈ D'.pairs ↔ (z ∈ D.pairs ∧ z.1 ≠ (i, p) ∧ z.2 ≠ (i, p)) ∨
        ∃ w ∈ δ.pairs, z = ((i, p + r • w.1.2), (i, p + r • w.2.2))) ∧
      (∀ z ∈ D.pairs, z.1 ≠ (i, p) → z.2 ≠ (i, p) → D'.sign z = D.sign z) ∧
      (∀ w ∈ δ.pairs, D'.sign ((i, p + r • w.1.2), (i, p + r • w.2.2)) = δ.sign w) ∧
      D'.disc i = (fun x => D.toFun i (x, 0)) '' (closedBall 0 1 \ ball p r) ∪ δ.disc () := by
  classical
  obtain ⟨ε, hε, hg⟩ := hgerm
  -- the coordinates of the small disc
  set L : ℂ × ℂ → ℂ × ℂ := fun q => r⁻¹ • (q - (p, 0)) with hL
  have hL' : ∀ x v : ℂ, L (x, v) = (r⁻¹ • (x - p), r⁻¹ • v) := fun x v => by simp [hL]
  have hback : ∀ x : ℂ, p + r • r⁻¹ • (x - p) = x := fun x => by
    rw [smul_inv_smul₀ hr.ne', add_sub_cancel]
  have hnL : ∀ x : ℂ, ‖r⁻¹ • (x - p)‖ = ‖x - p‖ / r := fun x => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div]
  have hnr : ∀ a : ℂ, ‖r • a‖ = r * ‖a‖ := fun a => by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
  set G : ι → ℂ × ℂ → M := fun j q =>
    if j = i ∧ ‖q.1 - p‖ < r then δ.toFun () (L q) else D.toFun j q with hG
  have hGout : ∀ j, ∀ q : ℂ × ℂ, (j = i → r ≤ ‖q.1 - p‖) → G j q = D.toFun j q := fun j q h =>
    if_neg fun h' => (h h'.1).not_gt h'.2
  have hGin : ∀ q : ℂ × ℂ, ‖q.1 - p‖ < r → G i q = δ.toFun () (L q) := fun q h =>
    if_pos ⟨rfl, h⟩
  set ρ : ℝ := min D.radius (r * min δ.radius ε) with hρdef
  have hρ : 0 < ρ := lt_min D.radius_pos (mul_pos hr (lt_min δ.radius_pos hε))
  have hρD : ρ ≤ D.radius := min_le_left _ _
  have hscale : ∀ v : ℂ, ‖v‖ < ρ → ‖r⁻¹ • v‖ < δ.radius ∧ ‖r⁻¹ • v‖ < ε := fun v hv => by
    have : ‖r⁻¹ • v‖ < min δ.radius ε := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr]
      exact hv.trans_le (min_le_right _ _)
    exact lt_min_iff.1 this
  -- near a point the new family is one of the two
  have hcases : ∀ j, ∀ q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) ρ, G j =ᶠ[𝓝 q] D.toFun j ∨
      (j = i ∧ G j =ᶠ[𝓝 q] δ.toFun () ∘ L ∧ L q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) δ.radius) := by
    rintro j ⟨y, v⟩ ⟨-, hv⟩
    rw [mem_ball_zero_iff] at hv
    rcases eq_or_ne j i with rfl | hj
    swap
    · exact Or.inl (Eventually.of_forall fun q => hGout j q fun h => absurd h hj)
    rcases lt_or_ge ‖y - p‖ r with hy | hy
    · refine Or.inr ⟨rfl, ?_, ?_⟩
      · filter_upwards [((by fun_prop : Continuous fun q : ℂ × ℂ => ‖q.1 - p‖).tendsto
          (y, v)).eventually_lt_const hy] with q hq using hGin q hq
      · rw [hL', mem_prod, mem_ball_zero_iff, mem_ball_zero_iff, hnL]
        exact ⟨((div_lt_one hr).2 hy).trans one_lt_two, (hscale v hv).1⟩
    · left
      filter_upwards [((by fun_prop : Continuous fun q : ℂ × ℂ => ‖q.1 - p‖).tendsto
        (y, v)).eventually_const_lt (show r * a < ‖y - p‖ by nlinarith),
        ((continuous_snd.norm).tendsto (y, v)).eventually_lt_const hv] with q hq hq'
      obtain ⟨x, w⟩ := q
      dsimp only at hq hq'
      rcases lt_or_ge ‖x - p‖ r with hx | hx
      · rw [hGin _ hx, hL', hg _ _ ?_ ?_ (hscale w hq').2, hback, smul_inv_smul₀ hr.ne']
        · rw [hnL, le_div_iff₀ hr]; linarith
        · rw [hnL, div_lt_iff₀ hr]; nlinarith
      · exact hGout _ _ fun _ => hx
  have hdom : ∀ {q : ℂ × ℂ}, q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) ρ →
      q ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius := fun hq => ⟨hq.1, ball_subset_ball hρD hq.2⟩
  have hop : ∀ c : ℝ, IsOpen (ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) c) := fun c =>
    isOpen_ball.prod isOpen_ball
  have hLd : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ L :=
    (contDiff_id.sub contDiff_const |>.const_smul r⁻¹).contMDiff
  have hLb : ∀ q, Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ) L q) := fun q => by
    have hd : HasFDerivAt L (r⁻¹ • ContinuousLinearMap.id ℝ (ℂ × ℂ)) q :=
      ((hasFDerivAt_id q).sub_const (p, (0 : ℂ))).fun_const_smul r⁻¹
    rw [mfderiv_eq_fderiv, hd.fderiv]
    exact ⟨fun a b hab => smul_right_injective (ℂ × ℂ) (inv_ne_zero hr.ne') hab,
      fun a => ⟨r • a, inv_smul_smul₀ hr.ne' a⟩⟩
  -- the pairs
  set f : Unit × ℂ → ι × ℂ := fun a => (i, p + r • a.2) with hf
  have hfinj : Injective f := fun a b h => by
    simp only [hf, Prod.mk.injEq, add_right_inj, true_and] at h
    exact Prod.ext rfl (smul_right_injective ℂ hr.ne' h)
  have hfnorm : ∀ a : Unit × ℂ, ‖(f a).2 - p‖ = r * ‖a.2‖ := fun a => by
    simp [hf, abs_of_pos hr]
  set P₁ := D.pairs.filter fun z => z.1 ≠ (i, p) ∧ z.2 ≠ (i, p) with hP₁
  set P₂ := δ.pairs.image (Prod.map f f) with hP₂
  set sgn : (ι × ℂ) × (ι × ℂ) → Bool := fun z => if z ∈ P₁ then D.sign z else
    δ.sign (((), r⁻¹ • (z.1.2 - p)), ((), r⁻¹ • (z.2.2 - p))) with hsgn
  have hold : ∀ z ∈ P₁, (z.1.1 = i → r < ‖z.1.2 - p‖) ∧ (z.2.1 = i → r < ‖z.2.2 - p‖) := by
    intro z hz
    obtain ⟨hz, h1, h2⟩ := Finset.mem_filter.1 hz
    exact ⟨fun h => ((hsep z hz).1 h).resolve_left fun h' => h1 (Prod.ext h h'),
      fun h => ((hsep z hz).2 h).resolve_left fun h' => h2 (Prod.ext h h')⟩
  have hnew : ∀ w ∈ δ.pairs, ‖(f w.1).2 - p‖ < r ∧ ‖(f w.2).2 - p‖ < r := fun w hw => by
    rw [hfnorm, hfnorm]
    constructor <;> nlinarith [δ.norm_pairs w hw, δ.radius_pos]
  have hsgn₂ : ∀ w ∈ δ.pairs, sgn (Prod.map f f w) = δ.sign w := fun w hw => by
    have : Prod.map f f w ∉ P₁ := fun h => ((hold _ h).1 rfl).not_gt (hnew w hw).1
    simp only [hsgn, if_neg this]
    simp [hf, hr.ne']
  have hP : ∀ {z}, z ∈ P₁ ∪ P₂ ↔ (z ∈ P₁ ∨ ∃ w ∈ δ.pairs, Prod.map f f w = z) := by
    simp [hP₂]
  refine Exists.elim (Plumbing.exists_plumbedDiscs_of_core (J := J) G hρ (P₁ ∪ P₂) sgn ?hG ?hbij
    ?hint ?hnorm ?hdist ?hplumb ?hcore) fun D' ⟨hrad, hfun, hpairs, hsign⟩ => ?main
  case hG =>
    intro j q hq
    rcases hcases j q hq with h | ⟨-, h, hq'⟩
    · exact (((D.contMDiffOn j).contMDiffAt ((hop _).mem_nhds (hdom hq))).congr_of_eventuallyEq
        h).contMDiffWithinAt
    · exact ((((δ.contMDiffOn ()).contMDiffAt ((hop _).mem_nhds hq')).comp q
        hLd.contMDiffAt).congr_of_eventuallyEq h).contMDiffWithinAt
  case hbij =>
    intro j q hq
    rcases hcases j q hq with h | ⟨-, h, hq'⟩
    · rw [h.mfderiv_eq]
      exact D.bijective_mfderiv j q (hdom hq)
    · rw [h.mfderiv_eq, mfderiv_comp q
        (((δ.contMDiffOn ()).contMDiffAt ((hop _).mem_nhds hq')).mdifferentiableAt (by simp))
        (hLd.contMDiffAt.mdifferentiableAt (by simp))]
      exact (δ.bijective_mfderiv () _ hq').comp (hLb q)
  case hint =>
    intro j q hq
    rcases hcases j q hq with h | ⟨-, h, hq'⟩
    · rw [h.eq_of_nhds]
      exact D.mem_interior j q (hdom hq)
    · rw [h.eq_of_nhds]
      exact δ.mem_interior () _ hq'
  case hnorm =>
    intro z hz
    rcases hP.1 hz with hz | ⟨w, hw, rfl⟩
    · have := D.norm_pairs z (Finset.mem_filter.1 hz).1
      constructor <;> linarith [D.radius_pos]
    · constructor
      · calc ‖(f w.1).2‖ ≤ ‖p‖ + ‖(f w.1).2 - p‖ := norm_le_norm_add_norm_sub' _ _
          _ < 1 := by linarith [(hnew w hw).1]
      · calc ‖(f w.2).2‖ ≤ ‖p‖ + ‖(f w.2).2 - p‖ := norm_le_norm_add_norm_sub' _ _
          _ < 1 := by linarith [(hnew w hw).2]
  case hdist =>
    rintro ⟨⟨z, hz⟩, b⟩ ⟨⟨z', hz'⟩, b'⟩ he
    dsimp only at he
    have hfar : ∀ z ∈ P₁, ∀ b : Bool, (if b then z.1 else z.2).1 = i →
        r < ‖(if b then z.1 else z.2).2 - p‖ := fun z hz b h => by
      cases b
      exacts [(hold z hz).2 h, (hold z hz).1 h]
    have hclose : ∀ w ∈ δ.pairs, ∀ b : Bool,
        (if b then (Prod.map f f w).1 else (Prod.map f f w).2).1 = i ∧
          ‖(if b then (Prod.map f f w).1 else (Prod.map f f w).2).2 - p‖ < r := fun w hw b => by
      cases b
      exacts [⟨rfl, (hnew w hw).2⟩, ⟨rfl, (hnew w hw).1⟩]
    rcases hP.1 hz with h | ⟨w, hw, rfl⟩ <;> rcases hP.1 hz' with h' | ⟨w', hw', rfl⟩
    · have := D.injective_preimage (a₁ := (⟨z, (Finset.mem_filter.1 h).1⟩, b))
        (a₂ := (⟨z', (Finset.mem_filter.1 h').1⟩, b')) he
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at this ⊢
      exact this
    · obtain ⟨h1, h2⟩ := hclose w' hw' b'
      rw [← he] at h1 h2
      exact absurd h2 (hfar z h b h1).not_gt
    · obtain ⟨h1, h2⟩ := hclose w hw b
      rw [he] at h1 h2
      exact absurd h2 (hfar z' h' b' h1).not_gt
    · have hff : ∀ (w : (Unit × ℂ) × (Unit × ℂ)) (b : Bool),
          (if b then (Prod.map f f w).1 else (Prod.map f f w).2) = f (if b then w.1 else w.2) :=
        fun w b => by cases b <;> rfl
      rw [hff, hff] at he
      have := δ.injective_preimage (a₁ := (⟨w, hw⟩, b)) (a₂ := (⟨w', hw'⟩, b')) (hfinj he)
      simp only [Prod.mk.injEq, Subtype.mk.injEq] at this ⊢
      exact ⟨congrArg _ this.1, this.2⟩
  case hplumb =>
    intro z hz
    have hsm : ∀ c : ℝ, 0 < c → ∀ᶠ q : ℂ × ℂ in 𝓝 0, ‖q.1‖ < c ∧ ‖q.2‖ < c := fun c hc => by
      filter_upwards [ball_mem_nhds (0 : ℂ × ℂ) hc] with q hq
      rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hq
      exact hq
    rcases hP.1 hz with hz | ⟨w, hw, rfl⟩
    · have hzD := (Finset.mem_filter.1 hz).1
      have hs : sgn z = D.sign z := by simp [hsgn, hz]
      obtain ⟨h1, h2⟩ := hold z hz
      have e1 : ∀ᶠ q : ℂ × ℂ in 𝓝 0, z.1.1 = i → r ≤ ‖z.1.2 + q.1 - p‖ := by
        by_cases h : z.1.1 = i
        · filter_upwards [((by fun_prop : Continuous fun q : ℂ × ℂ => ‖z.1.2 + q.1 - p‖).tendsto'
            0 ‖z.1.2 - p‖ (by simp)).eventually_const_lt (h1 h)] with q hq using fun _ => hq.le
        · exact Eventually.of_forall fun q h' => absurd h' h
      have e2 : ∀ᶠ q : ℂ × ℂ in 𝓝 0,
          z.2.1 = i → r ≤ ‖z.2.2 + sheetFlip (sgn z) q.2 - p‖ := by
        by_cases h : z.2.1 = i
        · have hc : Continuous fun q : ℂ × ℂ => ‖z.2.2 + sheetFlip (sgn z) q.2 - p‖ :=
            ((continuous_const.add ((Plumbing.continuous_flip (sgn z)).comp
              continuous_snd)).sub continuous_const).norm
          filter_upwards [(hc.tendsto' 0 ‖z.2.2 - p‖ (by simp [sheetFlip_zero])).eventually_const_lt
            (h2 h)] with q hq using fun _ => hq.le
        · exact Eventually.of_forall fun q h' => absurd h' h
      filter_upwards [e1, e2, hsm _ D.radius_pos] with q hq1 hq2 hq3
      rw [hGout _ _ hq1, hGout _ _ hq2, hs]
      exact D.plumbed z hzD _ _ hq3.1 hq3.2
    · obtain ⟨hw1, hw2⟩ := hnew w hw
      have hm := lt_min (mul_pos hr δ.radius_pos) (lt_min (sub_pos.2 hw1) (sub_pos.2 hw2))
      filter_upwards [hsm _ hm] with q ⟨hq1, hq2⟩
      simp only [lt_min_iff] at hq1 hq2
      have hin : ∀ (u : Unit × ℂ) (a : ℂ), ‖a‖ < r - ‖(f u).2 - p‖ → ‖(f u).2 + a - p‖ < r :=
        fun u a ha => by
          rw [add_sub_right_comm]
          exact (norm_add_le _ _).trans_lt (by linarith)
      have hsub : ∀ (u : Unit × ℂ) (a : ℂ), r⁻¹ • ((f u).2 + a - p) = u.2 + r⁻¹ • a := fun u a => by
        simp [hf, smul_add, add_assoc, hr.ne']
      have hsc : ∀ a : ℂ, ‖a‖ < r * δ.radius → ‖r⁻¹ • a‖ < δ.radius := fun a ha => by
        rwa [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_lt_iff₀ hr]
      rw [hsgn₂ w hw]
      show G i ((f w.1).2 + q.1, q.2) =
        G i ((f w.2).2 + sheetFlip (δ.sign w) q.2, sheetFlip (δ.sign w) q.1)
      rw [hGin _ (hin _ _ hq1.2.1), hGin _ (hin _ _ (by rw [norm_sheetFlip]; exact hq2.2.2)),
        hL', hL', hsub, hsub, ← sheetFlip_smul, ← sheetFlip_smul]
      exact δ.plumbed w hw _ _ (hsc _ hq1.1) (hsc _ hq2.1)
  case hcore =>
    intro i' j x hx y hy he
    have hx' : ∀ x : ℂ, ‖x - p‖ < r → r⁻¹ • (x - p) ∈ closedBall (0 : ℂ) 1 := fun x h => by
      rw [mem_closedBall_zero_iff, hnL]
      exact ((div_lt_one hr).2 h).le
    have hmix : ∀ b c : ℂ, ‖b - p‖ < r → c ∈ closedBall (0 : ℂ) 1 → ∀ k,
        ¬(k = i ∧ ‖c - p‖ < r) → δ.toFun () (r⁻¹ • (b - p), 0) ≠ D.toFun k (c, 0) := by
      intro b c hb hc k hkc hk
      rcases lt_or_ge ‖r⁻¹ • (b - p)‖ a with h | h
      · exact hmiss _ h (mem_iUnion.2 ⟨k, ⟨c, hc, hk.symm⟩⟩)
      rw [hg _ _ h (by rw [hnL]; linarith [(div_lt_one hr).2 hb]) (by simpa using hε), hback,
        smul_zero] at hk
      have hne : b ≠ p := fun h' => by simp [h', ha₀.not_ge] at h
      have hb1 : b ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2
        ((norm_le_norm_add_norm_sub' b p).trans (by linarith))
      rcases eq_cases hb1 hc (by simpa using D.radius_pos) (by simpa using D.radius_pos) hk with
        ⟨rfl, rfl, -⟩ | ⟨z, hz, hcz⟩
      · exact hkc ⟨rfl, hb⟩
      · simp only [sheetFlip_zero, add_zero] at hcz
        rcases hcz with ⟨e1, -, e3, -⟩ | ⟨e1, -, -, e4⟩
        · exact ((hsep z hz).1 e1).elim (fun e => hne (e3.trans e))
            fun e => (e3 ▸ e).not_gt hb
        · exact ((hsep z hz).2 e1).elim (fun e => hne (e4.trans e))
            fun e => (e4 ▸ e).not_gt hb
    have hd : ∀ a : ℂ, ‖a - p‖ < r → G i (a, 0) = δ.toFun () (r⁻¹ • (a - p), 0) := fun a ha => by
      rw [hGin _ ha, hL', smul_zero]
    by_cases h1 : i' = i ∧ ‖x - p‖ < r <;> by_cases h2 : j = i ∧ ‖y - p‖ < r
    · obtain ⟨rfl, h1⟩ := h1
      obtain ⟨rfl, h2⟩ := h2
      rw [hd x h1, hd y h2] at he
      rcases eq_cases (hx' x h1) (hx' y h2) (by simpa using δ.radius_pos)
        (by simpa using δ.radius_pos) he with ⟨-, h, -⟩ | ⟨w, hw, hc⟩
      · exact Or.inl ⟨rfl, by rw [← hback x, ← hback y, h]⟩
      · refine Or.inr ⟨Prod.map f f w, hP.2 (Or.inr ⟨w, hw, rfl⟩), ?_⟩
        simp only [sheetFlip_zero, add_zero] at hc
        rcases hc with ⟨-, -, hxw, hyw⟩ | ⟨-, -, hyw, hxw⟩
        · exact Or.inl ⟨by simp [hf, ← hxw, hr.ne'], by simp [hf, ← hyw, hr.ne']⟩
        · exact Or.inr ⟨by simp [hf, ← hyw, hr.ne'], by simp [hf, ← hxw, hr.ne']⟩
    · obtain ⟨rfl, h1⟩ := h1
      rw [hd x h1, hGout j _ fun h => not_lt.1 fun h' => h2 ⟨h, h'⟩] at he
      exact absurd he (hmix x y h1 hy j h2)
    · obtain ⟨rfl, h2⟩ := h2
      rw [hd y h2, hGout i' _ fun h => not_lt.1 fun h' => h1 ⟨h, h'⟩] at he
      exact absurd he.symm (hmix y x h2 hx i' h1)
    · rw [hGout i' _ fun h => not_lt.1 fun h' => h1 ⟨h, h'⟩,
        hGout j _ fun h => not_lt.1 fun h' => h2 ⟨h, h'⟩] at he
      rcases eq_cases hx hy (by simpa using D.radius_pos) (by simpa using D.radius_pos) he with
        ⟨h, h', -⟩ | ⟨z, hz, hc⟩
      · exact Or.inl ⟨h, h'⟩
      · simp only [sheetFlip_zero, add_zero] at hc
        have hne : ∀ {k : ι} {c : ℂ}, ¬(k = i ∧ ‖c - p‖ < r) → (k, c) ≠ (i, p) := fun h h' => by
          obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h'
          exact h ⟨rfl, by simpa using hr⟩
        rcases hc with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
        · have e1 : z.1 = (i', x) := Prod.ext a1 a3.symm
          have e2 : z.2 = (j, y) := Prod.ext a2 a4.symm
          exact Or.inr ⟨z, hP.2 (Or.inl (Finset.mem_filter.2
            ⟨hz, e1 ▸ hne h1, e2 ▸ hne h2⟩)), Or.inl ⟨e1, e2⟩⟩
        · have e1 : z.1 = (j, y) := Prod.ext a2 a3.symm
          have e2 : z.2 = (i', x) := Prod.ext a1 a4.symm
          exact Or.inr ⟨z, hP.2 (Or.inl (Finset.mem_filter.2
            ⟨hz, e1 ▸ hne h2, e2 ▸ hne h1⟩)), Or.inr ⟨e1, e2⟩⟩
  case main =>
  refine ⟨D', hrad.trans hρD, fun j hj => ?_, fun x v h => ?_, fun x v h => ?_, fun z => ?_,
    fun z hz h1 h2 => ?_, fun w hw => ?_, ?_⟩
  · rw [hfun]
    exact funext fun q => hGout j q fun h => absurd h hj
  · rw [hfun, hGout i _ fun _ => h]
  · rw [hfun, hGin (x, v) h, hL']
  · rw [hpairs, hP]
    simp [hP₁, hf, eq_comm]
  · rw [hsign]
    simp [hsgn, hP₁, hz, h1, h2]
  · rw [hsign]
    exact hsgn₂ w hw
  · rw [disc, hfun]
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨x, hx, rfl⟩
      rcases lt_or_ge ‖x - p‖ r with h | h
      · refine Or.inr ⟨r⁻¹ • (x - p), ?_, ?_⟩
        · rw [mem_closedBall_zero_iff, hnL]
          exact ((div_lt_one hr).2 h).le
        · simp only [hGin (x, (0 : ℂ)) h, hL', smul_zero]
      · exact Or.inl ⟨x, ⟨hx, by simpa [dist_eq_norm] using h⟩, (hGout i (x, 0) fun _ => h).symm⟩
    · rintro _ ⟨x, ⟨hx, hx'⟩, rfl⟩
      rw [mem_ball, dist_eq_norm, not_lt] at hx'
      exact ⟨x, hx, hGout i (x, 0) fun _ => hx'⟩
    · rintro _ ⟨b, hb, rfl⟩
      rw [mem_closedBall_zero_iff] at hb
      refine ⟨p + r • b, mem_closedBall_zero_iff.2 ((norm_add_le _ _).trans ?_), ?_⟩
      · rw [hnr]
        nlinarith
      have hna : ‖p + r • b - p‖ = r * ‖b‖ := by rw [add_sub_cancel_left, hnr]
      show G i (p + r • b, 0) = δ.toFun () (b, 0)
      rcases hb.lt_or_eq with h | h
      · rw [hGin (p + r • b, (0 : ℂ)) (hna.trans_lt (mul_lt_of_lt_one_right hr h)), hL',
          add_sub_cancel_left, inv_smul_smul₀ hr.ne', smul_zero]
      · rw [hGout i (p + r • b, 0) fun _ => by rw [hna, h, mul_one],
          hg b 0 (by rw [h]; exact ha.le) (by rw [h]; linarith) (by simpa using hε), smul_zero]

end PlumbedDiscs

end DiscEmbedding
