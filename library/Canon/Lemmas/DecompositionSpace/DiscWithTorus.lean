import Canon.Lemmas.DecompositionSpace.RecursiveShrink
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# A solid torus with a disc across its hole shrinks in null families

In a product `U × F` of finite-dimensional normed spaces consider the union of the shell
`{|‖u‖ - 1| ≤ a, ‖v‖ ≤ b}` with the disc `{‖u‖ ≤ 1, v = 0}`. For `U = ℝ²` this is a solid torus
with a disc spanning its hole, the kind of set met in the endgame of the disc embedding theorem.
An explicit map collapses the disc and takes the union to a star-shaped set, so the union
shrinks in null families.
-/

open Set Metric Function

namespace DecompositionSpace

/-- Tent profile: one up to radius `1`, falling to zero at radius `2`. -/
noncomputable def tentFactor (r : ℝ) : ℝ := max 0 (2 / max r 1 - 1)

theorem tentFactor_nonneg (r : ℝ) : 0 ≤ tentFactor r := le_max_left _ _

theorem tentFactor_le_one (r : ℝ) : tentFactor r ≤ 1 := by
  refine max_le zero_le_one ?_
  have h : 2 / max r 1 ≤ 2 := div_le_self (by norm_num) (le_max_right _ _)
  linarith

theorem tentFactor_of_le_one {r : ℝ} (h : r ≤ 1) : tentFactor r = 1 := by
  norm_num [tentFactor, max_eq_right h]

theorem mul_tentFactor_of_one_le {r : ℝ} (h : 1 ≤ r) :
    r * tentFactor r = max 0 (2 - r) := by
  rw [tentFactor, max_eq_left h, mul_max_of_nonneg _ _ (by linarith), mul_zero, mul_sub,
    mul_one, mul_div_cancel₀ _ (by linarith)]

@[fun_prop]
theorem continuous_tentFactor : Continuous tentFactor := by
  have h : ∀ r : ℝ, max r 1 ≠ 0 := fun r => by linarith [le_max_right r 1]
  unfold tentFactor
  fun_prop (disch := exact h)

/-- The radial profile of the collapse at height `t`. -/
noncomputable def collapseRadius (t r : ℝ) : ℝ := (1 - (1 - t) * tentFactor r) * r

theorem collapseRadius_of_le_one (t : ℝ) {r : ℝ} (h : r ≤ 1) : collapseRadius t r = t * r := by
  rw [collapseRadius, tentFactor_of_le_one h]; ring

theorem collapseRadius_of_one_le (t : ℝ) {r : ℝ} (h : 1 ≤ r) :
    collapseRadius t r = r - (1 - t) * max 0 (2 - r) := by
  rw [collapseRadius, ← mul_tentFactor_of_one_le h]; ring

@[fun_prop]
theorem continuous_collapseRadius (t : ℝ) : Continuous (collapseRadius t) := by
  unfold collapseRadius; fun_prop

/-- The profile is monotone, strictly wherever it does not collapse. -/
theorem collapseRadius_strictMono {t r r' : ℝ} (ht1 : t ≤ 1) (hrr : r < r')
    (h : 0 < t ∨ 1 ≤ r) : collapseRadius t r < collapseRadius t r' := by
  have upper : ∀ x y : ℝ, 1 ≤ x → x < y → collapseRadius t x < collapseRadius t y := by
    intro x y hx hxy
    rw [collapseRadius_of_one_le t hx, collapseRadius_of_one_le t (hx.trans hxy.le)]
    nlinarith [max_le_max (le_refl (0 : ℝ)) (show (2 : ℝ) - y ≤ 2 - x by linarith)]
  rcases le_or_gt 1 r with hr | hr
  · exact upper r r' hr hrr
  have ht : 0 < t := h.resolve_right (not_le.mpr hr)
  rw [collapseRadius_of_le_one t hr.le]
  rcases le_or_gt r' 1 with hr' | hr'
  · rw [collapseRadius_of_le_one t hr']; exact mul_lt_mul_of_pos_left hrr ht
  · have h1 := upper 1 r' le_rfl hr'
    rw [collapseRadius_of_le_one t le_rfl] at h1
    nlinarith [mul_lt_mul_of_pos_left hr ht]

theorem collapseRadius_mono {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Monotone (collapseRadius t) := by
  intro r r' hrr
  rcases hrr.eq_or_lt with rfl | hlt
  · rfl
  rcases ht0.eq_or_lt with rfl | ht
  · rcases le_or_gt 1 r with hr | hr
    · exact (collapseRadius_strictMono ht1 hlt (Or.inr hr)).le
    · rcases le_or_gt r' 1 with hr' | hr'
      · rw [collapseRadius_of_le_one 0 hr.le, collapseRadius_of_le_one 0 hr']; simp
      · have := (collapseRadius_strictMono ht1 hr' (Or.inr le_rfl)).le
        rw [collapseRadius_of_le_one 0 le_rfl] at this
        rw [collapseRadius_of_le_one 0 hr.le]; simpa using this
  · exact (collapseRadius_strictMono ht1 hlt (Or.inl ht)).le

theorem collapseRadius_le {t r : ℝ} (ht1 : t ≤ 1) (hr : 0 ≤ r) : collapseRadius t r ≤ r := by
  rw [collapseRadius]
  exact mul_le_of_le_one_left hr (sub_le_self _ (mul_nonneg (by linarith) (tentFactor_nonneg r)))

theorem collapseRadius_of_two_le (t : ℝ) {r : ℝ} (h : 2 ≤ r) : collapseRadius t r = r := by
  rw [collapseRadius_of_one_le t (by linarith), max_eq_left (by linarith)]; ring

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {F : Type*} [NormedAddCommGroup F]

/-- The map collapsing the disc `{‖u‖ ≤ 1, v = 0}`, the identity far away. -/
noncomputable def collapseDisc (p : U × F) : U × F :=
  ((1 - (1 - min ‖p.2‖ 1) * tentFactor ‖p.1‖) • p.1, p.2)

@[fun_prop]
theorem continuous_collapseDisc : Continuous (collapseDisc : U × F → U × F) := by
  unfold collapseDisc; fun_prop

theorem norm_collapseDisc_fst (p : U × F) :
    ‖(collapseDisc p).1‖ = collapseRadius (min ‖p.2‖ 1) ‖p.1‖ := by
  have h : 0 ≤ 1 - (1 - min ‖p.2‖ 1) * tentFactor ‖p.1‖ := by
    have := mul_le_mul (sub_le_self 1 (le_min (norm_nonneg p.2) zero_le_one))
      (tentFactor_le_one ‖p.1‖) (tentFactor_nonneg _) zero_le_one
    linarith
  simp [collapseDisc, collapseRadius, norm_smul, abs_of_nonneg h]

theorem collapseDisc_of_mem_disc {p : U × F} (hu : ‖p.1‖ ≤ 1) (hv : p.2 = 0) :
    collapseDisc p = 0 := by
  simp [collapseDisc, hv, tentFactor_of_le_one hu]

/-- The collapse identifies only points of the disc. -/
theorem eq_of_collapseDisc_eq {p p' : U × F} (h : collapseDisc p = collapseDisc p')
    (hne : collapseDisc p ≠ 0) : p = p' := by
  have hsnd : p.2 = p'.2 := (congrArg Prod.snd h :)
  have hfst : (collapseDisc p).1 = (collapseDisc p').1 := congrArg Prod.fst h
  set t := min ‖p.2‖ 1 with ht
  have ht0 : 0 ≤ t := le_min (norm_nonneg _) zero_le_one
  have ht1 : t ≤ 1 := min_le_right _ _
  have hnorm : collapseRadius t ‖p.1‖ = collapseRadius t ‖p'.1‖ := by
    have := congrArg norm hfst
    rwa [norm_collapseDisc_fst, norm_collapseDisc_fst, ← hsnd] at this
  have hpos : 0 < t ∨ (1 ≤ ‖p.1‖ ∧ 1 ≤ ‖p'.1‖) := by
    rcases ht0.eq_or_lt with he | he
    · have hv : p.2 = 0 :=
        norm_eq_zero.mp ((min_eq_iff.mp he.symm).resolve_right (by norm_num)).1
      refine Or.inr ⟨?_, ?_⟩ <;> by_contra hc <;> push Not at hc
      · exact hne (collapseDisc_of_mem_disc hc.le hv)
      · exact hne (h.trans (collapseDisc_of_mem_disc hc.le (hsnd ▸ hv)))
    · exact Or.inl he
  have hr : ‖p.1‖ = ‖p'.1‖ := by
    by_contra hc
    rcases lt_or_gt_of_ne hc with hlt | hlt
    · exact absurd hnorm (collapseRadius_strictMono ht1 hlt (hpos.imp id And.left)).ne
    · exact absurd hnorm.symm (collapseRadius_strictMono ht1 hlt (hpos.imp id And.right)).ne
  refine Prod.ext ?_ hsnd
  simp only [collapseDisc, ← hsnd, ← hr, ← ht] at hfst
  by_cases hc : 1 - (1 - t) * tentFactor ‖p.1‖ = 0
  · exfalso
    refine hne (Prod.ext ?_ ?_)
    · simp [collapseDisc, ← ht, hc]
    · have h1 : tentFactor ‖p.1‖ ≤ 1 := tentFactor_le_one _
      have : t = 0 := by nlinarith [tentFactor_nonneg ‖p.1‖]
      simpa [collapseDisc] using ((min_eq_iff.mp this).resolve_right (by norm_num)).1
  · exact smul_right_injective U hc hfst

/-- The solid shell about the unit sphere of `U`, with the disc across it. -/
def shellWithDisc (U F : Type*) [NormedAddCommGroup U] [NormedAddCommGroup F] (a b : ℝ) :
    Set (U × F) :=
  {p | (|‖p.1‖ - 1| ≤ a ∧ ‖p.2‖ ≤ b) ∨ (‖p.1‖ ≤ 1 ∧ p.2 = 0)}

theorem isCompact_shellWithDisc [FiniteDimensional ℝ U] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (a b : ℝ) : IsCompact (shellWithDisc U F a b) := by
  refine (isCompact_closedBall (0 : U × F) (max (1 + |a|) |b|)).of_isClosed_subset ?_ ?_
  · exact IsClosed.union
      (IsClosed.inter (isClosed_le (continuous_fst.norm.sub continuous_const).abs continuous_const)
        (isClosed_le continuous_snd.norm continuous_const))
      (IsClosed.inter (isClosed_le continuous_fst.norm continuous_const)
        (isClosed_eq continuous_snd continuous_const))
  · intro p hp
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact max_le_max (by linarith [(abs_le.mp h1).2, le_abs_self a]) (h2.trans (le_abs_self b))
    · exact max_le_max (h1.trans (by linarith [abs_nonneg a])) (by simp [h2])

/-- After the collapse the shell with its disc is star-shaped about the origin. -/
theorem starConvex_collapseDisc_image [NormedSpace ℝ F] {a b : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hb1 : b ≤ 1) : StarConvex ℝ (0 : U × F) (collapseDisc '' shellWithDisc U F a b) := by
  intro y hy s₀ s hs₀ hs hsum
  rw [smul_zero, zero_add]
  have hzero : (0 : U × F) ∈ collapseDisc '' shellWithDisc U F a b :=
    ⟨0, Or.inr ⟨by simp, rfl⟩, collapseDisc_of_mem_disc (by simp) rfl⟩
  rcases hs.eq_or_lt with rfl | hspos
  · simpa using hzero
  obtain ⟨p, hp | hp, rfl⟩ := hy
  swap
  · simpa [collapseDisc_of_mem_disc hp.1 hp.2] using hzero
  have hs1 : s ≤ 1 := by linarith
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨hlo, hhi⟩ := abs_le.mp hp1
  have hr0 : 0 < ‖p.1‖ := by linarith
  set t := ‖p.2‖ with htdef
  have ht1 : t ≤ 1 := hp2.trans hb1
  have ht0 : 0 ≤ t := norm_nonneg _
  have hst : s * t ≤ 1 := mul_le_one₀ hs1 ht0 ht1
  have hmono := collapseRadius_mono ht0 ht1
  obtain ⟨r', hr', hr'eq⟩ : ∃ r' ∈ Icc (1 - a) (1 + a),
      collapseRadius (s * t) r' = s * collapseRadius t ‖p.1‖ := by
    refine intermediate_value_Icc (by linarith)
      (continuous_collapseRadius (s * t)).continuousOn ⟨?_, ?_⟩
    · have := mul_le_mul_of_nonneg_left (hmono (show 1 - a ≤ ‖p.1‖ by linarith)) hs
      rw [collapseRadius_of_le_one _ (show 1 - a ≤ 1 by linarith)] at this ⊢
      rw [mul_assoc]
      exact this
    · have := mul_le_mul_of_nonneg_left (hmono (show ‖p.1‖ ≤ 1 + a by linarith)) hs
      rw [collapseRadius_of_one_le _ (show 1 ≤ 1 + a by linarith),
        max_eq_right (show 0 ≤ 2 - (1 + a) by linarith)] at this ⊢
      refine this.trans ?_
      nlinarith
  have hr'pos : 0 < r' := by linarith [hr'.1]
  refine ⟨((r' / ‖p.1‖) • p.1, s • p.2), Or.inl ⟨?_, ?_⟩, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hr0.ne', abs_le]
    exact ⟨by linarith [hr'.1], by linarith [hr'.2]⟩
  · rw [norm_smul, Real.norm_of_nonneg hs]
    exact (mul_le_of_le_one_left ht0 hs1).trans hp2
  · have hn1 : ‖(r' / ‖p.1‖) • p.1‖ = r' := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hr0.ne']
    refine Prod.ext ?_ rfl
    simp only [collapseDisc, Prod.smul_fst, smul_smul, hn1, norm_smul, Real.norm_of_nonneg hs,
      ← htdef, min_eq_left hst, min_eq_left ht1]
    congr 1
    have key : (1 - (1 - s * t) * tentFactor r') * r' =
        s * ((1 - (1 - t) * tentFactor ‖p.1‖) * ‖p.1‖) := hr'eq
    rw [← mul_div_assoc, key, ← mul_assoc, mul_div_cancel_right₀ _ hr0.ne']

/-- The collapse maps a large closed ball onto itself. -/
theorem exists_collapseDisc_eq {R : ℝ} (hR : 2 ≤ R) {y : U × F} (hy : ‖y‖ ≤ R) :
    ∃ p : U × F, ‖p‖ ≤ R ∧ collapseDisc p = y := by
  obtain ⟨hy1, hy2⟩ := (norm_prod_le_iff (x := y)).mp hy
  set t := min ‖y.2‖ 1 with htdef
  have ht1 : t ≤ 1 := min_le_right _ _
  rcases eq_or_ne y.1 0 with h0 | h0
  · exact ⟨y, hy, Prod.ext (by simp [collapseDisc, h0]) rfl⟩
  obtain ⟨r, hr, hreq⟩ : ∃ r ∈ Icc 0 (max ‖y.1‖ 2), collapseRadius t r = ‖y.1‖ := by
    refine intermediate_value_Icc (le_max_of_le_right zero_le_two)
      (continuous_collapseRadius t).continuousOn ⟨?_, ?_⟩
    · simp [collapseRadius_of_le_one]
    · rw [collapseRadius_of_two_le t (le_max_right _ _)]; exact le_max_left _ _
  have hy0 : 0 < ‖y.1‖ := norm_pos_iff.mpr h0
  have hn : ‖(r / ‖y.1‖) • y.1‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hr.1 hy0.le), div_mul_cancel₀ _ hy0.ne']
  refine ⟨((r / ‖y.1‖) • y.1, y.2), ?_, ?_⟩
  · exact norm_prod_le_iff.mpr ⟨by rw [hn]; exact hr.2.trans (max_le hy1 hR), hy2⟩
  · refine Prod.ext ?_ rfl
    simp only [collapseDisc, hn, smul_smul, ← htdef]
    have key : (1 - (1 - t) * tentFactor r) * r = ‖y.1‖ := hreq
    rw [← mul_div_assoc, key, div_self hy0.ne', one_smul]

/-- The inclusion of a closed ball, as a chart on the open ball. -/
theorem exists_ball_chart {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : ℝ}
    (hR : 0 < R) :
    ∃ e : OpenPartialHomeomorph (closedBall (0 : E) R) E,
      e.source = Subtype.val ⁻¹' ball (0 : E) R ∧ e.target = ball (0 : E) R ∧
        ∀ x, e x = x := by
  classical
  refine ⟨{
    toFun := Subtype.val
    invFun := fun x => if h : x ∈ closedBall (0 : E) R then ⟨x, h⟩ else ⟨0, by simp [hR.le]⟩
    source := Subtype.val ⁻¹' ball (0 : E) R
    target := ball (0 : E) R
    map_source' := fun x hx => hx
    map_target' := fun x hx => by simpa [(mem_ball_zero_iff.mp hx).le] using hx
    left_inv' := fun x _ => by simp [x.2]
    right_inv' := fun x hx => by simp [(mem_ball_zero_iff.mp hx).le]
    open_source := isOpen_ball.preimage continuous_subtype_val
    open_target := isOpen_ball
    continuousOn_toFun := continuous_subtype_val.continuousOn
    continuousOn_invFun := ?_ }, rfl, rfl, fun x => rfl⟩
  exact Topology.IsInducing.subtypeVal.continuousOn_iff.mpr
    (continuousOn_id.congr fun x hx => by simp [(mem_ball_zero_iff.mp hx).le])

/-- **A solid torus with a disc across its hole shrinks in null families.** -/
theorem shrinksInNullFamilies_shellWithDisc [FiniteDimensional ℝ U] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {a b : ℝ} (ha : 0 < a) (ha1 : a < 1) (hb1 : b ≤ 1) :
    ShrinksInNullFamilies (shellWithDisc U F a b) := by
  have hsub : shellWithDisc U F a b ⊆ ball (0 : U × F) 3 := by
    intro p hp
    rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff]
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨by linarith [(abs_le.mp h1).2], by linarith⟩
    · exact ⟨by linarith, by simp [h2]⟩
  obtain ⟨e, hes, het, he⟩ := exists_ball_chart (E := U × F) (R := 3) (by norm_num)
  have heimg : ∀ S : Set (U × F), S ⊆ ball (0 : U × F) 3 →
      e '' (Subtype.val ⁻¹' S) = S := by
    intro S hS
    ext x
    refine ⟨?_, fun hx => ⟨⟨x, ball_subset_closedBall (hS hx)⟩, hx, he _⟩⟩
    rintro ⟨z, hz, rfl⟩
    rwa [he]
  set K := shellWithDisc U F a b with hKdef
  set K' : Set (closedBall (0 : U × F) 3) := Subtype.val ⁻¹' K with hK'def
  have hKc : IsCompact K := isCompact_shellWithDisc a b
  have hK'c : IsCompact K' :=
    (hKc.isClosed.preimage continuous_subtype_val).isCompact
  have main : ShrinksInNullFamilies K' := by
    have hmaps : ∀ p : U × F, p ∈ closedBall (0 : U × F) 3 →
        collapseDisc p ∈ closedBall (0 : U × F) 3 := by
      intro p hp
      rw [mem_closedBall_zero_iff, norm_prod_le_iff] at hp ⊢
      exact ⟨by rw [norm_collapseDisc_fst];
                exact (collapseRadius_le (min_le_right _ _) (norm_nonneg _)).trans hp.1, hp.2⟩
    set q : closedBall (0 : U × F) 3 → closedBall (0 : U × F) 3 :=
      fun p => ⟨collapseDisc p.1, hmaps p.1 p.2⟩ with hq
    have hqs : Surjective q := fun y => by
      obtain ⟨p, hp, hpy⟩ := exists_collapseDisc_eq (by norm_num) (mem_closedBall_zero_iff.mp y.2)
      exact ⟨⟨p, mem_closedBall_zero_iff.mpr hp⟩, Subtype.ext hpy⟩
    set o : closedBall (0 : U × F) 3 := ⟨0, by simp⟩ with ho
    set D : Set (U × F) := closedBall (0 : U) 1 ×ˢ {(0 : F)} with hD
    have hpre : q ⁻¹' {o} = Subtype.val ⁻¹' D := by
      ext p
      simp only [mem_preimage, mem_singleton_iff, hq, ho, Subtype.ext_iff, hD, mem_prod,
        mem_closedBall_zero_iff]
      refine ⟨fun h => ?_, fun h => collapseDisc_of_mem_disc h.1 h.2⟩
      have hv : p.1.2 = 0 := congrArg Prod.snd h
      refine ⟨?_, hv⟩
      by_contra hc
      push Not at hc
      have := congrArg (fun x => ‖x.1‖) h
      simp only [Prod.fst_zero, norm_zero, norm_collapseDisc_fst, hv,
        min_eq_left zero_le_one] at this
      have h1 := collapseRadius_strictMono (t := 0) zero_le_one hc (Or.inr le_rfl)
      rw [collapseRadius_of_le_one 0 le_rfl, this] at h1
      simp at h1
    refine shrinksInNullFamilies_of_collapse (q := q) (a := o) (by fun_prop) hqs
      (fun x x' hxx hne => Subtype.ext (eq_of_collapseDisc_eq (congrArg Subtype.val hxx)
        fun h => hne (Subtype.ext h))) ?_ hK'c ?_ ?_
    · rw [hpre]
      have hDsub : D ⊆ ball (0 : U × F) 3 := fun p hp => hsub (Or.inr
        ⟨mem_closedBall_zero_iff.mp hp.1, hp.2⟩)
      refine shrinksInNullFamilies_of_chart_starConvex e (c := (0 : U × F)) ?_
        (((isClosed_closedBall.prod isClosed_singleton).preimage continuous_subtype_val).isCompact)
        ?_
      · rw [hes]; exact preimage_mono hDsub
      · rw [heimg D hDsub]
        exact ((convex_closedBall (0 : U) 1).prod (convex_singleton (0 : F))).starConvex
          ⟨mem_closedBall_self zero_le_one, rfl⟩
    · rw [hpre]
      exact preimage_mono fun p hp => Or.inr ⟨mem_closedBall_zero_iff.mp hp.1, hp.2⟩
    · have hqK : q '' K' = Subtype.val ⁻¹' (collapseDisc '' K) := by
        ext y
        refine ⟨?_, ?_⟩
        · rintro ⟨p, hp, rfl⟩; exact ⟨p.1, hp, rfl⟩
        · rintro ⟨p, hp, hpy⟩
          exact ⟨⟨p, ball_subset_closedBall (hsub hp)⟩, hp, Subtype.ext hpy⟩
      have hKsub : collapseDisc '' K ⊆ ball (0 : U × F) 3 := by
        rintro _ ⟨p, hp, rfl⟩
        have hp3 := hsub hp
        rw [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hp3 ⊢
        exact ⟨by rw [norm_collapseDisc_fst];
                  exact (collapseRadius_le (min_le_right _ _) (norm_nonneg _)).trans_lt hp3.1,
          hp3.2⟩
      rw [hqK]
      refine shrinksInNullFamilies_of_chart_starConvex e (c := (0 : U × F)) ?_
        (((hKc.image continuous_collapseDisc).isClosed.preimage
          continuous_subtype_val).isCompact) ?_
      · rw [hes]; exact preimage_mono hKsub
      · rw [heimg _ hKsub]; exact starConvex_collapseDisc_image ha ha1 hb1
  refine shrinksInNullFamilies_of_chart e.symm (by rwa [e.symm_source, het]) hKc ?_
  convert main using 1
  ext x
  refine ⟨?_, fun hx => ⟨x.1, hx, ?_⟩⟩
  · rintro ⟨p, hp, rfl⟩
    have := e.right_inv (show p ∈ e.target by rw [het]; exact hsub hp)
    rw [he] at this
    rw [hK'def, mem_preimage, this]; exact hp
  · have := e.left_inv (show x ∈ e.source by rw [hes]; exact hsub hx)
    rwa [he] at this

end DecompositionSpace
