/-
Isotopies of a labelled complex along a triangle.
-/
import Canon.Lemmas.DefectTQFT.Bord.Retriangulation
import Canon.Lemmas.Jordan.PlaneMotion

/-!
# Sliding along a triangle

A motion of a triangle of a labelled complex that keeps one edge pointwise, and rests near the two
others, is the restriction of an isotopy of the whole complex that keeps every open simplex and is
supported near the support of the motion.

Route: the star of the edge is a family of copies of the triangle, one for each point of the link;
each of them is moved for a time that depends on this point.

## Main results

* `DefectTQFT.StratifiedComplex.exists_isotopy_page`: the isotopy.
-/

open Set DecompositionSpace Filter Topology
open scoped unitInterval

noncomputable section

universe u

namespace DefectTQFT.StratifiedComplex

variable {n c : ℕ} {L : Fin (n + 1) → Type u} {P : StratifiedComplex L c} {a b : ℕ}

/-- Finitely many barycentric coordinates have at most the sum one. -/
theorem sum_le_one (x : P.Space) (s : Finset ℕ) : ∑ k ∈ s, x.1 k ≤ 1 := by
  rw [← x.2.2.2.2]
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_right (s₁ := P.vertexFinset))
    fun k _ _ => x.2.1 k).trans_eq ?_
  exact (Finset.sum_subset Finset.subset_union_left fun k _ hk => x.2.2.1 k hk).symm

/-- The place of a point near the edge from `a` to `b`: its weight at `b` and its weight off the
edge. -/
def pageCoord (a b : ℕ) (x : ℕ → ℝ) : ℂ := ⟨x b, 1 - x a - x b⟩

/-- The point near the edge from `a` to `b` in the same direction from the edge as `x`, at the place
`z`. -/
def pageMove (a b : ℕ) (x : ℕ → ℝ) (z : ℂ) (k : ℕ) : ℝ :=
  if k = a then 1 - z.re - z.im else if k = b then z.re else z.im / (1 - x a - x b) * x k

/-- The places off the edge, at which all weights are positive. -/
def page : Set ℂ := {z | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1}

theorem pageMove_left (x : ℕ → ℝ) (z : ℂ) : pageMove a b x z a = 1 - z.re - z.im := if_pos rfl

theorem pageMove_right (hab : a ≠ b) (x : ℕ → ℝ) (z : ℂ) : pageMove a b x z b = z.re :=
  (if_neg hab.symm).trans (if_pos rfl)

theorem pageMove_of_ne {k : ℕ} (ha : k ≠ a) (hb : k ≠ b) (x : ℕ → ℝ) (z : ℂ) :
    pageMove a b x z k = z.im / (1 - x a - x b) * x k :=
  (if_neg ha).trans (if_neg hb)

theorem pageCoord_pageMove (hab : a ≠ b) (x : ℕ → ℝ) (z : ℂ) :
    pageCoord a b (pageMove a b x z) = z := by
  refine Complex.ext (pageMove_right hab x z) ?_
  simp only [pageCoord, pageMove_left, pageMove_right hab]
  ring

theorem apply_le_of_ne (hab : a ≠ b) {k : ℕ} (ha : k ≠ a) (hb : k ≠ b) (x : P.Space) :
    x.1 k ≤ 1 - x.1 a - x.1 b := by
  have := sum_le_one x {k, a, b}
  rw [Finset.sum_insert (by simp [ha, hb]), Finset.sum_pair hab] at this
  linarith

theorem pageMove_pageCoord (hab : a ≠ b) (x : P.Space) :
    pageMove a b x.1 (pageCoord a b x.1) = x.1 := by
  funext k
  by_cases ha : k = a
  · rw [ha, pageMove_left]
    simp [pageCoord]
  by_cases hb : k = b
  · rw [hb, pageMove_right hab]
    rfl
  rw [pageMove_of_ne ha hb]
  change (1 - x.1 a - x.1 b) / (1 - x.1 a - x.1 b) * x.1 k = x.1 k
  by_cases h : 1 - x.1 a - x.1 b = 0
  · rw [h, zero_div, zero_mul]
    exact (x.2.1 k).antisymm ((apply_le_of_ne hab ha hb x).trans_eq h)
  · rw [div_self h, one_mul]

theorem pageMove_mem (hab : a ≠ b) (x : P.Space) {z : ℂ} (hx : pageCoord a b x.1 ∈ page)
    (hz : z ∈ page) : pageMove a b x.1 z ∈ P.points ∧
      P.support (pageMove a b x.1 z) = P.support x.1 := by
  obtain ⟨hb, hr, ha⟩ := hx
  change 0 < x.1 b at hb
  change 0 < 1 - x.1 a - x.1 b at hr
  change x.1 b + (1 - x.1 a - x.1 b) < 1 at ha
  have hpos (k) : 0 ≤ pageMove a b x.1 z k ∧ (pageMove a b x.1 z k = 0 ↔ x.1 k = 0) := by
    by_cases hka : k = a
    · rw [hka, pageMove_left]
      exact ⟨by linarith [hz.2.2], ⟨fun h => by linarith [hz.2.2], fun h => by linarith⟩⟩
    by_cases hkb : k = b
    · rw [hkb, pageMove_right hab]
      exact ⟨hz.1.le, ⟨fun h => (hz.1.ne' h).elim, fun h => (hb.ne' h).elim⟩⟩
    rw [pageMove_of_ne hka hkb]
    have h := div_pos hz.2.1 hr
    exact ⟨mul_nonneg h.le (x.2.1 k), mul_eq_zero_iff_left h.ne'⟩
  have has : a ∈ P.support x.1 := (ne_zero_iff_mem_support x a).1 (by linarith)
  have hbs : b ∈ (P.support x.1).erase a :=
    Finset.mem_erase.2 ⟨hab.symm, (ne_zero_iff_mem_support x b).1 hb.ne'⟩
  refine ⟨mem_points_of_mem_faces x.2.2.2.1 (fun k => (hpos k).1) (fun k hk =>
    (hpos k).2.2 (eq_zero_of_support_subset x subset_rfl hk)) ?_,
    Finset.filter_congr fun k _ => not_congr (hpos k).2⟩
  have h1 := sum_eq_one P x (s := P.support x.1) (Finset.filter_subset _ _) subset_rfl
  rw [← Finset.add_sum_erase _ _ has, ← Finset.add_sum_erase _ _ hbs] at h1 ⊢
  rw [pageMove_left, pageMove_right hab, Finset.sum_congr rfl fun k hk => pageMove_of_ne
    (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk) x.1 z,
    ← Finset.mul_sum, eq_sub_of_add_eq' (eq_sub_of_add_eq' h1), div_mul_cancel₀ _ hr.ne']
  ring

theorem pageMove_pageMove (hab : a ≠ b) (x : ℕ → ℝ) {z : ℂ} (hz : z.im ≠ 0) (w : ℂ) :
    pageMove a b (pageMove a b x z) w = pageMove a b x w := by
  funext k
  by_cases ha : k = a
  · rw [ha, pageMove_left, pageMove_left]
  by_cases hb : k = b
  · rw [hb, pageMove_right hab, pageMove_right hab]
  have h : 1 - pageMove a b x z a - pageMove a b x z b = z.im :=
    congrArg Complex.im (pageCoord_pageMove hab x z)
  rw [pageMove_of_ne ha hb, pageMove_of_ne ha hb, pageMove_of_ne ha hb, h, ← mul_assoc,
    div_mul_div_cancel₀ hz]

/-- A function of a time and a place, with a time that need not be continuous, is continuous at the
places where the time does not matter. -/
theorem tendsto_apply_of_forall {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] [CompactSpace Y] {f : Y → Z → W}
    (hf : Continuous fun p : Y × Z => f p.1 p.2) {q : X → Z} {x : X} (hq : ContinuousAt q x) {w : W}
    (h : ∀ t, f t (q x) = w) (u : X → Y) : Tendsto (fun x => f (u x) (q x)) (𝓝 x) (𝓝 w) := by
  intro N hN
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := q x) (K := (univ : Set Y))
    (P := fun z t => f t z ∈ N) fun t _ =>
      (hf.comp continuous_swap).continuousAt.eventually (by simpa [h t] using hN)
  exact (hq.eventually this).mono fun y hy => hy (u y) trivial

/-- **Sliding along a triangle.** A motion of the triangle with the vertices `a`, `b` and `v` of a
labelled complex, that keeps the edge from `a` to `b` pointwise and rests near the other edges, is
the restriction of an isotopy of the complex that keeps every open simplex, is supported near the
support of the motion, and rests off the open star of `v`. -/
theorem exists_isotopy_page {v : ℕ} (hab : a ≠ b) (ha : v ≠ a) (hb : v ≠ b) {V : Set ℂ}
    (hV : ∀ z ∈ V, 0 < z.re ∧ z.re + z.im < 1) {τ : I → ℂ → ℂ} (hτ : Jordan.IsPlaneMotion V τ)
    (hτ0 : ∀ t z, z.im ≤ 0 → τ t z = z) {U : Set P.Space} (hU : IsOpen U)
    (hVU : ∀ x : P.Space, P.support x.1 ⊆ {a, b, v} → (⟨x.1 b, x.1 v⟩ : ℂ) ∈ V → x ∈ U) :
    ∃ T : SupportedIsotopy P.Space U, (∀ t x, P.support (T.slice t x).1 = P.support x.1) ∧
      (∀ t x, P.support x.1 ⊆ {a, b, v} →
        (⟨(T.slice t x).1 b, (T.slice t x).1 v⟩ : ℂ) = τ t ⟨x.1 b, x.1 v⟩) ∧
      ∀ t x, x.1 v = 0 → T.slice t x = x := by
  obtain ⟨S, hSV, hS, hSτ⟩ := hτ.exists_support
  have hcoord (k) : Continuous fun x : P.Space => x.1 k :=
    (continuous_apply k).comp continuous_subtype_val
  let q (x : P.Space) : ℂ := pageCoord a b x.1
  have hq : Continuous q := by
    have : q = fun x => (x.1 b : ℂ) + ((1 - x.1 a - x.1 b : ℝ) : ℂ) * Complex.I :=
      funext fun x => by apply Complex.ext <;> simp [q, pageCoord]
    rw [this]
    exact (Complex.continuous_ofReal.comp (hcoord b)).add ((Complex.continuous_ofReal.comp
      ((continuous_const.sub (hcoord a)).sub (hcoord b))).mul continuous_const)
  have hqr (x : P.Space) : (q x).im = 1 - x.1 a - x.1 b := rfl
  -- the weight off the triangle
  let g (x : P.Space) : ℝ := 1 - x.1 a - x.1 b - x.1 v
  have hg0 (x : P.Space) : 0 ≤ g x := sub_nonneg.2 (apply_le_of_ne hab ha hb x)
  have hg {x : P.Space} : g x = 0 ↔ P.support x.1 ⊆ {a, b, v} := by
    refine ⟨fun h k hk => ?_, fun h => ?_⟩
    · by_contra hk'
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk'
      have h1 := sum_le_one x {k, v, a, b}
      rw [Finset.sum_insert (by simp [hk']), Finset.sum_insert (by simp [ha, hb]),
        Finset.sum_pair hab] at h1
      have h2 := (x.2.1 k).lt_of_ne' ((ne_zero_iff_mem_support x k).2 hk)
      change 1 - x.1 a - x.1 b - x.1 v = 0 at h
      linarith
    · have h1 := (Finset.sum_subset h fun k _ hk => eq_zero_of_support_subset x subset_rfl hk
        ).symm.trans (sum_eq_one P x (s := P.support x.1) (Finset.filter_subset _ _) subset_rfl)
      rw [Finset.sum_insert (by simp [hab, ha.symm]), Finset.sum_pair hb.symm] at h1
      change 1 - x.1 a - x.1 b - x.1 v = 0
      linarith
  have hqv {x : P.Space} (hx : P.support x.1 ⊆ {a, b, v}) :
      q x = ⟨x.1 b, x.1 v⟩ :=
    Complex.ext rfl (sub_eq_zero.1 (hg.2 hx))
  obtain ⟨η, hη, hη1, hηU⟩ : ∃ η > 0, η ≤ 1 ∧ ∀ x, x ∉ U → q x ∈ S → η ≤ g x := by
    have hK : IsCompact (Uᶜ ∩ q ⁻¹' S) :=
      (hU.isClosed_compl.inter (hS.isClosed.preimage hq)).isCompact
    obtain ⟨η, hη, h⟩ := hK.exists_forall_le' (f := g) (a := 0)
      (((continuous_const.sub (hcoord a)).sub (hcoord b)).sub (hcoord v)).continuousOn fun x hx =>
        (hg0 x).lt_of_ne' fun h => hx.1 (hVU x (hg.1 h) (hqv (hg.1 h) ▸ hSV hx.2))
    exact ⟨min η 1, lt_min hη one_pos, min_le_right _ _, fun x hx hxS =>
      (min_le_left _ _).trans (h x ⟨hx, hxS⟩)⟩
  -- the motion rests off the open triangle
  have hoff : ∀ t, ∀ z ∉ page, τ t z = z := fun t z hz => by
    rcases le_or_gt z.im 0 with h | h
    · exact hτ0 t z h
    · exact hτ.apply_of_notMem t fun h' => hz ⟨(hV z h').1, h, (hV z h').2⟩
  -- the points are moved for a time that depends on their direction from the edge
  let u (t : I) (x : ℕ → ℝ) : I :=
    t * projIcc 0 1 zero_le_one (1 - (1 - x v / (1 - x a - x b)) / η)
  let M (f : I → ℂ → ℂ) (t : I) (x : ℕ → ℝ) : ℕ → ℝ := pageMove a b x (f (u t x) (pageCoord a b x))
  let Good (f : I → ℂ → ℂ) : Prop := (∀ t, ∀ z ∉ page, f t z = z) ∧ ∀ t, (f t).Injective
  have hmaps {f} (hf : Good f) (t) {z} (hz : z ∈ page) : f t z ∈ page := by
    by_contra h
    exact h ((hf.2 t (hf.1 t _ h)).symm ▸ hz)
  have hrest {f} (hf : Good f) (t) {x : P.Space} (hx : q x ∉ page) : M f t x.1 = x.1 := by
    simp only [M]
    rw [hf.1 _ _ hx, pageMove_pageCoord hab]
  have hmem {f} (hf : Good f) (t) (x : P.Space) :
      M f t x.1 ∈ P.points ∧ P.support (M f t x.1) = P.support x.1 := by
    by_cases hx : q x ∈ page
    · exact pageMove_mem hab x hx (hmaps hf _ hx)
    · exact (hrest hf t hx).symm ▸ ⟨x.2, rfl⟩
  have hinv {f f'} (hf : Good f) (hf' : Good f') (h : ∀ t z, f' t (f t z) = z) (t) (x : P.Space) :
      M f' t (M f t x.1) = x.1 := by
    by_cases hx : q x ∈ page
    swap
    · rw [hrest hf t hx, hrest hf' t hx]
    have hz := hmaps hf (u t x.1) hx
    have hr : 1 - x.1 a - x.1 b ≠ 0 := hx.2.1.ne'
    have hz' : 1 - M f t x.1 a - M f t x.1 b = (f (u t x.1) (q x)).im :=
      congrArg Complex.im (pageCoord_pageMove hab x.1 _)
    have hu : u t (M f t x.1) = u t x.1 := by
      simp only [u, hz']
      rw [show M f t x.1 v = _ from pageMove_of_ne ha hb x.1 _, mul_div_right_comm,
        div_div_cancel_left' hz.2.1.ne', inv_mul_eq_div]
    have : M f' t (M f t x.1) = pageMove a b (M f t x.1) (f' (u t (M f t x.1))
      (pageCoord a b (M f t x.1))) := rfl
    rw [this, hu, pageCoord_pageMove hab, h, pageMove_pageMove hab _ hz.2.1.ne',
      pageMove_pageCoord hab]
  have hτg : Good τ := ⟨hoff, fun t => (hτ.bijective t).1⟩
  let κ (t : I) (z : ℂ) : ℂ := (Equiv.ofBijective (τ t) (hτ.bijective t)).symm z
  have hκτ (t z) : κ t (τ t z) = z := (Equiv.ofBijective (τ t) (hτ.bijective t)).symm_apply_apply z
  have hτκ (t z) : τ t (κ t z) = z := (Equiv.ofBijective (τ t) (hτ.bijective t)).apply_symm_apply z
  have hκg : Good κ := ⟨fun t z hz => (hτ.bijective t).1 ((hτκ t z).trans (hoff t z hz).symm),
    fun t => (Equiv.ofBijective (τ t) (hτ.bijective t)).symm.injective⟩
  let T (t : I) (x : P.Space) : P.Space := ⟨M τ t x.1, (hmem hτg t x).1⟩
  have hT : Continuous fun p : I × P.Space => T p.1 p.2 := by
    have hr : Continuous fun p : I × P.Space => 1 - p.2.1 a - p.2.1 b :=
      ((continuous_const.sub (hcoord a)).sub (hcoord b)).comp continuous_snd
    let Z (p : I × P.Space) : ℂ := τ (u p.1 p.2.1) (q p.2)
    have hZ0 {p : I × P.Space} (hp : 1 - p.2.1 a - p.2.1 b = 0) (t) : τ t (q p.2) = q p.2 :=
      hτ0 t _ (le_of_eq hp)
    have hZ : Continuous Z := continuous_iff_continuousAt.2 fun p => by
      by_cases hp : 1 - p.2.1 a - p.2.1 b = 0
      · exact tendsto_apply_of_forall hτ.continuous (hq.comp continuous_snd).continuousAt
          (fun t => (hZ0 hp t).trans (hZ0 hp _).symm) _
      · have hu : ContinuousAt (fun p : I × P.Space => u p.1 p.2.1) p := by
          refine continuousAt_fst.mul (continuous_projIcc.continuousAt.comp ?_)
          exact continuousAt_const.sub ((continuousAt_const.sub (((hcoord v).comp
            continuous_snd).continuousAt.div hr.continuousAt hp)).div_const η)
        exact hτ.continuous.continuousAt.comp (hu.prodMk (hq.comp continuous_snd).continuousAt)
    refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
    by_cases hka : k = a
    · simp only [M, hka, pageMove_left]
      exact (continuous_const.sub (Complex.continuous_re.comp hZ)).sub
        (Complex.continuous_im.comp hZ)
    by_cases hkb : k = b
    · simp only [M, hkb, pageMove_right hab]
      exact Complex.continuous_re.comp hZ
    simp only [M, pageMove_of_ne hka hkb]
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : 1 - p.2.1 a - p.2.1 b = 0
    · rw [ContinuousAt, hp, div_zero, zero_mul]
      refine squeeze_zero_norm (a := fun p => |(Z p).im|) (fun p => ?_)
        ((Complex.continuous_im.comp hZ).abs.tendsto' p 0 ?_)
      · have h := apply_le_of_ne hab hka hkb p.2
        have h0 := (p.2.2.1 k).trans h
        rw [div_mul_eq_mul_div, mul_div_assoc, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (div_nonneg (p.2.2.1 k) h0)]
        exact mul_le_of_le_one_right (abs_nonneg _) (div_le_one_of_le₀ h h0)
      · simp only [Function.comp_apply, Z, hZ0 hp, hqr, hp, abs_zero]
    · exact ((Complex.continuous_im.comp hZ).continuousAt.div hr.continuousAt hp).mul
        ((hcoord k).comp continuous_snd).continuousAt
  have hfix {t} {x : P.Space} (hx : τ (u t x.1) (q x) = q x) : T t x = x := Subtype.ext (by
    simp only [T, M]
    rw [hx, pageMove_pageCoord hab])
  obtain ⟨Φ, hΦ⟩ := exists_supportedIsotopy_of_isCompact isCompact_univ hT
    (fun t => Function.bijective_iff_has_inverse.2 ⟨fun x => ⟨M κ t x.1, (hmem hκg t x).1⟩,
      fun x => Subtype.ext (hinv hτg hκg hκτ t x), fun x => Subtype.ext (hinv hκg hτg hτκ t x)⟩)
    (fun x => hfix (by rw [show u 0 x.1 = 0 from zero_mul _, hτ.zero])) fun t x hx =>
      (hx trivial).elim
  have hrest' {t} {x : P.Space} (h : q x ∈ page → η * (1 - x.1 a - x.1 b) ≤ g x) : T t x = x := by
    refine hfix ?_
    by_cases hxp : q x ∈ page
    swap
    · exact hoff _ _ hxp
    have hr : 0 < 1 - x.1 a - x.1 b := hxp.2.1
    have h : 1 - (1 - x.1 v / (1 - x.1 a - x.1 b)) / η ≤ 0 := by
      rw [sub_nonpos, one_le_div hη, one_sub_div hr.ne', le_div_iff₀ hr]
      exact h hxp
    rw [show u t x.1 = 0 by simp only [u, projIcc_of_le_left _ h]; exact mul_zero t, hτ.zero]
  refine ⟨⟨Φ.track, Φ.fst_track, Φ.track_zero, fun t x hx => Prod.ext (Φ.fst_track _)
    ((hΦ t x).trans ?_)⟩, fun t x => ?_, fun t x hx => ?_, fun t x hx => (hΦ t x).trans
      (hrest' fun h => ?_)⟩
  · by_cases hxS : q x ∈ S
    · refine hrest' fun _ => (mul_le_of_le_one_right hη.le ?_).trans (hηU x hx hxS)
      linarith [x.2.1 a, x.2.1 b]
    · exact hfix (hSτ _ _ hxS)
  · change P.support (Φ.slice t x).1 = _
    rw [hΦ]
    exact (hmem hτg t x).2
  · change (⟨(Φ.slice t x).1 b, (Φ.slice t x).1 v⟩ : ℂ) = _
    rw [hΦ, ← hqv hx, ← hqv ((hmem hτg t x).2.trans_subset hx)]
    refine (pageCoord_pageMove hab _ _).trans ?_
    by_cases h : 1 - x.1 a - x.1 b = 0
    · exact (hτ0 _ _ h.le).trans (hτ0 _ _ h.le).symm
    · have h1 : x.1 v = 1 - x.1 a - x.1 b := (sub_eq_zero.1 (hg.2 hx)).symm
      have h2 : u t x.1 = t := by
        simp only [u, h1, div_self h, sub_self, zero_div, sub_zero, projIcc_right]
        exact mul_one t
      rw [h2]
  · simp only [g, hx, sub_zero]
    exact mul_le_of_le_one_left h.2.1.le hη1

end DefectTQFT.StratifiedComplex
