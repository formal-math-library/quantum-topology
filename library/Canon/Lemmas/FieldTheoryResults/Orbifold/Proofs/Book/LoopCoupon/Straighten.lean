/-
Straightening marked strands of a ribbon diagram.
-/
import Canon.Lemmas.RibbonGraph.StrandIsotopy
import Canon.Lemmas.RibbonGraph.StackIsotopy
import Canon.Lemmas.RibbonGraph.SmoothStep
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal
import Canon.Lemmas.RibbonGraph.CurveFigure
import Canon.Lemmas.RibbonGraph.TangleBridge.Isotopy
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# Straightening marked strands

Marked ribbons of a diagram that run through the heights with the first coordinate direction as
framing, in a fixed order of their second coordinates, are pushed to vertical ribbons by one map
of space, whatever their colours and the rest of the diagram are, and the value does not change.
The push is a composite of small ones, each a translation near every marked ribbon, cut off.

## Main definitions

* `FieldTheoryResults.Orbifold.lineFigure`: the figure of a ribbon over the heights.
* `FieldTheoryResults.Orbifold.pageShift`, `FieldTheoryResults.Orbifold.pagePush`: a small push.

## Main results

* `FieldTheoryResults.Orbifold.exists_straighten`: the straightening.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Topology NNReal

universe v u

noncomputable section

namespace FieldTheoryResults.Orbifold

variable {n : ℕ}

/-- The figure of the ribbon over the points `c z` at the heights `z`, framed by the first
coordinate direction. -/
def lineFigure {C : Type u} [Category.{v} C] (c : ℝ → ℝ × ℝ) (σ : ℝ) (X : C) : Figure C :=
  curveFigure (fun z => ((c z).1, (c z).2, z)) (fun _ => (1, 0, 0)) σ X

/-- A cut off function of the plane: `1` near the centre and `0` outside the radius `δ`. -/
def nearBump (δ : ℝ) (v : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (2 - 4 * (v.1 ^ 2 + v.2 ^ 2) / δ ^ 2)

/-- The cut off function is smooth. -/
theorem contDiff_nearBump (δ : ℝ) : ContDiff ℝ ∞ (nearBump δ) :=
  Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The cut off function vanishes from the radius `δ` on. -/
theorem nearBump_eq_zero {δ : ℝ} (hδ : 0 < δ) {v : ℝ × ℝ} (h : δ ≤ ‖v‖) : nearBump δ v = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h' : δ ^ 2 ≤ v.1 ^ 2 + v.2 ^ 2 := by
    rw [Prod.norm_def, le_max_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h
    rcases h with h | h <;> nlinarith [sq_abs v.1, sq_abs v.2, sq_nonneg v.1, sq_nonneg v.2]
  rw [sub_nonpos, le_div_iff₀ (pow_pos hδ 2)]
  linarith [pow_pos hδ 2]

/-- The cut off function is `1` up to the radius `δ / 4`. -/
theorem nearBump_eq_one {δ : ℝ} (hδ : 0 < δ) {v : ℝ × ℝ} (h : ‖v‖ ≤ δ / 4) : nearBump δ v = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at h
  have h' : 4 * (v.1 ^ 2 + v.2 ^ 2) ≤ δ ^ 2 := by
    nlinarith [h.1, h.2, sq_abs v.1, sq_abs v.2, abs_nonneg v.1, abs_nonneg v.2]
  have : 4 * (v.1 ^ 2 + v.2 ^ 2) / δ ^ 2 ≤ 1 := (div_le_one (pow_pos hδ 2)).2 h'
  linarith

/-- The displacement in the plane of a small push along the curves `c` by the vectors `w`. -/
def pageShift (δ : ℝ) (c w : Fin n → ℝ → ℝ × ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  ∑ j, nearBump δ ((p.1, p.2.1) - c j p.2.2) • w j p.2.2

/-- A small push of space: each horizontal plane moved by the displacement, in proportion `t`. -/
def pagePush (δ : ℝ) (c w : Fin n → ℝ → ℝ × ℝ) (t : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  p + t • ((pageShift δ c w p).1, (pageShift δ c w p).2, 0)

/-- The push is smooth in the proportion and the point. -/
theorem contDiff_pagePush (δ : ℝ) {c w : Fin n → ℝ → ℝ × ℝ} (hc : ∀ j, ContDiff ℝ ∞ (c j))
    (hw : ∀ j, ContDiff ℝ ∞ (w j)) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => pagePush δ c w z.1 z.2 := by
  have hg : ContDiff ℝ ∞ (pageShift δ c w) :=
    ContDiff.sum fun j _ => ((contDiff_nearBump δ).comp ((contDiff_fst.prodMk
      contDiff_snd.fst).sub ((hc j).comp contDiff_snd.snd))).smul ((hw j).comp contDiff_snd.snd)
  exact contDiff_snd.add (contDiff_fst.smul ((hg.comp contDiff_snd).fst.prodMk
    ((hg.comp contDiff_snd).snd.prodMk contDiff_const)))

/-- Small vectors make the displacement a contraction of every horizontal plane. -/
theorem exists_pos_pageShift_contracts (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ c w : Fin n → ℝ → ℝ × ℝ, (∀ j z, ‖w j z‖ ≤ ε) →
      ∀ p q : ℝ × ℝ × ℝ, p.2.2 = q.2.2 → ‖pageShift δ c w p - pageShift δ c w q‖ ≤
        1 / 4 * ‖(p.1, p.2.1) - (q.1, q.2.1)‖ := by
  have hcs : HasCompactSupport (nearBump δ) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) δ) fun v hv =>
      nearBump_eq_zero hδ (le_of_lt (by simpa [dist_zero_right] using hv))
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hcs (contDiff_nearBump δ)
    (by simp)
  refine ⟨1 / (4 * ((n : ℝ) * L + 1)), by positivity, fun c w hw p q hz => ?_⟩
  set e := ‖(p.1, p.2.1) - (q.1, q.2.1)‖
  calc ‖pageShift δ c w p - pageShift δ c w q‖
      = ‖∑ j, (nearBump δ ((p.1, p.2.1) - c j p.2.2) - nearBump δ ((q.1, q.2.1) - c j p.2.2)) •
          w j p.2.2‖ := by simp only [pageShift, ← hz, sub_smul, Finset.sum_sub_distrib]
    _ ≤ ∑ _j : Fin n, L * e * (1 / (4 * ((n : ℝ) * L + 1))) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul]
      refine mul_le_mul ?_ (hw j _) (norm_nonneg _) (by positivity)
      simpa [e, dist_eq_norm] using
        hL.dist_le_mul ((p.1, p.2.1) - c j p.2.2) ((q.1, q.2.1) - c j p.2.2)
    _ = (n : ℝ) * L / (4 * ((n : ℝ) * L + 1)) * e := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ 1 / 4 * e := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) L.2]

section Step

variable {δ : ℝ} {c w : Fin n → ℝ → ℝ × ℝ}
  (hc : ∀ j, ContDiff ℝ ∞ (c j)) (hw : ∀ j, ContDiff ℝ ∞ (w j))
  (hK : ∀ p q : ℝ × ℝ × ℝ, p.2.2 = q.2.2 → ‖pageShift δ c w p - pageShift δ c w q‖ ≤
    1 / 4 * ‖(p.1, p.2.1) - (q.1, q.2.1)‖)

include hK in
/-- A contracted push is injective. -/
theorem injective_pagePush {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Function.Injective (pagePush δ c w t) := by
  intro p q h
  simp only [pagePush, Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul, mul_zero, add_zero] at h
  obtain ⟨h₁, h₂, hz⟩ := h
  have e : (p.1, p.2.1) - (q.1, q.2.1) =
      t • (pageShift δ c w q - pageShift δ c w p) := by
    refine Prod.ext ?_ ?_ <;> simp <;> linarith
  have hle := congrArg norm e
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, norm_sub_rev (pageShift δ c w q)] at hle
  have h0 : ‖(p.1, p.2.1) - (q.1, q.2.1)‖ = 0 := by
    nlinarith [hK p q hz, ht.1, ht.2, norm_nonneg (pageShift δ c w p - pageShift δ c w q),
      norm_nonneg ((p.1, p.2.1) - (q.1, q.2.1))]
  obtain ⟨h₁', h₂'⟩ := Prod.ext_iff.1 (sub_eq_zero.1 (norm_eq_zero.1 h0))
  exact Prod.ext h₁' (Prod.ext h₂' hz)

include hc hw in
/-- The derivative of a push. -/
theorem hasFDerivAt_pagePush (t : ℝ) (p : ℝ × ℝ × ℝ) :
    ∃ L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ, HasFDerivAt (pageShift δ c w) L p ∧
      ∀ u, fderiv ℝ (pagePush δ c w t) p u = u + t • ((L u).1, (L u).2, 0) := by
  have hg : ContDiff ℝ ∞ (pageShift δ c w) :=
    ContDiff.sum fun j _ => ((contDiff_nearBump δ).comp ((contDiff_fst.prodMk
      contDiff_snd.fst).sub ((hc j).comp contDiff_snd.snd))).smul ((hw j).comp contDiff_snd.snd)
  set L := fderiv ℝ (pageShift δ c w) p
  have hL : HasFDerivAt (pageShift δ c w) L p :=
    ((hg.differentiable (by simp)) p).hasFDerivAt
  refine ⟨L, hL, fun u => ?_⟩
  rw [((hasFDerivAt_id p).add (((hL.fst.prodMk (hL.snd.prodMk
    (hasFDerivAt_const (0 : ℝ) p)))).const_smul t)).fderiv (f := pagePush δ c w t)]
  simp

include hK in
/-- Along a horizontal direction the displacement moves by at most a quarter. -/
theorem norm_le_of_hasFDerivAt {L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ} {p : ℝ × ℝ × ℝ}
    (hL : HasFDerivAt (pageShift δ c w) L p) (a b : ℝ) : ‖L (a, b, 0)‖ ≤ 1 / 4 * ‖(a, b)‖ := by
  have hline : HasDerivAt (fun ε : ℝ => p + ε • ((a, b, 0) : ℝ × ℝ × ℝ)) (a, b, 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((a, b, 0) : ℝ × ℝ × ℝ)).const_add p
  have hd := (show HasFDerivAt (pageShift δ c w) L (p + (0 : ℝ) • ((a, b, 0) : ℝ × ℝ × ℝ)) by
    simpa using hL).comp_hasDerivAt (0 : ℝ) hline
  rw [← hd.deriv]
  refine (norm_deriv_le_of_lipschitz (C := (1 / 4 * ‖(a, b)‖).toNNReal)
    (LipschitzWith.of_dist_le_mul fun x y => ?_)).trans_eq (Real.coe_toNNReal _ (by positivity))
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
  refine (hK _ _ (by simp)).trans (le_of_eq ?_)
  have e : ((p + x • ((a, b, 0) : ℝ × ℝ × ℝ)).1, (p + x • ((a, b, 0) : ℝ × ℝ × ℝ)).2.1) -
      ((p + y • ((a, b, 0) : ℝ × ℝ × ℝ)).1, (p + y • ((a, b, 0) : ℝ × ℝ × ℝ)).2.1) =
      (x - y) • (a, b) := by
    ext <;> simp <;> ring
  rw [e, norm_smul]
  ring

include hc hw hK in
/-- A contracted push keeps the orientation, is an immersion and keeps the heights. -/
theorem fderiv_pagePush {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (p : ℝ × ℝ × ℝ) :
    (∀ u, (fderiv ℝ (pagePush δ c w t) p u).2.2 = u.2.2) ∧
      Function.Injective (fderiv ℝ (pagePush δ c w t) p) ∧
      0 < det3 (fderiv ℝ (pagePush δ c w t) p (1, 0, 0))
        (fderiv ℝ (pagePush δ c w t) p (0, 1, 0)) (fderiv ℝ (pagePush δ c w t) p (0, 0, 1)) := by
  obtain ⟨L, hL, hu⟩ := hasFDerivAt_pagePush hc hw t p
  refine ⟨fun u => by rw [hu u]; simp, (injective_iff_map_eq_zero _).2 fun u hu0 => ?_, ?_⟩
  · rw [hu] at hu0
    obtain ⟨a, b, z⟩ := u
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, mul_zero, add_zero, Prod.fst_zero, Prod.snd_zero] at hu0
    obtain ⟨ha, hb, rfl⟩ := hu0
    have h := norm_le_of_hasFDerivAt hK hL a b
    have e : (a, b) = -t • L (a, b, 0) := by ext <;> simp <;> linarith
    have h' := congrArg norm e
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg ht.1] at h'
    have h0 : ‖(a, b)‖ = 0 := by
      nlinarith [norm_nonneg (L (a, b, 0)), norm_nonneg (a, b), ht.1, ht.2]
    simp only [norm_eq_zero, Prod.mk_eq_zero] at h0
    simp [h0.1, h0.2]
  · have h₁ := norm_le_of_hasFDerivAt hK hL 1 0
    have h₂ := norm_le_of_hasFDerivAt hK hL 0 1
    simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_one, abs_zero, max_eq_left,
      max_eq_right, zero_le_one, mul_one, abs_le] at h₁ h₂
    simp only [hu, det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    have e : ∀ x, -(1 / 4) ≤ x → x ≤ 1 / 4 → -(1 / 4) ≤ t * x ∧ t * x ≤ 1 / 4 := fun x h h' =>
      ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    obtain ⟨a₁, a₁'⟩ := e _ h₁.1.1 h₁.1.2
    obtain ⟨a₂, a₂'⟩ := e _ h₁.2.1 h₁.2.2
    obtain ⟨b₁, b₁'⟩ := e _ h₂.1.1 h₂.1.2
    obtain ⟨b₂, b₂'⟩ := e _ h₂.2.1 h₂.2.2
    nlinarith

end Step

section Line

variable {C : Type u} [Category.{v} C]

/-- A push carries the curves to the pushed curves. -/
theorem map_pagePush_lineFigure {δ : ℝ} (hδ : 0 < δ) {c w : Fin n → ℝ → ℝ × ℝ}
    (hc : ∀ j, ContDiff ℝ ∞ (c j)) (hw : ∀ j, ContDiff ℝ ∞ (w j))
    (hsep : ∀ z i j, i ≠ j → 2 * δ ≤ ‖c i z - c j z‖) (j : Fin n) (σ : ℝ) (X : C) :
    (lineFigure (c j) σ X).map (pagePush δ c w 1) =
      lineFigure (fun z => c j z + w j z) σ X := by
  have hd : Differentiable ℝ (pagePush δ c w 1) :=
    (contDiff_slice (contDiff_pagePush δ hc hw) 1).differentiable (by simp)
  have hγ : Differentiable ℝ fun z => (((c j z).1, (c j z).2, z) : ℝ × ℝ × ℝ) :=
    ((hc j).fst.prodMk ((hc j).snd.prodMk contDiff_id)).differentiable (by simp)
  have hloc : ∀ p : ℝ × ℝ × ℝ, ‖(p.1, p.2.1) - c j p.2.2‖ ≤ δ / 4 →
      pageShift δ c w p = w j p.2.2 := fun p hp => by
    rw [pageShift, Finset.sum_eq_single j]
    · rw [nearBump_eq_one hδ hp, one_smul]
    · intro i _ hi
      rw [nearBump_eq_zero hδ, zero_smul]
      have := hsep p.2.2 i j hi
      have := norm_sub_le_norm_sub_add_norm_sub (c i p.2.2) (p.1, p.2.1) (c j p.2.2)
      rw [norm_sub_rev (c i p.2.2) (p.1, p.2.1)] at this
      linarith
    · exact fun h => absurd (Finset.mem_univ j) h
  have hnear : ∀ z, ∀ᶠ p in 𝓝 (((c j z).1, (c j z).2, z) : ℝ × ℝ × ℝ),
      ‖(p.1, p.2.1) - c j p.2.2‖ ≤ δ / 4 := fun z => by
    have hcont : Continuous fun p : ℝ × ℝ × ℝ => ‖(p.1, p.2.1) - c j p.2.2‖ :=
      (((continuous_fst.prodMk continuous_snd.fst)).sub
        ((hc j).continuous.comp continuous_snd.snd)).norm
    exact (hcont.continuousAt.eventually_lt continuousAt_const (by simpa using by positivity)).mono
      fun _ h => h.le
  have hpt : ∀ z, pagePush δ c w 1 ((c j z).1, (c j z).2, z) =
      ((c j z + w j z).1, (c j z + w j z).2, z) := fun z => by
    rw [pagePush, hloc _ (by simp; positivity)]
    simp
  refine curveFigure_map σ X (fun z _ => hpt z) (fun z _ => ?_) fun z _ => ?_
  · rw [← deriv_comp_space (hd _) (hγ z)]
    exact congrArg (deriv · z) (funext hpt)
  · have hline : HasDerivAt (fun ε : ℝ => (((c j z).1 + ε, (c j z).2, z) : ℝ × ℝ × ℝ))
        (1, 0, 0) 0 := by
      simpa [Prod.zero_eq_mk] using ((hasDerivAt_id (0 : ℝ)).const_add (c j z).1).prodMk
        (hasDerivAt_const (0 : ℝ) (((c j z).2, z) : ℝ × ℝ))
    have hp0 : (((c j z).1 + 0, (c j z).2, z) : ℝ × ℝ × ℝ) = ((c j z).1, (c j z).2, z) := by simp
    have h := (hd _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
    rw [hp0] at h
    rw [← h.deriv]
    refine Eq.trans (EventuallyEq.deriv_eq ?_)
      (hline.add_const (((w j z).1, (w j z).2, 0) : ℝ × ℝ × ℝ)).deriv
    have ht : Tendsto (fun ε : ℝ => (((c j z).1 + ε, (c j z).2, z) : ℝ × ℝ × ℝ)) (𝓝 0)
        (𝓝 ((c j z).1, (c j z).2, z)) := by
      simpa [hp0] using hline.continuousAt.tendsto
    filter_upwards [ht.eventually (hnear z)] with ε hε
    simp only [Function.comp_apply, pagePush,
      hloc (((c j z).1 + ε, (c j z).2, z) : ℝ × ℝ × ℝ) hε]
    simp

variable [Preadditive C] [MonoidalCategory C] [MonoidalPreadditive C] [BraidedCategory C]
  [RightRigidCategory C]

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] in
/-- **A small push** moves the marked curves, leaves the points outside the cube fixed and keeps
the values of all diagrams. -/
theorem exists_smallPush {δ : ℝ} (hδ : 0 < δ) {c w : Fin n → ℝ → ℝ × ℝ}
    (hc : ∀ j, ContDiff ℝ ∞ (c j)) (hw : ∀ j, ContDiff ℝ ∞ (w j))
    (hsep : ∀ z i j, i ≠ j → 2 * δ ≤ ‖c i z - c j z‖)
    (hin : ∀ z j, Metric.closedBall (c j z) δ ⊆ openSquare)
    (hends : ∃ η > 0, ∀ j z, (z ≤ η ∨ 1 - η ≤ z) → w j z = 0)
    (hK : ∀ p q : ℝ × ℝ × ℝ, p.2.2 = q.2.2 → ‖pageShift δ c w p - pageShift δ c w q‖ ≤
      1 / 4 * ‖(p.1, p.2.1) - (q.1, q.2.1)‖) :
    ∃ Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ Θ ∧ (∀ p ∉ openCube, Θ p = p) ∧
      (∀ p, (Θ p).2.2 = p.2.2) ∧
      (∀ (j : Fin n) (σ : ℝ) (X : C),
        (lineFigure (c j) σ X).map Θ = lineFigure (fun z => c j z + w j z) σ X) ∧
      ∀ {A B : Boundary C} (D : Diagram A B), ∃ E : Diagram A B, E.figure = D.figure.map Θ ∧
        D.IsotopicB E := by
  obtain ⟨η, hη, hends⟩ := hends
  have hH := contDiff_pagePush δ hc hw
  have hface : ∀ t, ∀ p : ℝ × ℝ × ℝ, (p.2.2 ≤ η ∨ 1 - η ≤ p.2.2) → pagePush δ c w t p = p := by
    intro t p hp
    simp [pagePush, pageShift, hends _ _ hp]
  have hout : ∀ t, ∀ p ∉ openCube, pagePush δ c w t p = p := by
    intro t p hp
    by_cases hz : p.2.2 ∈ Ioo (0 : ℝ) 1
    · have hv : (p.1, p.2.1) ∉ openSquare := fun h => hp ⟨h, hz⟩
      have hzero : pageShift δ c w p = 0 := Finset.sum_eq_zero fun j _ => by
        rw [nearBump_eq_zero hδ (le_of_lt (not_le.1 fun h => hv (hin p.2.2 j
          (by rwa [Metric.mem_closedBall, dist_eq_norm])))), zero_smul]
      simp [pagePush, hzero]
    · rw [mem_Ioo, not_and_or, not_lt, not_lt] at hz
      exact hface t p (hz.imp (fun h => by linarith) fun h => by linarith)
  have key : ∀ {A B : Boundary C} (D : Diagram A B), ∀ t ∈ Icc (0 : ℝ) 1,
      InjOn (pagePush δ c w t) D.support ∧
      (∃ η > 0, ∀ p : ℝ × ℝ × ℝ, (p.2.2 ≤ η ∨ 1 - η ≤ p.2.2) → pagePush δ c w t p = p) ∧
      (∀ p ∈ D.support, p ∈ openCube → pagePush δ c w t p ∈ openCube) ∧
      (∀ z ∈ D.figure.1, LinearIndependent ℝ ![fderiv ℝ (pagePush δ c w t) z.1 z.2.1,
        fderiv ℝ (pagePush δ c w t) z.1 z.2.2.1]) ∧
      (∀ c', ∀ q ∈ unitSquare, 0 < det3
        (fderiv ℝ (pagePush δ c w t) (D.plaque c' q) (1, 0, 0))
        (fderiv ℝ (pagePush δ c w t) (D.plaque c' q) (0, 1, 0))
        (fderiv ℝ (pagePush δ c w t) (D.plaque c' q) (0, 0, 1))) ∧
      ∀ c', ∀ q ∈ unitSquare, 0 < (fderiv ℝ (pagePush δ c w t) (D.plaque c' q)
        (fderiv ℝ (D.plaque c') q (0, 1))).2.2 := by
    intro A B D t ht
    have hinj := injective_pagePush hK ht
    refine ⟨hinj.injOn, ⟨η, hη, hface t⟩, fun p _ hp => ?_, fun z hz => ?_,
      fun c' q _ => (fderiv_pagePush hc hw hK ht _).2.2,
      fun c' q hq => by
        rw [(fderiv_pagePush hc hw hK ht _).1]
        exact D.plaque_upward c' q hq⟩
    · by_contra h
      rw [hinj (hout t _ h)] at h
      exact h hp
    · obtain ⟨h2, h3⟩ := D.ne_of_mem_figure hz
      have h := ((LinearIndependent.pair_iff' h2).2 fun a ha => h3 a ha.symm).map'
        (fderiv ℝ (pagePush δ c w t) z.1).toLinearMap
        (LinearMap.ker_eq_bot.2 (fderiv_pagePush hc hw hK ht _).2.1)
      rw [linearIndependent_fin2] at h
      exact linearIndependent_fin2.2 (by simpa using h)
  refine ⟨pagePush δ c w 1, contDiff_slice hH 1, hout 1, fun p => by simp [pagePush],
    fun j σ X => map_pagePush_lineFigure hδ hc hw hsep j σ X, fun {A B} D => ?_⟩
  obtain ⟨hinj, hf, hcube, hstrand, hdet, hup⟩ := key D 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨E, hE⟩ := D.exists_map (contDiff_slice hH 1) hinj hf hcube hstrand hdet hup
  exact ⟨E, hE, Diagram.isotopic_of_maps hH (fun p => by simp [pagePush]) hout (key D) hE⟩

/-- **Straightening marked strands.** Curves over the heights that stand over the points `pt`
near the two faces, stay in the open square and keep the order of their second coordinates are
carried to the vertical lines by a map of space that leaves the points outside the cube fixed
and keeps the heights and the values of all diagrams, whatever their colours. -/
theorem exists_straighten {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {c : Fin n → ℝ → ℝ × ℝ}
    {pt : Fin n → ℝ × ℝ} (hc : ∀ j, ContDiff ℝ ∞ (c j))
    (hends : ∃ η > 0, ∀ j z, (z ≤ η ∨ 1 - η ≤ z) → c j z = pt j)
    (hsq : ∀ j z, c j z ∈ openSquare) (hord : ∀ i j, i < j → ∀ z, (c i z).2 < (c j z).2) :
    ∃ Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Differentiable ℝ Θ ∧ (∀ p ∉ openCube, Θ p = p) ∧
      (∀ p, (Θ p).2.2 = p.2.2) ∧
      (∀ (j : Fin n) (σ : ℝ) (X : C),
        (lineFigure (c j) σ X).map Θ = lineFigure (fun _ => pt j) σ X) ∧
      ∀ {A B : Boundary C} (hA : A.IsCentred) (hB : B.IsCentred) (D : Diagram A B),
        ∃ E : Diagram A B, E.figure = D.figure.map Θ ∧
          E.presentedVal hθ hA hB = D.presentedVal hθ hA hB := by
  obtain ⟨η, hη, hends⟩ := hends
  let cτ : ℝ → Fin n → ℝ → ℝ × ℝ := fun τ j z => c j z + τ • (pt j - c j z)
  have hcτ : ∀ τ j, ContDiff ℝ ∞ (cτ τ j) := fun τ j =>
    (hc j).add ((contDiff_const.sub (hc j)).const_smul τ)
  have hcont : ∀ j, Continuous fun x : ℝ × ℝ => cτ x.1 j x.2 := fun j =>
    ((hc j).continuous.comp continuous_snd).add
      (continuous_fst.smul (continuous_const.sub ((hc j).continuous.comp continuous_snd)))
  have hpt : ∀ j, pt j ∈ openSquare := fun j => hends j 0 (Or.inl hη.le) ▸ hsq j 0
  have hord' : ∀ i j : Fin n, i < j → (pt i).2 < (pt j).2 := fun i j hij => by
    simpa [hends _ 0 (Or.inl hη.le)] using hord i j hij 0
  have hclamp : ∀ τ z : ℝ, ∃ z' ∈ Icc (0 : ℝ) 1, ∀ i, cτ τ i z = cτ τ i z' := fun τ z => by
    by_cases h : z ∈ Icc (0 : ℝ) 1
    · exact ⟨z, h, fun _ => rfl⟩
    · rw [mem_Icc, not_and_or, not_le, not_le] at h
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, fun i => by
        simp only [cτ, hends i 0 (Or.inl hη.le),
          hends i z (h.imp (fun h => by linarith) fun h => by linarith)]⟩
  set Q : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  -- a radius within the square
  have hK₁ : IsCompact (⋃ j, (fun x : ℝ × ℝ => cτ x.1 j x.2) '' Q) :=
    isCompact_iUnion fun j => hQ.image (hcont j)
  obtain ⟨δ₁, hδ₁, hin⟩ := hK₁.exists_cthickening_subset_open
    ((isOpen_Ioo.prod isOpen_Ioo : IsOpen openSquare)) (by
      simp only [iUnion_subset_iff, image_subset_iff]
      rintro j ⟨τ, z⟩ hx
      exact ((convex_Ioo (0 : ℝ) 1).prod (convex_Ioo (0 : ℝ) 1)).add_smul_sub_mem (hsq j z)
        (hpt j) hx.1)
  -- and between the curves
  have hK₂ : IsCompact (⋃ p : {p : Fin n × Fin n // p.1 < p.2},
      (fun x : ℝ × ℝ => (cτ x.1 p.1.2 x.2).2 - (cτ x.1 p.1.1 x.2).2) '' Q) :=
    isCompact_iUnion fun p => hQ.image ((hcont _).snd.sub (hcont _).snd)
  obtain ⟨δ₂, hδ₂, hgap⟩ := hK₂.exists_cthickening_subset_open (isOpen_Ioi (a := (0 : ℝ))) (by
    simp only [iUnion_subset_iff, image_subset_iff]
    rintro ⟨⟨i, j⟩, hij⟩ ⟨τ, z⟩ hx
    obtain ⟨hτ, hz⟩ := hx
    simp only [mem_preimage, mem_Ioi]
    have e : (cτ τ j z).2 - (cτ τ i z).2 =
        (1 - τ) * ((c j z).2 - (c i z).2) + τ * ((pt j).2 - (pt i).2) := by
      simp [cτ]
      ring
    rw [e]
    rcases eq_or_lt_of_le hτ.1 with h | h
    · subst h
      simpa using hord i j hij z
    · have := mul_pos h (sub_pos.2 (hord' i j hij))
      have := mul_nonneg (sub_nonneg.2 hτ.2) (sub_pos.2 (hord i j hij z)).le
      linarith)
  set δ := min δ₁ (δ₂ / 2)
  have hδ : 0 < δ := lt_min hδ₁ (half_pos hδ₂)
  have hinδ : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z j, Metric.closedBall (cτ τ j z) δ ⊆ openSquare := by
    intro τ hτ z j p hp
    obtain ⟨z', hz', he⟩ := hclamp τ z
    refine hin (Metric.mem_cthickening_of_dist_le p (cτ τ j z) δ₁ _ (mem_iUnion.2 ⟨j, ?_⟩)
      ((Metric.mem_closedBall.1 hp).trans (min_le_left _ _)))
    exact ⟨(τ, z'), ⟨hτ, hz'⟩, (he j).symm⟩
  have hsep : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ z i j, i ≠ j → 2 * δ ≤ ‖cτ τ i z - cτ τ j z‖ := by
    intro τ hτ z i j hij
    wlog hlt : i < j generalizing i j with H
    · rw [norm_sub_rev]
      exact H j i hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
    obtain ⟨z', hz', he⟩ := hclamp τ z
    have hle : δ₂ ≤ (cτ τ j z).2 - (cτ τ i z).2 := by
      by_contra h
      have h0 := hgap (Metric.mem_cthickening_of_dist_le (0 : ℝ)
        ((cτ τ j z).2 - (cτ τ i z).2) δ₂ _
        (mem_iUnion.2 ⟨⟨(i, j), hlt⟩, (τ, z'), ⟨hτ, hz'⟩, by simp [he]⟩)
        (by
          have h1 : 0 < (cτ τ j z).2 - (cτ τ i z).2 := hgap (Metric.self_subset_cthickening _
            (mem_iUnion.2 ⟨⟨(i, j), hlt⟩, (τ, z'), ⟨hτ, hz'⟩, by simp [he]⟩))
          rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos h1]
          linarith))
      exact lt_irrefl (0 : ℝ) h0
    calc 2 * δ ≤ δ₂ := by linarith [min_le_right δ₁ (δ₂ / 2)]
      _ ≤ ‖cτ τ i z - cτ τ j z‖ := hle.trans (by
        rw [Prod.norm_def]
        refine le_max_of_le_right ?_
        rw [Real.norm_eq_abs, Prod.snd_sub]
        linarith [neg_le_abs ((cτ τ i z).2 - (cτ τ j z).2)])
  -- steps small enough
  obtain ⟨ε, hε, hcon⟩ := exists_pos_pageShift_contracts n hδ
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hbound : ∀ j z, ‖pt j - c j z‖ ≤ 1 := fun j z => by
    have h₁ := hsq j z
    have h₂ := hpt j
    simp only [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le, Prod.fst_sub, Prod.snd_sub]
    exact ⟨⟨by linarith [h₁.1.2, h₂.1.1], by linarith [h₁.1.1, h₂.1.2]⟩,
      by linarith [h₁.2.2, h₂.2.1], by linarith [h₁.2.1, h₂.2.2]⟩
  let w : Fin n → ℝ → ℝ × ℝ := fun j z => (1 / (N : ℝ)) • (pt j - c j z)
  have hwε : ∀ j z, ‖w j z‖ ≤ ε := fun j z => by
    have h : 1 / (N : ℝ) ≤ ε := by
      rw [div_le_iff₀ hN0]
      rw [div_lt_iff₀ hε] at hN
      linarith
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    nlinarith [hbound j z, norm_nonneg (pt j - c j z), one_div_pos.2 hN0]
  have step : ∀ k : ℕ, (k : ℝ) ≤ N → ∃ Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Differentiable ℝ Θ ∧
      (∀ p ∉ openCube, Θ p = p) ∧ (∀ p, (Θ p).2.2 = p.2.2) ∧
      (∀ (j : Fin n) (σ : ℝ) (X : C),
        (lineFigure (c j) σ X).map Θ = lineFigure (cτ ((k : ℝ) / N) j) σ X) ∧
      ∀ {A B : Boundary C} (hA : A.IsCentred) (hB : B.IsCentred) (D : Diagram A B),
        ∃ E : Diagram A B, E.figure = D.figure.map Θ ∧
          E.presentedVal hθ hA hB = D.presentedVal hθ hA hB := by
    intro k
    induction k with
    | zero =>
      refine fun _ => ⟨id, differentiable_id, fun p _ => rfl, fun p => rfl, fun j σ X => ?_,
        fun hA hB D => ⟨D, (Figure.map_id _).symm, rfl⟩⟩
      simp [cτ, Figure.map_id]
    | succ k ih =>
      intro hk
      push_cast at hk
      obtain ⟨Θ, hd, hfix, hh, hline, hval⟩ := ih (by linarith)
      have hτ : (k : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hN0).2 (by linarith)⟩
      obtain ⟨Ψ, hΨ, hΨfix, hΨh, hΨline, hΨval⟩ := exists_smallPush (C := C) hδ
        (hcτ ((k : ℝ) / N)) (w := w) (fun j => (contDiff_const.sub (hc j)).const_smul _)
        (hsep _ hτ) (hinδ _ hτ) ⟨η, hη, fun j z h => by simp [w, hends j z h]⟩
        (hcon _ _ hwε)
      refine ⟨Ψ ∘ Θ, (hΨ.differentiable (by simp)).comp hd,
        fun p hp => by rw [Function.comp_apply, hfix p hp, hΨfix p hp],
        fun p => by rw [Function.comp_apply, hΨh, hh], fun j σ X => ?_, fun hA hB D => ?_⟩
      · rw [← Figure.map_map hd (hΨ.differentiable (by simp)), hline, hΨline]
        refine congrArg (lineFigure · σ X) (funext fun z => ?_)
        simp only [cτ, w, Nat.cast_succ, add_div, add_smul]
        abel
      · obtain ⟨E, hE, hEv⟩ := hval hA hB D
        obtain ⟨E', hE', hiso⟩ := hΨval E
        exact ⟨E', by rw [hE', hE, Figure.map_map hd (hΨ.differentiable (by simp))],
          (hiso.presentedVal_eq hθ hA hB).symm.trans hEv⟩
  obtain ⟨Θ, hd, hfix, hh, hline, hval⟩ := step N le_rfl
  refine ⟨Θ, hd, hfix, hh, fun j σ X => (hline j σ X).trans ?_, hval⟩
  refine congrArg (lineFigure · σ X) (funext fun z => ?_)
  simp [cτ, div_self hN0.ne']

end Line

end FieldTheoryResults.Orbifold
