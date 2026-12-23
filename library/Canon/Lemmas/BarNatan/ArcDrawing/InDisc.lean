/-
Pictures of wiring diagrams in the disc.
-/
import Canon.Lemmas.BarNatan.ArcDrawing.Below
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Mathlib.Analysis.Complex.Convex
import Mathlib.Topology.Separation.Connected

/-!
# Pictures of wiring diagrams in the disc

A picture below a line is moved into the unit disc, where its lines end in given points of the unit
circle.  The labels of the regions are moved along.

## Main definitions

* `RefinedNotions.IsInDisc D p c a A`: a picture of the diagram `D` in the disc.
* `RefinedNotions.IsDiscLabelling g s o p c a A F`: labels for its regions.

## Main results

* `RefinedNotions.exists_isInDisc`: the picture in the disc.
-/

open Set Metric BarNatan ArcDiagram CylinderCobordism
open scoped ContDiff Topology

noncomputable section

namespace RefinedNotions

/-! ### Local equations of a curve in the disc -/

/-- Near the point `p` the set `S` is a smooth curve in the closed disc, transverse to the unit
circle. -/
def IsNeatAt (S : Set ℂ) (p : ℂ) : Prop :=
  ∃ (U : Set ℂ) (f : ℂ → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ f U ∧ fderiv ℝ f p ≠ 0 ∧
    (‖p‖ = 1 → fderiv ℝ f p (p * Complex.I) ≠ 0) ∧ ∀ q ∈ U, q ∈ S ↔ ‖q‖ ≤ 1 ∧ f q = 0

/-- A set which agrees near `p` with such a curve is one. -/
theorem IsNeatAt.congr {S S' V : Set ℂ} {p : ℂ} (h : IsNeatAt S p) (hV : IsOpen V) (hp : p ∈ V)
    (hS : ∀ q ∈ V, q ∈ S' ↔ q ∈ S) : IsNeatAt S' p := by
  obtain ⟨U, f, hU, hpU, hf, hd, hd', hfU⟩ := h
  exact ⟨U ∩ V, f, hU.inter hV, ⟨hpU, hp⟩, hf.mono inter_subset_left, hd, hd',
    fun q hq => (hS q hq.2).trans (hfU q hq.1)⟩

/-- Local equations with local smoothness suffice. -/
theorem isNeatCurve_of_isNeatAt {S : Set ℂ} (h : ∀ p ∈ S, IsNeatAt S p) : IsNeatCurve S := by
  intro p hp
  obtain ⟨U, f, hU, hpU, hf, hd, hd', hfU⟩ := h p hp
  obtain ⟨g, hg, hgf⟩ := Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt (g := f) (p := p)
    ((hU.eventually_mem hpU).mono fun q hq => hf.contDiffAt (hU.mem_nhds hq))
  obtain ⟨V, hV, hVo, hpV⟩ := _root_.eventually_nhds_iff.1 hgf
  rw [← hgf.fderiv_eq] at hd hd'
  have hgc : Continuous (fderiv ℝ g) := hg.continuous_fderiv (by simp)
  obtain ⟨W, hW, hpW, hWv⟩ : ∃ W : Set ℂ, IsOpen W ∧ p ∈ W ∧
      ∀ q ∈ W, ∃ v, IsTangentToDisc q v ∧ fderiv ℝ g q v ≠ 0 := by
    rcases ((hfU p hpU).1 hp).1.lt_or_eq with h1 | h1
    · obtain ⟨v, hv⟩ := ContinuousLinearMap.exists_ne_zero hd
      refine ⟨ball 0 1 ∩ {q | fderiv ℝ g q v ≠ 0}, isOpen_ball.inter
        (isOpen_ne_fun (hgc.clm_apply continuous_const) continuous_const),
        ⟨mem_ball_zero_iff.2 h1, hv⟩, fun q hq => ⟨v, fun h2 => ?_, hq.2⟩⟩
      exact absurd h2 (mem_ball_zero_iff.1 hq.1).ne
    · refine ⟨{q | fderiv ℝ g q (q * Complex.I) ≠ 0}, isOpen_ne_fun (hgc.clm_apply
        (continuous_id.mul continuous_const)) continuous_const, hd' h1,
        fun q hq => ⟨q * Complex.I, fun _ => ?_, hq⟩⟩
      simp
      ring
  refine ⟨U ∩ V ∩ W, g, (hU.inter hVo).inter hW, ⟨⟨hpU, hpV⟩, hpW⟩, hg, fun q hq => hWv q hq.2, ?_⟩
  ext q
  constructor
  · rintro ⟨hq, hqU⟩
    obtain ⟨h1, h2⟩ := (hfU q hqU.1.1).1 hq
    exact ⟨hqU, mem_closedBall_zero_iff.2 h1, (hV q hqU.1.2).trans h2⟩
  · rintro ⟨hqU, h1, h2⟩
    exact ⟨(hfU q hqU.1.1).2 ⟨mem_closedBall_zero_iff.1 h1, (hV q hqU.1.2).symm.trans h2⟩, hqU⟩

/-- The derivative of a function in a multiple of the coordinate. -/
theorem fderiv_const_mul_apply {f : ℂ → ℝ} {κ z : ℂ} (hf : DifferentiableAt ℝ f (κ * z)) (v : ℂ) :
    fderiv ℝ (fun w => f (κ * w)) z v = fderiv ℝ f (κ * z) (κ * v) := by
  have h1 : HasFDerivAt (fun w : ℂ => κ * w) (ContinuousLinearMap.mul ℝ ℂ κ) z :=
    (ContinuousLinearMap.mul ℝ ℂ κ).hasFDerivAt
  have h2 : HasFDerivAt (fun w : ℂ => f (κ * w))
      ((fderiv ℝ f (κ * z)).comp (ContinuousLinearMap.mul ℝ ℂ κ)) z :=
    HasFDerivAt.comp z hf.hasFDerivAt h1
  rw [h2.fderiv]
  rfl

/-! ### Pictures in the disc -/

variable {ι : Type} {ks : ι → ℕ} {k : ℕ} {p : Fin k → ℂ}

/-- The holes and the arcs of the wiring diagram `D` are drawn in the disc.  The hole `i` has the
centre `c i` and the axis `a i`, and `A e` is the arc with the end `e`. -/
structure IsInDisc (D : ArcDiagram ι ks k) (p : Fin k → ℂ) (c a : ι → ℂ)
    (A : ArcEnd ι ks k → Set ℂ) : Prop where
  pair_eq : ∀ e, A (D.pair e) = A e
  isClosed : ∀ e, IsClosed (A e)
  isPreconnected : ∀ e, IsPreconnected (A e)
  disjoint : ∀ e f, f ≠ e → f ≠ D.pair e → Disjoint (A e) (A f)
  mem_range : ∀ e, ∀ z ∈ A e, ‖z‖ = 1 → z ∈ range p
  mem_outer : ∀ j, p j ∈ A (Sum.inl j)
  axis_ne : ∀ i, a i ≠ 0
  hole_subset : ∀ i, closedBall (c i) (3 * ‖a i‖) ⊆ ball 0 1
  hole_disjoint : Pairwise fun i j =>
    Disjoint (closedBall (c i) (3 * ‖a i‖)) (closedBall (c j) (3 * ‖a j‖))
  spokes : ∀ i w, ‖w‖ ≤ 3 → ((∃ e, c i + a i * w ∈ A e) ↔ w ∈ spokes (ks i))
  mark : ∀ i j, c i + a i * (2 * markedPoint (ks i) j) ∈ A (Sum.inr ⟨i, j⟩)
  curve : ∀ e, ∀ z ∈ A e, (∀ i, 2 * ‖a i‖ < ‖z - c i‖) → IsNeatAt (A e) z

/-- The function `F` labels the regions of a picture in the disc.  The labels are `g e` next to the
marked point `e`, `s i` around a hole `i` without marked points, and `o` at the base point. -/
structure IsDiscLabelling (g : ArcEnd ι ks k → ℚ) (s : ι → ℚ) (o : ℚ) (p : Fin k → ℂ)
    (c a : ι → ℂ) (A : ArcEnd ι ks k → Set ℂ) (F : ℂ → ℚ) : Prop where
  eventually_eq : ∀ z, ‖z‖ ≤ 1 → (∀ e, z ∉ A e) → (∀ i j, ∀ r ∈ Icc (0 : ℝ) 2,
    z ≠ c i + a i * (r * markedPoint (ks i) j)) → ∀ᶠ y in 𝓝 z, F y = F z
  outer : ∀ j, ∀ᶠ ε : ℝ in 𝓝[>] 0, F (p j * Complex.exp (ε * Complex.I)) = g (Sum.inl j)
  base : ∀ᶠ ε : ℝ in 𝓝[>] 0, F (-Complex.exp (ε * Complex.I)) = o
  sector : ∀ i j, ∀ r ∈ Ioc (0 : ℝ) 3,
    ∀ t ∈ Ioo (lineHeight (ks i) j - 2 / ks i) (lineHeight (ks i) j),
      F (c i + a i * (r * Complex.exp ((t * Real.pi : ℝ) * Complex.I))) = g (Sum.inr ⟨i, j⟩)
  bare : ∀ i, ks i = 0 → ∀ w, ‖w‖ ≤ 3 → F (c i + a i * w) = s i

/-- The labels along the lines to the outer circle. -/
theorem IsChained.apply_outerEnds {D : ArcDiagram ι ks k} {g : ArcEnd ι ks k → ℚ} {p q : ℚ}
    (h : IsChained D g p (outerEnds ks k) q) (j : Fin k) :
    g (Sum.inl j) =
      q - ∑ l : Fin k, if l ≤ j then g (D.pair (Sum.inl l)) - g (Sum.inl l) else 0 := by
  have hj : (j : ℕ) < (List.ofFn (Sum.inl : Fin k → ArcEnd ι ks k)).length := by simp
  rw [outerEnds, ← List.take_append_drop (j + 1) (List.ofFn Sum.inl), List.reverse_append,
    isChained_append] at h
  obtain ⟨w, -, h2⟩ := h
  have h3 := h2.sum_eq
  rw [List.map_reverse, List.sum_reverse, List.map_take, List.map_ofFn, List.sum_take_ofFn] at h3
  rw [List.take_succ_eq_append_getElem hj, List.reverse_append, List.getElem_ofFn] at h2
  have h4 : g (Sum.inl j) = w := h2.1
  simp only [← Finset.sum_filter, Fin.le_def, ← Nat.lt_succ_iff]
  rw [h4]
  exact (sub_eq_iff_eq_add.2 (sub_eq_iff_eq_add'.1 h3.symm)).symm

/-- A function which is locally constant at the points of a connected set is constant there. -/
theorem eq_of_forall_eventually_eq {X Y : Type*} [TopologicalSpace X] {f : X → Y} {S : Set X}
    (hS : IsPreconnected S) (hf : ∀ z ∈ S, ∀ᶠ y in 𝓝 z, f y = f z) {y z : X} (hy : y ∈ S)
    (hz : z ∈ S) : f y = f z := by
  let _ : TopologicalSpace Y := ⊥
  have : DiscreteTopology Y := ⟨rfl⟩
  exact hS.constant (fun z hz => ((continuousAt_const (y := f z)).congr
    ((hf z hz).mono fun _ h => h.symm)).continuousWithinAt) hy hz

/-- The lines of a picture are bent, so that they run to given points of the unit circle. -/
theorem exists_isInDisc [Fintype ι] {D : ArcDiagram ι ks k} {x : ArcEnd ι ks k → ℝ}
    {c a : ι → ℂ} {A : ArcEnd ι ks k → Set ℂ} {g : ArcEnd ι ks k → ℚ} {s : ι → ℚ} {o : ℚ}
    {F : ℂ → ℚ} (hA : IsBelow D Finset.univ (outerEnds ks k) x 2 c a A)
    (hF : IsLabelling D g s o Finset.univ (outerEnds ks k) x 2 c a A F)
    (ho : IsChained D g o (outerEnds ks k) o) (hx : ∀ j, x (Sum.inl j) = -lineHeight k j)
    (hp : ∀ j, ‖p j‖ = 1) (hmono : StrictMono fun j => (p j).arg) :
    ∃ c a A F, IsInDisc D p c a A ∧ IsDiscLabelling g s o p c a A F := by
  set u := lineHeight k with hu
  have hu1 (j : Fin k) : |u j| < 1 := abs_lineHeight_lt j
  obtain ⟨R, hR⟩ := hA.bounded
  -- everything below the lines lies in a large disc
  set R₀ := 2 * (|R| + ∑ i, (‖c i‖ + 3 * ‖a i‖)) + 3 with hR₀
  have hsum (i : ι) : ‖c i‖ + 3 * ‖a i‖ ≤ ∑ i, (‖c i‖ + 3 * ‖a i‖) :=
    Finset.single_le_sum (f := fun i => ‖c i‖ + 3 * ‖a i‖) (fun i _ => by positivity)
      (Finset.mem_univ i)
  have hsum0 : 0 ≤ ∑ i, (‖c i‖ + 3 * ‖a i‖) := Finset.sum_nonneg fun i _ => by positivity
  have hR0 := abs_nonneg R
  have hlow {e : ArcEnd ι ks k} {z : ℂ} (hz : z ∈ A e) (h2 : z.im ≤ 2) : ‖z‖ ≤ R₀ := by
    obtain ⟨h3, h4⟩ := hR e z hz
    have h5 := le_abs_self R
    have h6 : |z.im| ≤ |R| + 2 := abs_le.2 ⟨by linarith, by linarith⟩
    linarith [Complex.norm_le_abs_re_add_abs_im z]
  have hhole {i : ι} {w : ℂ} (hw : ‖w‖ ≤ 3) : ‖c i + a i * w‖ ≤ R₀ := by
    have h1 := norm_add_le (c i) (a i * w)
    rw [norm_mul] at h1
    nlinarith [norm_nonneg (a i), hsum i]
  set R₁ := R₀ + 3 with hR₁
  set ρ := R₁ + 1 with hρ
  have hρ0 : 0 < ρ := by linarith
  -- the continuations of the lines
  set χ : ℝ → ℝ := fun r => Real.smoothTransition (ρ - r) with hχ
  have hχs : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)
  have hχ0 : χ ρ = 0 := Real.smoothTransition.zero_of_nonpos (by simp)
  have hχ1 {r : ℝ} (hr : r ≤ R₁) : χ r = 1 := Real.smoothTransition.one_of_one_le (by linarith)
  have hχI (r : ℝ) : χ r ∈ Icc 0 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  set θ : Fin k → ℝ → ℝ := fun j => bentAngle χ ((p j).arg - Real.pi / 2) (u j) with hθ
  have hθs (j : Fin k) : ContDiffOn ℝ ∞ (θ j) (Ioi |u j|) := contDiffOn_bentAngle hχs
  set b : Fin k → ℝ := fun j => √(4 + u j ^ 2) with hb
  have hb2 (j : Fin k) : 2 ≤ b j := Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (u j)])
  have hb3 (j : Fin k) : b j < 3 := (Real.sqrt_lt' (by norm_num)).2 (by
    nlinarith [abs_lt.1 (hu1 j)])
  have hφn (z : ℂ) : ‖z / Complex.I‖ = ‖z‖ := by rw [norm_div, Complex.norm_I, div_one]
  have hφre (z : ℂ) : (z / Complex.I).re = z.im := by simp [Complex.div_I]
  have hφim (z : ℂ) : (z / Complex.I).im = -z.re := by simp [Complex.div_I]
  have hφc : Continuous fun z : ℂ => z / Complex.I := continuous_id.div_const _
  set T : ArcEnd ι ks k → Set ℂ := Sum.elim
    (fun j => (fun z => z / Complex.I) ⁻¹' polarArc (θ j) (b j) ρ) (fun _ => ∅) with hT
  have hTb {j : Fin k} {z : ℂ} (hz : z ∈ T (Sum.inl j)) : ‖z‖ ∈ Icc (b j) ρ := by
    have h1 := hz.1
    rwa [hφn] at h1
  -- they begin as lines
  have hTnear {j : Fin k} {z : ℂ} (hz : ‖z‖ ≤ R₁) :
      z ∈ T (Sum.inl j) ↔ 2 ≤ z.im ∧ z.re = -u j := by
    have h1 (h : 2 ≤ ‖z‖) : z / Complex.I = ‖z / Complex.I‖ *
        Complex.exp (θ j ‖z / Complex.I‖ * Complex.I) ↔ z.re = -u j ∧ 0 ≤ z.im := by
      have h2 := eq_mul_exp_bentAngle_iff (χ := χ) (α := (p j).arg - Real.pi / 2) (u := u j)
        (z := z / Complex.I) (hχ1 ((hφn z).trans_le hz)) (by rw [hφn]; linarith)
        (by rw [hφn]; linarith [hu1 j])
      rw [hφre, hφim, neg_eq_iff_eq_neg] at h2
      exact h2
    have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    constructor
    · intro h
      have h2 := (hTb h).1
      obtain ⟨h3, h4⟩ := (h1 ((hb2 j).trans h2)).1 h.2
      have h5 := (Real.sqrt_le_left (norm_nonneg z)).1 h2
      rw [hsq, h3] at h5
      exact ⟨by nlinarith, h3⟩
    · rintro ⟨h3, h4⟩
      have h5 : b j ≤ ‖z‖ := Real.sqrt_le_left (norm_nonneg z) |>.2 (by rw [hsq, h4]; nlinarith)
      refine ⟨?_, (h1 ((hb2 j).trans h5)).2 ⟨h4, by linarith⟩⟩
      rw [hφn]
      exact ⟨h5, by linarith⟩
  -- they end in the points `p j`
  have hTend {j : Fin k} {z : ℂ} (hz : ‖z‖ = ρ) : z ∈ T (Sum.inl j) ↔ z = ρ * p j := by
    have h1 : (p j) = Complex.exp ((θ j ρ : ℝ) * Complex.I) * Complex.I := by
      have h2 : θ j ρ = (p j).arg - Real.pi / 2 := by
        simp only [hθ, bentAngle, hχ0]
        ring
      have h3 := Complex.norm_mul_exp_arg_mul_I (p j)
      rw [hp, Complex.ofReal_one, one_mul] at h3
      have h4 : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
        push_cast
        exact Complex.exp_pi_div_two_mul_I
      calc p j = Complex.exp ((p j).arg * Complex.I) := h3.symm
        _ = Complex.exp (((p j).arg - Real.pi / 2 : ℝ) * Complex.I) *
            Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) := by
          rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, sub_add_cancel]
        _ = _ := by rw [h4, h2]
    change (‖z / Complex.I‖ ∈ Icc (b j) ρ ∧ z / Complex.I = ‖z / Complex.I‖ *
      Complex.exp (θ j ‖z / Complex.I‖ * Complex.I)) ↔ _
    rw [hφn, hz, div_eq_iff Complex.I_ne_zero, mul_assoc, ← h1]
    exact ⟨fun h => h.2, fun h => ⟨⟨by linarith [hb3 j], le_rfl⟩, h⟩⟩
  have houter (j : Fin k) : Sum.inl j ∈ outerEnds ks k :=
    List.mem_reverse.2 (List.mem_ofFn.2 ⟨j, rfl⟩)
  have houter' (y : Σ i, Fin (ks i)) : Sum.inr y ∉ outerEnds ks k := fun h => by
    obtain ⟨j, hj⟩ := List.mem_ofFn.1 (List.mem_reverse.1 h)
    exact Sum.inl_ne_inr hj
  have hTnear' {e : ArcEnd ι ks k} {z : ℂ} (hz : ‖z‖ ≤ R₁) :
      z ∈ T e ↔ 2 ≤ z.im ∧ e ∈ outerEnds ks k ∧ z.re = x e := by
    rcases e with j | y
    · rw [hTnear hz, hx]
      exact and_congr_right fun _ => ⟨fun h => ⟨houter j, h⟩, fun h => h.2⟩
    · exact ⟨fun h => h.elim, fun h => houter' y h.2.1⟩
  have htail : IsTail (outerEnds ks k) x 2 A T := by
    refine ⟨fun e he => ?_, fun e => ?_, fun e => ?_,
      fun e he => (hTnear' ?_).2 ⟨le_refl (2 : ℝ), he, rfl⟩, fun e f z hze hzf hz => ?_,
      fun e he f hf hef => ?_⟩
    · rcases e with j | y
      exacts [absurd (houter j) he, rfl]
    · rcases e with j | y
      · exact (isCompact_polarArc (by linarith [hb2 j]) ((hθs j).continuousOn.mono fun r hr =>
          (hu1 j).trans_le (by linarith [hr.1, hb2 j]))).isClosed.preimage hφc
      · exact isClosed_empty
    · rcases e with j | y
      · change IsPreconnected ((fun z => z / Complex.I) ⁻¹' polarArc (θ j) (b j) ρ)
        rw [← image_eq_preimage_of_inverse (f := fun w => w * Complex.I)
          (fun w => mul_div_cancel_right₀ w Complex.I_ne_zero)
          fun w => div_mul_cancel₀ w Complex.I_ne_zero]
        exact (isPreconnected_polarArc (by linarith [hb2 j]) ((hθs j).continuousOn.mono fun r hr =>
          (hu1 j).trans_le (by linarith [hr.1, hb2 j]))).image _ (by fun_prop)
      · exact isPreconnected_empty
    · rcases e with j | y
      · have h1 := Complex.norm_le_abs_re_add_abs_im (⟨x (Sum.inl j), 2⟩ : ℂ)
        simp only [hx, abs_neg, abs_two] at h1 ⊢
        linarith [hu1 j]
      · exact absurd he (houter' y)
    · obtain ⟨h1, -, h2⟩ := (hTnear' ((hlow hzf hz).trans (by linarith))).1 hze
      exact Complex.ext h2 (le_antisymm hz h1)
    · have key {i j : Fin k} (hij : i < j) : Disjoint (T (Sum.inl i)) (T (Sum.inl j)) := by
        refine Disjoint.preimage _ (disjoint_polarArc (by linarith [hb2 i]) fun r hr _ => ?_)
        have h1 := hmono hij
        simp only at h1
        exact bentAngle_lt (hχI r) (by linarith [hu1 i, hr.1, hb2 i])
          (by linarith [hu1 j, hr.1, hb2 i]) (by linarith)
          (by linarith [Complex.neg_pi_lt_arg (p i), Complex.arg_le_pi (p j)])
          (strictMono_lineHeight k hij)
      rcases e with i | y
      · rcases f with j | y
        · rcases lt_or_gt_of_ne fun h => hef (congrArg Sum.inl h) with h | h
          exacts [key h, (key h).symm]
        · exact absurd hf (houter' y)
      · exact absurd he (houter' y)
  -- inside the large disc nothing has changed
  have hin {e : ArcEnd ι ks k} {z : ℂ} (hz : ‖z‖ ≤ R₁) : z ∈ grow D 2 A T e ↔ z ∈ A e := by
    change (z ∈ A e ∧ z.im ≤ 2) ∨ z ∈ T e ∨ z ∈ T (D.pair e) ↔ _
    rw [hTnear' hz, hTnear' hz]
    rcases lt_or_ge z.im 2 with h1 | h1
    · simp [h1.le, h1.not_ge]
    · rw [hA.above e z h1]
      tauto
  have hout {e : ArcEnd ι ks k} {z : ℂ} (hz : R₀ < ‖z‖) :
      z ∈ grow D 2 A T e ↔ z ∈ T e ∨ z ∈ T (D.pair e) := by
    refine ⟨fun h => h.resolve_left fun h => ?_, Or.inr⟩
    exact (hlow h.1 h.2).not_gt hz
  -- the label of the outer region
  have hFo {z : ℂ} (hz : R₀ < ‖z‖) (hz2 : z.im < 2) : F z = o := by
    set B := |R| + ∑ i, (‖c i‖ + 3 * ‖a i‖) with hB
    have hB0 : 0 ≤ B := add_nonneg hR0 hsum0
    set S : Set ℂ := {z | z.re < -B} ∩ {z | z.im < 3} ∪ {z | z.im < -B} ∪
      {z | B < z.re} ∩ {z | z.im < 3} with hS
    have hSc : IsPreconnected S := by
      refine IsPreconnected.union (⟨B + 1, -B - 1⟩ : ℂ) (Or.inr ?_) ?_ (IsPreconnected.union
        (⟨-B - 1, -B - 1⟩ : ℂ) ?_ ?_ ((convex_halfSpace_re_lt _).inter
          (convex_halfSpace_im_lt _)).isPreconnected (convex_halfSpace_im_lt _).isPreconnected)
        ((convex_halfSpace_re_gt _).inter (convex_halfSpace_im_lt _)).isPreconnected
      · change -B - 1 < -B
        linarith
      · exact ⟨show B < B + 1 by linarith, show -B - 1 < 3 by linarith⟩
      · exact ⟨show -B - 1 < -B by linarith, show -B - 1 < 3 by linarith⟩
      · change -B - 1 < -B
        linarith
    have hSF (z) (hz : z ∈ S) : ∀ᶠ y in 𝓝 z, F y = F z := by
      have key (h1 : |z.re| ≤ B) (h2 : -B ≤ z.im) : False := by
        have h3 := abs_le.1 h1
        rcases hz with (hz | hz) | hz
        · exact hz.1.not_ge h3.1
        · exact hz.not_ge h2
        · exact hz.1.not_ge h3.2
      refine hF.eventually_eq z (fun e he => ?_) fun i _ j r hr h => ?_
      · obtain ⟨h3, h4⟩ := hR e z he
        have h5 := le_abs_self R
        exact key (by linarith) (by linarith)
      · have h1 : ‖z‖ ≤ B := by
          rw [h]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul, norm_markedPoint, mul_one, Complex.norm_real,
            Real.norm_of_nonneg hr.1]
          nlinarith [hsum i, norm_nonneg (a i), hr.2]
        exact key ((Complex.abs_re_le_norm z).trans h1)
          (by linarith [neg_abs_le z.im, Complex.abs_im_le_norm z])
    have h1 : z ∈ S := by
      by_contra h1
      simp only [hS, mem_union, mem_inter_iff, mem_ofPred_eq, not_or, not_and, not_lt] at h1
      have h2 : -B ≤ z.re := by
        by_contra! h2
        linarith [h1.1.1 h2]
      have h3 : z.re ≤ B := by
        by_contra! h3
        linarith [h1.2 h3]
      have h4 := Complex.norm_le_abs_re_add_abs_im z
      have h5 : |z.im| ≤ B + 2 := abs_le.2 ⟨by linarith [h1.1.2], by linarith⟩
      linarith [abs_le.2 ⟨h2, h3⟩]
    rw [eq_of_forall_eventually_eq hSc hSF h1 (z := ⟨-B - 1, 2⟩)
      (Or.inl (Or.inl ⟨show -B - 1 < -B by linarith, show (2 : ℝ) < 3 by norm_num⟩))]
    have h2 (e) (he : e ∈ outerEnds ks k) : -B - 1 < x e := by
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 he)
      rw [hx]
      linarith [(abs_lt.1 (hu1 j)).2]
    rw [hF.above _ (le_refl (2 : ℝ)) fun e he => (h2 e he).ne,
      lineSum_of_le fun e he => (h2 e he).le, add_zero]
  -- the labels between the lines
  set V : Fin k → ℚ := fun j => g (D.pair (Sum.inl j)) - g (Sum.inl j) with hV
  have hV0 : ∑ j, V j = 0 := by
    have h1 := ho.sum_eq
    rwa [outerEnds, List.map_reverse, List.sum_reverse, List.map_ofFn, List.sum_ofFn,
      sub_self] at h1
  set κ : Fin k → ℝ → ℝ := fun j => bentAngle χ (p j).arg (u j) with hκ
  set W : ℂ → ℂ := fun z => z / Complex.I *
    Complex.exp (((1 - χ ‖z‖) * (Real.pi / 2) : ℝ) * Complex.I) with hW
  have hWn (z : ℂ) : ‖W z‖ = ‖z‖ := by
    simp only [hW]
    rw [norm_mul, hφn, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hWc : Continuous W := by
    have := hχs.continuous
    fun_prop
  set Φ : ℂ → ℚ := fun z => o - polarSum κ V (W z) with hΦ
  have hΦF {z : ℂ} (hz : R₀ < ‖z‖) (hz1 : ‖z‖ ≤ R₁) (hzA : ∀ e, z ∉ A e) : F z = Φ z := by
    have h0 : W z = z / Complex.I := by
      simp only [hW, hχ1 hz1, sub_self, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
    have h1 := polarSum_bentAngle (χ := χ) (α := fun j => (p j).arg) (u := u) (v := V)
      (z := z / Complex.I) (by rw [hφn, hχ1 hz1]) (by rw [hφn]; linarith)
      (fun j => by rw [hφn]; linarith [hu1 j]) hV0
    rw [hφre, hφim] at h1
    simp only [hΦ, h0]
    rw [h1]
    rcases lt_or_ge z.im 2 with h2 | h2
    · rw [hFo hz h2]
      split_ifs with h3
      · have h4 : 1 < |z.re| := by
          have h5 := Complex.norm_le_abs_re_add_abs_im z
          rw [abs_of_nonneg h3] at h5
          linarith
        rcases lt_abs.1 h4 with h5 | h5
        · rw [Finset.sum_eq_zero fun l _ => if_neg (by linarith [(abs_lt.1 (hu1 l)).1]), sub_zero]
        · rw [Finset.sum_congr rfl fun l _ => if_pos (by linarith [(abs_lt.1 (hu1 l)).2]), hV0,
            sub_zero]
      · rw [sub_zero]
    · have h3 (e) (he : e ∈ outerEnds ks k) : z.re ≠ x e := fun h3 =>
        hzA e ((hA.above e z h2).2 (Or.inl ⟨he, h3⟩))
      rw [hF.above z h2 h3, if_pos (by linarith), sub_eq_add_neg, add_right_inj,
        eq_neg_iff_add_eq_zero, lineSum, outerEnds, List.map_reverse, List.sum_reverse,
        List.map_ofFn, List.sum_ofFn, ← Finset.sum_add_distrib]
      refine (Finset.sum_congr rfl fun j _ => ?_).trans hV0
      have h4 := h3 _ (houter j)
      simp only [Function.comp_apply, hx] at h4 ⊢
      rcases h4.lt_or_gt with h5 | h5
      · rw [if_neg h5.not_gt, if_pos (by linarith), zero_add]
      · rw [if_pos h5, if_neg (by linarith), add_zero]
  have hΦ' {z : ℂ} (hz : R₀ < ‖z‖) (hz1 : ‖z‖ ≤ ρ) (hzT : ∀ e, z ∉ T e) :
      ∀ᶠ y in 𝓝 z, Φ y = Φ z := by
    have h1 : ∀ᶠ w in 𝓝 (W z), polarSum κ V w = polarSum κ V (W z) := by
      refine eventually_polarSum_eq (norm_ne_zero_iff.1 (by rw [hWn]; linarith)) (fun l => ?_)
        (fun l => ?_) (fun l h => ?_) hV0
      · rw [hWn]
        exact (contDiffOn_bentAngle hχs).continuousOn.continuousAt (Ioi_mem_nhds (by
          linarith [hu1 l]))
      · have h2 := Real.neg_pi_div_two_le_arcsin (u l / ‖W z‖)
        have h3 := Real.arcsin_le_pi_div_two (u l / ‖W z‖)
        have hpi := Real.pi_pos
        exact (convex_Ioc (-Real.pi) Real.pi) ⟨Complex.neg_pi_lt_arg (p l), Complex.arg_le_pi (p l)⟩
          ⟨by linarith, by linarith⟩ (sub_nonneg.2 (hχI ‖W z‖).2) (hχI ‖W z‖).1 (by ring)
      · refine hzT (Sum.inl l) ⟨?_, ?_⟩
        · rw [hφn]
          exact ⟨by linarith [hb3 l], hz1⟩
        · rw [hWn] at h
          rw [hφn]
          refine mul_right_cancel₀ (Complex.exp_ne_zero
            (((1 - χ ‖z‖) * (Real.pi / 2) : ℝ) * Complex.I)) (h.trans ?_)
          rw [mul_assoc, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
          congr 4
          simp only [hκ, hθ, bentAngle]
          ring
    filter_upwards [hWc.continuousAt.eventually h1] with y hy
    simp only [hΦ, hy]
  set F' : ℂ → ℚ := fun z => if ‖z‖ ≤ R₀ + 1 then F z else Φ z with hF'
  have hFF {z : ℂ} (hz : ‖z‖ ≤ R₁) (hzA : ∀ e, z ∉ A e) : F' z = F z := by
    rcases le_or_gt ‖z‖ (R₀ + 1) with h1 | h1
    · exact if_pos h1
    · exact (if_neg h1.not_ge).trans (hΦF (by linarith) hz hzA).symm
  have hFΦ {z : ℂ} (hz : R₀ + 1 < ‖z‖) : F' z = Φ z := if_neg hz.not_ge
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ0.ne'
  have hμn (z : ℂ) : ‖ρ * z‖ = ρ * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
  have hμc : Continuous fun z : ℂ => ρ * z := continuous_const.mul continuous_id
  have hball {i : ι} {z : ℂ} (hz : z ∈ closedBall (c i / ρ) (3 * ‖a i / ρ‖)) :
      ρ * z ∈ closedBall (c i) (3 * ‖a i‖) := by
    rw [mem_closedBall_iff_norm] at hz ⊢
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ0.le] at hz
    have h1 : ρ * z - c i = ρ * (z - c i / ρ) := by
      rw [mul_sub, mul_div_cancel₀ _ hρ']
    rw [h1, hμn]
    calc ρ * ‖z - c i / ρ‖ ≤ ρ * (3 * (‖a i‖ / ρ)) := by gcongr
      _ = 3 * ‖a i‖ := by field_simp
  have hhole' (i : ι) (w : ℂ) : ρ * (c i / ρ + a i / ρ * w) = c i + a i * w := by
    field_simp
  -- the labels at the unit circle
  have hcircle {z : ℂ} (hz : ‖z‖ = 1) :
      F' (ρ * z) = o - ∑ l, if (p l).arg < z.arg then V l else 0 := by
    have h1 : ‖ρ * z‖ = ρ := by rw [hμn, hz, mul_one]
    have h2 : W (ρ * z) = ρ * z := by
      simp only [hW, h1, hχ0, sub_zero, one_mul]
      have h3 : Complex.exp ((Real.pi / 2 : ℝ) * Complex.I) = Complex.I := by
        push_cast
        exact Complex.exp_pi_div_two_mul_I
      rw [h3, div_mul_cancel₀ _ Complex.I_ne_zero]
    have h3 (l) : κ l ρ = (p l).arg := by
      simp only [hκ, bentAngle, hχ0]
      ring
    rw [hFΦ (by linarith)]
    simp only [hΦ, h2, polarSum, h1, h3, Complex.arg_real_mul _ hρ0]
  have hbase : ∀ᶠ ε : ℝ in 𝓝[>] 0, F' (ρ * -Complex.exp (ε * Complex.I)) = o := by
    have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ l, ε - Real.pi < (p l).arg := by
      refine Filter.eventually_all.2 fun l => ?_
      filter_upwards [Ioo_mem_nhdsGT (show 0 < (p l).arg + Real.pi by
        linarith [Complex.neg_pi_lt_arg (p l)])] with ε hε
      linarith [hε.2]
    filter_upwards [h1, Ioo_mem_nhdsGT Real.pi_pos] with ε h2 h3
    have h4 : -Complex.exp (ε * Complex.I) = Complex.exp ((ε - Real.pi : ℝ) * Complex.I) := by
      push_cast
      rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_neg, div_one]
    rw [hcircle (by rw [norm_neg, Complex.norm_exp_ofReal_mul_I]), h4, Complex.arg_exp_mul_I,
      (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith [h3.1], by linarith [h3.2, Real.pi_pos]⟩,
      Finset.sum_eq_zero fun l _ => if_neg (h2 l).not_gt, sub_zero]
  have hin' {i : ι} {w : ℂ} (hw : ‖w‖ ≤ 3) : F' (ρ * (c i / ρ + a i / ρ * w)) =
      F (c i + a i * w) := by
    rw [hhole']
    exact if_pos (by linarith [hhole (i := i) hw])
  refine ⟨fun i => c i / ρ, fun i => a i / ρ, fun e => (fun z : ℂ => ρ * z) ⁻¹' grow D 2 A T e,
    fun z => F' (ρ * z),
    ⟨fun e => by rw [hA.grow_pair], fun e => (hA.isClosed_grow htail e).preimage hμc, fun e => ?_,
    fun e f h1 h2 => (hA.disjoint_grow htail h1 h2).preimage _, fun e z hz hz1 => ?_, fun j => ?_,
    fun i => div_ne_zero (hA.axis_ne i (Finset.mem_univ i)) hρ', fun i z hz => ?_,
    fun i j hij => disjoint_left.2 fun z hz hz' => ?_, fun i w hw => ?_, fun i j => ?_,
    fun e z hz hzC => ?_⟩, fun z hz hzA hzC => ?_, fun j => ?_, hbase, fun i j r hr t ht => ?_,
    fun i h0 w hw => ?_⟩
  · rw [← image_eq_preimage_of_inverse (f := fun w : ℂ => w / ρ)
      (fun w => mul_div_cancel₀ w hρ') fun w => mul_div_cancel_left₀ w hρ']
    exact (hA.isPreconnected_grow htail e).image _ (by fun_prop)
  · have h1 : ‖ρ * z‖ = ρ := by rw [hμn, hz1, mul_one]
    have key (f : ArcEnd ι ks k) (hf : ρ * z ∈ T f) : z ∈ range p := by
      rcases f with j | y
      · exact ⟨j, (mul_left_cancel₀ hρ' ((hTend h1).1 hf)).symm⟩
      · exact hf.elim
    rcases (hout (by linarith)).1 hz with h2 | h2
    exacts [key _ h2, key _ h2]
  · have h1 : ‖ρ * p j‖ = ρ := by rw [hμn, hp, mul_one]
    exact (hout (by linarith)).2 (Or.inl ((hTend h1).2 rfl))
  · have h1 := mem_closedBall_iff_norm.1 (hball hz)
    have h2 := norm_le_norm_add_norm_sub' (ρ * z) (c i)
    rw [hμn] at h2
    rw [mem_ball_zero_iff]
    by_contra! h3
    nlinarith [hsum i]
  · exact disjoint_left.1 (hA.hole_disjoint i (Finset.mem_univ i) j (Finset.mem_univ j) hij)
      (hball hz) (hball hz')
  · simp only [mem_preimage, hhole']
    rw [← hA.spokes i (Finset.mem_univ i) w hw]
    exact exists_congr fun e => hin (by linarith [hhole (i := i) hw])
  · have h1 : ‖2 * markedPoint (ks i) j‖ ≤ 3 := by
      rw [norm_mul, norm_markedPoint, mul_one, RCLike.norm_ofNat]
      norm_num
    rw [mem_preimage, hhole']
    exact (hin (by linarith [hhole (i := i) h1])).2 (hA.mark i (Finset.mem_univ i) j)
  · rcases lt_or_ge ‖ρ * z‖ R₁ with h1 | h1
    · obtain ⟨U, f, hU, hzU, hf, hdf, hfU⟩ := hA.curve e (ρ * z) ((hin h1.le).1 hz) fun i _ => by
        have h2 := hzC i
        have h3 : ρ * z - c i = ρ * (z - c i / ρ) := by rw [mul_sub, mul_div_cancel₀ _ hρ']
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hρ0.le, mul_div_assoc',
          div_lt_iff₀' hρ0] at h2
        rwa [h3, hμn]
      have hfz : DifferentiableAt ℝ f (ρ * z) :=
        (hf.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
      refine ⟨{w | ρ * w ∈ U ∧ ‖ρ * w‖ < R₁}, fun w => f (ρ * w), (hU.preimage hμc).inter
        (isOpen_lt (continuous_norm.comp hμc) continuous_const), ⟨hzU, h1⟩,
        hf.comp (contDiff_const.mul contDiff_id).contDiffOn fun w hw => hw.1, fun h0 => hdf ?_,
        fun h2 => ?_, fun q hq => ?_⟩
      · ext1 v
        rw [← mul_div_cancel₀ v hρ', ← fderiv_const_mul_apply hfz, h0]
        rfl
      · rw [hμn, h2] at h1
        linarith
      · have h2 := Set.ext_iff.1 hfU (ρ * q)
        simp only [mem_inter_iff, hq.1, and_true] at h2
        have h3 : ‖q‖ ≤ 1 := by
          have h4 := hq.2
          rw [hμn] at h4
          by_contra! h5
          nlinarith
        rw [mem_preimage, hin hq.2.le, h2]
        exact ⟨fun h => ⟨h3, h⟩, fun h => h.2⟩
    · have key (f : ArcEnd ι ks k) (hf : ρ * z ∈ T f) (hf' : ρ * z ∉ T (D.pair f))
          (hfe : grow D 2 A T f = grow D 2 A T e) :
          IsNeatAt ((fun z : ℂ => ρ * z) ⁻¹' grow D 2 A T e) z := by
        rcases f with j | y
        · have hκ (w : ℂ) : ρ * w / Complex.I = ρ / Complex.I * w := by ring
          have h2 : |u j| < ‖ρ * z / Complex.I‖ := by
            rw [hφn]
            linarith [hu1 j]
          obtain ⟨U, g, hU, hzU, hg, hdg, hgU⟩ := exists_polarChart (abs_nonneg _) (hθs j) h2 hf.2
          have hgz : DifferentiableAt ℝ g (ρ / Complex.I * z) := by
            rw [← hκ]
            exact (hg.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)
          have hd : fderiv ℝ (fun w => g (ρ / Complex.I * w)) z (z * Complex.I) ≠ 0 := by
            rwa [fderiv_const_mul_apply hgz, ← mul_assoc, ← hκ]
          refine ⟨{w | ρ / Complex.I * w ∈ U ∧ R₀ < ‖ρ * w‖ ∧ ρ * w ∉ T (D.pair (Sum.inl j))},
            fun w => g (ρ / Complex.I * w), (hU.preimage (continuous_const.mul continuous_id)).inter
            ((isOpen_lt continuous_const (continuous_norm.comp hμc)).inter
              ((htail.isClosed _).isOpen_compl.preimage hμc)),
            ⟨hκ z ▸ hzU, by linarith, hf'⟩, hg.comp (contDiff_const.mul contDiff_id).contDiffOn
              fun w hw => hw.1, fun h0 => hd (by rw [h0]; rfl), fun _ => hd, fun q hq => ?_⟩
          have h3 : ρ * q ∈ T (Sum.inl j) ↔ ‖q‖ ≤ 1 ∧ g (ρ / Complex.I * q) = 0 := by
            change (‖ρ * q / Complex.I‖ ∈ Icc (b j) ρ ∧ ρ * q / Complex.I = ‖ρ * q / Complex.I‖ *
              Complex.exp (θ j ‖ρ * q / Complex.I‖ * Complex.I)) ↔ _
            rw [hκ, hgU _ hq.1, ← hκ, hφn, hμn]
            refine and_congr_left fun _ => ⟨fun h => ?_, fun h => ⟨?_, ?_⟩⟩
            · by_contra! h4
              nlinarith [h.2]
            · have h4 := hq.2.1
              rw [hμn] at h4
              linarith [hb3 j]
            · nlinarith
          rw [mem_preimage, ← hfe, hout hq.2.1, ← h3]
          exact ⟨fun h => h.resolve_right hq.2.2, Or.inl⟩
        · exact hf.elim
      have hne {f : ArcEnd ι ks k} (hf : ρ * z ∈ T f) : ρ * z ∉ T (D.pair f) :=
        disjoint_left.1 (htail.disjoint_of_ne (D.pair_ne f).symm) hf
      rcases (hout (by linarith)).1 hz with h2 | h2
      exacts [key e h2 (hne h2) rfl, key _ h2 (hne h2) (hA.grow_pair e)]
  · rcases lt_or_ge ‖ρ * z‖ R₁ with h1 | h1
    · have h2 (e) : ρ * z ∉ A e := fun h => hzA e ((hin h1.le).2 h)
      have h3 := hF.eventually_eq (ρ * z) h2 fun i _ j r hr h => hzC i j r hr (by
        rw [← mul_right_inj' hρ', h, hhole'])
      have h4 : ∀ᶠ y in 𝓝 (ρ * z), ∀ e, y ∉ A e := Filter.eventually_all.2 fun e =>
        (hA.isClosed e).isOpen_compl.mem_nhds (h2 e)
      filter_upwards [hμc.continuousAt.eventually h3, hμc.continuousAt.eventually h4,
        (continuous_norm.comp hμc).continuousAt.eventually_lt_const h1] with y h5 h6 h7
      rw [hFF (le_of_lt h7) h6, hFF h1.le h2, h5]
    · have h2 := hΦ' (z := ρ * z) (by linarith) (by rw [hμn]; nlinarith) fun e h =>
        hzA e ((hout (by linarith)).2 (Or.inl h))
      have h3 : R₀ + 1 < ‖ρ * z‖ := by linarith
      filter_upwards [hμc.continuousAt.eventually h2,
        (continuous_norm.comp hμc).continuousAt.eventually_const_lt h3] with y h5 h6
      rw [hFΦ h6, hFΦ h3, h5]
  · have h1 := ho.apply_outerEnds j
    rcases (Complex.arg_le_pi (p j)).eq_or_lt with h2 | h2
    · have h3 : p j = -1 := by
        have h4 := Complex.norm_mul_exp_arg_mul_I (p j)
        rw [hp, h2, Complex.ofReal_one, one_mul, Complex.exp_pi_mul_I] at h4
        exact h4.symm
      have h4 (l : Fin k) : l ≤ j := by
        by_contra! h4
        exact (Complex.arg_le_pi (p l)).not_gt (h2 ▸ hmono h4)
      rw [Finset.sum_congr rfl fun l _ => if_pos (h4 l), hV0, sub_zero] at h1
      rw [h1, h3]
      simpa only [neg_one_mul] using hbase
    · have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ l, j < l → (p j).arg + ε < (p l).arg := by
        refine Filter.eventually_all.2 fun l => ?_
        by_cases h3 : j < l
        · filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (hmono h3))] with ε hε _
          linarith [hε.2]
        · exact Filter.Eventually.of_forall fun _ h4 => absurd h4 h3
      filter_upwards [h3, Ioo_mem_nhdsGT (sub_pos.2 h2)] with ε h4 h5
      have h6 : p j * Complex.exp (ε * Complex.I) =
          Complex.exp (((p j).arg + ε : ℝ) * Complex.I) := by
        have h7 := Complex.norm_mul_exp_arg_mul_I (p j)
        rw [hp, Complex.ofReal_one, one_mul] at h7
        rw [Complex.ofReal_add, add_mul, Complex.exp_add, h7]
      rw [hcircle (by rw [norm_mul, hp, one_mul, Complex.norm_exp_ofReal_mul_I]), h6,
        Complex.arg_exp_mul_I, (toIocMod_eq_self Real.two_pi_pos).2
          ⟨by linarith [h5.1, Complex.neg_pi_lt_arg (p j)], by linarith [h5.2, Real.pi_pos]⟩, h1]
      congr 1
      refine Finset.sum_congr rfl fun l _ => if_congr ⟨fun h7 => ?_, fun h7 => ?_⟩ rfl rfl
      · by_contra! h8
        exact h7.not_gt (h4 l h8)
      · exact (hmono.monotone h7).trans_lt (lt_add_of_pos_right _ h5.1)
  · rw [hin' ((norm_mul_exp hr.1.le _).trans_le hr.2)]
    exact hF.sector i (Finset.mem_univ i) j r hr t ht
  · rw [hin' hw]
    exact hF.bare i (Finset.mem_univ i) h0 w hw

end RefinedNotions
