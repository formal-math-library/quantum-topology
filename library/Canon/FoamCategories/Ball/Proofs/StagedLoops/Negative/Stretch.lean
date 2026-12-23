/-
Regular stretches of positions of folds.
-/
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Chain
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Negative.States
import Canon.FoamCategories.Ball.Proofs.StagedLoops.Regular

/-!
# Regular stretches of positions of folds

A position whose difference has simple zeros is regular while the moving run is upright at an
abscissa that is no zero.  A zero that is alone in an interval lies under a crossing, whose
parameter follows it continuously.  So along a segment of regular positions the steps carry the
crossings at such zeros and those outside the disc.

## Main definitions

* `FloerLinks.Sweep.zeroIn`: the zero in an interval.
* `FloerLinks.Sweep.rootMark`: the mark at such a zero.

## Main results

* `FloerLinks.Sweep.IsBendFrame.isBoxRegular_upright`,
  `FloerLinks.Sweep.IsBendFrame.isBoxRegular_middle`: **regular positions**.
* `FloerLinks.Sweep.IsBentFamily.isCarriedBetween_segment`: **their segments are carried**.
-/

noncomputable section

open FoamCat FoamCat.DrawingCode Knot Set Filter
open Diagram (PlaneDiagram vertProj)
open FloerLinks.MoveStep (InArcs)
open scoped Manifold ContDiff Topology

namespace FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- Space. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The positions. -/
private abbrev Position : Type := (Fin 5 → ℝ) × ℝ × ℝ

/-- The function has one zero in the interval. -/
def HasOneZeroIn (G : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ r ∈ Icc a b, ∀ z ∈ Icc a b, G z = 0 ↔ z = r

/-- The least zero in the interval. -/
def zeroIn (G : ℝ → ℝ) (a b : ℝ) : ℝ :=
  sInf {x | x ∈ Icc a b ∧ G x = 0}

/-- The only zero is the least. -/
theorem zeroIn_eq {G : ℝ → ℝ} {a b r : ℝ} (hr : r ∈ Icc a b)
    (h : ∀ z ∈ Icc a b, G z = 0 ↔ z = r) : zeroIn G a b = r := by
  have : {x | x ∈ Icc a b ∧ G x = 0} = {r} := by
    ext z
    exact ⟨fun hz => (h z hz.1).1 hz.2, fun hz => hz ▸ ⟨hr, (h r hr).2 rfl⟩⟩
  rw [zeroIn, this, csInf_singleton]

/-- It is in the interval and a zero, and any other is it. -/
theorem HasOneZeroIn.spec {G : ℝ → ℝ} {a b : ℝ} (h : HasOneZeroIn G a b) :
    zeroIn G a b ∈ Icc a b ∧ G (zeroIn G a b) = 0 ∧
      ∀ z ∈ Icc a b, G z = 0 ↔ z = zeroIn G a b := by
  obtain ⟨r, hr, h⟩ := h
  rw [zeroIn_eq hr h]
  exact ⟨hr, (h r hr).2 rfl, h⟩

/-- The parameter of an abscissa on a standing run. -/
def runParam (lo hi : Fin 3 → ℝ) (pos : Fin 3 → ℝ → ℝ) (q : Fin 3) (x : ℝ) : ℝ :=
  zeroIn (fun θ => pos q θ - x) (lo q) (hi q)

/-- The mark at the zero of the bent difference in an interval. -/
def rootMark {n : ℕ} (I : Fin 3 → Fin n) (lo hi : Fin 3 → ℝ) (pos : Fin 3 → ℝ → ℝ) (d φ : ℝ → ℝ)
    (a b : ℝ) (v : (Fin 5 → ℝ) × ℝ × ℝ) : Fin n × ℝ :=
  (I 0, runParam lo hi pos 0 (zeroIn (bentGap d φ v.1) a b))

namespace IsBendFrame

variable {n : ℕ} {I : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ} {pos : Fin 3 → ℝ → ℝ}
  {β d ψ₀ φ χ : ℝ → ℝ} {Y s : ℝ} (h : IsBendFrame I lo hi pos β d ψ₀ Y s)

include h

/-- **The parameters of the abscissae.** -/
theorem runParam_spec {q : Fin 3} (hq : q ≠ 2) {x : ℝ} (hx : x ∈ Icc (-7 : ℝ) 7) :
    runParam lo hi pos q x ∈ Ioo (lo q) (hi q) ∧ pos q (runParam lo hi pos q x) = x ∧
      ∀ θ ∈ Icc (lo q) (hi q), pos q θ = x → θ = runParam lo hi pos q x := by
  have hc : Continuous (pos q) := (h.smooth_pos q).continuous
  have hm : StrictMonoOn (pos q) (Icc (lo q) (hi q)) :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hc.continuousOn fun θ hθ =>
      h.rise q hq θ (interior_subset hθ)
  obtain ⟨hl, hu⟩ := h.cover q hq
  obtain ⟨θ₀, hθ₀, he⟩ := intermediate_value_Ioo (h.lt q).le hc.continuousOn
    (show x ∈ Ioo (pos q (lo q)) (pos q (hi q)) from ⟨hl.trans_le hx.1, hx.2.trans_lt hu⟩)
  have key : runParam lo hi pos q x = θ₀ := zeroIn_eq (Ioo_subset_Icc_self hθ₀) fun θ hθ =>
    ⟨fun e => hm.injOn hθ (Ioo_subset_Icc_self hθ₀) ((sub_eq_zero.1 e).trans he.symm),
      fun e => sub_eq_zero.2 (e ▸ he)⟩
  rw [key]
  exact ⟨hθ₀, he, fun θ hθ e => hm.injOn hθ (Ioo_subset_Icc_self hθ₀) (e.trans he.symm)⟩

/-- They depend continuously on the abscissa. -/
theorem continuousOn_runParam {q : Fin 3} (hq : q ≠ 2) :
    ContinuousOn (runParam lo hi pos q) (Icc (-7) 7) :=
  continuousOn_of_root_unique
    (f := fun x θ => pos q θ - x)
    (((h.smooth_pos q).continuous.comp continuous_snd).sub continuous_fst)
    (fun _ hx θ hθ => ⟨fun e => (h.runParam_spec hq hx).2.2 θ hθ (sub_eq_zero.1 e),
      fun e => sub_eq_zero.2 (e ▸ (h.runParam_spec hq hx).2.1)⟩)
    fun _ hx => Ioo_subset_Icc_self (h.runParam_spec hq hx).1

/-- **An upright moving run at an abscissa that is no zero** gives a regular position. -/
theorem isBoxRegular_upright (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) {g : Fin 5 → ℝ} {e : ℝ}
    (he : |e| ≤ 11) (hx : 5 / 2 + e ∈ Icc (-8 : ℝ) 9)
    (hsimple : ∀ x, bentGap d φ g x = 0 → deriv (bentGap d φ g) x ≠ 0)
    (hoff : bentGap d φ g (5 / 2 + e) ≠ 0) :
    IsBoxRegular β (bentGap d φ g) (movingGraph ψ₀ χ (e, 0)) (5 / 2 + e) := by
  have hE : movingGraph ψ₀ χ (e, 0) = fun y => 5 / 2 + e * ψ₀ y := funext fun y => by
    simp [movingGraph, saturate_of_abs_le he, saturate_of_abs_le (show |(0 : ℝ)| ≤ 11 by norm_num)]
  refine ⟨hsimple, fun x y hxy hy => ?_, hoff⟩
  rw [hE] at hxy ⊢
  dsimp only at hxy
  obtain ⟨h₀, h₁⟩ := h.band_mem y
  have hx' : x ∈ Icc (-8 : ℝ) 9 := by
    obtain ⟨a₀, a₁⟩ := hx
    rcases le_total 0 e with hp | hp <;> constructor <;> nlinarith
  have hY : |y| ≤ Y := by
    rcases hy with rfl | rfl
    exacts [(h.bound φ hφ g x hx').2, (h.bound φ hφ g x hx').1]
  refine ⟨by rw [hxy, h.band_one y hY, mul_one], ?_⟩
  have hmax : IsLocalMax ψ₀ y :=
    Eventually.of_forall fun z => (h.band_mem z).2.trans_eq (h.band_one y hY).symm
  have hd := (((h.smooth_band.differentiable (by simp)) y).hasDerivAt.const_mul e
    ).const_add (5 / 2 : ℝ)
  rw [hd.deriv, hmax.deriv_eq_zero, mul_zero]

/-- **Near the middle zero the moving run is upright** where it meets the standing ones, if its
bump is one there. -/
theorem isBoxRegular_middle (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (hχs : ContDiff ℝ ∞ χ)
    (hχ : ∀ y, χ y ∈ Icc (0 : ℝ) 1)
    (hχY : ∀ y, Y ≤ |y| → χ y = 0) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hone : ∀ x y, |x| ≤ δ → (y = β x + bentGap d φ ![1, 0, 0, 0, 0] x ∨ y = β x) →
      χ y = 1 ∧ deriv χ y = 0)
    (hsimple : ∀ x, bentGap d φ ![1, 0, 0, 0, 0] x = 0 →
      deriv (bentGap d φ ![1, 0, 0, 0, 0]) x ≠ 0)
    {a b : ℝ} (ha : |a| ≤ δ) (hab : |a + b| ≤ δ)
    (hoff : bentGap d φ ![1, 0, 0, 0, 0] (a + b) ≠ 0) :
    IsBoxRegular β (bentGap d φ ![1, 0, 0, 0, 0]) (movingGraph ψ₀ χ (a - 5 / 2, b)) (a + b) := by
  obtain ⟨ha₀, ha₁⟩ := abs_le.1 ha
  obtain ⟨hab₀, hab₁⟩ := abs_le.1 hab
  have hE : movingGraph ψ₀ χ (a - 5 / 2, b) = fun y => 5 / 2 + (a - 5 / 2) * ψ₀ y + b * χ y :=
    funext fun y => by
      simp [movingGraph, saturate_of_abs_le (show |a - 5 / 2| ≤ 11 from
        abs_le.2 ⟨by linarith, by linarith⟩),
        saturate_of_abs_le (show |b| ≤ 11 from abs_le.2 ⟨by linarith, by linarith⟩)]
  refine ⟨hsimple, fun x y hxy hy => ?_, hoff⟩
  rw [hE] at hxy ⊢
  dsimp only at hxy
  obtain ⟨hp₀, hp₁⟩ := h.band_mem y
  obtain ⟨hc₀, hc₁⟩ := hχ y
  have hY : |y| ≤ Y := by
    by_contra hY
    rw [hχY y (not_le.1 hY).le, mul_zero, add_zero] at hxy
    have hx : x ∈ Icc (-8 : ℝ) 9 := by constructor <;> nlinarith
    rcases hy with rfl | rfl
    exacts [hY (h.bound φ hφ ![1, 0, 0, 0, 0] x hx).2, hY (h.bound φ hφ ![1, 0, 0, 0, 0] x hx).1]
  have hone₀ := h.band_one y hY
  have hx : |x| ≤ δ := by
    rw [hone₀] at hxy
    rw [abs_le]
    constructor <;> nlinarith
  obtain ⟨hc, hc'⟩ := hone x y hx hy
  refine ⟨by rw [hxy, hone₀, hc]; ring, ?_⟩
  have hmax : IsLocalMax ψ₀ y :=
    Eventually.of_forall fun z => (h.band_mem z).2.trans_eq hone₀.symm
  have hd := (((h.smooth_band.differentiable (by simp)) y).hasDerivAt.const_mul (a - 5 / 2)
    ).const_add (5 / 2 : ℝ)
  rw [hmax.deriv_eq_zero, mul_zero] at hd
  have := (hd.add (((hχs.differentiable (by simp)) y).hasDerivAt.const_mul b)).deriv
  rw [hc', mul_zero, add_zero] at this
  exact this

end IsBendFrame

namespace IsBentFamily

variable {n : ℕ} {Q : Position → Link (𝓡 3) Space n} {I : Fin 3 → Fin n} {lo hi : Fin 3 → ℝ}
  {pos : Fin 3 → ℝ → ℝ} {ctr : Plane} {R : ℝ} {T : Plane ≃L[ℝ] ℝ × ℝ} {o : Plane}
  {β d ψ₀ φ χ : ℝ → ℝ} {Y s : ℝ}
  (hB : IsBentFamily Q I lo hi pos ctr R T o β d ψ₀ φ χ s)
  (h : IsBendFrame I lo hi pos β d ψ₀ Y s)

include hB h

/-- **Zeros lie under crossings**, over their points of the base. -/
theorem isDouble_root (v : Position) {x : ℝ} (hx : x ∈ Icc (-7 : ℝ) 7)
    (hz : bentGap d φ v.1 x = 0) :
    IsDouble (Q v) (Q v (I 0) (runParam lo hi pos 0 x)) ∧
      vertProj (Q v (I 0) (runParam lo hi pos 0 x)) = o + T.symm (x, β x) ∧
      vertProj (Q v (I 1) (runParam lo hi pos 1 x)) = o + T.symm (x, β x) := by
  obtain ⟨hm₀, hp₀, -⟩ := h.runParam_spec (q := 0) (by decide) hx
  obtain ⟨hm₁, hp₁, -⟩ := h.runParam_spec (q := 1) (by decide) hx
  have e₀ := (hB.abscissa v 0 (by decide) _ (Ioo_subset_Icc_self hm₀)).trans hp₀
  have e₁ := (hB.abscissa v 1 (by decide) _ (Ioo_subset_Icc_self hm₁)).trans hp₁
  have y₀ := hB.box.upper v _ (Ioo_subset_Icc_self hm₀)
  have y₁ := hB.box.lower v _ (Ioo_subset_Icc_self hm₁)
  rw [e₀] at y₀
  rw [e₁] at y₁
  rw [hz, add_zero] at y₀
  refine ⟨(hB.box.isDouble_zero (v := v) (Ioo_subset_Icc_self hm₀) (Ioo_subset_Icc_self hm₁)
    (e₀.trans e₁.symm) (by rw [e₀]; exact hz)).1, ?_, ?_⟩
  · rw [← sub_eq_iff_eq_add', ← T.symm_apply_apply (vertProj _ - o)]
    exact congrArg T.symm (Prod.ext e₀ y₀)
  · rw [← sub_eq_iff_eq_add', ← T.symm_apply_apply (vertProj _ - o)]
    exact congrArg T.symm (Prod.ext e₁ y₁)

/-- **A segment of regular positions is carried** between marks that stay outside the disc or
follow zeros alone in intervals, and tracked points outside, and there are drawings at both ends
with these places. -/
theorem isCarriedBetween_segment {N : ℕ} {k : Type} [CommRing k] (hN : 2 ≤ N)
    (hφ : ContDiff ℝ ∞ φ)
    {v₀ : Position} (h₀ : ∃ D : PlaneDiagram n, D.IsProjectionOf (Q v₀)) {p q : Position}
    (hreg : ∀ v ∈ segment ℝ p q, ∃ e, IsBoxRegular β (bentGap d φ v.1)
      (movingGraph ψ₀ χ v.2) e)
    {α P : Type*} {M : α → Position → Fin n × ℝ}
    (hM : ∀ x, (∃ c, ¬ InArcs I lo hi (c : Fin n × ℝ).1 c.2 ∧
        IsDouble (Q v₀) (Q v₀ c.1 c.2) ∧ ∀ v ∈ segment ℝ p q, M x v = c) ∨
      ∃ a b, -7 ≤ a ∧ b ≤ 7 ∧ ∀ v ∈ segment ℝ p q,
        HasOneZeroIn (bentGap d φ v.1) a b ∧ M x v = rootMark I lo hi pos d φ a b v)
    {C : P → Fin n × ℝ}
    (hC : ∀ i, ¬ InArcs I lo hi (C i).1 (C i).2 ∧
      ¬ IsDouble (Q v₀) (Q v₀ (C i).1 (C i).2)) :
    IsCarriedBetween N k (Link.Isotopy.alongTo hB.family (rfl : Q p = Q p) (rfl : Q q = Q q))
        (fun x => M x p) (fun x => M x q) C C ∧
      ∀ v ∈ segment ℝ p q, ∃ (a : SameLink.Drawing (Q v)) (m : α → Fin a.diagram.numCrossings)
        (π : P → a.diagram.Piece), IsPlacedAt a m π (fun x => M x v) C := by
  have hproj : ∀ v ∈ segment ℝ p q, ∃ D : PlaneDiagram n, D.IsProjectionOf (Q v) := fun v hv =>
    let ⟨_, he⟩ := hreg v hv
    hB.box.exists_projection (v := v) h₀ he
  have hdouble : ∀ v ∈ segment ℝ p q, ∀ x, IsDouble (Q v) (Q v (M x v).1 (M x v).2) := by
    intro v hv x
    rcases hM x with ⟨c, hc, hd, he⟩ | ⟨a, b, ha, hb, he⟩
    · rw [he v hv]
      exact hB.box.isDouble_static hc v₀ v hd
    · obtain ⟨hz, e⟩ := he v hv
      rw [e]
      obtain ⟨hmem, h0, -⟩ := hz.spec
      exact (hB.isDouble_root h v ⟨ha.trans hmem.1, hmem.2.trans hb⟩ h0).1
  have hfree : ∀ v ∈ segment ℝ p q, ∀ i, ¬ IsDouble (Q v) (Q v (C i).1 (C i).2) := fun v _ i hd =>
    (hC i).2 (hB.box.isDouble_static (hC i).1 v v₀ hd)
  refine ⟨?_, fun v hv => exists_drawing_isPlacedAt (hproj v hv) (hdouble v hv) (hfree v hv)⟩
  let u : ℝ → Position := fun t => p + t • (q - p)
  have hu : MapsTo u (Icc 0 1) (segment ℝ p q) := fun t ht => by
    rw [segment_eq_image']
    exact ⟨t, ht, rfl⟩
  have huc : Continuous u := continuous_const.add (continuous_id.smul continuous_const)
  have hcont : ∀ x, ContinuousOn (fun t => (M x (u t)).2) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, (M x (u t)).1 = (M x p).1 := by
    intro x
    have h0 : p ∈ segment ℝ p q := left_mem_segment ℝ p q
    rcases hM x with ⟨c, -, -, he⟩ | ⟨a, b, ha, hb, he⟩
    · refine ⟨continuousOn_const.congr fun t ht => by rw [he _ (hu ht)], fun t ht => ?_⟩
      rw [he _ (hu ht), he p h0]
    refine ⟨ContinuousOn.congr ?_ fun t ht => by rw [(he _ (hu ht)).2], fun t ht => ?_⟩
    · refine (h.continuousOn_runParam (q := 0) (by decide)).comp ?_ fun t ht =>
        Icc_subset_Icc ha hb (he _ (hu ht)).1.spec.1
      refine continuousOn_of_root_unique (f := fun t x => bentGap d φ (u t).1 x) ?_
        (fun t ht => (he _ (hu ht)).1.spec.2.2) fun t ht => (he _ (hu ht)).1.spec.1
      have hg : Continuous fun w : (Fin 5 → ℝ) × ℝ => bentGap d φ w.1 w.2 :=
        (contDiff_bentGap h.smooth_gap hφ).continuous
      exact hg.comp (((continuous_fst.comp huc).comp continuous_fst).prodMk continuous_snd)
    · rw [(he _ (hu ht)).2, (he p h0).2]
      rfl
  have key := isCarriedBetween_of_regular (k := k) hN
    (Link.IsLinkFamily.comp hB.family (contDiff_const.add (contDiff_id.smul contDiff_const)) :
      Link.IsLinkFamily fun t : ℝ => Q (u t))
    zero_le_one (fun t ht => hproj _ (hu ht)) (A := fun x => (M x p).1)
    (μ := fun x t => (M x (u t)).2) (fun x => (hcont x).1)
    (fun t ht x => by
      rw [← (hcont x).2 t ht]
      exact hdouble _ (hu ht) x)
    (C := fun i => (C i).1) (τ := fun i _ => (C i).2) (fun i => continuousOn_const)
    fun t ht i => hfree _ (hu ht) i
  have e₀ : u 0 = p := by simp [u]
  have e₁ : u 1 = q := by simp [u]
  have hA : ∀ t ∈ Icc (0 : ℝ) 1, (fun x => ((M x p).1, (M x (u t)).2)) = fun x => M x (u t) :=
    fun t ht => funext fun x => Prod.ext ((hcont x).2 t ht).symm rfl
  rw [hA 0 (left_mem_Icc.2 zero_le_one), hA 1 (right_mem_Icc.2 zero_le_one)] at key
  have cast : ∀ {v w : Position} (a₀ : u 0 = v) (a₁ : u 1 = w),
      IsCarriedBetween N k (Link.Isotopy.alongTo
        (Link.IsLinkFamily.comp hB.family (contDiff_const.add (contDiff_id.smul contDiff_const)) :
          Link.IsLinkFamily fun t : ℝ => Q (u t)) (congrArg Q a₀) (congrArg Q a₁))
        (fun x => M x v) (fun x => M x w) C C := by
    intro v w a₀ a₁
    subst a₀ a₁
    exact key
  convert cast e₀ e₁ using 1
  refine Link.Isotopy.eq_of_toFun_eq (funext fun t => ?_)
  simp [Link.Isotopy.alongTo_apply, u]

end IsBentFamily

end FloerLinks.Sweep

end
