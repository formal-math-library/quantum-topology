import Canon.Bridge.Proofs.MullerSkein.EdgeNonzero.Tangle
import Canon.Lemmas.Skein.BoundaryOrder
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.SlidDiagram
import Canon.Skein.MullerBasis
import Mathlib.Analysis.Convex.GaugeRescale

/-!
# A slid arc of an irreducible diagram is no trivial arc

Let `V` be an open subset of a triangulated marked surface which contains the interior, the
marked points and the landing pieces, misses a point of every boundary edge and has no two marked
points on one boundary component.  An arc of `V` which cuts off a half-disc through a chart at the
boundary closes up with a segment of the boundary of `V`.  When the arc is a slid arc, that
segment passes no marked point, for it would go around a gap, so it lies in one boundary edge and
the half-disc is one of the kind that `Canon.MarkedSurface.ShiftBoxes.false_of_halfDisc` excludes.

## Main results

* `Canon.MarkedSurface.ShiftBoxes.not_isTrivialArc_slideCurve`.
-/

noncomputable section

open Set Filter Topology Metric
open scoped Manifold ContDiff
open _root_.Skein.HalfPlaneBoundary (bpt bpt_val_zero bpt_val_one eq_bpt bpt_mem_standardHalfDisc
  continuous_bpt)

namespace Canon.MarkedSurface.ShiftBoxes

variable {S : MarkedSurface} (B : ShiftBoxes S)

/-- A path of an edge cannot be split at a marked point into two disjoint pieces which stay on
one side of a point of the edge. -/
lemma false_of_two_sided {T : IdealTriangulation S} {e : Fin T.numEdges} {tQ : ℝ}
    (htQ : tQ ∈ Ioo (0 : ℝ) 1) {σ : ℝ → S.carrier} (hσ : Continuous σ) {c : ℝ}
    (hc : σ c ∈ S.marked) {A A' : Set ℝ} (hcA : c ∈ closure A) (hcA' : c ∈ closure A')
    {φ φ' : ℝ → ℝ} (hφ : MapsTo φ A (Ioo 0 1)) (hφ' : MapsTo φ' A' (Ioo 0 1))
    (hφe : ∀ s ∈ A, (T.edge e).toFun (φ s) = σ s)
    (hφe' : ∀ s ∈ A', (T.edge e).toFun (φ' s) = σ s)
    (hP : IsPreconnected (φ '' A)) (hP' : IsPreconnected (φ' '' A'))
    (hdisj : Disjoint (φ '' A) (φ' '' A')) (hne : A.Nonempty) (hne' : A'.Nonempty)
    (hside : (∀ x ∈ φ '' A ∪ φ' '' A', x ≤ tQ) ∨ ∀ x ∈ φ '' A ∪ φ' '' A', tQ ≤ x) : False := by
  -- a piece inside a compact part of the edge does not come near the marked point
  have hfar : ∀ {A : Set ℝ} {φ : ℝ → ℝ}, c ∈ closure A →
      (∀ s ∈ A, (T.edge e).toFun (φ s) = σ s) →
      ∀ {x y : ℝ}, 0 < x → y < 1 → φ '' A ⊆ Icc x y → False := by
    intro A φ hcA hφe x y hx hy hsub
    have hI : Icc x y ⊆ Ioo (0 : ℝ) 1 := fun z hz => ⟨hx.trans_le hz.1, hz.2.trans_lt hy⟩
    have hK : IsClosed ((T.edge e).toFun '' Icc x y) := (isCompact_Icc.image_of_continuousOn
      ((T.edge e).continuousOn.mono (hI.trans Ioo_subset_Icc_self))).isClosed
    obtain ⟨z, hz, hze⟩ : σ c ∈ (T.edge e).toFun '' Icc x y :=
      closure_minimal (by
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨φ s, hsub ⟨s, hs, rfl⟩, hφe s hs⟩) hK
        (image_closure_subset_closure_image hσ ⟨c, hcA, rfl⟩)
    exact (T.edge e).notMem_marked z (hI hz) (hze ▸ hc)
  obtain ⟨s, hs⟩ := hne
  obtain ⟨s', hs'⟩ := hne'
  have hsep : φ s ≠ φ' s' := fun h =>
    disjoint_left.1 hdisj ⟨s, hs, rfl⟩ ⟨s', hs', h.symm⟩
  have hbelow : ∀ {X Y : Set ℝ} {x y : ℝ}, IsPreconnected X → Disjoint X Y → x ∈ X → y ∈ Y →
      (y < x → ∀ z ∈ X, y ≤ z) ∧ (x < y → ∀ z ∈ X, z ≤ y) := fun {X Y x y} hX hd hx hy =>
    ⟨fun hlt z hz => le_of_not_gt fun h =>
        disjoint_left.1 hd (hX.ordConnected.out hz hx ⟨h.le, hlt.le⟩) hy,
      fun hlt z hz => le_of_not_gt fun h =>
        disjoint_left.1 hd (hX.ordConnected.out hx hz ⟨hlt.le, h.le⟩) hy⟩
  obtain ⟨b1, b2⟩ := hbelow hP hdisj ⟨s, hs, rfl⟩ ⟨s', hs', rfl⟩
  obtain ⟨b1', b2'⟩ := hbelow hP' hdisj.symm ⟨s', hs', rfl⟩ ⟨s, hs, rfl⟩
  rcases hside with h | h <;> rcases hsep.lt_or_gt with hlt | hlt
  · exact hfar hcA' hφe' (hφ hs).1 htQ.2
      fun z hz => ⟨b1' hlt z hz, h z (Or.inr hz)⟩
  · exact hfar hcA hφe (hφ' hs').1 htQ.2 fun z hz => ⟨b1 hlt z hz, h z (Or.inl hz)⟩
  · exact hfar hcA hφe htQ.1 (hφ' hs').2 fun z hz => ⟨h z (Or.inl hz), b2 hlt z hz⟩
  · exact hfar hcA' hφe' htQ.1 (hφ hs).2 fun z hz => ⟨h z (Or.inr hz), b2' hlt z hz⟩

variable {V : TopologicalSpace.Opens S.carrier}

/-- A segment of the boundary of `V` between two different landing points of one marked point
does not pass the marked point. -/
lemma notMem_marked_of_segment (T : IdealTriangulation S)
    (hPV : (S.marked : Set S.carrier) ⊆ V)
    (hcomp : ∀ x y : V, (x : S.carrier) ∈ S.marked → (y : S.carrier) ∈ S.marked →
      connectedComponentIn ((𝓡∂ 2).boundary V) x = connectedComponentIn ((𝓡∂ 2).boundary V) y →
        x = y)
    (htail : ∀ p, ∀ y ∈ Icc (0 : ℝ) (1 / 5), B.tailPath p y ∈ V)
    (hgap : ∀ e, (T.edge e).IsBoundary → ∃ t ∈ Ioo (0 : ℝ) 1, (T.edge e).toFun t ∉ V)
    {σ : ℝ → V} (hσ : Continuous σ) (hinj : InjOn σ (Icc (-1) 1))
    (hσb : ∀ s, σ s ∈ (𝓡∂ 2).boundary V) {p : S.marked} {y₀ y₁ : ℝ}
    (hy₀ : y₀ ∈ Ioc (0 : ℝ) (1 / 5)) (hy₁ : y₁ ∈ Ioc (0 : ℝ) (1 / 5))
    (h₀ : (σ (-1) : S.carrier) = B.tailPath p y₀) (h₁ : (σ 1 : S.carrier) = B.tailPath p y₁)
    {c : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) : (σ c : S.carrier) ∉ S.marked := by
  intro hcm
  have hP2 : Icc (0 : ℝ) (1 / 5) ⊆ Icc (0 : ℝ) 2 := Icc_subset_Icc_right (by norm_num)
  have hcin : c ∈ Ioo (-1 : ℝ) 1 := by
    refine ⟨hc.1.lt_of_ne fun h => ?_, hc.2.lt_of_ne fun h => ?_⟩
    · subst h
      exact B.tailPath_notMem_marked p ⟨hy₀.1, hy₀.2.trans (by norm_num)⟩ (h₀ ▸ hcm)
    · subst h
      exact B.tailPath_notMem_marked p ⟨hy₁.1, hy₁.2.trans (by norm_num)⟩ (h₁ ▸ hcm)
  -- it can only be the marked point itself
  have hcp : (σ c : S.carrier) = p := by
    refine congrArg Subtype.val (hcomp (σ c) ⟨p, hPV p.2⟩ hcm p.2 ?_)
    rw [← B.connectedComponentIn_tailPath htail p (hPV p.2) (Ioc_subset_Icc_self hy₀) h₀]
    refine (connectedComponentIn_eq ?_).symm
    exact (isPreconnected_range hσ).subset_connectedComponentIn ⟨-1, rfl⟩
      (range_subset_iff.2 hσb) ⟨c, rfl⟩
  -- the two sides run in the edge of the landing piece
  obtain ⟨⟨f, k⟩, hb, hmap, -⟩ := B.exists_side_tailPath p T
  set e := T.side f k
  obtain ⟨tQ, htQ, hQ⟩ := hgap e hb
  let σS : ℝ → S.carrier := fun s => σ s
  have hσS : Continuous σS := continuous_subtype_val.comp hσ
  have hpiece : ∀ (A : Set ℝ) (a y : ℝ), A ⊆ Icc (-1) 1 → IsPreconnected A → a ∈ A → c ∉ A →
      y ∈ Ioc (0 : ℝ) (1 / 5) → σS a = B.tailPath p y → MapsTo σS A (T.edge e).inner := by
    intro A a y hA hAc ha hcA hy hya
    obtain ⟨i, hi, -⟩ := T.exists_inner_subset_of_isPreconnected (C := σS '' A)
      ⟨σS a, a, ha, rfl⟩ (hAc.image _ hσS.continuousOn)
      (by rintro _ ⟨s, -, rfl⟩; exact (mem_boundary_opens _).1 (hσb s))
      (by
        rintro _ ⟨s, hs, rfl⟩ hm
        refine hcA ((hinj (hA hs) hc (Subtype.ext ?_)) ▸ hs)
        refine (congrArg Subtype.val (hcomp (σ s) (σ c) hm hcm ?_) :)
        refine (connectedComponentIn_eq ?_).symm
        exact (isPreconnected_range hσ).subset_connectedComponentIn ⟨c, rfl⟩
          (range_subset_iff.2 hσb) ⟨s, rfl⟩)
    obtain rfl : i = e := by
      by_contra hne
      exact (T.edge_disjoint hne).notMem_of_mem_left (hi ⟨a, ha, rfl⟩)
        (hya ▸ hmap ⟨hy.1, hy.2.trans (by norm_num)⟩)
    exact fun s hs => hi ⟨s, hs, rfl⟩
  have hm₀ := hpiece (Ico (-1) c) (-1) y₀ (fun s hs => ⟨hs.1, hs.2.le.trans hc.2⟩)
    isPreconnected_Ico ⟨le_rfl, hcin.1⟩ (fun h => lt_irrefl _ h.2) hy₀ h₀
  have hm₁ := hpiece (Ioc c 1) 1 y₁ (fun s hs => ⟨hc.1.trans hs.1.le, hs.2⟩)
    isPreconnected_Ioc ⟨hcin.2, le_rfl⟩ (fun h => lt_irrefl _ h.1) hy₁ h₁
  obtain ⟨φ₀, hφ₀, hφ₀m, hφ₀e⟩ := (T.edge e).exists_parameter hσS.continuousOn hm₀
  obtain ⟨φ₁, hφ₁, hφ₁m, hφ₁e⟩ := (T.edge e).exists_parameter hσS.continuousOn hm₁
  obtain ⟨τ, hτ, hτm, hτe⟩ := (T.edge e).exists_parameter (A := Ioc 0 (1 / 5))
    ((B.continuousOn_tailPath p).mono (Ioc_subset_Icc_self.trans hP2))
    fun y hy => hmap ⟨hy.1, hy.2.trans (by norm_num)⟩
  set W := φ₀ '' Ico (-1) c ∪ τ '' Ioc 0 (1 / 5) ∪ φ₁ '' Ioc c 1
  have hW : IsPreconnected W := by
    have e₀ : φ₀ (-1) = τ y₀ := (T.edge e).injOn (hφ₀m ⟨le_rfl, hcin.1⟩) (hτm hy₀)
      ((hφ₀e _ ⟨le_rfl, hcin.1⟩).trans (h₀.trans (hτe _ hy₀).symm))
    have e₁ : φ₁ 1 = τ y₁ := (T.edge e).injOn (hφ₁m ⟨hcin.2, le_rfl⟩) (hτm hy₁)
      ((hφ₁e _ ⟨hcin.2, le_rfl⟩).trans (h₁.trans (hτe _ hy₁).symm))
    refine IsPreconnected.union (τ y₁) (Or.inr ⟨y₁, hy₁, rfl⟩) ⟨1, ⟨hcin.2, le_rfl⟩, e₁⟩ ?_
      (isPreconnected_Ioc.image _ hφ₁)
    exact IsPreconnected.union (τ y₀) ⟨-1, ⟨le_rfl, hcin.1⟩, e₀⟩ ⟨y₀, hy₀, rfl⟩
      (isPreconnected_Ico.image _ hφ₀) (isPreconnected_Ioc.image _ hτ)
  have hWQ : tQ ∉ W := by
    rintro ((⟨s, hs, h⟩ | ⟨y, hy, h⟩) | ⟨s, hs, h⟩)
    · exact hQ (h ▸ (hφ₀e s hs).symm ▸ (σ s).2)
    · exact hQ (h ▸ (hτe y hy).symm ▸ htail p y (Ioc_subset_Icc_self hy))
    · exact hQ (h ▸ (hφ₁e s hs).symm ▸ (σ s).2)
  have hside : (∀ x ∈ W, x ≤ tQ) ∨ ∀ x ∈ W, tQ ≤ x := by
    by_contra! hh
    obtain ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩ := hh
    exact hWQ (hW.ordConnected.out hy hx ⟨hy'.le, hx'.le⟩)
  refine false_of_two_sided htQ hσS hcm (A := Ico (-1) c) (A' := Ioc c 1) ?_ ?_ hφ₀m hφ₁m
    hφ₀e hφ₁e (isPreconnected_Ico.image _ hφ₀) (isPreconnected_Ioc.image _ hφ₁) ?_
    ⟨-1, le_rfl, hcin.1⟩ ⟨1, hcin.2, le_rfl⟩ ?_
  · rw [closure_Ico hcin.1.ne]
    exact ⟨hc.1, le_rfl⟩
  · rw [closure_Ioc hcin.2.ne]
    exact ⟨le_rfl, hc.2⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨s, hs, rfl⟩ ⟨s', hs', h⟩
    have := hinj ⟨hs.1, hs.2.le.trans hc.2⟩ ⟨hc.1.trans hs'.1.le, hs'.2⟩ (Subtype.ext
      ((hφ₀e s hs).symm.trans ((congrArg (T.edge e).toFun h.symm).trans (hφ₁e s' hs'))))
    exact absurd hs.2 (not_lt.2 (this ▸ hs'.1.le))
  · rcases hside with h | h
    · exact .inl fun x hx => h x (hx.imp (fun h => Or.inl h) id)
    · exact .inr fun x hx => h x (hx.imp (fun h => Or.inl h) id)

/-- The region between the standard curve and the boundary line, in the complex plane. -/
private def capSet : Set ℂ := {z | 0 ≤ z.re ∧ 4 * z.re ≤ 1 - z.im ^ 2}

private lemma exists_homeomorph_capSet : ∃ h : ℂ ≃ₜ ℂ, h '' closedBall 0 1 = capSet ∧
    h '' sphere 0 1 = {z | z ∈ capSet ∧ (z.re = 0 ∨ 4 * z.re = 1 - z.im ^ 2)} ∧
    h '' ball 0 1 = {z | 0 < z.re ∧ 4 * z.re < 1 - z.im ^ 2} := by
  have hclosed : IsClosed capSet :=
    (isClosed_le continuous_const Complex.continuous_re).inter
      (isClosed_le (continuous_const.mul Complex.continuous_re)
        (continuous_const.sub (Complex.continuous_im.pow 2)))
  have hopen : IsOpen {z : ℂ | 0 < z.re ∧ 4 * z.re < 1 - z.im ^ 2} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt (continuous_const.mul Complex.continuous_re)
        (continuous_const.sub (Complex.continuous_im.pow 2)))
  have hint : _root_.interior capSet = {z : ℂ | 0 < z.re ∧ 4 * z.re < 1 - z.im ^ 2} := by
    refine subset_antisymm (fun z hz => ?_)
      (interior_maximal (fun z hz => (⟨hz.1.le, hz.2.le⟩ : z ∈ capSet)) hopen)
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
    have hnorm : ∀ a : ℝ, |a| = ε / 2 → z + (a : ℂ) ∈ capSet := fun a ha => hb (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, ha]
      linarith)
    have h1 := (hnorm (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)])).1
    have h2 := (hnorm (ε / 2) (abs_of_pos (half_pos hε))).2
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      add_zero] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hconv : Convex ℝ capSet := by
    intro z hz w hw a b ha hb hab
    refine ⟨by simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]; nlinarith [hz.1, hw.1], ?_⟩
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    obtain rfl : b = 1 - a := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hz.2 ha, mul_le_mul_of_nonneg_left hw.2 hb,
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (z.im - w.im))]
  have hne : (_root_.interior capSet).Nonempty := ⟨((1 / 8 : ℝ) : ℂ), by
    rw [hint]
    constructor <;> norm_num [Complex.ofReal_re, Complex.ofReal_im]⟩
  have hbdd : Bornology.IsBounded capSet := by
    refine (isBounded_closedBall (x := (0 : ℂ)) (r := 2)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    have him : |z.im| ≤ 1 := abs_le.2 ⟨by nlinarith [hz.1, hz.2], by nlinarith [hz.1, hz.2]⟩
    rw [abs_of_nonneg hz.1]
    nlinarith [hz.2, sq_nonneg z.im]
  obtain ⟨g, hgi, hgc, hgf⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne hbdd
  refine ⟨g.symm, ?_, ?_, ?_⟩
  · rw [← hgc, show ∀ A : Set ℂ, g.symm '' (g '' A) = A from g.toEquiv.symm_image_image,
        hclosed.closure_eq]
  · rw [← hgf, show ∀ A : Set ℂ, g.symm '' (g '' A) = A from g.toEquiv.symm_image_image, frontier,
        hclosed.closure_eq, hint]
    ext z
    constructor
    · rintro ⟨hz, hz'⟩
      refine ⟨hz, ?_⟩
      by_contra! h
      exact hz' ⟨lt_of_le_of_ne hz.1 h.1.symm, lt_of_le_of_ne hz.2 h.2⟩
    · rintro ⟨hz, h⟩
      refine ⟨hz, fun hz' => ?_⟩
      rcases h with h | h
      exacts [hz'.1.ne h.symm, hz'.2.ne h]
  · rw [← hgi, show ∀ A : Set ℂ, g.symm '' (g '' A) = A from g.toEquiv.symm_image_image, hint]

/-- The point of the half-plane with the coordinates of a complex number, moved to the right if
necessary. -/
private def halfPoint (z : ℂ) : EuclideanHalfSpace 2 :=
  ⟨!₂[max z.re 0, z.im], by simp⟩

private lemma continuous_halfPoint : Continuous halfPoint :=
  Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)) _

/-- **A slid arc of an irreducible diagram is no trivial arc.** -/
theorem not_isTrivialArc_slideCurve (T : IdealTriangulation S)
    (hPV : (S.marked : Set S.carrier) ⊆ V)
    (hcomp : ∀ x y : V, (x : S.carrier) ∈ S.marked → (y : S.carrier) ∈ S.marked →
      connectedComponentIn ((𝓡∂ 2).boundary V) x = connectedComponentIn ((𝓡∂ 2).boundary V) y →
        x = y)
    (htail : ∀ p, ∀ y ∈ Icc (0 : ℝ) (1 / 5), B.tailPath p y ∈ V)
    (hgap : ∀ e, (T.edge e).IsBoundary → ∃ t ∈ Ioo (0 : ℝ) 1, (T.edge e).toFun t ∉ V)
    {G : CurveDiagram S} (hG : G.IsIrreducible) {i : Fin G.numCurves} (hi : G.isArc i = true)
    {γ : ℝ → V} (hγ : ∀ t ∈ Icc (0 : ℝ) 1, (γ t : S.carrier) = B.slideCurve G i t) :
    ¬ _root_.Skein.IsTrivialArc (𝓡∂ 2) (γ '' Icc 0 1) := by
  rintro ⟨ψ, hψc, hψi, hψb, hψD⟩
  let σ : ℝ → V := fun s => ψ (bpt s)
  have hσc : Continuous σ := hψc.comp continuous_bpt
  have hσb : ∀ s, σ s ∈ (𝓡∂ 2).boundary V := fun s =>
    (hψb _).2 (bpt_val_zero s)
  have hbd : ∀ s ∈ Icc (-1 : ℝ) 1,
      bpt s ∈ _root_.Skein.standardHalfDisc := fun s hs =>
    bpt_mem_standardHalfDisc
      ((abs_le.2 hs).trans (by norm_num))
  have hσi : InjOn σ (Icc (-1) 1) := fun s hs s' hs' h => by
    simpa [bpt_val_one] using
      congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) (hψi (hbd s hs) (hbd s' hs') h)
  have hpd : paramDomain (G.isArc i) = Icc 0 1 := by rw [hi]; rfl
  -- the ends of the arc are the ends of the segment
  have hγb : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ (𝓡∂ 2).boundary V ↔ ∃ b, endParam b = t := by
    intro t ht
    rw [mem_boundary_opens, hγ t ht]
    constructor
    · intro h
      rcases mem_innerDomain_or_eq_endParam (hpd.symm ▸ ht : t ∈ paramDomain (G.isArc i)) with
        h' | ⟨-, b, rfl⟩
      · exact absurd h (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1
          (B.slideCurve_interior G h'))
      · exact ⟨b, rfl⟩
    · rintro ⟨b, rfl⟩
      rw [B.slideCurve_end G hi]
      exact B.edgePlace_mem_boundary _ _
  have hends : ({B.slideCurve G i (endParam false), B.slideCurve G i (endParam true)} :
      Set S.carrier) = {(σ (-1) : S.carrier), (σ 1 : S.carrier)} := by
    ext y
    constructor
    · intro hy
      obtain ⟨b, rfl⟩ : ∃ b, y = B.slideCurve G i (endParam b) := by
        rcases hy with rfl | rfl
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
      have hbI : endParam b ∈ Icc (0 : ℝ) 1 := by cases b <;> simp [endParam]
      obtain ⟨x, hx, hxe⟩ := hψD.symm ▸ mem_image_of_mem γ hbI
      have hx0 := (hψb x).1 (hxe ▸ (hγb _ hbI).2 ⟨b, rfl⟩)
      have hx1 : x.1 1 ^ 2 = 1 := by
        have : 4 * x.1 0 = 1 - x.1 1 ^ 2 := hx
        rw [hx0] at this
        linarith
      rw [← hγ _ hbI, ← hxe, eq_bpt hx0]
      rcases sq_eq_one_iff.1 hx1 with h | h <;> rw [h]
      exacts [Or.inr rfl, Or.inl rfl]
    · intro hy
      obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, s ^ 2 = 1 ∧ y = (σ s : S.carrier) := by
        rcases hy with rfl | rfl
        exacts [⟨-1, by norm_num, rfl⟩, ⟨1, by norm_num, rfl⟩]
      have hcor : bpt s ∈ _root_.Skein.cornerCurve := by
        show 4 * _ = 1 - _
        rw [bpt_val_zero,
          bpt_val_one, hs]
        norm_num
      obtain ⟨t, ht, hte⟩ := hψD ▸ mem_image_of_mem ψ hcor
      obtain ⟨b, rfl⟩ := (hγb t ht).1 (hte ▸ hσb s)
      rw [show σ s = γ (endParam b) from hte.symm, hγ _ ht]
      cases b <;> simp
  -- both ends land at one marked point and the segment passes no marked point
  have hend : ∀ s : ℝ, (σ s : S.carrier) ∈
      ({(σ (-1) : S.carrier), (σ 1 : S.carrier)} : Set S.carrier) →
      ∃ b : Bool, ∃ y ∈ Ioc (0 : ℝ) (1 / 5), (σ s : S.carrier) =
        B.tailPath ⟨_, G.isTransverse.end_mem_marked hi b⟩ y := by
    intro s hs
    rw [← hends] at hs
    have key : ∀ b : Bool, ∃ y ∈ Ioc (0 : ℝ) (1 / 5), B.slideCurve G i (endParam b) =
        B.tailPath ⟨_, G.isTransverse.end_mem_marked hi b⟩ y := fun b => by
      refine ⟨B.endCoord ⟨_, G.isTransverse.end_mem_marked hi b⟩ (endVelocity S (G.curve i) b),
        ⟨(Skein.Shift.shiftAngle_mem _).1, (Skein.Shift.shiftAngle_mem _).2.le⟩, ?_⟩
      rw [B.slideCurve_end G hi]
      rfl
    rcases hs with hs | hs
    · obtain ⟨y, hy, hye⟩ := key false
      exact ⟨false, y, hy, hs.trans hye⟩
    · obtain ⟨y, hy, hye⟩ := key true
      exact ⟨true, y, hy, hs.trans hye⟩
  obtain ⟨b₀, y₀, hy₀, h₀⟩ := hend (-1) (Or.inl rfl)
  obtain ⟨b₁, y₁, hy₁, h₁⟩ := hend 1 (Or.inr rfl)
  set p : S.marked := ⟨_, G.isTransverse.end_mem_marked hi b₀⟩
  have hC := (isPreconnected_range hσc).subset_connectedComponentIn ⟨-1, rfl⟩
    (range_subset_iff.2 hσb) ⟨1, rfl⟩
  obtain hp : (⟨_, G.isTransverse.end_mem_marked hi b₁⟩ : S.marked) = p := by
    refine Subtype.ext (congrArg Subtype.val (hcomp
      ⟨_, hPV (G.isTransverse.end_mem_marked hi b₁)⟩ ⟨_, hPV p.2⟩
      (G.isTransverse.end_mem_marked hi b₁) p.2 ?_) :)
    rw [← B.connectedComponentIn_tailPath htail _ _ (Ioc_subset_Icc_self hy₁) h₁,
      ← B.connectedComponentIn_tailPath htail _ _ (Ioc_subset_Icc_self hy₀) h₀,
      connectedComponentIn_eq hC]
  rw [hp] at h₁
  have hfree : ∀ c ∈ Icc (-1 : ℝ) 1, (σ c : S.carrier) ∉ S.marked := fun c hc =>
    B.notMem_marked_of_segment T hPV hcomp htail hgap hσc hσi hσb hy₀ hy₁ h₀ h₁ hc
  let σS : ℝ → S.carrier := fun s => σ s
  have hσS : Continuous σS := continuous_subtype_val.comp hσc
  obtain ⟨e, he, heb⟩ := T.exists_inner_subset_of_isPreconnected (C := σS '' Icc (-1) 1)
    ⟨σS 0, 0, by norm_num, rfl⟩ (isPreconnected_Icc.image _ hσS.continuousOn)
    (by rintro _ ⟨s, -, rfl⟩; exact (mem_boundary_opens _).1 (hσb s))
    (by rintro _ ⟨s, hs, rfl⟩; exact hfree s hs)
  -- the half-disc
  obtain ⟨g, hgK, hgS, hgB⟩ := exists_homeomorph_capSet
  have hmem : ∀ z ∈ closedBall (0 : ℂ) 1, g z ∈ capSet := fun z hz => hgK ▸ ⟨z, hz, rfl⟩
  have hdisc : ∀ z ∈ capSet, halfPoint z ∈ _root_.Skein.standardHalfDisc := by
    intro z hz k
    have him : |z.im| ≤ 1 := abs_le.2 ⟨by nlinarith [hz.1, hz.2], by nlinarith [hz.1, hz.2]⟩
    fin_cases k
    · show |max z.re 0| ≤ 3
      rw [max_eq_left hz.1, abs_of_nonneg hz.1]
      nlinarith [hz.2, sq_nonneg z.im]
    · show |z.im| ≤ 3
      linarith
  refine B.false_of_halfDisc hG hi heb
    (g := fun z => (ψ (halfPoint (g z)) : S.carrier))
    ((continuous_subtype_val.comp (hψc.comp
      (continuous_halfPoint.comp g.continuous))).continuousOn)
    ?_ (σ := σS) (a := -1) (b := 1) (by norm_num) hσS.continuousOn
    (fun s hs s' hs' h => hσi hs hs' (Subtype.ext h)) he hends ?_ ?_
  · intro z hz w hw h
    have h' := hψi (hdisc _ (hmem z hz)) (hdisc _ (hmem w hw)) (Subtype.ext h)
    refine g.injective (Complex.ext ?_ ?_)
    · have := congrArg (fun x : EuclideanHalfSpace 2 => x.1 0) h'
      simpa [halfPoint, max_eq_left (hmem z hz).1, max_eq_left (hmem w hw).1] using this
    · simpa [halfPoint] using congrArg (fun x : EuclideanHalfSpace 2 => x.1 1) h'
  · rw [show (fun z => (ψ (halfPoint (g z)) : S.carrier)) '' sphere 0 1 =
        (fun z => (ψ (halfPoint z) : S.carrier)) '' (g '' sphere 0 1) from
            (image_image (fun z => (ψ (halfPoint z) : S.carrier)) g _).symm,
      hgS, hpd]
    ext y
    constructor
    · rintro ⟨z, ⟨hz, hz0 | hz1⟩, rfl⟩
      · refine Or.inr ⟨z.im, ?_, ?_⟩
        · have := hz.2
          rw [hz0] at this
          exact ⟨by nlinarith, by nlinarith⟩
        · show (ψ _ : S.carrier) = ψ _
          congr 3
          exact (Subtype.ext (by ext k; fin_cases k <;> simp [halfPoint, hz0,
            bpt]))
      · obtain ⟨t, ht, hte⟩ := hψD ▸ mem_image_of_mem ψ
          (show halfPoint z ∈ _root_.Skein.cornerCurve by
            show 4 * max z.re 0 = 1 - z.im ^ 2
            rw [max_eq_left hz.1, hz1])
        exact Or.inl ⟨t, ht, by rw [← hγ t ht, hte]⟩
    · rintro (⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩)
      · obtain ⟨x, hx, hxe⟩ := hψD.symm ▸ mem_image_of_mem γ ht
        have hx' : 4 * x.1 0 = 1 - x.1 1 ^ 2 := hx
        refine ⟨⟨x.1 0, x.1 1⟩, ⟨⟨x.2, hx'.le⟩, Or.inr hx'⟩, ?_⟩
        rw [← hγ t ht, ← hxe]
        show (ψ _ : S.carrier) = ψ x
        congr 3
        exact Subtype.ext (by ext k; fin_cases k <;> simp [halfPoint, x.2])
      · refine ⟨⟨0, s⟩, ⟨⟨le_rfl, ?_⟩, Or.inl rfl⟩, ?_⟩
        · show 4 * 0 ≤ 1 - s ^ 2
          nlinarith [hs.1, hs.2]
        · show (ψ _ : S.carrier) = ψ _
          congr 3
          exact (Subtype.ext (by ext k; fin_cases k <;> simp [halfPoint,
            bpt]))
  · rintro _ ⟨z, hz, rfl⟩ hb
    have hz' : 0 < (g z).re := (hgB.subset (mem_image_of_mem g hz)).1
    have := (hψb _).1 ((mem_boundary_opens _).2 hb)
    simp [halfPoint] at this
    linarith

end Canon.MarkedSurface.ShiftBoxes

end
