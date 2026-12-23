/-
The record of two diagrams on the two sides of a line.
-/
import Canon.BarNatan.PlaneRecord
import Canon.Lemmas.BarNatan.RecordUnion
import Canon.Lemmas.Diagram.PlaneIsotopyLink

/-!
# Plane records side by side

When the diagrams of two frames lie on the two sides of a vertical line, a bounded region of either
is a region of the union, and the two unbounded regions meet in the unbounded region of the union.
So the union of plane records of the two frames is a plane record of the union of the frames.

## Main results

* `BarNatan.OrientedTangleDiagram.IsPlaneRecord.beside`.
-/

open Set Filter Bornology Diagram
open scoped Topology

noncomputable section

namespace BarNatan.OrientedTangleDiagram

/-! ### Regions of the plane -/

/-- A half plane of a coordinate is unbounded. -/
theorem not_isBounded_halfPlane (i : Fin 2) (c : ℝ) :
    ¬ IsBounded {p : (EuclideanSpace ℝ (Fin 2)) | c ≤ p i} ∧ ¬ IsBounded
      {p : (EuclideanSpace ℝ (Fin 2)) | p i ≤ c} := by
  constructor <;> intro h <;> obtain ⟨R, hR⟩ := h.exists_norm_le
  · have h1 := hR (EuclideanSpace.single i (|c| + |R| + 1)) (by
      show c ≤ _; simp; linarith [le_abs_self c, abs_nonneg R])
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
    linarith [le_abs_self R, abs_nonneg c]
  · have h1 := hR (EuclideanSpace.single i (-(|c| + |R| + 1))) (by
      show _ ≤ c; simp; linarith [neg_abs_le c, abs_nonneg R])
    rw [PiLp.norm_single, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)] at h1
    linarith [le_abs_self R, abs_nonneg c]

/-- Far out the complement of a bounded set of the plane is connected. -/
theorem exists_isPreconnected_far {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsBounded K) :
    ∃ O : Set (EuclideanSpace ℝ (Fin 2)), IsPreconnected O ∧ O ⊆ Kᶜ ∧ ∀ H : Set
      (EuclideanSpace ℝ (Fin 2)), ¬ IsBounded H → (H ∩ O).Nonempty := by
  obtain ⟨R₀, hR⟩ := hK.exists_norm_le
  obtain ⟨R, hR₀, hR0⟩ : ∃ R, R₀ ≤ R ∧ 0 ≤ R := ⟨max R₀ 0, le_max_left _ _, le_max_right _ _⟩
  have hc : ∀ i : Fin 2, Convex ℝ {p : (EuclideanSpace ℝ (Fin 2)) | R < p i} ∧ Convex ℝ
    {p : (EuclideanSpace ℝ (Fin 2)) | p i < -R} := fun i =>
    ⟨convex_halfSpace_gt (EuclideanSpace.proj i).toLinearMap.isLinear R,
      convex_halfSpace_lt (EuclideanSpace.proj i).toLinearMap.isLinear (-R)⟩
  refine ⟨({p : (EuclideanSpace ℝ (Fin 2)) | R < p 0} ∪ {p | R < p 1}) ∪
    ({p | p 0 < -R} ∪ {p | p 1 < -R}), ?_, ?_,
    fun H hH => ?_⟩
  · refine IsPreconnected.union !₂[R + 1, -(R + 1)] ?_ ?_ ?_ ?_
    · left; show R < _; simp
    · right; show _ < -R; simp
    · exact (hc 0).1.isPreconnected.union !₂[R + 1, R + 1] (by simp) (by simp)
        (hc 1).1.isPreconnected
    · exact (hc 0).2.isPreconnected.union !₂[-(R + 1), -(R + 1)] (by simp) (by simp)
        (hc 1).2.isPreconnected
  · intro p hp hpK
    have h := (hR p hpK).trans hR₀
    have h0 := abs_le.1 ((PiLp.norm_apply_le p 0).trans h)
    have h1 := abs_le.1 ((PiLp.norm_apply_le p 1).trans h)
    rcases hp with (hp | hp) | (hp | hp) <;> simp only [mem_ofPred_eq] at hp <;> linarith
  · by_contra hne
    refine hH ((Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2)))
      (r := 2 * R)).subset fun p hp => ?_)
    simp only [Set.Nonempty, mem_inter_iff, mem_union, mem_ofPred_eq, not_exists, not_and, not_or,
      not_lt] at hne
    obtain ⟨⟨a, b⟩, a', b'⟩ := hne p hp
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith

/-- A connected unbounded set off a bounded set lies in its unbounded component. -/
theorem subset_of_not_isBounded {K C H : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsBounded K)
    {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∉ K)
    (hC : C = connectedComponentIn Kᶜ q) (hCu : ¬ IsBounded C) (hH : IsPreconnected H)
    (hHK : H ⊆ Kᶜ) (hHu : ¬ IsBounded H) : H ⊆ C := by
  obtain ⟨O, hO, hOK, hmeet⟩ := exists_isPreconnected_far hK
  obtain ⟨y, hyC, hyO⟩ := hmeet C hCu
  obtain ⟨z, hzH, hzO⟩ := hmeet H hHu
  subst hC
  have h1 := isPreconnected_connectedComponentIn.union' ⟨y, hyC, hyO⟩ hO
  have h2 := h1.union' ⟨z, .inr hzO, hzH⟩ hH
  exact subset_union_right.trans (h2.subset_connectedComponentIn
    (.inl (.inl (mem_connectedComponentIn hq)))
    (union_subset (union_subset (connectedComponentIn_subset _ _) hOK) hHK))

/-! ### Records -/

variable {X Y W : OrientedTangleDiagram []} {F : Knot.Frame X.toCode} {Z : Knot.Frame Y.toCode}

/-- The curves of the diagram of a frame form a bounded set. -/
theorem isBounded_diagram (F : Knot.Frame X.toCode) :
    IsBounded (⋃ i, range (F.diagram i)) := by
  refine ((F.link.isCompact_carrier.image contDiff_vertProj.continuous).isBounded).subset ?_
  rintro p hp
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
  exact ⟨F.link i t, mem_iUnion.2 ⟨i, t, rfl⟩, (F.isProjectionOf.1 i t).symm⟩

/-- The sets `C` are the regions of the record `X` in the frame `F`, whichever of them is the outer
one. -/
def HasRegions (X : OrientedTangleDiagram []) (F : Knot.Frame X.toCode)
    (C : Fin X.regions → Set (EuclideanSpace ℝ (Fin 2))) : Prop :=
  Function.Injective C ∧
    (∀ r, ∃ q ∉ ⋃ i, range (F.diagram i),
      C r = connectedComponentIn (⋃ i, range (F.diagram i))ᶜ q) ∧
    (⋃ i, range (F.diagram i))ᶜ ⊆ ⋃ r, C r ∧
    (∀ (c : Fin X.numCrossings) (p : Fin 4),
      ∀ᶠ θ in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        let s : ℝ := if X.toCode.2.out (c, p) = true then 1 else -1
        let t : ℝ := F.par (c, p) + s * θ
        F.diagram (F.comp (c, p)) t -
          ε • Knot.Frame.leftOf (s • deriv (F.diagram (F.comp (c, p))) t) ∈
          C (X.region (Sum.inr ⟨c, p⟩))) ∧
    ∀ (l : Fin X.arcs.loops) (t : ℝ),
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), F.diagram (F.loop l).1 t +
        ε • Knot.Frame.leftOf (deriv (F.diagram (F.loop l).1) t) ∈ C (X.left l)) ∧
      ∃ r ≠ X.left l, X.sides l = s(X.left l, r) ∧ F.diagram (F.loop l).1 t ∈ closure (C r)

theorem isPlaneRecord_iff_hasRegions :
    X.IsPlaneRecord F ↔ ∃ C, X.HasRegions F C ∧ ¬ IsBounded (C (X.base none)) := by
  constructor
  · rintro ⟨C, h1, h2, h3, h4, h5, h6⟩
    exact ⟨C, ⟨h1, h2, h3, h5, h6⟩, h4⟩
  · rintro ⟨C, ⟨h1, h2, h3, h5, h6⟩, h4⟩
    exact ⟨C, h1, h2, h3, h4, h5, h6⟩

/-- **Regions of two diagrams side by side.**  The function `φ` is less than `c` on the first
diagram and greater on the second one, and the two outer regions meet in a connected set across the
level `c`. -/
theorem HasRegions.beside {CX : Fin X.regions → Set (EuclideanSpace ℝ (Fin 2))}
    {CY : Fin Y.regions → Set (EuclideanSpace ℝ (Fin 2))} (hX : X.HasRegions F CX)
    (hY : Y.HasRegions Z CY) (u : Union X Y W) (h : F.diagram.Apart Z.diagram)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hcont : Continuous φ) {c : ℝ}
    (hF : ∀ i t, φ (F.diagram i t) < c) (hZ : ∀ j t, c < φ (Z.diagram j t))
    (hright : {p | c ≤ φ p} ⊆ CX (X.base none)) (hleft : {p | φ p ≤ c} ⊆ CY (Y.base none))
    (h1 : IsPreconnected (CX (X.base none) ∩ {p | φ p ≤ c}))
    (h2 : IsPreconnected (CY (Y.base none) ∩ {p | c ≤ φ p})) {p₀ : EuclideanSpace ℝ (Fin 2)}
    (hp₀ : φ p₀ = c) :
    ∃ C, W.HasRegions (F.beside u.toCodeUnion Z h) C ∧
      C (W.base none) = CX (X.base none) ∩ CY (Y.base none) ∧
      ∀ b ≠ Y.base none, C (u.regionRight b) = CY b := by
  obtain ⟨hXi, hXc, hXcov, hXd, hXl⟩ := hX
  obtain ⟨hYi, hYc, hYcov, hYd, hYl⟩ := hY
  set KX : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ i, range (F.diagram i) with hKX
  set KY : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ j, range (Z.diagram j) with hKY
  have hK : (⋃ i, range ((F.beside u.toCodeUnion Z h).diagram i)) = KX ∪ KY := by
    ext p
    simp only [hKX, hKY, mem_union, mem_iUnion, mem_range]
    constructor
    · rintro ⟨k, t, rfl⟩
      refine Fin.addCases (fun i => .inl ⟨i, t, ?_⟩) (fun j => .inr ⟨j, t, ?_⟩) k
      · exact congrFun (PlaneDiagram.beside_castAdd (h := h) i).symm t
      · exact congrFun (PlaneDiagram.beside_natAdd (h := h) j).symm t
    · rintro (⟨i, t, rfl⟩ | ⟨j, t, rfl⟩)
      · exact ⟨Fin.castAdd _ i, t, congrFun (PlaneDiagram.beside_castAdd (h := h) i) t⟩
      · exact ⟨Fin.natAdd _ j, t, congrFun (PlaneDiagram.beside_natAdd (h := h) j) t⟩
  have hKXlt : ∀ p ∈ KX, φ p < c := fun p hp => by
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp; exact hF i t
  have hKYlt : ∀ p ∈ KY, c < φ p := fun p hp => by
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hp; exact hZ j t
  have hXsub : ∀ a, CX a ⊆ KXᶜ := fun a => by
    obtain ⟨q, -, hC⟩ := hXc a; exact hC ▸ connectedComponentIn_subset _ _
  have hYsub : ∀ b, CY b ⊆ KYᶜ := fun b => by
    obtain ⟨q, -, hC⟩ := hYc b; exact hC ▸ connectedComponentIn_subset _ _
  have hXne : ∀ a, (CX a).Nonempty := fun a => by
    obtain ⟨q, hq, hC⟩ := hXc a; exact ⟨q, hC ▸ mem_connectedComponentIn hq⟩
  have hYne : ∀ b, (CY b).Nonempty := fun b => by
    obtain ⟨q, hq, hC⟩ := hYc b; exact ⟨q, hC ▸ mem_connectedComponentIn hq⟩
  have hXdisj : ∀ a a' p, p ∈ CX a → p ∈ CX a' → a = a' := fun a a' p ha ha' => by
    obtain ⟨q, -, hC⟩ := hXc a; obtain ⟨q', -, hC'⟩ := hXc a'
    rw [hC] at ha; rw [hC'] at ha'
    exact hXi (by rw [hC, hC', connectedComponentIn_eq ha, connectedComponentIn_eq ha'])
  have hYdisj : ∀ b b' p, p ∈ CY b → p ∈ CY b' → b = b' := fun b b' p hb hb' => by
    obtain ⟨q, -, hC⟩ := hYc b; obtain ⟨q', -, hC'⟩ := hYc b'
    rw [hC] at hb; rw [hC'] at hb'
    exact hYi (by rw [hC, hC', connectedComponentIn_eq hb, connectedComponentIn_eq hb'])
  -- a bounded region stays on its side
  have hXside : ∀ a, a ≠ X.base none → ∀ p ∈ CX a, φ p < c := fun a ha p hp =>
    not_le.1 fun hle => ha (hXdisj a _ p hp (hright hle))
  have hYside : ∀ b, b ≠ Y.base none → ∀ p ∈ CY b, c < φ p := fun b hb p hp =>
    not_le.1 fun hle => hb (hYdisj b _ p hp (hleft hle))
  -- the regions of the union
  let C : Fin W.regions → Set (EuclideanSpace ℝ (Fin 2)) := fun w =>
    {p | (p ∉ KX ∧ p ∉ KY) ∧ (∀ a, u.regionLeft a = w → p ∈ CX a) ∧
      ∀ b, u.regionRight b = w → p ∈ CY b}
  have hCl : ∀ a, a ≠ X.base none → C (u.regionLeft a) = CX a := fun a ha => by
    ext p
    refine ⟨fun hp => hp.2.1 a rfl, fun hp => ⟨⟨hXsub a hp, fun hpY =>
      lt_asymm (hXside a ha p hp) (hKYlt p hpY)⟩, fun a' e => ?_, fun b e => ?_⟩⟩
    · rwa [u.regionLeft_injective e]
    · exact absurd ((u.region_eq_iff a b).1 e.symm).1 ha
  have hCr : ∀ b, b ≠ Y.base none → C (u.regionRight b) = CY b := fun b hb => by
    ext p
    refine ⟨fun hp => hp.2.2 b rfl, fun hp => ⟨⟨fun hpX =>
      lt_asymm (hKXlt p hpX) (hYside b hb p hp), hYsub b hp⟩, fun a e => ?_, fun b' e => ?_⟩⟩
    · exact absurd ((u.region_eq_iff a b).1 e).2 hb
    · rwa [u.regionRight_injective e]
  have hC0 : C (W.base none) = CX (X.base none) ∩ CY (Y.base none) := by
    ext p
    constructor
    · exact fun hp => ⟨hp.2.1 _ u.base_eq.symm, hp.2.2 _ u.regionRight_base⟩
    · rintro ⟨hpX, hpY⟩
      refine ⟨⟨hXsub _ hpX, hYsub _ hpY⟩, fun a e => ?_, fun b e => ?_⟩
      · rwa [u.regionLeft_injective (e.trans u.base_eq)]
      · rwa [u.regionRight_injective (e.trans u.regionRight_base.symm)]
  have hr₀ : p₀ ∈ CX (X.base none) := hright hp₀.ge
  have hl₀ : p₀ ∈ CY (Y.base none) := hleft hp₀.le
  have hline : p₀ ∈ C (W.base none) := hC0 ▸ ⟨hr₀, hl₀⟩
  -- every region is one of the three sorts
  have hsort : ∀ w, w = W.base none ∨ (∃ a, a ≠ X.base none ∧ w = u.regionLeft a) ∨
      ∃ b, b ≠ Y.base none ∧ w = u.regionRight b := fun w => by
    rcases u.region_surjective w with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · by_cases ha : a = X.base none
      · exact .inl (ha ▸ u.base_eq.symm)
      · exact .inr (.inl ⟨a, ha, rfl⟩)
    · by_cases hb : b = Y.base none
      · exact .inl (hb ▸ u.regionRight_base)
      · exact .inr (.inr ⟨b, hb, rfl⟩)
  have hCne : ∀ w, (C w).Nonempty := fun w => by
    rcases hsort w with rfl | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    exacts [⟨_, hline⟩, hCl a ha ▸ hXne a, hCr b hb ▸ hYne b]
  have hpre : IsPreconnected (C (W.base none)) := by
    rw [hC0]
    have hc1 : p₀ ∈ CX (X.base none) ∩ {p | φ p ≤ c} := ⟨hr₀, hp₀.le⟩
    have hc2 : p₀ ∈ CY (Y.base none) ∩ {p | c ≤ φ p} := ⟨hl₀, hp₀.ge⟩
    convert h1.union _ hc1 hc2 h2 using 1
    ext p
    constructor
    · rintro ⟨hpX, hpY⟩
      exact (le_total (φ p) c).imp (fun hle => ⟨hpX, hle⟩) fun hle => ⟨hpY, hle⟩
    · rintro (⟨hp, hle⟩ | ⟨hp, hle⟩)
      exacts [⟨hp, hleft hle⟩, ⟨hright hle, hp⟩]
  -- near a point of a diagram only its side counts
  have nearX : ∀ (a : Fin X.regions) (i t) (v : EuclideanSpace ℝ (Fin 2)),
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), F.diagram i t + ε • v ∈ CX a) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), F.diagram i t + ε • v ∈ C (u.regionLeft a) := fun a i t v hev => by
    have hside : ∀ᶠ ε in 𝓝[>] (0 : ℝ), φ (F.diagram i t + ε • v) < c :=
      nhdsWithin_le_nhds ((hcont.comp
        (by fun_prop : Continuous fun ε : ℝ => F.diagram i t + ε • v)).continuousAt
          |>.eventually_lt continuousAt_const (by simpa using hF i t))
    filter_upwards [hev, hside] with ε hε hs
    refine ⟨⟨hXsub a hε, fun hY' => lt_asymm hs (hKYlt _ hY')⟩, fun a' e => ?_, fun b e => ?_⟩
    · rwa [u.regionLeft_injective e]
    · rw [((u.region_eq_iff a b).1 e.symm).2]
      exact hleft hs.le
  have nearY : ∀ (b : Fin Y.regions) (j t) (v : EuclideanSpace ℝ (Fin 2)),
      (∀ᶠ ε in 𝓝[>] (0 : ℝ), Z.diagram j t + ε • v ∈ CY b) →
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), Z.diagram j t + ε • v ∈ C (u.regionRight b) := fun b j t v hev => by
    have hside : ∀ᶠ ε in 𝓝[>] (0 : ℝ), c < φ (Z.diagram j t + ε • v) :=
      nhdsWithin_le_nhds (continuousAt_const.eventually_lt (hcont.comp
        (by fun_prop : Continuous fun ε : ℝ => Z.diagram j t + ε • v)).continuousAt
          (by simpa using hZ j t))
    filter_upwards [hev, hside] with ε hε hs
    refine ⟨⟨fun hX' => lt_asymm hs (hKXlt _ hX'), hYsub b hε⟩, fun a e => ?_, fun b' e => ?_⟩
    · rw [((u.region_eq_iff a b).1 e).1]
      exact hright hs.le
    · rwa [u.regionRight_injective e]
  refine ⟨C, ⟨fun w w' e => ?_, fun w => ?_, fun p hp => ?_, fun w p => ?_, fun l t => ?_⟩, hC0,
    hCr⟩
  · obtain ⟨p, hp⟩ := hCne w
    have hp' : p ∈ C w' := e ▸ hp
    rcases u.region_surjective w with ⟨a, rfl⟩ | ⟨b, rfl⟩ <;>
      rcases u.region_surjective w' with ⟨a', rfl⟩ | ⟨b', rfl⟩
    · rw [hXdisj a a' p (hp.2.1 a rfl) (hp'.2.1 a' rfl)]
    · refine (u.region_eq_iff a b').2 ?_
      rcases le_total (φ p) c with hle | hle
      · have hb' := hYdisj _ _ p (hp'.2.2 b' rfl) (hleft hle)
        refine ⟨?_, hb'⟩
        subst hb'
        have : p₀ ∈ C (u.regionLeft a) := by
          rw [e, u.regionRight_base]; exact hline
        exact hXdisj a _ _ (this.2.1 a rfl) hr₀
      · have ha := hXdisj _ _ p (hp.2.1 a rfl) (hright hle)
        refine ⟨ha, ?_⟩
        subst ha
        have : p₀ ∈ C (u.regionRight b') := by
          rw [← e, ← u.base_eq]; exact hline
        exact hYdisj _ _ _ (this.2.2 b' rfl) hl₀
    · refine ((u.region_eq_iff a' b).2 ?_).symm
      rcases le_total (φ p) c with hle | hle
      · have hb := hYdisj _ _ p (hp.2.2 b rfl) (hleft hle)
        refine ⟨?_, hb⟩
        subst hb
        have : p₀ ∈ C (u.regionLeft a') := by
          rw [← e, u.regionRight_base]; exact hline
        exact hXdisj _ _ _ (this.2.1 a' rfl) hr₀
      · have ha := hXdisj _ _ p (hp'.2.1 a' rfl) (hright hle)
        refine ⟨ha, ?_⟩
        subst ha
        have : p₀ ∈ C (u.regionRight b) := by
          rw [e, ← u.base_eq]; exact hline
        exact hYdisj _ _ _ (this.2.2 b rfl) hl₀
    · rw [hYdisj b b' p (hp.2.2 b rfl) (hp'.2.2 b' rfl)]
  · obtain ⟨q, hq⟩ := hCne w
    rw [hK]
    refine ⟨q, not_or.2 hq.1, subset_antisymm ?_ ?_⟩
    · refine IsPreconnected.subset_connectedComponentIn ?_ hq fun p hp => not_or.2 hp.1
      rcases hsort w with rfl | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
      · exact hpre
      · obtain ⟨q', -, hC'⟩ := hXc a
        rw [hCl a ha, hC']
        exact isPreconnected_connectedComponentIn
      · obtain ⟨q', -, hC'⟩ := hYc b
        rw [hCr b hb, hC']
        exact isPreconnected_connectedComponentIn
    · intro p hp
      refine ⟨not_or.1 (connectedComponentIn_subset _ _ hp), fun a e => ?_, fun b e => ?_⟩
      · obtain ⟨q', -, hC'⟩ := hXc a
        have hqa := hq.2.1 a e
        rw [hC'] at hqa ⊢
        rw [connectedComponentIn_eq hqa]
        exact connectedComponentIn_mono q (compl_subset_compl.2 subset_union_left) hp
      · obtain ⟨q', -, hC'⟩ := hYc b
        have hqb := hq.2.2 b e
        rw [hC'] at hqb ⊢
        rw [connectedComponentIn_eq hqb]
        exact connectedComponentIn_mono q (compl_subset_compl.2 subset_union_right) hp
  · rw [hK, mem_compl_iff, mem_union, not_or] at hp
    obtain ⟨a, ha⟩ := mem_iUnion.1 (hXcov hp.1)
    obtain ⟨b, hb⟩ := mem_iUnion.1 (hYcov hp.2)
    by_cases ha' : a = X.base none
    · by_cases hb' : b = Y.base none
      · exact mem_iUnion.2 ⟨W.base none, hC0 ▸ ⟨ha' ▸ ha, hb' ▸ hb⟩⟩
      · exact mem_iUnion.2 ⟨u.regionRight b, (hCr b hb').symm ▸ hb⟩
    · exact mem_iUnion.2 ⟨u.regionLeft a, (hCl a ha').symm ▸ ha⟩
  · obtain ⟨c' | c', rfl⟩ := u.crossing.surjective w
    · have e : W.region (Sum.inr ⟨u.crossing (Sum.inl c'), p⟩) =
          u.regionLeft (X.region (Sum.inr ⟨c', p⟩)) := u.region_left (Sum.inr ⟨c', p⟩)
      have hout : W.toCode.2.out (u.crossing (Sum.inl c'), p) = X.toCode.2.out (c', p) :=
        u.toCodeUnion.out_inl c' p
      have hcomp : (F.beside u.toCodeUnion Z h).comp (u.crossing (Sum.inl c'), p) =
          Fin.castAdd Z.n (F.comp (c', p)) := Knot.Frame.besideComp_inl u.toCodeUnion F Z c' p
      have hpar : (F.beside u.toCodeUnion Z h).par (u.crossing (Sum.inl c'), p) = F.par (c', p) :=
        Knot.Frame.besidePar_inl u.toCodeUnion F Z c' p
      have hd : (F.beside u.toCodeUnion Z h).diagram (Fin.castAdd Z.n (F.comp (c', p))) =
          F.diagram (F.comp (c', p)) := PlaneDiagram.beside_castAdd (h := h) _
      filter_upwards [hXd c' p] with θ hθ
      simp only [sub_eq_add_neg, ← smul_neg] at hθ ⊢
      rw [e, hout, hcomp, hpar, hd]
      exact nearX _ _ _ _ hθ
    · have e : W.region (Sum.inr ⟨u.crossing (Sum.inr c'), p⟩) =
          u.regionRight (Y.region (Sum.inr ⟨c', p⟩)) := u.region_right (Sum.inr ⟨c', p⟩)
      have hout : W.toCode.2.out (u.crossing (Sum.inr c'), p) = Y.toCode.2.out (c', p) :=
        u.toCodeUnion.out_inr c' p
      have hcomp : (F.beside u.toCodeUnion Z h).comp (u.crossing (Sum.inr c'), p) =
          Fin.natAdd F.n (Z.comp (c', p)) := Knot.Frame.besideComp_inr u.toCodeUnion F Z c' p
      have hpar : (F.beside u.toCodeUnion Z h).par (u.crossing (Sum.inr c'), p) = Z.par (c', p) :=
        Knot.Frame.besidePar_inr u.toCodeUnion F Z c' p
      have hd : (F.beside u.toCodeUnion Z h).diagram (Fin.natAdd F.n (Z.comp (c', p))) =
          Z.diagram (Z.comp (c', p)) := PlaneDiagram.beside_natAdd (h := h) _
      filter_upwards [hYd c' p] with θ hθ
      simp only [sub_eq_add_neg, ← smul_neg] at hθ ⊢
      rw [e, hout, hcomp, hpar, hd]
      exact nearY _ _ _ _ hθ
  · obtain ⟨l' | l', rfl⟩ := u.loop.surjective l
    · have hd : (F.beside u.toCodeUnion Z h).diagram
          ((F.beside u.toCodeUnion Z h).loop (u.loop (Sum.inl l'))).1 =
          F.diagram (F.loop l').1 := by
        rw [show ((F.beside u.toCodeUnion Z h).loop (u.loop (Sum.inl l'))).1 =
          Fin.castAdd Z.n (F.loop l').1 from Knot.Frame.beside_loop_inl u.toCodeUnion F Z h l']
        exact PlaneDiagram.beside_castAdd (h := h) _
      rw [hd, u.left_left]
      obtain ⟨hev, r, hr, hsides, hcl⟩ := hXl l' t
      refine ⟨nearX _ _ _ _ hev, u.regionLeft r, fun e => hr (u.regionLeft_injective e), ?_, ?_⟩
      · rw [u.sides_left, hsides, Sym2.map_mk]
      · have hs : F.diagram (F.loop l').1 t ∈ {p | φ p < c} := hF _ _
        have hcl' := (isOpen_lt hcont continuous_const).inter_closure ⟨hs, hcl⟩
        refine closure_mono ?_ hcl'
        rintro p ⟨hp, hpC⟩
        refine ⟨⟨hXsub r hpC, fun hpY => lt_asymm hp (hKYlt p hpY)⟩, fun a e => ?_, fun b e => ?_⟩
        · rwa [u.regionLeft_injective e]
        · rw [((u.region_eq_iff r b).1 e.symm).2]
          exact hleft (show φ p ≤ c from (show φ p < c from hp).le)
    · have hd : (F.beside u.toCodeUnion Z h).diagram
          ((F.beside u.toCodeUnion Z h).loop (u.loop (Sum.inr l'))).1 =
          Z.diagram (Z.loop l').1 := by
        rw [show ((F.beside u.toCodeUnion Z h).loop (u.loop (Sum.inr l'))).1 =
          Fin.natAdd F.n (Z.loop l').1 from Knot.Frame.beside_loop_inr u.toCodeUnion F Z h l']
        exact PlaneDiagram.beside_natAdd (h := h) _
      rw [hd, u.left_right]
      obtain ⟨hev, r, hr, hsides, hcl⟩ := hYl l' t
      refine ⟨nearY _ _ _ _ hev, u.regionRight r, fun e => hr (u.regionRight_injective e), ?_, ?_⟩
      · rw [u.sides_right, hsides, Sym2.map_mk]
      · have hs : Z.diagram (Z.loop l').1 t ∈ {p | c < φ p} := hZ _ _
        have hcl' := (isOpen_lt continuous_const hcont).inter_closure ⟨hs, hcl⟩
        refine closure_mono ?_ hcl'
        rintro p ⟨hp, hpC⟩
        refine ⟨⟨fun hpX => lt_asymm hp (hKXlt p hpX), hYsub r hpC⟩, fun a e => ?_, fun b e => ?_⟩
        · rw [((u.region_eq_iff a r).1 e).1]
          exact hright (show c ≤ φ p from (show c < φ p from hp).le)
        · rwa [u.regionRight_injective e]

/-- **The union of plane records of frames on the two sides of a line is a plane record of the
frames side by side.** -/
theorem IsPlaneRecord.beside (hX : X.IsPlaneRecord F) (hY : Y.IsPlaneRecord Z) (u : Union X Y W)
    (h : F.diagram.Apart Z.diagram) {c : ℝ} (hF : ∀ i t, F.diagram i t 0 < c)
    (hZ : ∀ j t, c < Z.diagram j t 0) :
    W.IsPlaneRecord (F.beside u.toCodeUnion Z h) := by
  obtain ⟨CX, hX, hXb⟩ := isPlaneRecord_iff_hasRegions.1 hX
  obtain ⟨CY, hY, hYb⟩ := isPlaneRecord_iff_hasRegions.1 hY
  have hlin : IsLinearMap ℝ fun p : (EuclideanSpace ℝ (Fin 2)) => p 0 :=
    (EuclideanSpace.proj (0 : Fin 2) : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ).toLinearMap.isLinear
  have hcont : Continuous fun p : (EuclideanSpace ℝ (Fin 2)) => p 0 :=
    (EuclideanSpace.proj (0 : Fin 2)).continuous
  -- the unbounded regions contain the half planes across the line
  have hright : {p : (EuclideanSpace ℝ (Fin 2)) | c ≤ p 0} ⊆ CX (X.base none) := by
    obtain ⟨q, hq, hC⟩ := hX.2.1 (X.base none)
    refine subset_of_not_isBounded (isBounded_diagram F) hq hC hXb
      (convex_halfSpace_ge hlin c).isPreconnected (fun p hp hp' => ?_)
      (not_isBounded_halfPlane 0 c).1
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp'
    exact not_lt.2 hp (hF i t)
  have hleft : {p : (EuclideanSpace ℝ (Fin 2)) | p 0 ≤ c} ⊆ CY (Y.base none) := by
    obtain ⟨q, hq, hC⟩ := hY.2.1 (Y.base none)
    refine subset_of_not_isBounded (isBounded_diagram Z) hq hC hYb
      (convex_halfSpace_le hlin c).isPreconnected (fun p hp hp' => ?_)
      (not_isBounded_halfPlane 0 c).2
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp'
    exact not_lt.2 hp (hZ i t)
  have h1 : IsPreconnected (CX (X.base none) ∩ {p | p 0 ≤ c}) := by
    have hρ : Continuous fun p : (EuclideanSpace ℝ (Fin 2)) =>
      (!₂[min (p 0) c, p 1] : EuclideanSpace ℝ (Fin 2)) := by fun_prop
    obtain ⟨q, -, hC⟩ := hX.2.1 (X.base none)
    convert (hC ▸ isPreconnected_connectedComponentIn :
      IsPreconnected (CX (X.base none))).image _ hρ.continuousOn using 1
    ext p
    constructor
    · rintro ⟨hp, hle⟩
      exact ⟨p, hp, by ext i; fin_cases i <;> simp [min_eq_left (show p 0 ≤ c from hle)]⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨?_, by show _ ≤ c; simp⟩
      rcases le_total (q 0) c with hle | hle
      · convert hq using 1
        ext i; fin_cases i <;> simp [min_eq_left hle]
      · exact hright (by show c ≤ _; simp [min_eq_right hle])
  have h2 : IsPreconnected (CY (Y.base none) ∩ {p | c ≤ p 0}) := by
    have hρ : Continuous fun p : (EuclideanSpace ℝ (Fin 2)) =>
      (!₂[max (p 0) c, p 1] : EuclideanSpace ℝ (Fin 2)) := by fun_prop
    obtain ⟨q, -, hC⟩ := hY.2.1 (Y.base none)
    convert (hC ▸ isPreconnected_connectedComponentIn :
      IsPreconnected (CY (Y.base none))).image _ hρ.continuousOn using 1
    ext p
    constructor
    · rintro ⟨hp, hle⟩
      exact ⟨p, hp, by ext i; fin_cases i <;> simp [max_eq_left (show c ≤ p 0 from hle)]⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨?_, by show c ≤ _; simp⟩
      rcases le_total c (q 0) with hle | hle
      · convert hq using 1
        ext i; fin_cases i <;> simp [max_eq_left hle]
      · exact hleft (by show _ ≤ c; simp [max_eq_right hle])
  obtain ⟨C, hC, hC0, -⟩ := hX.beside hY u h hcont hF hZ hright hleft h1 h2 (p₀ := !₂[c, 0])
    (by simp)
  refine isPlaneRecord_iff_hasRegions.2 ⟨C, hC, fun hb => ?_⟩
  obtain ⟨R, hR⟩ := hb.exists_norm_le
  have h3 := (PiLp.norm_apply_le (!₂[c, |R| + 1] : EuclideanSpace ℝ (Fin 2)) 1).trans
    (hR _ (hC0 ▸ ⟨hright (by show c ≤ _; simp), hleft (by show _ ≤ c; simp)⟩))
  simp at h3
  linarith [le_abs_self R, abs_of_nonneg (show 0 ≤ |R| + 1 by positivity)]

end BarNatan.OrientedTangleDiagram

end
