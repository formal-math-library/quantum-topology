import Canon.Bridge.Proofs.Skein.Ribbon.Combinatorics
import Canon.Bridge.Proofs.Skein.Ribbon.SpaceLift
import Canon.Lemmas.RibbonGraph.InManifoldFigure

/-!
# The drawing of a closed graph in a chart

A closed graph read in space over the open cube, with upward coupons, is a drawing, and the
ribbon graph that it draws is a picture of the closed graph.

## Main definitions and results

* `RibbonSkein.OtherBridge.Lift.drawing`: the drawing.
* `RibbonSkein.OtherBridge.Lift.isPictureOf`: the graph that it draws is a picture.
* `RibbonSkein.OtherBridge.exists_isPictureOf`: a picture exists in an upright chart.
-/

universe v u

open CategoryTheory MonoidalCategory Set Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour differential IsPositiveFrame)
open RibbonGraphB (det3 unitSquare level level_mem_Icc outward)

/-- The determinant with a scaled first vector and a last vector moved along the first. -/
theorem det3_smul_left_add (v b n : ℝ × ℝ × ℝ) (p q c : ℝ) :
    det3 (p • v) b (q • n + c • v) = p * q * det3 v b n := by
  simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The determinant of multiples of two vectors in exchanged order. -/
theorem det3_smul_swap (u v n : ℝ × ℝ × ℝ) (p q : ℝ) :
    det3 (p • v) (q • u) n = -(p * q) * det3 u v n := by
  simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {φ : SpaceChart o}
  {T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}

theorem Icc_subset_domain (e : T.1.Strand) : Icc (0 : ℝ) 1 ⊆ T.1.domain e := by
  rcases e with i | i
  exacts [subset_univ _, le_rfl]

theorem level_decide (b : Fin 2) : level (decide (b = 1)) = ((b : ℕ) : ℝ) := by
  fin_cases b <;> simp [RibbonGraphB.level]

/-- A place of a coupon is a point of its square on the side of the place. -/
theorem portPoint_mem {l : Canon.CouponLabel V (CouponColour V)} (p : l.Port) :
    l.portPoint p ∈ unitSquare ∧ (l.portPoint p).2 = level p.isRight := by
  rcases p with j | j
  · have h : ((j : ℕ) + 1 : ℝ) ≤ l.bottom.length + 1 := by
      exact_mod_cast Nat.succ_le_succ j.2.le
    refine ⟨⟨⟨by simp [Canon.CouponLabel.portPoint]; positivity, ?_⟩, ?_⟩, ?_⟩
    · simpa [Canon.CouponLabel.portPoint] using (div_le_one (by positivity)).2 h
    all_goals simp [Canon.CouponLabel.portPoint, RibbonGraphB.level]
  · have h : ((j : ℕ) + 1 : ℝ) ≤ l.top.length + 1 := by
      exact_mod_cast Nat.succ_le_succ j.2.le
    refine ⟨⟨⟨by simp [Canon.CouponLabel.portPoint]; positivity, ?_⟩, ?_⟩, ?_⟩
    · simpa [Canon.CouponLabel.portPoint] using (div_le_one (by positivity)).2 h
    all_goals simp [Canon.CouponLabel.portPoint, RibbonGraphB.level]

theorem periodic_eq_fract {β : Type*} {f : ℝ → β} (hf : Function.Periodic f 1) (t : ℝ) :
    f t = f (Int.fract t) := by
  rw [← Int.self_sub_floor, ← mul_one ((⌊t⌋ : ℤ) : ℝ)]
  exact (hf.sub_int_mul_eq ⌊t⌋).symm

namespace Lift

variable (L : Lift φ T)

theorem periodic_deriv_strand (i : Fin T.1.numLoops) :
    Function.Periodic (deriv (L.strand (Sum.inl i))) 1 := fun t => by
  rw [← deriv_comp_add_const (L.strand (Sum.inl i)) 1 t]
  exact congrArg (deriv · t) (funext (L.periodic i).1)

/-- Every parameter of a strand has the values of one in the unit interval. -/
theorem exists_mem_Icc (e : T.1.Strand) {t : ℝ} (ht : t ∈ T.1.domain e) :
    ∃ s ∈ Icc (0 : ℝ) 1, T.1.band e t = T.1.band e s ∧ L.strand e t = L.strand e s ∧
      deriv (L.strand e) t = deriv (L.strand e) s ∧ L.framing e t = L.framing e s := by
  rcases e with i | i
  · refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    exact ⟨periodic_eq_fract (T.1.isFramedLinkBand.periodic i) t,
      periodic_eq_fract (L.periodic i).1 t, periodic_eq_fract (L.periodic_deriv_strand i) t,
      periodic_eq_fract (L.periodic i).2 t⟩
  · exact ⟨t, ht, rfl, rfl, rfl, rfl⟩

theorem curve_eq_chart (hT : T.1.image ⊆ φ.image) (e : T.1.Strand) {t : ℝ}
    (ht : t ∈ T.1.domain e) : φ.chart (L.strand e t) = T.1.curve e t := by
  rw [L.strand_eq e t ht, φ.chart_inv (hT (curve_mem_image e ht))]

theorem coupon_eq_chart (hT : T.1.image ⊆ φ.image) (c : Fin T.1.numCoupons) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) : φ.chart (L.plaque c q) = T.1.coupon c q := by
  rw [L.plaque_eq c q hq, φ.chart_inv (hT (coupon_mem_image c hq))]

theorem framing_independent' (e : T.1.Strand) {s : ℝ} (hs : s ∈ T.1.domain e) :
    LinearIndependent ℝ ![deriv (L.strand e) s, L.framing e s] :=
  linearIndependent_of_det3_ne_zero (L.positive e s hs).ne'

/-- An end of an arc is a leg at its place. -/
theorem isLegAt_of_endpoint (hT : T.1.image ⊆ φ.image) {i : Fin T.1.numEdges} {b : Fin 2}
    {c : Fin T.1.numCoupons} {p : (T.1.label c).Port}
    (hp : T.1.endpoint (i, b) = Sum.inl ⟨c, p⟩) :
    RibbonGraphB.IsLegAt (L.strand (Sum.inr i)) (L.framing (Sum.inr i)) (L.plaque c)
      (decide (b = 1)) p.isRight ((T.1.label c).portPoint p).1 := by
  obtain ⟨-, hdir, hproj, a, β, ha, hab, hvel, hband⟩ := T.1.attached i b c p hp
  obtain ⟨hsq, hlev⟩ := portPoint_mem p
  have hpt : ((((T.1.label c).portPoint p).1, level p.isRight) : ℝ × ℝ) =
      (T.1.label c).portPoint p := Prod.ext rfl hlev.symm
  have hlv : level (decide (b = 1)) = ((b : ℕ) : ℝ) := level_decide b
  have hmem : ((b : ℕ) : ℝ) ∈ T.1.domain (Sum.inr i) := hlv ▸ level_mem_Icc _
  unfold RibbonGraphB.IsLegAt
  simp only [hpt, hlv]
  have hx : T.1.curve (Sum.inr i) ((b : ℕ) : ℝ) = T.1.coupon c ((T.1.label c).portPoint p) :=
    hproj
  have h1 : deriv (L.strand (Sum.inr i)) ((b : ℕ) : ℝ) =
      a • fderiv ℝ (L.plaque c) ((T.1.label c).portPoint p) (0, 1) := by
    rw [L.deriv_strand hT _ hmem, L.fderiv_plaque hT c hsq, ← (φ.pull _).map_smul, hx]
    exact congrArg _ hvel
  have h2 : φ.pull (T.1.curve (Sum.inr i) ((b : ℕ) : ℝ)) (T.1.band (Sum.inr i) ((b : ℕ) : ℝ)).2 =
      β • fderiv ℝ (L.plaque c) ((T.1.label c).portPoint p) (1, 0) := by
    rw [L.fderiv_plaque hT c hsq, ← (φ.pull _).map_smul, hx]
    exact congrArg _ hband
  have hpos := L.positive (Sum.inr i) _ hmem
  rw [h1, h2, det3_smul_swap] at hpos
  refine ⟨?_, ⟨0, -outward (decide (b = 1)) * a * outward p.isRight, ?_, ?_⟩, ?_⟩
  · rw [L.strand_eq _ _ hmem, L.plaque_eq c _ hsq, hx]
  · rw [hdir]
    rcases p with j | j
    · simp only [Canon.CouponLabel.portEnd, Sum.elim_inl] at ha
      cases hb : (((T.1.label c).bottom).get j).2 <;>
        simp_all [Canon.CouponLabel.arrives, RibbonGraphB.outward]
    · simp only [Canon.CouponLabel.portEnd, Sum.elim_inr] at ha
      cases hb : (((T.1.label c).top).get j).2 <;>
        simp_all [Canon.CouponLabel.arrives, RibbonGraphB.outward]
  · have ho : outward p.isRight * outward p.isRight = 1 := by
      cases p.isRight <;> simp [RibbonGraphB.outward]
    rw [h1, zero_smul, zero_add, smul_smul]
    congr 1
    rw [mul_assoc _ (outward p.isRight), ho, mul_one]
  · exact pos_of_mul_pos_right hpos (neg_nonneg.2 hab.le)

theorem forall₂_legsAt {c : Fin T.1.numCoupons} {top : Bool} {P : Fin _ × Bool → ℝ → Prop}
    (h : ∀ p : (T.1.label c).Port, p.isRight = top →
      P (legBase T c p) ((T.1.label c).portPoint p).1) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ P (legsAt T c top) xs := by
  have key : ∀ (n : ℕ) (g : Fin n → (T.1.label c).Port), (∀ j, (g j).isRight = top) →
      (∀ j : Fin n, ((T.1.label c).portPoint (g j)).1 = ((j : ℕ) + 1 : ℝ) / (n + 1)) →
      ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
        List.Forall₂ P (List.ofFn fun j => legBase T c (g j)) xs := by
    intro n g hg hx
    refine ⟨List.ofFn fun j => ((T.1.label c).portPoint (g j)).1, ?_, ?_, ?_⟩
    · refine List.sortedLT_ofFn_iff.2 fun i j hij => ?_
      simp only [hx]
      gcongr
      exact hij
    · intro x hxm
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hxm
      rw [hx]
      have hj : ((j : ℕ) + 1 : ℝ) < n + 1 := by exact_mod_cast Nat.succ_lt_succ j.2
      exact ⟨by positivity, (div_lt_one (by positivity)).2 hj⟩
    · refine List.forall₂_iff_get.2 ⟨by simp, fun i h₁ h₂ => ?_⟩
      simp only [List.get_eq_getElem, List.getElem_ofFn]
      exact h _ (hg _)
  cases top
  · exact key _ Sum.inl (fun _ => rfl) fun _ => rfl
  · exact key _ Sum.inr (fun _ => rfl) fun _ => rfl

/-- The frames of the drawn points are positive. -/
theorem isPositiveFrame_drawn (hT : T.1.image ⊆ φ.image) (e : T.1.Strand) {s : ℝ}
    (hs : s ∈ T.1.domain e) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    IsPositiveFrame (o.toFun (φ.chart (L.strand e s)))
      (frame3 (x := φ.chart (L.strand e s))
        (φ.push (L.strand e s) ((a * outward true) • deriv (L.strand e) s)) (T.1.band e s).2
        (φ.push (L.strand e s) (b • L.framing e s + c • deriv (L.strand e) s))) := by
  have hx : T.1.curve e s ∈ φ.image := hT (curve_mem_image e hs)
  have hband : (T.1.band e s).2 =
      φ.push (L.strand e s) (φ.pull (T.1.curve e s) (T.1.band e s).2) := by
    rw [L.strand_eq e s hs]
    exact (φ.push_pull hx _).symm
  have hmem : L.strand e s ∈ φ.nhd := by
    rw [L.strand_eq e s hs]
    exact φ.inv_mem hx
  rw [hband, φ.isPositiveFrame_push_iff hmem, det3_smul_left_add, RibbonGraphB.outward, if_pos rfl,
    mul_one]
  exact mul_pos (mul_pos ha hb) (L.positive e s hs)

variable (hT : IsUprightIn φ T)

/-- The diagram of a graph read in space over the open cube. -/
def diagram : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary V)
    RibbonGraphB.Boundary.empty where
  graph := graphOf T
  colouring := colouringOf T
  strand r := L.strand ((ribbonIndex T).symm r)
  framing r := L.framing ((ribbonIndex T).symm r)
  plaque := L.plaque
  boundary_covered top a ha := by
    cases top <;> exact ha.elim
  plaque_upward c q hq := by
    rw [L.fderiv_plaque hT.subset_image c hq]
    exact hT.upward c q hq
  strand_contDiff r := L.strand_contDiff _
  framing_contDiff r := L.framing_contDiff _
  plaque_contDiff := L.plaque_contDiff
  framing_independent r s hs := L.framing_independent' _ (Icc_subset_domain _ hs)
  plaque_immersion c q hq := by
    intro w w' h
    rw [L.fderiv_plaque hT.subset_image c hq, L.fderiv_plaque hT.subset_image c hq] at h
    exact T.1.immersed_coupon c q (unitSquare_eq ▸ hq)
      (φ.injective_pull (hT.subset_image (coupon_mem_image c hq)) h)
  annular_periodic r hr := by
    obtain ⟨e, rfl⟩ := (ribbonIndex T).surjective r
    rw [graphOf_annular] at hr
    rcases e with i | i
    · simp only [Equiv.symm_apply_apply]
      exact L.periodic i
    · simp at hr
  strand_injective r r' s s' hs hs' h := by
    obtain ⟨e, rfl⟩ := (ribbonIndex T).surjective r
    obtain ⟨e', rfl⟩ := (ribbonIndex T).surjective r'
    simp only [Equiv.symm_apply_apply] at h
    have hc : T.1.curve e s = T.1.curve e' s' := by
      rw [← L.curve_eq_chart hT.subset_image e (Icc_subset_domain e hs),
        ← L.curve_eq_chart hT.subset_image e' (Icc_subset_domain e' hs'), h]
    rcases e with i | i <;> rcases e' with j | j
    · obtain ⟨rfl, k, hk⟩ := T.1.isFramedLinkBand.injective i j s s' hc
      refine ⟨rfl, ?_⟩
      have h1 : (k : ℝ) ≤ 1 := by linarith [hs.1, hs'.2]
      have h2 : (-1 : ℝ) ≤ k := by linarith [hs.2, hs'.1]
      rcases eq_or_ne k 0 with rfl | hk0
      · left
        simp [hk]
      · right
        refine ⟨graphOf_annular T _, ?_⟩
        have h1' : k ≤ 1 := by exact_mod_cast h1
        have h2' : -1 ≤ k := by exact_mod_cast h2
        obtain rfl | rfl : k = 1 ∨ k = -1 := by omega
        all_goals subst hk
        all_goals simp
    · exact absurd hc (T.1.loop_ne_edge i j s s' hs')
    · exact absurd hc.symm (T.1.loop_ne_edge j i s' s hs)
    · have := @T.1.injOn_edge (i, s) hs (j, s') hs' hc
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
      exact ⟨rfl, Or.inl rfl⟩
  plaque_injective c c' q q' hq hq' h := by
    have hc : T.1.coupon c q = T.1.coupon c' q' := by
      rw [← L.coupon_eq_chart hT.subset_image c hq, ← L.coupon_eq_chart hT.subset_image c' hq', h]
    exact Prod.mk.inj (@T.1.injOn_coupon (c, q) (unitSquare_eq ▸ hq) (c', q')
      (unitSquare_eq ▸ hq') hc)
  strand_plaque r c s q hs hq h := by
    obtain ⟨e, rfl⟩ := (ribbonIndex T).surjective r
    simp only [Equiv.symm_apply_apply] at h
    have hc : T.1.curve e s = T.1.coupon c q := by
      rw [← L.curve_eq_chart hT.subset_image e (Icc_subset_domain e hs),
        ← L.coupon_eq_chart hT.subset_image c hq, h]
    have hq' : q ∈ Icc (0 : ℝ × ℝ) 1 := unitSquare_eq ▸ hq
    rcases e with i | i
    · exact absurd ⟨q, hq', hc.symm⟩ (T.1.loop_notMem_coupon i s c)
    obtain ⟨b, rfl⟩ : ∃ b : Fin 2, s = ((b : ℕ) : ℝ) := by
      by_contra hne
      push Not at hne
      have h0 : s ≠ 0 := fun h0 => hne 0 (by simp [h0])
      have h1 : s ≠ 1 := fun h1 => hne 1 (by simp [h1])
      exact T.1.edge_notMem_coupon i s ⟨lt_of_le_of_ne hs.1 h0.symm, lt_of_le_of_ne hs.2 h1⟩ c
        ⟨q, hq', hc.symm⟩
    obtain ⟨c', p, hp, hleg⟩ := exists_legBase_eq T i b
    obtain ⟨-, -, hproj, -⟩ := T.1.attached i b c' p hp
    have := @T.1.injOn_coupon (c, q) hq' (c', (T.1.label c').portPoint p)
      (unitSquare_eq ▸ (portPoint_mem p).1) (hc.symm.trans hproj)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
    exact ⟨decide (b = 1), p.isRight, (mem_legsAt_iff T).2 ⟨p, rfl, hleg⟩,
      (level_decide b).symm, (portPoint_mem p).2⟩
  legs_attached c top := forall₂_legsAt fun p hp => by
    subst hp
    simp only [legBase, Equiv.symm_apply_apply]
    exact L.isLegAt_of_endpoint hT.subset_image
      (i := (T.1.endpoint.symm (Sum.inl ⟨c, p⟩)).1)
      (b := (T.1.endpoint.symm (Sum.inl ⟨c, p⟩)).2) (T.1.endpoint.apply_symm_apply _)
  strand_mem_openCube r s hs _ := by
    rw [L.strand_eq _ s (Icc_subset_domain _ hs)]
    exact hT.mem_openCube _ (curve_mem_image _ (Icc_subset_domain _ hs))
  plaque_mem_openCube c q hq := by
    rw [L.plaque_eq c q hq]
    exact hT.mem_openCube _ (coupon_mem_image c hq)
  free_end b hb := (not_isFree_graphOf T b hb).elim

theorem support_subset_nhd : (L.diagram hT).support ⊆ φ.nhd := by
  rintro _ (hp | hp)
  · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
    show L.strand _ s ∈ φ.nhd
    rw [L.strand_eq _ s (Icc_subset_domain _ hs)]
    exact φ.inv_mem (hT.subset_image (curve_mem_image _ (Icc_subset_domain _ hs)))
  · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
    show L.plaque c q ∈ φ.nhd
    rw [L.plaque_eq c q hq]
    exact φ.inv_mem (hT.subset_image (coupon_mem_image c hq))

/-- The drawing of a graph read in space. -/
def drawing : RibbonGraphB.InManifold.Drawing V o :=
  ⟨(L.diagram hT, φ.nhd, φ.chart), φ.isOpen_nhd, L.support_subset_nhd hT, φ.contMDiffOn,
    φ.injOn, φ.preservesAt⟩

/-- **The drawn graph is a picture.** -/
theorem isPictureOf : IsPictureOf T (L.drawing hT).graph where
  carrier_eq := by
    show φ.chart '' (L.diagram hT).support = T.1.image
    apply Subset.antisymm
    · rintro _ ⟨p, hp | hp, rfl⟩
      · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
        show φ.chart (L.strand _ s) ∈ _
        rw [L.curve_eq_chart hT.subset_image _ (Icc_subset_domain _ hs)]
        exact curve_mem_image _ (Icc_subset_domain _ hs)
      · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
        show φ.chart (L.plaque c q) ∈ _
        rw [L.coupon_eq_chart hT.subset_image c hq]
        exact coupon_mem_image c hq
    · rintro x (hx | hx)
      · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
        obtain ⟨s, hs, -, hst, -, -⟩ := L.exists_mem_Icc e ht
        refine ⟨L.strand e s, Or.inl (mem_iUnion.2 ⟨ribbonIndex T e, s, hs, ?_⟩), ?_⟩
        · exact congrArg (L.strand · s) ((ribbonIndex T).symm_apply_apply e)
        · rw [← hst, L.curve_eq_chart hT.subset_image e ht]
      · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hx
        rw [← unitSquare_eq] at hq
        exact ⟨L.plaque c q, Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩),
          L.coupon_eq_chart hT.subset_image c hq⟩
  coupons_eq := by
    have hfun : ∀ c, (φ.chart ∘ unitSquare.domRestrict (L.plaque c) : unitSquare → M) =
        fun q : unitSquare => T.1.coupon c q := fun c =>
      funext fun q => L.coupon_eq_chart hT.subset_image c q.2
    ext w
    constructor
    · rintro ⟨_, ⟨c, rfl⟩, hw, hs⟩
      refine ⟨c, hw.trans (arrow_colouringOf T c), ?_⟩
      rw [← hfun c]
      exact hs
    · rintro ⟨c, hw, hs⟩
      refine ⟨_, ⟨c, rfl⟩, hw.trans (arrow_colouringOf T c).symm, ?_⟩
      rw [← hfun c] at hs
      exact hs
  exists_strand z hz := by
    obtain ⟨r, s, hs, a, ha, b, hb, c, hzr⟩ :=
      (L.drawing hT).mem_strands_graph_iff.1 hz
    set e := (ribbonIndex T).symm r with he
    have hs' : s ∈ T.1.domain e := Icc_subset_domain e hs
    rw [hzr]
    refine ⟨e, s, hs', a, ha, L.curve_eq_chart hT.subset_image e hs', ?_, rfl,
      L.isPositiveFrame_drawn hT.subset_image e hs' ha hb c⟩
    show φ.push (L.strand e s) ((a * outward true) • deriv (L.strand e) s) = a • T.1.velocity e s
    rw [L.deriv_strand hT.subset_image e hs', L.strand_eq e s hs', RibbonGraphB.outward, if_pos rfl,
      mul_one, map_smul, φ.push_pull (hT.subset_image (curve_mem_image e hs'))]
  strand_mem e t ht r hr := by
    obtain ⟨s, hs, -, hst, hdst, -⟩ := L.exists_mem_Icc e ht
    refine ⟨φ.push (L.strand e s) (L.framing e s),
      (L.drawing hT).mem_strands_graph_iff.2 ⟨ribbonIndex T e, s, hs, r, hr, 1, one_pos, 0, ?_⟩⟩
    have he : (ribbonIndex T).symm (ribbonIndex T e) = e := (ribbonIndex T).symm_apply_apply e
    have hx : T.1.curve e t = φ.chart (L.strand ((ribbonIndex T).symm (ribbonIndex T e)) s) := by
      rw [he, ← hst, L.curve_eq_chart hT.subset_image e ht]
    refine RibbonGraphB.sigma_tangent_ext hx ?_
    show (_, _, _) = (φ.push (L.strand ((ribbonIndex T).symm (ribbonIndex T e)) s)
        ((r * outward true) • deriv (L.strand ((ribbonIndex T).symm (ribbonIndex T e))) s),
      φ.push (L.strand ((ribbonIndex T).symm (ribbonIndex T e)) s)
        ((1 : ℝ) • L.framing ((ribbonIndex T).symm (ribbonIndex T e)) s +
          (0 : ℝ) • deriv (L.strand ((ribbonIndex T).symm (ribbonIndex T e))) s),
      T.1.strandColour ((ribbonIndex T).symm (ribbonIndex T e)))
    rw [he, one_smul, zero_smul, add_zero, RibbonGraphB.outward, if_pos rfl, mul_one, map_smul,
      ← hst, ← hdst, L.deriv_strand hT.subset_image e ht, L.strand_eq e t ht,
      φ.push_pull (hT.subset_image (curve_mem_image e ht))]

end Lift

/-- **A picture exists in an upright chart.** -/
theorem exists_isPictureOf (hT : IsUprightIn φ T) :
    ∃ T' : RibbonGraphB.InManifold V o, IsPictureOf T T' :=
  let ⟨L⟩ := exists_lift hT.subset_image
  ⟨_, L.isPictureOf hT⟩

end RibbonSkein.OtherBridge
