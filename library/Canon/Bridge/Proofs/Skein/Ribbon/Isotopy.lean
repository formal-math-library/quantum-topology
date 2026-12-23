import Canon.Bridge.Proofs.Skein.Ribbon.IsotopyRead
import Canon.Bridge.Proofs.Skein.Ribbon.PictureFamily
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.UnionIsotopy

/-!
# Pictures of isotopic graphs

An equivalence relation of ribbon graphs which holds between the ends of every smooth family of
diagrams in one drawing holds between all pictures of isotopic closed graphs, provided every
closed graph is upright in some chart of space: the times at which one chart serves are open, so
the class of the picture is locally constant in time.

## Main results

* `RibbonSkein.OtherBridge.IsPictureOf.of_hasPieces`: pictures do not see the numbering.
* `RibbonSkein.OtherBridge.rel_of_isIsotopic`: pictures of isotopic graphs are related.
-/

universe v u

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour)
open RibbonGraphB (Diagram Boundary)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {T T' : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M}
  {A B : RibbonGraphB.InManifold V o}

/-- **Pictures do not see the numbering** of the pieces. -/
theorem IsPictureOf.of_hasPieces (h : T'.1.HasPieces T.1 T.1.loop T.1.edge T.1.coupon)
    (hA : IsPictureOf T A) : IsPictureOf T' A := by
  have him : T'.1.image = T.1.image := h.image_eq_image
  obtain ⟨eL, eE, eC, hl, he, hc, hL, hE, hC⟩ := h
  have hdom : ∀ e, T'.1.domain (Sum.map eL eE e) = T.1.domain e := by rintro (i | i) <;> rfl
  have hcol : ∀ e, T'.1.strandColour (Sum.map eL eE e) = T.1.strandColour e := by
    rintro (i | i)
    exacts [hl i, he i]
  have hband : ∀ e, ∀ t ∈ T.1.domain e, T'.1.band (Sum.map eL eE e) t = T.1.band e t := by
    rintro (i | i) t ht
    exacts [hL i t, hE i t ht]
  have hcurve : ∀ e, ∀ t ∈ T.1.domain e, T'.1.curve (Sum.map eL eE e) t = T.1.curve e t :=
    fun e t ht => congrArg Bundle.TotalSpace.proj (hband e t ht)
  have hvel : ∀ e, ∀ t ∈ T.1.domain e,
      T'.1.velocity (Sum.map eL eE e) t = T.1.velocity e t := by
    intro e t ht
    unfold Canon.EmbeddedRibbonGraph.velocity
    rw [hdom e]
    exact congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1)
      (mfderivWithin_congr (fun u hu => hcurve e u hu) (hcurve e t ht))
  have hfun : ∀ c, (fun q : RibbonGraphB.unitSquare => T'.1.coupon (eC c) q) =
      fun q : RibbonGraphB.unitSquare => T.1.coupon c q :=
    fun c => funext fun q => hC c q (unitSquare_eq ▸ q.2)
  refine ⟨hA.carrier_eq.trans him.symm, ?_, ?_, ?_⟩
  · rw [hA.coupons_eq]
    ext w
    constructor
    · rintro ⟨c, h1, h2⟩
      refine ⟨eC c, by rw [hc c]; exact h1, ?_⟩
      rw [hfun c]
      exact h2
    · rintro ⟨c', h1, h2⟩
      obtain ⟨c, rfl⟩ := eC.surjective c'
      rw [hc c] at h1
      rw [hfun c] at h2
      exact ⟨c, h1, h2⟩
  · intro z hz
    obtain ⟨e, t, ht, r, hr, hz1, hz2, hz3, hz4⟩ := hA.exists_strand z hz
    refine ⟨Sum.map eL eE e, t, (hdom e).symm ▸ ht, r, hr, hz1.trans (hcurve e t ht).symm,
      hz2.trans (congrArg (r • ·) (hvel e t ht).symm), hz3.trans (hcol e).symm, ?_⟩
    rw [hband e t ht]
    exact hz4
  · intro e' t ht r hr
    obtain ⟨e, rfl⟩ : ∃ e, Sum.map eL eE e = e' := by
      rcases e' with i | i
      · exact ⟨Sum.inl (eL.symm i), by simp⟩
      · exact ⟨Sum.inr (eE.symm i), by simp⟩
    rw [hdom e] at ht
    obtain ⟨n, hn⟩ := hA.strand_mem e t ht r hr
    refine ⟨n, ?_⟩
    rw [hcol e, hvel e t ht]
    refine Eq.mpr (congrArg (· ∈ A.strands) ?_) hn
    exact RibbonGraphB.sigma_tangent_ext (hcurve e t ht) rfl

section Relation

variable [T2Space M] {R : RibbonGraphB.InManifold V o → RibbonGraphB.InManifold V o → Prop}
  (hR : Equivalence R)
  (hdrawn : ∀ (P P' : RibbonGraphB.InManifold.Drawing V o)
    (F : Diagram.Family (Boundary.empty : Boundary V) Boundary.empty (Icc (0 : ℝ) 1)),
    P'.nhd = P.nhd → P'.chart = P.chart →
    F.diagram 0 (left_mem_Icc.2 zero_le_one) = P.diagram →
    F.diagram 1 (right_mem_Icc.2 zero_le_one) = P'.diagram →
    (∀ t (ht : t ∈ Icc (0 : ℝ) 1), (F.diagram t ht).support ⊆ P.nhd) → R P.graph P'.graph)
  (hC : ∀ S : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M,
    ∃ φ : SpaceChart o, IsUprightIn φ S)

omit [T2Space M] in
include hdrawn hC in
/-- Two pictures of one graph are related. -/
theorem rel_of_pictures (hA : IsPictureOf T A) (hB : IsPictureOf T B) : R A B := by
  obtain ⟨φ, hφ⟩ := hC T
  obtain ⟨P, P', F, h1, h2, h3, h4, h5, rfl, rfl⟩ := exists_family_of_pictures hφ hA hB
  exact hdrawn P P' F h1 h2 h3 h4 h5

include hR hdrawn hC in
/-- Within an interval of time in one chart the pictures of a step are related. -/
theorem StepFamily.rel_of_le (F : StepFamily T) {φ : SpaceChart o} {a b : ℝ} (hab : a < b)
    (h : ∀ s ∈ Icc a b, IsUprightIn φ (F.member s)) (hA : IsPictureOf (F.member a) A)
    (hB : IsPictureOf (F.member b) B) : R A B := by
  obtain ⟨G, hG⟩ := F.exists_family hab h
  have hm : ∀ {r : ℝ}, r ∈ Icc (0 : ℝ) 1 → a + r * (b - a) ∈ Icc a b := fun {r} hr =>
    ⟨by nlinarith [hr.1, hr.2], by nlinarith [hr.1, hr.2]⟩
  obtain ⟨L₀, h₀⟩ := hG 0 (left_mem_Icc.2 zero_le_one) (hm (left_mem_Icc.2 zero_le_one))
  obtain ⟨L₁, h₁⟩ := hG 1 (right_mem_Icc.2 zero_le_one) (hm (right_mem_Icc.2 zero_le_one))
  have key := hdrawn (L₀.drawing (h _ (hm (left_mem_Icc.2 zero_le_one))))
    (L₁.drawing (h _ (hm (right_mem_Icc.2 zero_le_one)))) G rfl rfl h₀.symm h₁.symm fun t ht => by
      obtain ⟨L, hL⟩ := hG t ht (hm ht)
      rw [← hL]
      exact L.support_subset_nhd _
  have e0 : a + (0 : ℝ) * (b - a) = a := by ring
  have e1 : a + (1 : ℝ) * (b - a) = b := by ring
  have p0 := L₀.isPictureOf (h _ (hm (left_mem_Icc.2 zero_le_one)))
  have p1 := L₁.isPictureOf (h _ (hm (right_mem_Icc.2 zero_le_one)))
  replace hA : IsPictureOf (F.member (a + 0 * (b - a))) A := by rw [e0]; exact hA
  replace hB : IsPictureOf (F.member (a + 1 * (b - a))) B := by rw [e1]; exact hB
  exact hR.trans (rel_of_pictures hdrawn hC hA p0)
    (hR.trans key (rel_of_pictures hdrawn hC p1 hB))

include hR hdrawn hC in
/-- The pictures of a step at any two times are related. -/
theorem StepFamily.rel (F : StepFamily T) {a b : ℝ} (hA : IsPictureOf (F.member a) A)
    (hB : IsPictureOf (F.member b) B) : R A B := by
  have hex : ∀ s, ∃ P : RibbonGraphB.InManifold V o, IsPictureOf (F.member s) P := fun s =>
    let ⟨φ, hφ⟩ := hC (F.member s)
    exists_isPictureOf hφ
  choose pic hpic using hex
  have hloc : ∀ s, ∀ᶠ u in 𝓝 s, R (pic s) (pic u) := fun s => by
    obtain ⟨φ, hφ⟩ := hC (F.member s)
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (F.isOpen_setOf_isUprightIn φ) s hφ
    filter_upwards [Metric.ball_mem_nhds s hε] with u hu
    have hup : ∀ x ∈ uIcc s u, IsUprightIn φ (F.member x) := fun x hx =>
      hball ((convex_ball s ε).ordConnected.uIcc_subset (Metric.mem_ball_self hε) hu hx)
    rcases lt_trichotomy s u with hsu | rfl | hus
    · exact F.rel_of_le hR hdrawn hC hsu (fun x hx => hup x (Icc_subset_uIcc hx)) (hpic s) (hpic u)
    · exact hR.refl _
    · exact hR.symm (F.rel_of_le hR hdrawn hC hus (fun x hx => hup x (Icc_subset_uIcc' hx))
        (hpic u) (hpic s))
  have hopen : IsOpen {s | R (pic a) (pic s)} := isOpen_iff_mem_nhds.2 fun s hs =>
    Filter.mem_of_superset (hloc s) fun u hu => hR.trans hs hu
  have hclosed : IsClosed {s | R (pic a) (pic s)} := by
    refine ⟨isOpen_iff_mem_nhds.2 fun s hs => Filter.mem_of_superset (hloc s) fun u hu hau => hs ?_⟩
    exact hR.trans hau (hR.symm hu)
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨a, hR.refl _⟩
  exact hR.trans (rel_of_pictures hdrawn hC hA (hpic a))
    (hR.trans (eq_univ_iff_forall.1 huniv b) (rel_of_pictures hdrawn hC (hpic b) hB))

include hR hdrawn hC in
/-- **Pictures of isotopic graphs are related.** -/
theorem rel_of_isIsotopic (h : T.IsIsotopic T') (hA : IsPictureOf T A) (hB : IsPictureOf T' B) :
    R A B := by
  induction h generalizing A B with
  | rel S S' hstep =>
    obtain ⟨loop, edge, coupon, hl, he, hc, hS, hl0, he0, hc0, h1⟩ := hstep
    let F : StepFamily S := ⟨loop, edge, coupon, hl, he, hc, hS, hl0, he0, hc0⟩
    exact F.rel hR hdrawn hC (a := 0) (b := 1) (hA.of_hasPieces F.hasPieces_member_zero)
      (hB.of_hasPieces (F.hasPieces_of_time h1).symm)
  | refl S => exact rel_of_pictures hdrawn hC hA hB
  | symm S S' _ ih => exact hR.symm (ih hB hA)
  | trans S S' S'' _ _ ih ih' =>
    obtain ⟨φ, hφ⟩ := hC S'
    obtain ⟨C, hC'⟩ := exists_isPictureOf hφ
    exact hR.trans (ih hA hC') (ih' hC' hB)

end Relation

end RibbonSkein.OtherBridge
