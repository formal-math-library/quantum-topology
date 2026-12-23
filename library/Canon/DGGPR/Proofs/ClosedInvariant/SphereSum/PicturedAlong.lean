/-
Pictures of ribbon graphs seen through a map.
-/
import Canon.DGGPR.Proofs.ClosedInvariant.SphereSum.PictureDrawing
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.ExactPicture
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Reframe

/-!
# Pictures along maps

A graph given by curves and squares in one manifold is pictured by a ribbon graph of a second
along a map, when the map carries its points and coupons onto those of the ribbon graph and its
directions and bands onto directions and vectors that are positive frames with the normals.  This
does not see the framings beyond their sides, so it passes between readings of one ribbon graph
by motions and by maps that are one another's germs at the graph.

## Main definitions

* `DGGPR.SphereSum.IsPicturedAlong`

## Main results

* `DGGPR.SphereSum.IsPicturedAlong.comp`
* `DGGPR.SphereSum.IsPicturedAlong.reframe`: bands on the same sides give the same picture.
* `DGGPR.SphereSum.IsPicturedAlong.exists_drawing`: such a graph reads a drawing.
-/

open CategoryTheory MonoidalCategory Set Filter Function Module
open scoped Manifold ContDiff Topology

noncomputable section

universe v u

namespace DGGPR.SphereSum

open Canon (ClosedEmbeddedRibbonGraph CouponColour EmbeddedRibbonGraph IsPositiveFrame)
open Canon.Skein (RibbonPicture)
open RibbonSkein.OtherBridge (IsPictureOf frame3 labelArrow)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E3 N] [IsManifold (𝓡 3) ∞ N]

/-- Along `F` the ribbon graph `T` is a picture of the graph `S`: `F` carries the points and
coupons of `S` onto those of `T`, and the direction of a strand and its band to a direction of `T`
and a vector that form a positive frame with the normal. -/
structure IsPicturedAlong {o : Manifold.Orientation (𝓡 3) N} (F : M → N)
    (S : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M)
    (T : RibbonGraphB.InManifold C o) : Prop where
  /-- The points go onto the points. -/
  carrier_eq : T.carrier = F '' S.1.image
  /-- The coupons go onto the coupons. -/
  coupons_eq : T.coupons = {w | ∃ c, w.2 = labelArrow (S.1.label c) ∧
    RibbonGraphB.IsSameCoupon (fun q : RibbonGraphB.unitSquare => F (S.1.coupon c q)) w.1}
  /-- Every point of a strand comes from one, with a positive frame. -/
  exists_strand : ∀ z ∈ T.strands, ∃ e, ∃ t ∈ S.1.domain e, ∃ r : ℝ, 0 < r ∧
    z.1 = F (S.1.curve e t) ∧
    (z.2.1 : E3) = mfderiv (𝓡 3) (𝓡 3) F (S.1.curve e t) (r • S.1.velocity e t) ∧
    z.2.2.2 = S.1.strandColour e ∧
    IsPositiveFrame (o.toFun z.1) (frame3 (x := z.1) z.2.1
      (mfderiv (𝓡 3) (𝓡 3) F (S.1.curve e t) (S.1.band e t).2) z.2.2.1)
  /-- Every point of a strand goes to one. -/
  strand_mem : ∀ e, ∀ t ∈ S.1.domain e, ∀ r : ℝ, 0 < r → ∃ n : E3,
    (⟨F (S.1.curve e t), mfderiv (𝓡 3) (𝓡 3) F (S.1.curve e t) (r • S.1.velocity e t), n,
      S.1.strandColour e⟩ :
      Σ x : N, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ T.strands

/-- Along the identity this is being a picture. -/
theorem isPicturedAlong_id_iff {o : Manifold.Orientation (𝓡 3) M}
    {S : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M}
    {T : RibbonGraphB.InManifold C o} : IsPicturedAlong id S T ↔ IsPictureOf S T := by
  constructor
  · intro hP
    refine ⟨hP.carrier_eq.trans (image_id _), hP.coupons_eq, fun z hz => ?_, fun e t ht r hr => ?_⟩
    · obtain ⟨e, t, ht, r, hr, h1, h2, h3, h4⟩ := hP.exists_strand z hz
      rw [mfderiv_id] at h2 h4
      exact ⟨e, t, ht, r, hr, h1, h2, h3, h4⟩
    · obtain ⟨n, hn⟩ := hP.strand_mem e t ht r hr
      rw [mfderiv_id] at hn
      exact ⟨n, hn⟩
  · intro hP
    refine ⟨hP.carrier_eq.trans (image_id _).symm, hP.coupons_eq, fun z hz => ?_,
      fun e t ht r hr => ?_⟩
    · obtain ⟨e, t, ht, r, hr, h1, h2, h3, h4⟩ := hP.exists_strand z hz
      refine ⟨e, t, ht, r, hr, h1, ?_, h3, ?_⟩
      · rw [mfderiv_id]; exact h2
      · rw [mfderiv_id]; exact h4
    · obtain ⟨n, hn⟩ := hP.strand_mem e t ht r hr
      refine ⟨n, ?_⟩
      rw [mfderiv_id]
      exact hn

/-- **Composition.** If `g` carries the picture of `S'` onto that of `S` and `F'` has at the
points of `S'` the germs of `F` after `g`, a picture of `S` along `F` is one of `S'` along
`F'`. -/
theorem IsPicturedAlong.comp {P : Type*} [TopologicalSpace P] [ChartedSpace E3 P]
    [IsManifold (𝓡 3) ∞ P] {o : Manifold.Orientation (𝓡 3) N} {F : M → N}
    {S : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M} {T : RibbonGraphB.InManifold C o}
    (h : IsPicturedAlong F S T) {S' : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) P}
    {g : P → M} (hmap : (RibbonPicture.ofGraph S'.1).map g = RibbonPicture.ofGraph S.1)
    {F' : P → N} (hg : ∀ x ∈ S'.1.image, MDifferentiableAt (𝓡 3) (𝓡 3) g x)
    (hF : ∀ x ∈ S'.1.image, MDifferentiableAt (𝓡 3) (𝓡 3) F (g x))
    (hF' : ∀ x ∈ S'.1.image, F' =ᶠ[𝓝 x] F ∘ g) :
    IsPicturedAlong F' S' T := by
  have hmem : ∀ e, ∀ t ∈ S'.1.domain e, S'.1.curve e t ∈ S'.1.image := fun e t ht =>
    .inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩)
  have hval : ∀ x ∈ S'.1.image, F' x = F (g x) := fun x hx => (hF' x hx).self_of_nhds
  have hd : ∀ x ∈ S'.1.image, ∀ v : E3,
      (mfderiv (𝓡 3) (𝓡 3) F' x v : E3) =
        mfderiv (𝓡 3) (𝓡 3) F (g x) (mfderiv (𝓡 3) (𝓡 3) g x v) := fun x hx v => by
    rw [(hF' x hx).mfderiv_eq, mfderiv_comp x (hF x hx) (hg x hx)]
    rfl
  -- a point of a strand of the one is a point of a strand of the other
  have hto : ∀ e, ∀ t ∈ S'.1.domain e, ∀ r : ℝ, 0 < r → ∃ e₀, ∃ t₀ ∈ S.1.domain e₀, ∃ r₀ : ℝ,
      0 < r₀ ∧ g (S'.1.curve e t) = S.1.curve e₀ t₀ ∧
      (mfderiv (𝓡 3) (𝓡 3) g (S'.1.curve e t) (r • S'.1.velocity e t) : E3) =
        r₀ • S.1.velocity e₀ t₀ ∧
      (mfderiv (𝓡 3) (𝓡 3) g (S'.1.curve e t) (S'.1.band e t).2 : E3) = (S.1.band e₀ t₀).2 ∧
      S'.1.strandColour e = S.1.strandColour e₀ := by
    intro e t ht r hr
    obtain ⟨e₀, t₀, ht₀, r₀, hr₀, he⟩ := (congrArg RibbonPicture.ribbons hmap).subset
      (mem_image_of_mem _ (show (S'.1.band e t, (⟨S'.1.curve e t, r • S'.1.velocity e t⟩ :
        TangentBundle (𝓡 3) P), S'.1.strandColour e) ∈ (RibbonPicture.ofGraph S'.1).ribbons from
          ⟨e, t, ht, r, hr, rfl⟩))
    obtain ⟨h1, h2⟩ := Prod.mk.inj he
    obtain ⟨h2, h3⟩ := Prod.mk.inj h2
    exact ⟨e₀, t₀, ht₀, r₀, hr₀, congrArg (fun v : TangentBundle (𝓡 3) M => v.proj) h1,
      congrArg (fun v : TangentBundle (𝓡 3) M => (v.2 : E3)) h2,
      congrArg (fun v : TangentBundle (𝓡 3) M => (v.2 : E3)) h1, h3⟩
  have himage : g '' S'.1.image = S.1.image := by
    have := congrArg RibbonPicture.points hmap
    rwa [RibbonPicture.points_map, RibbonPicture.points_ofGraph,
      RibbonPicture.points_ofGraph] at this
  refine ⟨?_, ?_, fun z hz => ?_, fun e t ht r hr => ?_⟩
  · rw [h.carrier_eq, ← himage, image_image]
    exact image_congr fun x hx => (hval x hx).symm
  · rw [h.coupons_eq]
    have hc : ∀ c, (fun q : RibbonGraphB.unitSquare => F' (S'.1.coupon c q)) =
        fun q : RibbonGraphB.unitSquare => F (g (S'.1.coupon c q)) := fun c => funext fun q =>
      hval _ (S'.1.coupon_mem_image c (by
        obtain ⟨⟨h1, h2⟩, h3, h4⟩ := q.2
        exact ⟨⟨h1, h3⟩, h2, h4⟩))
    have hsq : ∀ q : RibbonGraphB.unitSquare, (q : ℝ × ℝ) ∈ Icc (0 : ℝ × ℝ) 1 := fun q => by
      obtain ⟨⟨h1, h2⟩, h3, h4⟩ := q.2
      exact ⟨⟨h1, h3⟩, h2, h4⟩
    have key : ∀ c' c, ((g ∘ fun p : Icc (0 : ℝ × ℝ) 1 => S'.1.coupon c' p), S'.1.label c') =
        ((fun p : Icc (0 : ℝ × ℝ) 1 => S.1.coupon c p), S.1.label c) →
        labelArrow (S'.1.label c') = labelArrow (S.1.label c) ∧
        (fun q : RibbonGraphB.unitSquare => F' (S'.1.coupon c' q)) =
          fun q : RibbonGraphB.unitSquare => F (S.1.coupon c q) := fun c' c he => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj he
      exact ⟨congrArg labelArrow h2, (hc c').trans (funext fun q =>
        congrArg F (congrFun h1 ⟨q.1, hsq q⟩))⟩
    ext w
    constructor
    · rintro ⟨c, hw, hs⟩
      obtain ⟨_, ⟨c', rfl⟩, he⟩ := (congrArg RibbonPicture.coupons hmap).symm.subset
        (show ((fun p : Icc (0 : ℝ × ℝ) 1 => S.1.coupon c p), S.1.label c) ∈ _ from ⟨c, rfl⟩)
      obtain ⟨e1, e2⟩ := key c' c he
      exact ⟨c', hw.trans e1.symm, e2 ▸ hs⟩
    · rintro ⟨c', hw, hs⟩
      obtain ⟨c, he⟩ := (congrArg RibbonPicture.coupons hmap).subset
        (mem_image_of_mem _ (show ((fun p : Icc (0 : ℝ × ℝ) 1 => S'.1.coupon c' p), S'.1.label c')
          ∈ (RibbonPicture.ofGraph S'.1).coupons from ⟨c', rfl⟩))
      obtain ⟨e1, e2⟩ := key c' c he.symm
      exact ⟨c, hw.trans e1, e2 ▸ hs⟩
  · obtain ⟨e₀, t₀, ht₀, r₀, hr₀, h1, h2, h3, h4⟩ := h.exists_strand z hz
    obtain ⟨_, ⟨e, t, ht, r, hr, rfl⟩, he⟩ := (congrArg RibbonPicture.ribbons hmap).symm.subset
      (show (S.1.band e₀ t₀, (⟨S.1.curve e₀ t₀, r₀ • S.1.velocity e₀ t₀⟩ :
        TangentBundle (𝓡 3) M), S.1.strandColour e₀) ∈ (RibbonPicture.ofGraph S.1).ribbons from
          ⟨e₀, t₀, ht₀, r₀, hr₀, rfl⟩)
    obtain ⟨k1, k2⟩ := Prod.mk.inj he
    obtain ⟨k2, k3⟩ := Prod.mk.inj k2
    have p1 : g (S'.1.curve e t) = S.1.curve e₀ t₀ :=
      congrArg (fun v : TangentBundle (𝓡 3) M => v.proj) k1
    have p2 : (mfderiv (𝓡 3) (𝓡 3) g (S'.1.curve e t) (r • S'.1.velocity e t) : E3) =
        r₀ • S.1.velocity e₀ t₀ := congrArg (fun v : TangentBundle (𝓡 3) M => (v.2 : E3)) k2
    have p3 : (mfderiv (𝓡 3) (𝓡 3) g (S'.1.curve e t) (S'.1.band e t).2 : E3) =
        (S.1.band e₀ t₀).2 := congrArg (fun v : TangentBundle (𝓡 3) M => (v.2 : E3)) k1
    refine ⟨e, t, ht, r, hr, ?_, ?_, h3.trans k3.symm, ?_⟩
    · rw [h1, hval _ (hmem e t ht), p1]
    · rw [hd _ (hmem e t ht), h2, ← p2, ← p1]
    · have key : (mfderiv (𝓡 3) (𝓡 3) F' (S'.1.curve e t) (S'.1.band e t).2 : E3) =
          mfderiv (𝓡 3) (𝓡 3) F (S.1.curve e₀ t₀) (S.1.band e₀ t₀).2 :=
        (hd _ (hmem e t ht) _).trans (by rw [p3, p1])
      exact (congrArg (fun v : E3 => IsPositiveFrame (o.toFun z.1)
        (frame3 (x := z.1) z.2.1 v z.2.2.1)) key).mpr h4
  · obtain ⟨e₀, t₀, ht₀, r₀, hr₀, p1, p2, -, p4⟩ := hto e t ht r hr
    obtain ⟨n, hn⟩ := h.strand_mem e₀ t₀ ht₀ r₀ hr₀
    refine ⟨n, ?_⟩
    convert hn using 2
    · rw [hval _ (hmem e t ht), p1]
    · refine heq_of_eq (Prod.ext ?_ (Prod.ext rfl p4))
      show (mfderiv (𝓡 3) (𝓡 3) F' _ (r • S'.1.velocity e t) : E3) = _
      rw [hd _ (hmem e t ht), p2, p1]

/-- **Bands on the same sides give the same picture.**  If every new band makes with the direction
and the normals a positive frame, the graph framed by the new fields has the same picture. -/
theorem IsPicturedAlong.reframe {o : Manifold.Orientation (𝓡 3) N} {F : E3 → N}
    {S : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) E3}
    {T : RibbonGraphB.InManifold C o} (h : IsPicturedAlong F S T) {W : S.1.Strand → ℝ → E3}
    (hW : S.1.IsFramingField W)
    (hpos : ∀ e, ∀ t ∈ S.1.domain e, ∀ z ∈ T.strands, ∀ r : ℝ, 0 < r →
      z.1 = F (S.1.curve e t) →
      (z.2.1 : E3) = mfderiv (𝓡 3) (𝓡 3) F (S.1.curve e t) (r • S.1.velocity e t) →
      IsPositiveFrame (o.toFun z.1) (frame3 (x := z.1) z.2.1
        (mfderiv (𝓡 3) (𝓡 3) F (S.1.curve e t) (S.1.band e t).2) z.2.2.1) →
      IsPositiveFrame (o.toFun z.1) (frame3 (x := z.1) z.2.1
        (mfderiv (𝓡 3) (𝓡 3) F (S.1.curve e t) (W e t)) z.2.2.1)) :
    IsPicturedAlong F ⟨S.1.reframe hW, S.2⟩ T := by
  have hc : (S.1.reframe hW).curve = S.1.curve := by
    funext e t
    rcases e with i | i <;> rfl
  have hv : (S.1.reframe hW).velocity = S.1.velocity := by
    funext e t
    rcases e with i | i <;> rfl
  have hb : ∀ e t, ((S.1.reframe hW).band e t).2 = W e t := by
    rintro (i | i) t <;> rfl
  have hk : ∀ e, (S.1.reframe hW).strandColour e = S.1.strandColour e := by
    rintro (i | i) <;> rfl
  refine ⟨?_, h.coupons_eq, fun z hz => ?_, fun e t ht r hr => ?_⟩
  · rw [h.carrier_eq]
    show _ = F '' ((⋃ e, _ '' _) ∪ _)
    rw [hc]
    rfl
  · obtain ⟨e, t, ht, r, hr, h1, h2, h3, h4⟩ := h.exists_strand z hz
    refine ⟨e, t, ht, r, hr, h1.trans (by rw [hc]), h2.trans (by rw [hc, hv]),
      h3.trans (hk e).symm, ?_⟩
    have key : (mfderiv (𝓡 3) (𝓡 3) F ((S.1.reframe hW).curve e t)
        ((S.1.reframe hW).band e t).2 : E3) = mfderiv (𝓡 3) (𝓡 3) F (S.1.curve e t) (W e t) := by
      rw [hc]
      exact congrArg (fun v : E3 => (mfderiv (𝓡 3) (𝓡 3) F (S.1.curve e t) v : E3)) (hb e t)
    exact (congrArg (fun v : E3 => IsPositiveFrame (o.toFun z.1)
      (frame3 (x := z.1) z.2.1 v z.2.2.1)) key).mpr (hpos e t ht z hz r hr h1 h2 h4)
  · obtain ⟨n, hn⟩ := h.strand_mem e t ht r hr
    refine ⟨n, ?_⟩
    rw [hc, hv, hk]
    exact hn

/-- **A pictured graph is carried onto a drawing** of its picture. -/
theorem IsPicturedAlong.exists_drawing [BraidedCategory C] [Canon.RibbonCategory C] {N : Type}
    [TopologicalSpace N] [T2Space N] [CompactSpace N] [Nonempty N] [ChartedSpace E3 N]
    [IsManifold (𝓡 3) ∞ N] {o : Manifold.Orientation (𝓡 3) N} {F : M → N}
    {S : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) M} {T : RibbonGraphB.InManifold C o}
    [Nonempty M] (h : IsPicturedAlong F S T) {V : Set M} (hV : IsOpen V) (hSV : S.1.image ⊆ V)
    (hinj : InjOn F V) (hl : ∀ x ∈ V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ F x) :
    ∃ (Q : RibbonGraphB.InManifold.Drawing C o) (RQ : Q.diagram.Realisation), Q.graph = T ∧
      EmbeddedRibbonGraph.IsCarriedBy F S.1 (RQ.embedded Q.diagram.colourLabelling
        Q.isEmbeddingOn Q.support_subset_nhd Q.diagram.not_isFree_empty).1 := by
  set g := invFunOn F V with hgdef
  have hW : IsOpen (F '' V) := Manifold.isOpen_image_of_forall_isLocalDiffeomorphAt hV hl
  have hgl : ∀ y ∈ F '' V, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ g y := by
    rintro _ ⟨x, hx, rfl⟩
    exact Manifold.isLocalDiffeomorphAt_invFunOn hV hinj hx (hl x hx)
  have hginj : InjOn g (F '' V) := fun a ha b hb e => by
    rw [← invFunOn_eq ha, ← invFunOn_eq hb]
    exact congrArg F e
  have hleft : ∀ x ∈ V, g (F x) = x := hinj.leftInvOn_invFunOn
  obtain ⟨S', hn, hS'W, hc, hmap⟩ := EmbeddedRibbonGraph.exists_map_ofGraph_eq hW hginj hgl S.1
    (fun x hx => ⟨F x, mem_image_of_mem F (hSV hx), hleft x (hSV hx)⟩)
  set S₁ : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3) N := ⟨S', hn.trans S.2⟩
  have hid : IsPicturedAlong id S₁ T := by
    refine h.comp (S' := S₁) (g := g) hmap
      (fun y hy => (hgl y (hS'W hy)).mdifferentiableAt (by simp)) (fun y hy => ?_) fun y hy => ?_
    · exact (hl _ (invFunOn_mem (hS'W hy))).mdifferentiableAt (by simp)
    · filter_upwards [hW.mem_nhds (hS'W hy)] with z hz
      exact (invFunOn_eq hz).symm
  obtain ⟨Q, RQ, hQ, hcar⟩ :=
    RibbonSkein.OtherBridge.exists_drawing_isCarriedBy S₁ (isPicturedAlong_id_iff.1 hid)
  have hFS : EmbeddedRibbonGraph.IsCarriedBy F S.1 S₁.1 :=
    hc.symm_of_leftInverse hV hSV (fun x hx => (hl x hx).contMDiffAt.contMDiffWithinAt)
      (fun x hx => ((hl x (hSV hx)).bijective_mfderiv (by simp)).1) fun y hy =>
      ⟨(hgl y (hS'W hy)).mdifferentiableAt (by simp), by
        filter_upwards [hW.mem_nhds (hS'W hy)] with z hz using invFunOn_eq hz⟩
  exact ⟨Q, RQ, hQ, hFS.trans_of_contMDiffOn (g := id)
    (fun x hx => (hl x (hSV hx)).mdifferentiableAt (by simp)) isOpen_univ (subset_univ _)
    contMDiff_id.contMDiffOn (fun y _ => by
      show Injective (mfderiv (𝓡 3) (𝓡 3) id y)
      rw [mfderiv_id]
      exact fun _ _ h => h) hcar⟩

end DGGPR.SphereSum

end
