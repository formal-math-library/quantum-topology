import Canon.Bridge.Proofs.SpinModular.Pair.Value
import Canon.Bridge.Proofs.Skein.Ribbon.PictureOf
import Canon.Bridge.Proofs.Skein.Ribbon.ShownPicture
import Canon.Manifold.Orientation.Euclidean
import Canon.Lemmas.RibbonGraph.InManifoldFigure
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture

/-!
# The picture of a graph with loops

A ribbon graph whose figure is that of a picture of a closed graph with ribbons over a framed link
added is a picture of the closed graph with those loops.

## Main results

* `Export.UnionPicture.isPictureOf_withLoops`
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB
open scoped Manifold ContDiff

noncomputable section

namespace Export.UnionPicture

open Canon (CouponColour IsPositiveFrame FramedLink)
open Canon.RibbonValue (withLoops)
open Canon.Skein.RibbonLevel (ClosedGraph)
open Canon.Skein (RibbonPicture RibbonPoint)
open RibbonSkein.OtherBridge

/-- Euclidean space of dimension three. -/
private abbrev Space : Type := EuclideanSpace ℝ (Fin 3)
/-- The standard orientation of space. -/
private abbrev o₃ : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3)) :=
  Manifold.Orientation.euclidean 3

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {T : ClosedGraph C} {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
  {col : Fin K.numComponents → C} {A B : InManifold C o₃}

/-- **The picture of a graph with loops.** -/
theorem isPictureOf_withLoops (hd : Disjoint K.image T.1.image) (hA : IsPictureOf T A)
    {S : Set (Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C)}
    (hcoupons : B.coupons = A.coupons) (hstrands : B.strands = A.strands ∪ S)
    (hS : ∀ z ∈ S, ∃ i t, ∃ r : ℝ, 0 < r ∧ z.1 = K.curve i t ∧
      (z.2.1 : Space) = r • Canon.curveVelocity (𝓡 3) (K.curve i) t ∧ z.2.2.2 = col i ∧
      IsPositiveFrame ((o₃).toFun z.1) (frame3 (x := z.1) z.2.1 (K.band i t).2 z.2.2.1))
    (hK : ∀ i t, ∀ r : ℝ, 0 < r → ∃ n : Space,
      (⟨K.curve i t, r • Canon.curveVelocity (𝓡 3) (K.curve i) t, n, col i⟩ :
        Σ x : Space, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) ∈ S) :
    IsPictureOf (withLoops T K col hd) B := by
  set L := (K.toRibbonGraph (Coupon := CouponColour C) col).1
  have hdL : Disjoint L.image T.1.image := by
    rwa [Canon.FramedLink.image_toRibbonGraph]
  have hU : RibbonPicture.ofGraph (withLoops T K col hd).1 =
      (RibbonPicture.ofGraph L).union (RibbonPicture.ofGraph T.1) :=
    RibbonPicture.ofGraph_union L T.1 hdL
  have hvel : ∀ i t, (L.velocity (Sum.inl i) t : Space) =
      Canon.curveVelocity (𝓡 3) (K.curve i) t := fun i t => by
    show (mfderivWithin 𝓘(ℝ) (𝓡 3) (K.curve i) univ t (1 : ℝ) : Space) = _
    rw [mfderivWithin_univ]
    rfl
  -- a point of a strand of either part is one of the union
  have hback : ∀ {b : TangentBundle (𝓡 3) Space} {v : Space} {X : C},
      (b, ⟨b.proj, v⟩, X) ∈ (RibbonPicture.ofGraph L).ribbons ∪
        (RibbonPicture.ofGraph T.1).ribbons →
      ∃ e, ∃ t ∈ (withLoops T K col hd).1.domain e, ∃ r : ℝ, 0 < r ∧
        b.proj = (withLoops T K col hd).1.curve e t ∧
        v = r • (withLoops T K col hd).1.velocity e t ∧
        (b.2 : Space) = ((withLoops T K col hd).1.band e t).2 ∧
        X = (withLoops T K col hd).1.strandColour e := by
    intro b v X h
    obtain ⟨e, t, ht, r, hr, heq⟩ := (congrArg RibbonPicture.ribbons hU).symm.subset h
    exact ⟨e, t, ht, r, hr, congrArg (fun d : RibbonPoint C (𝓡 3) Space => d.1.proj) heq,
      congrArg (fun d : RibbonPoint C (𝓡 3) Space => (d.2.1.2 : Space)) heq,
      congrArg (fun d : RibbonPoint C (𝓡 3) Space => (d.1.2 : Space)) heq,
      congrArg (fun d : RibbonPoint C (𝓡 3) Space => d.2.2) heq⟩
  refine ⟨?_, ?_, fun z hz => ?_, fun e t ht r hr => ?_⟩
  · show _ = (L.union T.1 hdL).image
    rw [Canon.EmbeddedRibbonGraph.image_union, Canon.FramedLink.image_toRibbonGraph,
      ← InManifold.support_eq_carrier, InManifold.support_eq_figure,
      ← hA.carrier_eq, ← InManifold.support_eq_carrier A, InManifold.support_eq_figure A,
      hcoupons, hstrands, image_union, union_assoc, union_left_comm]
    refine congrArg (· ∪ _) (Subset.antisymm ?_ fun x hx => ?_)
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨i, t, -, -, hzc, -⟩ := hS z hz
      exact Canon.FramedLink.mem_image.2 ⟨i, t, hzc.symm⟩
    · obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_image.1 hx
      obtain ⟨n, hn⟩ := hK i t 1 one_pos
      exact ⟨_, hn, rfl⟩
  · rw [hcoupons, hA.coupons_eq]
    have hc : (RibbonPicture.ofGraph (withLoops T K col hd).1).coupons =
        (RibbonPicture.ofGraph T.1).coupons := by
      rw [hU]
      refine union_eq_right.2 ?_
      rintro _ ⟨c, -⟩
      exact c.elim0
    ext w
    constructor
    · rintro ⟨c, hw, hc'⟩
      obtain ⟨k, hk⟩ := hc.symm.subset ⟨c, rfl⟩
      refine ⟨k, hw.trans (congrArg labelArrow (congrArg Prod.snd hk).symm), ?_⟩
      have hfun : (fun q : unitSquare => (withLoops T K col hd).1.coupon k q) =
          fun q : unitSquare => T.1.coupon c q :=
        funext fun q => congrFun (congrArg Prod.fst hk) (squarePoint q)
      rw [hfun]
      exact hc'
    · rintro ⟨c, hw, hc'⟩
      obtain ⟨k, hk⟩ := hc.subset ⟨c, rfl⟩
      refine ⟨k, hw.trans (congrArg labelArrow (congrArg Prod.snd hk).symm), ?_⟩
      have hfun : (fun q : unitSquare => T.1.coupon k q) =
          fun q : unitSquare => (withLoops T K col hd).1.coupon c q :=
        funext fun q => congrFun (congrArg Prod.fst hk) (squarePoint q)
      rw [hfun]
      exact hc'
  · rw [hstrands] at hz
    obtain ⟨x, τ, n, X⟩ := z
    rcases hz with hz | hz
    · obtain ⟨e, t, ht, r, hr, h1, h2, h3, h4⟩ := hA.exists_strand _ hz
      obtain rfl : x = T.1.curve e t := h1
      obtain ⟨e', t', ht', r', hr', c1, c2, c3, c4⟩ :=
        hback (b := T.1.band e t) (v := τ) (X := X)
          (.inr ⟨e, t, ht, r, hr, Prod.ext rfl (Prod.ext
            (Bundle.TotalSpace.ext rfl (heq_of_eq h2)) h3)⟩)
      refine ⟨e', t', ht', r', hr', c1, c2, c4, ?_⟩
      rw [← show ((T.1.band e t).2 : Space) = _ from c3]
      exact h4
    · obtain ⟨i, t, r, hr, h1, h2, h3, h4⟩ := hS _ hz
      obtain rfl : x = K.curve i t := h1
      obtain ⟨e', t', ht', r', hr', c1, c2, c3, c4⟩ :=
        hback (b := K.band i t) (v := τ) (X := X)
          (.inl ⟨Sum.inl i, t, mem_univ t, r, hr, Prod.ext rfl (Prod.ext
            (Bundle.TotalSpace.ext rfl (heq_of_eq (h2.trans (congrArg (r • ·) (hvel i t).symm))))
            h3)⟩)
      refine ⟨e', t', ht', r', hr', c1, c2, c4, ?_⟩
      rw [← show ((K.band i t).2 : Space) = _ from c3]
      exact h4
  · obtain h | h := (congrArg RibbonPicture.ribbons hU).subset ⟨e, t, ht, r, hr, rfl⟩
    · obtain ⟨e', t', -, r', hr', heq⟩ := h
      rcases e' with i | i
      · obtain ⟨n, hn⟩ := hK i t' r' hr'
        refine ⟨n, hstrands ▸ Or.inr ?_⟩
        refine Eq.mp (congrArg (· ∈ S) ?_) hn
        refine sigma_tangent_ext
          (congrArg (fun d : RibbonPoint C (𝓡 3) Space => d.1.proj) heq).symm
          (Prod.ext ?_ (Prod.ext rfl
            (congrArg (fun d : RibbonPoint C (𝓡 3) Space => d.2.2) heq).symm))
        exact (congrArg (r' • ·) (hvel i t').symm).trans
          (congrArg (fun d : RibbonPoint C (𝓡 3) Space => (d.2.1.2 : Space)) heq).symm
      · exact i.elim0
    · obtain ⟨e', t', ht', r', hr', heq⟩ := h
      obtain ⟨n, hn⟩ := hA.strand_mem e' t' ht' r' hr'
      refine ⟨n, hstrands ▸ Or.inl ?_⟩
      refine Eq.mp (congrArg (· ∈ A.strands) ?_) hn
      exact sigma_tangent_ext (congrArg (fun d : RibbonPoint C (𝓡 3) Space => d.1.proj) heq).symm
        (Prod.ext (congrArg (fun d : RibbonPoint C (𝓡 3) Space => (d.2.1.2 : Space)) heq).symm
          (Prod.ext rfl (congrArg (fun d : RibbonPoint C (𝓡 3) Space => d.2.2) heq).symm))

end Export.UnionPicture

end
