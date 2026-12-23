/-
Pictures of graphs given by curves and squares, read from their decorated points.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Bridge.Proofs.Skein.Ribbon.SpaceLift
import Canon.Bridge.Proofs.Skein.Ribbon.Surjective
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.Frame
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.Incidence
import Canon.Other.Proofs.Lemmas.Skein.RibbonModule.Picture

/-!
# Pictures of graphs read from their decorated points

A ribbon graph in a manifold is a picture of a graph given by curves and squares as soon as the
points of its ribbons and the decorated points of the strands match, and the coupons do.

## Main results

* `RibbonSkein.OtherBridge.IsPictureOf.exists_ribbon`,
  `RibbonSkein.OtherBridge.IsPictureOf.exists_of_ribbon`: the two directions of a picture.
* `RibbonSkein.OtherBridge.isPictureOf_of_ribbons`: the criterion.
* `RibbonSkein.OtherBridge.isPositiveFrame_frame3_euclidean_iff`: positive frames of space.
-/

open CategoryTheory MonoidalCategory Set Module
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour IsPositiveFrame)
open Canon.Skein (RibbonPicture RibbonPoint)

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3) M} {T' : RibbonGraphB.InManifold V o}

/-- Every point of the ribbons of a picture has a decorated point. -/
theorem IsPictureOf.exists_ribbon (h : IsPictureOf T T')
    {z : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V} (hz : z ∈ T'.strands) :
    ∃ q ∈ (RibbonPicture.ofGraph T.1).ribbons, q.framed.proj = z.1 ∧ q.colour = z.2.2.2 ∧
      (∃ r : ℝ, 0 < r ∧ (z.2.1 : EuclideanSpace ℝ (Fin 3)) = r • q.direction.2) ∧
      IsPositiveFrame (o.toFun z.1) (frame3 (x := z.1) z.2.1 q.framed.2 z.2.2.1) := by
  obtain ⟨e, t, ht, r, hr, hp, hv, hc, hf⟩ := h.exists_strand z hz
  refine ⟨_, ⟨e, t, ht, 1, one_pos, rfl⟩, hp.symm, hc.symm, ⟨r, hr, ?_⟩, hf⟩
  exact hv.trans (congrArg (r • ·) (one_smul ℝ (T.1.velocity e t)).symm)

/-- Every decorated point gives a point of the ribbons of a picture. -/
theorem IsPictureOf.exists_of_ribbon (h : IsPictureOf T T') {q : RibbonPoint V (𝓡 3) M}
    (hq : q ∈ (RibbonPicture.ofGraph T.1).ribbons) :
    ∃ z ∈ T'.strands, q.framed.proj = z.1 ∧ q.colour = z.2.2.2 ∧
      (∃ r : ℝ, 0 < r ∧ (z.2.1 : EuclideanSpace ℝ (Fin 3)) = r • q.direction.2) ∧
      IsPositiveFrame (o.toFun z.1) (frame3 (x := z.1) z.2.1 q.framed.2 z.2.2.1) := by
  obtain ⟨e, t, ht, r, hr, rfl⟩ := hq
  obtain ⟨n, hn⟩ := h.strand_mem e t ht r hr
  obtain ⟨e', t', ht', r', -, hp, -, -, hf⟩ := h.exists_strand _ hn
  refine ⟨_, hn, rfl, rfl, ⟨1, one_pos, (one_smul ℝ _).symm⟩, ?_⟩
  exact (T.1.band_eq_of_curve_eq ht ht' hp).symm ▸ hf

omit T in
/-- With a point of the ribbons of a ribbon graph come the positive multiples of its direction. -/
theorem exists_smul_mem_strands {z : Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V}
    (hz : z ∈ T'.strands) {a : ℝ} (ha : 0 < a) :
    ∃ n : EuclideanSpace ℝ (Fin 3), (⟨z.1, a • z.2.1, n, z.2.2.2⟩ :
      Σ x : M, TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × V) ∈ T'.strands := by
  obtain ⟨T₀, h⟩ := exists_graph_isPictureOf T'
  obtain ⟨x, v, w, c⟩ := z
  obtain ⟨e, t, ht, r, hr, hp, hv, hc, -⟩ := h.exists_strand _ hz
  obtain ⟨n, hn⟩ := h.strand_mem e t ht (a * r) (mul_pos ha hr)
  refine ⟨n, ?_⟩
  obtain rfl : x = T₀.1.curve e t := hp
  obtain rfl : c = T₀.1.strandColour e := hc
  have e' : (a • v : EuclideanSpace ℝ (Fin 3)) = (a * r) • T₀.1.velocity e t :=
    (congrArg (a • ·) hv).trans (smul_smul a r _)
  exact e' ▸ hn

/-- **A picture read from decorated points.** -/
theorem isPictureOf_of_ribbons
    (h₁ : ∀ z ∈ T'.strands, ∃ q ∈ (RibbonPicture.ofGraph T.1).ribbons,
      q.framed.proj = z.1 ∧ q.colour = z.2.2.2 ∧
      (∃ r : ℝ, 0 < r ∧ (z.2.1 : EuclideanSpace ℝ (Fin 3)) = r • q.direction.2) ∧
      IsPositiveFrame (o.toFun z.1) (frame3 (x := z.1) z.2.1 q.framed.2 z.2.2.1))
    (h₂ : ∀ q ∈ (RibbonPicture.ofGraph T.1).ribbons, ∃ z ∈ T'.strands,
      q.framed.proj = z.1 ∧ q.colour = z.2.2.2 ∧
      ∃ r : ℝ, 0 < r ∧ (z.2.1 : EuclideanSpace ℝ (Fin 3)) = r • q.direction.2)
    (h₃ : T'.coupons = {w | ∃ c, w.2 = labelArrow (T.1.label c) ∧
      RibbonGraphB.IsSameCoupon (fun q : RibbonGraphB.unitSquare => T.1.coupon c q) w.1}) :
    IsPictureOf T T' := by
  refine ⟨?_, h₃, fun z hz => ?_, fun e t ht r hr => ?_⟩
  · rw [← RibbonGraphB.InManifold.support_eq_carrier, RibbonGraphB.InManifold.support_eq_figure,
      ← RibbonPicture.points_ofGraph T.1]
    refine congrArg₂ (· ∪ ·) (Set.ext fun x => ⟨?_, ?_⟩) (Set.ext fun x => ⟨?_, ?_⟩)
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨q, hq, he, -⟩ := h₁ z hz
      exact ⟨q, hq, he⟩
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨z, hz, he, -⟩ := h₂ q hq
      exact ⟨z, hz, he.symm⟩
    · intro hx
      obtain ⟨w, hw, hxw⟩ := mem_iUnion₂.1 hx
      obtain ⟨c, -, hs⟩ := h₃.subset hw
      obtain ⟨p, rfl⟩ := hs.range_eq.subset hxw
      exact mem_iUnion₂.2 ⟨_, ⟨c, rfl⟩,
        ⟨⟨p, (unitSquare_eq ▸ p.2)⟩, rfl⟩⟩
    · intro hx
      obtain ⟨_, ⟨c, rfl⟩, ⟨p, hp⟩, rfl⟩ := mem_iUnion₂.1 hx
      exact mem_iUnion₂.2 ⟨(fun q : RibbonGraphB.unitSquare => T.1.coupon c q,
        labelArrow (T.1.label c)), h₃.superset ⟨c, rfl, .refl _⟩,
        ⟨p, unitSquare_eq ▸ hp⟩, rfl⟩
  · obtain ⟨q, ⟨e, t, ht, r, hr, rfl⟩, hp, hc, ⟨r', hr', hv⟩, hf⟩ := h₁ z hz
    exact ⟨e, t, ht, r' * r, mul_pos hr' hr, hp.symm, hv.trans (smul_smul r' r _), hc.symm, hf⟩
  · obtain ⟨⟨x, v, w, c⟩, hz, hp, hc, r', hr', hv⟩ := h₂ _ ⟨e, t, ht, r, hr, rfl⟩
    obtain ⟨n, hn⟩ := exists_smul_mem_strands hz (inv_pos.2 hr')
    refine ⟨n, ?_⟩
    obtain rfl : T.1.curve e t = x := hp
    obtain rfl : T.1.strandColour e = c := hc
    have e' : (r'⁻¹ • v : EuclideanSpace ℝ (Fin 3)) = r • T.1.velocity e t :=
      (congrArg (r'⁻¹ • ·) hv).trans (inv_smul_smul₀ hr'.ne' _)
    exact e' ▸ hn

/-- Three vectors of space are a positive frame exactly when their determinant is positive. -/
theorem isPositiveFrame_frame3_euclidean_iff (p a b c : EuclideanSpace ℝ (Fin 3)) :
    IsPositiveFrame ((Manifold.Orientation.euclidean 3).toFun p) (frame3 (x := p) a b c) ↔
      0 < a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
        a 2 * (b 0 * c 1 - b 1 * c 0) := by
  have e : (Manifold.Orientation.euclidean 3).toFun p = Canon.euclideanOrientation 3 :=
    congrFun (congrArg Canon.ManifoldOrientation.orient
      (Manifold.Orientation.toOther_euclidean 3)) p
  rw [e]
  refine (Canon.isPositiveFrame_euclidean_det _).trans (iff_of_eq (congrArg (0 < ·) ?_))
  rw [Matrix.det_fin_three]
  simp [frame3]
  ring

end RibbonSkein.OtherBridge

end
