import Canon.Bridge.Proofs.CGP.Picture.ChartChange
import Canon.Bridge.Proofs.CGP.Picture.LiftGraph
import Canon.Bridge.Proofs.CGP.Picture.ShownLabel
import Canon.Bridge.Proofs.Skein.Ribbon.BoxSpace
import Canon.Bridge.Proofs.Skein.Ribbon.PictureUnique
import Canon.Bridge.Proofs.Skein.Ribbon.Upright
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.CarriedIsotopy
import Canon.Other.Proofs.Lemmas.Skein.KinkValue

/-!
# A graph that shows the figure of a diagram is the graph of the diagram

A closed graph in space that lies in the box and shows there the figure of a closed diagram has
the drawing of the diagram in the box as a picture. So the graph of the diagram in space, with
colours and labels carried by a ribbon functor, is isotopic to the graph with colours and labels
carried likewise.

## Main results

* `RibbonSkein.OtherBridge.isPictureOf_boxDrawing`
* `CGP.Bridge.RibbonTransfer.isIsotopic_of_showsFigure`
* `CGP.Bridge.RibbonTransfer.isDrawing_substitute`
-/

universe v v' u u'

open CategoryTheory MonoidalCategory Set
open scoped Manifold ContDiff

noncomputable section

namespace RibbonSkein.OtherBridge

open Canon (ClosedEmbeddedRibbonGraph CouponColour PreservesOrientationAt standardOrientation
  IsPositiveFrame)
open Canon.Skein (IsPositiveEmbedding columnBox)
open RibbonGraphB (unitSquare Boundary Diagram IsSameCoupon outward)

/-- The identity of space keeps the orientation. -/
theorem isPositiveEmbedding_id_euclidean :
    IsPositiveEmbedding (Manifold.Orientation.euclidean 3).toOther
      (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) := by
  rw [Manifold.Orientation.toOther_euclidean]
  exact Canon.Skein.Closure.isPositiveEmbedding_identity

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- The drawing of a closed diagram in the box between the heights `-1` and `1`. -/
def boxDrawing (D : Diagram (Boundary.empty : Boundary V) Boundary.empty) :
    RibbonGraphB.InManifold.Drawing V (Manifold.Orientation.euclidean 3) :=
  ⟨(D, univ, (boxSpace isPositiveEmbedding_id_euclidean).chart), isOpen_univ, subset_univ _,
    (boxSpace isPositiveEmbedding_id_euclidean).contMDiffOn,
    (boxSpace isPositiveEmbedding_id_euclidean).injOn,
    (boxSpace isPositiveEmbedding_id_euclidean).preservesAt⟩

variable {T : ClosedEmbeddedRibbonGraph V (CouponColour V) (𝓡 3)
      (EuclideanSpace ℝ (Fin 3))}
  {D : Diagram (Boundary.empty : Boundary V) Boundary.empty}

/-- The range of a square is the image of the square. -/
private theorem range_domRestrict {X : Type*} (w : ℝ × ℝ → X) :
    (range fun q : unitSquare => w q) = w '' unitSquare :=
  (range_comp w Subtype.val).trans (congrArg _ Subtype.range_coe)

/-- Squares that are one coupon have one range. -/
private theorem range_eq_of_isSameCoupon {X : Type*} {w w' : unitSquare → X}
    (h : IsSameCoupon w w') : range w = range w' := by
  obtain ⟨ρ, hρ, -, -⟩ := h
  refine (subset_antisymm ?_ ?_)
  · rintro x ⟨q, rfl⟩
    obtain ⟨q', rfl⟩ := ρ.surjective q
    exact ⟨q', hρ q'⟩
  · rintro x ⟨q, rfl⟩
    exact ⟨ρ q, (hρ q).symm⟩

/-- **A graph in the box that shows the figure of a diagram has its drawing as a picture.** -/
theorem isPictureOf_boxDrawing (hT : T.1.image ⊆ columnBox (-1) 1)
    (hshow : ShowsFigure id (-1) 1 T D.figure) : IsPictureOf T (boxDrawing D).graph := by
  set Φ := boxSpace (o := Manifold.Orientation.euclidean 3) isPositiveEmbedding_id_euclidean
    with hΦ
  have hbox : ∀ x ∈ columnBox (-1) 1, ∃ p ∈ Icc (0 : ℝ × ℝ × ℝ) 1, Φ.chart p = x := fun x hx => by
    rw [← image_slabChart_Icc neg_one_lt_one'] at hx
    exact hx
  -- the coupons in the two forms
  have hcoupon : ∀ j : Fin T.1.numCoupons, ∃ w ∈ D.figure.2, w.2 = labelArrow (T.1.label j) ∧
      IsSameCoupon (Φ.chart ∘ w.1) fun q : unitSquare => T.1.coupon j q := fun j => by
    have hq : ((0 : ℝ), (0 : ℝ)) ∈ Icc (0 : ℝ × ℝ) 1 := ⟨le_refl _, ⟨zero_le_one, zero_le_one⟩⟩
    exact hshow.coupon_subset (fun p => T.1.coupon j p, T.1.label j)
      ⟨⟨j, rfl⟩, ⟨⟨_, hq⟩, hT (Or.inr (mem_iUnion.2 ⟨j, mem_image_of_mem _ hq⟩))⟩⟩
  have hcovered : ∀ w ∈ D.figure.2, ∃ j : Fin T.1.numCoupons,
      w.2 = labelArrow (T.1.label j) ∧
        IsSameCoupon (Φ.chart ∘ w.1) fun q : unitSquare => T.1.coupon j q := fun w hw => by
    obtain ⟨c, ⟨⟨j, hj⟩, -⟩, h1, h2⟩ := hshow.coupon_covered w hw
    obtain ⟨h3, h4⟩ := Prod.mk.inj hj
    refine ⟨j, h1.trans (congrArg labelArrow h4.symm), ?_⟩
    rw [show c.1 = fun p : Icc (0 : ℝ × ℝ) 1 => T.1.coupon j p from h3.symm] at h2
    exact h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the points
    show Φ.chart '' D.support = T.1.image
    apply subset_antisymm
    · rintro _ ⟨p, hp | hp, rfl⟩
      · obtain ⟨r, s, hs, rfl⟩ := mem_iUnion.1 hp
        obtain ⟨-, e, t, ht, he⟩ := exists_strand_of_mem isPositiveEmbedding_id_euclidean hshow
          (z := (D.strand r s, _, _, D.colouring.ribbon r))
          ⟨r, s, hs, 1, one_pos, 1, one_pos, 0, rfl⟩
        exact Or.inl (mem_iUnion.2 ⟨e, t, ht, he⟩)
      · obtain ⟨c, q, hq, rfl⟩ := mem_iUnion.1 hp
        obtain ⟨j, -, hj⟩ := hcovered _ ⟨c, rfl⟩
        have h : Φ.chart (D.plaque c q) ∈ range fun q : unitSquare => T.1.coupon j q :=
          range_eq_of_isSameCoupon hj ▸ ⟨⟨q, hq⟩, rfl⟩
        rw [range_domRestrict] at h
        exact Or.inr (mem_iUnion.2 ⟨j, unitSquare_eq ▸ h⟩)
    · rintro x (hx | hx)
      · obtain ⟨e, t, ht, rfl⟩ := mem_iUnion.1 hx
        obtain ⟨p, hp, hpx⟩ := hbox _ (hT (Or.inl hx))
        obtain ⟨⟨_, ⟨r, s, hs, _, _, _, _, _, rfl⟩, hzp⟩, -⟩ :=
          shows_data isPositiveEmbedding_id_euclidean hshow e ht hp hpx.symm
        exact ⟨p, Or.inl (mem_iUnion.2 ⟨r, s, hs, hzp⟩), hpx⟩
      · obtain ⟨j, q, hq, rfl⟩ := mem_iUnion.1 hx
        obtain ⟨_, ⟨c, rfl⟩, -, hs⟩ := hcoupon j
        obtain ⟨⟨q', hq'⟩, hq''⟩ : T.1.coupon j q ∈
            range (Φ.chart ∘ fun q : unitSquare => D.plaque c q) := by
          rw [show range (Φ.chart ∘ fun q : unitSquare => D.plaque c q) = _ from
            range_eq_of_isSameCoupon hs]
          exact ⟨⟨q, unitSquare_eq ▸ hq⟩, rfl⟩
        exact ⟨_, Or.inr (mem_iUnion.2 ⟨c, mem_image_of_mem _ hq'⟩), hq''⟩
  · -- the coupons
    ext w
    constructor
    · rintro ⟨w₀, hw₀, h1, h2⟩
      obtain ⟨j, h3, h4⟩ := hcovered w₀ hw₀
      exact ⟨j, h1.trans h3, h4.symm.trans h2⟩
    · rintro ⟨j, h1, h2⟩
      obtain ⟨w₀, hw₀, h3, h4⟩ := hcoupon j
      exact ⟨w₀, hw₀, h1.trans h3.symm, h4.trans h2⟩
  · -- every point of the ribbons comes from a strand
    rintro z ⟨z₀, hz₀, rfl⟩
    obtain ⟨hp, e, t, ht, he⟩ := exists_strand_of_mem isPositiveEmbedding_id_euclidean hshow hz₀
    obtain ⟨-, hdata⟩ := shows_data isPositiveEmbedding_id_euclidean hshow e ht hp he
    obtain ⟨hcol, a, ha, hτ, hdet⟩ := hdata z₀ hz₀ rfl
    have hx : T.1.curve e t ∈ Φ.image := ⟨z₀.1, mem_univ _, he.symm⟩
    have hinv : Φ.inv (T.1.curve e t) = z₀.1 := by rw [he, Φ.inv_chart (mem_univ z₀.1)]
    have hpush : ∀ v : EuclideanSpace ℝ (Fin 3), Φ.push z₀.1 (Φ.pull (T.1.curve e t) v) = v :=
      fun v => by
      rw [← hinv]
      exact Φ.push_pull hx v
    refine ⟨e, t, ht, a, ha, he.symm, ?_, hcol, ?_⟩
    · show Φ.push z₀.1 z₀.2.1 = a • T.1.velocity e t
      rw [hτ, map_smul, hpush]
    · have h : 0 < RibbonGraphB.det3 z₀.2.1 (Φ.pull (T.1.curve e t) (T.1.band e t).2)
          z₀.2.2.1 := by
        rw [hτ]
        simp only [RibbonGraphB.det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hdet ⊢
        nlinarith [mul_pos ha hdet]
      have hf := (Φ.isPositiveFrame_push_iff (mem_univ z₀.1) _ _ _).2 h
      exact Eq.mp (congrArg (fun u : EuclideanSpace ℝ (Fin 3) =>
        IsPositiveFrame ((Manifold.Orientation.euclidean 3).toFun (Φ.chart z₀.1))
          (frame3 (x := Φ.chart z₀.1) (Φ.push z₀.1 z₀.2.1) u (Φ.push z₀.1 z₀.2.2.1)))
        (hpush _)) hf
  · -- every point of a strand carries a coloured vector
    intro e t ht r hr
    obtain ⟨p, hp, hpx⟩ := hbox _ (hT (Or.inl (mem_iUnion.2 ⟨e, t, ht, rfl⟩)))
    obtain ⟨⟨z, hz, hzp⟩, hdata⟩ :=
      shows_data isPositiveEmbedding_id_euclidean hshow e ht hp hpx.symm
    obtain ⟨hcol, a, ha, hτ, -⟩ := hdata z hz hzp
    have hx : T.1.curve e t ∈ Φ.image := ⟨p, mem_univ _, hpx⟩
    have hinv : Φ.inv (T.1.curve e t) = p := by rw [← hpx, Φ.inv_chart (mem_univ p)]
    obtain ⟨k, s, hs, a', ha', b, hb, c, rfl⟩ := hz
    refine ⟨Φ.push (D.strand k s) (b • D.framing k s + c • deriv (D.strand k) s), ?_⟩
    refine ⟨_, ⟨k, s, hs, r / a * a', mul_pos (div_pos hr ha) ha', b, hb, c, rfl⟩, ?_⟩
    refine RibbonGraphB.sigma_tangent_ext ((congrArg Φ.chart hzp).trans hpx)
      (Prod.ext ?_ (Prod.ext rfl hcol))
    show Φ.push (D.strand k s) ((r / a * a' * outward (D.graph.dir k)) • deriv (D.strand k) s) = _
    rw [mul_assoc, mul_smul, map_smul, show ((a' * outward (D.graph.dir k)) • deriv (D.strand k) s)
      = _ from hτ, map_smul, smul_smul, div_mul_cancel₀ _ ha.ne', show D.strand k s = p from hzp,
      ← hinv, Φ.push_pull hx]

end RibbonSkein.OtherBridge

namespace CGP.Bridge.RibbonTransfer

open Canon (ClosedEmbeddedRibbonGraph CouponColour RibbonCategory)
open RibbonSkein.OtherBridge (ShowsFigure boxDrawing isPictureOf_boxDrawing
  exists_upright_chart exists_lift_graph_eq not_isFree_graphOf)
open RibbonGraphB (isEmbeddingOn_ofCoords3)
open RibbonGraphB.Diagram.Realisation (isEmbeddingOn_slabChart isIsotopic_slabChart)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] {C' : Type u'} [Category.{v'} C'] [MonoidalCategory C']
  [RightRigidCategory C'] [BraidedCategory C'] [RibbonCategory C']
  {Φ : C ⥤ C'} [Φ.Braided] (Tr : RibbonTransfer Φ)

/-- **The graph in space of a diagram is isotopic to a graph in the box that shows its figure**,
with colours and labels carried by the functor. -/
theorem isIsotopic_of_showsFigure
    {T : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3)
      (EuclideanSpace ℝ (Fin 3))}
    {D : RibbonGraphB.Diagram (RibbonGraphB.Boundary.empty : RibbonGraphB.Boundary C)
      RibbonGraphB.Boundary.empty}
    (R : D.Realisation) (hT : T.1.image ⊆ Canon.Skein.columnBox (-1) 1)
    (hshow : ShowsFigure id (-1) 1 T D.figure) :
    (R.embedded (Tr.labelling D.colouring) isEmbeddingOn_ofCoords3 (subset_univ _)
      D.not_isFree_empty).IsIsotopic (T.substitute Φ.obj Tr.translateCoupon) := by
  obtain ⟨φ, hφ⟩ := exists_upright_chart (o := Manifold.Orientation.euclidean 3) T isOpen_univ
    (subset_univ _) (D₀ := id) contMDiff_id.contMDiffOn (injOn_id _)
    (fun x _ => by
      rw [Manifold.Orientation.toOther_euclidean]
      exact Canon.Skein.Closure.isPositiveEmbedding_identity.preservesOrientation_differential x)
  obtain ⟨L, hL⟩ := exists_lift_graph_eq hφ (isPictureOf_boxDrawing hT hshow)
  obtain ⟨R'⟩ := RibbonGraphB.Diagram.exists_realisation (L.diagram hφ)
  refine Relation.EqvGen.trans _ _ _
    (isIsotopic_slabChart R (Tr.labelling D.colouring)) ?_
  have h1 := RibbonGraphB.Diagram.Realisation.isCarriedBy_of_image_eq
    (Λ' := Tr.labelling D.colouring) (Λ := Tr.labelling (L.diagram hφ).colouring) Φ.obj
    (fun _ => rfl) (fun _ => rfl) (fun c c' he ha => Tr.labelling_lab_eq _ _ he ha) R R'
    isEmbeddingOn_slabChart (subset_univ _) D.not_isFree_empty
    (RibbonSkein.OtherBridge.boxSpace
      RibbonSkein.OtherBridge.isPositiveEmbedding_id_euclidean).preservesAt
    φ.isEmbeddingOn (L.support_subset_nhd hφ) (not_isFree_graphOf T) φ.preservesAt
    (congrArg RibbonGraphB.InManifold.figure hL).symm
  have h2 := L.isCarriedBy_embedded hφ R' Φ.obj Tr.translateCoupon
    (Tr.labelling (L.diagram hφ).colouring) (fun _ => rfl) (Tr.labelling_colouringOf T)
  exact Relation.EqvGen.trans _ _ _ (Canon.EmbeddedRibbonGraph.IsCarriedBy.isIsotopic h1)
    (Canon.EmbeddedRibbonGraph.IsCarriedBy.isIsotopic h2)

/-- A graph drawn by a word, with colours and labels carried by the functor, is drawn by the
translated word. -/
theorem isDrawing_substitute {T : ClosedEmbeddedRibbonGraph C (CouponColour C) (𝓡 3)
      (EuclideanSpace ℝ (Fin 3))}
    {s t : List (Canon.TangleEnd C)} {d : Canon.SlicedTangle C (CouponColour C) s t}
    (h : Canon.Skein.IsDrawing (Canon.Skein.RibbonPicture.ofGraph T.1) d) :
    Canon.Skein.IsDrawing
      (Canon.Skein.RibbonPicture.ofGraph (T.substitute Φ.obj Tr.translateCoupon).1)
      (Tr.mapDiagram d) := by
  rw [Canon.Skein.RibbonPicture.ofGraph_substitute]
  exact h.mapColours

end CGP.Bridge.RibbonTransfer

end
