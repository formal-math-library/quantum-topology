import Canon.Bridge.Proofs.SpinModular.Pair.Encircled

/-!
# The circle round a bundle in the chart, with its picture

The flat circle round a unit framed bundle, framed radially, is isotopic to a graph of which the
picture in the chart is known exactly: outside the open cube it is that of the bundle, inside the
closed cube it is the lines over the places with the tilted circle, and away from the middle
heights it consists of straight lines.

## Main results

* `Export.Encircled.exists_picture`
-/

noncomputable section

open CategoryTheory MonoidalCategory Set Function Real
open scoped Manifold ContDiff

namespace Export.Encircled

open Canon Canon.Skein Canon.Skein.Encircled Canon.Skein.RibbonLevel Canon.CylinderProfile
  Canon.RibbonValue
open Canon.Skein.RibbonExamples (Space)

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The circle in the chart.** A unit framed bundle with the radially framed flat circle round
it is isotopic to a graph that shows, outside the open cube, what the bundle shows in the chart,
inside the closed cube the lines and the tilted circle, and straight rows away from the middle
heights. -/
theorem exists_picture (o : Bool) (R : ClosedGraph C) {s : List (TangleEnd C)}
    (h : R.1.IsDiscBundle 2 s)
    (hu : ∀ a, ∀ u ∈ R.1.domain a, R.1.curve a u ∈ bundleCylinder 2 →
      ∃ b : ℝ, |b| = 1 ∧ ((R.1.band a u).2 : Space) = b • EuclideanSpace.single 0 1)
    (U : C)
    (hd : Disjoint ((flat (fun _ => π) 0 contDiff_const (by simp)).toLink o).toFramedLink.image
      R.1.image) :
    ∃ S : ClosedGraph C,
      (withLoops R _ (fun _ => U) hd).IsIsotopic S ∧
      (RibbonPicture.ofGraph S.1).restrict modelBoxᶜ =
        (RibbonPicture.ofGraph R.bundleCharted.1).restrict modelBoxᶜ ∧
      (RibbonPicture.ofGraph S.1).restrict closedBox = picture o s (fun _ => 1) chartField U ∧
      ∀ a b : ℝ, -(4 / 3) ≤ a → b ≤ 4 / 3 → b ≤ -(1 / 3) ∨ 1 / 3 ≤ a →
        IsStraightRow (RibbonPicture.ofGraph S.1) s (lane s.length) a b := by
  set P := flat (fun _ => π) 0 contDiff_const (by simp)
  have hd₁ : Disjoint (tilted.toLink o).toFramedLink.image R.1.image := by
    refine h.disjoint_twistWall.symm.mono_left ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    refine ⟨?_, ?_⟩
    · show (tilted.curve o t) 0 ^ 2 + (tilted.curve o t) 1 ^ 2 = 1
      simp only [curve, point, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination sin (tilted.angle t) ^ 2 * side_mul_self o +
        cos_sq_add_sin_sq (tilted.angle t)
    · show |tilted.curve o t 2| ≤ 1
      simpa [curve, point, tilted] using (abs_tiltHeight_le t).trans (by norm_num)
  have hd₂ : Disjoint (planarTilted o).toFramedLink.image R.1.image := by
    refine Eq.subst (motive := fun A => Disjoint A R.1.image) ?_ hd₁
    simp only [FramedLink.image, FramedLink.support, image_iUnion, ← range_comp]
    rfl
  have h1 := withLoops_isIsotopic_cylinder o R h.disjoint_twistWall P tilted
    (fun t => by simp [P, flat, pi_pos]) rfl (fun t => by simp [P, flat])
    (fun t => (abs_tiltHeight_le t).trans (by norm_num)) U hd hd₁
  have h2 := withLoops_isIsotopic_of_framings R (tilted.toLink o) (fun _ => planarField)
    (fun _ => isFraming_planarField o) (fun _ => areFramingsHomotopic_planarField o)
    (fun _ => U) hd₁ hd₂
  set X : ClosedGraph C := withLoops R (planarTilted o).toFramedLink (fun _ => U) hd₂
  set L := chartPicture (RibbonPicture.ofGraph
    ((planarTilted o).toFramedLink.toRibbonGraph
      (Coupon := CouponColour C) fun _ => U).1)
  have hX : RibbonPicture.ofGraph X.bundleCharted.1 =
      L.union (chartPicture (RibbonPicture.ofGraph R.1)) := by
    rw [ClosedEmbeddedRibbonGraph.ofGraph_bundleCharted]
    refine (congrArg chartPicture (RibbonPicture.ofGraph_union _ R.1
      (hd₂.mono_left (FramedLink.image_toRibbonGraph _ _).le))).trans ?_
    exact Prod.ext (image_union ..) (by
      simp only [chartPicture, RibbonPicture.map_union]; rfl)
  have hLc : L.coupons = ∅ := by
    refine subset_empty_iff.1 ?_
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact c.elim0
  have hLr : L.ribbons = RibbonPicture.strandRibbon (circleBand o chartField) (Icc 0 1) U :=
    chartPicture_planarTilted o U
  have hLlow : ∀ d ∈ L.ribbons, |d.framed.proj 1| ≤ 1 / 4 := fun d hd => by
    rw [hLr] at hd
    obtain ⟨t, -, q, -, rfl⟩ := hd
    exact (circlePoint_eq_arm o t).1
  have hLmem : ∀ d ∈ L.ribbons, d.framed.proj ∈ modelBox := fun d hd => by
    rw [hLr] at hd
    obtain ⟨t, -, q, -, rfl⟩ := hd
    exact circlePoint_mem_modelBox o t
  refine ⟨X.bundleCharted, Relation.EqvGen.trans _ _ _ h1
    (Relation.EqvGen.trans _ _ _ h2 X.isIsotopic_bundleCharted), ?_, ?_, fun a b ha hb hab => ?_⟩
  · rw [hX, ClosedEmbeddedRibbonGraph.ofGraph_bundleCharted, RibbonPicture.restrict_union]
    refine Prod.ext (union_eq_right.2 ?_) (union_eq_right.2 ?_)
    · exact fun d hd => absurd (hLmem d hd.1) hd.2
    · exact fun c hc => absurd hc.1 (by rw [hLc]; exact notMem_empty c)
  · rw [hX, RibbonPicture.restrict_union, h.restrict_chartPicture hu]
    refine Prod.ext ?_ ?_
    · show _ ∪ (linesPicture s).1 = _ ∪ _
      rw [union_comm]
      refine congrArg₂ (· ∪ ·) rfl ((Set.ext fun d => ⟨fun hd => hd.1, fun hd => ?_⟩).trans hLr)
      exact ⟨hd, fun i => (hLmem d hd i).le⟩
    · show (L.restrict closedBox).coupons ∪ ∅ = ∅
      rw [union_empty]
      exact subset_empty_iff.1 fun c hc => hLc ▸ hc.1
  · have hrow : IsStraightRow (chartPicture (RibbonPicture.ofGraph R.1)) s (lane s.length) a b :=
      h.isStraightRow_chartPicture hu ha hb
    refine hrow.congr ?_
    rw [hX, RibbonPicture.restrict_union]
    refine Prod.ext (union_eq_right.2 ?_) (union_eq_right.2 ?_)
    · rintro d ⟨hd, hm⟩
      have := abs_le.1 (hLlow d hd)
      rcases hab with hab | hab <;> linarith [hm.2.2.1, hm.2.2.2]
    · exact fun c hc => absurd hc.1 (by rw [hLc]; exact notMem_empty c)

end Export.Encircled

end
