/-
The figure of the network of a fill, part by part.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.SliceFigure
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.Seam.UnionNearly

/-!
# The figure of the network of a fill

The ribbons of the network of a fill are the ribbons of the pieces other than the legs over the
common circles, the inner ribbons of the bubbles and the segments; its coupons are those of the
pieces and of the bubbles.  So its figures are the unions of theirs.

## Main results

* `FieldTheoryResults.RTDefect.SeamPieces.strandFigure_net`: the figure of a piece in the sheet.
* `FieldTheoryResults.RTDefect.SeamFill.strandFigure_network`,
  `FieldTheoryResults.RTDefect.SeamFill.image_couponFigure_network`: those of the glued network.
-/

open Set Function CategoryTheory MonoidalCategory
open DefectTQFT.FRS DefectTQFT.RTDefect
open RibbonGraphB (unitSquare IsSameCoupon)
open scoped Manifold ContDiff

noncomputable section

universe v u

namespace FieldTheoryResults.RTDefect

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {Y : WorldSheet k A}

namespace SeamPieces

variable (S : SeamPieces Y)

/-- The image of a core of a piece in the sheet. -/
abbrev imageCore (i : S.Index) (r : Fin (S.net i).graph.ribbons) (u : ℝ) : Y.carrier :=
  S.union.map i ((S.net i).strand r u).1

/-- The figure of a ribbon of a piece in the sheet, where the ribbon is inside the piece. -/
def ribbonFigure (i : S.Index) (r : Fin (S.net i).graph.ribbons) :
    Set (Σ x : Y.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) :=
  sliceFigure (S.imageCore i r)
    (coreVel (S.imageCore i r))
    ((S.net i).colouring.ribbon r)
    {u ∈ Icc (0 : ℝ) 1 | ((S.net i).strand r u).1 ∈ (𝓡∂ 2).interior (S.sheet i).carrier}

/-- The figure of a piece in the sheet is the union of those of its ribbons. -/
theorem strandFigure_net (i : S.Index) :
    pushFigure ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map (S.union.map i) id)
        ((S.net i).strandFigure (S.double i).height) = ⋃ r, S.ribbonFigure i r := by
  rw [strandFigure_eq_iUnion_sliceFigure (S.isPlacedPiece i).slice (S.isPlacedPiece i).framing,
    pushFigure, image_iUnion]
  refine iUnion_congr fun r => ?_
  refine (pushFigure_prodMap_sliceFigure (J := _) fun u _ =>
    (S.smooth i _).mdifferentiableAt (by simp)).trans ?_
  have hv : ∀ u ∈ Icc (0 : ℝ) 1,
      (mfderiv (𝓡∂ 2) (𝓡∂ 2) (S.union.map i) ((S.net i).strand r u).1
        (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun w => ((S.net i).strand r w).1) (Icc 0 1) u 1) :
          EuclideanSpace ℝ (Fin 2)) =
      mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (S.imageCore i r) (Icc 0 1) u 1 := fun u hu =>
    (mfderivWithin_comp_curve hu
      ((contMDiffOn_fst_strand (S.net i) r u hu).mdifferentiableWithinAt (by simp))
      ((S.smooth i _).mdifferentiableAt (by simp))).symm
  refine (sliceFigure_reparam (σ := id) (fun u _ => rfl) fun u hu => ⟨1, one_pos, ?_⟩).trans
    (by rw [image_id]; rfl)
  exact (hv u hu.1).trans (one_smul ℝ _).symm

/-- A ribbon which is not given up is inside the sheet where it is inside its piece. -/
theorem map_mem_interior_iff {i : S.Index} {r : Fin (S.net i).graph.ribbons}
    (hr : r ∉ range (S.slotRibbon i)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    S.imageCore i r u ∈ (𝓡∂ 2).interior Y.carrier ↔
      ((S.net i).strand r u).1 ∈ (𝓡∂ 2).interior (S.sheet i).carrier := by
  refine ⟨fun h => ?_, S.map_mem_interior⟩
  by_contra hn
  have hb := (𝓡∂ 2).compl_interior.subset hn
  have hk : ((S.net i).strand r u).1 ∈ S.union.kept i := (S.union.mem_kept_iff i _).2
    ⟨hb, fun l s z => S.core_ne_rim (Or.inr (mem_iUnion₂.2 ⟨r, hr, u, hu, rfl⟩)) l s z⟩
  exact disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary h (S.map_mem_boundary hk)

end SeamPieces

namespace SeamFill

variable {S : SeamPieces Y} (F : SeamFill S)

/-- The figure of an inner ribbon of a bubble. -/
def bubbleFigure (l : S.Seam) (r : (F.bubble l).Inner) :
    Set (Σ x : Y.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) :=
  sliceFigure ((F.bubble l).core r)
    (coreVel ((F.bubble l).core r)) A (Icc 0 1)

/-- The figure of a segment. -/
def segFigure (l : S.Seam) (s : Bool) :
    Set (Σ x : Y.carrier × ℝ, TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x ×
      TangentSpace ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) x × C) :=
  sliceFigure (F.seg l s)
    (coreVel (F.seg l s)) A (Icc 0 1)

/-- **The figure of the glued network.** -/
theorem strandFigure_network (D : Double Y) :
    F.network.strandFigure D.height =
      (⋃ i, ⋃ r ∈ (range (S.slotRibbon i))ᶜ, S.ribbonFigure i r) ∪
        ((⋃ l, ⋃ r, F.bubbleFigure l r) ∪ ⋃ l, ⋃ s, F.segFigure l s) := by
  rw [strandFigure_eq_iUnion_sliceFigure (N := F.network) (fun _ _ _ => rfl) (fun _ _ _ => rfl)]
  refine (F.gluing.ribbonEquiv.surjective.iUnion_comp _).symm.trans ?_
  have hs : ∀ (x : F.gluing.Ribbon),
      (fun u => (F.network.strand (F.gluing.ribbonEquiv x) u).1) = F.gluing.core x := fun x =>
    funext fun u => congrArg Prod.fst (F.gluing.network_strand x u)
  refine Eq.trans (iUnion_congr fun x => (?_ : _ = sliceFigure (F.gluing.core x)
    (coreVel (F.gluing.core x)) (F.gluing.colour x)
    {u ∈ Icc (0 : ℝ) 1 | F.gluing.core x u ∈ (𝓡∂ 2).interior Y.carrier})) ?_
  · rw [← hs x, ← F.gluing.network_colour x]
  rw [iUnion_sum, iUnion_sigma]
  show (⋃ P : S.Index ⊕ S.Seam, _) ∪ (⋃ p : S.Seam × Bool, _) = _
  rw [iUnion_sum, union_assoc, iUnion_prod']
  refine congrArg₂ (· ∪ ·) (iUnion_congr fun i => ?_) (congrArg₂ (· ∪ ·)
    (iUnion_congr fun l => iUnion_congr fun r => ?_)
    (iUnion_congr fun l => iUnion_congr fun s => ?_))
  · rw [biUnion_eq_iUnion]
    refine iUnion_congr fun r => ?_
    refine congrArg (sliceFigure _ _ _) (Set.ext fun u => and_congr_right fun hu => ?_)
    exact S.map_mem_interior_iff r.2 hu
  · refine (congrArg (fun col => sliceFigure _ _ col _) (F.bubble_colour l r)).trans ?_
    exact congrArg (sliceFigure _ _ _) (sep_eq_self_iff_mem_true.2 fun u hu =>
      S.openStrip_subset_interior l (F.bubble_strip l ((F.bubble l).core_mem_image r hu)))
  · exact congrArg (sliceFigure _ _ _) (sep_eq_self_iff_mem_true.2 fun u hu =>
      S.openStrip_subset_interior l (F.seg_strip l s u hu))

/-- **The coupons of the glued network under a map.** -/
theorem image_couponFigure_network {Z : Type*} (Φ : Y.carrier × ℝ → Z) :
    (fun w => (Φ ∘ w.1, w.2)) '' F.network.couponFigure =
      (⋃ i, (fun w => ((fun p => Φ (S.union.map i p.1, p.2)) ∘ w.1, w.2)) ''
          (S.net i).couponFigure) ∪
        ⋃ l, ⋃ c, {w : (unitSquare → Z) × Arrow C | w.2 = (F.bubble l).morph c ∧
          IsSameCoupon (fun q => Φ ((F.bubble l).plaque c (q : ℝ × ℝ), (0 : ℝ))) w.1} := by
  rw [image_couponFigure]
  refine (F.gluing.couponEquiv.surjective.iUnion_comp _).symm.trans ?_
  rw [iUnion_sigma]
  simp only [F.gluing.network_plaque, F.gluing.network_coupon]
  show (⋃ P : S.Index ⊕ S.Seam, _) = _
  rw [iUnion_sum]
  refine congrArg₂ (· ∪ ·) (iUnion_congr fun i => ?_) rfl
  rw [image_couponFigure]
  rfl

end SeamFill

end FieldTheoryResults.RTDefect

end
