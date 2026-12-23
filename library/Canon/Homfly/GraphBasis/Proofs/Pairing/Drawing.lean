/-
The picture of the pairing is drawn by the word of the pairing.
-/
import Canon.Homfly.GraphBasis.Proofs.Pairing.BranchCurves
import Canon.Homfly.GraphBasis.Proofs.Pairing.CouponSlices
import Canon.Homfly.GraphBasis.Proofs.Pairing.PictureLabels
import Canon.Homfly.GraphBasis.Proofs.Pairing.PictureStrands

/-!
# The drawing of the picture

For a small tilt the realised picture, read in the chart of the drawing, is made of the branches
of the pairing and of two flat coupons with the colours of the word, so it is a drawing of the
word of the pairing; in the coordinates of space it is isotopic to one.

## Main results

* `SkeinStructure.GraphBasis.Pairing.isBranched_wordPicture`: it is made of the branches.
* `SkeinStructure.GraphBasis.Pairing.exists_isIsotopic_isDrawing`: the drawing of the word.
-/

open scoped ContDiff Topology Manifold
open RibbonGraphB Set CategoryTheory MonoidalCategory
open DGGPR.Spanning (rowObj)
open RibbonDiagramB.OtherBridge (nest)
open Canon Canon.RibbonValue Canon.Skein Canon.Skein.RibbonLevel

noncomputable section

universe v u w

namespace SkeinStructure.GraphBasis.Pairing

variable {C : Type u} {G : ℕ} {c : ℝ}

/-- The colour and the direction of the ribbon of a branch against those of the branch. -/
theorem pictureColour_branchRibbon (row : List (TangleEnd C)) (l m : Fin G → C)
    (x : PairingBranch G row.length) :
    pictureColour row l m (branchRibbon x) = (branchTip row l m x).1 ∧
      ((branchTip row l m x).2 = (upDir x == (pictureGraph G row).dir (branchRibbon x))) := by
  cases x with
  | leg i =>
    refine ⟨pictureCases_leg _ _ _ i, ?_⟩
    simp [branchTip, upDir, branchRibbon, pictureCases_leg]
  | loop j e =>
    refine ⟨pictureCases_loop _ _ _ j, ?_⟩
    cases e <;> simp [branchTip, upDir, branchRibbon, pictureCases_loop]
  | hook j e =>
    refine ⟨pictureCases_hook _ _ _ j, ?_⟩
    cases e <;> simp [branchTip, upDir, branchRibbon, pictureCases_hook]

/-- The word picture with the rows of ends given up to equality. -/
theorem isWordPicture_pairing_of_eq {K : List (TangleEnd C) → List (TangleEnd C) → Type w}
    (hc : IsSmallTilt G c) {row U : List (TangleEnd C)} {L : List (C × C)} (l m : Fin G → C)
    (hU : U = row) (hL : L = (List.finRange G).map fun j => (l j, m j)) {P : SpacePicture C K}
    (hP : IsBranched P (drawnBranch hc row l m))
    {boxL : K [] (U ++ lowerEnds L)} {boxU : K (U ++ upperEnds L) []}
    (hcoup : ∀ d, d ∈ P.coupons ↔
      d = ((fun p : Icc (0 : ℝ × ℝ) 1 => drawnSquare G c false p), ⟨_, _, boxL⟩) ∨
        d = ((fun p : Icc (0 : ℝ × ℝ) 1 => drawnSquare G c true p), ⟨_, _, boxU⟩)) :
    IsWordPicture P (⟨[], .coupon boxL, []⟩ :: (linksWord U L ++ [⟨[], .coupon boxU, []⟩]))
      [] (-1) 1 := by
  subst hU hL
  exact isWordPicture_pairing hc U l m hP hcoup

/-- A point that the tilt takes into the cube is drawn inside the box. -/
theorem drawPoint_mem_box {p : ℝ × ℝ × ℝ} (h : tiltCube G c p ∈ openCube) :
    |drawPoint G c p 0| < 1 ∧ |drawPoint G c p 1| ≤ 1 ∧ |drawPoint G c p 2| < 1 := by
  rw [← drawingChart_tiltCube]
  obtain ⟨⟨⟨a0, a1⟩, b0, b1⟩, c0, c1⟩ := h
  simp only [drawingChart, abs_lt, abs_le]
  simp
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

variable [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [BraidedCategory C]
  [Canon.RibbonCategory C] (row : List (TangleEnd C)) (l m : Fin G → C)
  (f : 𝟙_ C ⟶ RibbonDiagramB.obj (nest row) ⊗ lowerLoops G l)
  (g : RibbonDiagramB.obj (nest row) ⊗ upperLoops G m ⟶ 𝟙_ C)
  (hc' : c ∈ Icc (0 : ℝ) 1) (hc : IsSmallTilt G c)

/-- The picture with the colours of the word in the chart of the drawing. -/
abbrev wordPicture : ClosedGraph C :=
  drawnPicture row l m (lowerCouponColour row l f) (upperCouponColour row m g) hc' hc
    (pictureDiagram G row l m (lowerCouponColour row l f) (upperCouponColour row m g) c
      hc').colourLabelling

/-- **The picture is made of the branches.** -/
theorem isBranched_wordPicture :
    IsBranched (RibbonPicture.ofGraph (wordPicture row l m f g hc' hc).1)
      (drawnBranch hc row l m) := by
  have hK := tiltScale_pos G
  set D := pictureDiagram G row l m (lowerCouponColour row l f) (upperCouponColour row m g) c hc'
  refine isBranched_ofGraph _ (fun x => ?_) (fun x y hy => ?_) (fun x y hy => ?_) (fun e t ht => ?_)
    fun e t ht => ?_
  · refine Continuous.continuousOn ?_
    have h : Continuous (drawPoint G c) := by unfold drawPoint; fun_prop
    exact h.comp ((x.continuous_path hc).comp (continuous_const.mul continuous_id))
  · show drawPoint G c (x.path hc (tiltScale G * y)) 1 = y
    simp [drawPoint, x.height_path hc (scaled_mem hy), mul_div_cancel_left₀ _ hK.ne']
  · have hmem := branchParam_mem hc x (scaled_mem hy)
    have hpath := path_eq_pictureCurve hc x (tiltScale G * y)
    obtain ⟨e, t, ht, he⟩ := exists_pictureStrand row l m _ _ hc' hc D.colourLabelling
      (branchRibbon x) hmem
    refine ⟨e, t, ht, he.trans (congrArg (drawPoint G c) hpath.symm), fun hy' => ?_⟩
    obtain ⟨r, s, hs, rfl, hcurve, hcol, hvel, -⟩ :=
      pictureStrand_spec row l m _ _ hc' hc D.colourLabelling e ht
    have hinj := hcurve.symm.trans he
    rw [← drawingChart_tiltCube, ← drawingChart_tiltCube] at hinj
    obtain ⟨rfl, hst⟩ := pictureCurve_injective hs hmem (injective_tiltCube G c
      (isEmbeddingOn_drawingChart.injOn (mem_univ _) (mem_univ _) hinj))
    obtain ⟨htip, hdir⟩ := pictureColour_branchRibbon row l m x
    refine ⟨hcol.trans htip, ?_⟩
    have hy'' : tiltScale G * y ∈ Ioo (x.lo hc) x.hi := by
      obtain ⟨h0, h1⟩ := hy'
      rw [show (drawnBranch hc row l m x).lo = x.lo hc / tiltScale G from rfl, div_lt_iff₀ hK] at h0
      rw [show (drawnBranch hc row l m x).hi = x.hi / tiltScale G from rfl, lt_div_iff₀ hK] at h1
      constructor <;> linarith
    have h := tiltedVelocity_branch hc x hy''
    show bif (branchTip row l m x).2 then _ else _
    rw [hdir, hvel, hst, pictureVelocity, velocitySign_eq_outward]
    revert h
    generalize deriv (pictureCurve G row.length (branchRibbon x)) _ = v
    generalize (pictureGraph G row).dir (branchRibbon x) = d
    intro h
    cases d <;> cases hu : upDir x <;> simp [hu, outward] at h ⊢ <;>
      first
        | exact div_pos (by linarith [h]) hK
        | exact div_neg_of_neg_of_pos (by linarith [h]) hK
  · obtain ⟨r, s, hs, -, hcurve, -⟩ :=
      pictureStrand_spec row l m _ _ hc' hc D.colourLabelling e ht
    obtain ⟨x, y, hy, -, hxy⟩ := exists_branch hc r hs
    refine ⟨x, y / tiltScale G, ⟨div_le_div_of_nonneg_right hy.1 hK.le,
      div_le_div_of_nonneg_right hy.2 hK.le⟩, ?_⟩
    rw [point_scaled, hxy, hcurve]
  · obtain ⟨r, s, -, -, -, -, -, h⟩ :=
      pictureStrand_spec row l m _ _ hc' hc D.colourLabelling e ht
    exact h

/-- The coupons of the drawing. -/
theorem mem_coupons_wordPicture (d : (Icc (0 : ℝ × ℝ) 1 → EuclideanSpace ℝ (Fin 3)) ×
      CouponLabel C (CouponColour C)) :
    d ∈ (RibbonPicture.ofGraph (wordPicture row l m f g hc' hc).1).coupons ↔
      d = ((fun p : Icc (0 : ℝ × ℝ) 1 => drawnSquare G c false p), lowerLabel row l m f) ∨
        d = ((fun p : Icc (0 : ℝ × ℝ) 1 => drawnSquare G c true p), upperLabel row l m g) := by
  obtain ⟨h0, h1⟩ := colourLabelling_lab_pictureDiagram row l m f g c hc'
  have hsq : ∀ b : Fin 2, (fun p : Icc (0 : ℝ × ℝ) 1 =>
      (wordPicture row l m f g hc' hc).1.coupon b p) =
        fun p : Icc (0 : ℝ × ℝ) 1 => drawPoint G c (pictureSquare G b p) := fun b =>
    funext fun p => by
      refine ((pictureRealisation row l m (lowerCouponColour row l f) (upperCouponColour row m g)
        hc' hc).coupon_eq isEmbeddingOn_drawingChart (subset_univ _) b
          ((Icc_prod_eq (0 : ℝ × ℝ) 1).subset p.2)).trans ?_
      exact drawingChart_tiltCube G c _
  have e0 := Prod.ext (x := ((fun p : Icc (0 : ℝ × ℝ) 1 =>
      (wordPicture row l m f g hc' hc).1.coupon (0 : Fin 2) p),
        (wordPicture row l m f g hc' hc).1.label (0 : Fin 2)))
    (y := ((fun p : Icc (0 : ℝ × ℝ) 1 => drawnSquare G c false p), lowerLabel row l m f))
    ((hsq 0).trans (funext fun p => by
      rw [pictureSquare_zero]; exact (drawnSquare_false p.1).symm)) h0
  have e1 := Prod.ext (x := ((fun p : Icc (0 : ℝ × ℝ) 1 =>
      (wordPicture row l m f g hc' hc).1.coupon (1 : Fin 2) p),
        (wordPicture row l m f g hc' hc).1.label (1 : Fin 2)))
    (y := ((fun p : Icc (0 : ℝ × ℝ) 1 => drawnSquare G c true p), upperLabel row l m g))
    ((hsq 1).trans (funext fun p => by
      rw [pictureSquare_one]; exact (drawnSquare_true p.1).symm)) h1
  constructor
  · rintro ⟨b, rfl⟩
    have hb : ∀ b : Fin 2, b = 0 ∨ b = 1 := by decide
    rcases hb b with rfl | rfl
    · exact .inl e0
    · exact .inr e1
  · rintro (rfl | rfl)
    · exact ⟨(0 : Fin 2), e0⟩
    · exact ⟨(1 : Fin 2), e1⟩

/-- **The drawing of the word.** -/
theorem isDrawing_wordPicture :
    IsDrawing (RibbonPicture.ofGraph (wordPicture row l m f g hc' hc).1)
      (pairingWord (nest row) (loopPairs G l m)
        (CategoryStruct.comp f
          (RibbonDiagramB.obj (nest row) ◁ eqToHom (obj_lowerRow_loopPairs G l m).symm))
        (CategoryStruct.comp
          (RibbonDiagramB.obj (nest row) ◁ eqToHom (obj_upperRow_loopPairs G l m))
          g)) := by
  refine ⟨?_, ?_, RibbonPicture.isOfArcs_ofGraph _⟩
  · rintro z (hz | hz)
    · obtain ⟨x, y, hy, rfl⟩ :=
        (isBranched_wordPicture row l m f g hc' hc).exists_of_mem_ribbonSet hz
      have hpath := congrArg (drawPoint G c) (path_eq_pictureCurve hc x (tiltScale G * y))
      rw [show (drawnBranch hc row l m x).point y = _ from hpath]
      exact drawPoint_mem_box (pictureCurve_mem hc' _ (branchParam_mem hc x (scaled_mem hy)))
    · obtain ⟨d, hd, p, rfl⟩ := mem_iUnion₂.1 hz
      have hsq : (p : ℝ × ℝ) ∈ unitSquare := (Icc_prod_eq (0 : ℝ × ℝ) 1).subset p.2
      rcases (mem_coupons_wordPicture row l m f g hc' hc d).1 hd with hd | hd
      · have e : d.1 p = drawPoint G c (pictureSquare G 0 p) := by
          rw [pictureSquare_zero, hd, ← drawnSquare_false]
        exact e ▸ drawPoint_mem_box (pictureSquare_mem hc' 0 hsq)
      · have e : d.1 p = drawPoint G c (pictureSquare G 1 p) := by
          rw [pictureSquare_one, hd, ← drawnSquare_true]
        exact e ▸ drawPoint_mem_box (pictureSquare_mem hc' 1 hsq)
  · exact isWordPicture_pairing_of_eq hc l m (RibbonDiagramB.OtherBridge.ends_nest row)
      (loopPairs_eq_map G l m) (isBranched_wordPicture row l m f g hc' hc)
      (mem_coupons_wordPicture row l m f g hc' hc)

/-- **The picture of the pairing is a drawing of its word**: for some tilt a realisation of the
picture is, in the coordinates of space, isotopic to a drawing of the word of the pairing. -/
theorem exists_isIsotopic_isDrawing :
    ∃ (c : ℝ) (hc : c ∈ Icc (0 : ℝ) 1)
      (ρ : (pictureDrawing G row l m (lowerCouponColour row l f) (upperCouponColour row m g) c
        hc).diagram.Realisation) (G' : ClosedGraph C),
      (ρ.embedded (pictureDrawing G row l m (lowerCouponColour row l f)
          (upperCouponColour row m g) c hc).diagram.colourLabelling
        (isEmbeddingOn_ofCoords3_comp (pictureDrawing G row l m (lowerCouponColour row l f)
          (upperCouponColour row m g) c hc))
        (pictureDrawing G row l m (lowerCouponColour row l f) (upperCouponColour row m g) c
          hc).support_subset_nhd
        (pictureDrawing G row l m (lowerCouponColour row l f) (upperCouponColour row m g) c
          hc).diagram.not_isFree_empty).IsIsotopic G' ∧
      IsDrawing (RibbonPicture.ofGraph G'.1) (pairingWord (nest row) (loopPairs G l m)
        (CategoryStruct.comp f
          (RibbonDiagramB.obj (nest row) ◁ eqToHom (obj_lowerRow_loopPairs G l m).symm))
        (CategoryStruct.comp
          (RibbonDiagramB.obj (nest row) ◁ eqToHom (obj_upperRow_loopPairs G l m))
          g)) := by
  obtain ⟨c, hc⟩ := exists_isSmallTilt G
  have hc' : c ∈ Icc (0 : ℝ) 1 := ⟨hc.pos.le, by linarith [hc.two_mul_lt]⟩
  exact ⟨c, hc', pictureRealisation row l m (lowerCouponColour row l f)
    (upperCouponColour row m g) hc' hc, wordPicture row l m f g hc' hc,
    isIsotopic_drawingChart _ _, isDrawing_wordPicture row l m f g hc' hc⟩

end SkeinStructure.GraphBasis.Pairing

end
