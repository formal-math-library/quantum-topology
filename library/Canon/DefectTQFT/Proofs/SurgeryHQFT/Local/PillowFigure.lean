/-
The figure of the dual graph of the pillow.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.ModelBall
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Local.PillowAxis

/-!
# The dual graph of the pillow

The dual graph of the system with the pillow is the piece of the base under the column, the rest
of the vertical outside the column, and what the column shows of the drawing of the pillow.

## Main definitions

* `DefectTQFT.Pillow.restFigure`: the part that the two systems share.

## Main results

* `DefectTQFT.Pillow.spaceFigure_split`: the dual graph of the second system.
* `DefectTQFT.Pillow.notMem_chartOn_of_mem_restFigure`: the shared part avoids the column.
-/

open Set Function Filter CategoryTheory MonoidalCategory RibbonGraphB
open scoped ContDiff Topology
open DGGPR.Spanning (shift column columnSlab)

universe v u

noncomputable section

namespace DefectTQFT.Pillow

open Flatten TetraSystem
open DualModel hiding height

variable {C : Type u} [Category.{v} C]

/-- The square of the coupon of the base, seen in space. -/
def baseSquare (σ : Bool) : unitSquare → ℝ × ℝ × ℝ :=
  unitSquare.domRestrict fun q => underMap σ (square (q.1, if !σ then q.2 else 1 - q.2))

/-- The part of the dual graphs outside the column, for the colours `o` and the coupon `f` of the
base and the colours `E` of the vertical below and above the column. -/
def restFigure (σ : Bool) (o : Fin 4 → C) (E : Bool → C) (f : Arrow C) : Figure C :=
  (commonStrands σ o ∪ colouredAxis σ E restHeights, {(baseSquare σ, f)})

/-! ### The part outside the column -/

/-- This part stays outside the column. -/
theorem notMem_chartOn_of_mem_restFigure (σ : Bool) (o : Fin 4 → C) (E : Bool → C) (f : Arrow C) :
    (∀ z ∈ (restFigure σ o E f).1, z.1 ∉ chartOn σ '' columnSlab) ∧
      ∀ w ∈ (restFigure σ o E f).2, ∀ q, w.1 q ∉ chartOn σ '' column := by
  refine ⟨?_, ?_⟩
  · rintro z (hz | hz)
    · exact notMem_of_mem_commonStrands σ hz
    · refine notMem_chartOn_slab σ ?_
      obtain ⟨w, hw, e⟩ := exists_of_mem_colouredAxis hz
      have hx : outward (!σ) * z.1.2.2 = w := by
        rw [e, ← mul_assoc]
        cases σ <;> simp [outward]
      rw [hx]
      exact hw.imp And.right And.left
  · rintro w (rfl : w = (baseSquare σ, f)) q ⟨p, ⟨-, hp₀, hp₁⟩, e⟩
    obtain ⟨e₀, -⟩ := profile_values
    have hq : ((q : ℝ × ℝ).1, if !σ then (q : ℝ × ℝ).2 else 1 - (q : ℝ × ℝ).2) ∈ unitSquare := by
      obtain ⟨h₁, h₂, h₃⟩ := q.2
      refine ⟨h₁, ?_⟩
      cases σ <;> simp [h₂, h₃]
    have hb := tenth_le_bary_square 1 hq
    have hu : ∃ u ∈ Icc (-1 : ℝ) 2, outward (!σ) * (chartOn σ p).2.2 = thin * profile u := by
      cases σ
      · exact ⟨p.2.2, ⟨hp₀, hp₁⟩, by simp [chartOn, onSide, outward, columnChart]⟩
      · exact ⟨1 - p.2.2, ⟨by linarith, by linarith⟩,
          by simp [chartOn, onSide, outward, columnChart, flipCube]⟩
    obtain ⟨u, hu, hv⟩ := hu
    have h₀ := strictMono_profile.monotone hu.1
    rw [e₀] at h₀
    have hw : outward (!σ) * (baseSquare σ q).2.2 =
        -bary (square ((q : ℝ × ℝ).1, if !σ then (q : ℝ × ℝ).2 else 1 - (q : ℝ × ℝ).2)) 1 / 3 := by
      cases σ <;> simp [baseSquare, underMap, onSide, outward]
    rw [e] at hv
    change outward (!σ) * (baseSquare σ q).2.2 = _ at hv
    rw [hw] at hv
    simp only [thin, cubeLevel] at hv h₀
    linarith

/-! ### Heights on the vertical -/

theorem mirrorHeights_not_Ico (σ : Bool) (a b : ℝ) :
    mirrorHeights (!σ) (Ico a b) = mirrorHeights σ (Ioc (-b) (-a)) := by
  rw [← image_neg_Ico, mirrorHeights, mirrorHeights, image_image]
  refine image_congr fun w _ => ?_
  cases σ <;> simp [outward]

/-- The vertical parts of the two systems outside the cube. -/
theorem outerHeights_eq :
    Ico axisStart (-(thin / 3)) ∪ {-(thin / 3)} ∪ Ioc (-(thin / 3)) (-(thin * cubeLevel)) ∪
      Ico (thin * cubeLevel) (thin / 3) = outerHeights := by
  have a₁ : axisStart ≤ -(thin / 3) := by norm_num [axisStart, thin]
  have a₂ : -(thin / 3) ≤ -(thin * cubeLevel) := by norm_num [thin, cubeLevel]
  rw [Ico_union_right a₁, Icc_union_Ioc_eq_Icc a₁ a₂]
  rfl

/-! ### The charts along the pieces -/

theorem baseChart_split (σ : Bool) {p : ℝ × ℝ × ℝ} (hp : p ∈ piece) :
    (onBall σ split).spaceChart (0 : Fin 3) =ᶠ[𝓝 p] fun q => onSide (!σ) (nearBase false q) := by
  have h := ((split_eventuallyEq 0 (piece_subset hp).1).trans
    (base_eventuallyEq false (least_faceBelow_gt hp))).fun_comp (onSide (!σ))
  exact (EventuallyEq.of_eq (spaceChart_onBall σ split _)).trans h

theorem square_mem_piece {q : ℝ × ℝ} (hq : q ∈ unitSquare) : square q ∈ piece :=
  Or.inl (mem_image_of_mem _ hq)

/-- On its coupon the chart of a base is the cell away from the plane. -/
theorem chart_baseSquare (σ up : Bool) {g : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hg : ∀ p ∈ piece, g =ᶠ[𝓝 p] fun q => onSide (!σ) (nearBase up q)) (obj : Fin 4 → C)
    (f : Arrow C) : (Figure.map g (pieceFigure (!σ) obj f)).2 = {(baseSquare σ, f)} := by
  refine image_singleton.trans (congrArg (fun x => {(x, f)}) (funext fun q => ?_))
  have hq : ((q : ℝ × ℝ).1, if !σ then (q : ℝ × ℝ).2 else 1 - (q : ℝ × ℝ).2) ∈ unitSquare := by
    obtain ⟨h₁, h₂, h₃⟩ := q.2
    refine ⟨h₁, ?_⟩
    cases σ <;> simp [h₂, h₃]
  exact ((hg _ (square_mem_piece hq)).trans
    (nearBase_eventuallyEq_underMap σ up (square_mem_openTetrahedron hq)
      (lt_of_lt_of_le (by norm_num) (tenth_le_bary_square 1 hq)))).self_of_nhds

/-! ### The crossings at the feet -/

theorem arcOfLeg_castSucc (up up' : Bool) (i : Fin 3) :
    arcOfLeg up i.castSucc = arcOfLeg up' i.castSucc := by
  fin_cases i <;> rfl

theorem arcOfLeg_last (up : Bool) : arcOfLeg up 3 = if up then 4 else 0 := by
  cases up <;> rfl

/-- The crossings of the second system: the seam and the feet. -/
theorem iUnion_cross_split [MonoidalCategory C] (σ : Bool) (d : (onBall σ split).DualData C)
    {X : Fin 5 → C} (hX : ∀ up j, d.obj (layer (xor σ up), j) = X (arcOfLeg up j)) :
    (⨆ (a) (b) (_ : (onBall σ split).mate a = some b ∧ (onBall σ split).outgoing a = true),
        Figure.map ((onBall σ split).spaceSew a b) (crossFigure (d.obj a))).1 =
      axisSet (d.obj ((0 : Fin 3), 1)) (mirrorHeights σ {-(thin / 3)}) ∪
        ⋃ up, ⋃ i : Fin 3, ribbonSet (sideLeg up i.castSucc) (sideFraming up i.castSucc)
          (outward (up == isUpper i.castSucc)) (X (arcOfLeg up i.castSucc)) {1} := by
  simp only [Prod.fst_iSup, iSup_eq_iUnion]
  have hseam : d.obj (seamFace (!σ)) = d.obj ((0 : Fin 3), 1) := by
    cases σ
    · rfl
    · exact d.obj_mate (seamFace false) (seamFace true) rfl
  have hout : ∀ lo, (onBall σ split).outgoing (seamFace lo) = xor σ lo := fun lo => by
    cases σ <;> cases lo <;> rfl
  have houtf : ∀ (up : Bool) (i : Fin 3),
      (onBall σ split).outgoing (layer (!(xor σ up)), i.castSucc) = !(up == isUpper i.castSucc) :=
    fun up i => by
      cases σ <;> cases up <;> fin_cases i <;> rfl
  refine Subset.antisymm (iUnion_subset fun a => iUnion_subset fun b => iUnion_subset fun h => ?_)
    (union_subset ?_ (iUnion_subset fun up => iUnion_subset fun i => ?_))
  · rcases splitMate_cases h.1 with ⟨lo, rfl, rfl⟩ | ⟨up', i, rfl, rfl⟩
    · obtain rfl : lo = !σ := by
        have := (hout lo).symm.trans h.2
        cases σ <;> cases lo <;> simp at this ⊢
      rw [Bool.not_not]
      refine Subset.trans (Eq.subset ?_) subset_union_left
      rw [← hseam]
      exact image_seam σ _
    · obtain ⟨up, rfl⟩ : ∃ up, up' = xor σ up := ⟨xor σ up', by cases σ <;> cases up' <;> rfl⟩
      have hf : (up == isUpper i.castSucc) = false := by
        have := (houtf up i).symm.trans h.2
        simpa using this
      refine Subset.trans (Eq.subset ?_) (subset_union_of_subset_right
        (Subset.trans (subset_iUnion _ i) (subset_iUnion (fun up => ⋃ i : Fin 3,
          ribbonSet (sideLeg up i.castSucc) (sideFraming up i.castSucc)
            (outward (up == isUpper i.castSucc)) (X (arcOfLeg up i.castSucc)) {1}) up)) _)
      rw [← hX up i.castSucc]
      erw [← d.obj_mate _ _ h.1]
      exact image_cross_foot σ up i hf _
  · have hm : (onBall σ split).mate (seamFace (!σ)) = some (seamFace σ) := by
      cases σ <;> rfl
    have hgo : (onBall σ split).outgoing (seamFace (!σ)) = true := (hout _).trans (by cases σ <;> rfl)
    refine Subset.trans (Eq.subset ?_) (subset_iUnion_of_subset (seamFace (!σ))
      (subset_iUnion_of_subset (seamFace σ) (subset_iUnion _ ⟨hm, hgo⟩)))
    rw [← hseam]
    exact (image_seam σ _).symm
  · set up₀ := !isUpper i.castSucc with hup₀
    have hf : (up₀ == isUpper i.castSucc) = false := by rw [hup₀]; cases isUpper i.castSucc <;> rfl
    have hm : (onBall σ split).mate (layer (!(xor σ up₀)), i.castSucc) =
        some (layer (xor σ up₀), i.castSucc) := by
      cases σ <;> fin_cases i <;> rfl
    have hgo : (onBall σ split).outgoing (layer (!(xor σ up₀)), i.castSucc) = true :=
      (houtf up₀ i).trans (by rw [hf]; rfl)
    refine Subset.trans (Eq.subset ?_)
      (subset_iUnion_of_subset (layer (!(xor σ up₀)), i.castSucc)
        (subset_iUnion_of_subset (layer (xor σ up₀), i.castSucc) (subset_iUnion _ ⟨hm, hgo⟩)))
    erw [image_cross_foot σ up₀ i hf, d.obj_mate _ _ hm, hX up₀]
    rw [arcOfLeg_castSucc up up₀]
    by_cases he : up = up₀
    · rw [he]
    · obtain rfl : up = !up₀ := by revert he; cases up <;> cases up₀ <;> simp
      rw [show ((!up₀) == isUpper i.castSucc) = !(up₀ == isUpper i.castSucc) by
        cases up₀ <;> cases isUpper i.castSucc <;> rfl]
      exact ribbonSet_sideLeg_foot up₀ i _

/-! ### The legs over and under the plane -/

theorem Ico_zero_one_eq : Ico (0 : ℝ) 1 = Icc 0 topTime ∪ Ico topTime 1 :=
  (Icc_union_Ico_eq_Ico topTime_mem.1 (by norm_num [topTime])).symm

/-- The legs of the two cells with their ends at the plane. -/
theorem iUnion_sideLeg [MonoidalCategory C] {X : Fin 5 → C} :
    ((⋃ up, ⋃ j, ribbonSet (sideLeg up j) (sideFraming up j) (outward (up == isUpper j))
        (X (arcOfLeg up j)) (Ico (0 : ℝ) 1)) ∪
      ⋃ up, ⋃ i : Fin 3, ribbonSet (sideLeg up i.castSucc) (sideFraming up i.castSucc)
        (outward (up == isUpper i.castSucc)) (X (arcOfLeg up i.castSucc)) {1}) =
      (⋃ up, ⋃ j, ribbonSet (sideLeg up j) (sideFraming up j) (outward (up == isUpper j))
        (X (arcOfLeg up j)) (Icc 0 (cutEnd j))) ∪
      ⋃ up, axisSet (X (arcOfLeg up 3))
        (mirrorHeights (!up) (Ico (thin * cubeLevel) (thin / 3))) := by
  rw [← iUnion_union_distrib, ← iUnion_union_distrib]
  refine iUnion_congr fun up => ?_
  have h₄ : ∀ F : Fin 4 → Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C), (⋃ j, F j) = F 0 ∪ F 1 ∪ F 2 ∪ F 3 := fun F => by
    ext
    simp [Fin.exists_fin_succ, or_assoc]
  have h₃ : ∀ F : Fin 3 → Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C), (⋃ j, F j) = F 0 ∪ F 1 ∪ F 2 := fun F => by
    ext
    simp [Fin.exists_fin_succ, or_assoc]
  rw [← ribbonSet_tip up, h₄, h₃, h₄]
  simp only [cutEnd, Fin.reduceEq, if_false, if_true, Fin.castSucc_zero, Fin.castSucc_one,
    Fin.reduceCastSucc, ← Ico_union_right (show (0 : ℝ) ≤ 1 from zero_le_one), ribbonSet_union]
  conv_lhs => rw [show ribbonSet (sideLeg up 3) (sideFraming up 3) (outward (up == isUpper 3))
    (X (arcOfLeg up 3)) (Ico (0 : ℝ) 1) = _ from by rw [Ico_zero_one_eq, ribbonSet_union]]
  ext z
  simp only [mem_union]
  tauto

/-- The arcs stay between the levels of the bottom and the top of the cube. -/
theorem strand_height_mem (r : Fin 5) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (strand r s).2.2 ∈ Ioo (-1 : ℝ) 2 := by
  obtain ⟨up, j, t, ht, hj, -, -, e, -, -⟩ := arc_cases r hs
  obtain ⟨h₀, h₁⟩ := abs_le.1 (abs_flatLeg_le up ht hj)
  have h : (strand r s).2.2 = 1 / 2 + (onSide up (flatLeg j t)).2.2 / (2 * cubeLevel) := by
    rw [strand, e]; rfl
  rw [h]
  simp only [cubeLevel] at h₀ h₁ ⊢
  norm_num
  constructor <;> linarith

/-! ### The dual graph of the second system -/

theorem iUnion_fin_three_layer {β : Type*} (σ : Bool) (F : Fin 3 → Set β) :
    (⋃ t, F t) = F 0 ∪ ⋃ up, F (layer (xor σ up)) := by
  refine Subset.antisymm (iUnion_subset fun t => ?_)
    (union_subset (subset_iUnion F 0) (iUnion_subset fun up => subset_iUnion F _))
  obtain rfl | ⟨up, rfl⟩ : t = 0 ∨ ∃ up, layer (xor σ up) = t := by
    cases σ <;> fin_cases t <;>
      first | exact Or.inl rfl | exact Or.inr ⟨false, rfl⟩ | exact Or.inr ⟨true, rfl⟩
  exacts [subset_union_left, subset_union_of_subset_right (subset_iUnion
    (fun up => F (layer (xor σ up))) up) _]

variable [MonoidalCategory C] [RightRigidCategory C]

/-- **The dual graph of the system with the pillow**, for the colours `E` of the faces below and
above it. -/
theorem spaceFigure_split (σ : Bool) (d : (onBall σ split).DualData C)
    (col : pillowGraph.Colouring C) {E : Bool → C} (hE : ∀ up, d.obj (layer up, 3) = E up)
    (hobj : ∀ up j, d.obj (layer (xor σ up), j) = col.ribbon (arcOfLeg up j))
    (hcoupon : ∀ up, Arrow.mk (d.coupon (layer (xor σ up))) =
      Arrow.mk (col.coupon (couponOf up)))
    (D : Diagram (axisBoundary (E σ)) (axisBoundary (E !σ)))
    (hD : D.shape = Shape.mk pillowGraph col strand framing fun c q => (1 / 2, curves.square c q)) :
    d.spaceFigure =
      restFigure σ (fun j => d.obj ((0 : Fin 3), j)) E (Arrow.mk (d.coupon (0 : Fin 3))) ⊔
        Figure.map (chartOn σ)
          (RT.drawingColumn (axisBoundary (E σ)) (axisBoundary (E !σ)) D.figure) := by
  obtain ⟨hstr, hcpn⟩ := strandFigure_of_shape hD
  have hend : ∀ up, col.ribbon (arcOfLeg up 3) = E (xor σ up) := fun up =>
    (hobj up 3).symm.trans (hE _)
  have ho : d.obj ((0 : Fin 3), 1) = E false :=
    (d.obj_mate (seamFace true) (seamFace false) rfl).trans (hE false)
  have hpos : (onBall σ split).positive (0 : Fin 3) = !σ := by cases σ <;> rfl
  refine Prod.ext ?_ ?_
  · show (⨆ t, Figure.map _ _).1 ∪ _ = _
    rw [Prod.fst_iSup, iSup_eq_iUnion]
    erw [iUnion_fin_three_layer σ, hpos, image_base σ false (fun p hp => baseChart_split σ hp),
      iUnion_cross_split σ d (X := col.ribbon) hobj]
    have hpiece : ∀ up,
        (Figure.map ((onBall σ split).spaceChart (layer (xor σ up)))
          (pieceFigure ((onBall σ split).positive (layer (xor σ up)))
            (fun j => d.obj (layer (xor σ up), j))
            (Arrow.mk (d.coupon (layer (xor σ up)))))).1 =
          ⋃ j, ribbonSet (sideLeg up j) (sideFraming up j) (outward (up == isUpper j))
            (col.ribbon (arcOfLeg up j)) (Ico (0 : ℝ) 1) := fun up => by
      rw [layer_positive, image_piece_layer]
      exact iUnion_congr fun j => by rw [hobj]
    erw [iUnion_congr hpiece]
    have hsplit : ∀ (A B P Q R : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)),
        A ∪ B ∪ P ∪ (Q ∪ R) = A ∪ (B ∪ Q) ∪ (P ∪ R) := fun _ _ _ _ _ => by
      ext z
      simp only [mem_union]
      tauto
    erw [hsplit, iUnion_sideLeg (X := col.ribbon), ho]
    have hpos : (0 : ℝ) < thin * cubeLevel ∧ (0 : ℝ) < thin / 3 := by norm_num [thin, cubeLevel]
    have htips : (⋃ up, axisSet (col.ribbon (arcOfLeg up 3))
        (mirrorHeights (!up) (Ico (thin * cubeLevel) (thin / 3)))) =
        colouredAxis σ E
          (Ioc (-(thin / 3)) (-(thin * cubeLevel)) ∪ Ico (thin * cubeLevel) (thin / 3)) := by
      simp only [hend]
      rw [colouredAxis_union, colouredAxis_of_nonpos σ E fun w hw => by linarith [hw.2],
        colouredAxis_of_pos σ E fun w hw => by linarith [hw.1], ← mirrorHeights_not_Ico,
        union_eq_iUnion]
      cases σ <;> ext z <;> simp [Bool.exists_bool, or_comm]
    rw [htips, show outward false * thin / 3 = -(thin / 3) by simp [outward]; ring,
      ← axisSet_union, ← mirrorHeights_union, ← colouredAxis_of_nonpos σ E fun w hw => by
        rcases hw with hw | hw
        · linarith [hw.2]
        · rw [mem_singleton_iff.1 hw]
          linarith]
    have hF : ∀ z ∈ D.figure.1, z.1 ∈ columnSlab := by
      intro z hz
      rw [show D.figure.1 = D.strandFigure from rfl, hstr] at hz
      obtain ⟨r, hr⟩ := mem_iUnion.1 hz
      obtain ⟨s, hs, e⟩ := fst_mem_of_mem_ribbonSet hr
      obtain ⟨⟨⟨hx₀, hx₁⟩, hy₀, hy₁⟩, -⟩ := strand_mem r hs
      rw [← e]
      exact ⟨⟨⟨hx₀.le, hx₁.le⟩, hy₀.le, hy₁.le⟩, strand_height_mem r hs⟩
    have hcol : (RT.drawingColumn (axisBoundary (E σ)) (axisBoundary (E !σ)) D.figure).1 =
        {z ∈ ((axisBoundary (E σ)).cylinder.map (shift (-1))).1 ∪
          ((axisBoundary (E !σ)).cylinder.map (shift 1)).1 | z.1 ∈ columnSlab} ∪ D.figure.1 := by
      ext z
      simp only [RT.drawingColumn, mem_ofPred_eq, mem_union]
      constructor
      · rintro ⟨(h | h) | h, hs⟩
        exacts [Or.inl ⟨Or.inl h, hs⟩, Or.inr h, Or.inl ⟨Or.inr h, hs⟩]
      · rintro (⟨h | h, hs⟩ | h)
        exacts [⟨Or.inl (Or.inl h), hs⟩, ⟨Or.inr h, hs⟩, ⟨Or.inl (Or.inr h), hF z h⟩]
    show _ = _ ∪ _ '' (RT.drawingColumn (axisBoundary (E σ)) (axisBoundary (E !σ)) D.figure).1
    rw [hcol, image_union, image_cylinders σ E, show D.figure.1 = D.strandFigure from rfl, hstr]
    have hdir : ∀ r, ribbonSet (strand r) (framing r) (outward (pillowGraph.dir r)) (col.ribbon r)
        (Icc 0 1) = ribbonSet (strand r) (framing r) 1 (col.ribbon r) (Icc 0 1) := fun r => rfl
    erw [iUnion_congr hdir, image_arcs σ col.ribbon]
    show _ = commonStrands σ (fun j => d.obj ((0 : Fin 3), j)) ∪ colouredAxis σ E restHeights ∪ _
    have hsum : colouredAxis σ E (Ico axisStart (-(thin / 3)) ∪ {-(thin / 3)}) ∪
        colouredAxis σ E
          (Ioc (-(thin / 3)) (-(thin * cubeLevel)) ∪ Ico (thin * cubeLevel) (thin / 3)) =
        colouredAxis σ E restHeights ∪ colouredAxis σ E cylinderHeights := by
      simp only [← colouredAxis_union, restHeights_union, ← union_assoc, outerHeights_eq]
    have key : ∀ {A L a b r k : Set ((ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C)},
        a ∪ b = r ∪ k → A ∪ a ∪ (L ∪ b) = A ∪ r ∪ (k ∪ L) := fun {A L a b r k} h => by
      rw [union_comm L b, ← union_assoc, union_assoc A, h, ← union_assoc, union_assoc]
    exact key hsum
  · show (⨆ t, Figure.map _ _).2 ∪ _ = _
    rw [Prod.snd_iSup, iSup_eq_iUnion]
    erw [iUnion_fin_three_layer σ, hpos]
    have hcross : (⨆ (a) (b) (_ : (onBall σ split).mate a = some b ∧
        (onBall σ split).outgoing a = true),
        Figure.map ((onBall σ split).spaceSew a b) (crossFigure (d.obj a))).2 = ∅ := by
      simp [Prod.snd_iSup, Figure.map, crossFigure]
    have hlayer : ∀ up,
        (Figure.map ((onBall σ split).spaceChart (layer (xor σ up)))
          (pieceFigure ((onBall σ split).positive (layer (xor σ up)))
            (fun j => d.obj (layer (xor σ up), j))
            (Arrow.mk (d.coupon (layer (xor σ up)))))).2 =
          {(chartOn σ ∘ unitSquare.domRestrict (fun q => (1 / 2, curves.square (couponOf up) q)),
            Arrow.mk (col.coupon (couponOf up)))} := fun up => by
      rw [layer_positive, hcoupon]
      refine image_singleton.trans (congrArg (fun x => {(x, _)}) (funext fun q => ?_))
      exact chart_square σ up q
    erw [hcross, union_empty, iUnion_congr hlayer,
      chart_baseSquare σ false (fun p hp => baseChart_split σ hp)
        (fun j => d.obj ((0 : Fin 3), j)) (Arrow.mk (d.coupon (0 : Fin 3)))]
    show _ = {(baseSquare σ, _)} ∪ _ '' D.couponFigure
    rw [hcpn, ← range_comp]
    congr 1
    ext w
    simp only [mem_iUnion, mem_singleton_iff, mem_range, Function.comp_apply]
    constructor
    · rintro ⟨up, rfl⟩
      exact ⟨couponOf up, rfl⟩
    · rintro ⟨c, rfl⟩
      obtain ⟨up, rfl⟩ := exists_couponOf c
      exact ⟨up, rfl⟩

end DefectTQFT.Pillow

end
