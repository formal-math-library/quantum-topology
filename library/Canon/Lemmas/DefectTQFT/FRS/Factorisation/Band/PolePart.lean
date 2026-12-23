/-
The plane part of the piece at a pole.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.CapDrawing
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.PoleCurves

/-!
# The part at a pole

The rectangle of the field with the leg at its bottom and the two slots of the boundary, in the
plane of the half-disc.

## Main definitions

* `DefectTQFT.FRS.IntervalCut.polePart`: the part.
-/

open CategoryTheory MonoidalCategory Set
open RibbonGraphB (level outward unitSquare)
open scoped ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

open Net (Plane)

/-- The slot on the top base. -/
def poleTopSlot (b : Bool) : Fin 2 := if b then 1 else 0

/-- The slot on the bottom base. -/
def poleBottomSlot (b : Bool) : Fin 2 := if b then 0 else 1

theorem turnBase_top (b : Bool) : turnBase b (poleTopSlot b) = true := by
  cases b <;> simp [turnBase, poleTopSlot]

theorem turnBase_bottom (b : Bool) : turnBase b (poleBottomSlot b) = false := by
  cases b <;> simp [turnBase, poleBottomSlot]

theorem eq_poleTopSlot_or (b : Bool) (j : Fin 2) : j = poleTopSlot b ∨ j = poleBottomSlot b := by
  cases b <;> fin_cases j <;> simp [poleTopSlot, poleBottomSlot]

theorem slot_mem (b : Bool) (top : Bool) : (poleSlot b, level top) ∈ unitSquare := by
  refine ⟨?_, by cases top <;> simp [level]⟩
  cases b <;> norm_num [poleSlot]

theorem poleSquare_mem_capPlane (b : Bool) {ε : ℝ} (hε : 0 < ε) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    poleSquare b q ∈ capPlane ε b := by
  obtain ⟨h1, h2⟩ := poleSquare_inside b hq
  exact ⟨h1.le, lt_trans (by linarith) h2⟩

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier}
  {ε : ℝ} {M N : Mod C A} {U U' : C} {ψ : boundaryFields k M N U} {ψ' : boundaryFields k N M U'}

/-- The colour of a moved half: that of the module on its side. -/
def poleColour (M N : Mod C A) (j : Fin 2) : C := if j = 0 then M.X else N.X

namespace IntervalCut

variable (Y : IntervalCut X f ε M N U U' ψ ψ')

omit [RightRigidCategory C] in
/-- The modules on the two sides of a new insertion: `M` is below the upper one and above the
lower one. -/
theorem pole_modules (b : Bool) :
    Y.sheet.bdrySource (Y.bdryEquiv (Sum.inr b)) = (if b then M else N) ∧
      Y.sheet.bdryTarget (Y.bdryEquiv (Sum.inr b)) = if b then N else M := by
  cases b
  exacts [⟨Y.lower_field.2.1, Y.lower_field.2.2.1⟩, ⟨Y.upper_field.2.1, Y.upper_field.2.2.1⟩]

/-- The part at a pole in the plane of the half-disc. -/
def polePart (hε : 0 < ε) {r : ℝ → ℝ} (hr : IsLineRadius r) {δ κ : ℝ} {b : Bool}
    (B : CapBand b r δ κ) :
    PlanePart Y.sheet (capPlane ε b) (-1) 2
      (fun j => poleSquare b (poleSlot b, level (turnBase b j)))
      (fun j => !₂[0, side b * poleSide j]) (turnBase b) (poleColour M N) :=
    { Coupon := Unit
      Inner := Unit
      colour := fun _ => Y.sheet.bdryColour (Y.bdryEquiv (Sum.inr b))
      kind := fun _ => .boundaryField (Y.bdryEquiv (Sum.inr b))
      corner := fun _ => poleCorner b
      base := fun _ => poleBase b
      height := fun _ => poleHeight b
      core := fun _ => B.legCurve
      legs := fun _ t => if t then [.inr (poleTopSlot b)] else [.inr (poleBottomSlot b), .inl ()]
      morph := fun _ => (CouponKind.boundaryField (Y.bdryEquiv (Sum.inr b))).morphism
      morph_left := fun _ => by
        cases b <;>
          simp [poleColour, poleBottomSlot, (Y.pole_modules _).1, CouponKind.morphism,
            RibbonGraphB.tensorList]
      morph_right := fun _ => by
        cases b <;>
          simp [poleColour, poleTopSlot, (Y.pole_modules _).2, CouponKind.morphism,
            RibbonGraphB.tensorList]
      positive := fun _ => poleSquare_positive b
      square_mem := fun _ q hq => poleSquare_mem_capPlane b hε hq
      square_disjoint := fun d d' hne => absurd (Subsingleton.elim d d') hne
      core_smooth := fun _ => B.contDiff_legCurve.contDiffOn
      core_mem := fun _ s hs => B.legCurve_mem hε hs
      core_regular := fun _ s hs => B.legCurve_regular hr hs
      core_injective := fun _ _ s hs s' hs' e => ⟨rfl, B.legCurve_injOn hs hs' e⟩
      core_square := fun _ _ s hs q hq e => by
        obtain ⟨hs1, rfl⟩ := B.legCurve_eq_poleSquare hr hs hq e
        exact ⟨false, by simp, by simp [hs1, level], by simp [level]⟩
      pt_mem := fun j => poleSquare_mem_capPlane b hε (slot_mem b _)
      core_pt := fun _ j s hs e => by
        have := congrArg Prod.fst (B.legCurve_eq_poleSquare hr hs (slot_mem b _) e).2
        cases b <;> norm_num [poleSlot, legPlace] at this
      legs_nodup := fun _ t => by cases t <;> simp
      legs_unique := fun d d' _ _ _ _ => Subsingleton.elim d d'
      legs_out := fun _ t j hj => by
        cases t <;> simp at hj <;> simp [hj, turnBase_top, turnBase_bottom]
      slot_leg := fun j => ⟨(), by
        rcases eq_poleTopSlot_or b j with rfl | rfl <;> simp [turnBase_top, turnBase_bottom]⟩
      legs_attached := fun _ t => by
        have hleave : ∀ j, LeavesSide (poleBase b) (poleHeight b) (turnBase b j)
            (!₂[0, side b * poleSide j]) := fun j => by
          refine ⟨0, poleSide j / (outward (turnBase b j) * (poleTop b - poleBottom b)), ?_, ?_⟩
          · cases b <;> fin_cases j <;>
              norm_num [poleSide, turnBase, outward, poleTop, poleBottom]
          · have h1 : outward (turnBase b j) ≠ 0 := by cases turnBase b j <;> simp [outward]
            have h2 := sub_ne_zero.2 (pole_heights b).2.2.1
            ext i
            fin_cases i <;> simp [poleHeight]
            field_simp
        have hxs : ∀ x ∈ [poleSlot b, legPlace b], x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
          simp at hx
          rcases hx with rfl | rfl <;> cases b <;> norm_num [poleSlot, legPlace]
        cases t
        · refine ⟨[poleSlot b, legPlace b], ?_, hxs, ?_⟩
          · cases b <;> simp [List.sortedLT_iff_pairwise, poleSlot, legPlace] <;> norm_num
          refine List.Forall₂.cons ⟨?_, turnBase_bottom b ▸ hleave (poleBottomSlot b)⟩
            (List.Forall₂.cons ⟨B.legCurve_one hr, ?_⟩ List.Forall₂.nil)
          · simp only [turnBase_bottom]
            rfl
          · have hd := sub_ne_zero.2 (pole_heights b).2.2.1
            have hneg : side b * (poleTop b - poleBottom b) < 0 := by
              cases b <;> norm_num [side, poleTop, poleBottom]
            refine ⟨-(derivWithin B.legCurve (Icc 0 1) 1 0 / poleWidth b),
              derivWithin B.legCurve (Icc 0 1) 1 1 / (side b * (poleTop b - poleBottom b)),
              div_pos_of_neg_of_neg (B.legCurve_descends hr) hneg, ?_⟩
            have hw := (poleWidth_pos b).ne'
            have hne := hneg.ne
            ext i
            fin_cases i <;> simp [poleBase, poleHeight, outward, level, div_mul_cancel₀ _ hw,
              div_mul_cancel₀ _ hne]
        · refine ⟨[poleSlot b], by simp [List.sortedLT_iff_pairwise],
            fun x hx => hxs x (by simp at hx; simp [hx]), ?_⟩
          refine List.Forall₂.cons ⟨?_, turnBase_top b ▸ hleave (poleTopSlot b)⟩ List.Forall₂.nil
          simp only [turnBase_top]
          rfl }

/-- The part at a pole in the sheet. -/
def poleLocalPart (hε : 0 < ε) {r : ℝ → ℝ} (hr : IsLineRadius r) {δ κ : ℝ} {b : Bool}
    (B : CapBand b r δ κ) :=
  (Y.polePart hε hr B).toLocalPart (Y.isDrawingMap_capDraw hε b) (Y.capDraw_positive hε b)
    fun _ _ hq => Y.capDraw_interior b (poleSquare_mem_capPlane b hε hq)
      (poleSquare_inside b hq).1

end IntervalCut

end DefectTQFT.FRS

end
