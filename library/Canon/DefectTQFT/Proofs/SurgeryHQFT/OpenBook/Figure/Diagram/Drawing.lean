/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Joins
import Canon.Lemmas.RibbonGraph.Assembly
import Canon.Lemmas.RibbonGraph.DiagramMap
import Canon.Lemmas.RibbonGraph.LegDirection
import Canon.Lemmas.DefectTQFT.SurgeryHQFT.FrontPicture.Basic

/-!
# The diagram of the straight picture on the screen

A map of space shows the straight picture in the cube: the coupons as upright rectangles in the
plane of the centres, the legs continued to their levels seen from the front over no coupon but
their own, and the faces that end near the seam vertical on the two ends of the cube.  Together
with some further ribbons through the cube, the slots, it is then a front picture.

## Main definitions

* `Cell.shownCurve`, `Cell.shownFrame`, `Cell.shownPlaque`: the pieces on the screen.
* `Cell.IsShownBy`: the conditions on the map.
* `Cell.IsShownBy.diagram`: the diagram.

## Main results

* `Cell.IsShownBy.figure_diagram`: its figure is the image of the straight picture and the slots.
* `Cell.IsShownBy.isFrontPicture`: it is a front picture.
* `RibbonGraphB.Assembly.exists_time`: each piece is a stretch of a ribbon.
-/

open Set Filter Function CategoryTheory MonoidalCategory RibbonGraphB
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Ordered Flip after)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex)
open scoped ContDiff Topology

universe v u

noncomputable section

namespace RibbonGraphB.Assembly

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A D : Boundary C} {P K : Type} [Finite P] [Finite K] (T : Assembly A D P K)

/-- **Each piece is a stretch of a ribbon**, run through affinely. -/
theorem exists_time (p : P) : ∃ (r : Fin (Nat.card T.M.Chain)) (s₀ k : ℝ) (fwd : Bool),
    0 < outward fwd * k ∧ T.graph.dir r = (T.dir p == fwd) ∧ T.ribbonCol r = T.col p ∧
      ∀ u ∈ Icc (0 : ℝ) 1, s₀ + k * u ∈ Icc (0 : ℝ) 1 ∧ T.strand r (s₀ + k * u) = T.curve p u ∧
        T.framing r (s₀ + k * u) = T.frame p u ∧
        deriv (T.strand r) (s₀ + k * u) = k⁻¹ • deriv (T.curve p) u := by
  obtain ⟨R, j, hj, rfl⟩ := T.M.exists_piece_fst p
  obtain ⟨r, rfl⟩ : ∃ r, T.chain r = R := ⟨T.idx R, T.chain_idx R⟩
  set L : ℝ := (T.M.len (T.chain r) : ℝ)
  have hL : 0 < L := Nat.cast_pos.2 (T.M.len_pos _)
  set x := T.M.piece (T.chain r) j with hx
  refine ⟨r, (j + if x.2 then 1 else 0) / L, (if x.2 then -1 else 1) / L, !x.2, ?_, ?_,
    (T.col_piece _ j).symm, fun u hu => ?_⟩
  · cases x.2 <;> simp [outward, hL, neg_div]
  · show T.fwd (T.M.start (T.chain r)) = _
    rw [← T.fwd_piece _ hj, ← hx, fwd]
  · have hu' : (if x.2 then 1 - u else u) ∈ Icc (0 : ℝ) 1 := ite_sub_mem_Icc _ hu
    have hs : (j + if x.2 then 1 else 0) / L + (if x.2 then -1 else 1) / L * u =
        (j + if x.2 then 1 - u else u) / L := by
      cases x.2 <;> simp <;> ring
    have hback : (if x.2 then 1 - (if x.2 then 1 - u else u) else
        (if x.2 then 1 - u else u)) = u := by
      cases x.2 <;> simp
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hs]
    · refine ⟨div_nonneg (add_nonneg (Nat.cast_nonneg j) hu'.1) hL.le, (div_le_one hL).2 ?_⟩
      have : ((j + 1 : ℕ) : ℝ) ≤ L := Nat.cast_le.2 hj
      push_cast at this
      linarith [hu'.2]
    · rw [T.strand_apply r hj hu', hback]
    · rw [T.framing_apply r hj hu', hback]
    · rw [T.deriv_strand r hj hu', hback]
      congr 1
      cases x.2 <;> simp [L, div_neg]

end RibbonGraphB.Assembly

namespace DefectTQFT.DualModel

/-- **The image of a leg is attached** to the image of the coupon, where the map keeps the front
in a positive tetrahedron and turns it in a negative one. -/
theorem isLegAt_map_leg {Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {j : Fin 4} {pos : Bool}
    (hΦ : Differentiable ℝ Φ)
    (hdet : 0 < outward pos * det3 (fderiv ℝ Φ (leg j 0) (1, 0, 0))
      (fderiv ℝ Φ (leg j 0) (0, 1, 0)) (fderiv ℝ Φ (leg j 0) (0, 0, 1)))
    {κ : ℝ × ℝ → ℝ × ℝ × ℝ} (hκd : Differentiable ℝ κ)
    (hκ : ∀ q ∈ unitSquare, κ q = Φ (square (q.1, if pos then q.2 else 1 - q.2)))
    {γ ν : ℝ → ℝ × ℝ × ℝ} (hγ : γ =ᶠ[𝓝 0] Φ ∘ leg j)
    (hν : ν 0 = fderiv ℝ Φ (leg j 0) (legFraming j 0)) :
    IsLegAt γ ν κ false (pos == isUpper j) (port j) := by
  set top := pos == isUpper j
  set q : ℝ × ℝ := (port j, level top)
  have hq : q ∈ unitSquare := by
    refine Diagram.mem_unitSquare_level ?_ top
    fin_cases j <;> norm_num [port, side]
  set g : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, if pos then p.2 else 1 - p.2)
  have hgq : g q = (port j, level (isUpper j)) := by
    cases hp : pos <;> cases hu : isUpper j <;> simp [g, q, top, hp, hu, level]
  set D := fderiv ℝ Φ (leg j 0)
  have hK : ∀ a b : ℝ, fderiv ℝ κ q (a, b) =
      D (fderiv ℝ square (port j, level (isUpper j)) (a, outward pos * b)) := by
    intro a b
    have hu : UniqueDiffWithinAt ℝ unitSquare q :=
      ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc zero_lt_one)) _ hq
    have hg : HasFDerivAt g ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (outward pos • ContinuousLinearMap.snd ℝ ℝ ℝ)) q := by
      refine hasFDerivAt_fst.prodMk ?_
      cases pos
      · exact (hasFDerivAt_snd.const_sub (1 : ℝ)).congr_fderiv (by ext <;> simp [outward])
      · exact (hasFDerivAt_snd (p := q)).congr_fderiv (by ext <;> simp [outward])
    have hS := ((contDiff_square.differentiable (by simp)) (g q)).hasFDerivAt.comp q hg
    have hF : HasFDerivAt (fun p => Φ (square (g p))) _ q :=
      ((hΦ (square (g q))).hasFDerivAt.comp q hS :)
    rw [hu.eq (hκd q).hasFDerivAt.hasFDerivWithinAt (hF.hasFDerivWithinAt.congr hκ (hκ q hq)),
      hgq, ← leg_zero]
    simp [D]
  obtain ⟨-, ⟨a, b, hb, hab⟩, hABN⟩ := isLegAt_leg j
  rw [show level false = (0 : ℝ) from rfl, show -outward false = (1 : ℝ) by simp [outward],
    one_smul] at hab
  refine ⟨?_, ⟨a, b, hb, ?_⟩, ?_⟩
  · show γ 0 = κ q
    rw [hγ.self_of_nhds, hκ q hq, Function.comp_apply, leg_zero]
    exact (congrArg (Φ ∘ square) hgq).symm
  · show -outward false • deriv γ 0 = a • fderiv ℝ κ q (1, 0) + _ • fderiv ℝ κ q (0, 1)
    rw [show -outward false = (1 : ℝ) by simp [outward], one_smul, hγ.deriv_eq,
      fderiv_comp_deriv _ (hΦ _) ((contDiff_leg j).differentiable (by simp) _), hab, hK, hK,
      mul_zero, mul_one, show ((0 : ℝ), outward pos) = outward pos • ((0 : ℝ), (1 : ℝ)) by simp,
      show outward (isUpper j) = outward top * outward pos by
        cases hp : pos <;> cases hu : isUpper j <;> simp [top, hp, hu, outward]]
    simp only [map_smul, map_add, smul_smul]
    rw [show b * outward top * outward pos = b * (outward top * outward pos) by ring]
  · show 0 < det3 (fderiv ℝ κ q (1, 0)) (fderiv ℝ κ q (0, 1)) (ν 0)
    rw [hK, hK, mul_zero, mul_one, hν,
      show ((0 : ℝ), outward pos) = outward pos • ((0 : ℝ), (1 : ℝ)) by simp, map_smul, map_smul,
      ← map_smul D, det3_map]
    have e : ∀ x y z : ℝ × ℝ × ℝ, det3 x (outward pos • y) z = outward pos * det3 x y z :=
      fun x y z => by simp [det3]; ring
    rw [e, show ∀ x y z : ℝ, x * (y * z) = y * x * z by intros; ring]
    exact mul_pos hdet hABN

end DefectTQFT.DualModel

namespace DefectTQFT.SurgeryHQFT.OpenBook.Cell

variable {n N : ℕ} {κ : Type}

/-- The faces at the top or bottom base of the coupon of a flip, from left to right. -/
def facePorts (pos top : Bool) : List (Fin 4) :=
  if pos == top then [1, 3] else [2, 0]

theorem mem_facePorts {pos top : Bool} {j : Fin 4} :
    j ∈ facePorts pos top ↔ (pos == DualModel.isUpper j) = top := by
  cases pos <;> cases top <;> fin_cases j <;> simp [facePorts, DualModel.isUpper]

theorem nodup_facePorts (pos top : Bool) : (facePorts pos top).Nodup := by
  cases pos <;> cases top <;> simp [facePorts]

section Pieces

variable (c : ℝ → Fin n → ℂ) (l : List (Flip (Vertex n) N))
  (S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (δ : Fin l.length → ℝ) (ε : ℝ)
  (e : Fin l.length × Fin 4 → ℝ) (G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (slot : κ → ℝ → ℝ × ℝ × ℝ)

/-- **The curves on the screen**: the legs, shown, and the slots. -/
def shownCurve : (Fin l.length × Fin 4) ⊕ κ → ℝ → ℝ × ℝ × ℝ :=
  Sum.elim (fun a t => G (legCurve c l S δ ε a t)) slot

/-- Their framings: those of the legs, shown, and the direction of the viewer along the slots. -/
def shownFrame : (Fin l.length × Fin 4) ⊕ κ → ℝ → ℝ × ℝ × ℝ :=
  Sum.elim (fun a t => fderiv ℝ G (legCurve c l S δ ε a t) (legNormal c l S δ ε e a t))
    fun _ _ => (1, 0, 0)

/-- The square of a flip, shown, with the incoming faces below. -/
def shownSquare (m : Fin l.length) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  G (spider (c ((m + 1 / 2) / l.length)) l[m.1] (S m) l.length m
    (DualModel.square (q.1, if l[m.1].positive then q.2 else 1 - q.2)))

/-- The rectangle with the corners of a shown square. -/
def shownPlaque (m : Fin l.length) (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1 / 2,
    (shownSquare c l S G m (0, 0)).2.1 +
      ((shownSquare c l S G m (1, 1)).2.1 - (shownSquare c l S G m (0, 0)).2.1) * q.1,
    (shownSquare c l S G m (0, 0)).2.2 +
      ((shownSquare c l S G m (1, 1)).2.2 - (shownSquare c l S G m (0, 0)).2.2) * q.2)

theorem contDiff_shownPlaque (m : Fin l.length) : ContDiff ℝ ∞ (shownPlaque c l S G m) := by
  unfold shownPlaque
  fun_prop

theorem fderiv_shownPlaque (m : Fin l.length) (q w : ℝ × ℝ) :
    fderiv ℝ (shownPlaque c l S G m) q w =
      (0, ((shownSquare c l S G m (1, 1)).2.1 - (shownSquare c l S G m (0, 0)).2.1) * w.1,
        ((shownSquare c l S G m (1, 1)).2.2 - (shownSquare c l S G m (0, 0)).2.2) * w.2) := by
  set a := shownSquare c l S G m (0, 0)
  set b := shownSquare c l S G m (1, 1)
  have h : HasFDerivAt (fun q : ℝ × ℝ => ((1 / 2 : ℝ), a.2.1 + (b.2.1 - a.2.1) * q.1,
      a.2.2 + (b.2.2 - a.2.2) * q.2))
      ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (((b.2.1 - a.2.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((b.2.2 - a.2.2) • ContinuousLinearMap.snd ℝ ℝ ℝ))) q :=
    (hasFDerivAt_const _ _).prodMk (((hasFDerivAt_fst.const_mul _).const_add _).prodMk
      ((hasFDerivAt_snd.const_mul _).const_add _))
  rw [show fderiv ℝ (shownPlaque c l S G m) q = _ from h.fderiv]
  simp

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (obj : Fin l.length → Fin 4 → C) (coupon : Fin l.length → Arrow C) (up : Bool)
  (slotCol : κ → C)

/-- **A map shows the straight picture from the front** between two boundaries, with the
slots. -/
structure IsShownBy (A B : Boundary C) : Prop where
  contDiff_path : ContDiff ℝ ∞ c
  valid : ∃ T : Fin N → Ordered (Vertex n),
    ∀ m : Fin l.length, l[m.1].Valid (after T (l.take m.1))
  straightening : ∀ m : Fin l.length, ∃ r, IsStraightening (slope r) (δ m) (S m) ∧
    IsCut r (flipCorner (c (((m : ℕ) + 1 / 2) / l.length)) l[m.1])
  window : ∀ (m : Fin l.length) (t : ℝ),
    |(l.length : ℝ) * t - ((m : ℕ) + 1 / 2)| ≤ 1 / 10 → c t = c (((m : ℕ) + 1 / 2) / l.length)
  margin : ε ≤ 1 / (4 * l.length)
  obj_eq : ∀ a a', partner l a = some a' → obj a'.1 a'.2 = obj a.1 a.2
  coupon_left : ∀ m : Fin l.length,
    (coupon m).left = RibbonGraphB.tensorList ((facePorts l[m.1].positive false).map (obj m))
  coupon_right : ∀ m : Fin l.length,
    (coupon m).right = RibbonGraphB.tensorList ((facePorts l[m.1].positive true).map (obj m))
  scale_pos : ∀ a, 0 < e a
  scale_eq : ∀ a a', partner l a = some a' → e a' = e a
  smooth : ContDiff ℝ ∞ G
  sign : ∀ m : Fin l.length, ∀ j, ∀ t ∈ Ico (0 : ℝ) 1, 0 < outward l[m.1].positive *
    det3 (fderiv ℝ (G ∘ spider (c ((m + 1 / 2) / l.length)) l[m.1] (S m) l.length m)
        (DualModel.leg j t) (1, 0, 0))
      (fderiv ℝ (G ∘ spider (c ((m + 1 / 2) / l.length)) l[m.1] (S m) l.length m)
        (DualModel.leg j t) (0, 1, 0))
      (fderiv ℝ (G ∘ spider (c ((m + 1 / 2) / l.length)) l[m.1] (S m) l.length m)
        (DualModel.leg j t) (0, 0, 1))
  regular : ∀ a, ∀ t ∈ Icc (legCut (δ a.1)) 1, Injective (fderiv ℝ
    (G ∘ laneMap c (faceCorners l[a.1.1] a.2))
      (axisPoint (branchTime l[a.1.1] (S a.1) l.length a.1.1 a.2 (δ a.1) (faceLevel l ε a) t)))
  upright : ∀ m, (shownSquare c l S G m (0, 0)).2.1 < (shownSquare c l S G m (1, 1)).2.1 ∧
    (shownSquare c l S G m (0, 0)).2.2 < (shownSquare c l S G m (1, 1)).2.2 ∧
    ∀ q ∈ unitSquare, shownSquare c l S G m q = shownPlaque c l S G m q
  plaque_mem : ∀ m, ∀ q ∈ unitSquare, shownPlaque c l S G m q ∈ openCube
  plaque_apart : ∀ m m', ∀ q ∈ unitSquare, ∀ q' ∈ unitSquare,
    shownPlaque c l S G m q = shownPlaque c l S G m' q' → m = m'
  slot_contDiff : ∀ k, ContDiff ℝ ∞ (slot k)
  slot_mem : ∀ k, ∀ s ∈ Ioo (0 : ℝ) 1, slot k s ∈ openCube
  slot_end : ∀ k top, ∃ p ∈ (if top then B else A).pts, slotCol k = p.2.2.1 ∧ p.2.2.2 = up ∧
    p.2.1 = (1, 0) ∧ IsVerticalEnd (slot k) (fun _ => (1, 0, 0)) top top p.1 (1, 0)
  leg_mem : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, (partner l a = none → t ≠ 1) →
    G (legCurve c l S δ ε a t) ∈ openCube
  immersed : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, (deriv (shownCurve c l S δ ε G slot p) t).2 ≠ 0
  avoids : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, ∀ m, ∀ q ∈ unitSquare,
    (shownCurve c l S δ ε G slot p t).2 = (shownPlaque c l S G m q).2 →
      ∃ j, p = Sum.inl (m, j) ∧ t = 0
  curves_apart : ∀ p p', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    shownCurve c l S δ ε G slot p t = shownCurve c l S δ ε G slot p' t' →
      (p = p' ∧ t = t') ∨ ∃ a a', partner l a = some a' ∧ p = Sum.inl a ∧ p' = Sum.inl a' ∧
        t = 1 ∧ t' = 1
  free_end : ∀ a, partner l a = none → ∃ top, ∃ p ∈ (if top then B else A).pts,
    obj a.1 a.2 = p.2.2.1 ∧ p.2.2.2 = (leaves l[a.1.1] a.2 == top) ∧ p.2.1 = (1, 0) ∧
    G (laneMap c (faceCorners l[a.1.1] a.2) (axisPoint (faceLevel l ε a))) =
      (p.1.1, p.1.2, RibbonGraphB.level top) ∧
    ∀ᶠ s in 𝓝 (faceLevel l ε a),
      (G (laneMap c (faceCorners l[a.1.1] a.2) (axisPoint s))).1 = p.1.1 ∧
      (G (laneMap c (faceCorners l[a.1.1] a.2) (axisPoint s))).2.1 = p.1.2 ∧
      fderiv ℝ G (laneMap c (faceCorners l[a.1.1] a.2) (axisPoint s))
        (fderiv ℝ (laneMap c (faceCorners l[a.1.1] a.2)) (axisPoint s) (e a, 0, 0)) = (1, 0, 0)
  covered : ∀ top, ∀ p ∈ (if top then B else A).pts,
    (∃ a, partner l a = none ∧ G (laneMap c (faceCorners l[a.1.1] a.2)
      (axisPoint (faceLevel l ε a))) = (p.1.1, p.1.2, RibbonGraphB.level top)) ∨
    ∃ k, slot k (RibbonGraphB.level top) = (p.1.1, p.1.2, RibbonGraphB.level top)

end Pieces

section Shown

variable {c : ℝ → Fin n → ℂ} {l : List (Flip (Vertex n) N)}
  {S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {δ : Fin l.length → ℝ} {ε : ℝ}
  {e : Fin l.length × Fin 4 → ℝ} {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {slot : κ → ℝ → ℝ × ℝ × ℝ}
  {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {obj : Fin l.length → Fin 4 → C} {coupon : Fin l.length → Arrow C} {up : Bool}
  {slotCol : κ → C} {A B : Boundary C}

private theorem injective_of_injective_comp {F Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {x : ℝ × ℝ × ℝ} (hF : DifferentiableAt ℝ F (Φ x)) (hΦ : DifferentiableAt ℝ Φ x)
    (h : Injective (fderiv ℝ (F ∘ Φ) x)) :
    Injective (fderiv ℝ Φ x) ∧ Injective (fderiv ℝ F (Φ x)) := by
  rw [fderiv_comp x hF hΦ, ContinuousLinearMap.coe_comp] at h
  have h₁ : Injective (fderiv ℝ Φ x) := h.of_comp
  exact ⟨h₁, h.of_comp_right
    (LinearMap.surjective_of_injective (f := (fderiv ℝ Φ x).toLinearMap) h₁)⟩

private theorem injective_of_sign {L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ} {b : Bool}
    (h : 0 < outward b * det3 (L (1, 0, 0)) (L (0, 1, 0)) (L (0, 0, 1))) : Injective L := by
  have hL := injective_of_det3_pos (outward b • L) (by
    cases b <;> simp [det3, outward] at h ⊢ <;> linarith)
  exact fun x y e' => hL (by simp [e'])

namespace IsShownBy

variable (h : IsShownBy c l S δ ε e G slot obj coupon up slotCol A B)

include h

theorem gap (a : Fin l.length × Fin 4) : 1 / (8 * (l.length : ℝ)) ≤
    sense l[a.1.1] a.2 * (windowEdge l[a.1.1] l.length a.1.1 a.2 - faceLevel l ε a) :=
  h.valid.elim fun _ hT => faceLevel_gap hT h.margin a

theorem delta_pos (m : Fin l.length) : 0 < δ m :=
  (h.straightening m).elim fun _ hr => hr.1.pos

theorem contDiff_leg (a : Fin l.length × Fin 4) :
    ContDiff ℝ ∞ (legCurve c l S δ ε a) ∧ ContDiff ℝ ∞ (legNormal c l S δ ε e a) :=
  (h.straightening a.1).elim fun _ hr =>
    contDiff_branch h.contDiff_path hr.1 a.1.pos hr.2 (h.window a.1)

theorem contDiff_curve : ∀ p, ContDiff ℝ ∞ (shownCurve c l S δ ε G slot p)
  | .inl a => h.smooth.comp (h.contDiff_leg a).1
  | .inr k => h.slot_contDiff k

theorem contDiff_frame : ∀ p, ContDiff ℝ ∞ (shownFrame (κ := κ) c l S δ ε e G p)
  | .inl a => ((h.smooth.fderiv_right (m := ∞) (by simp)).comp
      (h.contDiff_leg a).1).clm_apply (h.contDiff_leg a).2
  | .inr _ => contDiff_const

/-- At the coupon a leg is the image of the model leg. -/
theorem eventually_start (a : Fin l.length × Fin 4) {t : ℝ} (ht : t < legCut (δ a.1)) :
    shownCurve c l S δ ε G slot (Sum.inl a) =ᶠ[𝓝 t]
        (G ∘ spider (c ((a.1 + 1 / 2) / l.length)) l[a.1.1] (S a.1) l.length a.1) ∘
          DualModel.leg a.2 ∧
      shownFrame (κ := κ) c l S δ ε e G (Sum.inl a) =ᶠ[𝓝 t] fun s =>
        fderiv ℝ (G ∘ spider (c ((a.1 + 1 / 2) / l.length)) l[a.1.1] (S a.1) l.length a.1)
          (DualModel.leg a.2 s) (DualModel.legFraming a.2 s) := by
  obtain ⟨r, hr, -⟩ := h.straightening a.1
  obtain ⟨h₁, h₂⟩ := branch_eventually_leg (c := c) (f := l[a.1.1]) (S := S a.1)
    (F := l.length) (k := a.1.1) (j := a.2) (L := faceLevel l ε a) (e := e a) ht
  constructor
  · filter_upwards [h₁] with s hs
    exact congrArg G hs
  · filter_upwards [h₁, h₂] with s hs hs'
    simp only [shownFrame, Sum.elim_inl, legNormal, legCurve, hs, hs', Function.comp_apply]
    rw [fderiv_comp _ (h.smooth.differentiable (by simp) _)
      ((contDiff_spider _ _ hr.contDiff _ _).differentiable (by simp) _)]
    rfl

/-- At the RibbonGraphB.level a leg is the strand of its face, run linearly in time. -/
theorem eventually_level (a : Fin l.length × Fin 4) : ∀ᶠ t in 𝓝 (1 : ℝ),
    shownCurve c l S δ ε G slot (Sum.inl a) t = G (laneMap c (faceCorners l[a.1.1] a.2)
        (axisPoint (faceLevel l ε a + sense l[a.1.1] a.2 / (8 * l.length) * (1 - t)))) ∧
      shownFrame (κ := κ) c l S δ ε e G (Sum.inl a) t = fderiv ℝ G
        (laneMap c (faceCorners l[a.1.1] a.2)
          (axisPoint (faceLevel l ε a + sense l[a.1.1] a.2 / (8 * l.length) * (1 - t))))
        (fderiv ℝ (laneMap c (faceCorners l[a.1.1] a.2))
          (axisPoint (faceLevel l ε a + sense l[a.1.1] a.2 / (8 * l.length) * (1 - t)))
          (e a, 0, 0)) := by
  obtain ⟨r, hr, -⟩ := h.straightening a.1
  filter_upwards [branch_eventually_level (c := c) (f := l[a.1.1]) (F := l.length) (k := a.1.1)
    (j := a.2) (L := faceLevel l ε a) (e := e a) hr] with t ht
  simp only [shownCurve, shownFrame, Sum.elim_inl, legCurve, legNormal, ht.1, ht.2, and_self]

/-- A framing is nowhere along its curve. -/
theorem independent : ∀ p, ∀ t ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
    ![deriv (shownCurve c l S δ ε G slot p) t, shownFrame (κ := κ) c l S δ ε e G p t]
  | .inr k, t, ht => by
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    have h2 := congrArg Prod.snd hxy
    simp only [shownFrame, Sum.elim_inr, Prod.snd_add, Prod.smul_snd, Prod.snd_zero,
      Prod.mk_zero_zero, smul_zero, add_zero] at h2
    obtain rfl : x = 0 := (smul_eq_zero.1 h2).resolve_right (h.immersed _ t ht)
    exact ⟨rfl, by simpa [shownFrame] using congrArg Prod.fst hxy⟩
  | .inl a, t, ht => by
    obtain ⟨r, hr, hcut⟩ := h.straightening a.1
    set P := spider (c ((a.1 + 1 / 2) / l.length)) l[a.1.1] (S a.1) l.length a.1
    set Λ := laneMap c (faceCorners l[a.1.1] a.2)
    have hG : Differentiable ℝ G := h.smooth.differentiable (by simp)
    have hP : Differentiable ℝ P :=
      (contDiff_spider _ _ hr.contDiff _ _).differentiable (by simp)
    have hΛ : Differentiable ℝ Λ :=
      (contDiff_laneMap h.contDiff_path _).differentiable (by simp)
    have hleg : ∀ s ∈ Ico (0 : ℝ) 1, Injective (fderiv ℝ (G ∘ P) (DualModel.leg a.2 s)) :=
      fun s hs => injective_of_sign (h.sign a.1 a.2 s hs)
    have hli := linearIndependent_branch h.contDiff_path hr a.1.pos hcut (h.window a.1) (h.gap a)
      (h.scale_pos a) (fun s hs => (injective_of_injective_comp (hG _) (hP _) (hleg s hs)).1)
      (fun s hs => (injective_of_injective_comp (hG _) (hΛ _) (h.regular a s hs)).1) ht
    have hinj : Injective (fderiv ℝ G (legCurve c l S δ ε a t)) := by
      rcases lt_or_ge t (legCut (δ a.1)) with hlt | hle
      · rw [show legCurve c l S δ ε a t = P (DualModel.leg a.2 t) from
          (branch_eventually_leg (L := faceLevel l ε a) (e := e a) hlt).1.self_of_nhds]
        exact (injective_of_injective_comp (hG _) (hP _) (hleg t
          ⟨ht.1, hlt.trans (legCut_mem hr.pos).2⟩)).2
      · rw [show legCurve c l S δ ε a t = Λ (axisPoint (branchTime l[a.1.1] (S a.1) l.length
            a.1.1 a.2 (δ a.1) (faceLevel l ε a) t)) from (branch_eventually_lane (e := e a)
          h.contDiff_path hr a.1.pos hcut (h.window a.1) hle).1.self_of_nhds]
        exact (injective_of_injective_comp (hG _) (hΛ _) (h.regular a t ⟨hle, ht.2⟩)).2
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    rw [show deriv (shownCurve c l S δ ε G slot (Sum.inl a)) t =
        fderiv ℝ G (legCurve c l S δ ε a t) (deriv (legCurve c l S δ ε a) t) from
        fderiv_comp_deriv t (hG _) ((h.contDiff_leg a).1.differentiable (by simp) t),
      show shownFrame (κ := κ) c l S δ ε e G (Sum.inl a) t =
        fderiv ℝ G (legCurve c l S δ ε a t) (legNormal c l S δ ε e a t) from rfl,
      ← map_smul, ← map_smul, ← map_add] at hxy
    exact LinearIndependent.pair_iff.1 hli x y (hinj (hxy.trans (map_zero _).symm))

theorem ne_partner {a a' : Fin l.length × Fin 4} (hp : partner l a = some a') : a ≠ a' := by
  rintro rfl
  obtain ⟨T, hT⟩ := h.valid
  have := (faceCorners_partner hT hp).2.1
  rcases sense_eq_or l[a.1.1] a.2 with e' | e' <;> rw [e'] at this <;> norm_num at this

/-- **The joins**: the levels of joined faces. -/
def matching : Matching ((Fin l.length × Fin 4) ⊕ κ) where
  mate
    | (.inl a, true) => (partner l a).elim (.inl a, true) fun a' => (.inl a', true)
    | x => x
  mate_mate := by
    rintro ⟨a | k, _ | _⟩ <;> try rfl
    cases hp : partner l a with
    | none => simp [hp]
    | some a' => simp [hp, h.valid.elim fun _ hT => partner_symm hT hp]

theorem mate_top (a : Fin l.length × Fin 4) : h.matching.mate (Sum.inl a, true) =
    (partner l a).elim ((Sum.inl a : _ ⊕ κ), true) fun a' => (Sum.inl a', true) :=
  rfl

theorem exists_of_mate_ne {z : ((Fin l.length × Fin 4) ⊕ κ) × Bool}
    (hz : h.matching.mate z ≠ z) : ∃ a a', partner l a = some a' ∧ z = (Sum.inl a, true) ∧
      h.matching.mate z = (Sum.inl a', true) := by
  obtain ⟨a | k, _ | _⟩ := z <;> try exact absurd rfl hz
  cases hp : partner l a with
  | none => exact absurd (by simp [h.mate_top, hp]) hz
  | some a' => exact ⟨a, a', hp, rfl, by simp [h.mate_top, hp]⟩

theorem mate_of_none {a : Fin l.length × Fin 4} (hp : partner l a = none) :
    h.matching.mate (Sum.inl a, true) = (Sum.inl a, true) := by
  simp [h.mate_top, hp]

/-- Joined legs fit together. -/
theorem fits [Finite κ] : h.matching.Fits (shownCurve c l S δ ε G slot) ∧
    h.matching.Fits (shownFrame (κ := κ) c l S δ ε e G) := by
  constructor <;>
  · intro x hx
    obtain ⟨a, a', hp, hxa, hm⟩ := h.exists_of_mate_ne hx
    obtain rfl : x = (Sum.inl a, false) := by
      rw [← Chain.turn_turn x, hxa]
      rfl
    rw [hm]
    obtain ⟨T, hT⟩ := h.valid
    obtain ⟨hcor, hsense, -⟩ := faceCorners_partner hT hp
    have h₁ := ((continuous_const.add continuous_id).tendsto' (0 : ℝ) 1 (add_zero 1)).eventually
      (h.eventually_level a)
    have h₂ := ((continuous_const.sub continuous_id).tendsto' (0 : ℝ) 1 (sub_zero 1)).eventually
      (h.eventually_level a')
    filter_upwards [h₁, h₂] with t ht ht'
    simp only [id, Pi.add_apply, Pi.sub_apply] at ht ht'
    simp only [trav, Bool.false_eq_true, if_false, if_true]
    have e₀ : faceLevel l ε a' + sense l[a'.1.1] a'.2 / (8 * l.length) * (1 - (1 - t)) =
        faceLevel l ε a + sense l[a.1.1] a.2 / (8 * l.length) * (1 - (1 + t)) := by
      rw [hsense, faceLevel_partner hT hp]
      ring
    first
    | rw [ht.1, ht'.1, e₀, hcor]
    | rw [ht.2, ht'.2, e₀, hcor, h.scale_eq a a' hp]

/-- The port of a leg on the rectangle. -/
theorem shownCurve_zero (m : Fin l.length) (j : Fin 4) :
    shownCurve c l S δ ε G slot (Sum.inl (m, j)) 0 = shownPlaque c l S G m
      (DualModel.port j, RibbonGraphB.level (leaves l[m.1] j)) := by
  have hc0 : (0 : ℝ) < legCut (δ m) := by linarith [(legCut_mem (h.delta_pos m)).1]
  rw [(h.eventually_start (m, j) hc0).1.self_of_nhds, ← (h.upright m).2.2 _ ?_]
  · simp only [Function.comp_apply, DualModel.leg_zero, shownSquare, leaves]
    cases l[m.1].positive <;> cases DualModel.isUpper j <;> simp [RibbonGraphB.level]
  · refine Diagram.mem_unitSquare_level ?_ _
    fin_cases j <;> norm_num [DualModel.port, DualModel.side]

/-- A curve is seen over a rectangle at its own leg alone. -/
theorem avoids_leg {p : (Fin l.length × Fin 4) ⊕ κ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {m : Fin l.length} {q : ℝ × ℝ} (hq : q ∈ unitSquare)
    (e' : (shownCurve c l S δ ε G slot p t).2 = (shownPlaque c l S G m q).2) :
    ∃ j top, p = Sum.inl (m, j) ∧ j ∈ facePorts l[m.1].positive top ∧ t = 0 ∧
      q.2 = RibbonGraphB.level top := by
  obtain ⟨j, rfl, rfl⟩ := h.avoids p t ht m q hq e'
  refine ⟨j, leaves l[m.1] j, rfl, mem_facePorts.2 rfl, rfl, ?_⟩
  rw [h.shownCurve_zero] at e'
  have e₂ := congrArg Prod.snd e'
  simp only [shownPlaque, add_right_inj, mul_eq_mul_left_iff,
    (sub_pos.2 (h.upright m).2.1).ne', or_false] at e₂
  exact e₂.symm

/-- A leg leaves its rectangle at its port. -/
theorem isLegAt (m : Fin l.length) (j : Fin 4) :
    IsLegAt (shownCurve c l S δ ε G slot (Sum.inl (m, j)))
      (shownFrame (κ := κ) c l S δ ε e G (Sum.inl (m, j))) (shownPlaque c l S G m) false
      (leaves l[m.1] j) (DualModel.port j) := by
  obtain ⟨r, hr, -⟩ := h.straightening m
  obtain ⟨h₁, h₂⟩ := h.eventually_start (m, j)
    (show (0 : ℝ) < legCut (δ m) by linarith [(legCut_mem hr.pos).1])
  exact DualModel.isLegAt_map_leg
    ((h.smooth.comp (contDiff_spider _ _ hr.contDiff _ _)).differentiable (by simp))
    (h.sign m j 0 ⟨le_rfl, zero_lt_one⟩)
    ((contDiff_shownPlaque c l S G m).differentiable (by simp))
    (fun q hq => ((h.upright m).2.2 q hq).symm) h₁ h₂.self_of_nhds

/-- A leg that ends near the seam ends vertically, framed towards the viewer. -/
theorem isVerticalEnd {a : Fin l.length × Fin 4} {top : Bool} {p : ℝ × ℝ}
    (hpt : G (laneMap c (faceCorners l[a.1.1] a.2) (axisPoint (faceLevel l ε a))) =
      (p.1, p.2, RibbonGraphB.level top))
    (hev : ∀ᶠ s in 𝓝 (faceLevel l ε a),
      (G (laneMap c (faceCorners l[a.1.1] a.2) (axisPoint s))).1 = p.1 ∧
      (G (laneMap c (faceCorners l[a.1.1] a.2) (axisPoint s))).2.1 = p.2 ∧
      fderiv ℝ G (laneMap c (faceCorners l[a.1.1] a.2) (axisPoint s))
        (fderiv ℝ (laneMap c (faceCorners l[a.1.1] a.2)) (axisPoint s) (e a, 0, 0)) =
          (1, 0, 0)) :
    IsVerticalEnd (shownCurve c l S δ ε G slot (Sum.inl a))
      (shownFrame (κ := κ) c l S δ ε e G (Sum.inl a)) true top p (1, 0) := by
  have ht : Tendsto (fun t : ℝ => faceLevel l ε a + sense l[a.1.1] a.2 / (8 * l.length) * (1 - t))
      (𝓝 1) (𝓝 (faceLevel l ε a)) :=
    (by fun_prop : Continuous _).tendsto' _ _ (by simp)
  have key := (h.eventually_level a).and (ht.eventually hev)
  obtain ⟨⟨e₁, e₂⟩, -, -, e₅⟩ := key.self_of_nhds
  have hν : shownFrame (κ := κ) c l S δ ε e G (Sum.inl a) 1 = (1, 0, 0) := by rw [e₂, e₅]
  refine ⟨?_, hν, nhdsWithin_le_nhds (key.mono fun t ht => ?_)⟩
  · show shownCurve c l S δ ε G slot (Sum.inl a) 1 = _
    rw [e₁, sub_self, mul_zero, add_zero, hpt]
  · obtain ⟨⟨f₁, f₂⟩, f₃, f₄, f₅⟩ := ht
    exact ⟨by rw [f₁, f₃], by rw [f₁, f₄],
      (f₂.trans f₅).trans (by rw [show RibbonGraphB.level true = (1 : ℝ) from rfl, hν])⟩

variable [RightRigidCategory C] [Finite κ]

/-- **The pieces of the picture on the screen**, joined at the levels. -/
def assembly : Assembly A B ((Fin l.length × Fin 4) ⊕ κ) (Fin l.length) where
  M := h.matching
  dir := Sum.elim (fun a => leaves l[a.1.1] a.2) fun _ => up
  col := Sum.elim (fun a => obj a.1 a.2) slotCol
  legs m top := (facePorts l[m.1].positive top).map fun j => (Sum.inl (m, j), false)
  arrow := coupon
  curve := shownCurve c l S δ ε G slot
  frame := shownFrame c l S δ ε e G
  plaque := shownPlaque c l S G
  legs_nodup m top := (nodup_facePorts _ _).map fun j j' hjj => by simpa using hjj
  legs_disjoint m top m' top' hne := by
    intro z hz hz'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hz
    obtain ⟨j', hj', e'⟩ := List.mem_map.1 hz'
    simp only [Prod.mk.injEq, Sum.inl.injEq, and_true] at e'
    obtain ⟨rfl, rfl⟩ := e'
    rw [mem_facePorts] at hj hj'
    exact hne (Prod.ext rfl (hj.symm.trans hj'))
  legs_unmatched m top z hz := by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz
    rfl
  mate_col z := by
    by_cases hz : h.matching.mate z = z
    · rw [hz]
    obtain ⟨a, a', hp, rfl, hm⟩ := h.exists_of_mate_ne hz
    rw [hm]
    exact h.obj_eq a a' hp
  mate_dir z hz := by
    obtain ⟨a, a', hp, rfl, hm⟩ := h.exists_of_mate_ne hz
    obtain ⟨T, hT⟩ := h.valid
    rw [hm]
    simp [(faceCorners_partner hT hp).2.2]
  arrow_left m := by
    rw [h.coupon_left, List.map_map]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    rw [mem_facePorts] at hj
    simp [pieceColour, leaves, hj]
  arrow_right m := by
    rw [h.coupon_right, List.map_map]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    rw [mem_facePorts] at hj
    simp [pieceColour, leaves, hj]
  curve_contDiff := h.contDiff_curve
  frame_contDiff := h.contDiff_frame
  plaque_contDiff := contDiff_shownPlaque c l S G
  fits_curve := h.fits.1
  fits_frame := h.fits.2
  independent := h.independent
  curve_injective p p' t t' ht ht' e' := by
    rcases h.curves_apart p p' t ht t' ht' e' with h' | ⟨a, a', hp, rfl, rfl, rfl, rfl⟩
    · exact Or.inl h'
    · exact Or.inr ⟨true, true, rfl, rfl, by simp [h.mate_top, hp],
        by simp [h.ne_partner hp]⟩
  plaque_upward m q _ := by
    rw [fderiv_shownPlaque]
    simpa using (h.upright m).2.1
  plaque_immersion m q _ w w' e' := by
    rw [fderiv_shownPlaque, fderiv_shownPlaque] at e'
    obtain ⟨hl, hb, -⟩ := h.upright m
    exact Prod.ext (mul_left_cancel₀ (sub_pos.2 hl).ne' (congrArg (fun z => z.2.1) e'))
      (mul_left_cancel₀ (sub_pos.2 hb).ne' (congrArg (fun z => z.2.2) e'))
  plaque_injective m m' q q' hq hq' e' := by
    obtain rfl := h.plaque_apart m m' q hq q' hq' e'
    obtain ⟨hl, hb, -⟩ := h.upright m
    simp only [shownPlaque, Prod.mk.injEq, add_right_inj, mul_eq_mul_left_iff,
      (sub_pos.2 hl).ne', (sub_pos.2 hb).ne', or_false, true_and] at e'
    exact ⟨rfl, Prod.ext e'.1 e'.2⟩
  plaque_mem_openCube := h.plaque_mem
  curve_plaque p m t q ht hq e' := by
    obtain ⟨j, top, rfl, hj, rfl, hq2⟩ := h.avoids_leg ht hq (congrArg Prod.snd e')
    exact ⟨false, top, List.mem_map_of_mem hj, rfl, hq2⟩
  legs_attached m top := by
    refine ⟨[1 / 3, 2 / 3], List.sortedLT_iff_pairwise.2 (by norm_num), by norm_num, ?_⟩
    rw [List.forall₂_map_left_iff]
    have key : ∀ j ∈ facePorts l[m.1].positive top, ∀ x, DualModel.port j = x →
        IsLegAt (shownCurve c l S δ ε G slot (Sum.inl (m, j)))
          (shownFrame (κ := κ) c l S δ ε e G (Sum.inl (m, j))) (shownPlaque c l S G m) false
          top x := fun j hj x hx => hx ▸ (mem_facePorts.1 hj) ▸ h.isLegAt m j
    revert key
    cases l[m.1].positive <;> cases top <;> intro key <;>
      exact List.Forall₂.cons (key _ (by simp [facePorts]) _
          (by simp [DualModel.port, DualModel.side]; norm_num))
        (List.Forall₂.cons (key _ (by simp [facePorts]) _
          (by simp [DualModel.port, DualModel.side]; norm_num)) List.Forall₂.nil)
  curve_mem_openCube := fun p t ht hfree => match p with
    | .inl a => h.leg_mem a t ht fun hp =>
        hfree true (h.mate_of_none hp) fun m top => by simp
    | .inr k => h.slot_mem k t
        ⟨ht.1.lt_of_ne' (hfree false rfl fun m top => by simp),
          ht.2.lt_of_ne (hfree true rfl fun m top => by simp)⟩
  outer_end := by
    rintro ⟨a | k, b⟩ hm hlegs
    · cases b with
      | false => exact absurd (List.mem_map_of_mem (mem_facePorts.2 rfl)) (hlegs a.1 _)
      | true =>
        have hp : partner l a = none := by
          cases hp : partner l a with
          | none => rfl
          | some a' =>
            simp only [h.mate_top, hp, Option.elim, Prod.mk.injEq, Sum.inl.injEq, and_true] at hm
            exact absurd hm.symm (h.ne_partner hp)
        obtain ⟨top, p, hp', hcol, hdir, hvec, hpt, hev⟩ := h.free_end a hp
        exact ⟨top, p, hp', hcol, by simpa using hdir, hvec ▸ h.isVerticalEnd hpt hev⟩
    · obtain ⟨p, hp', hcol, hdir, hvec, hv⟩ := h.slot_end k b
      refine ⟨b, p, hp', hcol, ?_, ?_⟩
      · rw [hdir]
        cases b <;> cases up <;> rfl
      · rw [hvec]
        exact hv
  boundary_covered top p hp := by
    rcases h.covered top p hp with ⟨a, ha, hpt⟩ | ⟨k, hk⟩
    · refine ⟨(Sum.inl a, true), h.mate_of_none ha, fun m top => by simp, ?_⟩
      show shownCurve c l S δ ε G slot (Sum.inl a) 1 = _
      rw [(h.eventually_level a).self_of_nhds.1, sub_self, mul_zero, add_zero, hpt]
    · exact ⟨(Sum.inr k, top), by cases top <;> rfl, fun m top => by simp, hk⟩

/-- **The diagram on the screen.** -/
def diagram : Diagram A B :=
  h.assembly.diagram

/-- **Its figure** is the straight picture up to the levels, shown, and the slots. -/
theorem figure_diagram : h.diagram.figure =
    Figure.map G ((⨆ a : Fin l.length × Fin 4, curveFigureOn (Icc 0 1) (legCurve c l S δ ε a)
        (legNormal c l S δ ε e a) (outward (leaves l[a.1.1] a.2)) (obj a.1 a.2)) ⊔
        spiderSquares c l S coupon) ⊔
      ⨆ k, curveFigureOn (Icc 0 1) (slot k) (fun _ => (1, 0, 0)) (outward up) (slotCol k) := by
  rw [diagram, Assembly.figure_diagram]
  have hmap := fun a : Fin l.length × Fin 4 => congrArg Prod.fst (curveFigureOn_map
    (C := C) (h.smooth.differentiable (by simp)) ((h.contDiff_leg a).1.differentiable (by simp))
    (Icc 0 1) (legNormal c l S δ ε e a) (outward (leaves l[a.1.1] a.2)) (obj a.1 a.2))
  simp only [Figure.map] at hmap
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sup, Prod.fst_iSup, Figure.map, spiderSquares, sup_eq_union, union_empty,
      iSup_eq_iUnion, image_iUnion, hmap]
    ext z
    simp only [curveFigureOn, mem_union, mem_iUnion, mem_ofPred_eq, Sum.exists]
    rfl
  · simp only [Prod.snd_sup, Prod.snd_iSup, Figure.map, spiderSquares, sup_eq_union,
      curveFigureOn_snd, iSup_eq_iUnion, iUnion_empty, empty_union, union_empty, ← range_comp]
    congr 1
    funext m
    refine Prod.ext (funext fun q => ?_) rfl
    exact ((h.upright m).2.2 q q.2).symm

/-- **The picture on the screen is a front picture.** -/
theorem isFrontPicture : h.diagram.IsFrontPicture where
  annular r := by
    classical
    refine decide_eq_false (not_not.2 ?_)
    have key : ∀ p : (Fin l.length × Fin 4) ⊕ κ, h.matching.mate (p, false) = (p, false) := by
      rintro (a | k) <;> rfl
    have hz := h.assembly.M.isPath_of_mate_eq
      (key (h.assembly.M.piece (h.assembly.chain r) 0).1)
    have hc : h.assembly.M.chainOf ((h.assembly.M.piece (h.assembly.chain r) 0).1, false) =
        h.assembly.chain r := by
      rcases Chain.eq_or_eq_turn_of_fst_eq
        (x := ((h.assembly.M.piece (h.assembly.chain r) 0).1, false))
        (y := h.assembly.M.piece (h.assembly.chain r) 0) rfl with e' | e'
      · rw [e', h.assembly.M.chainOf_piece]
      · rw [e', h.assembly.M.chainOf_turn, h.assembly.M.chainOf_piece]
    rwa [hc] at hz
  upright x := ⟨_, _, _, _, (h.upright _).1, (h.upright _).2.1, fun _ _ => rfl⟩
  immersed r s hs := by
    obtain ⟨j, hj, u, hu, rfl, -, -, hd⟩ := h.assembly.exists_local r hs
    show (deriv (h.assembly.strand r) _).2 ≠ 0
    rw [hd, Prod.smul_snd]
    refine smul_ne_zero (mul_ne_zero ?_ ?_) (h.immersed _ _ (ite_sub_mem_Icc _ hu))
    · exact (Nat.cast_pos.2 (h.assembly.M.len_pos _)).ne'
    · split_ifs <;> norm_num
  avoids r x s hs q hq e' := by
    obtain ⟨j, hj, u, hu, rfl, hst, -, -⟩ := h.assembly.exists_local r hs
    change (h.assembly.strand r _).2 = _ at e'
    rw [hst] at e'
    obtain ⟨i, top, hp, hi, hw, hq2⟩ := h.avoids_leg (ite_sub_mem_Icc _ hu) hq e'
    have hmem : ((h.assembly.M.piece (h.assembly.chain r) j).1, false) ∈
        h.assembly.legs ((Finite.equivFin _).symm x) top :=
      List.mem_map.2 ⟨i, hi, by rw [hp]⟩
    obtain ⟨e₁, he, hpos⟩ := h.assembly.endMap_of_param r hj
      (h.assembly.legs_unmatched _ _ _ hmem) (u := u) hw
    exact ⟨e₁, top, he ▸ List.mem_map_of_mem hmem, hpos, hq2⟩

end IsShownBy

end Shown

end DefectTQFT.SurgeryHQFT.OpenBook.Cell

end
