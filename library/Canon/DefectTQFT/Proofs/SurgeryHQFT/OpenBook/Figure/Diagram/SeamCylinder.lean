/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Figure.Diagram.Drawing
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Closure.Caps
import Canon.DefectTQFT.Proofs.SurgeryHQFT.OpenBook.Closure.Straighten
import Canon.Lemmas.RibbonGraph.Centred
import Canon.Lemmas.RibbonGraph.CurveCalculus

/-!
# The round closure of the picture on the screen

The vertical ribbons that close a diagram go by the round closure to the rings through its
boundary points, at the times within `ε` of the seam.  So when the round closure of the screen
agrees with a map of the straight picture and the ends of the strands near the seam follow these
rings, the closed diagram is the straight picture by this map together with the slots.

## Main definitions

* `boxRing`: the ring through a point of the square.
* `seamSpan`: the times near the seam on either side.

## Main results

* `map_boxMap_cylinder`: the closed vertical ribbons are rings.
* `Cell.IsShownBy.map_boxMap_figure`: the closed diagram.
-/

open Set Filter Function CategoryTheory MonoidalCategory RibbonGraphB Real
open DefectTQFT.SurgeryHQFT.OpenBook.Stages (Flip)
open DefectTQFT.SurgeryHQFT.OpenBook.Model (Vertex)
open scoped ContDiff Topology

universe v u

noncomputable section

namespace DefectTQFT.SurgeryHQFT.OpenBook

variable {R b μ ε : ℝ} {τ : ℝ → ℝ} {C : Type u} [Category.{v} C]

/-- **The ring** through a point of the square, by the turn. -/
def boxRing (R b μ : ℝ) (p : ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  boxMap R b μ id (p.1, p.2, t)

/-- The times near the seam: the first ones at the top of the screen, the last ones at its
bottom. -/
def seamSpan (ε : ℝ) (top : Bool) : Set ℝ :=
  if top then Icc 0 ε else Icc (1 - ε) 1

theorem differentiable_boxRing (R b μ : ℝ) (p : ℝ × ℝ) : Differentiable ℝ (boxRing R b μ p) := by
  unfold boxRing boxMap
  fun_prop

theorem boxMap_eq_boxRing (x y z : ℝ) : boxMap R b μ τ (x, y, z) = boxRing R b μ (x, y) (τ z) :=
  rfl

theorem boxRing_add_one (p : ℝ × ℝ) (t : ℝ) :
    boxRing R b μ p (t + 1) = boxRing R b μ p t := by
  simp [boxRing, boxMap, mul_add]

section Box

variable (hB : IsBox R b μ τ)

include hB

theorem differentiable_boxMap : Differentiable ℝ (boxMap R b μ τ) := by
  have := hB.contDiff.differentiable (by simp)
  unfold boxMap
  fun_prop

/-- The viewer goes upwards. -/
theorem fderiv_boxMap_fst (q : ℝ × ℝ × ℝ) :
    fderiv ℝ (boxMap R b μ τ) q (1, 0, 0) = μ • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
  refine ((differentiable_boxMap hB q).hasFDerivAt.hasLineDerivAt _).unique ?_
  show HasDerivAt (fun s : ℝ => boxMap R b μ τ (q + s • (1, 0, 0))) _ 0
  have e : (fun s : ℝ => boxMap R b μ τ (q + s • (1, 0, 0))) =
      fun s => boxMap R b μ τ q + s • (μ • ((0 : ℝ), (0 : ℝ), (1 : ℝ))) := funext fun s => by
    simp [boxMap]
    ring
  rw [e]
  exact (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _).congr_deriv (one_smul ℝ _)

/-- The height runs along the ring against the turn. -/
theorem fderiv_boxMap_last (x y z : ℝ) : fderiv ℝ (boxMap R b μ τ) (x, y, z) (0, 0, 1) =
    deriv τ z • deriv (boxRing R b μ (x, y)) (τ z) := by
  refine ((differentiable_boxMap hB (x, y, z)).hasFDerivAt.comp_hasDerivAt z
    ((hasDerivAt_const z x).prodMk ((hasDerivAt_const z y).prodMk (hasDerivAt_id z)))).unique ?_
  exact (differentiable_boxRing R b μ (x, y) (τ z)).hasDerivAt.scomp z
    ((hB.contDiff.differentiable (by simp) z).hasDerivAt)

/-- **The closed vertical ribbons are rings.** -/
theorem map_boxMap_cylinder {A : Boundary C} (hA : A.IsCentred) (hτ₀ : τ 0 = 1 - ε)
    (hτ₁ : τ 1 = ε) (hε : 0 < ε) :
    (A.cylinder.map (stretchHeight 1 3)).map (boxMap R b μ τ) = ⨆ p ∈ A.pts, ⨆ top : Bool,
      curveFigureOn (seamSpan ε top) (boxRing R b μ p.1) (fun _ => (0, 0, 1))
        (-outward p.2.2.2) p.2.2.1 := by
  have hanti : StrictAnti τ := strictAnti_of_deriv_neg hB.deriv_neg
  have hτ₄ : τ 4 = -ε := by
    have := hB.add_four 0
    rw [zero_add, hτ₀] at this
    linarith
  have key : (A.cylinder.map (stretchHeight 1 3)).map (boxMap R b μ τ) = ⨆ p ∈ A.pts,
      curveFigureOn (Icc (-ε) ε) (boxRing R b μ p.1) (fun _ => (0, 0, 1))
        (-outward p.2.2.2) p.2.2.1 := by
    rw [map_stretchHeight_cylinder A 1 (by norm_num)]
    refine Prod.ext (Set.ext fun z => ?_) (by simp [Figure.map, Prod.snd_iSup])
    simp only [Figure.map, Prod.fst_iSup, iSup_eq_iUnion, mem_image, mem_iUnion, mem_ofPred_eq,
      curveFigureOn, exists_prop]
    have hfr : ∀ p ∈ A.pts, ∀ u x y w : ℝ,
        fderiv ℝ (boxMap R b μ τ) (p.1.1, p.1.2, u) (0, 0, x * outward p.2.2.2) =
            (-(x * deriv τ u) * -outward p.2.2.2) • deriv (boxRing R b μ p.1) (τ u) ∧
          fderiv ℝ (boxMap R b μ τ) (p.1.1, p.1.2, u) (y * p.2.1.1, y * p.2.1.2, w) =
            (y * μ) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) +
              (w * deriv τ u) • deriv (boxRing R b μ p.1) (τ u) := by
      intro p hp u x y w
      constructor
      · rw [show ((0 : ℝ), (0 : ℝ), x * outward p.2.2.2) =
          (x * outward p.2.2.2) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp, map_smul,
          fderiv_boxMap_last hB, smul_smul]
        congr 1
        ring
      · rw [(hA p hp).2, show ((y * (1 : ℝ)), y * (0 : ℝ), w) =
          y • ((1 : ℝ), (0 : ℝ), (0 : ℝ)) + w • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) by simp, map_add,
          map_smul, map_smul, fderiv_boxMap_fst hB, fderiv_boxMap_last hB, smul_smul, smul_smul]
    constructor
    · rintro ⟨_, ⟨p, hp, u, hu, x, hx, y, hy, w, rfl⟩, rfl⟩
      obtain ⟨e₁, e₂⟩ := hfr p hp u x y w
      refine ⟨p, hp, τ u, ⟨hτ₄ ▸ hanti.antitone (by linarith [hu.2]), hτ₁ ▸ hanti.antitone hu.1⟩,
        -(x * deriv τ u), by linarith [mul_neg_of_pos_of_neg hx (hB.deriv_neg u)], y * μ,
        mul_pos hy hB.scale_pos, w * deriv τ u, ?_⟩
      simp only [boxMap_eq_boxRing, Prod.mk.eta, e₁, e₂]
    · rintro ⟨p, hp, t, ht, a, ha, y, hy, w, rfl⟩
      obtain ⟨u, hu, rfl⟩ : ∃ u ∈ Icc (1 : ℝ) 4, τ u = t :=
        intermediate_value_Icc' (by norm_num) hB.contDiff.continuous.continuousOn
          (by rwa [hτ₁, hτ₄])
      have hne := hB.deriv_neg u
      obtain ⟨e₁, e₂⟩ := hfr p hp u (a / -deriv τ u) (y / μ) (w / deriv τ u)
      refine ⟨_, ⟨p, hp, u, ⟨hu.1, by linarith [hu.2]⟩, a / -deriv τ u,
        div_pos ha (neg_pos.2 hne), y / μ, div_pos hy hB.scale_pos, w / deriv τ u, rfl⟩, ?_⟩
      rw [e₁, e₂, boxMap_eq_boxRing, div_mul_cancel₀ _ hB.scale_pos.ne',
        div_mul_cancel₀ _ hne.ne,
        show -(a / -deriv τ u * deriv τ u) = a by field_simp [hne.ne]]
  rw [key]
  refine iSup_congr fun p => iSup_congr fun _ => ?_
  rw [← Icc_union_Icc_eq_Icc (show -ε ≤ (0 : ℝ) by linarith) hε.le, curveFigureOn_union,
    iSup_bool_eq, sup_comm]
  congr 1
  have him : (fun s : ℝ => 1 * s + 1) '' Icc (-ε) 0 = Icc (1 - ε) 1 := by
    rw [image_affine_Icc' one_pos]
    congr 1 <;> ring
  have h := curveFigureOn_comp_affine_of_pos (Icc (-ε) 0) (boxRing R b μ p.1)
    (fun _ => ((0 : ℝ), (0 : ℝ), (1 : ℝ))) (-outward p.2.2.2) p.2.2.1 one_pos 1
  rw [him] at h
  simpa [seamSpan, boxRing_add_one] using h

end Box

/-- The figure of a curve by a map, where the map carries it to a curve and its framing to the
front of that curve. -/
theorem map_curveFigureOn_eqOn {K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {γ γ' ν ν' : ℝ → ℝ × ℝ × ℝ}
    {a c : ℝ} (hac : a < c) (hγ : Differentiable ℝ γ) (hγ' : Differentiable ℝ γ')
    (hK : ∀ s ∈ Icc a c, DifferentiableAt ℝ K (γ s)) (heq : EqOn (K ∘ γ) γ' (Icc a c))
    (hν : ∀ s ∈ Icc a c, ∃ k > (0 : ℝ), ∃ e : ℝ,
      fderiv ℝ K (γ s) (ν s) = k • ν' s + e • deriv γ' s) (σ : ℝ) (X : C) :
    (curveFigureOn (Icc a c) γ ν σ X).map K = curveFigureOn (Icc a c) γ' ν' σ X := by
  have hd : ∀ s ∈ Icc a c, fderiv ℝ K (γ s) (deriv γ s) = deriv γ' s := fun s hs =>
    (uniqueDiffOn_Icc hac s hs).eq_deriv _
      ((hK s hs).hasFDerivAt.comp_hasDerivAt s (hγ s).hasDerivAt).hasDerivWithinAt
      ((hγ' s).hasDerivAt.hasDerivWithinAt.congr (fun t ht => heq ht) (heq hs))
  refine Prod.ext (Set.ext fun z => ?_) (image_empty _)
  constructor
  · rintro ⟨_, ⟨s, hs, x, hx, y, hy, w, rfl⟩, rfl⟩
    obtain ⟨k, hk, e, he⟩ := hν s hs
    refine ⟨s, hs, x, hx, y * k, mul_pos hy hk, y * e + w, ?_⟩
    simp only [map_smul, map_add, hd s hs, he, smul_add, smul_smul]
    rw [add_assoc, ← add_smul, show K (γ s) = γ' s from heq hs]
  · rintro ⟨s, hs, x, hx, y, hy, w, rfl⟩
    obtain ⟨k, hk, e, he⟩ := hν s hs
    refine ⟨_, ⟨s, hs, x, hx, y / k, div_pos hy hk, w - y / k * e, rfl⟩, ?_⟩
    simp only [map_smul, map_add, hd s hs, he, smul_add, smul_smul]
    rw [div_mul_cancel₀ _ hk.ne', show K (γ s) = γ' s from heq hs, add_assoc, ← add_smul,
      add_sub_cancel]

omit [Category.{v} C] in
/-- Points of a boundary at the ends of a screen that agree are one point at one end. -/
theorem eq_and_eq_of_level {A : Boundary C} {p q : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool}
    (hp : p ∈ A.pts) (hq : q ∈ A.pts) {top top' : Bool}
    (h : (p.1.1, p.1.2, RibbonGraphB.level top) = (q.1.1, q.1.2, RibbonGraphB.level top')) :
    p = q ∧ top = top' :=
  ⟨A.position_injective p hp q hq (Prod.ext (congrArg (fun z : ℝ × ℝ × ℝ => z.1) h)
      (congrArg (fun z : ℝ × ℝ × ℝ => z.2.1) h)),
    Diagram.level_inj (congrArg (fun z : ℝ × ℝ × ℝ => z.2.2) h)⟩

namespace Cell.IsShownBy

variable {n N : ℕ} {κ : Type} [MonoidalCategory C]
  {c : ℝ → Fin n → ℂ} {l : List (Flip (Vertex n) N)}
  {S : Fin l.length → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {δ : Fin l.length → ℝ}
  {e : Fin l.length × Fin 4 → ℝ} {G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {slot : κ → ℝ → ℝ × ℝ × ℝ}
  {obj : Fin l.length → Fin 4 → C} {coupon : Fin l.length → Arrow C} {slotCol : κ → C}
  {A : Boundary C} {K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {S' : κ → ℝ → ℝ × ℝ × ℝ}
  (h : IsShownBy c l S δ ε e G slot obj coupon false slotCol A A)

include h

/-- The picture on the screen by the round closure. -/
theorem map_boxMap_shown (hB : IsBox R b μ τ)
    (hKleg : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1,
      boxMap R b μ τ ∘ G =ᶠ[𝓝 (legCurve c l S δ ε a t)] K)
    (hKsquare : ∀ m : Fin l.length, ∀ q ∈ unitSquare,
      boxMap R b μ τ (shownSquare c l S G m q) =
        K (spider (c ((m + 1 / 2) / l.length)) l[m.1] (S m) l.length m
          (DualModel.square (q.1, if l[m.1].positive then q.2 else 1 - q.2)))) :
    ((Figure.map G ((⨆ a : Fin l.length × Fin 4, curveFigureOn (Icc 0 1)
      (legCurve c l S δ ε a) (legNormal c l S δ ε e a) (outward (leaves l[a.1.1] a.2))
      (obj a.1 a.2)) ⊔ spiderSquares c l S coupon)).map (boxMap R b μ τ)) =
      Figure.map K ((⨆ a : Fin l.length × Fin 4, curveFigureOn (Icc 0 1)
      (legCurve c l S δ ε a) (legNormal c l S δ ε e a) (outward (leaves l[a.1.1] a.2))
      (obj a.1 a.2)) ⊔ spiderSquares c l S coupon) := by
  rw [Figure.map_map (h.smooth.differentiable (by simp)) (differentiable_boxMap hB)]
  refine Figure.map_congr (fun z hz => ?_) fun q hq u => ?_
  · simp only [Prod.fst_sup, Prod.fst_iSup, spiderSquares, sup_eq_union, union_empty,
      iSup_eq_iUnion, mem_iUnion] at hz
    obtain ⟨a, s, hs, x, -, y, -, w, rfl⟩ := hz
    exact hKleg a s hs
  · simp only [Prod.snd_sup, Prod.snd_iSup, spiderSquares, sup_eq_union, curveFigureOn_snd,
      iSup_eq_iUnion, iUnion_empty, empty_union, mem_range] at hq
    obtain ⟨m, rfl⟩ := hq
    exact hKsquare m u u.2

/-- An end of a slot is a stretch of the ring through its boundary point. -/
theorem curveFigureOn_seamSpan_slot (hε : 0 < ε) (hS' : ∀ k, Differentiable ℝ (S' k))
    (hseam : ∀ k top, EqOn (S' k) (boxRing R b μ
      ((slot k (RibbonGraphB.level top)).1, (slot k (RibbonGraphB.level top)).2.1))
      (seamSpan ε top))
    (k : κ) (top : Bool) {p : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (hp : p ∈ A.pts)
    (hk : slot k (RibbonGraphB.level top) = (p.1.1, p.1.2, RibbonGraphB.level top)) :
    curveFigureOn (seamSpan ε top) (S' k) (fun _ => (0, 0, 1)) 1 (slotCol k) =
      curveFigureOn (seamSpan ε top) (boxRing R b μ p.1) (fun _ => (0, 0, 1))
        (-outward p.2.2.2) p.2.2.1 := by
  obtain ⟨p', hp', hcol, hdir, -, hv⟩ := h.slot_end k top
  rw [ite_self] at hp'
  obtain ⟨rfl, -⟩ := eq_and_eq_of_level hp' hp (hv.1.symm.trans hk)
  have heq := hseam k top
  rw [hk] at heq
  rw [hcol, hdir, show -outward false = (1 : ℝ) by simp [outward]]
  cases top
  · exact curveFigureOn_congr (by linarith) (hS' k) (differentiable_boxRing _ _ _ _) heq
      (fun _ _ => rfl) _ _
  · exact curveFigureOn_congr hε (hS' k) (differentiable_boxRing _ _ _ _) heq
      (fun _ _ => rfl) _ _

/-- A strand of a free face near the seam is a stretch of the ring through its boundary point. -/
theorem map_faceStrand_endSpan (hε : 0 < ε) {a : Fin l.length × Fin 4}
    (ha : partner l a = none) {p : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool} (hp : p ∈ A.pts)
    (hpt : G (laneMap c (faceCorners l[a.1.1] a.2) (axisPoint (faceLevel l ε a))) =
      (p.1.1, p.1.2, RibbonGraphB.level (decide (sense l[a.1.1] a.2 = 1))))
    (hring : ∀ s ∈ endSpan l ε a,
      DifferentiableAt ℝ K (laneMap c (faceCorners l[a.1.1] a.2) (axisPoint s)) ∧
        K (laneMap c (faceCorners l[a.1.1] a.2) (axisPoint s)) = boxRing R b μ p.1 s ∧
        ∃ k > (0 : ℝ), ∃ w : ℝ, fderiv ℝ K (laneMap c (faceCorners l[a.1.1] a.2) (axisPoint s))
            (fderiv ℝ (laneMap c (faceCorners l[a.1.1] a.2)) (axisPoint s) (1, 0, 0)) =
          k • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) + w • deriv (boxRing R b μ p.1) s) :
    (faceStrand c l obj a (endSpan l ε a)).map K =
      curveFigureOn (seamSpan ε (decide (sense l[a.1.1] a.2 = 1))) (boxRing R b μ p.1)
        (fun _ => (0, 0, 1)) (-outward p.2.2.2) p.2.2.1 := by
  obtain ⟨top', p'', hp'', hcol, hdir, -, hpt'', -⟩ := h.free_end a ha
  rw [ite_self] at hp''
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_level hp'' hp (hpt''.symm.trans hpt)
  have hspan : endSpan l ε a = seamSpan ε (decide (sense l[a.1.1] a.2 = 1)) := by
    simp [endSpan, seamSpan]
  have hσ : -outward (leaves l[a.1.1] a.2) * sense l[a.1.1] a.2 = -outward p''.2.2.2 := by
    rw [hdir]
    rcases sense_eq_or l[a.1.1] a.2 with e' | e' <;> rw [e'] <;>
      cases leaves l[a.1.1] a.2 <;> norm_num [outward]
  have hΛ : Differentiable ℝ (laneMap c (faceCorners l[a.1.1] a.2)) :=
    (contDiff_laneMap h.contDiff_path _).differentiable (by simp)
  have hax : Differentiable ℝ fun s : ℝ => ((0 : ℝ), (0 : ℝ), s) := by fun_prop
  obtain ⟨lo, hi, hlt, hI⟩ : ∃ lo hi : ℝ, lo < hi ∧ endSpan l ε a = Icc lo hi := by
    rw [hspan, seamSpan]
    split_ifs
    exacts [⟨0, ε, hε, rfl⟩, ⟨1 - ε, 1, by linarith, rfl⟩]
  rw [← hspan, ← hσ, ← hcol, hI, faceStrand, axisFigure,
    curveFigureOn_map (C := C) hΛ hax]
  exact map_curveFigureOn_eqOn hlt (hΛ.comp hax) (differentiable_boxRing _ _ _ _)
    (fun s hs => (hring s (hI ▸ hs)).1) (fun s hs => (hring s (hI ▸ hs)).2.1)
    (fun s hs => (hring s (hI ▸ hs)).2.2) _ _

/-- **The closed diagram is the straight picture and the slots.**  The slots run down the
screen. -/
theorem map_boxMap_figure [Finite κ] [RightRigidCategory C] (hA : A.IsCentred)
    (hB : IsBox R b μ τ) (hτ₀ : τ 0 = 1 - ε) (hτ₁ : τ 1 = ε) (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hKleg : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1,
      boxMap R b μ τ ∘ G =ᶠ[𝓝 (legCurve c l S δ ε a t)] K)
    (hKsquare : ∀ m : Fin l.length, ∀ q ∈ unitSquare,
      boxMap R b μ τ (shownSquare c l S G m q) =
        K (spider (c ((m + 1 / 2) / l.length)) l[m.1] (S m) l.length m
          (DualModel.square (q.1, if l[m.1].positive then q.2 else 1 - q.2))))
    (hend : ∀ a, partner l a = none → ∃ p ∈ A.pts,
      G (laneMap c (faceCorners l[a.1.1] a.2) (axisPoint (faceLevel l ε a))) =
        (p.1.1, p.1.2, RibbonGraphB.level (decide (sense l[a.1.1] a.2 = 1))) ∧
      ∀ s ∈ endSpan l ε a,
        DifferentiableAt ℝ K (laneMap c (faceCorners l[a.1.1] a.2) (axisPoint s)) ∧
        K (laneMap c (faceCorners l[a.1.1] a.2) (axisPoint s)) = boxRing R b μ p.1 s ∧
        ∃ k > (0 : ℝ), ∃ w : ℝ, fderiv ℝ K (laneMap c (faceCorners l[a.1.1] a.2) (axisPoint s))
            (fderiv ℝ (laneMap c (faceCorners l[a.1.1] a.2)) (axisPoint s) (1, 0, 0)) =
          k • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) + w • deriv (boxRing R b μ p.1) s)
    (hS' : ∀ k, Differentiable ℝ (S' k))
    (hmiddle : ∀ k, ∀ s ∈ Icc (0 : ℝ) 1,
      boxMap R b μ τ (slot k s) = S' k (1 - ε - (1 - ε - ε) * s))
    (hseam : ∀ k top, EqOn (S' k) (boxRing R b μ
      ((slot k (RibbonGraphB.level top)).1, (slot k (RibbonGraphB.level top)).2.1))
      (seamSpan ε top)) :
    (h.diagram.figure ⊔ A.cylinder.map (stretchHeight 1 3)).map (boxMap R b μ τ) =
      Figure.map K (((⨆ a : Fin l.length × Fin 4, curveFigureOn (Icc 0 1)
            (legCurve c l S δ ε a) (legNormal c l S δ ε e a) (outward (leaves l[a.1.1] a.2))
            (obj a.1 a.2)) ⊔
          ⨆ (a : Fin l.length × Fin 4) (_ : partner l a = none),
            faceStrand c l obj a (endSpan l ε a)) ⊔
          spiderSquares c l S coupon) ⊔
        ⨆ k, curveFigureOn (Icc 0 1) (S' k) (fun _ => (0, 0, 1)) 1 (slotCol k) := by
  have hpts : ∀ top : Bool, (if top then A else A).pts = A.pts := fun top => by rw [ite_self]
  -- the middle of a slot
  have hslot : ∀ k, (curveFigureOn (Icc 0 1) (slot k) (fun _ => (1, 0, 0)) (outward false)
      (slotCol k)).map (boxMap R b μ τ) =
      curveFigureOn (Icc ε (1 - ε)) (S' k) (fun _ => (0, 0, 1)) 1 (slotCol k) := fun k => by
    rw [map_curveFigureOn_eqOn (γ' := fun s => S' k (1 - ε - (1 - ε - ε) * s))
      (ν' := fun _ => ((0 : ℝ), (0 : ℝ), (1 : ℝ))) zero_lt_one
      ((h.slot_contDiff k).differentiable (by simp)) ((hS' k).comp (by fun_prop))
      (fun s _ => differentiable_boxMap hB _) (hmiddle k)
      fun s _ => ⟨μ, hB.scale_pos, 0, by rw [fderiv_boxMap_fst hB, zero_smul, add_zero]⟩]
    have := curveFigure_comp_affine_rev (show ε < 1 - ε by linarith) (S' k)
      (fun _ => ((0 : ℝ), (0 : ℝ), (1 : ℝ))) (-1) (slotCol k)
    rw [neg_neg] at this
    exact this
  have hsplit : ∀ k, curveFigureOn (Icc 0 1) (S' k) (fun _ => (0, 0, 1)) 1 (slotCol k) =
      (⨆ top : Bool, curveFigureOn (seamSpan ε top) (S' k) (fun _ => (0, 0, 1)) 1 (slotCol k)) ⊔
        curveFigureOn (Icc ε (1 - ε)) (S' k) (fun _ => (0, 0, 1)) 1 (slotCol k) := fun k => by
    rw [← Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 - ε by linarith)
        (show 1 - ε ≤ (1 : ℝ) by linarith),
      ← Icc_union_Icc_eq_Icc hε.le (show ε ≤ 1 - ε by linarith), curveFigureOn_union,
      curveFigureOn_union, iSup_bool_eq]
    simp only [seamSpan, Bool.false_eq_true, if_false, if_true]
    ac_rfl
  have hseams : (A.cylinder.map (stretchHeight 1 3)).map (boxMap R b μ τ) =
      (⨆ (a : Fin l.length × Fin 4) (_ : partner l a = none),
          (faceStrand c l obj a (endSpan l ε a)).map K) ⊔
        ⨆ (k : κ) (top : Bool), curveFigureOn (seamSpan ε top) (S' k) (fun _ => (0, 0, 1)) 1
          (slotCol k) := by
    rw [map_boxMap_cylinder hB hA hτ₀ hτ₁ hε]
    refine le_antisymm (iSup₂_le fun p hp => iSup_le fun top => ?_)
      (sup_le (iSup₂_le fun a ha => ?_) (iSup₂_le fun k top => ?_))
    · rcases h.covered top p (by rw [hpts]; exact hp) with ⟨a, ha, hpt⟩ | ⟨k, hk⟩
      · obtain ⟨p', hp', hpt', hring⟩ := hend a ha
        obtain ⟨rfl, rfl⟩ := eq_and_eq_of_level hp' hp (hpt'.symm.trans hpt)
        exact le_sup_of_le_left
          (le_iSup₂_of_le a ha (h.map_faceStrand_endSpan hε ha hp' hpt' hring).ge)
      · exact le_sup_of_le_right (le_iSup₂_of_le k top
          (h.curveFigureOn_seamSpan_slot hε hS' hseam k top hp hk).ge)
    · obtain ⟨p, hp, hpt, hring⟩ := hend a ha
      exact le_iSup₂_of_le p hp
        (le_iSup_of_le _ (h.map_faceStrand_endSpan hε ha hp hpt hring).le)
    · obtain ⟨p, hp, -, -, -, hv⟩ := h.slot_end k top
      rw [hpts] at hp
      exact le_iSup₂_of_le p hp (le_iSup_of_le top
        (h.curveFigureOn_seamSpan_slot hε hS' hseam k top hp hv.1).le)
  have hpic := h.map_boxMap_shown hB hKleg hKsquare
  simp only [Figure.map_sup, h.figure_diagram] at hpic ⊢
  rw [hpic, hseams]
  have hfree : ∀ a, Figure.map K (⨆ _ : partner l a = none, faceStrand c l obj a (endSpan l ε a)) =
      ⨆ _ : partner l a = none, Figure.map K (faceStrand c l obj a (endSpan l ε a)) := fun a => by
    by_cases ha : partner l a = none
    · rw [iSup_pos ha, iSup_pos ha]
    · rw [iSup_neg ha, iSup_neg ha]
      exact Prod.ext (image_empty _) (image_empty _)
  simp only [Figure.map_iSup, hfree, hslot, hsplit, iSup_sup_eq]
  ac_rfl

end Cell.IsShownBy

end DefectTQFT.SurgeryHQFT.OpenBook
