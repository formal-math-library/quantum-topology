/-
Ribbon diagrams along the dual of the boundary of the 4-simplex.
-/
import Canon.DGGPR.DecoratedCobordism
import Canon.Lemmas.DefectTQFT.Orbifold.SphereDual.Drawn
import Canon.Lemmas.RibbonGraph.EraseRibbons
import Canon.RibbonGraph.Monoidal

/-!
# Ribbon diagrams along the dual of the boundary of the 4-simplex

The 3-sphere, triangulated by the boundary of the 4-simplex, has five tetrahedra and ten triangles.
This file draws a coupon in every tetrahedron and a ribbon along the lines dual to some of the
triangles.

## Main definitions

* `DefectTQFT.SphereDual.cell`, `DefectTQFT.SphereDual.ridge`: the tetrahedra and the triangles,
  numbered.
* `DefectTQFT.SphereDual.graph I`: the ribbon graph with the ribbons of the triangles in `I`.
* `DefectTQFT.SphereDual.diagram K`: its diagram, with the colouring `K`.
-/

open scoped Manifold ContDiff
open RibbonGraphB Set CategoryTheory MonoidalCategory FurtherTheory.DualSphere

noncomputable section

universe v u

namespace DefectTQFT.SphereDual

/-! ### The triangles and the tetrahedra -/

/-- The vertices opposite to the tetrahedra where the ribbon through a triangle starts (`false`) and
ends (`true`). -/
def ends (r : Fin 10) (e : Bool) : Fin 5 :=
  if e then (![2, 4, 3, 4, 0, 0, 1, 1, 2, 3] : Fin 10 → Fin 5) r
  else (![0, 0, 1, 2, 1, 3, 2, 4, 3, 4] : Fin 10 → Fin 5) r

/-- The ribbons at the top and at the bottom base of a coupon, from left to right. -/
def ports (c : Fin 5) (top : Bool) : List (Fin 10) :=
  if top then (![[0, 1], [2, 4], [6, 3], [8, 5], [7, 9]] : Fin 5 → List (Fin 10)) c
  else (![[5, 4], [6, 7], [8, 0], [2, 9], [3, 1]] : Fin 5 → List (Fin 10)) c

theorem ends_ne (r : Fin 10) (e : Bool) : ends r e ≠ ends r (!e) := by
  revert r e
  decide

theorem mem_ports_iff {r : Fin 10} {c : Fin 5} {top : Bool} :
    r ∈ ports c top ↔ ends r (!top) = c := by
  revert r c top
  decide

theorem upSign_ends (r : Fin 10) (e : Bool) :
    (-1 : ℝ) ^ (ends r e : ℕ) * upSign (ends r e) (ends r (!e)) = outward e := by
  have h := (by decide : ∀ r e, (-1 : ℤ) ^ (ends r e : ℕ) * upSign (ends r e) (ends r (!e)) =
    if e then 1 else -1) r e
  have h' : (-1 : ℝ) ^ (ends r e : ℕ) * upSign (ends r e) (ends r (!e)) = if e then 1 else -1 := by
    exact_mod_cast congrArg (Int.cast : ℤ → ℝ) h
  rw [h', outward]

/-- The tetrahedra of the boundary of the 4-simplex, by the vertices opposite to them. -/
def cell : Fin 5 ≃ SphereModel.bordism.toTriangulation.Simplex 3 :=
  TriangulationB.simplexBoundaryB.facetEquiv 3

/-- The triangles of the boundary of the 4-simplex, by the ribbons through them. -/
def ridge : Fin 10 ≃ SphereModel.bordism.toTriangulation.Simplex 2 :=
  Equiv.ofBijective (fun r => ⟨(Finset.univ.erase (ends r false)).erase (ends r true),
    (by decide : ∀ r, ((Finset.univ.erase (ends r false)).erase (ends r true)).Nonempty ∧
      (Finset.univ.erase (ends r false)).erase (ends r true) ≠ Finset.univ) r,
    (by decide : ∀ r, ((Finset.univ.erase (ends r false)).erase (ends r true)).card = 3) r⟩)
    ⟨fun r r' h => (by decide : ∀ r r', (Finset.univ.erase (ends r false)).erase (ends r true) =
      (Finset.univ.erase (ends r' false)).erase (ends r' true) → r = r') r r'
        (congrArg Subtype.val h),
    fun s => ((by decide : ∀ s : Finset (Fin 5), s.card = 3 →
      ∃ r, (Finset.univ.erase (ends r false)).erase (ends r true) = s) s.1 s.2.2).imp
        fun _ h => Subtype.ext h⟩

/-! ### The curves of the ribbons -/

/-- The curve of weights of the ribbon through a triangle. -/
def curve (r : Fin 10) (s : ℝ) : Fin 5 → ℝ :=
  ray (ends r false) (ends r true) (foot + (1 - 2 * foot) * s)

/-- The vector field that frames it. -/
def normal (r : Fin 10) (s : ℝ) : ℝ × ℝ × ℝ :=
  fderiv ℝ draw (curve r s) fun j => tilt (ends r false) (ends r true) j

theorem mem_Icc_foot {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    foot + (1 - 2 * foot) * s ∈ Icc foot (1 - foot) := by
  have hf : 0 < 1 - 2 * foot := by norm_num [foot]
  constructor <;> nlinarith [hs.1, hs.2]

theorem mem_Icc_place {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    foot + (1 - 2 * foot) * s ∈ Icc (0 : ℝ) 1 := by
  have hf : 0 < foot := by norm_num [foot]
  have h := mem_Icc_foot hs
  exact ⟨hf.le.trans h.1, h.2.trans (by linarith)⟩

/-- The halves of the ribbons, starting at their coupons. -/
theorem exists_half (r : Fin 10) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∃ (e : Bool) (v : ℝ), v ∈ Icc foot (1 / 2) ∧
      foot + (1 - 2 * foot) * s = (if e then 1 - v else v) ∧
      curve r s = ray (ends r e) (ends r (!e)) v := by
  have h := mem_Icc_foot hs
  rcases le_total (foot + (1 - 2 * foot) * s) (1 / 2) with h' | h'
  · exact ⟨false, _, ⟨h.1, h'⟩, rfl, rfl⟩
  · exact ⟨true, 1 - (foot + (1 - 2 * foot) * s), ⟨by linarith [h.2], by linarith⟩, by simp,
      (ray_one_sub _ _ _).symm⟩

theorem isDrawn_curve (r : Fin 10) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    IsDrawn (curve r s) ∧ draw (curve r s) ∈ openCube :=
  isDrawn_ray (ends_ne r false) (mem_Icc_place hs)

theorem contDiff_curve (r : Fin 10) : ContDiff ℝ ∞ (curve r) :=
  (contDiff_ray _ _).comp (contDiff_const.add (contDiff_const.mul contDiff_id))

theorem contDiff_normal (r : Fin 10) : ContDiff ℝ ∞ (normal r) :=
  ((contDiff_draw.fderiv_right (by simp)).comp (contDiff_curve r)).clm_apply contDiff_const

/-- The ribbons leave the bases of the coupons vertically. -/
theorem exists_deriv_curve_eq {r : Fin 10} {c : Fin 5} {top : Bool} {x : ℝ}
    (hc : ends r (!top) = c) (hx : x = 1 / 2 - rightSign c (ends r top) / 4) :
    draw (curve r (level !top)) = draw (square c (x, level top)) ∧
      (∃ b > 0, -outward (!top) • deriv (fun s => draw (curve r s)) (level !top) =
        (b * outward top) • fderiv ℝ (fun q => draw (square c q)) (x, level top) (0, 1)) ∧
      0 < det3 (fderiv ℝ (fun q => draw (square c q)) (x, level top) (1, 0))
        (fderiv ℝ (fun q => draw (square c q)) (x, level top) (0, 1)) (normal r (level !top)) := by
  subst hc
  have hne := ends_ne r (!top)
  have hu := upSign_ends r (!top)
  rw [Bool.not_not] at hne hu
  refine exists_deriv_ray_eq hne (γ := fun s => draw (curve r s)) (funext fun s => ?_) ?_ hx ?_
  · cases top
    · refine congrArg draw ((ray_one_sub _ _ _).symm.trans ?_)
      simp only [Bool.not_false, if_true]
      congr 1
      ring
    · rfl
  · cases top
    · simp only [Bool.not_false, level, if_true, normal, tilt_comm (ends r false)]
      rw [curve, ← ray_one_sub (ends r true)]
      congr 3
      ring
    · simp [normal, curve, level]
  · rw [hu]
    cases top <;> simp [outward]

/-- The ribbons are attached to the bases of the coupons. -/
theorem isLegAt_curve {r : Fin 10} {c : Fin 5} {top : Bool} {x : ℝ} (hc : ends r (!top) = c)
    (hx : x = 1 / 2 - rightSign c (ends r top) / 4) :
    IsLegAt (fun s => draw (curve r s)) (normal r) (fun q => draw (square c q)) (!top) top x := by
  obtain ⟨h1, ⟨b, hb, h2⟩, h3⟩ := exists_deriv_curve_eq hc hx
  exact ⟨h1, ⟨0, b, hb, by rw [h2, zero_smul, zero_add]⟩, h3⟩

/-- The ribbons start upwards. -/
theorem deriv_curve_pos (r : Fin 10) : 0 < (deriv (fun s => draw (curve r s)) 0).2.2 := by
  obtain ⟨-, ⟨b, hb, h⟩, -⟩ := exists_deriv_curve_eq (r := r) (top := true) rfl rfl
  have hx : (1 / 2 - rightSign (ends r !true) (ends r true) / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := by
    have h1 := (by decide : ∀ m o, |rightSign m o| ≤ 1) (ends r !true) (ends r true)
    have h2 : |(rightSign (ends r !true) (ends r true) : ℝ)| ≤ 1 := by exact_mod_cast h1
    rw [abs_le] at h2
    constructor <;> linarith
  have h2 := square_upward (ends r !true) (q := (_, level true)) ⟨hx, level_mem_Icc true⟩
  simp only [outward, level, Bool.not_true, Bool.false_eq_true, if_false, if_true, neg_neg,
    one_smul, mul_one] at h h2
  rw [h]
  exact mul_pos hb h2

/-! ### The graph -/

/-- A ribbon in the numbering of those in `I`, with one of its ends. -/
def leg (I : Finset (Fin 10)) (e : Bool) (r : Fin 10) : Option (Fin I.card × Bool) :=
  if h : r ∈ I then some ((I.orderIsoOfFin rfl).symm ⟨r, h⟩, e) else none

variable {I : Finset (Fin 10)}

theorem leg_eq_some {e : Bool} {r : Fin 10} {b : Fin I.card × Bool} :
    leg I e r = some b ↔ I.orderEmbOfFin rfl b.1 = r ∧ b.2 = e := by
  obtain ⟨i, e'⟩ := b
  unfold leg
  split_ifs with h
  · rw [Option.some.injEq, Prod.mk.injEq, eq_comm (a := e), OrderIso.symm_apply_eq, eq_comm,
      Subtype.ext_iff]
    rfl
  · simp only [false_iff, not_and]
    rintro rfl
    exact absurd (I.orderEmbOfFin_mem rfl i) h

variable (I) in
/-- The ribbon graph with a coupon for every tetrahedron and a ribbon for every triangle in `I`. -/
abbrev graph : RibbonGraphB where
  ribbons := I.card
  coupons := 5
  dir _ := true
  annular _ := false
  legs c top := (ports c top).filterMap (leg I !top)
  legs_nodup c top := ((by decide : ∀ c top, (ports c top).Nodup) c top).filterMap
    fun r r' b h h' => (leg_eq_some.1 h).1.symm.trans (leg_eq_some.1 h').1
  legs_disjoint c top c' top' h b hb hb' := by
    simp only [List.mem_filterMap, leg_eq_some] at hb hb'
    obtain ⟨r, hr, rfl, h1⟩ := hb
    obtain ⟨r', hr', rfl, h2⟩ := hb'
    obtain rfl : top = top' := by simpa using h1.symm.trans h2
    exact h (by rw [← mem_ports_iff.1 hr, ← mem_ports_iff.1 hr'])
  annular_not_leg _ _ _ _ h := absurd h (by decide)

theorem mem_legs_iff {c : Fin 5} {top : Bool} {b : Fin I.card × Bool} :
    b ∈ (graph I).legs c top ↔ ends (I.orderEmbOfFin rfl b.1) (!top) = c ∧ b.2 = !top := by
  change b ∈ (ports c top).filterMap (leg I !top) ↔ _
  simp only [List.mem_filterMap, leg_eq_some]
  constructor
  · rintro ⟨r, hr, rfl, h⟩
    exact ⟨mem_ports_iff.1 hr, h⟩
  · exact fun h => ⟨_, mem_ports_iff.2 h.1, rfl, h.2⟩

/-- The ribbons at a coupon are those in `I` among its ports. -/
theorem map_legs (c : Fin 5) (top : Bool) :
    ((graph I).legs c top).map (fun b => (I.orderEmbOfFin rfl b.1, b.2)) =
      ((ports c top).filter (· ∈ I)).map fun r => (r, !top) := by
  change ((ports c top).filterMap (leg I !top)).map _ = _
  induction ports c top with
  | nil => rfl
  | cons r l ih =>
    by_cases h : r ∈ I
    · obtain ⟨b, hb⟩ : ∃ b, leg I (!top) r = some b := ⟨_, dif_pos h⟩
      rw [List.filterMap_cons_some hb, List.map_cons, ih,
        List.filter_cons_of_pos (by simpa using h), List.map_cons, (leg_eq_some.1 hb).1,
        (leg_eq_some.1 hb).2]
    · rw [List.filterMap_cons_none (dif_neg h), ih, List.filter_cons_of_neg (by simpa using h)]

/-- No end of a ribbon is free. -/
theorem not_isFree (b : Fin I.card × Bool) : ¬ (graph I).IsFree b := fun h =>
  h.2 (ends (I.orderEmbOfFin rfl b.1) b.2) (!b.2) (mem_legs_iff.2 ⟨by rw [Bool.not_not],
    (Bool.not_not _).symm⟩)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **The ribbon diagram along the dual of the boundary of the 4-simplex**, with the ribbons of the
triangles in `I` and the colouring `K`. -/
def diagram (K : (graph I).Colouring C) : Diagram (Boundary.empty : Boundary C) Boundary.empty where
  graph := graph I
  colouring := K
  strand i s := draw (curve (I.orderEmbOfFin rfl i) s)
  framing i := normal (I.orderEmbOfFin rfl i)
  plaque c q := draw (square c q)
  boundary_covered top a ha := by cases top <;> exact ha.elim
  plaque_upward c q hq := square_upward c hq
  strand_contDiff i := contDiff_draw.comp (contDiff_curve _)
  framing_contDiff i := contDiff_normal _
  plaque_contDiff c := contDiff_draw.comp (contDiff_square c)
  framing_independent i s hs := by
    set r := I.orderEmbOfFin rfl i
    refine LinearIndependent.pair_iff.2 fun a b h => ?_
    have hd : deriv (fun s => draw (curve r s)) s = (1 - 2 * foot) • fderiv ℝ draw (curve r s)
        (deriv (ray (ends r false) (ends r true)) (foot + (1 - 2 * foot) * s)) := by
      have h1 := ((contDiff_ray (ends r false) (ends r true)).differentiable (by simp)
        (foot + (1 - 2 * foot) * s)).hasDerivAt.scomp s
          (((hasDerivAt_id s).const_mul (1 - 2 * foot)).const_add foot)
      have h2 :=
        (contDiff_draw.differentiable (by simp) (curve r s)).hasFDerivAt.comp_hasDerivAt s h1
      rw [← map_smul]
      refine h2.deriv.trans ?_
      simp
    rw [hd, smul_smul, normal, ← map_smul, ← map_smul, ← map_add] at h
    obtain ⟨h1, h2⟩ := eq_zero_of_fderiv_draw_ray (ends_ne r false) (mem_Icc_place hs) h
    exact ⟨(mul_eq_zero.1 h1).resolve_right (by norm_num [foot]), h2⟩
  plaque_immersion c q hq := injective_fderiv_draw_square c hq
  annular_periodic i hi := absurd hi Bool.false_ne_true
  strand_injective i i' s s' hs hs' h := by
    have hp : 1 - 2 * foot ≠ 0 := by norm_num [foot]
    have key : ∀ {s s' : ℝ}, foot + (1 - 2 * foot) * s = foot + (1 - 2 * foot) * s' → s = s' :=
      fun h => mul_left_cancel₀ hp (add_left_cancel h)
    suffices h' : I.orderEmbOfFin rfl i = I.orderEmbOfFin rfl i' ∧ s = s' from
      ⟨(I.orderEmbOfFin rfl).injective h'.1, Or.inl h'.2⟩
    generalize I.orderEmbOfFin rfl i = r at h ⊢
    generalize I.orderEmbOfFin rfl i' = r' at h ⊢
    obtain ⟨e, v, hv, hsv, hl⟩ := exists_half r hs
    obtain ⟨e', v', hv', hsv', hl'⟩ := exists_half r' hs'
    rw [hl, hl'] at h
    rcases eq_of_draw_ray_eq (ends_ne r e) (ends_ne r' e') hv hv' h with
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
    · obtain ⟨rfl, rfl⟩ := (by decide : ∀ r r' e e', ends r e = ends r' e' →
        ends r (!e) = ends r' (!e') → r = r' ∧ e = e') r r' e e' h1 h2
      exact ⟨rfl, key (by rw [hsv, hsv', h3])⟩
    · obtain ⟨rfl, rfl⟩ := (by decide : ∀ r r' e e', ends r e = ends r' (!e') →
        ends r (!e) = ends r' e' → r = r' ∧ e = !e') r r' e e' h3 h4
      refine ⟨rfl, key ?_⟩
      rw [hsv, hsv', h1, h2]
      cases e' <;> norm_num
  plaque_injective c c' q q' hq hq' h := eq_of_draw_square_eq hq hq' h
  strand_plaque i c s q hs hq h := by
    have hp : 1 - 2 * foot ≠ 0 := by norm_num [foot]
    obtain ⟨e, v, hv, hsv, hl⟩ := exists_half (I.orderEmbOfFin rfl i) hs
    rw [hl] at h
    obtain ⟨rfl, rfl, h2⟩ := eq_of_draw_ray_eq_square (ends_ne _ e) hv hq h
    refine ⟨e, !e, mem_legs_iff.2 ⟨by rw [Bool.not_not], (Bool.not_not _).symm⟩, ?_, ?_⟩
    · refine mul_left_cancel₀ hp (add_left_cancel (a := foot) (hsv.trans ?_))
      cases e <;> simp [level]
      ring
    · rw [h2, upSign_ends]
      cases e <;> norm_num [level, outward]
  legs_attached c top := by
    obtain ⟨r, r', hr, h1, h2, h3, h4⟩ := (by decide : ∀ c top, ∃ r r', ports c top = [r, r'] ∧
      ends r (!top) = c ∧ ends r' (!top) = c ∧ rightSign c (ends r top) = 1 ∧
        rightSign c (ends r' top) = -1) c top
    have h5 : List.Forall₂ (fun (b : Fin 10 × Bool) x => IsLegAt (fun s => draw (curve b.1 s))
        (normal b.1) (fun q => draw (square c q)) b.2 top x)
        ((ports c top).map fun r => (r, !top)) [1 / 4, 3 / 4] := by
      rw [hr]
      exact .cons (isLegAt_curve h1 (by rw [h3]; norm_num))
        (.cons (isLegAt_curve h2 (by rw [h4]; norm_num)) .nil)
    obtain ⟨xs, hsub, h6⟩ := exists_sublist_forall₂
      (((List.filter_sublist (p := (· ∈ I)) (l := ports c top))).map fun r => (r, !top)) h5
    have h7 : [1 / 4, (3 / 4 : ℝ)].SortedLT := by
      rw [List.sortedLT_iff_pairwise]
      norm_num
    refine ⟨xs, (List.sortedLT_iff_pairwise.1 h7 |>.sublist hsub).sortedLT, fun x hx => ?_, ?_⟩
    · have := hsub.subset hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl <;> norm_num
    · rw [← map_legs] at h6
      exact List.forall₂_map_left_iff.1 h6
  strand_mem_openCube i s hs _ := (isDrawn_curve _ hs).2
  plaque_mem_openCube c q hq := (isDrawn_square c hq).2
  free_end b hb := (not_isFree b hb).elim

end DefectTQFT.SphereDual
