/-
The system with a layer at a vertex.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.CollarSystem.VertexLayer

/-!
# The system with a layer

Equal points of an old system moved under the roof and of the tetrahedra of a layer are joined by
the gluing: a point on the roof leads to the old top, and points above it stay on corners.

## Main definitions

* `FieldTheoryResults.Orbifold.SurfacePattern.vertexLayer`: the system with a layer at a point.
* `FieldTheoryResults.Orbifold.SurfacePattern.layerTopFace`: its faces at the top.

## Main results

* `FieldTheoryResults.Orbifold.SurfacePattern.isTop_vertexLayer`: the pattern is again the top.
* `FieldTheoryResults.Orbifold.SurfacePattern.mate_vertexLayer_oldFace`: the layer lies on the old top.
-/

open Set Function DefectTQFT
open scoped Manifold
open Relation (EqvGen)

noncomputable section

namespace FieldTheoryResults.Orbifold

namespace SurfacePattern

variable {S : BordismB.ClosedOrientedManifold 2} (P : SurfacePattern S) {x : S.carrier}
  {T : TetraSystem (BordismB.cylinder S).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier)}
  {face : Fin P.card → Fin T.card × Fin 4} {after : Bool}

/-- Equal points of a pattern are one. -/
theorem tri_eq_of_eqvGen {z z' : Fin P.card × stdSimplex ℝ (Fin 3)} (h : EqvGen P.Step z z') :
    P.tri z.1 z.2 = P.tri z'.1 z'.2 := by
  induction h with
  | rel a b hab => exact P.tri_eq_of_step hab
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The gluing around a layer on numbered tetrahedra. -/
theorem layerMate_index (a : (Fin T.card ⊕ P.CornersAt x) × Fin 4) :
    P.layerMate x face after (P.layerIndex x a.1, a.2) =
      (P.layerMateSum x face after a).map fun b => (P.layerIndex x b.1, b.2) := by
  simp [layerMate]

/-- A glued pair around a layer is a step. -/
theorem layerStep {a b : (Fin T.card ⊕ P.CornersAt x) × Fin 4}
    (h : P.layerMateSum x face after a = some b) (q : stdSimplex ℝ (Fin 3)) :
    FaceStep (P.layerMate x face after) (P.layerIndex x a.1, stdSimplex.map a.2.succAbove q)
      (P.layerIndex x b.1, stdSimplex.map b.2.succAbove q) :=
  ⟨a.2, b.2, q, by rw [P.layerMate_index, h]; rfl, rfl, rfl⟩

/-- Old points that are joined stay joined. -/
theorem eqvGen_old {z z' : Fin T.card × stdSimplex ℝ (Fin 4)} (h : EqvGen T.Glue z z') :
    EqvGen (FaceStep (P.layerMate x face after)) (P.layerIndex x (.inl z.1), z.2)
      (P.layerIndex x (.inl z'.1), z'.2) := by
  induction h with
  | rel a b hab =>
    obtain ⟨j, j', q, hm, ha, hb⟩ := hab
    rw [ha, hb]
    exact EqvGen.rel _ _ (P.layerStep (P.layerMateSum_inl hm) q)
  | refl a => exact EqvGen.refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans _ _ _ ih₂

/-- The weight at the point over a point of the tetrahedron under a corner. -/
theorem weight_layer (c : P.CornersAt x) (y : stdSimplex ℝ (Fin 4)) :
    P.cornerWeight x (P.tri c.1.1 (stdSimplex.map c.1.2.predAbove y)) =
      y (oldPosition after c.1.2) + y (freshPosition after c.1.2) := by
  rw [P.cornerWeight_of_corner c.2, collapse_apply_corner after]

variable (hT : P.IsTop T face)
include hT

omit hT in
/-- Only the face opposite the old vertex of a tetrahedron under a corner meets the old system. -/
theorem old_eq_zero_of_shrink_eq (c : P.CornersAt x) (y : stdSimplex ℝ (Fin 4))
    {p : (BordismB.cylinder S).carrier} (h : P.layerPoint after c.1 y = P.shrink x p) :
    y (oldPosition after c.1.2) = 0 := by
  obtain ⟨h₁, h₂⟩ := P.cylinderDiffeomorph_layerPoint after c.1 y
  obtain ⟨g₁, g₂⟩ := P.cylinderDiffeomorph_shrink x p
  rw [← h, h₁] at g₁
  rw [← h, h₂] at g₂
  have hs := (BordismB.cylinderDiffeomorph S p).1.2.2
  have hr := P.roof_mem x (BordismB.cylinderDiffeomorph S p).2
  rw [← g₂] at g₁ hr
  simp only [roof, P.weight_layer c y (after := after)] at g₁ hr
  refine le_antisymm ?_ (stdSimplex.zero_le y _)
  nlinarith [mul_le_mul_of_nonneg_right hs (show (0 : ℝ) ≤ 1 - (y (oldPosition after c.1.2) +
    y (freshPosition after c.1.2)) / 2 by linarith [hr.1])]

/-- A point on the roof is joined to the old top. -/
theorem exists_old_of_old_eq_zero (c : P.CornersAt x) {y : stdSimplex ℝ (Fin 4)}
    (hy : y (oldPosition after c.1.2) = 0) :
    ∃ z : stdSimplex ℝ (Fin 4), EqvGen (FaceStep (P.layerMate x face after))
        (P.layerIndex x (.inr c), y) (P.layerIndex x (.inl (face c.1.1).1), z) ∧
      P.layerPoint after c.1 y = P.shrink x (T.cell (face c.1.1).1 z) := by
  obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq _ y hy
  refine ⟨_, EqvGen.rel _ _ (P.layerStep (P.layerMateSum_old c) q), ?_⟩
  simpa [layerCell] using P.layerCellSum_face hT (P.layerMateSum_old (after := after) c) q

/-- A point under a corner equal to an old point is joined to it. -/
theorem eqvGen_corner_old (c : P.CornersAt x) {y : stdSimplex ℝ (Fin 4)} {t : Fin T.card}
    {y' : stdSimplex ℝ (Fin 4)} (h : P.layerPoint after c.1 y = P.shrink x (T.cell t y')) :
    EqvGen (FaceStep (P.layerMate x face after)) (P.layerIndex x (.inr c), y)
      (P.layerIndex x (.inl t), y') := by
  obtain ⟨z, hz, hz'⟩ := P.exists_old_of_old_eq_zero hT c (P.old_eq_zero_of_shrink_eq c y h)
  exact hz.trans _ _ _ (P.eqvGen_old (hT.isGlued ((face c.1.1).1, z) (t, y')
    (P.shrink_injective x (hz'.symm.trans h))))

omit hT in
/-- Points above the roof over one point of the surface are joined. -/
theorem eqvGen_corners {z z' : Fin P.card × stdSimplex ℝ (Fin 3)} (hz : EqvGen P.Step z z') :
    ∀ (c : P.CornersAt x) y (c' : P.CornersAt x) y', c.1.1 = z.1 → c'.1.1 = z'.1 →
      stdSimplex.map c.1.2.predAbove y = z.2 → stdSimplex.map c'.1.2.predAbove y' = z'.2 →
      y (freshPosition after c.1.2) = y' (freshPosition after c'.1.2) →
      0 < y (oldPosition after c.1.2) →
      EqvGen (FaceStep (P.layerMate x face after)) (P.layerIndex x (.inr c), y)
        (P.layerIndex x (.inr c'), y') := by
  induction hz with
  | rel a b hab =>
    intro c y c' y' hc hc' hy hy' hf ho
    obtain ⟨p, q₀, hq₀, rfl⟩ := hab
    have hap : stdSimplex.map c.1.2.predAbove y p = 0 := by
      rw [hy, hq₀]
      exact coord_face_self p q₀
    have hp : p ≠ c.1.2 := by
      rintro rfl
      rw [collapse_apply_corner after] at hap
      linarith [stdSimplex.zero_le y (freshPosition after c.1.2)]
    obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq (liftPosition c.1.2 p) y
      ((collapse_apply_other _ p hp y).symm.trans hap)
    refine EqvGen.trans _ (P.layerIndex x (.inr (P.cornerAcross x c p hp)), _) _
      (EqvGen.rel _ _ (P.layerStep (P.layerMateSum_lift c hp) q)) ?_
    obtain ⟨hbase, hfresh⟩ := P.collapse_across (after := after) c hp q
    have hac : P.cornerAcross x c p hp = c' := P.cornersAt_eq x (by
      rw [hc']
      show (P.mate (c.1.1, p)).1 = _
      rw [hc])
    subst hac
    rw [eq_of_collapse (after := after) (y' := y') (hbase.symm.trans ?_) (hfresh.symm.trans hf)]
    · exact EqvGen.refl _
    · rw [hy', hy, hq₀, stdSimplex.map_comp_apply, hc]
      exact congrArg (fun f => stdSimplex.map f q₀)
        (funext fun l => edgeTransfer_succAbove _ _ l)
  | refl a =>
    intro c y c' y' hc hc' hy hy' hf _
    obtain rfl := P.cornersAt_eq x (hc.trans hc'.symm)
    rw [eq_of_collapse (after := after) (hy.trans hy'.symm) hf]
    exact EqvGen.refl _
  | symm a b hab ih =>
    intro c y c' y' hc hc' hy hy' hf ho
    refine (ih c' y' c y hc' hc hy' hy hf.symm ?_).symm
    have e : y (oldPosition after c.1.2) + y (freshPosition after c.1.2) =
        y' (oldPosition after c'.1.2) + y' (freshPosition after c'.1.2) := by
      rw [← P.weight_layer c y, ← P.weight_layer c' y', hy, hy', hc, hc',
        P.tri_eq_of_eqvGen hab]
    linarith
  | trans a b d hab hbd ih₁ ih₂ =>
    intro c y c' y' hc hc' hy hy' hf ho
    have hw : P.cornerWeight x (P.tri b.1 b.2) =
        y (oldPosition after c.1.2) + y (freshPosition after c.1.2) := by
      rw [← P.tri_eq_of_eqvGen hab, ← hc, ← hy, P.weight_layer c y]
    have h0 := stdSimplex.zero_le y (freshPosition after c.1.2)
    obtain ⟨k, hk⟩ := P.exists_corner_of_pos (i := b.1) (z := b.2)
      (by rw [hw]; linarith : P.cornerWeight x (P.tri b.1 b.2) ≠ 0)
    rw [P.cornerWeight_of_corner hk] at hw
    obtain ⟨v, hv, hv'⟩ := exists_collapse after k b.2 h0 (by linarith)
    have hvo : 0 < v (oldPosition after k) := by
      have e := collapse_apply_corner after k v
      rw [hv, hw, hv'] at e
      linarith
    exact (ih₁ c y ⟨(b.1, k), hk⟩ v hc rfl hy hv hv'.symm ho).trans _ _ _
      (ih₂ ⟨(b.1, k), hk⟩ v c' y' rfl hc' hv hy' (hv'.trans hf) hvo)

/-- **Equal points around a layer are joined.** -/
theorem eqvGen_layer (a a' : Fin (T.card + Fintype.card (P.CornersAt x)) × stdSimplex ℝ (Fin 4))
    (h : P.layerCell x after a.1 a.2 = P.layerCell x after a'.1 a'.2) :
    EqvGen (FaceStep (P.layerMate x face after)) a a' := by
  obtain ⟨t, y⟩ := a
  obtain ⟨t', y'⟩ := a'
  obtain ⟨b, rfl⟩ := (P.layerIndex x).surjective t
  obtain ⟨b', rfl⟩ := (P.layerIndex x).surjective t'
  simp only [layerCell, Equiv.symm_apply_apply] at h
  rcases b with b | c <;> rcases b' with b' | c' <;>
    simp only [Sum.elim_inl, Sum.elim_inr, ContinuousMap.comp_apply] at h
  · exact P.eqvGen_old (hT.isGlued (b, y) (b', y') (P.shrink_injective x h))
  · exact (P.eqvGen_corner_old hT c' h.symm).symm
  · exact P.eqvGen_corner_old hT c h
  · rcases (stdSimplex.zero_le y (oldPosition after c.1.2)).eq_or_lt with ho | ho
    · obtain ⟨z, hz, hz'⟩ := P.exists_old_of_old_eq_zero hT c ho.symm
      exact hz.trans _ _ _ (P.eqvGen_corner_old hT c' (h.symm.trans hz')).symm
    · obtain ⟨h₁, h₂⟩ := P.cylinderDiffeomorph_layerPoint after c.1 y
      obtain ⟨h₁', h₂'⟩ := P.cylinderDiffeomorph_layerPoint after c'.1 y'
      rw [h] at h₁ h₂
      exact P.eqvGen_corners (P.eqvGen_step (x := (c.1.1, _)) (x' := (c'.1.1, _))
        (h₂.symm.trans h₂')) c y c' y' rfl rfl rfl rfl (by linarith [h₁.symm.trans h₁']) ho

omit hT in
/-- The tetrahedra around a layer cover the cylinder. -/
theorem layerCell_surjective (p : (BordismB.cylinder S).carrier) :
    ∃ t y, P.layerCell (T := T) x after t y = p := by
  obtain ⟨⟨s, w⟩, rfl⟩ := bijective_cylinderLevel.surjective p
  have hr := P.roof_mem x w
  rcases le_or_gt (s : ℝ) (P.roof x w) with hs | hs
  · obtain ⟨t, y, hy⟩ := T.cell_surjective
      (cylinderLevel S (⟨s / P.roof x w, div_nonneg s.2.1 (by linarith [hr.1]),
        (div_le_one (by linarith [hr.1])).2 hs⟩, w))
    refine ⟨P.layerIndex x (.inl t), y, ?_⟩
    simp only [layerCell, Equiv.symm_apply_apply, Sum.elim_inl, ContinuousMap.comp_apply, hy]
    obtain ⟨g₁, g₂⟩ := P.cylinderDiffeomorph_shrink x (cylinderLevel S (⟨s / P.roof x w,
      div_nonneg s.2.1 (by linarith [hr.1]), (div_le_one (by linarith [hr.1])).2 hs⟩, w))
    rw [cylinderDiffeomorph_level] at g₁ g₂
    refine (BordismB.cylinderDiffeomorph S).injective ?_
    refine Eq.trans (b := (s, w)) ?_ (cylinderDiffeomorph_level _).symm
    exact Prod.ext (Subtype.ext (g₁.trans (div_mul_cancel₀ _ (by linarith [hr.1])))) g₂
  · obtain ⟨i, z, rfl⟩ := P.surjective w
    obtain ⟨k, hk⟩ := P.exists_corner_of_pos (x := x) (i := i) (z := z) (fun h => by
      rw [roof, h] at hs; linarith [s.2.2])
    rw [roof, P.cornerWeight_of_corner hk] at hs
    obtain ⟨y, hy, hy'⟩ := exists_collapse after k z (b := 2 * (1 - s)) (by linarith [s.2.2])
      (by linarith)
    refine ⟨P.layerIndex x (.inr ⟨(i, k), hk⟩), y, ?_⟩
    simp only [layerCell, Equiv.symm_apply_apply, Sum.elim_inr, layerPoint,
      ContinuousMap.comp_apply, ContinuousMap.coe_mk]
    refine congrArg (cylinderLevel S) (Prod.ext (Subtype.ext ?_) (congrArg (P.tri i) hy))
    show 1 - y (freshPosition after k) / 2 = (s : ℝ)
    rw [hy']
    ring

/-- A point of an old top face with no coordinate zero on it. -/
theorem oldTop_apply {i : Fin P.card} {y : stdSimplex ℝ (Fin 4)}
    (hy : (Finset.univ.filter fun l => y l = 0).card ≤ 1) (h0 : y (face i).2 = 0) :
    ∃ q, y = stdSimplex.map (face i).2.succAbove q ∧ (∀ l, q l ≠ 0) ∧
      T.cell (face i).1 y = cylinderLevel S (⟨1, right_mem_Icc.2 zero_le_one⟩, P.tri i q) := by
  obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq _ y h0
  refine ⟨q, rfl, fun l hl => ?_, hT.cell_apply i q⟩
  exact Fin.succAbove_ne (face i).2 l (Finset.card_le_one.1 hy _
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, (coord_face _ _ _).trans hl⟩) _
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, coord_face_self _ _⟩))

/-- Exactly the faces on the ends lie on the boundary. -/
theorem layerCell_mem_boundary (t : Fin (T.card + Fintype.card (P.CornersAt x)))
    (y : stdSimplex ℝ (Fin 4)) (hy : (Finset.univ.filter fun i => y i = 0).card ≤ 1) :
    P.layerCell x after t y ∈ (𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier ↔
      ∃ l, y l = 0 ∧ P.layerMate x face after (t, l) = none := by
  obtain ⟨b, rfl⟩ := (P.layerIndex x).surjective t
  have hnone : ∀ l, P.layerMate x face after (P.layerIndex x b, l) = none ↔
      P.layerMateSum x face after (b, l) = none := fun l => by
    rw [show ((P.layerIndex x b, l) : _ × Fin 4) = (P.layerIndex x (b, l).1, (b, l).2) from rfl,
      P.layerMate_index, Option.map_eq_none_iff]
  simp only [hnone, layerCell, Equiv.symm_apply_apply]
  rcases b with b | c <;> simp only [Sum.elim_inl, Sum.elim_inr, ContinuousMap.comp_apply]
  · obtain ⟨⟨s, w⟩, hsw⟩ := bijective_cylinderLevel.surjective (T.cell b y)
    obtain ⟨g₁, -⟩ := P.cylinderDiffeomorph_shrink x (T.cell b y)
    obtain ⟨⟨u, v⟩, huv⟩ := bijective_cylinderLevel.surjective (P.shrink x (T.cell b y))
    rw [← huv, cylinderDiffeomorph_level, ← hsw, cylinderDiffeomorph_level] at g₁
    rw [← huv, cylinderLevel_mem_boundary_iff, g₁]
    have hb := T.mem_boundary b y hy
    rw [← hsw, cylinderLevel_mem_boundary_iff] at hb
    have hr := P.roof_mem x w
    constructor
    · intro h
      have hs : (s : ℝ) = 0 ∨ (s : ℝ) = 1 ∧ P.roof x w = 1 := by
        rcases h with h | h
        · exact Or.inl ((mul_eq_zero.1 h).resolve_right (by linarith [hr.1]))
        · exact Or.inr ⟨by nlinarith [s.2.2, s.2.1, hr.1, hr.2],
            by nlinarith [s.2.2, s.2.1, hr.1, hr.2]⟩
      obtain ⟨l, hl, hm⟩ := hb.1 (hs.imp_right And.left)
      refine ⟨l, hl, ?_⟩
      by_contra hne
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hne
      rcases P.layerMateSum_cases hd with ⟨t', l', d', hd', e, -⟩ | ⟨c, e, -⟩ | ⟨c, -, e⟩ |
        ⟨c, p, hp, e, -⟩
      · simp only [Prod.mk.injEq, Sum.inl.injEq] at e
        rw [e.1, e.2, hd'] at hm
        exact Option.some_ne_none _ hm
      · simp only [Prod.mk.injEq, Sum.inl.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        obtain ⟨q, -, hq, hcell⟩ := P.oldTop_apply hT hy hl
        have e := bijective_cylinderLevel.injective (hsw.trans hcell)
        rw [Prod.mk.injEq] at e
        rcases hs with h0 | ⟨-, h1⟩
        · rw [congrArg Subtype.val e.1] at h0
          exact one_ne_zero h0
        · rw [e.2, roof, P.cornerWeight_of_corner c.2] at h1
          exact hq c.1.2 (by linarith)
      · simp at e
      · simp at e
    · rintro ⟨l, hl, hm⟩
      rcases P.layerMateSum_eq_none hm with ⟨b', e, hn, hnc⟩ | ⟨c, e⟩
      · cases e
        rcases hT.eq_face_or _ hn with ⟨i, hi⟩ | h0
        · obtain ⟨q, -, -, hcell⟩ := P.oldTop_apply hT (i := i) hy (by rw [hi]; exact hl)
          simp only [hi] at hcell
          have e := bijective_cylinderLevel.injective (hsw.trans hcell)
          rw [Prod.mk.injEq] at e
          refine Or.inr ?_
          rw [congrArg Subtype.val e.1, one_mul, e.2, roof]
          by_contra hne
          obtain ⟨k, hk⟩ := P.exists_corner_of_pos (x := x) (i := i) (z := q) (fun h => hne (by
            rw [h]; ring))
          exact hnc ⟨(i, k), hk⟩ hi
        · obtain ⟨q, rfl⟩ := stdSimplex.exists_map_succAbove_eq l y hl
          have e := h0 q
          rw [← hsw, cylinderDiffeomorph_level] at e
          exact Or.inl (by rw [e, zero_mul])
      · simp at e
  · obtain ⟨⟨u, v⟩, huv⟩ := bijective_cylinderLevel.surjective (P.layerPoint after c.1 y)
    obtain ⟨h₁, -⟩ := P.cylinderDiffeomorph_layerPoint after c.1 y
    rw [← huv, cylinderDiffeomorph_level] at h₁
    rw [← huv, cylinderLevel_mem_boundary_iff, h₁]
    constructor
    · rintro (h | h)
      · linarith [stdSimplex.le_one y (freshPosition after c.1.2)]
      · exact ⟨_, by linarith, P.layerMateSum_fresh c⟩
    · rintro ⟨l, hl, hm⟩
      rcases P.layerMateSum_eq_none hm with ⟨b, e, -, -⟩ | ⟨c', e⟩
      · simp at e
      · simp only [Prod.mk.injEq, Sum.inr.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        exact Or.inr (by rw [hl]; ring)

variable (x after) in
/-- **The system with a layer at a point.** -/
def vertexLayer : TetraSystem (BordismB.cylinder S).carrier
    ((𝓡∂ (2 + 1)).boundary (BordismB.cylinder S).carrier) :=
  systemOfGluing (P.layerCell x after) (P.layerSign x after) (P.layerMate x face after)
    (fun a b h => by
      obtain ⟨t, l⟩ := a
      obtain ⟨u, rfl⟩ := (P.layerIndex x).surjective t
      rw [show ((P.layerIndex x u, l) : _ × Fin 4) = (P.layerIndex x (u, l).1, (u, l).2) from rfl,
        P.layerMate_index] at h
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [P.layerMate_index, P.layerMateSum_symm hT hd]
      rfl)
    (fun a h => by
      obtain ⟨t, l⟩ := a
      obtain ⟨u, rfl⟩ := (P.layerIndex x).surjective t
      rw [show ((P.layerIndex x u, l) : _ × Fin 4) = (P.layerIndex x (u, l).1, (u, l).2) from rfl,
        P.layerMate_index] at h
      obtain ⟨d, hd, e⟩ := Option.map_eq_some_iff.1 h
      simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at e
      exact P.layerMateSum_ne (u, l) (hd.trans (congrArg some (Prod.ext e.1 e.2))))
    (fun a b h q => by
      obtain ⟨t, l⟩ := a
      obtain ⟨u, rfl⟩ := (P.layerIndex x).surjective t
      rw [show ((P.layerIndex x u, l) : _ × Fin 4) = (P.layerIndex x (u, l).1, (u, l).2) from rfl,
        P.layerMate_index] at h
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
      exact P.layerCellSum_face hT hd q)
    (fun a b h => by
      obtain ⟨t, l⟩ := a
      obtain ⟨u, rfl⟩ := (P.layerIndex x).surjective t
      rw [show ((P.layerIndex x u, l) : _ × Fin 4) = (P.layerIndex x (u, l).1, (u, l).2) from rfl,
        P.layerMate_index] at h
      obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 h
      exact P.layerSign_direction hT hd)
    (P.eqvGen_layer hT) P.layerCell_surjective (P.layerCell_mem_boundary hT)

variable (x after) in
open scoped Classical in
omit hT in
/-- The triangle at the top: that of the tetrahedron under the corner, or the old one. -/
def layerTopFace (face : Fin P.card → Fin T.card × Fin 4) (i : Fin P.card) :
    Fin (T.card + Fintype.card (P.CornersAt x)) × Fin 4 :=
  if h : ∃ c : P.CornersAt x, c.1.1 = i then
    (P.layerIndex x (.inr h.choose), freshPosition after h.choose.1.2)
  else (P.layerIndex x (.inl (face i).1), (face i).2)

omit hT in
/-- The top over a triangle at the point. -/
theorem layerTopFace_corner (c : P.CornersAt x) :
    P.layerTopFace x after face c.1.1 =
      (P.layerIndex x (.inr c), freshPosition after c.1.2) := by
  classical
  have h : ∃ c' : P.CornersAt x, c'.1.1 = c.1.1 := ⟨c, rfl⟩
  rw [layerTopFace, dif_pos h, P.cornersAt_eq x h.choose_spec]

omit hT in
/-- The top over another triangle. -/
theorem layerTopFace_other {i : Fin P.card} (h : ∀ c : P.CornersAt x, c.1.1 ≠ i) :
    P.layerTopFace x after face i = (P.layerIndex x (.inl (face i).1), (face i).2) := by
  classical
  rw [layerTopFace, dif_neg fun ⟨c, hc⟩ => h c hc]

/-- **The pattern is again the top.** -/
theorem isTop_vertexLayer :
    P.IsTop (P.vertexLayer x after hT) (P.layerTopFace x after face) where
  isGlued := P.eqvGen_layer hT
  injective i i' h := by
    by_cases hi : ∃ c : P.CornersAt x, c.1.1 = i <;>
      by_cases hi' : ∃ c : P.CornersAt x, c.1.1 = i'
    · obtain ⟨c, rfl⟩ := hi
      obtain ⟨c', rfl⟩ := hi'
      rw [P.layerTopFace_corner, P.layerTopFace_corner] at h
      rw [Sum.inr.inj ((P.layerIndex x).injective (congrArg Prod.fst h))]
    · obtain ⟨c, rfl⟩ := hi
      rw [P.layerTopFace_corner, P.layerTopFace_other fun c e => hi' ⟨c, e⟩] at h
      exact absurd ((P.layerIndex x).injective (congrArg Prod.fst h)) Sum.inr_ne_inl
    · obtain ⟨c', rfl⟩ := hi'
      rw [P.layerTopFace_corner, P.layerTopFace_other fun c e => hi ⟨c, e⟩] at h
      exact absurd ((P.layerIndex x).injective (congrArg Prod.fst h)) Sum.inl_ne_inr
    · rw [P.layerTopFace_other fun c e => hi ⟨c, e⟩,
        P.layerTopFace_other fun c e => hi' ⟨c, e⟩] at h
      exact hT.injective (Prod.ext (Sum.inl.inj ((P.layerIndex x).injective
        (congrArg Prod.fst h))) (congrArg (fun a => a.2) h))
  mate_eq_none i := by
    show P.layerMate x face after _ = none
    by_cases hi : ∃ c : P.CornersAt x, c.1.1 = i
    · obtain ⟨c, rfl⟩ := hi
      rw [P.layerTopFace_corner, P.layerMate_index (a := (_, _)), P.layerMateSum_fresh c]
      rfl
    · rw [P.layerTopFace_other fun c e => hi ⟨c, e⟩, P.layerMate_index (a := (_, _))]
      have hn : T.mate ((face i).1, (face i).2) = none := hT.mate_eq_none i
      simp only [layerMateSum, hn]
      rw [dif_neg fun ⟨c, hc⟩ => hi ⟨c, hT.injective hc⟩]
      rfl
  cell_apply i q := by
    show P.layerCell x after _ _ = _
    refine (BordismB.cylinderDiffeomorph S).injective ?_
    show BordismB.cylinderDiffeomorph S (P.layerCell x after _ _) =
      BordismB.cylinderDiffeomorph S (cylinderLevel S _)
    rw [cylinderDiffeomorph_level]
    by_cases hi : ∃ c : P.CornersAt x, c.1.1 = i
    · obtain ⟨c, rfl⟩ := hi
      simp only [P.layerTopFace_corner, layerCell, Equiv.symm_apply_apply, Sum.elim_inr]
      obtain ⟨h₁, h₂⟩ := P.cylinderDiffeomorph_layerPoint after c.1
        (stdSimplex.map (freshPosition after c.1.2).succAbove q)
      refine Prod.ext (Subtype.ext ?_) ?_
      · rw [h₁, coord_face_self]; ring
      · rw [h₂, stdSimplex.map_comp_apply, show c.1.2.predAbove ∘ _ = id from
          funext (position_spec after c.1.2).2.2.2.1, stdSimplex.map_id_apply]
    · simp only [P.layerTopFace_other fun c e => hi ⟨c, e⟩, layerCell, Equiv.symm_apply_apply,
        Sum.elim_inl, ContinuousMap.comp_apply, hT.cell_apply]
      obtain ⟨g₁, g₂⟩ := P.cylinderDiffeomorph_shrink x
        (cylinderLevel S (⟨1, right_mem_Icc.2 zero_le_one⟩, P.tri i q))
      rw [cylinderDiffeomorph_level] at g₁ g₂
      refine Prod.ext (Subtype.ext ?_) g₂
      rw [g₁, one_mul, roof]
      by_contra hne
      obtain ⟨k, hk⟩ := P.exists_corner_of_pos (x := x) (i := i) (z := q) (fun h => hne (by
        rw [h]; norm_num))
      exact hi ⟨⟨(i, k), hk⟩, rfl⟩
  outgoing_eq i := by
    show (P.layerSign x after _ == DualModel.isUpper _) = _
    by_cases hi : ∃ c : P.CornersAt x, c.1.1 = i
    · obtain ⟨c, rfl⟩ := hi
      simp only [P.layerTopFace_corner, layerSign, Equiv.symm_apply_apply, Sum.elim_inr,
        isUpper_eq]
      generalize P.positive c.1.1 = A
      cases A <;> simp
    · simp only [P.layerTopFace_other fun c e => hi ⟨c, e⟩, layerSign, Equiv.symm_apply_apply,
        Sum.elim_inl]
      exact hT.outgoing_eq i
  eq_face_or a ha := by
    obtain ⟨t, l⟩ := a
    obtain ⟨u, rfl⟩ := (P.layerIndex x).surjective t
    change P.layerMate x face after (P.layerIndex x (u, l).1, (u, l).2) = none at ha
    rw [P.layerMate_index, Option.map_eq_none_iff] at ha
    rcases P.layerMateSum_eq_none ha with ⟨b, hu, hb, hc⟩ | ⟨c, hc⟩
    · simp only at hu
      cases hu
      rcases hT.eq_face_or _ hb with ⟨i, hi⟩ | h0
      · refine Or.inl ⟨i, ?_⟩
        rw [P.layerTopFace_other fun c e => hc c (by rw [e]; exact hi), hi]
        rfl
      · refine Or.inr fun q => ?_
        show ((BordismB.cylinderDiffeomorph S (P.layerCell x after _ _)).1 : ℝ) = 0
        simp only [layerCell, Equiv.symm_apply_apply, Sum.elim_inl, ContinuousMap.comp_apply]
        rw [(P.cylinderDiffeomorph_shrink x _).1, h0 q, zero_mul]
    · simp only [Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      exact Or.inl ⟨c.1.1, P.layerTopFace_corner c⟩

/-- **The layer lies on the old top**: under a corner the old face is glued to the face opposite
the old vertex. -/
theorem mate_vertexLayer_oldFace (c : P.CornersAt x) :
    (P.vertexLayer x after hT).mate (P.layerIndex x (.inl (face c.1.1).1), (face c.1.1).2) =
      some (P.layerIndex x (.inr c), oldPosition after c.1.2) := by
  refine (P.layerMate_index (a := (Sum.inl (face c.1.1).1, (face c.1.1).2))).trans ?_
  rw [P.layerMateSum_face hT c]
  rfl

end SurfacePattern

end FieldTheoryResults.Orbifold
