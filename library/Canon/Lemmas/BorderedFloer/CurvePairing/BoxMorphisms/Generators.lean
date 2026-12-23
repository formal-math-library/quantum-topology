/-
The map from the free module of an exchanged arc system to the subdivision.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Action
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Subdivision

/-!
# The images of the exchanged crossings

A crossing with an end at the top side goes to the tail of that chord, another one to the middle
of the arc at its bottom end.  This commutes with the differentials and so gives a map of modules.

## Main definitions

* `BorderedFloer.CurvePairing.ArcSystem.subdivisionHom`: the map.
-/

namespace BorderedFloer.CurvePairing

open CurveClassification CurveTwist

namespace ArcSystem

variable {n : ℕ} (B : ArcSystem n)

/-- The place of a crossing in the subdivision. -/
def crossingImage (i : B.Pos) : Edge B.Cut n :=
  if B.idem i = 1 then
    B.pointEdge (B.endpoint.symm (B.endWith i 3)).1 0
      ((B.link (B.endpoint.symm (B.endWith i 3)).1)⁻¹).1
  else B.pointEdge (B.endpoint.symm (B.endWith i 0)).1 1 1

/-- The place of the crossing of an end. -/
theorem crossingImage_endpoint (e : B.Arc × Bool) :
    B.crossingImage (B.endpoint e).1 = if sideIdem (B.endSideAt e) = 1 then
      B.pointEdge (B.hop 3 e).1 0 ((B.link (B.hop 3 e).1)⁻¹).1
    else B.pointEdge (B.hop 0 e).1 1 1 := by
  rw [endSideAt, ← Prod.mk.eta (p := B.endpoint e), B.sideIdem_side]
  rfl

/-- An edge to an existing place. -/
theorem pointEdge_of_isPoint {p : B.Arc} {w : Fin 4} (h : B.IsPoint p w)
    (M : Matrix (Fin n) (Fin n) (ZMod 2)) : B.pointEdge p w M = some (⟨(p, w), h⟩, M) :=
  dif_pos h

/-- Multiples of edges to places. -/
theorem scale_pointEdge (p : B.Arc) (w : Fin 4) (M N : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Edge.scale M (B.pointEdge p w N) = B.pointEdge p w (M * N) := by
  by_cases h : B.IsPoint p w <;> simp [pointEdge, Edge.scale, h]

/-- The action of a path between two sides as a partial map of places. -/
def sideStep (a b : Fin 4) (x : B.Cut) : Edge B.Cut n :=
  match a, b with
  | 0, 0 => if sideIdem x.1.2 = 0 then some (x, 1) else none
  | 1, 1 => if sideIdem x.1.2 = 1 then some (x, 1) else none
  | 0, 1 => B.pointStep₁ x
  | 1, 2 => B.pointStep₂ x
  | 2, 3 => B.pointStep₃ x
  | 0, 2 => (B.pointStep₁ x).comp B.pointStep₂
  | 1, 3 => (B.pointStep₂ x).comp B.pointStep₃
  | 0, 3 => (B.pointStep₁ x).comp fun y => (B.pointStep₂ y).comp B.pointStep₃
  | _, _ => none

/-- The action of a path is the matrix of its partial map. -/
theorem action_elem_subdivision (p : Path) :
    B.subdivision.action p.elem = edgeMatrix (B.sideStep p.1.1 p.1.2) := by
  have hproj : ∀ i : ZMod 2, B.subdivision.proj i = edgeMatrix (n := n) fun x : B.Cut =>
      if sideIdem x.1.2 = i then some (x, 1) else none := fun i => by
    ext ⟨x, c⟩ ⟨y, c'⟩
    rw [edgeMatrix_apply]
    simp only [TorusModule.proj, subdivision, pointIdem, Matrix.diagonal_apply]
    by_cases hxy : x = y
    · subst hxy
      split_ifs <;> simp_all
    · split_ifs <;> simp_all [Ne.symm]
  have h₁ : B.subdivision.act₁ = edgeMatrix B.pointStep₁ := rfl
  have h₂ : B.subdivision.act₂ = edgeMatrix B.pointStep₂ := rfl
  have h₃ : B.subdivision.act₃ = edgeMatrix B.pointStep₃ := rfl
  obtain ⟨⟨a, b⟩, hab⟩ := p
  fin_cases a <;> fin_cases b <;> first
    | (simp at hab; done)
    | (simp [TorusModule.action_apply, Path.elem, hproj, h₁, h₂, h₃, edgeMatrix_mul]; rfl)

/-- The images of the crossings as a matrix. -/
def crossingMatrix : Matrix (B.exchange.Pos × Fin n) (B.Cut × Fin n) (ZMod 2) :=
  edgeMatrix B.crossingImage

/-- What an end adds to the differential of the image of its crossing. -/
def endTerm (e : B.Arc × Bool) : Edge B.Cut n :=
  if B.isUp e then Edge.scale (B.transport e)
    ((B.crossingImage (B.endpoint (e.1, !e.2)).1).comp
      (B.sideStep (exchangeSide (B.endSideAt (e.1, !e.2))) (exchangeSide (B.endSideAt e))))
  else none

/-- The terms of a crossing with an end at the top side. -/
theorem endTerm_three {e : B.Arc × Bool} (h : B.endSideAt e = 3) :
    B.endTerm (B.hop 1 e) = none ∧
      B.endTerm e = (B.crossingImage (B.endpoint e).1).comp B.pointStep := by
  obtain ⟨q, x⟩ := e
  obtain rfl : x = true := B.eq_true_of_endSideAt_eq_three h
  constructor
  · have h₁ : B.endSideAt (B.hop 1 (q, true)) = 1 := B.endSideAt_hop (by rw [h]; decide)
    revert h₁
    generalize B.hop 1 (q, true) = e
    obtain ⟨r, x⟩ := e
    intro h₁
    have hs := B.endSideAt_cases r
    rw [endTerm, if_neg]
    cases x <;> simp only [isUp, flips, h₁] at hs ⊢
    · revert hs; generalize B.endSideAt (r, true) = b; revert b; decide
    · revert hs; generalize B.endSideAt (r, false) = a; revert a; decide
  · rw [crossingImage_endpoint, h, if_pos (by decide), B.hop_self h]
    have h0 : B.IsPoint q 0 := ⟨by
      have := B.endSideAt_lt q
      rw [h] at this
      revert this
      generalize B.endSideAt (q, false) = a
      revert a; decide, by rw [h]; decide⟩
    rw [B.pointEdge_of_isPoint h0, Edge.comp_some]
    simp only [pointStep, show (0 : Fin 4) < 2 by decide, if_true, scale_pointEdge]
    have hs := B.endSideAt_cases q
    simp only [h, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, and_true,
      show (3 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide, and_false, false_or] at hs
    rcases hs with ha | ha | ha
    · have h1 : B.IsPoint q 1 := ⟨by rw [ha]; decide, by rw [h]; decide⟩
      have h2 : B.IsPoint q 2 := ⟨by rw [ha]; decide, by rw [h]; decide⟩
      rw [endTerm, if_pos (by simp [isUp, flips, h, ha, exchangeSide]), Bool.not_true,
        crossingImage_endpoint, ha, if_neg (by decide), B.hop_self ha, B.pointEdge_of_isPoint h1,
        Edge.comp_some, show exchangeSide 0 = 1 by decide, h,
        show exchangeSide 3 = 2 by decide]
      simp [sideStep, pointStep₂, lastLink, h, scale_pointEdge, transport]
    · have hh : B.endSideAt (B.hop 3 (q, false)) = 3 := B.endSideAt_hop (by rw [ha]; decide)
      rcases hr : B.hop 3 (q, false) with ⟨r, y⟩
      rw [hr] at hh
      obtain rfl : y = true := B.eq_true_of_endSideAt_eq_three hh
      have hback : B.hop 1 (r, true) = (q, false) := by rw [← hr, B.hop_hop, B.hop_self ha]
      have hr0 : B.IsPoint r 0 := ⟨by
        have := B.endSideAt_lt r
        rw [hh] at this
        revert this
        generalize B.endSideAt (r, false) = a
        revert a; decide, by rw [hh]; decide⟩
      have h1 : B.IsPoint q 1 := ⟨by rw [ha]; decide, by rw [h]; decide⟩
      have h2 : B.IsPoint q 2 := ⟨by rw [ha]; decide, by rw [h]; decide⟩
      rw [endTerm, if_pos (by simp [isUp, flips, h, ha, exchangeSide]), Bool.not_true,
        crossingImage_endpoint, ha, if_pos (by decide), hr, B.pointEdge_of_isPoint hr0,
        Edge.comp_some, show exchangeSide 1 = 0 by decide, h,
        show exchangeSide 3 = 2 by decide]
      simp [sideStep, pointStep₁, pointStep₂, lastLink, endWeight, hback, ha, h, scale_pointEdge,
        B.pointEdge_of_isPoint h1, transport]
    · rw [endTerm, if_neg (by simp [isUp, flips, h, ha, exchangeSide])]
      rw [pointEdge, dif_neg]
      rintro ⟨h', -⟩
      rw [ha] at h'
      revert h'; decide

/-- The term of an end at the side `2` below the crossing of an end at the bottom side. -/
theorem endTerm_two {e : B.Arc × Bool} (h : B.endSideAt e = 0) :
    B.endTerm (B.hop 2 e) = B.pointEdge e.1 3 (B.lastLink e.1 1) := by
  obtain ⟨q, x⟩ := e
  obtain rfl : x = false := B.eq_false_of_endSideAt_eq_zero h
  have h₂ : B.endSideAt (B.hop 2 (q, false)) = 2 := B.endSideAt_hop (by rw [h]; decide)
  have hq : B.hop 0 (B.hop 2 (q, false)) = (q, false) := by rw [B.hop_hop, B.hop_self h]
  rcases hr : B.hop 2 (q, false) with ⟨r, _ | _⟩
  · rw [hr] at h₂ hq
    have hb : B.endSideAt (r, true) = 3 := by
      have := B.endSideAt_lt r
      rw [h₂] at this
      revert this
      generalize B.endSideAt (r, true) = b
      revert b; decide
    have hr0 : B.IsPoint r 0 := ⟨by rw [h₂]; decide, by rw [hb]; decide⟩
    rw [endTerm, if_pos (by simp [isUp, flips, h₂, hb, exchangeSide]), Bool.not_false,
      crossingImage_endpoint, hb, if_pos (by decide), B.hop_self hb, B.pointEdge_of_isPoint hr0,
      Edge.comp_some, show exchangeSide 3 = 2 by decide, h₂, show exchangeSide 2 = 3 by decide]
    simp [sideStep, pointStep₃, crossingEnd, h₂, hq, scale_pointEdge, transport]
  · rw [hr] at h₂ hq
    have hs := B.endSideAt_cases r
    simp only [h₂, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, and_true,
      show (2 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 3 by decide, and_false, false_or] at hs
    have h2 : ∀ a, B.endSideAt (r, false) = a → a ≤ 1 → B.IsPoint r 2 := fun a ha hle =>
      ⟨by rw [ha]; exact hle, by rw [h₂]; decide⟩
    rcases hs with ha | ha
    · have h1 : B.IsPoint r 1 := ⟨by rw [ha]; decide, by rw [h₂]; decide⟩
      rw [endTerm, if_pos (by simp [isUp, flips, h₂, ha, exchangeSide]), Bool.not_true,
        crossingImage_endpoint, ha, if_neg (by decide), B.hop_self ha, B.pointEdge_of_isPoint h1,
        Edge.comp_some, show exchangeSide 0 = 1 by decide, h₂, show exchangeSide 2 = 3 by decide]
      simp [sideStep, pointStep₂, pointStep₃, crossingEnd, lastLink, h₂, hq,
        B.pointEdge_of_isPoint (h2 _ ha (by decide)), scale_pointEdge, transport]
    · have hh : B.endSideAt (B.hop 3 (r, false)) = 3 := B.endSideAt_hop (by rw [ha]; decide)
      rcases hu : B.hop 3 (r, false) with ⟨u, y⟩
      rw [hu] at hh
      obtain rfl : y = true := B.eq_true_of_endSideAt_eq_three hh
      have hback : B.hop 1 (u, true) = (r, false) := by rw [← hu, B.hop_hop, B.hop_self ha]
      have hu0 : B.IsPoint u 0 := ⟨by
        have := B.endSideAt_lt u
        rw [hh] at this
        revert this
        generalize B.endSideAt (u, false) = a
        revert a; decide, by rw [hh]; decide⟩
      have h1 : B.IsPoint r 1 := ⟨by rw [ha]; decide, by rw [h₂]; decide⟩
      rw [endTerm, if_pos (by simp [isUp, flips, h₂, ha, exchangeSide]), Bool.not_true,
        crossingImage_endpoint, ha, if_pos (by decide), hu, B.pointEdge_of_isPoint hu0,
        Edge.comp_some, show exchangeSide 1 = 0 by decide, h₂, show exchangeSide 2 = 3 by decide]
      simp [sideStep, pointStep₁, pointStep₂, pointStep₃, crossingEnd, lastLink, endWeight, hback,
        ha, h₂, hq, B.pointEdge_of_isPoint h1, B.pointEdge_of_isPoint (h2 _ ha (by decide)),
        scale_pointEdge, transport]

/-- The terms of a crossing with an end at the bottom side. -/
theorem endTerm_zero {e : B.Arc × Bool} (h : B.endSideAt e = 0) (c : Fin n)
    (η : B.Cut × Fin n) :
    (B.endTerm e).row c η + (B.endTerm (B.hop 2 e)).row c η =
      ((B.crossingImage (B.endpoint e).1).comp B.pointStep).row c η := by
  rw [B.endTerm_two h, crossingImage_endpoint, h, if_neg (by decide), B.hop_self h]
  obtain ⟨q, x⟩ := e
  obtain rfl : x = false := B.eq_false_of_endSideAt_eq_zero h
  have hs := B.endSideAt_cases q
  simp only [h, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false, true_and,
    show (0 : Fin 4) ≠ 1 by decide, show (0 : Fin 4) ≠ 2 by decide, false_and] at hs
  rcases hs with hb | hb | hb
  · have hh : B.endSideAt (B.hop 3 (q, true)) = 3 := B.endSideAt_hop (by rw [hb]; decide)
    rcases hu : B.hop 3 (q, true) with ⟨u, y⟩
    rw [hu] at hh
    obtain rfl : y = true := B.eq_true_of_endSideAt_eq_three hh
    have hback : B.hop 1 (u, true) = (q, true) := by rw [← hu, B.hop_hop, B.hop_self hb]
    have hu0 : B.IsPoint u 0 := ⟨by
      have := B.endSideAt_lt u
      rw [hh] at this
      revert this
      generalize B.endSideAt (u, false) = a
      revert a; decide, by rw [hh]; decide⟩
    have he : B.endTerm (q, false) = B.pointEdge q 3 (B.lastLink q 1) := by
      rw [endTerm, if_pos (by simp [isUp, flips, h, hb, exchangeSide]), Bool.not_false,
        crossingImage_endpoint, hb, if_pos (by decide), hu, B.pointEdge_of_isPoint hu0,
        Edge.comp_some, h, show exchangeSide 1 = 0 by decide, show exchangeSide 0 = 1 by decide]
      simp [sideStep, pointStep₁, lastLink, endWeight, hback, hb, scale_pointEdge, transport]
      rw [show (3 : Fin 4) = -1 by decide]
    rw [he, CharTwo.add_self_eq_zero, pointEdge, dif_neg]
    · simp
    · rintro ⟨-, h'⟩
      rw [hb] at h'
      revert h'; decide
  all_goals
    have h1 : B.IsPoint q 1 := ⟨by rw [h]; decide, by rw [hb]; decide⟩
    rw [show B.endTerm (q, false) = none from if_neg (by simp [isUp, flips, h, hb, exchangeSide]),
      B.pointEdge_of_isPoint h1, Edge.comp_some]
    simp [pointStep, lastLink, hb]

/-- The images followed by a partial map. -/
theorem crossingMatrix_mul_apply {Z : Type*} [DecidableEq Z] (g : B.Cut → Edge Z n)
    (y : B.exchange.Pos × Fin n) (η : Z × Fin n) :
    (B.crossingMatrix * edgeMatrix g) y η = ((B.crossingImage y.1).comp g).row y.2 η :=
  congrFun (congrFun (edgeMatrix_mul B.crossingImage g) y) η

variable {U : TypeD (B.exchange.Pos × Fin n)}

/-- Applying the action to the coefficients of the exchanged structure gives the terms of the two
ends of a crossing. -/
theorem sum_mul_action_δ (hU : B.exchange.IsDefined U) (i : B.exchange.Pos) (c : Fin n)
    (η : B.Cut × Fin n) :
    (∑ x, (B.crossingMatrix * B.subdivision.action (U.δ x (i, c))) x η) =
      ∑ b, (B.endTerm (B.endpoint.symm (i, b))).row c η := by
  simp only [δ_eq_sum_elem hU, map_sum, map_smul, action_elem_subdivision,
    Matrix.mul_sum, Matrix.mul_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    crossingMatrix_mul_apply]
  rw [Finset.sum_comm]
  let A := B.exchange
  let G : B.Arc → ZMod 2 := fun p => ∑ c', (A.link p).1 c' c *
    ((B.crossingImage (A.endpoint (p, false)).1).comp
      (B.sideStep (A.side (A.endpoint (p, false))) (A.side (A.endpoint (p, true))))).row c' η
  calc _ = ∑ p, if (A.endpoint (p, true)).1 = i then G p else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : (A.endpoint (p, true)).1 = i
        · rw [if_pos hp, Fintype.sum_prod_type,
            Finset.sum_eq_single (A.endpoint (p, false)).1 (fun j _ hj => Finset.sum_eq_zero
              fun c' _ => by rw [if_neg fun e => hj e.1, zero_mul]) (by simp)]
          exact Finset.sum_congr rfl fun c' _ => by rw [if_pos ⟨rfl, hp.symm⟩]
        · rw [if_neg hp]
          exact Finset.sum_eq_zero fun x _ => by rw [if_neg fun e => hp e.2.symm, zero_mul]
    _ = ∑ b, if (A.endpoint.symm (i, b)).2 then G (A.endpoint.symm (i, b)).1 else 0 :=
        sum_ite_upper A i G
    _ = _ := by
        refine Finset.sum_congr rfl fun b _ => ?_
        show (if B.isUp (B.endpoint.symm (i, b)) = true then G (B.endpoint.symm (i, b)).1 else 0) =
          (B.endTerm (B.endpoint.symm (i, b))).row c η
        rcases B.endpoint.symm (i, b) with ⟨p, x⟩
        by_cases hup : B.isUp (p, x)
        · rw [if_pos hup, endTerm, if_pos hup, Edge.row_scale]
          have hf : B.flips p = !x := by
            revert hup
            simp only [isUp]
            cases B.flips p <;> cases x <;> simp
          refine Finset.sum_congr rfl fun c' _ => congrArg₂ (· * ·) ?_ ?_
          · cases x <;> simp [A, exchange, transport, transposeUnit, hf]
          · show ((B.crossingImage (B.endpoint (p, false != B.flips p)).1).comp
              (B.sideStep (exchangeSide (B.endSideAt (p, false != B.flips p)))
                (exchangeSide (B.endSideAt (p, true != B.flips p))))).row c' η = _
            simp [hf]
        · simp [endTerm, hup]

/-- The images of the crossings commute with the differentials. -/
theorem crossingMatrix_mul_d (hU : B.exchange.IsDefined U) (y : B.exchange.Pos × Fin n)
    (η : B.Cut × Fin n) :
    (B.crossingMatrix * B.subdivision.d) y η =
      ∑ x, (B.crossingMatrix * B.subdivision.action (U.δ x y)) x η := by
  obtain ⟨i, c⟩ := y
  rw [B.sum_mul_action_δ hU, show B.subdivision.d = edgeMatrix B.pointStep from rfl,
    crossingMatrix_mul_apply, Fintype.sum_bool]
  have key : ∀ (e : B.Arc × Bool) (k : Fin 4), B.endSideAt e ≠ k →
      sideIdem (B.endSideAt e) = sideIdem k →
      B.hop k e = B.endpoint.symm ((B.endpoint e).1, !(B.endpoint e).2) := fun e k hne hpar => by
    rw [hop]
    refine congrArg _ (Prod.ext rfl ?_)
    by_contra hb
    rw [← ne_eq, Bool.ne_not] at hb
    refine hne ?_
    rw [endSideAt, ← Prod.mk.eta (p := B.endpoint e), ← hb]
    exact B.side_endWith ((B.sideIdem_side _ _).symm.trans hpar)
  obtain ⟨e, he, hk⟩ : ∃ e : B.Arc × Bool, (B.endpoint e).1 = i ∧
      B.endSideAt e = if B.idem i = 1 then 3 else 0 :=
    ⟨B.endpoint.symm (B.endWith i (if B.idem i = 1 then 3 else 0)),
      by rw [Equiv.apply_symm_apply]; rfl,
      by
        rw [endSideAt, Equiv.apply_symm_apply]
        refine B.side_endWith ?_
        generalize B.idem i = z
        revert z; decide⟩
  have hpair : ∀ F : B.Arc × Bool → ZMod 2,
      F (B.endpoint.symm (i, true)) + F (B.endpoint.symm (i, false)) =
        F e + F (B.endpoint.symm ((B.endpoint e).1, !(B.endpoint e).2)) := fun F => by
    have he' : B.endpoint.symm (i, (B.endpoint e).2) = e := by
      rw [← he, Prod.mk.eta, Equiv.symm_apply_apply]
    revert he'
    rcases (B.endpoint e).2 with _ | _ <;> intro he' <;> simp only [he, he', Bool.not_false,
      Bool.not_true]
    exact add_comm _ _
  rw [hpair fun z => (B.endTerm z).row c η, ← he]
  by_cases h1 : B.idem i = 1
  · rw [if_pos h1] at hk
    rw [← key e 1 (by rw [hk]; decide) (by rw [hk]; decide), (B.endTerm_three hk).1,
      (B.endTerm_three hk).2, Edge.row_none, add_zero]
  · rw [if_neg h1] at hk
    rw [← key e 2 (by rw [hk]; decide) (by rw [hk]; decide)]
    exact (B.endTerm_zero hk c η).symm

/-- The map from the free module to the subdivision. -/
def subdivisionHom (hU : B.exchange.IsDefined U) :
    TorusModule.Hom (freeModule U) B.subdivision :=
  B.subdivision.homOfGenerators B.crossingMatrix (B.crossingMatrix_mul_d hU)

end ArcSystem

end BorderedFloer.CurvePairing
