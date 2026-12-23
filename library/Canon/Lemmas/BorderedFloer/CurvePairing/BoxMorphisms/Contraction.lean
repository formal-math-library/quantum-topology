/-
The contraction of the cone up to terms that raise the weight.
-/
import Canon.Lemmas.BorderedFloer.CurvePairing.BoxMorphisms.Matching

/-!
# Subdivision and morphisms

The part of the cone differential which keeps the weight is the matching, so the cone is
contracted up to terms that raise the weight.  Hence the glued complex of the subdivision with a
type D structure has the homology of the morphisms out of the exchanged arc system.

## Main statements

* `BorderedFloer.CurvePairing.ArcSystem.finrank_glueHomology_subdivision`: the comparison.
-/

namespace BorderedFloer.CurvePairing

open CurveClassification CurveTwist

namespace ArcSystem

variable {n : ℕ} (B : ArcSystem n)

/-- A place in the middle segment. -/
theorem isPoint_middle {p : B.Arc} {w : Fin 4} (hw : weightSegment w = 1)
    (ha : B.endSideAt (p, false) ≤ 1) (hb : 2 ≤ B.endSideAt (p, true)) : B.IsPoint p w := by
  simp only [IsPoint, hw]
  refine ⟨ha, ?_⟩
  revert hb
  generalize B.endSideAt (p, true) = b
  revert b; decide

/-- The composite from the crossing of an end along a path is the matched place or raises the
weight. -/
theorem imageStep_spec {e : B.Arc × Bool} {l : Fin 4} (hl : B.IsFreePlace e l) :
    let E := (B.crossingImage (B.endpoint e).1).comp
      (B.sideStep (exchangeSide (B.endSideAt e)) l)
    (B.IsSource e l → E = B.placeImage e l) ∧
      (¬ B.IsSource e l → ∀ y M, E = some (y, M) → l < y.1.2) := by
  intro E
  obtain ⟨p, x⟩ := e
  have hcases : ∀ k : Fin 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  have hlt := B.endSideAt_lt p
  have hv : exchangeSide (B.endSideAt (p, x)) < l ∨ exchangeSide (B.endSideAt (p, x)) = l ∧
    exchangeSide (B.endSideAt (p, x)) < 2 := hl
  rcases hcases (B.endSideAt (p, x)) with hs | hs | hs | hs <;> rw [hs] at hv <;>
    simp only [E, crossingImage_endpoint, hs]
  · obtain rfl : x = false := B.eq_false_of_endSideAt_eq_zero hs
    rw [if_neg (by decide), B.hop_self hs, show exchangeSide 0 = 1 by decide]
    rw [hs] at hlt
    rcases hcases (B.endSideAt (p, true)) with hb | hb | hb | hb <;> rw [hb] at hlt
    · exact absurd hlt (by decide)
    · have hnone : B.pointEdge p 1 1 = none := by simp [pointEdge, IsPoint, weightSegment, hb]
      rw [hnone]
      exact ⟨fun h => absurd h.1 (by simp [isUp, flips, hs, hb, exchangeSide]), by simp⟩
    all_goals
      have h1 : B.IsPoint p 1 :=
        B.isPoint_middle rfl (by simp only [hs]; decide) (by simp only [hb]; decide)
      have h2 : B.IsPoint p 2 :=
        B.isPoint_middle rfl (by simp only [hs]; decide) (by simp only [hb]; decide)
      rw [B.pointEdge_of_isPoint h1]
      rcases hcases l with rfl | rfl | rfl | rfl
      · exact absurd hv (by decide)
      all_goals
        simp [sideStep, placeImage, pointStep₂, pointStep₃, crossingEnd, lastLink, IsSource,
          isUp, flips, IsFreePlace, hs, hb, exchangeSide, transport, scale_pointEdge,
          B.pointEdge_of_isPoint h1, B.pointEdge_of_isPoint h2, sideIdem]
  · rw [if_pos (by decide), show exchangeSide 1 = 0 by decide]
    have hu : B.endSideAt (B.hop 3 (p, x)) = 3 := B.endSideAt_hop (by rw [hs]; decide)
    rcases hq : B.hop 3 (p, x) with ⟨u, y⟩
    rw [hq] at hu
    obtain rfl : y = true := B.eq_true_of_endSideAt_eq_three hu
    have hback : B.hop 1 (u, true) = (p, x) := by rw [← hq, B.hop_hop, B.hop_self hs]
    have hu0 := B.isPoint_zero hu
    rw [B.pointEdge_of_isPoint hu0]
    cases x
    · rw [hs] at hlt
      have h1 : B.IsPoint p 1 := B.isPoint_middle rfl (by rw [hs]) (by
        revert hlt; generalize B.endSideAt (p, true) = b; revert b; decide)
      have h2 : B.IsPoint p 2 := B.isPoint_middle rfl (by rw [hs]) (by
        revert hlt; generalize B.endSideAt (p, true) = b; revert b; decide)
      rcases hcases (B.endSideAt (p, true)) with hb | hb | hb | hb <;> rw [hb] at hlt
      · exact absurd hlt (by decide)
      · exact absurd hlt (by decide)
      all_goals
        rcases hcases l with rfl | rfl | rfl | rfl <;>
          simp [sideStep, placeImage, pointStep₁, pointStep₂, pointStep₃, crossingEnd, lastLink,
            endWeight, IsSource, isUp, flips, IsFreePlace, hs, hb, hq, hback, exchangeSide,
            transport, scale_pointEdge, B.pointEdge_of_isPoint h1, B.pointEdge_of_isPoint h2,
            B.pointEdge_of_isPoint hu0, sideIdem]
    · rw [hs] at hlt
      have ha : B.endSideAt (p, false) = 0 := by
        revert hlt; generalize B.endSideAt (p, false) = a; revert a; decide
      have h3 : B.IsPoint p 3 := B.isPoint_three ha
      have hw : B.endWeight (p, true) = 3 := by
        simp only [endWeight, hs, if_true]
        decide
      rcases hcases l with rfl | rfl | rfl | rfl <;>
        simp [sideStep, placeImage, pointStep₁, pointStep₂, hw, IsSource, isUp, flips,
          IsFreePlace, hs, ha, hback, exchangeSide,
          B.pointEdge_of_isPoint h3, B.pointEdge_of_isPoint hu0, sideIdem, hq]
  · exfalso
    clear hl E
    revert hv
    revert l
    decide
  · obtain rfl : x = true := B.eq_true_of_endSideAt_eq_three hs
    rw [if_pos (by decide), B.hop_self hs, show exchangeSide 3 = 2 by decide,
      B.pointEdge_of_isPoint (B.isPoint_zero hs)]
    rw [hs] at hlt
    obtain rfl : l = 3 := by clear hl E; revert l; decide
    rcases hcases (B.endSideAt (p, false)) with ha | ha | ha | ha <;> rw [ha] at hlt
    case inr.inr.inr => exact absurd hlt (by decide)
    all_goals
      simp [sideStep, placeImage, pointStep₃, crossingEnd, IsSource, isUp, flips, IsFreePlace,
        hs, ha, exchangeSide, transport, scale_pointEdge]

variable {U : TypeD (B.exchange.Pos × Fin n)} (hU : B.exchange.IsDefined U)

include hU in
/-- The idempotent of a crossing of the exchanged structure. -/
theorem exchange_idem_eq (i : B.Pos) (c : Fin n) : U.idem (i, c) = B.idem i + 1 :=
  (hU.1 (i, c)).trans (B.idem_exchange i)

include hU in
/-- The side at the start of a path fixes the idempotent of the crossing. -/
theorem idem_eq_of_start {i : B.Pos} {c : Fin n} {s : Fin 4} (h : U.idem (i, c) = sideIdem s) :
    B.idem i = sideIdem (exchangeSide s) := by
  rw [sideIdem_exchangeSide, ← h, B.exchange_idem_eq hU, add_assoc, CharTwo.add_self_eq_zero,
    add_zero]

/-- The basis of the free module by ends and paths. -/
def freeGenPlaces : FreeGen U ≃ B.FreePlace × Fin n where
  toFun z := (⟨(B.endpoint.symm (B.endWith z.1.1.1 (exchangeSide z.1.2.1.1)), z.1.2.1.2), by
    have h : B.idem z.1.1.1 = sideIdem (exchangeSide z.1.2.1.1) :=
      B.idem_eq_of_start hU (c := z.1.1.2) z.2
    have e : exchangeSide (B.endSideAt (B.endpoint.symm
        (B.endWith z.1.1.1 (exchangeSide z.1.2.1.1)))) = z.1.2.1.1 := by
      rw [endSideAt, Equiv.apply_symm_apply, B.side_endWith h, exchangeSide_exchangeSide]
    rw [IsFreePlace, e]
    exact z.1.2.2⟩, z.1.1.2)
  invFun z := ⟨(((B.endpoint z.1.1.1).1, z.2), ⟨(exchangeSide (B.endSideAt z.1.1.1), z.1.1.2),
    z.1.2⟩), by
      exact (B.exchange_idem_eq hU _ _).trans
        ((congrArg (· + 1) (B.sideIdem_side _ _)).symm.trans
          (sideIdem_exchangeSide (B.endSideAt z.1.1.1)).symm)⟩
  left_inv := fun ⟨⟨⟨i, c⟩, ⟨⟨s, l⟩, hsl⟩⟩, hz⟩ => by
    have h : B.idem i = sideIdem (exchangeSide s) := B.idem_eq_of_start hU hz
    refine Subtype.ext (Prod.ext (Prod.ext ?_ rfl) (Subtype.ext (Prod.ext ?_ rfl)))
    · simp [endWith]
    · simp [endSideAt, B.side_endWith h, exchangeSide_exchangeSide]
  right_inv := fun ⟨⟨⟨e, l⟩, h⟩, c⟩ => by
    refine Prod.ext (Subtype.ext (Prod.ext ?_ rfl)) rfl
    show B.endpoint.symm (B.endWith (B.endpoint e).1 (exchangeSide (exchangeSide _))) = e
    rw [exchangeSide_exchangeSide]
    exact B.hop_self rfl

/-- The basis of the cone by places. -/
def conePlaces : FreeGen U ⊕ B.Cut × Fin n ≃ (B.FreePlace ⊕ B.Cut) × Fin n :=
  (Equiv.sumCongr (B.freeGenPlaces hU) (Equiv.refl _)).trans (Equiv.sumProdDistrib _ _ _).symm

/-- The weight of a basis vector of the cone. -/
def coneWeight : FreeGen U ⊕ B.Cut × Fin n → ℕ :=
  Sum.elim (fun z => z.1.2.1.2.val) B.pointWeight

/-- The weight of a place in the cone. -/
def placeWeight : B.FreePlace ⊕ B.Cut → Fin 4 :=
  Sum.elim (fun x => x.1.2) fun x => x.1.2

/-- The matching keeps the weight. -/
theorem placeWeight_eq_of_coneBack {x y : B.FreePlace ⊕ B.Cut}
    {M : Matrix (Fin n) (Fin n) (ZMod 2)} (h : B.coneBack x = some (y, M)) :
    B.placeWeight y = B.placeWeight x := by
  have key : ∀ e l N, B.freeEdge e l N = some (y, M) → B.placeWeight y = l := fun e l N h => by
    rw [freeEdge] at h
    split_ifs at h
    cases h
    rfl
  rcases x with x | x
  · rw [coneBack] at h
    split_ifs at h
    exact key _ _ _ h
  · rw [coneBack, placeOrigin] at h
    show _ = x.1.2
    split_ifs at h with h₀ h₁ h₂
    · rw [key _ _ _ h, h₀]
    · rw [key _ _ _ h, h₁]
    · rw [key _ _ _ h, h₂]
    · rw [key _ _ _ h]
      revert h₀ h₁ h₂
      generalize x.1.2 = w
      revert w; decide

/-- The differential of the free module does not lower the weight, and keeps it along the arcs. -/
theorem freeLeft_places (x x' : B.FreePlace) (c c' : Fin n) (hle : x'.1.2 ≤ x.1.2) :
    freeLeft U ((B.freeGenPlaces hU).symm (x, c)) ((B.freeGenPlaces hU).symm (x', c')) =
      (if B.isUp x.1.1 then B.freeEdge (x.1.1.1, !x.1.1.2) x.1.2 (B.transport x.1.1)
        else none).row c (Sum.inl x', c') := by
  obtain ⟨⟨e, l⟩, hl⟩ := x
  obtain ⟨⟨e', l'⟩, hl'⟩ := x'
  simp only at hle ⊢
  have key : ∀ r p q : Path, r.1.1 < r.1.2 → q.1.2 ≤ p.1.2 →
      q.coeff (r.elem * p.elem) =
        if q.1.1 = r.1.1 ∧ p.1.1 = r.1.2 ∧ q.1.2 = p.1.2 then 1 else 0 := by decide
  show Path.coeff ⟨(exchangeSide (B.endSideAt e'), l'), hl'⟩
    (U.δ ((B.endpoint e').1, c') ((B.endpoint e).1, c) *
      Path.elem ⟨(exchangeSide (B.endSideAt e), l), hl⟩) = _
  rw [δ_eq_sum_elem hU, Finset.sum_mul]
  simp only [smul_mul_assoc, Path.coeff, AddSubmonoidClass.coe_finsetSum, Matrix.sum_apply,
    SetLike.val_smul, Matrix.smul_apply, smul_eq_mul]
  have hend : ∀ (p : B.Arc) (z : Bool) (e : B.Arc × Bool),
      (B.endpoint e).1 = (B.exchange.endpoint (p, z)).1 →
      exchangeSide (B.endSideAt e) = B.exchange.side (B.exchange.endpoint (p, z)) →
      e = (p, z != B.flips p) := fun p z e h₁ h₂ => by
    have h₁' : (B.endpoint e).1 = (B.endpoint (p, z != B.flips p)).1 := h₁
    have h₂' : B.endSideAt e = B.endSideAt (p, z != B.flips p) :=
      (exchangeSide_exchangeSide _).symm.trans ((congrArg exchangeSide h₂).trans
        (exchangeSide_exchangeSide _))
    exact (B.hop_self (k := B.endSideAt (p, z != B.flips p)) h₂').symm.trans
      (by rw [hop, h₁']; exact B.hop_self rfl)
  have hcoeff : ∀ (r : Path), r.1.1 < r.1.2 →
      (r.elem * Path.elem ⟨(exchangeSide (B.endSideAt e), l), hl⟩).1
          (exchangeSide (B.endSideAt e')) l' =
        if exchangeSide (B.endSideAt e') = r.1.1 ∧ exchangeSide (B.endSideAt e) = r.1.2 ∧ l' = l
          then 1 else 0 := fun r hr =>
    key r ⟨(exchangeSide (B.endSideAt e), l), hl⟩ ⟨(exchangeSide (B.endSideAt e'), l'), hl'⟩ hr hle
  refine (Finset.sum_eq_single (M := ZMod 2) e.1 ?_ ?_).trans ?_
  · intro p _ hp
    rw [hcoeff _ (B.exchange.side_lt p)]
    split_ifs with h₁ h₂
    · exact absurd (congrArg Prod.fst (hend p true e h₁.2 h₂.2.1)).symm hp
    all_goals simp
  · exact fun h => absurd (Finset.mem_univ _) h
  rw [hcoeff _ (B.exchange.side_lt _)]
  obtain ⟨p, z⟩ := e
  by_cases hup : B.isUp (p, z)
  · have hf : B.flips p = !z := by
      revert hup
      simp only [isUp]
      cases B.flips p <;> cases z <;> simp
    rw [if_pos hup, freeEdge, dif_pos (B.isFreePlace_not hup hl), Edge.row_some]
    by_cases he : e' = (p, !z) ∧ l' = l
    · obtain ⟨rfl, rfl⟩ := he
      rw [if_pos rfl, if_pos, if_pos, mul_one]
      · cases z <;> simp [exchange, transport, transposeUnit, hf]
      · refine ⟨?_, ?_, rfl⟩ <;>
          show exchangeSide (B.endSideAt _) = exchangeSide (B.endSideAt _) <;> simp [hf]
      · constructor <;>
          show (B.endpoint _).1 = (B.endpoint _).1 <;> simp [hf]
    · rw [if_neg (show (Sum.inl ⟨(e', l'), hl'⟩ : B.FreePlace ⊕ B.Cut) ≠ _ from fun h =>
        he (Prod.ext_iff.1 (congrArg Subtype.val (Sum.inl_injective h))))]
      split_ifs with h₁ h₂
      · exact absurd ⟨by simpa [hf] using hend p false e' h₁.1 h₂.1, h₂.2.2⟩ he
      all_goals simp
  · rw [if_neg hup, Edge.row_none]
    split_ifs with h₁ h₂
    · refine absurd ?_ hup
      have hz := congrArg Prod.snd (hend p true (p, z) h₁.2 h₂.2.1)
      simp only [isUp]
      revert hz
      cases B.flips p <;> cases z <;> simp
    all_goals simp

/-- The images of the free basis do not lower the weight, and keep it only along the matching. -/
theorem generatorsMatrix_places (x : B.FreePlace) (η : B.Cut × Fin n) (c : Fin n)
    (hle : η.1.1.2 ≤ x.1.2) :
    (B.subdivisionHom hU).mat ((B.freeGenPlaces hU).symm (x, c)) η =
      (if B.IsSource x.1.1 x.1.2 then B.placeImage x.1.1 x.1.2 else none).row c η := by
  obtain ⟨⟨e, l⟩, hl⟩ := x
  show (B.crossingMatrix * B.subdivision.action
    (Path.elem ⟨(exchangeSide (B.endSideAt e), l), hl⟩)) ((B.endpoint e).1, c) η = _
  rw [action_elem_subdivision, crossingMatrix_mul_apply]
  obtain ⟨h₁, h₂⟩ := B.imageStep_spec hl
  by_cases hs : B.IsSource e l
  · rw [if_pos hs]
    exact congrArg (fun a => Edge.row a c η) (h₁ hs)
  · rw [if_neg hs, Edge.row_none]
    rcases hE : (B.crossingImage (B.endpoint e).1).comp
      (B.sideStep (exchangeSide (B.endSideAt e)) l) with - | ⟨y, M⟩
    · exact Edge.row_none c η
    · rw [Edge.row_some, if_neg]
      intro hy
      exact absurd (h₂ hs y M hE) (not_lt.2 (hy ▸ hle))

set_option synthInstance.maxSize 400 in
/-- The differential of the cone is the matching up to terms that raise the weight. -/
theorem lifts_cone_d_add_coneStep :
    Lifts B.coneWeight 1 ((B.subdivisionHom hU).cone.d +
      (edgeMatrix B.coneStep).submatrix (B.conePlaces hU) (B.conePlaces hU)) := by
  intro a b hne
  by_contra hlt
  refine hne ?_
  rw [Matrix.add_apply, Matrix.submatrix_apply, edgeMatrix_apply]
  suffices e : (B.subdivisionHom hU).cone.d a b =
      (B.coneStep (B.conePlaces hU a).1).row (B.conePlaces hU a).2 (B.conePlaces hU b) by
    rw [e, CharTwo.add_self_eq_zero]
  have hle : B.coneWeight b ≤ B.coneWeight a := by omega
  clear hlt hne
  rcases a with a | a
  · obtain ⟨⟨x, c⟩, rfl⟩ := (B.freeGenPlaces hU).symm.surjective a
    have hs : ∀ (d : (B.FreePlace ⊕ B.Cut) × Fin n),
        (B.coneStep (Sum.inl x)).row c d =
          (if B.isUp x.1.1 then B.freeEdge (x.1.1.1, !x.1.1.2) x.1.2 (B.transport x.1.1)
            else none).row c d +
          (B.placeEdge (if B.IsSource x.1.1 x.1.2 then B.placeImage x.1.1 x.1.2 else none)).row
            c d := fun d => by
      by_cases hup : B.isUp x.1.1
      · simp [coneStep, hup, IsSource, placeEdge]
      · by_cases hv : B.IsFreePlace (x.1.1.1, !x.1.1.2) x.1.2 <;>
          simp [coneStep, hup, hv, IsSource, placeEdge]
    rcases b with b | b
    · obtain ⟨⟨x', c'⟩, rfl⟩ := (B.freeGenPlaces hU).symm.surjective b
      simp only [conePlaces, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl,
        Equiv.apply_symm_apply, Equiv.sumProdDistrib_symm_apply_left]
      rw [hs, show (B.subdivisionHom hU).cone.d (Sum.inl ((B.freeGenPlaces hU).symm (x, c)))
          (Sum.inl ((B.freeGenPlaces hU).symm (x', c'))) =
          freeLeft U ((B.freeGenPlaces hU).symm (x, c)) ((B.freeGenPlaces hU).symm (x', c')) from
        rfl, B.freeLeft_places hU x x' c c' (Fin.le_def.2 hle)]
      rcases (if B.IsSource x.1.1 x.1.2 then B.placeImage x.1.1 x.1.2 else none) with - | ⟨y, M⟩ <;>
        simp [placeEdge]
    · simp only [conePlaces, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr,
        Equiv.apply_symm_apply, Equiv.sumProdDistrib_symm_apply_left,
        Equiv.sumProdDistrib_symm_apply_right, Equiv.refl_apply]
      rw [hs, show (B.subdivisionHom hU).cone.d (Sum.inl ((B.freeGenPlaces hU).symm (x, c)))
          (Sum.inr b) = (B.subdivisionHom hU).mat ((B.freeGenPlaces hU).symm (x, c)) b from rfl,
        B.generatorsMatrix_places hU x b c (Fin.le_def.2 hle)]
      rcases (if B.IsSource x.1.1 x.1.2 then B.placeImage x.1.1 x.1.2 else none) with - | ⟨y, M⟩ <;>
        by_cases hup : B.isUp x.1.1 <;>
        by_cases hv : B.IsFreePlace (x.1.1.1, !x.1.1.2) x.1.2 <;>
        simp [placeEdge, freeEdge, hup, hv]
  · simp only [conePlaces, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inr,
      Equiv.sumProdDistrib_symm_apply_right, Equiv.refl_apply, coneStep, Edge.row_none]
    rcases b with b | b
    · rfl
    · by_contra h
      have := B.lifts_subdivision.1 a b h
      simp only [coneWeight, Sum.elim_inr] at hle
      omega

set_option synthInstance.maxSize 400 in
include hU in
/-- **Gluing with the subdivision gives the morphisms out of the exchanged system.** -/
theorem finrank_glueHomology_subdivision {G : Type*} [Fintype G] [DecidableEq G] (X : TypeD G) :
    Module.finrank (ZMod 2) (homology (glueDiff B.subdivision.typeD X)) =
      Module.finrank (ZMod 2) (homology (morphismDiff U X)) := by
  rw [← finrank_glueHomology_freeModule U X]
  let e := B.conePlaces hU
  let D := (edgeMatrix B.coneStep).submatrix e e
  let h := (edgeMatrix B.coneBack).submatrix e e
  have hw : ∀ x, B.coneWeight x = (B.placeWeight (e x).1).val := by rintro (z | z) <;> rfl
  have hidem : ∀ x, (B.subdivisionHom hU).coneIdem x = sideIdem (B.placeWeight (e x).1) := by
    rintro (z | z) <;> rfl
  have hback : ∀ x y, h x y ≠ 0 → B.placeWeight (e y).1 = B.placeWeight (e x).1 := fun x y hne => by
    obtain ⟨M, hM⟩ := exists_eq_some_of_edgeMatrix_ne_zero hne
    exact B.placeWeight_eq_of_coneBack hM
  have hh : Lifts B.coneWeight 0 h := fun x y hne => by
    rw [hw, hw, hback x y hne, add_zero]
  obtain ⟨-, h₁, h₂, h₃⟩ := B.lifts_subdivision
  have hfree : ∀ c : TorusAlgebra, (∀ p q : Path, q.coeff (p.elem * c) ≠ 0 → p.1.2 < q.1.2) →
      Lifts (fun z : FreeGen U => z.1.2.1.2.val) 1 (freeRight U c) := fun c hc z z' hne => by
    simp only [freeRight, Matrix.of_apply] at hne
    split_ifs at hne
    exacts [hc _ _ hne, absurd rfl hne]
  have hdiag : ∀ {A : Matrix (FreeGen U) (FreeGen U) (ZMod 2)}
      {A' : Matrix (B.Cut × Fin n) (B.Cut × Fin n) (ZMod 2)},
      Lifts (fun z : FreeGen U => z.1.2.1.2.val) 1 A → Lifts B.pointWeight 1 A' →
      Lifts B.coneWeight 1 (Matrix.fromBlocks A 0 0 A') := fun hA hA' => by
    rintro (x | x) (y | y) hne
    exacts [hA x y hne, absurd rfl hne, absurd rfl hne, hA' x y hne]
  refine ((B.subdivisionHom hU).finrank_glueHomology_eq B.coneWeight h
    (hdiag (hfree _ (by decide)) h₁) (hdiag (hfree _ (by decide)) h₂)
    (hdiag (hfree _ (by decide)) h₃) (fun x y hne => by rw [hidem, hidem, hback x y hne]) hh
    ?_ X).symm
  have hD : D * h + h * D = 1 := by
    show (edgeMatrix B.coneStep).submatrix e e * (edgeMatrix B.coneBack).submatrix e e +
      (edgeMatrix B.coneBack).submatrix e e * (edgeMatrix B.coneStep).submatrix e e = 1
    rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
    show (edgeMatrix B.coneStep * edgeMatrix B.coneBack +
      edgeMatrix B.coneBack * edgeMatrix B.coneStep).submatrix e e = 1
    rw [edgeMatrix_anticomm B.coneStep_coneBack]
    exact Matrix.submatrix_one_equiv e
  have hR := B.lifts_cone_d_add_coneStep hU
  have expand : (B.subdivisionHom hU).cone.d * h + h * (B.subdivisionHom hU).cone.d + 1 =
      ((B.subdivisionHom hU).cone.d + D) * h + h * ((B.subdivisionHom hU).cone.d + D) := by
    rw [← hD, Matrix.add_mul, Matrix.mul_add]
    abel
  rw [expand]
  exact ((hR.mul hh).mono (by simp)).add ((hh.mul hR).mono (by simp))

end ArcSystem

end BorderedFloer.CurvePairing
