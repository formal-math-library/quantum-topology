import Canon.CobordismProgram.Wall.Proofs.Overlap.SidePieces
import Canon.CobordismProgram.Wall.Proofs.Slices.Local

/-!
# The overlap of the halves is the bordisms with regular walls

In dimension `k + 1` the sliced bordisms with walls in both halves are those whose colour without
the height is not zero, and the tilt of the framed bordisms with regular walls lies among them.
When field theories with a domain wall and framed ones in dimensions `k` and `k + 1` are their
values at the crossing and at the point, targets with duals see this tilt as an equivalence.

## Main definitions

* `CobordismProgram.Walls.halvesOverlap k`: the sliced walls in both halves.
* `CobordismProgram.Walls.regularWallTilt k`: the tilt of the regular walls into them.

## Main results

* `CobordismProgram.Walls.isWeakEquivalence_precomp_regularWallTilt`,
  `isWeakEquivalence_precomp_forgetLast_regularWallTilt`.
-/

open CategoryTheory Simplicial Opposite Set HigherCat HigherBord Canon.Bordism Matrix
open CobordismLow (Local.IsLocal Local.Sub Local.model Opens.value Opens.fieldBord)
open CobordismGeneral.Slices (forgetLast slicedType lastTimes)
open CobordismGeneral.Values (readSub)
open Canon (mapSpace)

noncomputable section

namespace CobordismProgram.Walls

variable {k : ℕ}

/-- The colour without the height is not zero exactly in the two halves at once. -/
theorem bandColour_ne_zero_iff (ε x : ℝ) (b : Fin (k + 1 + 1) → ℝ) :
    bandColour x b ≠ 0 ↔ InWallHalf (-ε) x b ∧ InWallHalf ε x b := by
  rw [inWallHalf_iff, inWallHalf_iff]
  constructor
  · intro hne
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    induction i using Fin.lastCases with
    | last =>
      rw [bandColour, wallColour_last, Function.comp_apply, heightIndex_succAbove_last] at hi
      have h' : x ≠ 0 ∧ b (Fin.last (k + 1)) ≠ 0 :=
        ⟨fun e ↦ hi (by simp [e]), fun e ↦ hi (by simp [e])⟩
      exact ⟨Or.inr (Or.inr h'), Or.inr (Or.inr h')⟩
    | cast a =>
      rw [bandColour, wallColour_castSucc, Function.comp_apply,
        heightIndex_succAbove_castSucc] at hi
      exact ⟨Or.inr (Or.inl ⟨a, hi⟩), Or.inr (Or.inl ⟨a, hi⟩)⟩
  · rintro ⟨h₁, h₂⟩ e
    have hl : x * x * b (Fin.last (k + 1)) = 0 := by
      simpa [bandColour, wallColour_last, heightIndex_succAbove_last] using
        congrFun e (Fin.last k)
    have hc : ∀ a : Fin k, b a.castSucc.castSucc = 0 := fun a ↦ by
      simpa [bandColour, wallColour_castSucc, heightIndex_succAbove_castSucc] using
        congrFun e a.castSucc
    have hno : ¬ ((∃ a : Fin k, b a.castSucc.castSucc ≠ 0) ∨
        (x ≠ 0 ∧ b (Fin.last (k + 1)) ≠ 0)) := by
      rintro (⟨a, ha⟩ | ⟨hx, hb⟩)
      · exact ha (hc a)
      · exact mul_ne_zero (mul_ne_zero hx hx) hb hl
    have p₁ := h₁.resolve_right hno
    have p₂ := h₂.resolve_right hno
    linarith

variable (k) in
/-- **The sliced walls in both halves.** -/
abbrev halvesOverlap : Local.Sub (Opens.fieldBord (slicedType (k + 1))) :=
  slicedWallSubOn fun x b ↦ InWallHalf (-1) x b ∧ InWallHalf 1 x b

/-- They are the band over the nonzero colours. -/
theorem bandOver_ne_zero_eq :
    bandOver ({b | b ≠ 0} : Set (Fin (k + 1) → ℝ)) = halvesOverlap k :=
  Local.Sub.ext fun _ ↦
    ⟨fun h ↦ ⟨h.1, h.2.1, fun q ↦ (bandColour_ne_zero_iff 1 _ _).1 (h.2.2 q)⟩,
      fun h ↦ ⟨h.1, h.2.1, fun q ↦ (bandColour_ne_zero_iff 1 _ _).2 (h.2.2 q)⟩⟩

/-- Under the condition at the wall the colour of the last times is not zero. -/
theorem IsRegularPair.wallColour_ne_zero {b d : Fin (k + 1) → ℝ} (h : IsRegularPair b d) :
    wallColour 0 b ≠ 0 := fun e ↦ by
  have hc : ∀ a : Fin k, b a.castSucc = 0 := fun a ↦ by
    simpa [wallColour_castSucc] using congrFun e a.castSucc
  have h₂ := h.2
  rw [dotProduct, dotProduct, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at h₂
  simp only [hc, mul_zero, Finset.sum_const_zero, zero_add] at h₂
  linarith [mul_right_comm (b (Fin.last k)) (b (Fin.last k)) (d (Fin.last k))]

/-- Off the wall nonzero last times have a nonzero colour. -/
theorem wallColour_ne_zero {x : ℝ} (hx : x ≠ 0) {b : Fin (k + 1) → ℝ} (hb : b ≠ 0) :
    wallColour x b ≠ 0 := fun e ↦ hb (funext fun i ↦ by
  induction i using Fin.lastCases with
  | last =>
    have h := congrFun e (Fin.last k)
    rw [wallColour_last] at h
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero hx hx)
  | cast a => simpa [wallColour_castSucc] using congrFun e a.castSucc)

/-- Sliced values at places of sliced walls have a nonzero colour. -/
theorem wallColour_ne_zero_of_slicedWall {m : ℕ} {d : Fin k → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (fieldStructure (slicedType k)) m d a} (hi : IsSliceInward σ)
    (q : σ.family.total) : wallColour (wallCoord q.1.1) (Opens.value σ q).2.1 ≠ 0 := by
  obtain ⟨-, hsum, -⟩ := (σ.str : TangentField _ σ.family.total).isAdmissible q
  rcases eq_or_ne (wallCoord q.1.1) 0 with h0 | h0
  · rw [h0]
    refine IsRegularPair.wallColour_ne_zero (d := wallDiff (Opens.value σ q).1) ?_
    refine isRegularPair_of_dotProduct_eq_zero (Opens.value σ q).2.2 (hi q h0) ?_
    rw [dotProduct_comm, ← wallCoord_sum]
    exact congrArg wallCoord hsum
  · exact wallColour_ne_zero h0 (Opens.value σ q).2.2

/-- Regular walls have last times of nonzero colour. -/
theorem wallColour_lastTimes_ne_zero {m : ℕ} {d : Fin (k + 1) → ℕ} {a : SimplexCategory}
    {σ : StructuredFamily (framingStructure (k + 1)) m d a} (hσ : IsWallFamily σ)
    (q : σ.family.total) :
    wallColour (wallCoord q.1.1) (lastTimes ((σ.str : Framing σ.family.total).vec q)) ≠ 0 := by
  rcases eq_or_ne (wallCoord q.1.1) 0 with h0 | h0
  · rw [h0]
    exact (hσ.wallRegular q h0).wallColour_ne_zero
  · exact wallColour_ne_zero h0
      (CobordismGeneral.Slices.lastTimes_ne_zero hσ.regular σ.str q)

variable (k) in
/-- The framed bordisms with regular walls among those with walls. -/
def toWallFrames : (regularWallSub k).toDiagram ⟶ (wallFrames k).toDiagram :=
  Local.Sub.lift ((regularWallSub k).ι ≫ (CobordismGeneral.Assembly.framesIso (k + 1)).hom)
    (wallFrames k) fun {_ _} z ↦ ⟨z.2.1.transverse, fun q hq ↦ (z.2.1.wallRegular q hq).1⟩

variable (k) {ε : ℝ} (h : ε ≠ 0)

/-- **The tilt of regular walls into both halves.** -/
def regularWallTilt : (regularWallSub k).toDiagram ⟶ (halvesOverlap k).toDiagram :=
  Local.Sub.lift (toWallFrames k ≫ wallTilt k ε h ≫
      (placeSub (slicedType (k + 1)) isShapeProperty_isTransverse (halfPlace ε)).ι)
    (halvesOverlap k) fun {d L} z ↦ by
      let y := ((toWallFrames k ≫ wallTilt k ε h).app d).app L z
      refine ⟨y.2.1, fun q hq ↦ (y.2.2 q).1 hq, fun q ↦ (bandColour_ne_zero_iff 1 _ _).1 ?_⟩
      let σ : StructuredFamily (framingStructure (k + 1)) _ _ L.unop := z.1
      let q' : σ.family.total := ⟨q.1, q.2⟩
      let v : Fin (k + 1) → Canon.Bordism.Ambient (k + 1) :=
        (σ.str : Framing σ.family.total).vec q'
      change wallColour (wallCoord q'.1.1)
        (tiltedTimes ε v ∘ (heightIndex k).succAbove) ≠ 0
      rw [show tiltedTimes ε v ∘ (heightIndex k).succAbove = lastTimes v from
        funext fun i ↦ by simp [tiltedTimes, lastTimes]]
      exact wallColour_lastTimes_ne_zero z.2.1 q'

/-- The sliced walls read in one direction more, with their colours not zero. -/
def toSlicesNeZero : forgetLast k ⋙ (slicedWallSub k).toDiagram ⟶
    (readSub (slicesOver ({b | b ≠ 0} : Set (Fin (k + 1) → ℝ)))).toDiagram :=
  Functor.whiskerLeft (forgetLast k) (Local.Sub.homOfLE
    (show slicedWallSub k ≤ slicesOver ({b | b ≠ 0} : Set (Fin (k + 1) → ℝ)) from
      fun _ _ _ hz ↦ ⟨hz.1, hz.2.1, fun q ↦ wallColour_ne_zero_of_slicedWall hz.2.1 q⟩))

/-- They are all of them. -/
theorem isIso_toSlicesNeZero : IsIso (toSlicesNeZero k) := by
  have hle : slicesOver ({b | b ≠ 0} : Set (Fin (k + 1) → ℝ)) ≤ slicedWallSub k :=
    fun _ _ _ hz ↦ slicedWallSubOn_le _ hz
  exact ⟨Functor.whiskerLeft (forgetLast k) (Local.Sub.homOfLE hle),
    (cancel_mono (readSub (slicedWallSub k)).ι).1 rfl,
    (cancel_mono (readSub (slicesOver ({b | b ≠ 0} : Set (Fin (k + 1) → ℝ)))).ι).1 rfl⟩

variable {k} {j : ℕ}
  {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 1 + 1)}
  (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C)
  (hwlow : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 1), IsSymmetricMonoidalComplete D →
    HasDuals D → HigherCat.IsWeakEquivalence (PBordFrWallGamma.evalCrossing j D))
  (hwtop : HigherCat.IsWeakEquivalence (PBordFrWallGamma.evalCrossing (j + 1) C))
  (hflow : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 1), IsSymmetricMonoidalComplete D →
    HasDuals D → HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint (j + 1) D))
  (hftop : HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint (j + 1 + 1) C))

include hC hd hwlow hwtop hflow hftop in
/-- **The overlap**: a target with duals sees the tilt of the regular walls into both halves as an
equivalence. -/
theorem isWeakEquivalence_precomp_regularWallTilt :
    Canon.IsWeakEquivalence (mapSpace.precomp (regularWallTilt (j + 1) h) (Local.model C)) := by
  have hT := CobordismLow.Local.isTarget_of_isSymmetricMonoidalComplete hC
  have hband := isWeakEquivalence_precomp_wallBandPart_ne_zero ε h hC
    (isWeakEquivalence_precomp_wallBandPart_empty ε h hC) fun U hU hconv hne ⟨i, hi⟩ ↦ by
      by_cases hz : ∃ u ∈ U, u (Fin.last (j + 1)) = 0
      · obtain ⟨u, hu, hu0⟩ := hz
        induction i using Fin.lastCases with
        | last => exact (hi.elim (fun h ↦ (h u hu).ne' hu0) fun h ↦ (h u hu).ne hu0).elim
        | cast a =>
          exact isWeakEquivalence_precomp_wallBandPart_of_last_eq_zero ε h (a := a)
            (fun b hb ↦ hi.elim (fun h ↦ (h b hb).ne') fun h ↦ (h b hb).ne) hu hu0 hC hd hwlow
            hwtop hconv
      · obtain ⟨u, hu⟩ := hne
        exact isWeakEquivalence_precomp_wallBandPart_of_last_ne_zero ε h
          (fun c hc e ↦ hz ⟨c, hc, e⟩) hu j.succ_pos hC hd hflow hftop hconv hU
  let H := Local.Sub.homOfLE (bandOver_ne_zero_eq (k := j + 1)).le
  have hH : Local.IsLocal H := isLocal_homOfLE_of_eq _ bandOver_ne_zero_eq
  have := isIso_toSlicesNeZero (j + 1)
  have hsq : toSlicesNeZero (j + 1) ≫ wallBandPart ε h {b | b ≠ 0} ≫ H =
      toRegularWall (j + 1) ≫ regularWallTilt (j + 1) h :=
    (cancel_mono (halvesOverlap (j + 1)).ι).1 rfl
  have h₁ : Canon.IsWeakEquivalence (mapSpace.precomp
      (toSlicesNeZero (j + 1) ≫ wallBandPart ε h {b | b ≠ 0} ≫ H) (Local.model C)) := by
    rw [Canon.mapSpace.precomp_comp, Canon.mapSpace.precomp_comp]
    exact ((hH.isWeakEquivalence hT).comp hband).comp
      ((CobordismLow.Local.isLocal_of_isIso (toSlicesNeZero (j + 1))).isWeakEquivalence hT)
  rw [hsq, Canon.mapSpace.precomp_comp] at h₁
  exact (Canon.IsWeakEquivalence.comp_iff_left
    ((isLocal_toRegularWallOn (K := fun _ _ ↦ True)).isWeakEquivalence hT)).1 h₁

omit hC hd hwtop hftop C in
include hwlow hflow in
/-- **The overlap read in one direction more.** -/
theorem isWeakEquivalence_precomp_forgetLast_regularWallTilt
    (hwtop : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 1 + 1),
      IsSymmetricMonoidalComplete D → HasDuals D →
        HigherCat.IsWeakEquivalence (PBordFrWallGamma.evalCrossing (j + 1) D))
    (hftop : ∀ D : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 1 + 1),
      IsSymmetricMonoidalComplete D → HasDuals D →
        HigherCat.IsWeakEquivalence (PBordFrGamma.evalPoint (j + 1 + 1) D))
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (j + 1 + 1 + 1)}
    (hC : IsSymmetricMonoidalComplete C) (hd : HasDuals C) :
    Canon.IsWeakEquivalence (mapSpace.precomp
      (Functor.whiskerLeft (forgetLast (j + 1 + 1)) (regularWallTilt (j + 1) h))
      (Local.model C)) :=
  have hT := CobordismGeneral.Slices.isSymmetricMonoidalComplete_truncation hC
  have hdT := CobordismGeneral.Slices.hasDuals_truncation (Nat.succ_pos _) hd
  CobordismGeneral.Slices.isWeakEquivalence_precomp_forgetLast_of hC
    (isWeakEquivalence_precomp_regularWallTilt h hT hdT hwlow (hwtop _ hT hdT) hflow
      (hftop _ hT hdT))

end CobordismProgram.Walls
