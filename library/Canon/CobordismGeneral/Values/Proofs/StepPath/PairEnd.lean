import Canon.CobordismGeneral.Generation.Proofs.Models.Pair
import Canon.CobordismGeneral.Values.Proofs.Classes.FramingComponents
import Canon.CobordismGeneral.Values.Proofs.StepPath.Corner

/-!
# The corner of the standard cubic

A saddle corner whose function is the standard cubic less the square of the first time of the
plane, on the intervals of a cancelling pair over the cube and at the coordinate framing, is the
corner of the configuration of the pairs at that framing.

## Main results

* `CobordismGeneral.Values.orthLast_coordinateFraming`
* `CobordismGeneral.Values.IsSaddleCorner.insertParam_map_eq_pairFamilies`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set Matrix Canon Canon.Bordism HigherCat
open CobordismLow CobordismGeneral.Generation
open CobordismLow.Local (pairIndex insertParam)
open CobordismLow.Sites (pairProfile pairGrid singReading)

noncomputable section

namespace CobordismGeneral.Values

/-- The coordinate vectors are orthonormal, so making the last orthogonal keeps them. -/
theorem orthLast_coordinateFraming {k n : ℕ} (hk : k + 1 ≤ n) :
    orthLast (TopCat.toSSetObj₀Equiv (coordinateFraming hk)) =
      (⟨coordinateTuple hk, coordinateTuple_mem hk⟩ : FramingSpace (k + 1) n) := by
  simp only [coordinateFraming, Equiv.apply_symm_apply]
  refine Subtype.ext (funext fun i ↦ ?_)
  cases i using Fin.lastCases with
  | last =>
    rw [orthLast_last, frameProjection_eq_zero_of_rows, sub_zero]
    funext l
    rw [framingRows_apply]
    simp [initVectors, Fin.init, coordinateTuple, Fin.ext_iff, (Nat.ne_of_lt l.2).symm]
  | cast l => exact orthLast_castSucc _ l

/-- The directions of the cube have the intervals of the edge. -/
theorem prefixGrid_side {P : Type} [TopologicalSpace P] {p : Fin 2 → SimplexCategory}
    (D : MovingGrid P fun r ↦ (p r).len) :
    ∀ (j : ℕ) (r : Fin (j + 2)), (r : ℕ) < j → ∀ (x) (s : P),
      (prefixGrid D j).lo r x s = (![-9, 8] : Fin 2 → ℝ) (sideVertex x) ∧
        (prefixGrid D j).hi r x s = (![-8, 9] : Fin 2 → ℝ) (sideVertex x) := by
  intro j
  induction j with
  | zero => exact fun _ h ↦ absurd h (Nat.not_lt_zero _)
  | succ j ih =>
    intro r h x s
    induction r using Fin.cases with
    | zero =>
      change Fin 2 at x
      fin_cases x <;> exact ⟨rfl, rfl⟩
    | succ r => exact ih r (by simpa using h) x s

/-- One more negative vector subtracts the square of its value. -/
theorem modelBilin_succ {k n : ℕ} (B : Fin k → Coord n) {c : ℕ} (hc : c < k) (u : Coord n) :
    modelBilin (c + 1) B u u = modelBilin c B u u - (B ⟨c, hc⟩ ⬝ᵥ u) ^ 2 := by
  have e : ∀ i : Fin k, (if (i : ℕ) < c + 1 then (B i ⬝ᵥ u) * (B i ⬝ᵥ u) else 0) =
      (if (i : ℕ) < c then (B i ⬝ᵥ u) * (B i ⬝ᵥ u) else 0) +
        if i = ⟨c, hc⟩ then (B i ⬝ᵥ u) * (B i ⬝ᵥ u) else 0 := fun i ↦ by
    rcases lt_trichotomy (i : ℕ) c with h | h | h
    · simp [h, Nat.lt_succ_of_lt h, Fin.ext_iff, h.ne]
    · simp [h, Fin.ext_iff]
    · simp [not_lt.2 h.le, show ¬((i : ℕ) < c + 1) by omega, Fin.ext_iff, h.ne']
  simp only [modelBilin_apply, e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  ring

variable {j c : ℕ} {P : Type} [TopologicalSpace P] [T2Space P]
  {D : MovingGrid P fun r ↦ (pairIndex r).len} {X A : MovingGrid P fun _ : Fin 1 ↦ 1}
  {q : Coord 2 × P → ℝ} {w : C(P, Coord 2)} {B : C(P, FramingSpace (c + 2) (j + 3))}

/-- **The saddle corner of the standard cubic is the corner of the pairs** at the coordinate
framing. -/
theorem IsSaddleCorner.insertParam_map_eq_pairFamilies (h : IsSaddleCorner D X A q w)
    (hk : c + 1 + 1 ≤ j + 1 + 2) (hc : c ≤ j + 1)
    (hB : ∀ p i l, (B p).1 i ⬝ᵥ (B p).1 l = if i = l then 1 else 0) {S : SSet.{0}}
    (Rd : DimensionOne.SimplexReading S P) {s : S _⦋0⦌} {p : P} (hs : ∀ x, Rd.read s x = p)
    (hD : ∀ r x, D.lo r x p = (pairGrid Unit).lo r x () ∧ D.hi r x p = (pairGrid Unit).hi r x ())
    (hX : ∀ x, X.lo 0 x p = (![-9, 8] : Fin 2 → ℝ) x ∧ X.hi 0 x p = (![-8, 9] : Fin 2 → ℝ) x)
    (hA : ∀ x, A.lo 0 x p = (![-9, 8] : Fin 2 → ℝ) x ∧ A.hi 0 x p = (![-8, 9] : Fin 2 → ℝ) x)
    (hq : ∀ z, q (z, p) = pairProfile 0 (z 1) - z 0 ^ 2) (hw : w p = ![1, 0])
    {μ : C(P, ℝ)} (hμ : μ p = 1) (hBp : (B p).1 = coordinateTuple hk) :
    insertParam _ s ≫ h.map hc μ Rd hB ≫ (filtration (j + 2) (c + 2)).ι =
      Local.Sub.homOfLE (Local.part_mono ((cubeCorner_le_old (j + 1)).trans
          ((cubeOld_le_long _).trans (cubeLong_le _)))) ≫
        insertParam _ (coordinateFraming hk) ≫ pairFamilies (j + 1) (c + 1) hk := by
  let p₀ : FramingSpace (c + 2) (j + 3) := TopCat.toSSetObj₀Equiv (coordinateFraming hk)
  have hp : pairFraming (j + 1) (c + 1) p₀ = B p :=
    (orthLast_coordinateFraming hk).trans (Subtype.ext hBp.symm)
  have hgrid : ∀ (r : Fin (j + 3)) (x : Fin ((cubePairIndex (j + 1) r).len + 1)),
      (saddleGrid D X A j).lo r x p =
          (pairCubeGrid (FramingSpace (c + 1 + 1) (j + 1 + 2)) (j + 1)).lo r x p₀ ∧
        (saddleGrid D X A j).hi r x p =
          (pairCubeGrid (FramingSpace (c + 1 + 1) (j + 1 + 2)) (j + 1)).hi r x p₀ := by
    intro r x
    simp only [saddleGrid, pairCubeGrid]
    split_ifs with h₁ h₂
    · exact ⟨(hX _).1.trans (prefixGrid_side _ _ r (Nat.lt_succ_of_lt h₁) x p₀).1.symm,
        (hX _).2.trans (prefixGrid_side _ _ r (Nat.lt_succ_of_lt h₁) x p₀).2.symm⟩
    · exact ⟨(hA _).1.trans (prefixGrid_side _ _ r (by omega) x p₀).1.symm,
        (hA _).2.trans (prefixGrid_side _ _ r (by omega) x p₀).2.symm⟩
    · exact prefixGrid_congr (D' := pairGrid _) (p' := p₀) hD (j + 1) r x
  have hlow : planeVector (B p).1 (w p) = (B p).1 ⟨c, by omega⟩ := by
    simp [planeVector, hw, Fin.sum_univ_two]
    rfl
  refine NatTrans.ext (funext fun d ↦ SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun y ↦ ?_)
  let g := Rd.read ((SSet.const (X := (Local.part (cubeCorner (j + 1))).toDiagram.obj d) s).app l y)
  let g₀ := (singReading (FramingSpace (c + 1 + 1) (j + 1 + 2))).read
    ((SSet.const (X := (Local.part (cubeCorner (j + 1))).toDiagram.obj d)
      (coordinateFraming hk)).app l y)
  have hg : ∀ u, g u = p := fun u ↦ (congrArg (fun f : C(_, P) ↦ f u)
    (Rd.read_map (SimplexCategory.const l.unop ⦋0⦌ 0).op s)).trans (hs _)
  have hg₀ : ∀ u, g₀ u = p₀ := fun u ↦ rfl
  change (h.isProfileModel (B := B) y.1 y.2 hc).family
      (cornerLabel w B hc μ).continuous.continuousOn g (a := l.unop) =
    ((isBirthModel_pairFamilies (j + 1) (c + 1)
      ⟨y.1, ((cubeCorner_le_old (j + 1)).trans ((cubeOld_le_long _).trans (cubeLong_le _))) y.2⟩
      ).isProfileModel_standardFrame (pairFraming (j + 1) (c + 1)) (c + 1).succ_pos hk).family
      (framingLabel (pairFraming (j + 1) (c + 1))).continuous.continuousOn g₀ (a := l.unop)
  refine IsProfileModel.family_congr _ _ _ _ _ _ rfl (funext fun r ↦ ?_) (fun u t ↦ ?_)
    fun u t _ ↦ ?_
  · refine IntervalFamily.ext (funext fun i ↦ funext fun t ↦ ?_)
      (funext fun i ↦ funext fun t ↦ ?_)
    · exact (congrArg _ (hg t)).trans ((hgrid r _).1.trans (congrArg _ (hg₀ t)).symm)
    · exact (congrArg _ (hg t)).trans ((hgrid r _).2.trans (congrArg _ (hg₀ t)).symm)
  · rw [hg, hg₀]
    refine funext fun r ↦ ?_
    cases r using Fin.lastCases with
    | last =>
      have e₀ : timedRow (d := j + 2) (B p).1 u (Fin.last (j + 1)) =
          (B p).1 ⟨c + 1, by omega⟩ ⬝ᵥ u :=
        timedRow_apply_row (d := j + 2) _ u (by simp; omega)
      simp only [profileTimes_last, planeProfile, foldProfile, timedRows_apply, modelForm_apply,
        hp, hq, plane_timedRow]
      rw [e₀]
      simp [Fin.natAdd, modelBilin_succ _ (show c < c + 2 by omega)]
      ring
    | cast r => simp [hp]
  · rw [hg, hg₀]
    refine ⟨rfl, ?_⟩
    change framingLabel (pairFraming (j + 1) (c + 1)) (u, p₀) =
      Function.update (Generation.saddleLabel B w (u, p)) ⟨c + 1, by omega⟩
        (μ p • (B p).1 (Fin.last (c + 1)))
    funext r
    simp only [framingLabel, Generation.saddleLabel, ContinuousMap.coe_mk, hp, hμ, one_smul, hlow,
      Function.update_apply, Fin.ext_iff]
    rcases lt_trichotomy (r : ℕ) c with h' | h' | h'
    · rw [dif_pos (by omega), if_neg (by omega), dif_pos h']
    · rw [dif_pos (by omega), if_neg (by omega), dif_neg (by omega), if_pos h']
      simp [h']
    · by_cases h'' : (r : ℕ) = c + 1
      · rw [dif_pos (by omega), if_pos h'']
        exact congrArg _ (Fin.ext (by simp [h'']))
      · rw [dif_neg (by omega), if_neg h'', dif_neg (by omega), if_neg (by omega)]

end CobordismGeneral.Values
