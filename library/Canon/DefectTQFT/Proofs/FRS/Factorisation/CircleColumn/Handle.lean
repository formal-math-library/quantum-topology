/-
The squares across the glued discs in the coordinates of the new tube.
-/
import Canon.DefectTQFT.Proofs.FRS.Factorisation.Absorption.Defs
import Canon.DefectTQFT.Proofs.FRS.Factorisation.CircleColumn.Tube
import Canon.Lemmas.DefectTQFT.FRS.FoldedData

/-!
# The handles in the new tube

Where the collar of a filling of the cut sheet stands vertically over the caps, the fold reads the
signed collar of the pair `0` about the angle `π / 2` of the new core, the angle rising with the
depth, and that of the pair `1` about `3 π / 2`, the angle falling.

## Main results

* `DefectTQFT.FRS.CircleColumn.foldGlue_signedCollar`: the signed collars.
* `DefectTQFT.FRS.CircleColumn.foldGlue_absorbedSquare`: the squares.
-/

open CategoryTheory MonoidalCategory Set Filter Function DGGPR RibbonGraphB
open scoped ContDiff Manifold Topology

noncomputable section

universe w v u

namespace DefectTQFT.FRS.CircleColumn

open CircleFold

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ × ℝ → X.carrier} {r : ℝ} {i j i' j' : C} {φ : bulkFields k A i j}
  {φ' : bulkFields k A i' j'} {Y : CircleCut X f r i j i' j' φ φ'} {D : Double X}
  {D' : Double Y.sheet}
  {W : BordismB (DecoratedSurface.empty (C := C)).surface D.surface.surface}
  {eX : W.carrier → X.carrier × ℝ} {τ : Circle × ℂ → W.carrier} {S : RT.TubeSurgery W τ}
  {M : DecoratedCobordism DecoratedSurface.empty D'.surface}
  {eY : M.toBordismB.carrier → Y.sheet.carrier × ℝ}
  {θ : 𝟭 C ≅ 𝟭 C} {e₁ : i ≅ i'ᘁ} {e₂ : j ≅ j'ᘁ}
  {P : ArcPairs D'.surface} {glue : D'.surface.surface.carrier → D.surface.surface.carrier}

/-- The angle of the new core at the signed depth `σ` of the pair `n`. -/
def handleAngle (n : ℕ) (σ : ℝ) : ℝ :=
  if n = 0 then Real.pi / 2 + Real.pi * σ / 2 else 3 * Real.pi / 2 - Real.pi * σ / 2

/-- **The signed collars of the pairs in the new tube.** -/
theorem foldGlue_signedCollar (hf : IsCircleCollar X f r) (he : D.IsConnectingManifold W eX)
    (hτ : ∀ p, eX (τ p) = circlePoint f r D.height p) (hH : Y.IsFoldedData θ e₁ e₂ D D' P glue)
    {d : ℝ}
    (hv : ∀ σ ∈ Icc 0 d, ∀ y, (∃ b, ∃ p ∈ hemisphere b, (D'.incl y).1 = Y.cap b p) →
      eY (M.toBordismB.outCollar (Manifold.halfLineMk σ, y)) =
        ((D'.incl y).1, (1 - σ) * (D'.incl y).2))
    (n : Fin P.num) {σ : ℝ} (hσ : |σ| ≤ d) (hσ1 : |σ| ≤ 1) {w : EuclideanSpace ℝ (Fin 2)}
    (hw : w 0 ^ 2 + w 1 ^ 2 ≤ 3 / 4) :
    foldGlue Y D D' eX S eY (P.signedCollar M n (σ, w)) =
      S.newTube (Circle.exp (handleAngle n σ),
        ((w 0 : ℂ) + (((if (n : ℕ) = 0 then 1 else -1) * w 1 : ℝ) : ℂ) * Complex.I) / 16) := by
  obtain ⟨h, hcap, -⟩ := hH
  have hwb := mem_ball_of_sq_add_sq_lt_one (lt_of_le_of_lt hw (by norm_num : (3 / 4 : ℝ) < 1))
  obtain ⟨b, hb, hbσ⟩ : ∃ b, b = decide (0 ≤ σ) ∧ (b = true → |σ| = σ) ∧
      (b = false → |σ| = -σ) := ⟨_, rfl, fun hb => abs_of_nonneg (of_decide_eq_true hb),
    fun hb => abs_of_neg (not_le.1 (of_decide_eq_false hb))⟩
  have hp : capPoint b w ∈ hemisphere b := (capPoint_mem hwb).1
  obtain ⟨h0, h1⟩ := hcap b _ hp
  have hpi : Circle.exp Real.pi = Circle.exp (-Real.pi) :=
    Circle.exp_eq_exp.2 ⟨1, by push_cast; ring⟩
  have hn : n = Fin.cast h.symm 0 ∨ n = Fin.cast h.symm 1 := by
    rcases n with ⟨n, hn⟩
    rcases n with _ | _ | n
    exacts [Or.inl rfl, Or.inr rfl, absurd hn (by omega)]
  rw [ArcPairs.signedCollar, ← hb, ArcPairs.capCoord]
  rcases hn with rfl | rfl
  · refine (foldGlue_capDisc hf he hτ (b := b) (v := w) hw (u := 1 - |σ|)
      ⟨by linarith, by linarith [abs_nonneg σ]⟩ ?_).trans ?_
    · rw [hv _ ⟨abs_nonneg σ, hσ⟩ _ ⟨b, _, hp, congrArg Prod.fst h0⟩, h0]
      rfl
    · refine congrArg S.newTube (Prod.ext ?_ (by simp))
      simp only [axisTurn, handleAngle, Fin.val_cast, Fin.val_zero, if_true]
      cases b
      · rw [hbσ.2 rfl]
        exact congrArg Circle.exp (by simp; ring)
      · rw [hbσ.1 rfl]
        exact congrArg Circle.exp (by simp; ring)
  · have hv0 : (!₂[w 0, -w 1] : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 +
        (!₂[w 0, -w 1] : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 ≤ 3 / 4 := by simpa using hw
    have hm : Y.cap b ((capPoint b w).1, -(capPoint b w).2.1, (capPoint b w).2.2) =
        Y.capDisc b !₂[w 0, -w 1] := by
      simp [CircleCut.capDisc, capPoint]
    refine (foldGlue_capDisc hf he hτ (b := b) (v := !₂[w 0, -w 1]) hv0 (u := -(1 - |σ|))
      ⟨by linarith [abs_nonneg σ], by linarith⟩ ?_).trans ?_
    · rw [hv _ ⟨abs_nonneg σ, hσ⟩ _ ⟨b, ((capPoint b w).1, -(capPoint b w).2.1,
          (capPoint b w).2.2), ⟨by simpa [roundSphere] using hp.1, hp.2⟩, congrArg Prod.fst h1⟩,
        h1, hm]
      simp only [mul_neg, neg_mul]
    · refine congrArg S.newTube (Prod.ext ?_ (by simp))
      simp only [axisTurn, handleAngle, Fin.val_cast, Fin.val_one, one_ne_zero, if_false]
      refine Circle.exp_eq_exp.2 ?_
      cases b
      · rw [hbσ.2 rfl]
        exact ⟨-1, by simp; ring⟩
      · rw [hbσ.1 rfl]
        exact ⟨0, by simp; ring⟩

/-- **The squares across the glued discs in the new tube.** -/
theorem foldGlue_absorbedSquare (hf : IsCircleCollar X f r) (he : D.IsConnectingManifold W eX)
    (hτ : ∀ p, eX (τ p) = circlePoint f r D.height p) (hH : Y.IsFoldedData θ e₁ e₂ D D' P glue)
    {d : ℝ}
    (hv : ∀ σ ∈ Icc 0 d, ∀ y, (∃ b, ∃ p ∈ hemisphere b, (D'.incl y).1 = Y.cap b p) →
      eY (M.toBordismB.outCollar (Manifold.halfLineMk σ, y)) =
        ((D'.incl y).1, (1 - σ) * (D'.incl y).2))
    (n : Fin P.num) {s δ : ℝ} (hs : 0 ≤ s) (hsd : s ≤ d) (hs1 : s ≤ 1) (hδ : δ ∈ Icc (0 : ℝ) 1)
    (q : unitSquare) :
    P.absorbedSquare M (foldGlue Y D D' eX S eY) s δ n q =
      S.newTube (Circle.exp (handleAngle n (s * (2 * (q : ℝ × ℝ).2 - 1))),
        ((δ * ((q : ℝ × ℝ).1 - 1 / 2) / 16 : ℝ) : ℂ)) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := q.2
  have hσ : |s * (2 * (q : ℝ × ℝ).2 - 1)| ≤ s := abs_le.2 ⟨by nlinarith, by nlinarith⟩
  obtain ⟨e0, e1⟩ := meridianPt_apply (δ * ((q : ℝ × ℝ).1 - 1 / 2))
  have hw : |δ * ((q : ℝ × ℝ).1 - 1 / 2)| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hδ.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hδ.2).trans
      (abs_le.2 ⟨by linarith, by linarith⟩)
  refine (foldGlue_signedCollar hf he hτ hH hv n (hσ.trans hsd) (hσ.trans hs1)
    (by rw [e0, e1]; nlinarith [abs_le.1 hw, sq_abs (δ * ((q : ℝ × ℝ).1 - 1 / 2))])).trans ?_
  rw [e0, e1]
  simp

end DefectTQFT.FRS.CircleColumn

end
