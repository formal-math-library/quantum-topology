/-
Loops of positive matrices of even parity.
-/
import Canon.Bridge.Proofs.Spin.ClosedCurve
import Canon.Lemmas.FundamentalGroup.FreeLoop
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.FrameGroup

/-!
# Loops of positive matrices of even parity

The fundamental group of the orthonormal pairs injects into the integers modulo two, so a closed
curve of positive three by three matrices of even parity is null-homotopic.

## Main results

* `Canon.SpinBall.nullhomotopic_of_matrixParity_eq_zero`
-/

noncomputable section

open Function CategoryTheory

namespace Canon.SpinBall

/-- The monodromy of the double cover is injective on the loops at the base pair. -/
theorem loopParity_injective : Injective loopParity := by
  refine (injective_iff_map_eq_one _).2 fun g hg => ?_
  have hd : Injective deckBit := (injective_iff_map_eq_one _).2 fun a ha => by
    rcases ProjectiveSpaceThree.eq_one_or_eq_neg_one a with rfl | rfl
    · rfl
    · simp [deckBit] at ha
      exact ha
  exact isQuotientCoveringMap_pairMap.fundamentalGroupToMulOpposite_injective baseLift
    (MulOpposite.unop_injective (hd (hg.trans (map_one loopParity).symm)))

/-- A closed curve of pairs of even parity is null-homotopic. -/
theorem nullhomotopic_of_parity_eq_zero (c : C(Circle, Pair))
    (h : parity (closedCurveClass c) = 0) : c.Nullhomotopic := by
  obtain ⟨g, hg⟩ := FundamentalGroup.exists_representsLoop basePair c
  have e : (Hurewicz.hurewiczIso basePair).inv.hom (closedCurveClass c) = abelianizedClass g := by
    rw [closedCurveClass_eq_loopClassHom hg, ← toHomology_eq_loopClass]
    exact LinearMap.congr_fun
      (congrArg ModuleCat.Hom.hom (Hurewicz.hurewiczIso basePair).hom_inv_id) (abelianizedClass g)
  have h' : loopParity g = 1 := by
    have h1 : parity (closedCurveClass c) = Multiplicative.toAdd (loopParity g) := by
      show (MonoidHom.toAdditiveLeft (Abelianization.lift loopParity))
        ((Hurewicz.hurewiczIso basePair).inv.hom (closedCurveClass c)) = _
      rw [e]
      rfl
    rw [h] at h1
    exact h1.symm
  obtain rfl : g = 1 := loopParity_injective (h'.trans (map_one _).symm)
  obtain ⟨q, hq⟩ := hg
  exact (FundamentalGroup.circleLoop_homotopic_refl_iff c).1
    (Path.Homotopic.Quotient.eq.1 ((map_one _).symm.trans hq).symm)

/-- **A closed curve of positive matrices of even parity is null-homotopic.** -/
theorem nullhomotopic_of_matrixParity_eq_zero (A : C(Circle, PosMatrix))
    (h : matrixParity (closedCurveClass A) = 0) : A.Nullhomotopic := by
  obtain ⟨p, hp⟩ := nullhomotopic_of_parity_eq_zero (rowPair.comp A) (by
    rwa [← singularHomologyMap_closedCurveClass])
  refine ⟨pairMatrix p, ?_⟩
  have h1 : A.Homotopic ((pairMatrix.comp rowPair).comp A) :=
    ContinuousMap.Homotopic.comp (⟨matrixHomotopy⟩ : (ContinuousMap.id PosMatrix).Homotopic _)
      (ContinuousMap.Homotopic.refl A)
  exact h1.trans ((ContinuousMap.Homotopic.refl pairMatrix).comp hp)

end Canon.SpinBall

end
