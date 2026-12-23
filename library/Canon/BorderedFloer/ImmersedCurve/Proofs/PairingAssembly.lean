/-
The pairing theorem for immersed curves from the properties of bordered Floer homology it needs.
-/
import Canon.BorderedFloer.ImmersedCurve.Proofs.Isotopy
import Canon.Bridge.Proofs.BorderedFloer.CurveFloer.Position
import Canon.HeegaardFloer.Hat
import Canon.Lemmas.BorderedFloer.CurvePairing.Reflection
import Canon.Lemmas.BorderedFloer.CurvePairing.ContragredientInvariance
import Canon.Lemmas.BorderedFloer.CurvePosition.Positions
import Canon.Lemmas.BorderedFloer.CurveUniqueness.EquivalenceClass

/-!
# The pairing theorem, assembled

The gluing map seen across the reflection `w ↦ (-w).swap` is a change of parametrisation `T` of
the second torus, and for it the two manifolds are glued by the exchange of the axes.  The curves
of the second manifold in that parametrisation are the curves of its invariant, so their
reflected words give the type D structure of the images.  So the theorem follows once the hat
homology of the glued manifold is known to be the homology of morphisms between that structure,
with contragredient local systems, and `CFD` of the first manifold.

## Main statements

* `BorderedFloer.exists_changeAcross`: the change of parametrisation across the reflection.
* `BorderedFloer.exists_isAdmissiblePair_and_isHatHomology_of_pairing`: the pairing theorem from
  existence, uniqueness, extendability and twists of `CFD` and the pairing with morphisms.
-/

noncomputable section

namespace BorderedFloer

open PuncturedTorus CurveUniqueness CurvePairing CurveTwist

/-- A change of parametrisation seen across the reflection is a change of parametrisation. -/
theorem exists_changeAcross {H : ℝ × ℝ ≃ₜ ℝ × ℝ} (hH : IsTorusChange H) :
    ∃ T : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange T ∧ ∀ x, H (-x).swap = (-T.symm x).swap := by
  let K : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.neg (ℝ × ℝ)).trans (Homeomorph.prodComm ℝ ℝ)
  have hK : ∀ x, K x = (-x).swap := fun _ => rfl
  have hKK : ∀ x, K (K x) = x := fun x => by simp [hK]
  refine ⟨(K.trans H.symm).trans K, ?_, fun x => ?_⟩
  · obtain ⟨h0, a, b, c, d, hdet, h⟩ := isTorusChange_symm hH
    refine ⟨by simp [hK, h0], d, c, b, a, by linear_combination hdet, fun x i j => ?_⟩
    simp only [Homeomorph.trans_apply, hK, negSwap_add_latticePoint, h]
    congr 1
    ext <;> simp [latticePoint]
  · have hKs : ∀ y, K.symm y = K y := fun y => K.symm_apply_eq.2 (hKK y).symm
    simp only [Homeomorph.symm_trans_apply, hKs, Homeomorph.symm_symm]
    rw [← hK, ← hK, hKK]

/-- **The pairing theorem for immersed curves**, from the existence, uniqueness, extendability and
twists of `CFD` of the second manifold and the pairing of two manifolds glued by the exchange of
the axes with the morphisms of type D structures.  The collections `B₁` and `B₂` are pulled tight
representatives of the invariants `C₁` and `C₂`. -/
theorem exists_isAdmissiblePair_and_isHatHomology_of_pairing
    {M₁ : Type*} [TopologicalSpace M₁] [T2Space M₁] {bd₁ : Set M₁}
    {M₂ : Type*} [TopologicalSpace M₂] [T2Space M₂] {bd₂ : Set M₂}
    {φ₁ : ℝ × ℝ → M₁} {φ₂ : ℝ × ℝ → M₂} {r₁ r₂ n₁ n₀ : ℕ} {C₁ B₁ : Fin r₁ → DecoratedCurve}
    {C₂ B₂ : Fin r₂ → DecoratedCurve} {N₁ : TypeD (Fin n₁)} {N₀ : TypeD (Fin n₀)}
    (hred₁ : IsReducedCollection C₁) (hB₁ : IsReducedCollection B₁)
    (hCB₁ : ∀ c, (B₁ c).IsPulledTight ∧ DecoratedCurve.IsEquivalent {C₁ c} {B₁ c})
    (hN₁ : IsCFD bd₁ φ₁ N₁) (hNB₁ : IsTypeDOfCurves N₁ B₁ (Homeomorph.refl (ℝ × ℝ)))
    (hred₂ : IsReducedCollection C₂) (hB₂ : IsReducedCollection B₂)
    (hCB₂ : ∀ c, (B₂ c).IsPulledTight ∧ DecoratedCurve.IsEquivalent {C₂ c} {B₂ c})
    (hN₀ : IsCFD bd₂ φ₂ N₀) (hNB₂ : IsTypeDOfCurves N₀ B₂ (Homeomorph.refl (ℝ × ℝ)))
    {Y : Type*} [TopologicalSpace Y] [T2Space Y] (H : ℝ × ℝ ≃ₜ ℝ × ℝ) (hH : IsTorusChange H)
    (hex : ∀ K : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange K →
      ∃ (n : ℕ) (N : TypeD (Fin n)), IsCFD bd₂ (φ₂ ∘ K) N)
    (huniq : ∀ K : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange K → ∀ (n n' : ℕ) (N : TypeD (Fin n))
      (N' : TypeD (Fin n')), IsCFD bd₂ (φ₂ ∘ K) N → IsCFD bd₂ (φ₂ ∘ K) N' →
        N.IsHomotopyEquivalent N')
    (hext : ∀ K : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange K →
      ∀ (n : ℕ) (N : TypeD (Fin n)), IsCFD bd₂ (φ₂ ∘ K) N → N.IsExtendable)
    (htwist : ∀ (φ : ℝ × ℝ → M₂) (T : ℝ × ℝ ≃ₜ ℝ × ℝ), IsTorusChange T →
      (∀ p, T (latticePoint p) = latticePoint (p.1, p.2 - p.1)) →
        ∀ (n n' : ℕ) (N : TypeD (Fin n)) (N' : TypeD (Fin n')), IsCFD bd₂ φ N →
          IsCFD bd₂ (φ ∘ T.symm) N' → N'.IsHomotopyEquivalent (twist N))
    (hpair : ∀ T : ℝ × ℝ ≃ₜ ℝ × ℝ, IsTorusChange T → (∀ x, H (-x).swap = (-T.symm x).swap) →
      ∀ (n₁ n₂ : ℕ) (N₁ : TypeD (Fin n₁)) (N₂ : TypeD (Fin n₂)), IsCFD bd₁ φ₁ N₁ →
        IsCFD bd₂ (φ₂ ∘ T) N₂ → ∀ (r : ℕ) (k rk : Fin r → ℕ) (w : ∀ c, Fin (k c + 1) → ZMod 4)
          (hw : ∀ c, IsReducedWord (w c)) (Φ : ∀ c, GL (Fin (rk c)) (ZMod 2)),
            N₂.IsHomotopyEquivalent (wordTypeD w hw Φ) →
              HeegaardFloer.IsHatHomology Y (homology (morphismDiff
                (wordTypeD (fun c i => 3 - w c i) (fun c => isReducedWord_three_sub (hw c))
                  fun c => transposeUnit (Φ c)⁻¹) N₁))) :
    (∃ (D₁ : Fin r₁ → DecoratedCurve) (D₂ : Fin r₂ → DecoratedCurve),
      (∀ c, (C₁ c).IsImage id (D₁ c)) ∧ (∀ c, (C₂ c).IsImage (fun w => H (-w).swap) (D₂ c)) ∧
        IsAdmissiblePair D₁ D₂) ∧
    ∀ (D₁ : Fin r₁ → DecoratedCurve) (D₂ : Fin r₂ → DecoratedCurve),
      ∀ (hD₁ : ∀ c, (C₁ c).IsImage id (D₁ c))
        (hD₂ : ∀ c, (C₂ c).IsImage (fun w => H (-w).swap) (D₂ c)) (h : IsAdmissiblePair D₁ D₂),
          HeegaardFloer.IsHatHomology Y (floerHomology D₁ D₂ h hD₁ hD₂) := by
  have hper₁ : ∀ c, ¬ (C₁ c).IsProperPower := fun c =>
    CurvePosition.not_isProperPower_of_isEquivalent (hred₁.1 c) (hCB₁ c).2 (hCB₁ c).1
  have hper₂ : ∀ c, ¬ (C₂ c).IsProperPower := fun c =>
    CurvePosition.not_isProperPower_of_isEquivalent (hred₂.1 c) (hCB₂ c).2 (hCB₂ c).1
  refine ⟨CurvePosition.exists_isAdmissiblePair_images hper₁ hper₂ hH,
    fun D₁ D₂ hD₁ hD₂ h => ?_⟩
  have hD₁N : IsTypeDOfCurves N₁ D₁ (Homeomorph.refl (ℝ × ℝ)) := isTypeDOfCurves_of_isImage hD₁
    (isTypeDOfCurves_of_isEquivalent
      (CurvePosition.not_isProperPower_of_isReducedCollection hB₁ fun c => (hCB₁ c).1) hper₁
      (fun c => Relation.EqvGen.symm _ _ (hCB₁ c).2) hNB₁)
  obtain ⟨T, hT, hacross⟩ := exists_changeAcross hH
  obtain ⟨n₂, N₂, hN₂⟩ := hex T hT
  have hrefl : IsTorusChange (Homeomorph.refl (ℝ × ℝ)) :=
    ⟨rfl, 1, 0, 0, 1, by norm_num, fun x i j => by simp⟩
  have hall : HasCurves bd₂ φ₂ B₂ T := hasCurves_of_twist hex
    (fun _ H' hH hH' e n n' N N' hN hN' =>
      huniq H' hH' n n' N N' (isCFD_comp_torusChange hH hH' e hN) hN')
    hext (fun K T' _ hT' hlat n n' N N' hN hN' => htwist (φ₂ ∘ K) T' hT' hlat n n' N N' hN hN')
    (fun K T' _ hT' hlat n n' N N' hN hN' =>
      LoopExchange.isHomotopyEquivalent_twistDual_of_twist htwist hT' hlat hN hN')
    (CurvePosition.not_isProperPower_of_isReducedCollection hB₂ fun c => (hCB₂ c).1)
    (pairwise_not_isParallel hB₂ fun c => (hCB₂ c).1)
    (fun n N hN => isTypeDOfCurves_of_isHomotopyEquivalent
      (huniq _ hrefl n n₀ N N₀ hN (by simpa using hN₀)) hNB₂) hT
  have hC₂N : IsTypeDOfCurves N₂ C₂ T := isTypeDOfCurves_of_isEquivalent
    (CurvePosition.not_isProperPower_of_isReducedCollection hB₂ fun c => (hCB₂ c).1) hper₂
    (fun c => Relation.EqvGen.symm _ _ (hCB₂ c).2) (hall n₂ N₂ hN₂)
  obtain ⟨k, w, hw, hword, heq⟩ := exists_wordTypeD hC₂N
  have hD₂N := isTypeDOfCurves_reflected_words hacross (fun c => isImage_contragredient (hD₂ c))
    (C := fun c => contragredient (C₂ c)) hw hword
  obtain ⟨g, U₁, U₂, a, b, z, m, edge, circ, P, hdiag, hcode, hfaces, hadm, ⟨e⟩⟩ :=
    hpair T hT hacross n₁ n₂ N₁ N₂ hN₁ hN₂ r₂ k _ w hw _ heq
  refine ⟨g, U₁, U₂, a, b, z, m, edge, circ, P, hdiag, hcode, hfaces, hadm, ?_⟩
  have hfin : FiniteDimensional (ZMod 2)
      (floerHomology D₁ D₂ h hD₁ hD₂) := by
    have : ∀ i : Fin r₁ × Fin r₂, Finite (intersectionParameters (D₁ i.1).curve (D₂ i.2).curve) :=
      fun i => (finite_intersectionParameters (D₁ i.1).isImmersed (D₂ i.2).isImmersed
        (h i.1 i.2).1).to_subtype
    exact Module.Finite.quotient _ ((LinearMap.range (floerDifferential D₁ D₂ h)).submoduleOf
      (LinearMap.ker (floerDifferential D₁ D₂ h)))
  refine ⟨(LinearEquiv.ofFinrankEq _ _ ?_).trans e⟩
  exact finrank_floerHomology_swap_eq_morphisms
    (fun c c' _ hc hc' htr hann L =>
      CurveFloer.hasClassHomology_of_isPulledTight c c' hc hc' htr hann L)
    (fun c => (hD₁ c).1) (fun c => (hD₂ c).1) h hD₁N hD₂N

end BorderedFloer
