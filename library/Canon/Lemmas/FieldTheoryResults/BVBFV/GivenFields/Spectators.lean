/-
BV pushforwards next to spectators.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Composition
import Canon.Lemmas.FieldTheoryResults.BVBFV.GivenFields.Frames
import Canon.FieldTheoryResults.BVBFV.SeriesPushforward

/-!
# BV pushforwards next to spectators

Residual fields of a part are integrated out next to spectators.  The Berezinian of the frame is
that of the frame of the part, so only the average of the functional has to be found.

## Main results

* `FieldTheoryResults.BVBFV.frameBerezinian_extendMatrix`
* `FieldTheoryResults.BVBFV.isSeriesPushforward_extendMatrix`: the BV pushforward from a frame of the part.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Classical Manifold ContDiff
open QuantisationTheory.BVBFV Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV

variable {n : ℕ} {ι ρ ρ' ρ₀ ρ₀' τ : Type} {κ : ρ₀ ⊕ τ ≃ ρ} {κ' : ρ₀' ⊕ τ ≃ ρ'}
  {A : Bool × ι × ρ₀' → Bool × ι × ρ₀ → ℝ} [Fintype ι] [Fintype ρ] [Fintype ρ'] [Fintype ρ₀]
  [Fintype ρ₀'] [Fintype τ] {deg : ρ → ℕ} {deg' : ρ' → ℕ} {m : ℕ} {de : Fin m → ℤ}
  {e f : Fin m → Bool × ι × ρ₀ → ℝ} {L : Submodule ℝ (Bool × ι × ρ₀ → ℝ)}

omit [Fintype ι] [Fintype ρ] [Fintype ρ'] [Fintype ρ₀] [Fintype ρ₀'] [Fintype τ] in
variable (κ') in
/-- The members of an extended frame, the spectators last. -/
def frameIndex (ι : Type) (m : ℕ) : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃
    ((Bool × ι × ρ₀') ⊕ Fin m ⊕ Fin m) ⊕ (Bool × ι × τ) :=
  ((splitCoordinates κ' ι).symm.sumCongr (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans (((Equiv.refl _).sumCongr (Equiv.sumComm _ _)).trans
      (Equiv.sumAssoc _ _ _).symm))

variable (κ κ') in
/-- The coordinates matched with the members of an extended frame. -/
def extendMatch (σ : (Bool × ι × ρ₀') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ₀) :
    (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ :=
  (frameIndex κ' ι m).trans ((σ.sumCongr (Equiv.refl _)).trans (splitCoordinates κ ι))

variable {σ : (Bool × ι × ρ₀') ⊕ Fin m ⊕ Fin m ≃ Bool × ι × ρ₀}
  (hτ : ∀ t, deg (κ (Sum.inr t)) = deg' (κ' (Sum.inr t)))

omit [Fintype ι] [Fintype ρ] [Fintype ρ'] [Fintype ρ₀] [Fintype ρ₀'] [Fintype τ] in
/-- The degrees of the members of an extended frame. -/
theorem frameDegree_frameIndex_symm (z : ((Bool × ι × ρ₀') ⊕ Fin m ⊕ Fin m) ⊕ (Bool × ι × τ)) :
    frameDegree deg' de ((frameIndex κ' ι m).symm z) =
      Sum.elim (frameDegree (fun r => deg' (κ' (Sum.inl r))) de)
        (coordinateDegree fun t => deg' (κ' (Sum.inr t))) z := by
  rcases z with (x | r | r) | t <;> rfl

include hτ

omit [Fintype ι] [Fintype ρ] [Fintype ρ'] [Fintype ρ₀] [Fintype ρ₀'] [Fintype τ] in
/-- The members of an extended frame are matched with coordinates of their parity. -/
theorem parity_extendMatch
    (hσ : ∀ x, Even (coordinateDegree (fun r => deg (κ (Sum.inl r))) (σ x)) ↔
      Even (frameDegree (fun r => deg' (κ' (Sum.inl r))) de x))
    (x : (Bool × ι × ρ') ⊕ Fin m ⊕ Fin m) :
    Even (coordinateDegree deg (extendMatch κ κ' σ x)) ↔ Even (frameDegree deg' de x) := by
  obtain ⟨z, rfl⟩ := (frameIndex κ' ι m).symm.surjective x
  rw [frameDegree_frameIndex_symm, extendMatch, Equiv.trans_apply, Equiv.apply_symm_apply]
  rcases z with x | ⟨b, i, t⟩
  · exact hσ x
  · exact iff_of_eq (congrArg (fun q : ℕ => Even (if b then 1 - (q : ℤ) else (q : ℤ) - 2)) (hτ t))

omit hτ [Fintype ρ] [Fintype ρ₀] in
/-- **The Berezinian of an extended frame** is that of the frame. -/
theorem frameBerezinian_extendMatrix : frameBerezinian deg' de (extendMatch κ κ' σ)
    (extendMatrix κ κ' A) (fun r => extendVector κ (e r)) (fun r => extendVector κ (f r)) =
      frameBerezinian (fun r => deg' (κ' (Sum.inl r))) de σ A e f := by
  let T := frameIndex κ' ι m
  let M₀ := Matrix.of fun z z' => Sum.elim A (Sum.elim e f) z (σ z')
  let D : ((Bool × ι × ρ₀') ⊕ Fin m ⊕ Fin m) ⊕ (Bool × ι × τ) → ℤ :=
    Sum.elim (frameDegree (fun r => deg' (κ' (Sum.inl r))) de)
        (coordinateDegree fun t => deg' (κ' (Sum.inr t)))
  have hM : (Matrix.of fun z z' => Sum.elim (extendMatrix κ κ' A)
      (Sum.elim (fun r => extendVector κ (e r)) fun r => extendVector κ (f r)) z
        (extendMatch κ κ' σ z')) = (fromBlocks M₀ 0 0 1).submatrix T T := by
    refine Matrix.ext fun z z' => ?_
    obtain ⟨z, rfl⟩ := T.symm.surjective z
    obtain ⟨z', rfl⟩ := T.symm.surjective z'
    rw [Matrix.submatrix_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Matrix.of_apply,
      extendMatch, Equiv.trans_apply, Equiv.apply_symm_apply]
    rcases z with z | t
    · have hz : Sum.elim (extendMatrix κ κ' A)
          (Sum.elim (fun r => extendVector κ (e r)) fun r => extendVector κ (f r))
            (T.symm (Sum.inl z)) = extendVector κ (Sum.elim A (Sum.elim e f) z) := by
        rcases z with x | r | r
        exacts [extendMatrix_inl x, rfl, rfl]
      rw [hz]
      rcases z' with z' | t'
      exacts [extendVector_inl _ _, extendVector_inr _ _]
    · refine (congrFun (extendMatrix_inr t) _).trans ?_
      rcases z' with z' | t'
      · simp
      · simp [Pi.single_apply, Matrix.one_apply, eq_comm]
  have hD : Sum.elim (coordinateDegree deg') (Sum.elim de fun r => -1 - de r) = D ∘ T :=
    funext fun z => by
      obtain ⟨z, rfl⟩ := T.symm.surjective z
      rw [Function.comp_apply, Equiv.apply_symm_apply]
      exact frameDegree_frameIndex_symm z
  rw [← parityBerezinian_eq_frameBerezinian, hM, hD, parityBerezinian_rename T D,
    parityBerezinian_fromBlocks_one]
  exact parityBerezinian_eq_frameBerezinian de σ A e f

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {aPart : Set N}

/-- **The BV pushforward along an embedding next to spectators**, from a frame of the part: only the
average of what is left of the functional has to be found. -/
theorem isSeriesPushforward_extendMatrix
    {F : List (compositeSpace n N ι ρ aPart deg).Point → StateRing}
    (hF : F ∈ formalFunctions (compositeSpace n N ι ρ aPart deg) StateRing)
    (hA : IsSymplecticEmbedding n (fun r => deg (κ (Sum.inl r))) (fun r => deg' (κ' (Sum.inl r))) A)
    (h : IsLagrangianFrame n (fun r => deg (κ (Sum.inl r))) A L de e f)
    (hσ : ∀ x, Even (coordinateDegree (fun r => deg (κ (Sum.inl r))) (σ x)) ↔
      Even (frameDegree (fun r => deg' (κ' (Sum.inl r))) de x))
    {q : GL (Fin m) ℝ}
    (hq : ∀ r s, q r s = koszulSign ℝ (de r) (de s) * q s r ∧ (de r + de s ≠ 0 → q r s = 0))
    {g : List ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)).Point → StateRing}
    (hg : g ∈ formalFunctions ((compositeSpace n N ι ρ' aPart deg').prod (lineSpace de)) StateRing)
    (hg₂ : ∀ r s,
      PowerSeries.coeff 0 (g [⟨Sum.inr r, (1 : ℝ)⟩, ⟨Sum.inr s, (1 : ℝ)⟩]) = 0)
    (hFg : (frameMap n aPart deg deg' (extendMatrix κ κ' A) de fun r => extendVector κ (e r)).comap
      F = mul (exponential _ (quadraticExponent_nil de q _)) g)
    {z : ℂ} {d : ℤ} {p : ℕ}
    (hz : ∀ ħ : ℝ, 0 < ħ → gaussianIntegral de q ħ *
      Real.sqrt (frameBerezinian (fun r => deg' (κ' (Sum.inl r))) de σ A e f) =
        z * (ħ : ℂ) ^ d * (Real.sqrt ħ : ℂ) ^ p)
    {Ψ : List (compositeSpace n N ι ρ' aPart deg').Point → StateRing}
    (hΨ : ∀ l, IsValueAtHbar (expectationValue de q _ g l) (Ψ l)) :
    IsSeriesPushforward n aPart deg deg' (extendMatrix κ κ' A) (L.map (extendVector κ)) F
      (PowerSeries.C (hbarMonomial z d) • Ψ) p :=
  ⟨hF, isSymplecticEmbedding_extendMatrix hτ hA, m, de, _, _, extendMatch κ κ' σ, q, g, z, d, Ψ,
    isLagrangianFrame_extendMatrix h, parity_extendMatch hτ hσ, hq, hg, hg₂, hFg,
    fun ħ hħ => by rw [frameBerezinian_extendMatrix]; exact hz ħ hħ, hΨ, rfl⟩

end FieldTheoryResults.BVBFV
