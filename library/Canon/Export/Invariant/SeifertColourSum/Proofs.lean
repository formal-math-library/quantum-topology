/-
The Kirby-colour evaluation of a surgery link of Seifert type.
-/
import Canon.Bridge.Proofs.Export.Invariant.SeifertBraid
import Canon.Export.Invariant.SeifertColourSum.Statements

/-!
# Proof of the evaluation of the surgery link of Seifert type

The surgery braid is spelled by the word of the older model, whose weighted sum of traces is
known for a splitting family.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits

universe w v u

namespace Export

/-- The weighted sum over the colourings of the surgery link of Seifert type.

Route: the older `sum_lineTrace_seifertPieces`, translated by `Export.sum_ribbonTrace_seifertWord`;
the braid is matched by `Export.mk_seifertWord` and the Hopf-link numbers are read by `TensorCat.endScalar_smul_id`. The field need not be algebraically closed. -/
theorem sum_colouredClosureValue_seifertSurgeryBraid_proved (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C]
    [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C) (hmod : TensorCat.IsModular k θ) {ι : Type*}
    [Fintype ι] (J : ι → C) [HasBiproduct J]
    (hJ : CategoryTheory.IsSimpleSplittingFamily k J) (τ : ι → k) (S : ι → ι → k)
    (hS : ∀ b a, TensorCat.sPairing θ (J b) (J a) = S b a • 𝟙 (𝟙_ C))
    (G : List ℤ → ι → k) (hnil : ∀ b, G [] b = TensorCat.ribbonScalarDim k θ (J b))
    (hcons : ∀ c cs b, G (c :: cs) b = ∑ a, τ a ^ c * S b a * G cs a)
    (cs : List (List ℤ)) (h : ℕ) :
    ∑ g : Fin (1 + cs.flatten.length + 2 * h) → ι,
        (∏ p, TensorCat.ribbonScalarDim k θ (J (g p)) *
            τ (g p) ^ seifertSurgeryFraming cs h 0 p) *
          colouredClosureValue k θ J (seifertSurgeryBraid cs h) g =
      ∑ b, TensorCat.ribbonScalarDim k θ (J b) ^ 2 *
        ((∑ a, TensorCat.ribbonScalarDim k θ (J a) ^ 2) /
          TensorCat.ribbonScalarDim k θ (J b)) ^ (2 * h) *
        (cs.map fun c => G c b / TensorCat.ribbonScalarDim k θ (J b)).prod := by
  have hF : TensorCat.IsFusion k C := hmod.1.1
  have hid : 𝟙 (𝟙_ C) ≠ 0 := TensorCat.id_ne_zero_of_bijective_algebraMap hF.unit_end
  have hcons' : ∀ c cs b, G (c :: cs) b =
      ∑ a, τ a ^ c * TensorCat.endScalar k (TensorCat.sPairing θ (J b) (J a)) * G cs a := by
    intro c cs b
    rw [hcons]
    simp only [hS, TensorCat.endScalar_smul_id k hid]
  refine Eq.trans ?_ (sum_ribbonTrace_seifertWord hmod hJ.2 τ G hnil hcons' cs h)
  rw [mk_seifertWord]
  rfl

end Export
