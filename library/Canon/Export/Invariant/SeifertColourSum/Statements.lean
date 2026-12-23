import Canon.Export.Invariant.ColouredClosureValue
import Canon.Export.Invariant.SeifertSurgeryBraid
import Canon.TensorCat.Modular
import Canon.TensorCat.SplittingFamily

/-!
# The Kirby-colour evaluation of a surgery link of Seifert type

The weighted sum over the colourings of the strands of the surgery link of Seifert type is a sum
over the colour of the central unknot of a product of the values of the legs and of the handles.
-/

noncomputable section

universe w v u

namespace Export

open CategoryTheory MonoidalCategory Limits

/-- **The Kirby-colour evaluation of a surgery link of Seifert type.** Let `θ` be the twist of a
semisimple ribbon category over a field `k`, let `J` be a finite splitting family of simple
objects, `d a` their quantum dimensions, `S b a` the Hopf-link invariant of `J b` and `J a`,
`D² = ∑ a, d a ^ 2` and `τ` any scalars. Let `G [] b = d b` and
`G (c :: cs) b = ∑ a, τ a ^ c * S b a * G cs a`. For the surgery link of Seifert type with the
legs `cs` and `h` handles the sum over all colourings `g` of the strands of
`∏ p, d (g p) * τ (g p) ^ f p`, `f` the framings, times the value of the coloured link is
`∑ b, d b ^ 2 * (D² / d b) ^ (2 * h) * ∏ c ∈ cs, G c b / d b`.

Catalogue: qt-thm-w-export-sum-linetrace-piecesword-seifertpieces
Convention: the category is modular, which the handle factor D²/d b needs (symmetric braiding gives D⁴ d b); the direct sum of the family exists; the link is evaluated as the closure of its braid, the framings entering only through the powers of τ; a negative power of a zero scalar is read as 0. -/
theorem sum_colouredClosureValue_seifertSurgeryBraid (k : Type w) [Field k] {C : Type u}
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
  sorry

end Export
