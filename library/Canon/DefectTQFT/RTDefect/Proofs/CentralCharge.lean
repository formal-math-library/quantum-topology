/-
One central charge in a family of Witt equivalent modular categories.
-/
import Canon.DefectTQFT.Walls.WittEquivalence
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.TensorCat.DeligneGaussSum
import Canon.Lemmas.TensorCat.ModularRep
import Canon.Lemmas.TensorCat.RevBraided
import Canon.Lemmas.TensorCat.SphericalDimNeZero

/-!
# One central charge in a family of Witt equivalent modular categories

Both Gauss sums of the Drinfeld centre of a spherical fusion category are its dimension, so if
the centre is `C ⊠ D^rev` then `τ⁺(C) τ⁻(D) = τ⁻(C) τ⁺(D)`.  The squares of `τ⁺/D`, for any
square roots `D` of the dimensions, then agree, and signs of the roots give one value of `τ⁺/D`.
Only the Gauss sums of centres and of Deligne products are used, no category of local modules.

## Main statements

* `FurtherNotions.CentralCharge.exists_signs`: the signs.
-/

open CategoryTheory MonoidalCategory TensorCat DefectTQFT

noncomputable section

universe w v u u' u''

namespace FurtherNotions.CentralCharge

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]

/-- If the centre of a spherical fusion category is `C ⊠ D^rev` as a ribbon category then
`τ⁺(C) τ⁻(D) = τ⁻(C) τ⁺(D)`. -/
theorem gaussSum_mul_eq {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
    [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}
    {D : Type u'} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
    [BraidedCategory D] [RightRigidCategory D] {θ' : 𝟭 D ≅ 𝟭 D}
    (hC : IsPremodular k θ) (hD : IsPremodular k θ')
    {S : Type u''} [Category.{v} S] [Preadditive S] [Linear k S] [MonoidalCategory S]
    [RigidCategory S] [PivotalCategoryB S] (h : IsRibbonWittTrivialisation k θ θ' S) :
    gaussSum k θ 1 * gaussSum k θ' (-1) = gaussSum k θ (-1) * gaussSum k θ' 1 := by
  obtain ⟨_, P, L, G, _, hI, hG, hb, ht⟩ := h
  have hS : IsFusion k S := inferInstance
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := S)
  have := IsMultitensor.monoidalLinear (k := k) (C := S)
  obtain rfl : P = DrinfeldCenter.instPreadditive := hI.preadditive_eq
  obtain rfl : L = DrinfeldCenter.instLinear k := hI.linear_eq
  have hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass S => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero k
  let T : C × RevBraided D ⥤ DrinfeldCenter S := G
  let _ : T.Monoidal := ‹G.Monoidal›
  have key := fun ε => gaussSum_eq_mul_of_isDeligneProduct (T := T) (θ' := RevBraided.twist θ')
    hC (RevBraided.isPremodular_twist_iff.2 hD) (DrinfeldCenter.isModular_pivotalTwist k hS hdim).1
    hG hb ht ε
  have h₁ := key 1
  have h₂ := key (-1)
  rw [DrinfeldCenter.gaussSum_pivotalTwist_one k hS hdim, RevBraided.gaussSum_twist] at h₁
  rw [DrinfeldCenter.gaussSum_pivotalTwist_neg_one k hS hdim, RevBraided.gaussSum_twist,
    neg_neg] at h₂
  exact h₁.symm.trans h₂

variable {ι : Type u'} {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
  [∀ i, Linear k (C i)] [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)]
  [∀ i, RightRigidCategory (C i)]

/-- For modular categories, any two different ones of which are ribbon Witt equivalent, and square
roots `D₀` of their dimensions there are signs `s` with one value of `τ⁺/(s D₀)`. -/
theorem exists_signs (θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)) (hθ : ∀ i, IsModular k (θ i))
    (hWitt : ∀ i j, i ≠ j → ∃ (S : Type u) (_ : Category.{v} S) (_ : Preadditive S)
      (_ : Linear k S) (_ : MonoidalCategory S) (_ : RigidCategory S) (_ : PivotalCategoryB S),
      IsRibbonWittTrivialisation k (θ i) (θ j) S)
    (D₀ : ι → k) (hD₀ : ∀ i, D₀ i ^ 2 = premodularDim k (θ i)) :
    ∃ s : ι → ℤˣ, ∀ i j, gaussSum k (θ i) 1 / (((s i : ℤ) : k) * D₀ i) =
      gaussSum k (θ j) 1 / (((s j : ℤ) : k) * D₀ j) := by
  classical
  obtain h₀ | ⟨⟨o⟩⟩ := isEmpty_or_nonempty ι
  · exact ⟨1, fun i => isEmptyElim i⟩
  have hne i : gaussSum k (θ i) 1 * gaussSum k (θ i) (-1) ≠ 0 := by
    have := (hθ i).2.1
    cases nonempty_fintype (SimpleClass (C i))
    exact (hθ i).gaussSum_mul_gaussSum k ▸ ((hθ i).isUnit_premodularDim k).ne_zero
  have hsq i : (gaussSum k (θ i) 1 / D₀ i) ^ 2 = (gaussSum k (θ o) 1 / D₀ o) ^ 2 := by
    obtain rfl | hio := eq_or_ne i o
    · rfl
    obtain ⟨S, _, _, _, _, _, _, hS⟩ := hWitt i o hio
    rw [div_pow, div_pow, hD₀, hD₀, ← (hθ i).gaussSum_mul_gaussSum k,
      ← (hθ o).gaussSum_mul_gaussSum k, div_eq_div_iff (hne i) (hne o)]
    linear_combination gaussSum k (θ i) 1 * gaussSum k (θ o) 1 *
      gaussSum_mul_eq (hθ i).1 (hθ o).1 hS
  let s i : ℤˣ := if gaussSum k (θ i) 1 / D₀ i = gaussSum k (θ o) 1 / D₀ o then 1 else -1
  have hs i : gaussSum k (θ i) 1 / (((s i : ℤ) : k) * D₀ i) = gaussSum k (θ o) 1 / D₀ o := by
    by_cases h : gaussSum k (θ i) 1 / D₀ i = gaussSum k (θ o) 1 / D₀ o
    · simp [s, h]
    · simpa [s, h, div_neg] using
        neg_eq_iff_eq_neg.2 ((sq_eq_sq_iff_eq_or_eq_neg.1 (hsq i)).resolve_left h)
  exact ⟨s, fun i j => (hs i).trans (hs j).symm⟩

end FurtherNotions.CentralCharge

end
