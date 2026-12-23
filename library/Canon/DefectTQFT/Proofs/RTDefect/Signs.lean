/-
Signs of the square roots of the dimensions in a ribbon Witt class.
-/
import Canon.Lemmas.DefectTQFT.Walls.GaussObstruction
import Canon.DefectTQFT.Walls.WittEquivalence
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.ModularRep

/-!
# One central charge for a family of Witt equivalent modular categories

In a family of modular categories that are pairwise ribbon Witt equivalent the squares of
`τ⁺/D`, for any square roots `D` of the dimensions, agree: `τ⁺τ⁻ = dim` and, for two members,
`τ⁺(C) τ⁻(D) = τ⁻(C) τ⁺(D)` (`DefectTQFT.Walls.gaussSum_mul_eq_of_center`).  So signs of the
roots can be chosen with one value of `τ⁺/D`
(`DefectTQFT.RTDefect.exists_signs_gaussSum_div_eq`).
-/

open CategoryTheory MonoidalCategory TensorCat

noncomputable section

universe w v u u'

namespace DefectTQFT.RTDefect

variable {k : Type w} [Field k]

/-- Elements of a field whose squares agree become equal after multiplying by signs. -/
theorem exists_signs_mul_eq {ι : Type*} (x : ι → k) (h : ∀ i j, x i ^ 2 = x j ^ 2) :
    ∃ s : ι → ℤˣ, ∀ i j, ((s i : ℤ) : k) * x i = ((s j : ℤ) : k) * x j := by
  classical
  rcases isEmpty_or_nonempty ι with h0 | ⟨⟨i₀⟩⟩
  · exact ⟨fun _ => 1, fun i => isEmptyElim i⟩
  · refine ⟨fun i => if x i = x i₀ then 1 else -1, fun i j => ?_⟩
    have key : ∀ l, (((if x l = x i₀ then 1 else -1 : ℤˣ) : ℤ) : k) * x l = x i₀ := by
      intro l
      split_ifs with hl
      · simpa using hl
      · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (h l i₀) with h1 | h1
        · exact absurd h1 hl
        · simp [h1]
    rw [key, key]

variable [IsAlgClosed k] [CharZero k] {ι : Type u'}
  {C : ι → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] [∀ i, RightRigidCategory (C i)]

/-- **Signs of the roots.**  For pairwise ribbon Witt equivalent modular categories and square
roots `D₀` of their dimensions, there are signs `s` with one value of `τ⁺/(s D₀)`. -/
theorem exists_signs_gaussSum_div_eq (θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i))
    (hθ : ∀ i, IsModular k (θ i))
    (hWitt : ∀ i j, ∃ (S : Type u) (_ : Category.{v} S) (_ : Preadditive S) (_ : Linear k S)
      (_ : MonoidalCategory S) (_ : RigidCategory S) (_ : PivotalCategoryB S),
      IsRibbonWittTrivialisation k (θ i) (θ j) S)
    (D₀ : ι → k) (hD₀ : ∀ i, D₀ i ^ 2 = premodularDim k (θ i)) :
    ∃ s : ι → ℤˣ, ∀ i j, gaussSum k (θ i) 1 / (((s i : ℤ) : k) * D₀ i) =
      gaussSum k (θ j) 1 / (((s j : ℤ) : k) * D₀ j) := by
  have hne : ∀ i, gaussSum k (θ i) 1 * gaussSum k (θ i) (-1) ≠ 0 := fun i => by
    rw [(hθ i).gaussSum_mul_gaussSum k]
    classical
    have := (hθ i).2.1
    cases nonempty_fintype (SimpleClass (C i))
    exact ((hθ i).isUnit_premodularDim k).ne_zero
  have hsq : ∀ i j, (gaussSum k (θ i) 1 / D₀ i) ^ 2 = (gaussSum k (θ j) 1 / D₀ j) ^ 2 := by
    intro i j
    obtain ⟨S, _, _, _, _, _, _, hS, P, L, G, _, hI, hG, hb, ht⟩ := hWitt i j
    have key := Walls.gaussSum_mul_eq_of_center (hθ i).1 (hθ j).1 P L hI G hG hb ht
    rw [div_pow, div_pow, hD₀, hD₀, ← (hθ i).gaussSum_mul_gaussSum k,
      ← (hθ j).gaussSum_mul_gaussSum k, div_eq_div_iff (hne i) (hne j)]
    linear_combination gaussSum k (θ i) 1 * gaussSum k (θ j) 1 * key
  obtain ⟨s, hs⟩ := exists_signs_mul_eq (fun i => gaussSum k (θ i) 1 / D₀ i) hsq
  refine ⟨s, fun i j => ?_⟩
  have hinv : ∀ l, gaussSum k (θ l) 1 / (((s l : ℤ) : k) * D₀ l) =
      ((s l : ℤ) : k) * (gaussSum k (θ l) 1 / D₀ l) := fun l => by
    rcases Int.units_eq_one_or (s l) with h | h <;> simp [h, div_neg]
  rw [hinv, hinv]
  exact hs i j

end DefectTQFT.RTDefect

end
