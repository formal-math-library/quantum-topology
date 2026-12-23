/-
The two factors of `Fib × Fib` are dense together: the tensor condition for the pair of braid
group representations of the two Fibonacci objects.
-/
import Canon.Lemmas.BraidRep.SmallRank.FibFibTensor
import Canon.Lemmas.BraidRep.SmallRank.TLUniversal
import Canon.Lemmas.JonesRep.JointPair

/-!
# Two objects with path bases, and the product of two Fibonacci categories

* `BraidRep.exists_generators_rev_smul_of_pathBasis`: for an object `V` whose braiding has the
  form of the Kauffman bracket with `a = ζ A` or `a = ζ A⁻¹`, `ζ⁴ = 1`, a basis of
  `Hom(Y, V^{⊗(n+1)})` indexed by walks in which the cap-cups act by `ζ²` times the
  Temperley–Lieb matrices of the path model carries `ζ` times the action of each Artin generator
  on the sector, or of its inverse, to the action of the flipped generator on the morphisms.
* `BraidRep.closureContainsSUTensor_homRep_of_pathBasis`: two such objects, with walks to two
  different vertices, satisfy the tensor condition as soon as the claim `JonesRep.JointDense`
  holds.
* `BraidRep.not_isBraidingUniversal_of_forall_exists`: an object is not braiding universal when
  for arbitrarily many strands some space `Hom(Y, X^{⊗n})`, `Y` simple, is irreducible without
  the closed image of the braid group containing its special unitary group.
* `BraidRep.SmallRank.IsTLType.closureContainsSUTensor_homRep`: two objects of Temperley–Lieb
  type at the same `r` in a unitary braided fusion category, and two different vertices, satisfy
  the tensor condition.
* `BraidRep.fibFib_clause`: in a unitary braided fusion category with the fusion rules of
  `Fib × Fib`, from five strands on, the representation of the braid group on
  `Hom(1 × τ, (τ × τ)^{⊗n})` is equivalent to the diagonal action on the tensor product of the
  spaces of the two Fibonacci factors and irreducible, the closed image of the braid group
  contains the tensor products of the two special unitary groups and does not contain the
  special unitary group of the whole space; so `τ × τ` is not braiding universal.
-/

namespace BraidRep

open CategoryTheory MonoidalCategory JonesRep Braid

universe v u

section PathBasis

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]

/-- Let the braiding of `V` be `a + a⁻¹ U` with `a = ζ A` or `a = ζ A⁻¹`, where `A` is the
number of the path model at `r` and `ζ⁴ = 1`, and let `e` be a basis of `Hom(Y, V^{⊗(n+1)})`
indexed by the walks of `n + 1` steps to `ℓ` in which the cap-cup on the strands `i, i + 1` is
`ζ²` times the Temperley–Lieb matrix of the path model at the sites `k, k + 1, k + 2`,
`k + 1 + i = n`.  Then `e` carries `ζ` times the action of the Artin generator `σ_j` on the
sector `ℓ`, when `a = ζ A⁻¹`, or of its inverse, when `a = ζ A`, to the action of the flipped
generator `σ_{n-1-j}` on the morphisms. -/
theorem exists_generators_rev_smul_of_pathBasis {r : ℕ} {V : C} [ExactPairing V V] {ζ a : ℂ}
    (hζ : ζ ^ 4 = 1) (ha : a = ζ * kauffmanA r ∨ a = ζ * (kauffmanA r)⁻¹)
    (hβ : (β_ V V).hom = a • 𝟙 (V ⊗ V) + a⁻¹ • (ε_ V V ≫ η_ V V)) {Y : C} {n ℓ : ℕ}
    (e : (Path r (n + 1) ℓ → ℂ) ≃ₗ[ℂ] (Y ⟶ tensorPow V (n + 1)))
    (he : ∀ (i : Fin n) (k : ℕ) (hk : k + 1 + i = n) (v : Path r (n + 1) ℓ → ℂ),
      e v ≫ tl V n i =
        ζ ^ 2 • e (((JonesRep.tl r (n + 1) ℓ ⟨k, by omega⟩).map Complex.ofReal).mulVec v)) :
    ∃ c : Bool, ∀ (j : Fin n) (v : Path r (n + 1) ℓ → ℂ),
      e (ζ • sectorRep r (n + 1) ℓ
          (cond c (BraidGroup.σ (n := n + 1) j)⁻¹ (BraidGroup.σ (n := n + 1) j)) v) =
        homRep ℂ Y V (n + 1) (BraidGroup.σ (n := n + 1) j.rev) (e v) := by
  have hζ0 : ζ ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by norm_num)] at hζ
    exact zero_ne_one hζ
  have hA0 := kauffmanA_ne_zero r
  rcases ha with rfl | rfl
  · refine ⟨true, fun j v => ?_⟩
    have hj := he (Fin.rev j) j (by rw [Fin.val_rev]; omega) v
    rw [Bool.cond_true, sectorRep_σ_inv, Matrix.toLin'_apply, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, homRep_σ_eq hβ, hj]
    simp only [map_smul, map_add, smul_add, smul_smul]
    refine (add_comm _ _).trans ?_
    congr 2
    field_simp
  · refine ⟨false, fun j v => ?_⟩
    have hj := he (Fin.rev j) j (by rw [Fin.val_rev]; omega) v
    rw [Bool.cond_false, sectorRep_σ, Matrix.toLin'_apply, braidMatrix, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, homRep_σ_eq hβ, hj]
    simp only [map_smul, map_add, smul_add, smul_smul]
    refine (add_comm _ _).trans ?_
    congr 2
    field_simp

/-- **Two objects with path bases.** Let `V₁` and `V₂` be two objects whose braidings have the
form of the Kauffman bracket with `aᵢ = ζᵢ A` or `ζᵢ A⁻¹`, `ζᵢ⁴ = 1`, and let `Hom(Y₁, V₁^{⊗(n+1)})`
and `Hom(Y₂, V₂^{⊗(n+1)})` have bases indexed by the walks of `n + 1` steps to two different
vertices `ℓ₁ ≠ ℓ₂`, in which the cap-cups are `ζᵢ²` times the Temperley–Lieb matrices of the
path model.  If the claim `JonesRep.JointDense` holds at `r` on `n + 1` strands, the two
representations of the braid group satisfy the tensor condition. -/
theorem closureContainsSUTensor_homRep_of_pathBasis {r : ℕ} {V₁ V₂ : C} [ExactPairing V₁ V₁]
    [ExactPairing V₂ V₂] {ζ₁ a₁ ζ₂ a₂ : ℂ} (hζ₁ : ζ₁ ^ 4 = 1)
    (ha₁ : a₁ = ζ₁ * kauffmanA r ∨ a₁ = ζ₁ * (kauffmanA r)⁻¹)
    (hβ₁ : (β_ V₁ V₁).hom = a₁ • 𝟙 (V₁ ⊗ V₁) + a₁⁻¹ • (ε_ V₁ V₁ ≫ η_ V₁ V₁)) (hζ₂ : ζ₂ ^ 4 = 1)
    (ha₂ : a₂ = ζ₂ * kauffmanA r ∨ a₂ = ζ₂ * (kauffmanA r)⁻¹)
    (hβ₂ : (β_ V₂ V₂).hom = a₂ • 𝟙 (V₂ ⊗ V₂) + a₂⁻¹ • (ε_ V₂ V₂ ≫ η_ V₂ V₂)) {Y₁ Y₂ : C}
    {n ℓ₁ ℓ₂ : ℕ} (hJ : JointDense r (n + 1)) (hℓ₁ : ℓ₁ < r) (hℓ₂ : ℓ₂ < r) (hne : ℓ₁ ≠ ℓ₂)
    (e₁ : (Path r (n + 1) ℓ₁ → ℂ) ≃ₗ[ℂ] (Y₁ ⟶ tensorPow V₁ (n + 1)))
    (he₁ : ∀ (i : Fin n) (k : ℕ) (hk : k + 1 + i = n) (v : Path r (n + 1) ℓ₁ → ℂ),
      e₁ v ≫ tl V₁ n i =
        ζ₁ ^ 2 • e₁ (((JonesRep.tl r (n + 1) ℓ₁ ⟨k, by omega⟩).map Complex.ofReal).mulVec v))
    (e₂ : (Path r (n + 1) ℓ₂ → ℂ) ≃ₗ[ℂ] (Y₂ ⟶ tensorPow V₂ (n + 1)))
    (he₂ : ∀ (i : Fin n) (k : ℕ) (hk : k + 1 + i = n) (v : Path r (n + 1) ℓ₂ → ℂ),
      e₂ v ≫ tl V₂ n i =
        ζ₂ ^ 2 • e₂ (((JonesRep.tl r (n + 1) ℓ₂ ⟨k, by omega⟩).map Complex.ofReal).mulVec v)) :
    ClosureContainsSUTensor (homRep ℂ Y₁ V₁ (n + 1)) (homRep ℂ Y₂ V₂ (n + 1)) := by
  obtain ⟨c₁, h₁⟩ := exists_generators_rev_smul_of_pathBasis hζ₁ ha₁ hβ₁ e₁ he₁
  obtain ⟨c₂, h₂⟩ := exists_generators_rev_smul_of_pathBasis hζ₂ ha₂ hβ₂ e₂ he₂
  exact closureContainsSUTensor_of_generators_rev_smul hJ (ℓ₁ := ⟨ℓ₁, hℓ₁⟩) (ℓ₂ := ⟨ℓ₂, hℓ₂⟩)
    (fun h => hne (congrArg Fin.val h)) e₁ e₂ (k := 4) (by norm_num) hζ₁ hζ₂ c₁ c₂ h₁ h₂

end PathBasis

section NotUniversal

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C]

/-- An object `X` is not braiding universal when, for arbitrarily large numbers `n` of strands,
some space `Hom(Y, X^{⊗n})` with `Y` simple is an irreducible representation of the braid group
in which the closed image of the braid group does not contain the special unitary group. -/
theorem not_isBraidingUniversal_of_forall_exists {X : C}
    (h : ∀ n₀ : ℕ, ∃ n : ℕ, n₀ ≤ n ∧ ∃ Y : C, Simple Y ∧
      (homRep ℂ Y X n).IsIrreducible ∧ ¬ ClosureContainsSU (homRep ℂ Y X n)) :
    ¬ IsBraidingUniversal X := by
  rintro ⟨n₀, hU, -⟩
  obtain ⟨n, hn, Y, hY, hirr, hnot⟩ := h n₀
  have e := equivOfToSubmoduleEqTop (⊤ : Subrepresentation (homRep ℂ Y X n)) rfl
  exact hnot (ClosureContainsSU.of_equiv e (hU n hn Y hY ⊤ (isIrreducible_of_equiv e.symm hirr)))

end NotUniversal

section Fusion

open TensorCat SmallRank

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [BraidedCategory C] [DaggerCategory C] [IsUnitaryFusion C]

/-- **Two objects of Temperley–Lieb type.** Let `V₁` and `V₂` be of Temperley–Lieb type at the
same `r ≥ 5` other than `6`, with the families `W₁` and `W₂`, in a unitary braided fusion
category.  For two different vertices `ℓ₁ ≠ ℓ₂` of the parity of the number `n + 1` of strands
(at least five strands when `r = 10`), the representations of the braid group on
`Hom(W₁ ℓ₁, V₁^{⊗(n+1)})` and on `Hom(W₂ ℓ₂, V₂^{⊗(n+1)})` satisfy the tensor condition, and the
dimensions of the two spaces are the numbers of walks of the path model. -/
theorem SmallRank.IsTLType.closureContainsSUTensor_homRep {r : ℕ} {V₁ V₂ : C} {W₁ W₂ : ℕ → C}
    (h₁ : IsTLType r V₁ W₁) (h₂ : IsTLType r V₂ W₂) (h5 : 5 ≤ r) (h6 : r ≠ 6) {n ℓ₁ ℓ₂ : ℕ}
    (hn : r = 10 → 5 ≤ n + 1) (h0₁ : 0 < ℓ₁) (hℓ₁ : ℓ₁ < r) (hp₁ : (n + ℓ₁) % 2 = 0)
    (h0₂ : 0 < ℓ₂) (hℓ₂ : ℓ₂ < r) (hp₂ : (n + ℓ₂) % 2 = 0) (hne : ℓ₁ ≠ ℓ₂) :
    ClosureContainsSUTensor (homRep ℂ (W₁ ℓ₁) V₁ (n + 1)) (homRep ℂ (W₂ ℓ₂) V₂ (n + 1)) ∧
      Module.finrank ℂ (W₁ ℓ₁ ⟶ tensorPow V₁ (n + 1)) = Fintype.card (Path r (n + 1) ℓ₁) ∧
      Module.finrank ℂ (W₂ ℓ₂ ⟶ tensorPow V₂ (n + 1)) = Fintype.card (Path r (n + 1) ℓ₂) := by
  have : MonoidalPreadditive C := IsMultitensor.monoidalPreadditiveB (k := ℂ)
  have : MonoidalLinear ℂ C := IsMultitensor.monoidalLinear
  obtain ⟨_, ζ₁, a₁, hζ₁, ha₁, hβ₁, -, hb₁⟩ := h₁.exists_pathBasis (by omega)
  obtain ⟨_, ζ₂, a₂, hζ₂, ha₂, hβ₂, -, hb₂⟩ := h₂.exists_pathBasis (by omega)
  obtain ⟨e₁, he₁⟩ := hb₁ n ℓ₁ h0₁ hℓ₁ hp₁
  obtain ⟨e₂, he₂⟩ := hb₂ n ℓ₂ h0₂ hℓ₂ hp₂
  refine ⟨closureContainsSUTensor_homRep_of_pathBasis hζ₁ ha₁ hβ₁ hζ₂ ha₂ hβ₂
    (jointDense h5 h6 hn) hℓ₁ hℓ₂ hne e₁ he₁ e₂ he₂, ?_, ?_⟩
  · rw [← e₁.finrank_eq, Module.finrank_fintype_fun_eq_card]
  · rw [← e₂.finrank_eq, Module.finrank_fintype_fun_eq_card]

variable {L : Fin 4 → C}

/-- **The two Fibonacci factors together.** In a unitary braided fusion category with the
fusion rules of `Fib × Fib`, on at least five strands, the representations of the braid group
on `Hom(1, (τ × 1)^{⊗n})` and on `Hom(1 × τ, (1 × τ)^{⊗n})` satisfy the tensor condition, and
both spaces have dimension at least two.  The two spaces are the sectors `4` and `2` of the
path model at `r = 5` when `n` is odd, and the sectors `1` and `3` when `n` is even. -/
theorem fibFib_closureContainsSUTensor (h : HasFusionRules ℂ FusionRules.fibFib L) {n : ℕ}
    (hn : 5 ≤ n) :
    ClosureContainsSUTensor (homRep ℂ (L 0) (L 1) n) (homRep ℂ (L 2) (L 2) n) ∧
      2 ≤ Module.finrank ℂ (L 0 ⟶ tensorPow (L 1) n) ∧
      2 ≤ Module.finrank ℂ (L 2 ⟶ tensorPow (L 2) n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h5 : (5 : ℕ) ≤ 5 := le_rfl
  rcases Nat.mod_two_eq_zero_or_one m with hm | hm
  · obtain ⟨h1, h2, h3⟩ := (isTLType_fibFib_one h).closureContainsSUTensor_homRep
      (isTLType_fibFib_two h) h5 (by norm_num) (n := m) (ℓ₁ := 4) (ℓ₂ := 2) (by norm_num)
      (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by omega) (by norm_num)
    exact ⟨h1, le_of_le_of_eq (two_le_card_path h5 (by omega) (by norm_num) (by norm_num)
      (by omega) (by omega)) h2.symm, le_of_le_of_eq (two_le_card_path h5 (by omega)
      (by norm_num) (by norm_num) (by omega) (by omega)) h3.symm⟩
  · obtain ⟨h1, h2, h3⟩ := (isTLType_fibFib_one h).closureContainsSUTensor_homRep
      (isTLType_fibFib_two h) h5 (by norm_num) (n := m) (ℓ₁ := 1) (ℓ₂ := 3) (by norm_num)
      (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num) (by omega) (by norm_num)
    exact ⟨h1, le_of_le_of_eq (two_le_card_path h5 (by omega) (by norm_num) (by norm_num)
      (by omega) (by omega)) h2.symm, le_of_le_of_eq (two_le_card_path h5 (by omega)
      (by norm_num) (by norm_num) (by omega) (by omega)) h3.symm⟩

/-- **The product of two Fibonacci categories.** In a unitary braided fusion category with the
fusion rules of `Fib × Fib`, the object `τ × τ` is not braiding universal.  From five strands
on, the representation of the braid group on `Hom(1 × τ, (τ × τ)^{⊗n})` is equivalent to the
diagonal action on the tensor product of `Hom(1, (τ × 1)^{⊗n})` and `Hom(1 × τ, (1 × τ)^{⊗n})`
and irreducible, the closed image of the braid group contains the tensor products of the
special unitary matrices of the two factors, and it does not contain the special unitary group
of the whole space. -/
theorem fibFib_clause (h : HasFusionRules ℂ FusionRules.fibFib L) :
    ¬ IsBraidingUniversal (L 3) ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      Nonempty (((homRep ℂ (L 0) (L 1) n).tprod (homRep ℂ (L 2) (L 2) n)).Equiv
        (homRep ℂ (L 2) (L 3) n)) ∧
      (homRep ℂ (L 2) (L 3) n).IsIrreducible ∧
      JonesRep.ClosureContainsSUTensor (homRep ℂ (L 0) (L 1) n) (homRep ℂ (L 2) (L 2) n) ∧
      ¬ JonesRep.ClosureContainsSU (homRep ℂ (L 2) (L 3) n) := by
  have main : ∀ n : ℕ, 5 ≤ n →
      Nonempty (((homRep ℂ (L 0) (L 1) n).tprod (homRep ℂ (L 2) (L 2) n)).Equiv
        (homRep ℂ (L 2) (L 3) n)) ∧
      (homRep ℂ (L 2) (L 3) n).IsIrreducible ∧
      JonesRep.ClosureContainsSUTensor (homRep ℂ (L 0) (L 1) n) (homRep ℂ (L 2) (L 2) n) ∧
      ¬ JonesRep.ClosureContainsSU (homRep ℂ (L 2) (L 3) n) := by
    intro n hn
    obtain ⟨hT, hd₁, hd₂⟩ := fibFib_closureContainsSUTensor h hn
    obtain ⟨φ⟩ := fibFib_nonempty_tprod_equiv h n
    exact ⟨⟨φ⟩, isIrreducible_of_equiv φ (hT.isIrreducible_tprod hd₁ hd₂), hT, fun hSU =>
      hT.not_closureContainsSU_tprod hd₁ hd₂ (ClosureContainsSU.of_equiv φ.symm hSU)⟩
  refine ⟨not_isBraidingUniversal_of_forall_exists fun n₀ => ?_, 5, main⟩
  obtain ⟨-, hirr, -, hnot⟩ := main (max n₀ 5) (le_max_right _ _)
  exact ⟨max n₀ 5, le_max_left _ _, L 2, RealisesFusionRules.simple h 2, hirr, hnot⟩

end Fusion

end BraidRep
