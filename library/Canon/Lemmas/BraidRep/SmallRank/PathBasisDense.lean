/-
Density of the braid group representations of an object with a path basis whose braiding is a
fourth root of unity times a Kauffman bracket form at the number of the path model or at its
inverse.
-/
import Canon.Lemmas.BraidRep.SmallRank.Mirror
import Canon.Lemmas.BraidRep.Transfer

/-!
# Density for objects with a path basis, all forms of the braiding

Let `V` be a self-dual object of a `ℂ`-linear braided monoidal category and `A = kauffmanA r` the
number of the path model. Suppose that a space `Hom(W, V^{⊗(n+1)})` has a basis indexed by the
walks of a sector of the path model in which composition with the cap-cup on two neighbouring
strands is the sign `ζ²` times the Temperley–Lieb matrix, and that the braiding of `V` with
itself is `a + a⁻¹ U` with `a = ζ A⁻¹` or `a = ζ A`, `ζ⁴ = 1`. In the first case an Artin
generator acts by `ζ` times its matrix in the path model, in the second by `ζ` times the
inverse of that matrix. In both cases the closed image of the braid group contains the special
unitary group as soon as this holds for the sector.

* `BraidRep.closureContainsSU_homRep_of_linearEquiv_comp_tl`: density of one space of morphisms.
* `BraidRep.isBraidingUniversal_of_subsingleton_or_closureContainsSU`: braiding universality
  from density in the spaces `Hom(Y, X^{⊗n})`, `Y` simple, that are not zero.
* `BraidRep.isBraidingUniversal_of_linearEquiv_comp_tl`: if every simple object either is
  isomorphic to a member of the right parity of a family with such bases or has no nonzero
  morphism to the tensor powers of `V`, then `V` is braiding universal.
-/

namespace BraidRep

open CategoryTheory MonoidalCategory JonesRep

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]

/-- Density of a space of morphisms with a path basis. Let `V` have an exact pairing with
itself and a braiding `a + a⁻¹ U` with `a = ζ A⁻¹` or `a = ζ A`, where `ζ⁴ = 1` and
`A = kauffmanA r`, `r ≥ 5` other than `6`. If `Hom(W, V^{⊗(n+1)})` has a basis indexed by the
walks of `n + 1` steps from `1` to `ℓ` in which composition with the cap-cup on the strands
`i, i + 1` is `ζ²` times the Temperley–Lieb matrix of the path model at the sites
`k, k + 1, k + 2`, `k + 1 + i = n`, then the closed image of the braid group on `n + 1` strands
(at least five strands when `r = 10`) in this space contains the special unitary group. -/
theorem closureContainsSU_homRep_of_linearEquiv_comp_tl {V : C} [ExactPairing V V] {r : ℕ}
    (h5 : 5 ≤ r) (h6 : r ≠ 6) {a ζ : ℂ} (hζ : ζ ^ 4 = 1)
    (ha : a = ζ * (kauffmanA r)⁻¹ ∨ a = ζ * kauffmanA r)
    (hβ : (β_ V V).hom = a • 𝟙 (V ⊗ V) + a⁻¹ • (ε_ V V ≫ η_ V V)) (W : C) (n ℓ : ℕ)
    (hn : r = 10 → 5 ≤ n + 1)
    (e : (Path r (n + 1) ℓ → ℂ) ≃ₗ[ℂ] (W ⟶ tensorPow V (n + 1)))
    (he : ∀ (i : Fin n) (k : ℕ) (hk : k + 1 + i = n) (v : Path r (n + 1) ℓ → ℂ),
      e v ≫ tl V n i =
        ζ ^ 2 • e (((JonesRep.tl r (n + 1) ℓ ⟨k, by omega⟩).map Complex.ofReal).mulVec v)) :
    ClosureContainsSU (homRep ℂ W V (n + 1)) := by
  have hζ0 : ζ ≠ 0 := fun h0 => by
    rw [h0] at hζ
    norm_num at hζ
  have hA0 := kauffmanA_ne_zero r
  rcases ha with ha | ha
  · refine closureContainsSU_of_generators_rev_smul (ρ := sectorRep r (n + 1) ℓ) e
      (ζ := ζ) (k := 4) (by norm_num) hζ (fun j v => ?_)
      (closureContainsSU_sectorRep h5 h6 hn ℓ)
    have hj := he (Fin.rev j) j (by rw [Fin.val_rev]; omega) v
    rw [sectorRep_σ, Matrix.toLin'_apply, braidMatrix, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, homRep_σ_eq hβ, hj]
    simp only [map_smul, map_add, smul_add, smul_smul]
    refine (add_comm _ _).trans ?_
    congr 1
    · rw [ha]
    · congr 1
      rw [ha]
      field_simp
  · refine closureContainsSU_of_generators_rev_inv_smul (ρ := sectorRep r (n + 1) ℓ) e
      (ζ := ζ) (k := 4) (by norm_num) hζ (fun j v => ?_)
      (closureContainsSU_sectorRep h5 h6 hn ℓ)
    have hj := he (Fin.rev j) j (by rw [Fin.val_rev]; omega) v
    rw [sectorRep_σ_inv, Matrix.toLin'_apply, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.one_mulVec, homRep_σ_eq hβ, hj]
    simp only [map_smul, map_add, smul_add, smul_smul]
    refine (add_comm _ _).trans ?_
    congr 1
    · rw [ha]
    · congr 1
      rw [ha]
      field_simp

/-- Braiding universality from density. If from `n₀` strands on every space `Hom(Y, X^{⊗n})`
with `Y` simple is zero or has a closed image of the braid group that contains the special
unitary group, and one of these spaces has dimension at least two, then `X` is braiding
universal. -/
theorem isBraidingUniversal_of_subsingleton_or_closureContainsSU
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [BraidedCategory C] {X : C} (n₀ : ℕ)
    (h : ∀ n : ℕ, n₀ ≤ n → ∀ Y : C, Simple Y →
      Subsingleton (Y ⟶ tensorPow X n) ∨ ClosureContainsSU (homRep ℂ Y X n))
    (h2 : ∃ n : ℕ, n₀ ≤ n ∧ ∃ Y : C, Simple Y ∧ 2 ≤ Module.finrank ℂ (Y ⟶ tensorPow X n)) :
    IsBraidingUniversal X :=
  isBraidingUniversal_of_forall_closureContainsSU h h2

/-- Braiding universality from path bases. Let `V` have an exact pairing with itself and a
braiding `a + a⁻¹ U` with `a = ζ A⁻¹` or `a = ζ A`, where `ζ⁴ = 1` and `A = kauffmanA r`,
`r ≥ 5` other than `6` and `10`. Let `W 1, …, W (r - 1)` be objects, `W 2` simple, such that
every space `Hom(W ℓ, V^{⊗(n+1)})` with `ℓ + n` even has a basis indexed by the walks of
`n + 1` steps from `1` to `ℓ` in which composition with the cap-cup on the strands `i, i + 1`
is `ζ²` times the Temperley–Lieb matrix of the path model at the sites `k, k + 1, k + 2`,
`k + 1 + i = n`. If for every number `n + 1` of strands every simple object is isomorphic to
some `W ℓ` with `ℓ + n` even or has no nonzero morphism to `V^{⊗(n+1)}`, then `V` is braiding
universal. -/
theorem isBraidingUniversal_of_linearEquiv_comp_tl {V : C} [ExactPairing V V] {r : ℕ}
    (h5 : 5 ≤ r) (h6 : r ≠ 6) (h10 : r ≠ 10) {a ζ : ℂ} (hζ : ζ ^ 4 = 1)
    (ha : a = ζ * (kauffmanA r)⁻¹ ∨ a = ζ * kauffmanA r)
    (hβ : (β_ V V).hom = a • 𝟙 (V ⊗ V) + a⁻¹ • (ε_ V V ≫ η_ V V)) (W : ℕ → C)
    (hW : Simple (W 2))
    (hs : ∀ (n : ℕ) (Y : C), Simple Y →
      (∃ ℓ, 0 < ℓ ∧ ℓ < r ∧ (ℓ + n) % 2 = 0 ∧ Nonempty (Y ≅ W ℓ)) ∨
        ∀ f : Y ⟶ tensorPow V (n + 1), f = 0)
    (he : ∀ n ℓ : ℕ, 0 < ℓ → ℓ < r → (ℓ + n) % 2 = 0 →
      ∃ e : (Path r (n + 1) ℓ → ℂ) ≃ₗ[ℂ] (W ℓ ⟶ tensorPow V (n + 1)),
        ∀ (i : Fin n) (k : ℕ) (hk : k + 1 + i = n) (v : Path r (n + 1) ℓ → ℂ),
          e v ≫ tl V n i =
            ζ ^ 2 • e (((JonesRep.tl r (n + 1) ℓ ⟨k, by omega⟩).map Complex.ofReal).mulVec v)) :
    IsBraidingUniversal V := by
  refine isBraidingUniversal_of_subsingleton_or_closureContainsSU 1 (fun n hn Y hY => ?_)
    ⟨3, by norm_num, W 2, hW, ?_⟩
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rcases hs k Y hY with ⟨ℓ, h0, hr, hpar, ⟨i⟩⟩ | hzero
    · obtain ⟨e, he'⟩ := he k ℓ h0 hr hpar
      have h1 : ClosureContainsSU (homRep ℂ (W ℓ) V (k + 1)) :=
        closureContainsSU_homRep_of_linearEquiv_comp_tl h5 h6 hζ ha hβ (W ℓ) k ℓ
          (fun h => absurd h h10) e he'
      exact Or.inr (ClosureContainsSU.of_equiv (homRepEquivOfIsoLeft i V (k + 1)).symm h1)
    · exact Or.inl ⟨fun f g => (hzero f).trans (hzero g).symm⟩
  · obtain ⟨e, -⟩ := he 2 2 (by norm_num) (by omega) (by norm_num)
    rw [← e.finrank_eq, Module.finrank_fintype_fun_eq_card]
    exact two_le_card_path h5 (by norm_num) (by norm_num) (by omega) (by norm_num) (by norm_num)

end BraidRep
