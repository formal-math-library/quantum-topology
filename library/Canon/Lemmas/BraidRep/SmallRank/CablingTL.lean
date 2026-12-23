import Canon.Lemmas.BraidRep.SmallRank.Cabling
import Canon.Lemmas.BraidRep.SmallRank.TLUniversal
import Canon.Lemmas.BraidRep.SmallRank.JonesWenzl

/-!
# Cabling for objects of Temperley–Lieb type

Let `V` be of Temperley–Lieb type at `r ≥ 4` with the family `W 1, …, W (r - 1)` in a unitary
braided fusion category, and let `Z = W (m + 1)` with `0 < m` and `m + 1 < r`, the Jones–Wenzl
summand of `V^{⊗m}`. This file states the results of `Canon/Lemmas/BraidRep/SmallRank/Cabling`
for `Z`, with all their hypotheses discharged.

* `IsTLType.exists_cableData`: the data of the cabling: a pairing of `V`, the Kauffman bracket
  form of its braiding, a retraction of `V^{⊗m}` onto `W (m + 1)` that is the part killed by the
  cap-cup morphisms, and path bases of the spaces `Hom(W ℓ, V^{⊗N})`.
* `IsTLType.nonempty_linearEquiv_cableSpace`: the space `Hom(W ℓ, W (m + 1)^{⊗n})` is the
  cable space of the sector `ℓ` of the path model on `m n` strands.
* `IsTLType.closureContainsSU_homRep_cable`: density of the braid group on
  `Hom(W ℓ, W (m + 1)^{⊗(n+1)})` from density of a representation on the cable space in which
  the Artin generators act by the crossings of adjacent cables.
-/

namespace BraidRep.SmallRank

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat JonesRep JonesRep.Cable
  Matrix

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] [BraidedCategory C] [DaggerCategory C] [IsUnitaryFusion C]

namespace IsTLType

variable {r : ℕ} {V : C} {W : ℕ → C}

/-- **The data of the cabling** for an object `V` of Temperley–Lieb type at `r ≥ 4` and
`0 < m`, `m + 1 < r`: an exact pairing of `V` with itself, a fourth root of unity `ζ` and
`a = ζ A^{±1}` with the braiding of `V` equal to `a + a⁻¹ U`, a retraction `i`, `p` of `V^{⊗m}`
onto `W (m + 1)` whose inclusion is killed by the cap-cup morphisms and whose complementary
idempotent is a sum of morphisms that begin with a cap-cup morphism, and for `ℓ + N` odd a
path basis of `Hom(W ℓ, V^{⊗N})` in which the cap-cup morphism at the position `i` is `ζ²` times
the Temperley–Lieb matrix at the position `j`, `i + j + 2 = N`. -/
theorem exists_cableData (h : IsTLType r V W) (hr : 4 ≤ r) {m : ℕ} (hm : 0 < m)
    (hmr : m + 1 < r) :
    ∃ (_ : ExactPairing V V) (ζ a : ℂ) (i : W (m + 1) ⟶ tensorPow V m)
      (p : tensorPow V m ⟶ W (m + 1)) (x : ℕ → (tensorPow V m ⟶ tensorPow V m)),
      ζ ^ 4 = 1 ∧ (a = ζ * kauffmanA r ∨ a = ζ * (kauffmanA r)⁻¹) ∧
      (β_ V V).hom = a • 𝟙 (V ⊗ V) + a⁻¹ • (ε_ V V ≫ η_ V V) ∧ i ≫ p = 𝟙 _ ∧
      (∀ j, j + 1 < m → i ≫ placeNat V (ε_ V V ≫ η_ V V) m j = 0) ∧
      p ≫ i + ∑ j ∈ Finset.range (m - 1), placeNat V (ε_ V V ≫ η_ V V) m j ≫ x j = 𝟙 _ ∧
      ∀ N ℓ : ℕ, 0 < N → 0 < ℓ → ℓ < r → (ℓ + N) % 2 = 1 →
        ∃ e : (Path r N ℓ → ℂ) ≃ₗ[ℂ] (W ℓ ⟶ tensorPow V N), ∀ i j, i + j + 2 = N → ∀ v,
          e v ≫ placeNat V (ε_ V V ≫ η_ V V) N i = ζ ^ 2 • e (fineTL r N ℓ j *ᵥ v) := by
  obtain ⟨pair, ζ, a, hζ, ha, hβ, -, hbasis⟩ := h.exists_pathBasis hr
  have hζ0 : ζ ≠ 0 := fun h0 => by
    rw [h0] at hζ
    norm_num at hζ
  obtain ⟨i, p, x, hip, h1, h2⟩ := h.exists_jonesWenzl (pow_ne_zero 2 hζ0) hbasis hm hmr
  refine ⟨pair, ζ, a, i, p, x, hζ, ha, hβ, hip, h1, h2, fun N ℓ hN h0 hℓ hpar => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨e, he⟩ := hbasis n ℓ h0 hℓ (by omega)
  exact ⟨e, fun i j hij v => comp_placeNat_eq_of_comp_tl e he hij v⟩

/-- **Morphisms to the tensor powers of a member of the family.** For `V` of Temperley–Lieb
type at `r ≥ 4`, `0 < m`, `m + 1 < r`, `0 < n` and `ℓ + m n` odd, the space
`Hom(W ℓ, W (m + 1)^{⊗n})` is linearly equivalent to the cable space of the sector `ℓ` of the
path model on `m n` strands. -/
theorem nonempty_linearEquiv_cableSpace (h : IsTLType r V W) (hr : 4 ≤ r) {m : ℕ} (hm : 0 < m)
    (hmr : m + 1 < r) {n ℓ : ℕ} (hn : 0 < n) (h0 : 0 < ℓ) (hℓ : ℓ < r)
    (hpar : (ℓ + m * n) % 2 = 1) :
    Nonempty (cableSpace r m n ℓ ≃ₗ[ℂ] (W ℓ ⟶ tensorPow (W (m + 1)) n)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨pair, ζ, a, i, p, x, hζ, -, -, hip, h1, h2, hbasis⟩ := h.exists_cableData hr hm hmr
  have hζ0 : ζ ≠ 0 := fun h0 => by
    rw [h0] at hζ
    norm_num at hζ
  obtain ⟨e, he⟩ := hbasis (m * n) ℓ (Nat.mul_pos hm hn) h0 hℓ hpar
  obtain ⟨E, -⟩ := exists_linearEquiv_cableSpace (pow_ne_zero 2 hζ0) e he i p hip h1 x h2
  exact ⟨E⟩

/-- **Density for a member of the family, from the cable space.** For `V` of Temperley–Lieb
type at `r ≥ 4`, `0 < m`, `m + 1 < r` and `ℓ + m (n + 1)` odd: if a representation `ρ` of the
braid group `B_{n+1}` on a space with an injective linear map `c` onto the cable space of the
sector `ℓ` of the path model on `m (n + 1)` strands, under which the Artin generators act by
the crossings of adjacent cables, has a closed image that contains the special unitary group,
then so has the representation on `Hom(W ℓ, W (m + 1)^{⊗(n+1)})`. -/
theorem closureContainsSU_homRep_cable (h : IsTLType r V W) (hr : 4 ≤ r) {m : ℕ} (hm : 0 < m)
    (hmr : m + 1 < r) {n ℓ : ℕ} (h0 : 0 < ℓ) (hℓ : ℓ < r) (hpar : (ℓ + m * (n + 1)) % 2 = 1)
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (ρ : Representation ℂ (Braid.BraidGroup (n + 1)) U)
    (c : U →ₗ[ℂ] (Path r (m * (n + 1)) ℓ → ℂ)) (hc : Function.Injective c)
    (hrange : LinearMap.range c = cableSpace r m (n + 1) ℓ)
    (hρ : ∀ (k : Fin n) (u : U), c (ρ (Braid.BraidGroup.σ (n := n + 1) k) u) =
      cableBraid r m (n + 1) ℓ k *ᵥ c u)
    (hd : ClosureContainsSU ρ) : ClosureContainsSU (homRep ℂ (W ℓ) (W (m + 1)) (n + 1)) := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := C)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := C)
  obtain ⟨pair, ζ, a, i, p, x, hζ, ha, hβ, hip, h1, h2, hbasis⟩ := h.exists_cableData hr hm hmr
  obtain ⟨e, he⟩ := hbasis (m * (n + 1)) ℓ (Nat.mul_pos hm (Nat.succ_pos n)) h0 hℓ hpar
  exact closureContainsSU_homRep_of_cableSpace hζ ha hβ e he i p hip h1 x h2 ρ c hc hrange hρ hd

end IsTLType

end BraidRep.SmallRank
