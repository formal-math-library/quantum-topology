import Canon.Lemmas.Braid.CableRev
import Canon.Lemmas.BraidRep.CableRetract
import Canon.Lemmas.JonesRep.Cable.Basic
import Canon.Lemmas.BraidRep.SmallRank.Mirror

/-!
# Cabling: morphisms to the tensor powers of a retract of a tensor power, in the path model

Let `V` be an object of a `ℂ`-linear braided monoidal category whose braiding has the Kauffman
bracket form `a + a⁻¹ U` with `a = ζ A^{∓1}`, `A` the number of the path model at `r`, and let
`e` be a path basis of `Hom(X, V^{⊗N})`: a linear equivalence with the functions on the walks of
a sector of the path model that carries the Temperley–Lieb matrices to the cap-cup morphisms of
`V`, up to the scalar `ζ²` and with the strands counted from the other end. Let `Z` be a retract
of `V^{⊗m}` that is the part killed by the cap-cup morphisms: a Jones–Wenzl summand.

* `BraidRep.comp_genWord_eq`: in a path basis a word of crossings of strands acts by the
  product of the matrices of its letters, taken from the last letter to the first.
* `BraidRep.exists_linearEquiv_cableSpace`: `Hom(X, Z^{⊗n})` is the cable space
  `JonesRep.Cable.cableSpace r m n ℓ` of the sector, through `e` and the inclusion of `Z^{⊗n}`
  in `V^{⊗(m n)}`.
* `BraidRep.comp_gen_eq_smul_of_cableBraid`, `BraidRep.comp_gen_eq_smul_of_star_cableBraid`:
  under this equivalence the braiding of the factors `k`, `k + 1` of `Z^{⊗(n+1)}` is `ζ^{m²}`
  times the crossing `JonesRep.Cable.cableBraid` of the mirrored pair of cables when
  `a = ζ A⁻¹`, and `ζ^{m²}` times its adjoint when `a = ζ A`.
* `BraidRep.closureContainsSU_homRep_of_cableSpace`: hence the closed image of the braid group
  on `Hom(X, Z^{⊗(n+1)})` contains the special unitary group as soon as this holds for a
  representation on a space identified with the cable space in which the Artin generators act
  by the crossings of adjacent cables.
-/

namespace BraidRep

open CategoryTheory MonoidalCategory JonesRep JonesRep.Cable ArtinFamily Matrix

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] {V : C} [ExactPairing V V]

section Coordinates

variable {r N ℓ : ℕ} {X : C}

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] in
/-- A path basis given for `N = n + 1` strands with the Temperley–Lieb generators indexed by
`Fin n`, as `BraidRep.PathBasis` produces it, in the form indexed by natural numbers: the
cap-cup morphism at the position `i` is carried to the Temperley–Lieb matrix at the position
`j` with `i + j + 2 = N`. -/
theorem comp_placeNat_eq_of_comp_tl {n : ℕ} {σ : ℂ}
    (e : (Path r (n + 1) ℓ → ℂ) ≃ₗ[ℂ] (X ⟶ tensorPow V (n + 1)))
    (he : ∀ (i : Fin n) (k : ℕ) (hk : k + 1 + i = n) (v : Path r (n + 1) ℓ → ℂ),
      e v ≫ tl V n i =
        σ • e (((JonesRep.tl r (n + 1) ℓ ⟨k, by omega⟩).map Complex.ofReal).mulVec v))
    {i j : ℕ} (hij : i + j + 2 = n + 1) (v : Path r (n + 1) ℓ → ℂ) :
    e v ≫ placeNat V (ε_ V V ≫ η_ V V) (n + 1) i = σ • e (fineTL r (n + 1) ℓ j *ᵥ v) := by
  have hi : i < n := by omega
  have h1 := he ⟨i, hi⟩ j (by simp only; omega) v
  have h2 := placeNat_eq_place V (ε_ V V ≫ η_ V V) n ⟨i, hi⟩
  simp only at h2
  rw [h2, fineTL_of_lt (by omega)]
  exact h1

variable (e : (Path r N ℓ → ℂ) ≃ₗ[ℂ] (X ⟶ tensorPow V N)) {σ a : ℂ}

/-- For a braiding of Kauffman bracket form `a + a⁻¹ U`, the crossing of the strands `i`,
`i + 1` acts in a path basis by `a + a⁻¹ σ E_j`, with `i + j + 2 = N`. -/
theorem comp_genNat_eq (hβ : (β_ V V).hom = a • 𝟙 (V ⊗ V) + a⁻¹ • (ε_ V V ≫ η_ V V))
    (he : ∀ i j, i + j + 2 = N → ∀ v,
      e v ≫ placeNat V (ε_ V V ≫ η_ V V) N i = σ • e (fineTL r N ℓ j *ᵥ v))
    {i j : ℕ} (hij : i + j + 2 = N) (v : Path r N ℓ → ℂ) :
    e v ≫ genNat V N i = a • e v + (a⁻¹ * σ) • e (fineTL r N ℓ j *ᵥ v) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  have hi : i < n := by omega
  have h1 := genNat_eq_gen V n ⟨i, hi⟩
  have h2 := placeNat_eq_place V (ε_ V V ≫ η_ V V) n ⟨i, hi⟩
  simp only at h1 h2
  rw [h1, gen_hom_eq hβ, tl, ← h2, Preadditive.comp_add, Linear.comp_smul, Linear.comp_smul,
    Category.comp_id, he i j hij, smul_smul]

/-- The inverse of a braid matrix of the path model is `A⁻¹ E_i + A`. -/
theorem coe_inv_fineGen {i : ℕ} (h : i < N - 1) :
    (((fineGen r N ℓ i)⁻¹ : Matrix.unitaryGroup (Path r N ℓ) ℂ) :
        Matrix (Path r N ℓ) (Path r N ℓ) ℂ) =
      (kauffmanA r)⁻¹ • fineTL r N ℓ i + kauffmanA r • (1 : Matrix _ _ ℂ) := by
  rw [Matrix.UnitaryGroup.inv_val, fineGen, Braid.BraidGroup.σNat_of_lt h, sectorHom_σ,
    star_braidMatrix, fineTL_of_lt h]

/-- For `a = ζ A⁻¹`, the crossing of the strands `i`, `i + 1` acts in a path basis by `ζ` times
the braid matrix of the path model at the position `j` with `i + j + 2 = N`. -/
theorem comp_genNat_eq_smul_fineGen {ζ : ℂ} (hζ : ζ ≠ 0) (ha : a = ζ * (kauffmanA r)⁻¹)
    (hβ : (β_ V V).hom = a • 𝟙 (V ⊗ V) + a⁻¹ • (ε_ V V ≫ η_ V V))
    (he : ∀ i j, i + j + 2 = N → ∀ v,
      e v ≫ placeNat V (ε_ V V ≫ η_ V V) N i = ζ ^ 2 • e (fineTL r N ℓ j *ᵥ v))
    {i j : ℕ} (hij : i + j + 2 = N) (v : Path r N ℓ → ℂ) :
    e v ≫ genNat V N i =
      ζ • e ((fineGen r N ℓ j : Matrix (Path r N ℓ) (Path r N ℓ) ℂ) *ᵥ v) := by
  have hA := kauffmanA_ne_zero r
  rw [comp_genNat_eq e hβ he hij, coe_fineGen (by omega), Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, map_add, map_smul, map_smul, smul_add, smul_smul,
    smul_smul, add_comm, ha]
  congr 2
  field_simp

/-- For `a = ζ A`, the crossing of the strands `i`, `i + 1` acts in a path basis by `ζ` times
the inverse of the braid matrix of the path model at the position `j` with `i + j + 2 = N`. -/
theorem comp_genNat_eq_smul_inv_fineGen {ζ : ℂ} (hζ : ζ ≠ 0) (ha : a = ζ * kauffmanA r)
    (hβ : (β_ V V).hom = a • 𝟙 (V ⊗ V) + a⁻¹ • (ε_ V V ≫ η_ V V))
    (he : ∀ i j, i + j + 2 = N → ∀ v,
      e v ≫ placeNat V (ε_ V V ≫ η_ V V) N i = ζ ^ 2 • e (fineTL r N ℓ j *ᵥ v))
    {i j : ℕ} (hij : i + j + 2 = N) (v : Path r N ℓ → ℂ) :
    e v ≫ genNat V N i =
      ζ • e ((((fineGen r N ℓ j)⁻¹ : Matrix.unitaryGroup (Path r N ℓ) ℂ) :
        Matrix (Path r N ℓ) (Path r N ℓ) ℂ) *ᵥ v) := by
  have hA := kauffmanA_ne_zero r
  rw [comp_genNat_eq e hβ he hij, coe_inv_fineGen (by omega), Matrix.add_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, map_add, map_smul, map_smul,
    smul_add, smul_smul, smul_smul, add_comm, ha]
  congr 2
  field_simp

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [ExactPairing V V] in
/-- In a path basis in which every crossing of two strands acts by `ζ` times a unitary matrix,
a word of crossings acts by the power of `ζ` of its length times the product of the matrices
of its letters, taken from the last letter to the first. -/
theorem comp_genWord_eq {ζ : ℂ} (g : ℕ → Matrix.unitaryGroup (Path r N ℓ) ℂ)
    (hg : ∀ i, i + 2 ≤ N → ∀ v,
      e v ≫ genNat V N i = ζ • e ((g i : Matrix (Path r N ℓ) (Path r N ℓ) ℂ) *ᵥ v))
    (w : List ℕ) (hw : ∀ i ∈ w, i + 2 ≤ N) (v : Path r N ℓ → ℂ) :
    e v ≫ genWord V N w = ζ ^ w.length •
      e ((((w.map g).reverse.prod : Matrix.unitaryGroup (Path r N ℓ) ℂ) :
        Matrix (Path r N ℓ) (Path r N ℓ) ℂ) *ᵥ v) := by
  induction w generalizing v with
  | nil =>
    rw [genWord_nil, Category.comp_id, List.length_nil, pow_zero, one_smul, List.map_nil,
      List.reverse_nil, List.prod_nil, Matrix.UnitaryGroup.one_val, Matrix.one_mulVec]
  | cons i w ih =>
    rw [genWord_cons, ← Category.assoc, hg i (hw i List.mem_cons_self) v, Linear.smul_comp,
      ih (fun j hj => hw j (List.mem_cons_of_mem i hj)), smul_smul, Matrix.mulVec_mulVec,
      List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      Matrix.UnitaryGroup.mul_val, List.length_cons, pow_succ']

end Coordinates

section Equivalence

variable {r m n ℓ : ℕ} {X Z : C}

/-- The position counted from the other end of a crossing inside a cable is inside a cable. -/
private theorem mul_sub_mod_ne {m n c j : ℕ} (hc : c < n) (hj : j + 1 < m) :
    m * (c + 1) ≤ m * n ∧ (m * n - 2 - (m * c + j)) % m ≠ m - 1 := by
  obtain ⟨d, rfl⟩ : ∃ d, n = c + d + 1 := ⟨n - c - 1, by omega⟩
  have e1 : m * (c + d + 1) = m * c + m * d + m := by ring
  have e2 : m * (c + 1) = m * c + m := by ring
  have e3 : m * (c + d + 1) - 2 - (m * c + j) = m * d + (m - 2 - j) := by omega
  rw [e3]
  exact ⟨by omega, mod_ne_of_lt d (by omega)⟩

omit [MonoidalLinear ℂ C] [BraidedCategory C] in
/-- **Morphisms to the tensor powers of a Jones–Wenzl summand.** Let `e` be a path basis of
`Hom(X, V^{⊗(m n)})` and let `Z` be a retract of `V^{⊗m}` whose inclusion `i` is killed by the
cap-cup morphisms and whose complementary idempotent is a sum of morphisms that begin with a
cap-cup morphism. Then the morphisms `X ⟶ Z^{⊗n}` are the cable space of the sector: there is
a linear equivalence `E` with `E v ≫ cableIncl i n = e v`. -/
theorem exists_linearEquiv_cableSpace {σ : ℂ} (hσ : σ ≠ 0)
    (e : (Path r (m * n) ℓ → ℂ) ≃ₗ[ℂ] (X ⟶ tensorPow V (m * n)))
    (he : ∀ i j, i + j + 2 = m * n → ∀ v,
      e v ≫ placeNat V (ε_ V V ≫ η_ V V) (m * n) i = σ • e (fineTL r (m * n) ℓ j *ᵥ v))
    (i : Z ⟶ tensorPow V m) (p : tensorPow V m ⟶ Z) (hip : i ≫ p = 𝟙 Z)
    (h1 : ∀ j, j + 1 < m → i ≫ placeNat V (ε_ V V ≫ η_ V V) m j = 0)
    (x : ℕ → (tensorPow V m ⟶ tensorPow V m))
    (h2 : p ≫ i + ∑ j ∈ Finset.range (m - 1), placeNat V (ε_ V V ≫ η_ V V) m j ≫ x j = 𝟙 _) :
    ∃ E : cableSpace r m n ℓ ≃ₗ[ℂ] (X ⟶ tensorPow Z n),
      ∀ v : cableSpace r m n ℓ, E v ≫ cableIncl i n = e (v : Path r (m * n) ℓ → ℂ) := by
  let F : cableSpace r m n ℓ →ₗ[ℂ] (X ⟶ tensorPow Z n) :=
    Linear.rightComp ℂ X (cableProj p n) ∘ₗ e.toLinearMap ∘ₗ (cableSpace r m n ℓ).subtype
  have hF : ∀ v : cableSpace r m n ℓ, F v ≫ cableIncl i n = e (v : Path r (m * n) ℓ → ℂ) := by
    intro v
    change (e (v : Path r (m * n) ℓ → ℂ) ≫ cableProj p n) ≫ cableIncl i n = _
    rw [Category.assoc]
    refine comp_cableProj_comp_cableIncl_eq_self _ i p x h2 n _ fun c hc j hj => ?_
    obtain ⟨h3, h4⟩ := mul_sub_mod_ne (m := m) hc hj
    have e2 : m * (c + 1) = m * c + m := by ring
    rw [he (m * c + j) (m * n - 2 - (m * c + j)) (by omega), mem_cableSpace.mp v.2 _ h4,
      map_zero, smul_zero]
  have hinj : Function.Injective F := by
    refine (injective_iff_map_eq_zero F).mpr fun v hv => ?_
    have h3 := hF v
    rw [hv, Limits.zero_comp] at h3
    exact Subtype.ext (e.map_eq_zero_iff.mp h3.symm)
  have hsurj : Function.Surjective F := by
    intro g
    have hmem : e.symm (g ≫ cableIncl i n) ∈ cableSpace r m n ℓ := by
      rw [mem_cableSpace]
      intro j hj
      by_cases hjN : j < m * n - 1
      · have hm : 0 < m := Nat.pos_of_ne_zero fun h0 => by subst h0; simp at hjN
        have hmod : j % m < m := Nat.mod_lt j hm
        have hdiv := Nat.div_add_mod j m
        have hq : j / m < n := by
          by_contra hq
          have : m * n ≤ m * (j / m) := Nat.mul_le_mul_left m (by omega)
          omega
        obtain ⟨c, rfl⟩ : ∃ c, n = j / m + c + 1 := ⟨n - j / m - 1, by omega⟩
        have e1 : m * (j / m + c + 1) = m * (j / m) + m * c + m := by ring
        have h3 := he (m * c + (m - 2 - j % m)) j (by omega) (e.symm (g ≫ cableIncl i _))
        rw [LinearEquiv.apply_symm_apply, Category.assoc,
          cableIncl_comp_placeNat_eq_zero _ i h1 _ (c := c) (j := m - 2 - j % m)
            (Nat.lt_succ_of_le (Nat.le_add_left _ _)) (by omega), Limits.comp_zero] at h3
        exact e.map_eq_zero_iff.mp ((smul_eq_zero.mp h3.symm).resolve_left hσ)
      · rw [fineTL_of_le (by omega), Matrix.zero_mulVec]
    refine ⟨⟨_, hmem⟩, ?_⟩
    change e (e.symm (g ≫ cableIncl i n)) ≫ cableProj p n = g
    rw [LinearEquiv.apply_symm_apply, Category.assoc, cableIncl_comp_cableProj hip,
      Category.comp_id]
  exact ⟨LinearEquiv.ofBijective F ⟨hinj, hsurj⟩, hF⟩

end Equivalence

section Generators

variable {r m n ℓ : ℕ} {X Z : C}

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] [ExactPairing V V] in
/-- Let every crossing of two strands act in a path basis `e` of `Hom(X, V^{⊗(m (n+1))})` by `ζ`
times a unitary matrix `g i`, and let `E` identify the cable space with the morphisms to the
tensor power of a retract `Z` of `V^{⊗m}`. Then the braiding of the factors `k`, `k + 1` of
`Z^{⊗(n+1)}` acts by `ζ^{m²}` times the product of the matrices of the letters of the word
`Braid.cableWord m k`, taken from the last letter to the first. -/
theorem comp_gen_eq_smul_of_genNat {ζ : ℂ}
    (e : (Path r (m * (n + 1)) ℓ → ℂ) ≃ₗ[ℂ] (X ⟶ tensorPow V (m * (n + 1))))
    (g : ℕ → Matrix.unitaryGroup (Path r (m * (n + 1)) ℓ) ℂ)
    (hg : ∀ i, i + 2 ≤ m * (n + 1) → ∀ v, e v ≫ genNat V (m * (n + 1)) i =
      ζ • e ((g i : Matrix (Path r (m * (n + 1)) ℓ) (Path r (m * (n + 1)) ℓ) ℂ) *ᵥ v))
    (i : Z ⟶ tensorPow V m) (p : tensorPow V m ⟶ Z) (hip : i ≫ p = 𝟙 Z)
    (E : cableSpace r m (n + 1) ℓ ≃ₗ[ℂ] (X ⟶ tensorPow Z (n + 1)))
    (hE : ∀ v : cableSpace r m (n + 1) ℓ,
      E v ≫ cableIncl i (n + 1) = e (v : Path r (m * (n + 1)) ℓ → ℂ))
    (k : Fin n) (v w : cableSpace r m (n + 1) ℓ)
    (hw : (w : Path r (m * (n + 1)) ℓ → ℂ) =
      ((((Braid.cableWord m k).map g).reverse.prod : Matrix.unitaryGroup _ ℂ) :
        Matrix (Path r (m * (n + 1)) ℓ) (Path r (m * (n + 1)) ℓ) ℂ) *ᵥ
          (v : Path r (m * (n + 1)) ℓ → ℂ)) :
    E v ≫ (gen Z n k).hom = ζ ^ (m * m) • E w := by
  have hmono : ∀ f f' : X ⟶ tensorPow Z (n + 1),
      f ≫ cableIncl i (n + 1) = f' ≫ cableIncl i (n + 1) → f = f' := by
    intro f f' h
    have h3 := congrArg (fun t => t ≫ cableProj p (n + 1)) h
    simpa only [Category.assoc, cableIncl_comp_cableProj hip, Category.comp_id] using h3
  have hword : ∀ j ∈ Braid.cableWord m k, j + 2 ≤ m * (n + 1) := by
    intro j hj
    have h3 := Braid.le_of_mem_cableWord hj
    have h4 : m * (k + 2) ≤ m * (n + 1) := Nat.mul_le_mul_left m (by omega)
    omega
  apply hmono
  rw [Category.assoc, gen_hom_comp_cableIncl i n k (cableIso_inv_gen_hom V m n k),
    ← Category.assoc, hE, comp_genWord_eq e g hg _ hword, Linear.smul_comp, hE, hw,
    Braid.length_cableWord]

/-- **The braiding of two cables, `a = ζ A⁻¹`.** Under the identification `E` of the cable
space with `Hom(X, Z^{⊗(n+1)})`, the braiding of the factors `k`, `k + 1` of `Z^{⊗(n+1)}` is
`ζ^{m²}` times the crossing of the cables `k'`, `k' + 1` of the path model, the mirrored pair:
`k + k' + 1 = n`. -/
theorem comp_gen_eq_smul_of_cableBraid {ζ a : ℂ} (hζ : ζ ≠ 0)
    (ha : a = ζ * (kauffmanA r)⁻¹)
    (hβ : (β_ V V).hom = a • 𝟙 (V ⊗ V) + a⁻¹ • (ε_ V V ≫ η_ V V))
    (e : (Path r (m * (n + 1)) ℓ → ℂ) ≃ₗ[ℂ] (X ⟶ tensorPow V (m * (n + 1))))
    (he : ∀ i j, i + j + 2 = m * (n + 1) → ∀ v,
      e v ≫ placeNat V (ε_ V V ≫ η_ V V) (m * (n + 1)) i =
        ζ ^ 2 • e (fineTL r (m * (n + 1)) ℓ j *ᵥ v))
    (i : Z ⟶ tensorPow V m) (p : tensorPow V m ⟶ Z) (hip : i ≫ p = 𝟙 Z)
    (E : cableSpace r m (n + 1) ℓ ≃ₗ[ℂ] (X ⟶ tensorPow Z (n + 1)))
    (hE : ∀ v : cableSpace r m (n + 1) ℓ,
      E v ≫ cableIncl i (n + 1) = e (v : Path r (m * (n + 1)) ℓ → ℂ))
    (k : Fin n) {k' : ℕ} (hk : k + k' + 1 = n) (v w : cableSpace r m (n + 1) ℓ)
    (hw : (w : Path r (m * (n + 1)) ℓ → ℂ) =
      cableBraid r m (n + 1) ℓ k' *ᵥ (v : Path r (m * (n + 1)) ℓ → ℂ)) :
    E v ≫ (gen Z n k).hom = ζ ^ (m * m) • E w := by
  have hkk : (k : ℕ) + k' + 2 = n + 1 := by omega
  have hprod := (fineGen_rel r (m * (n + 1)) ℓ).prod_reverse_map_cableWord (m := m) (k := k)
    (k' := k') (by rw [hkk]; omega)
  rw [hkk] at hprod
  refine comp_gen_eq_smul_of_genNat e
    (fun j => fineGen r (m * (n + 1)) ℓ (m * (n + 1) - 2 - j))
    (fun j hj v => comp_genNat_eq_smul_fineGen e hζ ha hβ he (by omega) v) i p hip E hE k v w ?_
  rw [hw, hprod]
  rfl

/-- **The braiding of two cables, `a = ζ A`.** Under the identification `E` of the cable space
with `Hom(X, Z^{⊗(n+1)})`, the braiding of the factors `k`, `k + 1` of `Z^{⊗(n+1)}` is `ζ^{m²}`
times the adjoint, the inverse, of the crossing of the cables `k'`, `k' + 1` of the path
model, the mirrored pair: `k + k' + 1 = n`. -/
theorem comp_gen_eq_smul_of_star_cableBraid {ζ a : ℂ} (hζ : ζ ≠ 0)
    (ha : a = ζ * kauffmanA r)
    (hβ : (β_ V V).hom = a • 𝟙 (V ⊗ V) + a⁻¹ • (ε_ V V ≫ η_ V V))
    (e : (Path r (m * (n + 1)) ℓ → ℂ) ≃ₗ[ℂ] (X ⟶ tensorPow V (m * (n + 1))))
    (he : ∀ i j, i + j + 2 = m * (n + 1) → ∀ v,
      e v ≫ placeNat V (ε_ V V ≫ η_ V V) (m * (n + 1)) i =
        ζ ^ 2 • e (fineTL r (m * (n + 1)) ℓ j *ᵥ v))
    (i : Z ⟶ tensorPow V m) (p : tensorPow V m ⟶ Z) (hip : i ≫ p = 𝟙 Z)
    (E : cableSpace r m (n + 1) ℓ ≃ₗ[ℂ] (X ⟶ tensorPow Z (n + 1)))
    (hE : ∀ v : cableSpace r m (n + 1) ℓ,
      E v ≫ cableIncl i (n + 1) = e (v : Path r (m * (n + 1)) ℓ → ℂ))
    (k : Fin n) {k' : ℕ} (hk : k + k' + 1 = n) (v w : cableSpace r m (n + 1) ℓ)
    (hw : (w : Path r (m * (n + 1)) ℓ → ℂ) =
      star (cableBraid r m (n + 1) ℓ k') *ᵥ (v : Path r (m * (n + 1)) ℓ → ℂ)) :
    E v ≫ (gen Z n k).hom = ζ ^ (m * m) • E w := by
  have hkk : (k : ℕ) + k' + 2 = n + 1 := by omega
  have hM : m * (k' + 2) ≤ m * (n + 1) := Nat.mul_le_mul_left m (by omega)
  have hprod := (fineGen_rel r (m * (n + 1)) ℓ).inv.prod_reverse_map_cableWord (m := m)
    (k := k) (k' := k') (by rw [hkk]; omega)
  rw [hkk, (fineGen_rel r (m * (n + 1)) ℓ).inv_cableGen (by omega)] at hprod
  refine comp_gen_eq_smul_of_genNat e
    (fun j => (fineGen r (m * (n + 1)) ℓ (m * (n + 1) - 2 - j))⁻¹)
    (fun j hj v => comp_genNat_eq_smul_inv_fineGen e hζ ha hβ he (by omega) v) i p hip E hE k v
    w ?_
  rw [hw, hprod, Matrix.UnitaryGroup.inv_val]
  rfl

end Generators

section Density

variable {r m n ℓ : ℕ} {X Z : C} {U : Type*} [AddCommGroup U] [Module ℂ U]

/-- **Transfer of density from the cable space.** Let `V` have a braiding of Kauffman bracket
form `a + a⁻¹ U` with `a = ζ A^{±1}`, `ζ⁴ = 1`, let `e` be a path basis of
`Hom(X, V^{⊗(m (n+1))})` and `Z` a retract of `V^{⊗m}` that is the part killed by the cap-cup
morphisms. Let `ρ` be a representation of the braid group on a space `U` with an injective
linear map `c` onto the cable space, under which the Artin generators act by the crossings of
adjacent cables. If the closure of the image of `ρ` contains the special unitary group, then so
does the closure of the image of the braid group on `Hom(X, Z^{⊗(n+1)})`. -/
theorem closureContainsSU_homRep_of_cableSpace {ζ a : ℂ} (hζ : ζ ^ 4 = 1)
    (ha : a = ζ * kauffmanA r ∨ a = ζ * (kauffmanA r)⁻¹)
    (hβ : (β_ V V).hom = a • 𝟙 (V ⊗ V) + a⁻¹ • (ε_ V V ≫ η_ V V))
    (e : (Path r (m * (n + 1)) ℓ → ℂ) ≃ₗ[ℂ] (X ⟶ tensorPow V (m * (n + 1))))
    (he : ∀ i j, i + j + 2 = m * (n + 1) → ∀ v,
      e v ≫ placeNat V (ε_ V V ≫ η_ V V) (m * (n + 1)) i =
        ζ ^ 2 • e (fineTL r (m * (n + 1)) ℓ j *ᵥ v))
    (i : Z ⟶ tensorPow V m) (p : tensorPow V m ⟶ Z) (hip : i ≫ p = 𝟙 Z)
    (h1 : ∀ j, j + 1 < m → i ≫ placeNat V (ε_ V V ≫ η_ V V) m j = 0)
    (x : ℕ → (tensorPow V m ⟶ tensorPow V m))
    (h2 : p ≫ i + ∑ j ∈ Finset.range (m - 1), placeNat V (ε_ V V ≫ η_ V V) m j ≫ x j = 𝟙 _)
    (ρ : Representation ℂ (Braid.BraidGroup (n + 1)) U)
    (c : U →ₗ[ℂ] (Path r (m * (n + 1)) ℓ → ℂ)) (hc : Function.Injective c)
    (hrange : LinearMap.range c = cableSpace r m (n + 1) ℓ)
    (hρ : ∀ (k : Fin n) (u : U), c (ρ (Braid.BraidGroup.σ (n := n + 1) k) u) =
      cableBraid r m (n + 1) ℓ k *ᵥ c u)
    (hd : ClosureContainsSU ρ) : ClosureContainsSU (homRep ℂ X Z (n + 1)) := by
  have hζ0 : ζ ≠ 0 := fun h0 => by
    rw [h0] at hζ
    norm_num at hζ
  have hζm : (ζ ^ (m * m)) ^ 4 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ, one_pow]
  obtain ⟨E, hE⟩ := exists_linearEquiv_cableSpace (pow_ne_zero 2 hζ0) e he i p hip h1 x h2
  have hmem : ∀ u, c u ∈ cableSpace r m (n + 1) ℓ := fun u =>
    hrange ▸ LinearMap.mem_range_self c u
  let φ : U ≃ₗ[ℂ] cableSpace r m (n + 1) ℓ :=
    LinearEquiv.ofBijective (c.codRestrict _ hmem)
      ⟨fun u u' h => hc (congrArg Subtype.val h), fun w => by
        obtain ⟨u, hu⟩ : (w : Path r (m * (n + 1)) ℓ → ℂ) ∈ LinearMap.range c := by
          rw [hrange]
          exact w.2
        exact ⟨u, Subtype.ext hu⟩⟩
  have hφ : ∀ u, ((φ u : cableSpace r m (n + 1) ℓ) : Path r (m * (n + 1)) ℓ → ℂ) = c u :=
    fun u => rfl
  rcases ha with ha | ha
  · refine closureContainsSU_of_generators_rev_inv_smul (ρ := ρ) (φ.trans E)
      (ζ := ζ ^ (m * m)) (k := 4) (by norm_num) hζm (fun j u => ?_) hd
    have hinv : ρ (Braid.BraidGroup.σ (n := n + 1) j)
        (ρ (Braid.BraidGroup.σ (n := n + 1) j)⁻¹ u) = u := by
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
    have hw : ((φ (ρ (Braid.BraidGroup.σ (n := n + 1) j)⁻¹ u) : cableSpace r m (n + 1) ℓ) :
        Path r (m * (n + 1)) ℓ → ℂ) =
        star (cableBraid r m (n + 1) ℓ j) *ᵥ ((φ u : cableSpace r m (n + 1) ℓ) :
          Path r (m * (n + 1)) ℓ → ℂ) := by
      have h3 := hρ j (ρ (Braid.BraidGroup.σ (n := n + 1) j)⁻¹ u)
      rw [hinv] at h3
      rw [hφ, hφ, h3, Matrix.mulVec_mulVec, star_mul_cableBraid, Matrix.one_mulVec]
    rw [map_smul, homRep_apply, rep_σ Z n (Fin.rev j)]
    exact (comp_gen_eq_smul_of_star_cableBraid hζ0 ha hβ e he i p hip E hE (Fin.rev j)
      (k' := j) (by rw [Fin.val_rev]; omega) (φ u) _ hw).symm
  · refine closureContainsSU_of_generators_rev_smul (ρ := ρ) (φ.trans E) (ζ := ζ ^ (m * m))
      (k := 4) (by norm_num) hζm (fun j u => ?_) hd
    rw [map_smul, homRep_apply, rep_σ Z n (Fin.rev j)]
    exact (comp_gen_eq_smul_of_cableBraid hζ0 ha hβ e he i p hip E hE (Fin.rev j)
      (k' := j) (by rw [Fin.val_rev]; omega) (φ u) _ (hρ j u)).symm

end Density

end BraidRep
