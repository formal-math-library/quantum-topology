import Canon.Lemmas.ClassicalLanglands.LineModule.Component
import Canon.Lemmas.ClassicalLanglands.LineModule.GoodFiltration
import Canon.Lemmas.ClassicalLanglands.LineModule.GradedComplex
import Canon.Lemmas.ClassicalLanglands.LineModule.Length
import Canon.Lemmas.ClassicalLanglands.LineModule.OuterCohomology
import Canon.Lemmas.ClassicalLanglands.LineModule.Support
import Canon.Lemmas.ClassicalLanglands.LineModule.SymbolAlgebra

/-!
# Direct images of finitely generated modules along the projective line

Let `M` be a module over the differential operators on the product of a base with the projective
line that is finitely generated over both charts, and let `θ` be a point of the cotangent bundle of
the base. If the covectors over `θ` that vanish along the line do not all belong to the
characteristic variety of `M`, then `θ` belongs to the characteristic variety of the direct image in
degree `0` if and only if one of them does.

The proof compares the direct image with that of the graded module. If it vanishes at `θ`, then the
covectors over `θ` in the characteristic variety are generic points of components. But those are
unions of lines, since characteristic varieties are coisotropic.

## Main result

* `LineSheaf.FormMap.mem_characteristicPrimes_homology_iff_of_finite`
-/

noncomputable section

open MvPolynomial DifferentialFrame DifferentialFrame.Filtration

namespace LineSheaf.FormMap

section Graded

variable {R D M₀ M₁ M : Type*} [CommRing R] [IsNoetherianRing R] [Ring D] {n : ℕ}
  [AddCommGroup M₀] [Module D M₀] [AddCommGroup M₁] [Module D M₁]
  [AddCommGroup M] [Module D M] {L : LineSheaf D M₀ M₁ M} {f : L.FormMap}
  {Φ : DifferentialFrame R D n} (F : f.LineFiltration Φ)
  {T : Type*} [CommRing T] [Algebra (MvPolynomial (Fin n) R) T]
  [Module T F.fil₀.Gr] [IsScalarTower (MvPolynomial (Fin n) R) T F.fil₀.Gr]
  [Module.Finite T F.fil₀.Gr]
  [Module T F.fil₁.Gr] [IsScalarTower (MvPolynomial (Fin n) R) T F.fil₁.Gr]
  [Module.Finite T F.fil₁.Gr] {t ξ : T}
  (hT : Algebra.adjoin (MvPolynomial (Fin n) R) {t, ξ} = ⊤)
  (hop : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x)
  (ht₀ : ∀ y, F.gr.coord₀ y = t • y) (hξ₀ : ∀ y, F.symbol.op₀ y = ξ • y)
  (ht₁ : ∀ y, F.gr.coord₁ y = t • y) (hξ₁ : ∀ y, F.symbol.op₁ y = ξ • y)

include hT hop ht₀ hξ₀ ht₁ hξ₁

/-- A point over which no covector vanishes along the line does not belong to the characteristic
variety of the direct image. -/
theorem LineFiltration.notMem_characteristicPrimes_homology
    (θ : PrimeSpectrum (MvPolynomial (Fin n) R))
    (hθ₀ : ∀ q ∈ Module.support T F.fil₀.Gr, ξ ∈ q.asIdeal →
      q.comap (algebraMap (MvPolynomial (Fin n) R) T) ≠ θ)
    (hθ₁ : ∀ q ∈ Module.support T F.fil₁.Gr, ξ ∈ q.asIdeal →
      q.comap (algebraMap (MvPolynomial (Fin n) R) T) ≠ θ) :
    θ ∉ Φ.characteristicPrimes (f.d.Homology f.e) := by
  have h1 := F.symbol.finite_homology (F.symbol_op_coord hop) hT ht₀ hξ₀ hT ht₁ hξ₁
  have h2 := F.symbol.notMem_support_homology (F.symbol_op_coord hop) hT ht₀ hξ₀ hT ht₁ hξ₁ θ
    hθ₀ hθ₁
  have h3 : Module.Finite (MvPolynomial (Fin n) R)
      ((grMap _ _ _ F.d_mem).Homology (grMap _ _ _ F.e_mem)) := .equiv F.grHomology.symm
  obtain ⟨K, hK, hle⟩ := exists_isGood_homology F.d_mem F.e_mem f.e_comp_d h3
  rw [hK.characteristicPrimes_eq]
  intro hθ
  rw [Module.support_eq_zeroLocus] at h2
  refine h2 (le_trans ?_ (hle.trans hθ))
  exact F.grHomology.symm.toLinearMap.annihilator_le_of_surjective F.grHomology.symm.surjective

/-- Where the direct image vanishes, all covectors that vanish along the line are generic points of
components of the characteristic variety. -/
theorem LineFiltration.mem_minimalPrimes (θ : PrimeSpectrum (MvPolynomial (Fin n) R))
    (hθ₀ : ∀ q ∈ Module.support T F.fil₀.Gr, ξ ∈ q.asIdeal →
      q.comap (algebraMap (MvPolynomial (Fin n) R) T) ≤ θ →
        q.comap (algebraMap (MvPolynomial (Fin n) R) T) = θ)
    (hθ₁ : ∀ q ∈ Module.support T F.fil₁.Gr, ξ ∈ q.asIdeal →
      q.comap (algebraMap (MvPolynomial (Fin n) R) T) ≤ θ →
        q.comap (algebraMap (MvPolynomial (Fin n) R) T) = θ)
    {g₀ : Polynomial (MvPolynomial (Fin n) R)} (hg₀ : g₀ ∉ θ.asIdeal.map Polynomial.C) {a₀ : T}
    (hga₀ : Polynomial.aeval t g₀ + a₀ * ξ ∈ Module.annihilator T F.fil₀.Gr)
    {g₁ : Polynomial (MvPolynomial (Fin n) R)} (hg₁ : g₁ ∉ θ.asIdeal.map Polynomial.C) {a₁ : T}
    (hga₁ : Polynomial.aeval t g₁ + a₁ * ξ ∈ Module.annihilator T F.fil₁.Gr)
    (hker : θ ∉ Φ.characteristicPrimes (LinearMap.ker f.d))
    (hhom : θ ∉ Φ.characteristicPrimes (f.d.Homology f.e)) :
    (∀ q ∈ Module.support T F.fil₀.Gr, ξ ∈ q.asIdeal →
      q.comap (algebraMap (MvPolynomial (Fin n) R) T) = θ →
        q.asIdeal ∈ (Module.annihilator T F.fil₀.Gr).minimalPrimes) ∧
    (∀ q ∈ Module.support T F.fil₁.Gr, ξ ∈ q.asIdeal →
      q.comap (algebraMap (MvPolynomial (Fin n) R) T) = θ →
        q.asIdeal ∈ (Module.annihilator T F.fil₁.Gr).minimalPrimes) := by
  have h1 := F.symbol.finite_homology (F.symbol_op_coord hop) hT ht₀ hξ₀ hT ht₁ hξ₁
  have h2 := F.symbol.finite_coker (F.symbol_op_coord hop) hT ht₀ hξ₀ ht₁ hξ₁
  have h3 := F.symbol.notMem_support_coker (F.symbol_op_coord hop) hT ht₀ hξ₀ ht₁ hξ₁ θ hg₀ hga₀
  have h4 : Module.Finite (MvPolynomial (Fin n) R)
      ((grMap _ _ _ F.d_mem).Homology (grMap _ _ _ F.e_mem)) := .equiv F.grHomology.symm
  refine F.symbol.mem_minimalPrimes (F.symbol_op_coord hop) hT ht₀ hξ₀ hT ht₁ hξ₁ θ hθ₀ hθ₁ hg₀ hga₀
    hg₁ hga₁ ?_
  have h5 := length_ker_grMap_eq F.d_mem F.e_mem f.e_comp_d h4 (by rwa [F.range_grMap_e]) θ
    (by rwa [F.range_grMap_e]) hker hhom
  exact ((F.grKer.lengthAt_eq θ.asIdeal).symm.trans h5).trans (F.grHomology.lengthAt_eq θ.asIdeal)

end Graded

variable {R D E₀ E₁ M₀ M₁ M : Type*} [CommRing R] [IsNoetherianRing R] [Algebra ℚ R] [Ring D]
  [Ring E₀] [Ring E₁] {n : ℕ} [AddCommGroup M₀] [Module D M₀] [AddCommGroup M₁] [Module D M₁]
  [AddCommGroup M] [Module D M] [Module E₀ M₀] [Module E₁ M₁]
  {L : LineSheaf D M₀ M₁ M} {f : L.FormMap} {Φ : DifferentialFrame R D n}
  {Ψ₀ : DifferentialFrame (Polynomial R) E₀ (n + 1)}
  {Ψ₁ : DifferentialFrame (Polynomial R) E₁ (n + 1)}

attribute [local instance] lineAlgebra

/-- **Direct images of finitely generated modules** along the projective line. -/
theorem mem_characteristicPrimes_homology_iff_of_finite [Module.Finite E₀ M₀] [Module.Finite E₁ M₁]
    (h₀ : IsLineChart Φ Ψ₀ L.coord₀ f.op₀)
    (h₁ : IsLineChart Φ Ψ₁ L.coord₁ f.op₁) (h : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x)
    {θ : PrimeSpectrum (MvPolynomial (Fin n) R)}
    (hθ₀ : ∃ q, q ∉ Ψ₀.characteristicPrimes M₀ ∧ X (Fin.last n) ∈ q.asIdeal ∧
      q.comap (lineSymbol R n) = θ)
    (hθ₁ : ∃ q, q ∉ Ψ₁.characteristicPrimes M₁ ∧ X (Fin.last n) ∈ q.asIdeal ∧
      q.comap (lineSymbol R n) = θ) :
    θ ∈ Φ.characteristicPrimes (f.d.Homology f.e) ↔
      (∃ q ∈ Ψ₀.characteristicPrimes M₀, X (Fin.last n) ∈ q.asIdeal ∧
        q.comap (lineSymbol R n) = θ) ∨
      ∃ q ∈ Ψ₁.characteristicPrimes M₁, X (Fin.last n) ∈ q.asIdeal ∧
        q.comap (lineSymbol R n) = θ := by
  obtain ⟨G₀, G₁, ⟨fil₀, fil₁, fil, a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩, hG₀, hG₁, hF₀, hF₁⟩ :=
    exists_lineFiltration h₀ h₁ h
  obtain rfl : fil₀ = h₀.restrict G₀ := hF₀
  obtain rfl : fil₁ = h₁.restrict G₁ := hF₁
  let F : f.LineFiltration Φ := ⟨_, _, fil, a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩
  have : Module.Finite (MvPolynomial (Fin (n + 1)) (Polynomial R)) (h₀.restrict G₀).Gr := hG₀
  have : Module.Finite (MvPolynomial (Fin (n + 1)) (Polynomial R)) (h₁.restrict G₁).Gr := hG₁
  have hs₀ : Ψ₀.characteristicPrimes M₀ =
      Module.support (MvPolynomial (Fin (n + 1)) (Polynomial R)) (h₀.restrict G₀).Gr := by
    rw [hG₀.characteristicPrimes_eq, Module.support_eq_zeroLocus]
    rfl
  have hs₁ : Ψ₁.characteristicPrimes M₁ =
      Module.support (MvPolynomial (Fin (n + 1)) (Polynomial R)) (h₁.restrict G₁).Gr := by
    rw [hG₁.characteristicPrimes_eq, Module.support_eq_zeroLocus]
    rfl
  constructor
  · contrapose!
    rintro ⟨hq₀, hq₁⟩
    rw [hs₀] at hq₀
    rw [hs₁] at hq₁
    exact F.notMem_characteristicPrimes_homology adjoin_lineSymbol h (h₀.grMap_coord G₀ a₁)
      (h₀.grMap_op G₀ a₃) (h₁.grMap_coord G₁ a₂) (h₁.grMap_op G₁ a₄) θ hq₀ hq₁
  · intro hθ
    have : WellFoundedLT (PrimeSpectrum (MvPolynomial (Fin n) R)) :=
      StrictMono.wellFoundedLT (f := fun p => p.asIdeal.height) fun _ _ hpq =>
        Ideal.height_strict_mono_of_isPrime_of_isPrime hpq
    obtain ⟨θ', hle, hmin⟩ := exists_minimal_le_of_wellFoundedLT (fun θ =>
      (∃ q ∈ Ψ₀.characteristicPrimes M₀, X (Fin.last n) ∈ q.asIdeal ∧
        q.comap (lineSymbol R n) = θ) ∨
      ∃ q ∈ Ψ₁.characteristicPrimes M₁, X (Fin.last n) ∈ q.asIdeal ∧
        q.comap (lineSymbol R n) = θ) θ hθ
    refine mem_characteristicPrimes_of_le hle ?_
    by_contra hhom
    have hg₀ : lineGeneric θ' ∉ Ψ₀.characteristicPrimes M₀ := fun hc => by
      obtain ⟨q, hq, hX, rfl⟩ := hθ₀
      exact hq (mem_characteristicPrimes_of_le (lineGeneric_le hX hle) hc)
    have hg₁ : lineGeneric θ' ∉ Ψ₁.characteristicPrimes M₁ := fun hc => by
      obtain ⟨q, hq, hX, rfl⟩ := hθ₁
      exact hq (mem_characteristicPrimes_of_le (lineGeneric_le hX hle) hc)
    have hker := f.notMem_characteristicPrimes_ker h₀ h₁.d_t Φ.exists_nsmul_eq_one
      (X_last_mem_lineGeneric θ') hg₀
    rw [comap_lineGeneric] at hker
    rw [hG₀.characteristicPrimes_eq] at hg₀
    rw [hG₁.characteristicPrimes_eq] at hg₁
    obtain ⟨s₀, hs₀', hsg₀⟩ := Set.not_subset.1 hg₀
    obtain ⟨s₁, hs₁', hsg₁⟩ := Set.not_subset.1 hg₁
    obtain ⟨u₀, hu₀⟩ := exists_eq_lineExtend s₀
    obtain ⟨u₁, hu₁⟩ := exists_eq_lineExtend s₁
    have key := F.mem_minimalPrimes adjoin_lineSymbol h (h₀.grMap_coord G₀ a₁)
      (h₀.grMap_op G₀ a₃) (h₁.grMap_coord G₁ a₂) (h₁.grMap_op G₁ a₄) θ'
      (fun q hq hX hq' => hmin.eq_of_le (.inl ⟨q, by rwa [hs₀], hX, rfl⟩) hq')
      (fun q hq hX hq' => hmin.eq_of_le (.inr ⟨q, by rwa [hs₁], hX, rfl⟩) hq')
      (g₀ := lineRestrict R n s₀) hsg₀ (a₀ := u₀) (by rwa [aeval_eq_lineExtend, ← hu₀])
      (g₁ := lineRestrict R n s₁) hsg₁ (a₁ := u₁) (by rwa [aeval_eq_lineExtend, ← hu₁]) hker hhom
    obtain ⟨q, hq, hX, rfl⟩ | ⟨q, hq, hX, rfl⟩ := hmin.prop
    · refine hsg₀ (h₀.mem_map_C hG₀ (key.1 q (by rwa [← hs₀]) hX rfl) hX ?_)
      rw [hG₀.characteristicPrimes_eq] at hq
      exact (Ideal.add_mem_iff_left _ (Ideal.mul_mem_left _ u₀ hX)).1 (hu₀ ▸ hq hs₀')
    · refine hsg₁ (h₁.mem_map_C hG₁ (key.2 q (by rwa [← hs₁]) hX rfl) hX ?_)
      rw [hG₁.characteristicPrimes_eq] at hq
      exact (Ideal.add_mem_iff_left _ (Ideal.mul_mem_left _ u₁ hX)).1 (hu₁ ▸ hq hs₁')

end LineSheaf.FormMap
