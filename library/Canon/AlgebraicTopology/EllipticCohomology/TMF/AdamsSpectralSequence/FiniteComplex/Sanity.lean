import Canon.AlgebraicTopology.Spectrum.Completion
import Canon.AlgebraicTopology.Spectrum.Symmetric.RationalLocalization
import Canon.Lemmas.ComplementaryLemmas.Spectrum.FiniteComplex

/-!
# Finite spectra and their localisations at a prime: examples

Spheres and Moore spectra are finite complexes, a finite complex without homotopy groups is zero,
and the localisation of spectra at a prime is the one given by a Moore spectrum.
-/

namespace ComplementaryLemmas.FiniteComplexSanity

open CategoryTheory Limits MonoidalCategory Pretriangulated ZeroObject

section cells

variable {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ] [MonoidalCategory C]
  [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The finite complexes with one cell, of dimension `n`, are the spheres `Sⁿ`. -/
theorem hasCells_singleton_iff (n : ℤ) (X : C) :
    HasCells [n] X ↔ Nonempty (X ≅ (𝟙_ C)⟦n⟧) := by
  constructor
  · rintro ⟨Y, i, q, a, hY, h⟩
    have : IsIso q := (Triangle.isZero₁_iff_isIso₂ _ h).1 hY
    exact ⟨asIso q⟩
  · rintro ⟨e⟩
    exact ⟨0, 0, e.hom, 0, isZero_zero C, isomorphic_distinguished _ (contractible_distinguished₁ X)
      _ (Triangle.isoMk _ _ (Iso.refl _) (Iso.refl _) e.symm (zero_comp.trans comp_zero.symm)
        (e.hom_inv_id.trans (Category.comp_id _).symm) (zero_comp.trans comp_zero.symm))⟩

/-- A Moore spectrum `S/pᵐ` is a finite complex with cells of dimensions `0` and `1`. -/
theorem hasCells_mooreSpectrum {p m : ℕ} [Fact p.Prime] (M : MooreSpectrum C p m) :
    HasCells [1, 0] M.obj :=
  ⟨𝟙_ C, M.incl, M.bdry, _, (hasCells_singleton_iff 0 _).2 ⟨((shiftFunctorZero C ℤ).app _).symm⟩,
    rot_of_distTriang _ M.distinguished⟩

/-- **Whitehead's theorem** for finite complexes: all maps from finite complexes to a spectrum
without homotopy groups are zero. -/
theorem eq_zero_of_hasCells {X : C} (hX : ∀ (k : ℤ) (f : (𝟙_ C)⟦k⟧ ⟶ X), f = 0) :
    ∀ (l : List ℤ) {Y : C}, HasCells l Y → ∀ f : Y ⟶ X, f = 0
  | [], _, hY, f => hY.eq_of_src f 0
  | n :: l, Y, ⟨_, i, q, a, hl, h⟩, f => by
    obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₂ _ h f (eq_zero_of_hasCells hX l hl (i ≫ f))
    exact (congrArg (q ≫ ·) (hX n g)).trans comp_zero

/-- A finite complex without homotopy groups is zero. -/
theorem isZero_of_hasCells {l : List ℤ} {X : C} (h : HasCells l X)
    (hX : ∀ (k : ℤ) (f : (𝟙_ C)⟦k⟧ ⟶ X), f = 0) : IsZero X :=
  (IsZero.iff_id_eq_zero X).2 (eq_zero_of_hasCells hX l h _)

end cells

section localization

variable {p : ℕ}

/-- The unit `S → S_(p)` of a Moore spectrum for the ring `R = ℤ_(p)` of rational numbers without
`p` in the denominator is a localisation at `p`. -/
theorem isLocalizationAt_unit [Fact p.Prime] {C : Type*} [Category C] [Preadditive C]
    [HasShift C ℤ] [MonoidalCategory C] {R : Subring ℚ}
    (hR : ∀ n : ℤ, IsUnit (n : R) ↔ ¬ (p : ℤ) ∣ n) (M : SubringMooreSpectrum C R) :
    IsLocalizationAt p M.unit := fun k => by
  have h : (IsUnit.submonoid R).comap (Int.castRingHom R) = (Ideal.span {(p : ℤ)}).primeCompl := by
    ext n
    exact (hR n).trans (not_congr Ideal.mem_span_singleton).symm
  exact h ▸ M.isLocalizedModule k

variable [Fact p.Prime] {C : Type*} [Category C] [Preadditive C] [HasShift C ℤ]
  [MonoidalCategory C] {F X : C} {f : F ⟶ X}

/-- The localisation at `p` of a connective spectrum with finitely generated homotopy groups is
connective of finite type. -/
theorem isConnectiveFiniteType_of_isLocalizationAt (hf : IsLocalizationAt p f)
    (h₀ : ∀ k : ℤ, k < 0 → ∀ x : (𝟙_ C)⟦k⟧ ⟶ F, x = 0)
    (hF : ∀ k : ℤ, IsNoetherian ℤ ((𝟙_ C)⟦k⟧ ⟶ F)) : IsConnectiveFiniteType p X where
  eq_zero k hk x := by
    have := hf k
    obtain ⟨⟨a, n⟩, ha⟩ := IsLocalizedModule.surj (Ideal.span {(p : ℤ)}).primeCompl
      (Preadditive.rightComp ((𝟙_ C)⟦k⟧) f).toIntLinearMap x
    refine IsLocalizedModule.smul_injective
      (Preadditive.rightComp ((𝟙_ C)⟦k⟧) f).toIntLinearMap n (ha.trans ?_)
    exact (congrArg _ (h₀ k hk a)).trans ((map_zero _).trans (smul_zero n).symm)
  exists_finset k := FiniteComplex.exists_finset_of_isLocalizationAt hf (hF k)

/-- If the stable homotopy groups of spheres are finitely generated, then a homotopy class of a
finite `p`-local spectrum that is divisible by all powers of `p` is zero. So `X ∨ Hℚ` is never a
finite `p`-local spectrum. -/
theorem eq_zero_of_hasCells_of_isLocalizationAt [HasZeroObject C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (hS : ∀ k n : ℤ, IsNoetherian ℤ ((𝟙_ C)⟦k⟧ ⟶ (𝟙_ C)⟦n⟧)) {l : List ℤ} (hF : HasCells l F)
    (hf : IsLocalizationAt p f) {k : ℤ} (x : (𝟙_ C)⟦k⟧ ⟶ X) (hx : ∀ m : ℕ, ∃ y, p ^ m • y = x) :
    x = 0 :=
  FiniteComplex.eq_zero_of_isLocalizationAt hf (FiniteComplex.isNoetherian_of_hasCells hS k l hF)
    x hx

end localization

end ComplementaryLemmas.FiniteComplexSanity
