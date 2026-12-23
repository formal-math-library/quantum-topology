import Canon.AlgebraicTopology.Chromatic.BousfieldClass
import Canon.AlgebraicTopology.Spectrum.Symmetric.Ring
import Mathlib.Algebra.Ring.NegOnePow
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe u v w

open CategoryTheory MonoidalCategory

noncomputable section

namespace ComplementaryLemmas

/-- A multiplicative homology theory on the objects of a symmetric monoidal additive category `T`,
such as the stable homotopy category: spheres `Sᵏ`, `k ∈ ℤ`, with `S⁰ ≅ 𝕊` and `Sᵏ ∧ Sˡ ≅ Sᵏ⁺ˡ`
(unital, associative and graded commutative), and a ring object `H` with `π₀H ≅ A` as a ring, where
`πₖ = [Sᵏ, −]`. The other groups `πₖH` are arbitrary. The theory is ordinary when they vanish, see
`OrdinarySetting` below.
See more: Schwede, Symmetric spectra, §II.6.2, p. 281, prose (before Proposition 6.25).
Catalogue: ht-con-exterior-cross-product-in-homology-and-cohomology. -/
structure MultiplicativeTheory (T : Type w) [Category.{v} T] [Preadditive T] [MonoidalCategory T]
    [MonoidalPreadditive T] [SymmetricCategory T] (A : Type u) [Ring A] where
  /-- The spheres `Sᵏ`, `k ∈ ℤ`. -/
  sphere : ℤ → T
  /-- `S⁰ ≅ 𝕊`. -/
  sphereZero : sphere 0 ≅ 𝟙_ T
  /-- `Sᵏ ∧ᴸ Sˡ ≅ Sᵏ⁺ˡ`. -/
  sphereAdd (k l : ℤ) : sphere k ⊗ sphere l ≅ sphere (k + l)
  /-- `S⁰ ∧ Sᵏ ≅ Sᵏ` is `S⁰ ≅ 𝕊` followed by the left unitor. -/
  sphereAdd_zero_left (k : ℤ) : (sphereAdd 0 k).hom =
    (sphereZero.hom ▷ sphere k) ≫ (λ_ (sphere k)).hom ≫
      eqToHom (congrArg sphere (zero_add k).symm)
  /-- `Sᵏ ∧ S⁰ ≅ Sᵏ` is `S⁰ ≅ 𝕊` followed by the right unitor. -/
  sphereAdd_zero_right (k : ℤ) : (sphereAdd k 0).hom =
    (sphere k ◁ sphereZero.hom) ≫ (ρ_ (sphere k)).hom ≫
      eqToHom (congrArg sphere (add_zero k).symm)
  /-- `(Sᵏ ∧ Sˡ) ∧ Sᵐ ≅ Sᵏ⁺ˡ⁺ᵐ` agrees with `Sᵏ ∧ (Sˡ ∧ Sᵐ) ≅ Sᵏ⁺ˡ⁺ᵐ` through `α_`. -/
  sphereAdd_assoc (k l m : ℤ) : ((sphereAdd k l).hom ▷ sphere m) ≫ (sphereAdd (k + l) m).hom =
    (α_ _ _ _).hom ≫ (sphere k ◁ (sphereAdd l m).hom) ≫ (sphereAdd k (l + m)).hom ≫
      eqToHom (congrArg sphere (add_assoc k l m).symm)
  /-- The twist `τ̄ : Sᵏ ∧ Sˡ ≅ Sˡ ∧ Sᵏ` is `(−1)ᵏˡ` under `Sᵏ ∧ Sˡ ≅ Sᵏ⁺ˡ` and `Sˡ ∧ Sᵏ ≅ Sˡ⁺ᵏ`. -/
  sphereAdd_comm (k l : ℤ) : (β_ (sphere k) (sphere l)).hom ≫ (sphereAdd l k).hom =
    (k * l).negOnePow • ((sphereAdd k l).hom ≫ eqToHom (congrArg sphere (add_comm k l)))
  /-- The ring object `H`. -/
  coeffSpectrum : T
  /-- The multiplication `μ : H ∧ᴸ H → H`. -/
  μ : coeffSpectrum ⊗ coeffSpectrum ⟶ coeffSpectrum
  /-- The unit `ι : 𝕊 → H`. -/
  ι : 𝟙_ T ⟶ coeffSpectrum
  /-- `μ` is associative: `μ ∘ (μ ∧ H) = μ ∘ (H ∧ μ)` through the associator. -/
  μ_assoc : (μ ▷ coeffSpectrum) ≫ μ = (α_ _ _ _).hom ≫ (_ ◁ μ) ≫ μ
  /-- `ι` is a left unit for `μ`: `μ ∘ (ι ∧ H)` is the left unitor. -/
  ι_μ : (ι ▷ coeffSpectrum) ≫ μ = (λ_ _).hom
  /-- `ι` is a right unit for `μ`: `μ ∘ (H ∧ ι)` is the right unitor. -/
  μ_ι : (coeffSpectrum ◁ ι) ≫ μ = (ρ_ _).hom
  /-- The isomorphism `π₀H ≅ A`. -/
  coeff : (sphere 0 ⟶ coeffSpectrum) ≃+ A
  /-- `π₀H ≅ A` sends the unit `S⁰ ≅ 𝕊 → H` to `1`. -/
  coeff_one : coeff (sphereZero.hom ≫ ι) = 1
  /-- `π₀H ≅ A` sends the product `S⁰ ≅ S⁰ ∧ S⁰ → H ∧ H → H` of `x` and `y` to
  `coeff x * coeff y`. -/
  coeff_mul (x y : sphere 0 ⟶ coeffSpectrum) :
    coeff (eqToHom (congrArg sphere (add_zero (0 : ℤ)).symm) ≫ (sphereAdd 0 0).inv ≫
      (x ⊗ₘ y) ≫ μ) = coeff x * coeff y

namespace MultiplicativeTheory

variable {T : Type w} [Category.{v} T] [Preadditive T] [MonoidalCategory T]
  [MonoidalPreadditive T] [SymmetricCategory T] {A : Type u} [Ring A] (S : MultiplicativeTheory T A)

/-- The theory is ordinary: `πₖH = 0` for `k ≠ 0` (the dimension axiom).
See more: Schwede, Symmetric spectra, §II.6.2, p. 281, prose (before Proposition 6.25).
Catalogue: ht-con-exterior-cross-product-in-homology-and-cohomology. -/
def IsOrdinary : Prop := ∀ k : ℤ, k ≠ 0 → ∀ x : S.sphere k ⟶ S.coeffSpectrum, x = 0

/-- The homology `Hₖ(X) = πₖ(H ∧ᴸ X) = [Sᵏ, H ∧ᴸ X]` of the theory. For `H = HA` it is
ordinary homology `Hₖ(X, A)`.
See more: Schwede, Symmetric spectra, §II.6.2, p. 281, prose (before Proposition 6.25).
Catalogue: ht-con-exterior-cross-product-in-homology-and-cohomology. -/
abbrev homology (X : T) (k : ℤ) : Type v := S.sphere k ⟶ S.coeffSpectrum ⊗ X

/-- The cohomology `Hᵏ(X) = [X, H]₋ₖ = [S⁻ᵏ ∧ᴸ X, H]` of the theory. For `H = HA` it is
ordinary cohomology `Hᵏ(X, A)`.
See more: Schwede, Symmetric spectra, §II.6.2, p. 281, prose (before Proposition 6.25).
Catalogue: ht-con-exterior-cross-product-in-homology-and-cohomology. -/
abbrev cohomology (X : T) (k : ℤ) : Type v := S.sphere (-k) ⊗ X ⟶ S.coeffSpectrum

/-- The exterior product in homology `× : Hₖ(X) ⊗ Hₗ(Y) → Hₖ₊ₗ(X ∧ᴸ Y)`, (6.7) at `E = H`:
`x × y` is `Sᵏ⁺ˡ ≅ Sᵏ ∧ Sˡ → (H ∧ X) ∧ (H ∧ Y) → (H ∧ H) ∧ (X ∧ Y) → H ∧ (X ∧ Y)`, the middle map
twisting `X` past `H`, the last `μ ∧ X ∧ Y`; biadditive.
See more: Schwede, Symmetric spectra, §II.6.2, p. 281, prose (before Proposition 6.25).
Catalogue: ht-con-exterior-cross-product-in-homology-and-cohomology. -/
def homologyCross {X Y : T} {k l : ℤ} :
    S.homology X k →+ S.homology Y l →+ S.homology (X ⊗ Y) (k + l) :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => (S.sphereAdd k l).inv ≫ (x ⊗ₘ y) ≫
      tensorμ _ _ _ _ ≫ (S.μ ▷ (X ⊗ Y))) fun y y' => by
        simp only [MonoidalPreadditive.tensor_add, Preadditive.add_comp, Preadditive.comp_add])
    fun x x' => AddMonoidHom.ext fun y => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, MonoidalPreadditive.add_tensor,
        Preadditive.add_comp, Preadditive.comp_add]

/-- The exterior product in cohomology `× : Hᵏ(X) ⊗ Hˡ(Y) → Hᵏ⁺ˡ(X ∧ᴸ Y)`, (6.8) at `E = H`:
`f × g` is `S⁻⁽ᵏ⁺ˡ⁾ ∧ X ∧ Y ≅ (S⁻ᵏ ∧ S⁻ˡ) ∧ (X ∧ Y) → (S⁻ᵏ ∧ X) ∧ (S⁻ˡ ∧ Y) → H ∧ H → H`, twisting
`S⁻ˡ` past `X`, then `f ∧ g`, then `μ`; biadditive.
See more: Schwede, Symmetric spectra, §II.6.2, p. 281, prose (before Proposition 6.25).
Catalogue: ht-con-exterior-cross-product-in-homology-and-cohomology. -/
def cohomologyCross {X Y : T} {k l : ℤ} :
    S.cohomology X k →+ S.cohomology Y l →+ S.cohomology (X ⊗ Y) (k + l) :=
  AddMonoidHom.mk' (fun f => AddMonoidHom.mk' (fun g =>
      ((eqToHom (congrArg S.sphere (by omega : -(k + l) = -k + -l)) ≫
        (S.sphereAdd (-k) (-l)).inv) ▷ (X ⊗ Y)) ≫ tensorμ _ _ _ _ ≫ (f ⊗ₘ g) ≫ S.μ)
      fun g g' => by
        simp only [MonoidalPreadditive.tensor_add, Preadditive.add_comp, Preadditive.comp_add])
    fun f f' => AddMonoidHom.ext fun g => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply, MonoidalPreadditive.add_tensor,
        Preadditive.add_comp, Preadditive.comp_add]

/-- The class `[a] ∈ H₀(𝕊) = [S⁰, H ∧ 𝕊]` of `a ∈ A ≅ π₀H`.
See more: Schwede, Symmetric spectra, §II.6.2, p. 281, prose (after Proposition 6.25).
Catalogue: ht-con-exterior-cross-product-in-homology-and-cohomology. -/
def homologyClass (a : A) : S.homology (𝟙_ T) 0 := S.coeff.symm a ≫ (ρ_ S.coeffSpectrum).inv

/-- The class `[a] ∈ H⁰(𝕊) = [S⁰ ∧ 𝕊, H]` of `a ∈ A ≅ π₀H`.
See more: Schwede, Symmetric spectra, §II.6.2, p. 281, prose (after Proposition 6.25).
Catalogue: ht-con-exterior-cross-product-in-homology-and-cohomology. -/
def cohomologyClass (a : A) : S.cohomology (𝟙_ T) 0 := (ρ_ (S.sphere 0)).hom ≫ S.coeff.symm a

/-- The right action of `A` on `Hₖ(X)`, (6.12) at `E = H`: `x · a = x × [a]` with `[a] ∈ H₀(𝕊)`,
transported along `X ∧ 𝕊 ≅ X` and `k + 0 = k`.
See more: Schwede, Symmetric spectra, §II.6.2, p. 281, prose (after Proposition 6.25).
Catalogue: ht-con-exterior-cross-product-in-homology-and-cohomology. -/
def homologyActRight {X : T} {k : ℤ} (x : S.homology X k) (a : A) : S.homology X k :=
  eqToHom (congrArg S.sphere (add_zero k).symm) ≫ S.homologyCross x (S.homologyClass a) ≫
    (S.coeffSpectrum ◁ (ρ_ X).hom)

/-- The left action of `A` on `Hₖ(X)`: `a · x` is `Sᵏ ≅ 𝕊 ∧ Sᵏ → H ∧ Sᵏ → H ∧ H ∧ X → H ∧ X`, by
`a ∈ A ≅ π₀H`, then `H ∧ x`, then `μ ∧ X`.
See more: Schwede, Symmetric spectra, §II.6.2, p. 281, prose (after Proposition 6.25).
Catalogue: ht-con-exterior-cross-product-in-homology-and-cohomology. -/
def homologyActLeft {X : T} {k : ℤ} (a : A) (x : S.homology X k) : S.homology X k :=
  (λ_ (S.sphere k)).inv ≫ ((S.sphereZero.inv ≫ S.coeff.symm a) ▷ S.sphere k) ≫
    (S.coeffSpectrum ◁ x) ≫ (α_ _ _ _).inv ≫ (S.μ ▷ X)

/-- The right action of `A` on `Hᵏ(X)`: `f · a = f × [a]` with `[a] ∈ H⁰(𝕊)`, transported along
`X ≅ X ∧ 𝕊` and `k + 0 = k`.
See more: Schwede, Symmetric spectra, §II.6.2, p. 281, prose (after Proposition 6.25).
Catalogue: ht-con-exterior-cross-product-in-homology-and-cohomology. -/
def cohomologyActRight {X : T} {k : ℤ} (f : S.cohomology X k) (a : A) : S.cohomology X k :=
  (eqToHom (congrArg S.sphere (by rw [add_zero])) ⊗ₘ (ρ_ X).inv) ≫
    S.cohomologyCross f (S.cohomologyClass a)

/-- The left action of `A` on `Hᵏ(X)`: `a · g = [a] × g` with `[a] ∈ H⁰(𝕊)`, transported along
`X ≅ 𝕊 ∧ X` and `0 + k = k`.
See more: Schwede, Symmetric spectra, §II.6.2, p. 281, prose (after Proposition 6.25).
Catalogue: ht-con-exterior-cross-product-in-homology-and-cohomology. -/
def cohomologyActLeft {X : T} {k : ℤ} (a : A) (g : S.cohomology X k) : S.cohomology X k :=
  (eqToHom (congrArg S.sphere (by rw [zero_add])) ⊗ₘ (λ_ X).inv) ≫
    S.cohomologyCross (S.cohomologyClass a) g

/-- The Kronecker pairing `⟨−, −⟩ : Hᵏ(X) ⊗ Hₖ(X) → A`, (6.16) at `E = H`, `m = 0`:
`⟨f, x⟩ = (H × f)_*(x) ∈ π₀H ≅ A`, i.e. `S⁰ ≅ S⁻ᵏ ∧ Sᵏ → S⁻ᵏ ∧ H ∧ X → H ∧ (S⁻ᵏ ∧ X) → H ∧ H → H`
(`S⁻ᵏ ∧ x`, twist `S⁻ᵏ` past `H`, `H ∧ f`, `μ`); for `H = HA` and `A = 𝔽ₚ` this is (10.20).
See more: Schwede, Symmetric spectra, p. 324–325, unnumbered (equations 10.20, 10.21).
Catalogue: ht-con-kronecker-pairing-3. -/
def kroneckerPairing (X : T) (k : ℤ) :
    TensorProduct ℤ (S.cohomology X k) (S.homology X k) →+ A :=
  TensorProduct.liftAddHom (AddMonoidHom.mk' (fun f => AddMonoidHom.mk' (fun x => S.coeff
      (eqToHom (congrArg S.sphere (neg_add_cancel k).symm) ≫ (S.sphereAdd (-k) k).inv ≫
        (S.sphere (-k) ◁ x) ≫ (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ X) ≫ (α_ _ _ _).hom ≫
          (S.coeffSpectrum ◁ f) ≫ S.μ)) fun x x' => by
        simp only [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp,
          Preadditive.comp_add, map_add])
    fun f f' => AddMonoidHom.ext fun x => by
      simp only [AddMonoidHom.mk'_apply, AddMonoidHom.add_apply,
        MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add, map_add])
    fun r f x => by rw [map_zsmul, map_zsmul]; rfl

/-- The inverse of `S⁰ ∧ Sᵏ ≅ Sᵏ` is the inverse of the left unitor, followed by `𝕊 ≅ S⁰`.
See more: Schwede, Symmetric spectra, §II.6.2, p. 281, prose (before Proposition 6.25).
Catalogue: ht-con-adjoint-of-the-kronecker-pairing. -/
theorem sphereAdd_zero_left_inv (k : ℤ) : (S.sphereAdd 0 k).inv =
    eqToHom (congrArg S.sphere (zero_add k)) ≫ (λ_ (S.sphere k)).inv ≫
      (S.sphereZero.inv ▷ S.sphere k) := by
  rw [← cancel_epi (S.sphereAdd 0 k).hom, Iso.hom_inv_id, S.sphereAdd_zero_left]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
    Iso.hom_inv_id_assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight]

/-- The relation `⟨f, a · x⟩ = a · ⟨f, x⟩` of p. 281, (6.18) at `E = H`: the map `⟨f, −⟩` is linear
for the left action of `A` on `Hₖ(X)`.
See more: Schwede, Symmetric spectra, §II.6.2, p. 281, prose (before (6.27)).
Catalogue: ht-con-adjoint-of-the-kronecker-pairing. -/
private theorem kroneckerPairing_homologyActLeft (X : T) (k : ℤ) (f : S.cohomology X k) (a : A)
    (x : S.homology X k) :
    S.kroneckerPairing X k (f ⊗ₜ S.homologyActLeft a x) =
      a * S.kroneckerPairing X k (f ⊗ₜ x) := by
  have hΨ : (S.sphere (-k) ◁ ((α_ _ _ X).inv ≫ (S.μ ▷ X))) ≫ ((α_ _ _ _).inv ≫
      ((β_ _ _).hom ▷ X) ≫ (α_ _ _ _).hom ≫ (S.coeffSpectrum ◁ f) ≫ S.μ) =
      (α_ _ _ _).inv ≫ ((β_ _ _).hom ▷ _) ≫ (α_ _ _ _).hom ≫ (S.coeffSpectrum ◁ ((α_ _ _ _).inv ≫
        ((β_ _ _).hom ▷ X) ≫ (α_ _ _ _).hom ≫ (S.coeffSpectrum ◁ f) ≫ S.μ)) ≫ S.μ := by
    have e1 : (S.sphere (-k) ◁ (S.μ ▷ X)) ≫ (α_ _ _ X).inv ≫ ((β_ _ _).hom ▷ X) ≫
        (α_ _ _ X).hom ≫ (S.coeffSpectrum ◁ f) ≫ S.μ = (α_ _ _ X).inv ≫
          ((β_ _ _).hom ▷ X) ≫ (α_ _ _ _).hom ≫ (_ ◁ f) ≫ (S.μ ▷ _) ≫ S.μ := by
      rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
        BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
        associator_naturality_left_assoc, ← whisker_exchange_assoc]
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, e1, S.μ_assoc,
      BraidedCategory.braiding_tensor_right_hom]
    monoidal
  simp only [kroneckerPairing, TensorProduct.liftAddHom_tmul, AddMonoidHom.mk'_apply]
  conv_rhs => rw [← S.coeff.apply_symm_apply a]
  rw [← S.coeff_mul]
  congr 1
  rw [homologyActLeft, sphereAdd_zero_left_inv]
  simp only [eqToHom_refl, Category.id_comp, tensorHom_def, Category.assoc,
    ← comp_whiskerRight_assoc]
  rw [MonoidalCategory.whiskerLeft_comp] at hΨ
  simp only [Category.assoc] at hΨ
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [hΨ, associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_right, braiding_tensorUnit_right,
    comp_whiskerRight_assoc]
  conv_rhs => rw [← whisker_exchange_assoc, ← whisker_exchange_assoc]
  monoidal

/-- The `A`-dual `Hom_A(Hₖ(X), A)` of (6.27): the additive maps `φ` with
`φ (a · x) = a · φ x` for the left action `homologyActLeft`. Schwede writes `Hom_{mod-A}`; with his
`⟨f, x⟩ = (H × f)_*(x)` the relation that holds for every `f` is `⟨f, a · x⟩ = a · ⟨f, x⟩`.
See more: Schwede, Symmetric spectra, §II.6.2, (6.27).
Catalogue: ht-con-adjoint-of-the-kronecker-pairing. -/
def homologyDual (X : T) (k : ℤ) : AddSubgroup (S.homology X k →+ A) where
  carrier := {φ | ∀ (a : A) (x : S.homology X k), φ (S.homologyActLeft a x) = a * φ x}
  add_mem' {φ ψ} hφ hψ a x := by
    simp only [AddMonoidHom.add_apply, hφ a x, hψ a x, mul_add]
  zero_mem' a x := by simp only [AddMonoidHom.zero_apply, mul_zero]
  neg_mem' {φ} hφ a x := by simp only [AddMonoidHom.neg_apply, hφ a x, mul_neg]

/-- The adjoint of the Kronecker pairing, (6.27): `Hᵏ(X) → Hom_A(Hₖ(X), A)`, `f ↦ ⟨f, −⟩`, into the
`A`-linear maps (`homologyDual`). For `A = 𝔽ₚ` every additive map is `𝔽ₚ`-linear, so for `H = H𝔽ₚ`
this is `Hᵏ(X, 𝔽ₚ) → Hₖ(X, 𝔽ₚ)^∨` of (10.20).
See more: Schwede, Symmetric spectra, §II.6.2, (6.27).
See more: Schwede, Symmetric spectra, p. 324–325, unnumbered (equations 10.20, 10.21).
Catalogue: ht-con-adjoint-of-the-kronecker-pairing, ht-con-kronecker-pairing-3. -/
def kroneckerAdjoint (X : T) (k : ℤ) : S.cohomology X k →+ S.homologyDual X k :=
  AddMonoidHom.mk'
    (fun f => ⟨(S.kroneckerPairing X k).comp (TensorProduct.mk ℤ _ _ f).toAddMonoidHom,
      fun a x => S.kroneckerPairing_homologyActLeft X k f a x⟩)
    fun f f' => Subtype.ext <| AddMonoidHom.ext fun x => by
      simp only [AddSubgroup.coe_add, AddMonoidHom.coe_comp, Function.comp_apply,
        LinearMap.toAddMonoidHom_coe, map_add, LinearMap.add_apply, TensorProduct.mk_apply,
        AddMonoidHom.add_apply]

end MultiplicativeTheory

end ComplementaryLemmas

namespace SSet.SymmetricSpectrum

/-- The setting of ordinary homology and cohomology with coefficients in a ring `A`: the stable
homotopy category `T` with the derived smash product, as the localization `γ : Sp^Σ → T` of the
symmetric spectra at the stable equivalences, its spheres `Sᵏ` with `S¹ ≅ γ(Σ^∞S¹)`, and the
Eilenberg–MacLane ring spectrum `HA`, with `π₀HA ≅ A` as a ring and `πₖHA = 0` for `k ≠ 0`.
See more: Schwede, Symmetric spectra, §II.6.2, p. 281, prose (before Proposition 6.25).
Catalogue: ht-con-exterior-cross-product-in-homology-and-cohomology. -/
structure OrdinarySetting (T : Type w) [Category.{v} T] [Preadditive T] [MonoidalCategory T]
    [MonoidalPreadditive T] [SymmetricCategory T] (A : Type u) [Ring A] extends
    ComplementaryLemmas.MultiplicativeTheory T A where
  /-- The dimension axiom `πₖHA = 0` for `k ≠ 0`. -/
  isOrdinary : toMultiplicativeTheory.IsOrdinary
  /-- The functor `γ : Sp^Σ → SHC`. -/
  γ : SSet.SymmetricSpectrum.{u} ⥤ T
  /-- `γ` is the localization at the stable equivalences. -/
  [isLocalization : γ.IsLocalization stableEquivalences]
  /-- The derived smash product of symmetric spectra. -/
  smash : DerivedSmashData γ
  /-- The tensor product of `T` is the derived smash product. -/
  smashIso : smash.functor ≅ tensor T
  /-- `γ(𝕊) ≅ 𝕊`. -/
  unitIso : γ.obj sphereSpectrum ≅ 𝟙_ T
  /-- `γ(Σ^∞S¹) ≅ S¹`. -/
  circleIso : γ.obj (suspensionSpectrum PointedSSet.circle.right PointedSSet.circle.hom) ≅ sphere 1
  /-- `HA` is the Eilenberg–MacLane spectrum. -/
  coeffIso : γ.obj (eilenbergMacLane A) ≅ coeffSpectrum

end SSet.SymmetricSpectrum

end
