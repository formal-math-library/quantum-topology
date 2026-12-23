import Canon.AlgebraicGeometry.Spectral.ZariskiSpectrum.Spectrum
import Canon.Models.ERingSpectrum.ZeroTheory

universe u

namespace ERingSpectrumSanity

open CategoryTheory TensorProduct ERingSpectrum ERingSpectrumZero

/-- `πₙA` as a `π₀A`-module and `πₙ` of `A` restricted along its identity are the same
module. -/
def restrictIdEquiv (A : MultiplicativeCohomologyTheory.{u}) (n : ℤ) :
    A.self.coeff n ≃ₗ[A.coeff 0] (restrict (𝟙 A)).coeff n where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- `π₀A` as a module over itself is `π₀` of `A` restricted along its identity. -/
def restrictIdEquivZero (A : MultiplicativeCohomologyTheory.{u}) :
    A.coeff 0 ≃ₗ[A.coeff 0] (restrict (𝟙 A)).coeff 0 where
  toFun x := x
  invFun x := x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- Characterisation: the identity of every `E∞`-ring `A` is flat; the tensor clause is
`πₙA ⊗_{π₀A} π₀A ≅ πₙA`, `a ⊗ x ↦ a x`, through graded commutativity. -/
theorem homIsFlat_id (A : MultiplicativeCohomologyTheory.{u}) : HomIsFlat (𝟙 A) := by
  refine ⟨Module.Flat.of_linearEquiv (restrictIdEquivZero A).symm, fun n => ?_⟩
  refine ⟨(TensorProduct.congr (LinearEquiv.refl _ _) (restrictIdEquivZero A).symm).trans
    ((TensorProduct.rid _ _).trans (restrictIdEquiv A n)), fun a x => ?_⟩
  change A.mul _ (zero_add n) x a = A.mul _ (add_zero n) a x
  rw [A.mul_comm _ (add_zero n) (zero_add n) a x, mul_zero, Int.negOnePow_zero, Units.val_one,
    one_smul]

/-- Characterisation: a flat map `φ : A → B` gives `πₙA ⊗_{π₀A} π₀B ≅ πₙB` for every `n`,
`a ⊗ s ↦ φ(a) s`. -/
theorem HomIsFlat.tensorEquiv {A B : MultiplicativeCohomologyTheory.{u}} {φ : A ⟶ B}
    (h : HomIsFlat φ) (n : ℤ) :
    ∃ e : A.self.coeff n ⊗[A.coeff 0] (restrict φ).coeff 0 ≃ₗ[A.coeff 0] (restrict φ).coeff n,
      ∀ a x, e (a ⊗ₜ x) = (restrict φ).smul _ (add_zero n) a x :=
  h.2 n

/-- Degenerate case: the Zariski spectrum of the zero theory is empty (`π₀` is the zero ring). -/
theorem spec_zero_isEmpty : IsEmpty (Spec zeroTheory.{u}) :=
  ⟨fun p => p.isPrime.ne_top (Subsingleton.elim _ _)⟩

/-- Characterisation: `U_1 = Spec A` and `U_f ∩ U_g = U_{fg}` for every `E∞`-ring `A`. -/
theorem basicOpen_one_mul (A : MultiplicativeCohomologyTheory.{u}) (f g : A.coeff 0) :
    basicOpen A 1 = ⊤ ∧ basicOpen A (f * g) = basicOpen A f ⊓ basicOpen A g :=
  ⟨PrimeSpectrum.basicOpen_one, PrimeSpectrum.basicOpen_mul f g⟩

/-- Characterisation: the map `A → A[f⁻¹]` inverts `f`, for every map satisfying
characterisation (1). -/
theorem invertsPi0_of_isLocalization {A B : MultiplicativeCohomologyTheory.{u}} (ι : A ⟶ B)
    (f : A.coeff 0) (h : ERingSpectrum.IsLocalization ι f) : InvertsPi0 ι f := by
  let _ := (pi0Map ι).toAlgebra
  have := h.pi0
  exact _root_.IsLocalization.Away.algebraMap_isUnit f

/-- Characterisation: the localization map `A → A[f⁻¹]` carries `f` to a unit of `π₀A[f⁻¹]`. -/
theorem Localization.map_invertsPi0 {A : MultiplicativeCohomologyTheory.{u}} {f : A.coeff 0}
    (L : ERingSpectrum.Localization A f) : InvertsPi0 L.map f :=
  invertsPi0_of_isLocalization L.map f L.isLocalization

/-- Characterisation: two localizations of `A` at `f` have isomorphic `πₙ` under `πₙA`, as
`π₀A`-modules, for every `n : ℤ`. -/
theorem localization_pi_unique {A : MultiplicativeCohomologyTheory.{u}} {f : A.coeff 0}
    (L L' : ERingSpectrum.Localization A f) (n : ℤ) :
    ∃ e : (restrict L.map).coeff n ≃ₗ[A.coeff 0] (restrict L'.map).coeff n,
      e.toLinearMap ∘ₗ piMap L.map n = piMap L'.map n := by
  have : IsLocalizedModule (Submonoid.powers f) (piMap L.map n) := L.isLocalization.pi n
  have : IsLocalizedModule (Submonoid.powers f) (piMap L'.map n) := L'.isLocalization.pi n
  refine ⟨IsLocalizedModule.linearEquiv (Submonoid.powers f) (piMap L.map n) (piMap L'.map n),
    LinearMap.ext fun x => ?_⟩
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe]
  exact IsLocalizedModule.linearEquiv_apply (Submonoid.powers f) (piMap L.map n)
    (piMap L'.map n) x

/-- Degenerate case: the zero theory inverts every `f` along its identity. -/
theorem invertsPi0_id_zero (f : (zeroTheory.{u}).coeff 0) : InvertsPi0 (𝟙 zeroTheory.{u}) f :=
  isUnit_of_subsingleton _

/-- Degenerate case: the identity of the zero theory exhibits it as its own localization at any
`f`. -/
theorem isLocalization_id_zero (f : (zeroTheory.{u}).coeff 0) :
    ERingSpectrum.IsLocalization (𝟙 zeroTheory.{u}) f := by
  let _ := (pi0Map (𝟙 zeroTheory.{u})).toAlgebra
  refine ⟨?_, fun n => ?_⟩
  · exact _root_.IsLocalization.away_of_isUnit_of_bijective _ (isUnit_of_subsingleton f)
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨y, Subsingleton.elim _ _⟩⟩
  · have := coeff_subsingleton_of_module (restrict (𝟙 zeroTheory.{u})) n
    have : Subsingleton ((zeroTheory.{u}).self.coeff n) := coeff_subsingleton_of_module _ n
    exact ⟨fun _ => isUnit_of_subsingleton _, fun y => ⟨(0, 1), Subsingleton.elim _ _⟩,
      fun _ => ⟨1, Subsingleton.elim _ _⟩⟩

/-- Degenerate case: the zero theory is its own localization at any `f`. -/
def localization_zero (f : (zeroTheory.{u}).coeff 0) : ERingSpectrum.Localization zeroTheory.{u} f
    where
  obj := zeroTheory.{u}
  map := 𝟙 zeroTheory.{u}
  isLocalization := isLocalization_id_zero f

/-- Characterisation: a connective cover has `πₖ(τ≥0 A) = 0` for `k < 0`, that is, its
coefficient groups vanish in positive cohomological degree. -/
theorem CoverMap.coeff_subsingleton {A : MultiplicativeCohomologyTheory.{u}} (C : CoverMap A)
    (k : ℤ) (hk : k < 0) : Subsingleton (C.cover.coeff (-k)) :=
  C.isConnective (-k) (by omega)

/-- Characterisation: a connective cover is bijective on `π₀`, `π₀(τ≥0 A) ≅ π₀A`. -/
theorem CoverMap.bijective_pi0 {A : MultiplicativeCohomologyTheory.{u}} (C : CoverMap A) :
    Function.Bijective (C.map.toHom.app 0 (TopCat.of PUnit)) :=
  C.bijective 0 le_rfl

/-- Characterisation: `A` is connective exactly when `Aⁿ(∗)` vanishes for every `n > 0`, the
cohomological sentence of the source read letter for letter. -/
theorem isConnective_iff (A : MultiplicativeCohomologyTheory.{u}) :
    IsConnective A ↔ ∀ n : ℤ, 0 < n → Subsingleton (A.coeff n) :=
  Iff.rfl

/-- Characterisation: `A` is connective exactly when `πₖA = A⁻ᵏ(∗)` vanishes for every `k < 0`,
the homotopy reading; it fixes the sign of the degree. -/
theorem isConnective_iff_homotopy (A : MultiplicativeCohomologyTheory.{u}) :
    IsConnective A ↔ ∀ k : ℤ, k < 0 → Subsingleton (A.coeff (-k)) := by
  refine ⟨fun h k hk => h (-k) (by omega), fun h n hn => ?_⟩
  have := h (-n) (by omega)
  rwa [neg_neg] at this

/-- Characterisation: a coefficient group `Aⁿ(∗)` is a subsingleton exactly when each of its
elements is zero, so the vanishing in `IsConnective` is vanishing as a group. -/
theorem subsingleton_coeff_iff (A : MultiplicativeCohomologyTheory.{u}) (n : ℤ) :
    Subsingleton (A.coeff n) ↔ ∀ x : A.coeff n, x = 0 :=
  ⟨fun _ x => Subsingleton.elim x 0, fun h => ⟨fun x y => by rw [h x, h y]⟩⟩

/-- Degenerate case: the zero theory is connective. -/
theorem isConnective_zero : IsConnective zeroTheory.{u} :=
  fun _ _ => inferInstance

/-- Degenerate case: the identity of the zero theory is its connective cover. -/
def coverMap_zero : CoverMap zeroTheory.{u} where
  cover := zeroTheory.{u}
  map := 𝟙 zeroTheory.{u}
  isConnective := isConnective_zero
  bijective _ _ := ⟨fun _ _ _ => Subsingleton.elim (α := PUnit) _ _,
    fun y => ⟨y, Subsingleton.elim (α := PUnit) _ _⟩⟩

end ERingSpectrumSanity

