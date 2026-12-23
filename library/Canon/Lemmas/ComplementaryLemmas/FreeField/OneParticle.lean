import Canon.Lemmas.ComplementaryLemmas.FreeField.WaveFunction
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# The one-particle space of a free scalar field

The square integrable functions on the mass shell, with the unitary operators by which the
translations and the orthochronous Lorentz group act, and the one-particle state that a test
function creates.
-/

open MeasureTheory Complex
open scoped SchwartzMap InnerProductSpace

noncomputable section

namespace ComplementaryLemmas.FreeField

section Phase

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {φ : α → ℂ}

/-- A square integrable function times a measurable phase is square integrable. -/
theorem memLp_phase_mul (hφ : Measurable φ) (h₁ : ∀ p, ‖φ p‖ = 1) (ψ : Lp ℂ 2 μ) :
    MemLp (fun p => φ p * ψ p) 2 μ :=
  (Lp.memLp ψ).of_le (hφ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable ψ))
    (ae_of_all _ fun p => by rw [norm_mul, h₁, one_mul])

/-- Multiplication of square integrable functions by a measurable phase, as an isometry. -/
def phaseMul (μ : Measure α) (φ : α → ℂ) (hφ : Measurable φ) (h₁ : ∀ p, ‖φ p‖ = 1) :
    Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun ψ := (memLp_phase_mul hφ h₁ ψ).toLp
  map_add' ψ χ := by
    refine Lp.ext ?_
    filter_upwards [(memLp_phase_mul hφ h₁ (ψ + χ)).coeFn_toLp,
      (memLp_phase_mul hφ h₁ ψ).coeFn_toLp, (memLp_phase_mul hφ h₁ χ).coeFn_toLp,
      Lp.coeFn_add ψ χ, Lp.coeFn_add (memLp_phase_mul hφ h₁ ψ).toLp
        (memLp_phase_mul hφ h₁ χ).toLp] with p h₂ h₃ h₄ h₅ h₆
    rw [h₂, h₆, Pi.add_apply, h₃, h₄, h₅, Pi.add_apply, mul_add]
  map_smul' c ψ := by
    refine Lp.ext ?_
    filter_upwards [(memLp_phase_mul hφ h₁ (c • ψ)).coeFn_toLp,
      (memLp_phase_mul hφ h₁ ψ).coeFn_toLp, Lp.coeFn_smul c ψ,
      Lp.coeFn_smul c (memLp_phase_mul hφ h₁ ψ).toLp] with p h₂ h₃ h₄ h₅
    rw [h₂, RingHom.id_apply, h₅, Pi.smul_apply, h₃, h₄, Pi.smul_apply, mul_smul_comm]
  norm_map' ψ := by
    change ‖(memLp_phase_mul hφ h₁ ψ).toLp‖ = ‖ψ‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_norm_ae (ae_of_all _ fun p => by rw [norm_mul, h₁, one_mul])

/-- Multiplication by a phase, almost everywhere. -/
theorem coeFn_phaseMul (hφ : Measurable φ) (h₁ : ∀ p, ‖φ p‖ = 1) (ψ : Lp ℂ 2 μ) :
    phaseMul μ φ hφ h₁ ψ =ᵐ[μ] fun p => φ p * ψ p :=
  (memLp_phase_mul hφ h₁ ψ).coeFn_toLp

end Phase

variable {n : ℕ} {m : ℝ}

/-- The one-particle space of a scalar field of mass `m`: the square integrable functions on the
mass shell. -/
abbrev OneParticle (n : ℕ) (m : ℝ) : Type := Lp ℂ 2 (shellMeasure n m)

/-- The plane wave `p ↦ e^{i⟨p, a⟩}`. -/
def planeWave (a p : Fin n → ℝ) : ℂ := exp (I * Minkowski.pairing n p a)

/-- Plane waves are continuous. -/
theorem continuous_planeWave : Continuous fun x : (Fin n → ℝ) × (Fin n → ℝ) =>
    planeWave x.1 x.2 := by
  simp only [planeWave, pairing_apply]
  fun_prop

/-- Plane waves have modulus one. -/
theorem norm_planeWave (a p : Fin n → ℝ) : ‖planeWave a p‖ = 1 := by
  rw [planeWave, mul_comm, norm_exp_ofReal_mul_I]

/-- The plane wave of a sum is the product of the plane waves. -/
theorem planeWave_add (a b p : Fin n → ℝ) :
    planeWave (a + b) p = planeWave a p * planeWave b p := by
  rw [planeWave, planeWave, planeWave, map_add, ofReal_add, mul_add, Complex.exp_add]

/-- The plane wave of the zero vector is constant. -/
theorem planeWave_zero (p : Fin n → ℝ) : planeWave 0 p = 1 := by simp [planeWave]

/-- The translation of one-particle states by `a` multiplies them with the plane wave
`e^{i⟨p, a⟩}`. -/
def translateAux (m : ℝ) (a : Fin n → ℝ) : OneParticle n m →ₗᵢ[ℂ] OneParticle n m :=
  phaseMul _ (planeWave a) (continuous_planeWave.comp (.prodMk_right a)).measurable
    (norm_planeWave a)

/-- The translation of one-particle states, almost everywhere. -/
theorem coeFn_translateAux (a : Fin n → ℝ) (ψ : OneParticle n m) :
    translateAux m a ψ =ᵐ[shellMeasure n m] fun p => planeWave a p * ψ p :=
  coeFn_phaseMul _ _ _

/-- Translations of one-particle states compose as the vectors add up. -/
theorem translateAux_add (a b : Fin n → ℝ) (ψ : OneParticle n m) :
    translateAux m (a + b) ψ = translateAux m a (translateAux m b ψ) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translateAux (a + b) ψ, coeFn_translateAux a (translateAux m b ψ),
    coeFn_translateAux b ψ] with p h₁ h₂ h₃
  rw [h₁, h₂, h₃, planeWave_add, mul_assoc]

/-- The translation by zero is the identity. -/
theorem translateAux_zero (ψ : OneParticle n m) : translateAux m 0 ψ = ψ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translateAux 0 ψ] with p h₁
  rw [h₁, planeWave_zero, one_mul]

/-- The unitary representation of the translations on the one-particle space,
`(T(a) ψ)(p) = e^{i⟨p, a⟩} ψ(p)`. -/
def translate (n : ℕ) (m : ℝ) :
    Multiplicative (Fin n → ℝ) →* (OneParticle n m ≃ₗᵢ[ℂ] OneParticle n m) where
  toFun a :=
    { translateAux m a.toAdd with
      invFun := translateAux m (-a.toAdd)
      left_inv := fun ψ => (translateAux_add _ _ ψ).symm.trans
        (by rw [neg_add_cancel, translateAux_zero])
      right_inv := fun ψ => (translateAux_add _ _ ψ).symm.trans
        (by rw [add_neg_cancel, translateAux_zero]) }
  map_one' := LinearIsometryEquiv.ext fun ψ => translateAux_zero ψ
  map_mul' a b := LinearIsometryEquiv.ext fun ψ => translateAux_add a.toAdd b.toAdd ψ

/-- The action of the translations on one-particle states, almost everywhere. -/
theorem coeFn_translate (a : Multiplicative (Fin n → ℝ)) (ψ : OneParticle n m) :
    translate n m a ψ =ᵐ[shellMeasure n m] fun p => planeWave a.toAdd p * ψ p :=
  coeFn_translateAux _ _

/-- The change of variables by an orthochronous Lorentz transformation in one-particle states. -/
def lorentzAux (m : ℝ) (L : Lorentz.orthochronousGroup n) :
    OneParticle n m →ₗᵢ[ℂ] OneParticle n m :=
  Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_shellMeasure m L.2)

/-- The change of variables in one-particle states, almost everywhere. -/
theorem coeFn_lorentzAux (L : Lorentz.orthochronousGroup n) (ψ : OneParticle n m) :
    lorentzAux m L ψ =ᵐ[shellMeasure n m] fun p => ψ (L.1 p) :=
  Lp.coeFn_compMeasurePreserving ψ (measurePreserving_shellMeasure m L.2)

/-- Changes of variables compose in the opposite order. -/
theorem lorentzAux_mul (L M : Lorentz.orthochronousGroup n) (ψ : OneParticle n m) :
    lorentzAux m (L * M) ψ = lorentzAux m M (lorentzAux m L ψ) :=
  Lp.compMeasurePreserving_comp_apply ψ (measurePreserving_shellMeasure m L.2)
    (measurePreserving_shellMeasure m M.2)

/-- The trivial change of variables is the identity. -/
theorem lorentzAux_one (ψ : OneParticle n m) : lorentzAux m 1 ψ = ψ :=
  Lp.compMeasurePreserving_id_apply ψ

/-- The unitary representation of the orthochronous Lorentz group on the one-particle space,
`(U(L) ψ)(p) = ψ(L⁻¹ p)`. -/
def lorentz (n : ℕ) (m : ℝ) :
    Lorentz.orthochronousGroup n →* (OneParticle n m ≃ₗᵢ[ℂ] OneParticle n m) where
  toFun L :=
    { lorentzAux m L⁻¹ with
      invFun := lorentzAux m L
      left_inv := fun ψ => (lorentzAux_mul _ _ ψ).symm.trans
        (by rw [inv_mul_cancel, lorentzAux_one])
      right_inv := fun ψ => (lorentzAux_mul _ _ ψ).symm.trans
        (by rw [mul_inv_cancel, lorentzAux_one]) }
  map_one' := LinearIsometryEquiv.ext fun ψ => by
    change lorentzAux m 1⁻¹ ψ = ψ
    rw [inv_one, lorentzAux_one]
  map_mul' L M := LinearIsometryEquiv.ext fun ψ => by
    change lorentzAux m (L * M)⁻¹ ψ = lorentzAux m L⁻¹ (lorentzAux m M⁻¹ ψ)
    rw [mul_inv_rev, lorentzAux_mul]

/-- The action of the Lorentz group on one-particle states, almost everywhere. -/
theorem coeFn_lorentz (L : Lorentz.orthochronousGroup n) (ψ : OneParticle n m) :
    lorentz n m L ψ =ᵐ[shellMeasure n m] fun p => ψ (L.1.symm p) :=
  coeFn_lorentzAux L⁻¹ ψ

/-- Lorentz transformations turn the translation by `a` into the translation by `L a`. -/
theorem lorentz_translate (L : Lorentz.orthochronousGroup n) (a : Multiplicative (Fin n → ℝ))
    (ψ : OneParticle n m) :
    lorentz n m L (translate n m a ψ) = translate n m (.ofAdd (L.1 a.toAdd)) (lorentz n m L ψ) := by
  refine Lp.ext ?_
  have hq := (measurePreserving_shellMeasure m (L⁻¹).2).quasiMeasurePreserving
  filter_upwards [coeFn_lorentz L (translate n m a ψ), coeFn_lorentz L ψ,
    coeFn_translate (.ofAdd (L.1 a.toAdd)) (lorentz n m L ψ),
    hq.ae (coeFn_translate a ψ)] with p h₁ h₂ h₃ h₄
  rw [h₁, h₃, h₂]
  refine h₄.trans ?_
  congr 1
  rw [planeWave, planeWave, toAdd_ofAdd, ← pairing_map (L.2.1 : L.1 ∈ Lorentz.orthogonalGroup n)]
  congr 4
  exact congrArg _ (L.1.apply_symm_apply p)

/-- The one-particle state that a test function `f` creates from the vacuum: its wave function on
the mass shell. -/
def create (n : ℕ) (m : ℝ) : 𝓢(Fin n → ℝ, ℝ) →L[ℝ] OneParticle n m :=
  SchwartzMap.toLpCLM ℝ ℂ 2 (shellMeasure n m) ∘L wave

/-- The one-particle state of a test function is its wave function almost everywhere. -/
theorem coeFn_create (f : 𝓢(Fin n → ℝ, ℝ)) : create n m f =ᵐ[shellMeasure n m] wave f :=
  (wave f).coeFn_toLp 2 _

/-- Translating a test function translates the one-particle state it creates. -/
theorem translate_create (a : Multiplicative (Fin n → ℝ)) (f : 𝓢(Fin n → ℝ, ℝ)) :
    translate n m a (create n m f) = create n m (f.compSubConstCLM ℝ a.toAdd) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_translate a (create n m f), coeFn_create (m := m) f,
    coeFn_create (m := m) (f.compSubConstCLM ℝ a.toAdd)] with p h₁ h₂ h₃
  rw [h₁, h₂, h₃, wave_compSubConstCLM, planeWave]

/-- A Lorentz transformation of a test function transforms the one-particle state it creates. -/
theorem lorentz_create (L : Lorentz.orthochronousGroup n) {f g : 𝓢(Fin n → ℝ, ℝ)}
    (h : ∀ x, g (L.1 x) = f x) : lorentz n m L (create n m f) = create n m g := by
  refine Lp.ext ?_
  have hq := (measurePreserving_shellMeasure m (L⁻¹).2).quasiMeasurePreserving
  filter_upwards [coeFn_lorentz L (create n m f), hq.ae (coeFn_create (m := m) f),
    coeFn_create (m := m) g] with p h₁ h₂ h₃
  rw [h₁, h₃]
  refine h₂.trans ?_
  rw [← wave_map (L.2.1 : L.1 ∈ Lorentz.orthogonalGroup n) h]
  congr 1
  exact L.1.apply_symm_apply p

end ComplementaryLemmas.FreeField
