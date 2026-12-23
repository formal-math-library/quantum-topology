import Canon.Lemmas.ComplementaryLemmas.FockSpace.Momentum
import Canon.Lemmas.ComplementaryLemmas.FreeField.Locality
import Canon.Lemmas.ComplementaryLemmas.FreeField.StrongContinuity
import Mathlib.Analysis.Convex.Cone.Dual

/-!
# The free scalar field

The free scalar field of mass `m > 0` on Minkowski space `ℝ^{1,n-1}` acts on the bosonic Fock space
of its one-particle space: the field operator `Φ(f)` creates and annihilates a particle whose wave
function is the Fourier transform of `f` on the mass shell. The translations and the orthochronous
Lorentz group act by unitary operators.

## Main results

* `ComplementaryLemmas.FreeField.inner_field`: the field operators are symmetric on their domain.
* `ComplementaryLemmas.FreeField.field_comm`: fields at spacelike distance commute.
* `ComplementaryLemmas.FreeField.translationRep_field`, `ComplementaryLemmas.FreeField.lorentzRep_field`: the
  field is covariant under translations and Lorentz transformations.
* `ComplementaryLemmas.FreeField.exists_measure_inner_translationRep`: the spectrum condition.
-/

open MeasureTheory Complex
open scoped SchwartzMap InnerProductSpace

noncomputable section

namespace ComplementaryLemmas.FreeField

open FockSpace (Fock domain vacuum)

variable {n : ℕ} {m : ℝ}

/-- The field operator `Φ(f)` of the free scalar field of mass `m`: it creates and annihilates a
particle whose wave function is the Fourier transform of `f` on the mass shell. -/
def field (n : ℕ) (m : ℝ) (f : 𝓢(Fin n → ℝ, ℝ)) :
    Fock (OneParticle n m) →ₗ[ℂ] Fock (OneParticle n m) :=
  FockSpace.create (create n m f) + FockSpace.annihilate (create n m f)

/-- The field is additive in the test function. -/
theorem field_add (f g : 𝓢(Fin n → ℝ, ℝ)) : field n m (f + g) = field n m f + field n m g := by
  rw [field, map_add, map_add, map_add]
  exact add_add_add_comm _ _ _ _

/-- The field is homogeneous in the test function. -/
theorem field_smul (c : ℝ) (f : 𝓢(Fin n → ℝ, ℝ)) :
    field n m (c • f) = (c : ℂ) • field n m f := by
  have h : create n m (c • f) = (c : ℂ) • create n m f := by
    rw [map_smul]
    exact (Complex.coe_smul c _).symm
  rw [field, h, map_smul, map_smulₛₗ, conj_ofReal, ← smul_add]
  rfl

/-- The field operators preserve the domain. -/
theorem field_mem_domain (f : 𝓢(Fin n → ℝ, ℝ)) (φ : Fock (OneParticle n m)) :
    field n m f φ ∈ domain (OneParticle n m) :=
  add_mem (FockSpace.create_mem_domain _ _) (FockSpace.annihilate_mem_domain _ _)

/-- The field operators are symmetric on the domain. -/
theorem inner_field (f : 𝓢(Fin n → ℝ, ℝ)) {φ ψ : Fock (OneParticle n m)}
    (hφ : φ ∈ domain (OneParticle n m)) (hψ : ψ ∈ domain (OneParticle n m)) :
    ⟪field n m f φ, ψ⟫_ℂ = ⟪φ, field n m f ψ⟫_ℂ := by
  have h : ⟪FockSpace.annihilate (create n m f) φ, ψ⟫_ℂ =
      ⟪φ, FockSpace.create (create n m f) ψ⟫_ℂ := by
    rw [← inner_conj_symm, ← FockSpace.inner_create _ hψ hφ, inner_conj_symm]
  simp only [field, LinearMap.add_apply, inner_add_left, inner_add_right, h,
    FockSpace.inner_create _ hφ hψ]
  exact add_comm _ _

/-- The matrix coefficients of the field are continuous in the test function. -/
theorem continuous_inner_field {φ ψ : Fock (OneParticle n m)}
    (hφ : φ ∈ domain (OneParticle n m)) (hψ : ψ ∈ domain (OneParticle n m)) :
    Continuous fun f => ⟪φ, field n m f ψ⟫_ℂ := by
  have h (f : 𝓢(Fin n → ℝ, ℝ)) : ⟪φ, field n m f ψ⟫_ℂ = ⟪φ, FockSpace.create (create n m f) ψ⟫_ℂ +
      starRingEnd ℂ ⟪ψ, FockSpace.create (create n m f) φ⟫_ℂ := by
    rw [inner_conj_symm, FockSpace.inner_create _ hφ hψ, field, LinearMap.add_apply,
      inner_add_right]
  simp only [h]
  exact ((FockSpace.continuous_inner_create hφ hψ).comp (create n m).continuous).add
    (continuous_conj.comp
      ((FockSpace.continuous_inner_create hψ hφ).comp (create n m).continuous))

/-- **Locality**: fields smeared with test functions whose supports are spacelike to each other
commute. -/
theorem field_comm (hm : 0 < m) {f g : 𝓢(Fin n → ℝ, ℝ)}
    (h : ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, Lorentz.minkowskiForm n (x - y) < 0)
    {φ : Fock (OneParticle n m)} (hφ : φ ∈ domain (OneParticle n m)) :
    field n m f (field n m g φ) = field n m g (field n m f φ) := by
  have h₁ : ⟪create n m g, create n m f⟫_ℂ = ⟪create n m f, create n m g⟫_ℂ := by
    rw [← inner_conj_symm]
    exact conj_eq_iff_im.2 (im_inner_create hm h)
  simp only [field, LinearMap.add_apply, map_add, FockSpace.annihilate_create _ _ hφ,
    FockSpace.create_comm (create n m f) _ hφ, FockSpace.annihilate_comm (create n m f) _ hφ, h₁]
  abel

/-- The unitary representation of the translations on the states of the free scalar field. -/
def translationRep (n : ℕ) (m : ℝ) :
    Multiplicative (Fin n → ℝ) →* (Fock (OneParticle n m) ≃ₗᵢ[ℂ] Fock (OneParticle n m)) :=
  FockSpace.secondQuantisation.comp (translate n m)

/-- The unitary representation of the orthochronous Lorentz group on the states of the free scalar
field. -/
def lorentzRep (n : ℕ) (m : ℝ) :
    Lorentz.orthochronousGroup n →* (Fock (OneParticle n m) ≃ₗᵢ[ℂ] Fock (OneParticle n m)) :=
  FockSpace.secondQuantisation.comp (lorentz n m)

/-- The translations fix the vacuum. -/
theorem translationRep_vacuum (a : Multiplicative (Fin n → ℝ)) :
    translationRep n m a (vacuum _) = vacuum _ := FockSpace.secondQuantisation_vacuum _

/-- The Lorentz transformations fix the vacuum. -/
theorem lorentzRep_vacuum (L : Lorentz.orthochronousGroup n) :
    lorentzRep n m L (vacuum _) = vacuum _ := FockSpace.secondQuantisation_vacuum _

/-- The translations preserve the domain. -/
theorem translationRep_mem_domain (a : Multiplicative (Fin n → ℝ)) {φ : Fock (OneParticle n m)}
    (hφ : φ ∈ domain (OneParticle n m)) : translationRep n m a φ ∈ domain (OneParticle n m) :=
  FockSpace.secondQuantisation_mem_domain _ hφ

/-- The Lorentz transformations preserve the domain. -/
theorem lorentzRep_mem_domain (L : Lorentz.orthochronousGroup n) {φ : Fock (OneParticle n m)}
    (hφ : φ ∈ domain (OneParticle n m)) : lorentzRep n m L φ ∈ domain (OneParticle n m) :=
  FockSpace.secondQuantisation_mem_domain _ hφ

/-- **Translation covariance** of the field. -/
theorem translationRep_field (a : Multiplicative (Fin n → ℝ)) (f : 𝓢(Fin n → ℝ, ℝ))
    {φ : Fock (OneParticle n m)} (hφ : φ ∈ domain (OneParticle n m)) :
    translationRep n m a (field n m f φ) =
      field n m (f.compSubConstCLM ℝ a.toAdd) (translationRep n m a φ) := by
  simp only [field, LinearMap.add_apply, map_add, ← translate_create]
  exact congrArg₂ _ (FockSpace.secondQuantisation_create _ _ hφ)
    (FockSpace.secondQuantisation_annihilate _ _ hφ)

/-- **Lorentz covariance** of the field: the test function `f` becomes the test function `g` with
`g (L x) = f x`. -/
theorem lorentzRep_field (L : Lorentz.orthochronousGroup n) {f g : 𝓢(Fin n → ℝ, ℝ)}
    (h : ∀ x, g (L.1 x) = f x) {φ : Fock (OneParticle n m)} (hφ : φ ∈ domain (OneParticle n m)) :
    lorentzRep n m L (field n m f φ) = field n m g (lorentzRep n m L φ) := by
  simp only [field, LinearMap.add_apply, map_add, ← lorentz_create L h]
  exact congrArg₂ _ (FockSpace.secondQuantisation_create _ _ hφ)
    (FockSpace.secondQuantisation_annihilate _ _ hφ)

/-- Lorentz transformations turn the translation by `a` into the translation by `L a`. -/
theorem lorentzRep_translationRep (L : Lorentz.orthochronousGroup n)
    (a : Multiplicative (Fin n → ℝ)) (φ : Fock (OneParticle n m)) :
    lorentzRep n m L (translationRep n m a φ) =
      translationRep n m (.ofAdd (L.1 a.toAdd)) (lorentzRep n m L φ) := by
  have h : lorentz n m L * translate n m a = translate n m (.ofAdd (L.1 a.toAdd)) * lorentz n m L :=
    LinearIsometryEquiv.ext fun ψ => lorentz_translate L a ψ
  exact congrArg (fun U => U φ) ((map_mul FockSpace.secondQuantisation _ _).symm.trans
    ((congrArg _ h).trans (map_mul FockSpace.secondQuantisation _ _)))

/-- The translations are strongly continuous. -/
theorem continuous_translationRep (φ : Fock (OneParticle n m)) :
    Continuous fun a => translationRep n m a φ :=
  FockSpace.continuous_secondQuantisation continuous_translate φ

/-- The Lorentz transformations are strongly continuous. -/
theorem continuous_lorentzRep {X : Type*} [TopologicalSpace X]
    {L : X → Lorentz.orthochronousGroup n} (hL : ∀ v, Continuous fun x => (L x).1 v)
    (φ : Fock (OneParticle n m)) :
    Continuous fun x => lorentzRep n m (L x) φ :=
  FockSpace.continuous_secondQuantisation (continuous_lorentz hL) φ

/-- The character `p ↦ e^{i⟨p, a⟩}` of momentum space. -/
def planeChar (a : Fin n → ℝ) : AddChar (Fin n → ℝ) Circle where
  toFun p := Circle.exp (Minkowski.pairing n p a)
  map_zero_eq_one' := by simp
  map_add_eq_mul' p q := by rw [map_add, LinearMap.add_apply, Circle.exp_add]

/-- The values of the character of momentum space are the plane waves. -/
theorem coe_planeChar (a p : Fin n → ℝ) : (planeChar a p : ℂ) = planeWave a p := by
  rw [planeWave, mul_comm]
  exact Circle.coe_exp _

/-- **The spectrum condition**: every state `ψ` has a finite measure on momentum space, carried by
the closed forward cone, whose Fourier transform is `a ↦ ⟨ψ, T(a) ψ⟩`. -/
theorem exists_measure_inner_translationRep (hm : 0 < m) (ψ : Fock (OneParticle n m)) :
    ∃ μ : Measure (Fin n → ℝ), IsFiniteMeasure μ ∧
      μ (PointedCone.dual (Minkowski.pairing n) (Lorentz.futureCone n) : Set (Fin n → ℝ))ᶜ = 0 ∧
      ∀ a, ⟪ψ, translationRep n m a ψ⟫_ℂ = ∫ p, exp (I * Minkowski.pairing n p a.toAdd) ∂μ := by
  obtain ⟨μ, hμ, hC, hT⟩ := FockSpace.exists_measure_inner_secondQuantisation (shellMeasure n m)
    (p := id) measurable_id ψ
  have hc (η : Fin n → ℝ) : Continuous (Minkowski.pairing n η) :=
    LinearMap.continuous_of_finiteDimensional _
  refine ⟨μ, hμ, hC (PointedCone.dual (Minkowski.pairing n) (Lorentz.futureCone n)).toAddSubmonoid
    (PointedCone.isClosed_dual hc).measurableSet
    ((ae_shellMeasure hm).mono fun p hp η hη => (pairing_pos hη hp.1).le), fun a => ?_⟩
  refine (hT (planeChar a.toAdd) (translate n m a) ?_ fun ψ => ?_).trans ?_
  · simp only [coe_planeChar]
    exact (continuous_planeWave.comp (.prodMk_right a.toAdd)).measurable
  · simpa only [coe_planeChar] using! coeFn_translate a ψ
  · simp only [coe_planeChar, planeWave]

end ComplementaryLemmas.FreeField
