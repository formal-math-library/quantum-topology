import Canon.AlgebraicGeometry.WeilConjectures.Zeta
import Canon.AlgebraicGeometry.Projective.Lefschetz
import Canon.LinearAlgebra.SymplecticGroup.Similitude
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.RepresentationTheory.Subrepresentation

universe u

open CategoryTheory Limits MvPolynomial LaurentPolynomial
open LinearMap (BilinForm)

noncomputable section

namespace MvPolynomial

variable {k : Type*} [CommRing k] {n : ℕ}

/-- The leading form `Q_d` of `Q ∈ k[x₁, …, xₙ]`, `d = deg Q`, as a form in `k[T₀, …, Tₙ]`
(`xᵢ ↦ Tᵢ`, so `T₀` does not occur): the equation of `H₀` in `P₀^∞`.
See more: Deligne, La conjecture de Weil I, (8.6).
Catalogue: nt-con-projective-completion-p-0-hyperplane-at-infinity-h-0-and-nor. -/
def leadingForm (Q : MvPolynomial (Fin n) k) : MvPolynomial (Fin (n + 1)) k :=
  rename Fin.succ (homogeneousComponent Q.totalDegree Q)

end MvPolynomial

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

variable (k : Type u) [CommRing k] (n : ℕ)

/-- The projective completion `A₀ ↪ P₀` of `A₀ = Spec k[x₁, …, xₙ]` in `P₀ = Proj k[T₀, …, Tₙ]`:
`(x₁, …, xₙ) ↦ (1 : x₁ : … : xₙ)`, i.e. `T₀ ↦ 1`, `Tᵢ ↦ xᵢ`, onto `D₊(T₀)`.
See more: Deligne, La conjecture de Weil I, (8.6).
Catalogue: nt-con-projective-completion-p-0-hyperplane-at-infinity-h-0-and-nor. -/
def projectiveCompletion :
    Spec (.of (MvPolynomial (Fin n) k)) ⟶ Proj (homogeneousSubmodule (Fin (n + 1)) k) :=
  Proj.fromOfGlobalSections _ ((Scheme.ΓSpecIso _).inv.hom.comp
      (aeval (Fin.cons 1 X : Fin (n + 1) → MvPolynomial (Fin n) k)).toRingHom)
    (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ (HomogeneousIdeal.mem_irrelevant_of_mem
      _ one_pos ((mem_homogeneousSubmodule _ _).2 (isHomogeneous_X (R := k) 0)))) (by
        simp only [aeval_eq_bind₁, AlgHom.toRingHom_eq_coe, RingHom.coe_comp, RingHom.coe_coe,
          Function.comp_apply, bind₁_X_right, Fin.cons_zero, map_one, isUnit_one]))

/-- The hyperplane at infinity `P₀^∞ = V₊(T₀)` of `P₀ = Proj k[T₀, …, Tₙ]`, the complement of
the image of `A₀`.
See more: Deligne, La conjecture de Weil I, (8.6).
Catalogue: nt-con-projective-completion-p-0-hyperplane-at-infinity-h-0-and-nor. -/
def hyperplaneAtInfinity : Set (Proj (homogeneousSubmodule (Fin (n + 1)) k)) :=
  ProjectiveSpectrum.zeroLocus _ {X 0}

/-- The hypersurface `H₀ = V₊(T₀, Q_d) ⊆ P₀^∞` at infinity of `Q ∈ k[x₁, …, xₙ]`, where `Q_d` is the
leading form of `Q`.
See more: Deligne, La conjecture de Weil I, (8.6).
Catalogue: nt-con-projective-completion-p-0-hyperplane-at-infinity-h-0-and-nor. -/
def hypersurfaceAtInfinity (Q : MvPolynomial (Fin n) k) :
    Set (Proj (homogeneousSubmodule (Fin (n + 1)) k)) :=
  ProjectiveSpectrum.zeroLocus _ {X 0, Q.leadingForm}

/-- The normalisation `Y₀` of `P₀` in `X₀` for `π : X₀ → A₀` (for Deligne the Artin–Schreier
cover): the relative normalisation of `X₀ → A₀ ↪ P₀`, with `X₀ → Y₀ → P₀` the Mathlib maps
`toNormalization` and `fromNormalization`.
See more: Deligne, La conjecture de Weil I, (8.6).
Catalogue: nt-con-projective-completion-p-0-hyperplane-at-infinity-h-0-and-nor. -/
abbrev normalizationInCompletion {X₀ : Scheme.{u}} (π : X₀ ⟶ Spec (.of (MvPolynomial (Fin n) k)))
    [QuasiCompact (π ≫ projectiveCompletion k n)] [QuasiSeparated (π ≫ projectiveCompletion k n)] :
    Scheme.{u} :=
  (π ≫ projectiveCompletion k n).normalization

end AlgebraicGeometry

/-- The deformation to the normal cone of `Spec(R/I) ↪ Spec R`: the `R[t]`-algebra
`R[t, I t⁻¹] = ⊕_{m ∈ ℤ} I^m t^{-m} ⊆ R[t, t⁻¹]`. Its fibre at `t = 0` is the normal cone
`Spec ⊕ I^m/I^{m+1}`; over `t ≠ 0` it is `Spec R × 𝔾_m`.
See more: Fargues–Scholze, Geometrization of the local Langlands correspondence, p. 150, prose.
Catalogue: nt-con-deformation-to-the-normal-cone. -/
def Ideal.deformationToNormalCone {R : Type*} [CommRing R] (I : Ideal R) :
    Subalgebra R R[T;T⁻¹] :=
  Algebra.adjoin R (insert (T 1) ((fun a : R => LaurentPolynomial.C a * T (-1)) '' (I : Set R)))

namespace LinearMap.BilinForm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- `E ∩ E^⊥` as a subspace of `E`, `E^⊥` the orthogonal of `E` for `ψ`.
See more: Deligne, La conjecture de Weil I, (6.1).
Catalogue: nt-con-the-f-q-rational-vanishing-cohomology-local-system-of-a-lefs. -/
def orthogonalInter (ψ : BilinForm K V) (E : Submodule K V) : Submodule K E :=
  (ψ.orthogonal E).comap E.subtype

/-- The pairing `E/(E ∩ E^⊥) ⊗ E/(E ∩ E^⊥) → K` induced by a reflexive form `ψ`, for `ψ` the cup
product `𝓔₀ ⊗ 𝓔₀ → ℚ_ℓ(-n)` (perfect by the source's (6.1)).
See more: Deligne, La conjecture de Weil I, (6.1).
Catalogue: nt-con-the-f-q-rational-vanishing-cohomology-local-system-of-a-lefs. -/
def orthogonalInterQuotientForm (ψ : BilinForm K V) (hψ : ψ.IsRefl) (E : Submodule K V) :
    BilinForm K (E ⧸ ψ.orthogonalInter E) :=
  (ψ.orthogonalInter E).liftQ
    ((ψ.orthogonalInter E).liftQ (ψ.restrict E).flip
      fun y hy => LinearMap.mem_ker.2 (LinearMap.ext fun x => hy x x.2)).flip
    fun x hx => LinearMap.mem_ker.2 <| Submodule.linearMap_qext _ <|
      LinearMap.ext fun y => by
        simpa only [coe_comp, Function.comp_apply, Submodule.mkQ_apply, LinearMap.flip_apply,
          Submodule.liftQ_apply, flip_apply, restrict_apply, domRestrict_apply, zero_comp,
          LinearMap.zero_apply, Submodule.subtype_apply] using hψ _ _ (hx y y.2)

end LinearMap.BilinForm

/-- The local system `𝓔₀/(𝓔₀ ∩ 𝓔₀^⊥)` on `U₀` at `ū`: `G = π₁(U₀, ū)` acting on `E/(E ∩ E^⊥)`,
`E = (𝓔₀)_ū` a subrepresentation of `ρ` on `(Rⁿ f₀_* ℚ_ℓ)_ū` and `ψ(gx, gy) = χ(g) ψ(x, y)`.
See more: Deligne, La conjecture de Weil I, (6.1).
Catalogue: nt-con-the-f-q-rational-vanishing-cohomology-local-system-of-a-lefs. -/
def Representation.vanishingQuotient {K G V : Type*} [Field K] [Group G] [AddCommGroup V]
    [Module K V] {ρ : Representation K G V} (E : Subrepresentation ρ) (ψ : BilinForm K V)
    (χ : G →* Kˣ) (hψ : ∀ g x y, ψ (ρ g x) (ρ g y) = χ g * ψ x y) :
    Representation K G (E.toSubmodule ⧸ ψ.orthogonalInter E.toSubmodule) :=
  E.toRepresentation.quotient _ fun g x hx => by
    simp only [Submodule.mem_comap, LinearMap.BilinForm.orthogonalInter,
      LinearMap.BilinForm.mem_orthogonal_iff] at hx ⊢
    intro m hm
    have h0 : ψ (ρ g⁻¹ m) x = 0 := hx _ (E.apply_mem_toSubmodule g⁻¹ hm)
    have h := hψ g (ρ g⁻¹ m) x
    rw [Representation.self_inv_apply, h0, mul_zero] at h
    exact h

namespace LinearMap.BilinForm

variable {R M Γ π : Type*} [CommRing R] [AddCommGroup M] [Module R M] [Group Γ] [Group π]

/-- The group `H ⊆ Γ × GSp(ψ)` of pairs `(γ, g)` with multiplier `μ(g) = χ(γ)`; for `Γ` the Galois
group of `F̄_q/F_q` and `χ` its action on `ℚ_ℓ(-n)`, Deligne's `μ(g) = q^n`.
See more: Deligne, La conjecture de Weil I, (6.10).
Catalogue: nt-con-the-group-of-symplectic-similitudes-of-prescribed-multiplier. -/
def prescribedMultiplierGroup (ψ : BilinForm R M) (χ : Γ →* Rˣ) :
    Subgroup (Γ × similitudeGroup ψ) :=
  (χ.comp (MonoidHom.fst _ _)).eqLocus ((multiplier ψ).comp (MonoidHom.snd _ _))

/-- The factorisation `ρ₁ : π → H` of `(p, ρ) : π → Γ × GSp(ψ)` when `μ ∘ ρ = χ ∘ p`; for
`π = π₁(U₀, u)` and `p` the projection to `Gal(F̄_q/F_q)`, Deligne's `ρ₁`.
See more: Deligne, La conjecture de Weil I, (6.10).
Catalogue: nt-con-the-group-of-symplectic-similitudes-of-prescribed-multiplier. -/
def prescribedMultiplierLift (ψ : BilinForm R M) (χ : Γ →* Rˣ) (p : π →* Γ)
    (ρ : π →* similitudeGroup ψ) (h : ∀ x, multiplier ψ (ρ x) = χ (p x)) :
    π →* prescribedMultiplierGroup ψ χ :=
  (p.prod ρ).codRestrict _ fun x => (h x).symm

end LinearMap.BilinForm
