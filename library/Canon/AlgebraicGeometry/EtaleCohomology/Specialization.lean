import Canon.AlgebraicGeometry.EtaleCohomology.VanishingCycle
import Mathlib.RepresentationTheory.Coinvariants

universe u

open CategoryTheory Limits

noncomputable section

namespace HenselianLocalRing

variable (R : Type*) [CommRing R] [HenselianLocalRing R] (K L : Type*) [Field K] [Field L]
  [Algebra R K] [Algebra K L] [Algebra R L] [IsScalarTower R K L]

/-- The inertia group `I ⊆ Gal(L/K)` of a Henselian local ring `R` with `R → K → L`: the `σ`
acting trivially on the residue field of the integral closure `B` of `R` in `L`, i.e.
`σx ≡ x mod √(𝔪_R B)` for all `x ∈ B` (Mathlib's `Ideal.inertia`).
Original citation: Milne (2013), Lectures on Étale Cohomology, Example 8.5(c).
See more: Stacks Project, More on Algebra, Definition 15.113.3; Sharifi, Algebraic Number Theory,
Definition 6.1.23.
See more: deligne-1980-weil-ii, §1.7.1, (1.7.1.1).
Catalogue: nt-def-inertia-group-4. -/
def extensionInertiaGroup : Subgroup Gal(L/K) :=
  Ideal.inertia Gal(L/K)
    ((IsLocalRing.maximalIdeal R).map (algebraMap R (integralClosure R L))).radical

/-- The maximal unramified extension `K^un ⊆ L`: the fixed field of the inertia group, so that
`I = Gal(K^s/K^un)` for `L = K^s`.
See more: milne-adt, §1, unnumbered, standing notation (Chapter II).
Catalogue: nt-not-standard-local-field-notation-for-1-r-k-k-k-s-k-un-i-g-g-i-j. -/
def maxUnramifiedExtension : IntermediateField K L :=
  IntermediateField.fixedField (extensionInertiaGroup R K L)

end HenselianLocalRing

namespace AlgebraicGeometry.Scheme.Hom

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- The action of `σ ∈ Gal(K̄/K)` on the geometric generic fibre `X_η̄ = X ×_S Spec K̄` of
`f : X → S = Spec A` by transport of structure: the morphism `1 × Spec σ`.
See more: deligne-weil-1, (4.2).
Catalogue: nt-con-algebraic-tale-specialization-map-and-inertia-action-analog. -/
def geometricGenericFiberAction {K Kbar : Type u} [Field K] [Field Kbar] [Algebra A K]
    [Algebra K Kbar] [Algebra A Kbar] [IsScalarTower A K Kbar] (σ : Gal(Kbar/K)) :
    pullback f (Spec.map (CommRingCat.ofHom (algebraMap A Kbar))) ⟶
      pullback f (Spec.map (CommRingCat.ofHom (algebraMap A Kbar))) :=
  pullback.map _ _ _ _ (𝟙 X) (Spec.map (CommRingCat.ofHom σ.toRingHom)) (𝟙 _)
    (by simp only [Category.id_comp, Category.comp_id])
    (by
      rw [Category.comp_id, ← Spec.map_comp]
      congr 1
      ext x
      simp only [ConcreteCategory.hom_ofHom, IsScalarTower.algebraMap_apply A K Kbar,
        RingEquiv.toRingHom_eq_coe, AlgEquiv.toRingEquiv_toRingHom, CommRingCat.hom_comp,
        RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply, AlgEquiv.commutes])

/-- Specialization data in the shape of (4.2.1)–(4.2.2) for `f : X → S = Spec A`, `A`
Henselian local, `K ⊆ K̄`: a `ℚ_ℓ`-linear map
`sp : Hⁱ(X_s, ℚ_ℓ) → Hⁱ(X_η̄, ℚ_ℓ)` (`X_s` the special fibre) and a representation
`ρ` of the inertia group `I ⊆ Gal(K̄/K)` on `Hⁱ(X_η̄, ℚ_ℓ)`, with `I` fixing the image
of `sp`. Both are free data: this library has no pullback on `Hⁱ(-, ℚ_ℓ)`, so `sp` is not
required to be Deligne's restriction composite and `ρ` is not required to be induced by
`geometricGenericFiberAction`; the invariance of the image of `sp` is the only law.
See more: deligne-weil-1, (4.2).
Catalogue: nt-con-algebraic-tale-specialization-map-and-inertia-action-analog. -/
structure SpecializationData [HenselianLocalRing A] (K Kbar : Type u) [Field K] [Field Kbar]
    [Algebra A K] [Algebra K Kbar] [Algebra A Kbar] [IsScalarTower A K Kbar]
    (ℓ : ℕ) [Fact ℓ.Prime] (i : ℕ) where
  /-- A `ℚ_ℓ`-linear map `Hⁱ(X_s, ℚ_ℓ) → Hⁱ(X_η̄, ℚ_ℓ)`, in the role of the
  specialization map; any linear map (not tied to restriction). -/
  sp : ((pullback f (Spec.map (CommRingCat.ofHom (IsLocalRing.residue A)))).constantEllAdicSystem
      ℓ).rationalCohomology i →ₗ[ℚ_[ℓ]]
    ((pullback f (Spec.map (CommRingCat.ofHom (algebraMap A Kbar)))).constantEllAdicSystem
      ℓ).rationalCohomology i
  /-- A representation `I → GL(Hⁱ(X_η̄, ℚ_ℓ))`, in the role of the inertia action; any
  representation (not tied to `geometricGenericFiberAction`). -/
  ρ : Representation ℚ_[ℓ] (HenselianLocalRing.extensionInertiaGroup A K Kbar)
    (((pullback f (Spec.map (CommRingCat.ofHom (algebraMap A Kbar)))).constantEllAdicSystem
      ℓ).rationalCohomology i)
  /-- Specialized classes are inertia-invariant (`sp` factors through `Hⁱ(X, ℚ_ℓ)`). -/
  ρ_sp : ∀ σ x, ρ σ (sp x) = sp x

variable [HenselianLocalRing A] {K Kbar : Type u} [Field K] [Field Kbar] [Algebra A K]
  [Algebra K Kbar] [Algebra A Kbar] [IsScalarTower A K Kbar] {ℓ : ℕ} [Fact ℓ.Prime]
  {n : ℕ}

/-- The space of vanishing cycles `E ⊆ Hⁿ(X_η̄, ℚ_ℓ(m))`, `m = ⌊n/2⌋`, of a
representation `ρ` of the inertia group: the span of the variations `ρ(σ)x - x` (Mathlib's
`Coinvariants.ker`). `ρ` is an arbitrary representation, not the geometric inertia action
(which this library cannot yet induce on cohomology); for the geometric action `E` is the
line `ℚ_ℓ δ`.
See more: deligne-weil-1, (4.3), formula (4.3.1).
Catalogue: nt-def-vanishing-cycle-2. -/
def inertiaVanishingCycleSpace
    (T : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap A Kbar)))).TateTwist ℓ
      (n / 2 : ℕ))
    (ρ : Representation ℚ_[ℓ] (HenselianLocalRing.extensionInertiaGroup A K Kbar)
      (T.rationalCohomology n)) :
    Submodule ℚ_[ℓ] (T.rationalCohomology n) :=
  Representation.Coinvariants.ker ρ

/-- The vanishing cycle `δ ∈ Hⁿ(X_η̄, ℚ_ℓ(m))` of a representation `ρ` of the inertia
group: the element `e⁻¹(1)` of the space of vanishing cycles for a trivialisation
`e : E ≃ ℚ_ℓ`. `ρ` is an arbitrary representation, not the geometric inertia action; `δ` is
fixed only up to `ℚ_ℓ^×` (Deligne's `δ` is unique up to sign), and is never `0`.
See more: deligne-weil-1, (4.3), formula (4.3.1).
Catalogue: nt-def-vanishing-cycle-2. -/
def inertiaVanishingCycle
    (T : (pullback f (Spec.map (CommRingCat.ofHom (algebraMap A Kbar)))).TateTwist ℓ
      (n / 2 : ℕ))
    (ρ : Representation ℚ_[ℓ] (HenselianLocalRing.extensionInertiaGroup A K Kbar)
      (T.rationalCohomology n))
    (e : f.inertiaVanishingCycleSpace T ρ ≃ₗ[ℚ_[ℓ]] ℚ_[ℓ]) : T.rationalCohomology n :=
  (e.symm 1 : f.inertiaVanishingCycleSpace T ρ)

end AlgebraicGeometry.Scheme.Hom
