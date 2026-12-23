/-
The Euler characteristic of coherent modules on proper schemes.
-/
import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.AffineCover
import Canon.Lemmas.ClassicalLanglands.Coherent.Finiteness.Proper
import Canon.Lemmas.Homology.EulerShortExact

/-!
# The Euler characteristic of coherent modules

Let `X` be a scheme proper over a Noetherian domain `A`, for instance over a field.  The cohomology
modules of a coherent module `F` are finitely generated and zero in high degrees, so the alternating
sum of their ranks is defined.  It is additive in short exact sequences.

## Main definitions and results

* `AlgebraicGeometry.Scheme.Modules.eulerCharacteristic f F`: the number `χ(X, F)`.
* `AlgebraicGeometry.Scheme.Modules.exists_forall_subsingleton_cohomology`: the cohomology of
  quasi-coherent modules is zero from one degree on.
* `AlgebraicGeometry.Scheme.Modules.eulerCharacteristic_of_shortExact`: additivity.
* `AlgebraicGeometry.Scheme.Modules.eulerCharacteristic_add_cokernel`: for a map of coherent modules
  the difference for target and source is the one for cokernel and kernel.
-/

universe w w' u

open CategoryTheory Finset Limits Module TopologicalSpace

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {A : CommRingCat.{u}} {X : Scheme.{u}} (f : X ⟶ Spec A)
  [HasDerivedCategory.{w} X.Modules] [HasDerivedCategory.{w'} (ModuleCat.{u} A)]

/-- The Euler characteristic `χ(X, F) = ∑ (-1)ⁱ rank Hⁱ(X, F)` of a module `F` on a scheme `X` over
`A`. -/
def eulerCharacteristic (F : X.Modules) : ℤ :=
  ∑ᶠ i : ℕ, (-1) ^ i * (finrank A (cohomologyModule f F i) : ℤ)

/-- The cohomology of isomorphic modules. -/
def cohomologyModuleIso {F G : X.Modules} (e : F ≅ G) (i : ℤ) :
    cohomologyModule f F i ≅ cohomologyModule f G i :=
  (cohomologyFunctor f i).mapIso e

/-- Isomorphic modules have the same Euler characteristic. -/
theorem eulerCharacteristic_congr {F G : X.Modules} (e : F ≅ G) :
    eulerCharacteristic f F = eulerCharacteristic f G :=
  finsum_congr fun i => by rw [(cohomologyModuleIso f e i).toLinearEquiv.finrank_eq]

section Cech

variable {ι : Type} [LinearOrder ι] [Fintype ι] {U : ι → X.Opens} [X.IsSeparated]

/-- The cohomology of a quasi-coherent module is that of the Čech complex of a finite affine
cover. -/
def cechCohomologyIso (hU : ⨆ i, U i = ⊤) (haff : ∀ i, IsAffineOpen (U i)) (F : X.Modules)
    [F.IsQuasicoherent] (q : ℕ) :
    (FinsetComplex.complex (cechModuleSystem f U F)).homology q ≅ cohomologyModule f F q :=
  (cechModuleComplexHomologyIso f F q).symm ≪≫
    cohomologyIsoOfIso f (derivedSectionsObjCechIso f F hU haff) q

/-- The cohomology of a quasi-coherent module is zero from the number of opens of a finite affine
cover on. -/
theorem subsingleton_cohomology_of_card_le (hU : ⨆ i, U i = ⊤) (haff : ∀ i, IsAffineOpen (U i))
    (F : X.Modules) [F.IsQuasicoherent] {q : ℕ} (hq : Fintype.card ι ≤ q) :
    Subsingleton (cohomologyModule f F q) := by
  have h0 : IsEmpty (FinsetComplex.Simplex ι q) := ⟨fun s => by
    have := s.2
    have := s.1.card_le_univ
    omega⟩
  have : Subsingleton ↑((FinsetComplex.complex (cechModuleSystem f U F)).X q) :=
    ⟨fun x y => cechObj_ext (M := F) (n := q) f U fun s => h0.elim s⟩
  have h1 : (FinsetComplex.complex (cechModuleSystem f U F)).ExactAt q :=
    ShortComplex.exact_of_isZero_X₂ _ (ModuleCat.isZero_of_subsingleton
      ((FinsetComplex.complex (cechModuleSystem f U F)).X q))
  exact ModuleCat.subsingleton_of_isZero
    (h1.isZero_homology.of_iso (cechCohomologyIso f hU haff F q).symm)

end Cech

/-- On a quasi-compact separated scheme the cohomology of all quasi-coherent modules is zero from
one degree on. -/
theorem exists_forall_subsingleton_cohomology [X.IsSeparated] [CompactSpace X] :
    ∃ N : ℕ, ∀ (F : X.Modules) [F.IsQuasicoherent] (i : ℕ), N ≤ i →
      Subsingleton (cohomologyModule f F i) := by
  obtain ⟨N, U, haff, hU⟩ := X.exists_finite_affine_cover
  exact ⟨N, fun F _ i hi => subsingleton_cohomology_of_card_le f hU haff F (by simpa using hi)⟩

variable [IsDomain A]

/-- The Euler characteristic is a finite sum. -/
theorem eulerCharacteristic_eq_sum_range {F : X.Modules} {N : ℕ}
    (h : ∀ i : ℕ, N ≤ i → Subsingleton (cohomologyModule f F i)) :
    eulerCharacteristic f F =
      ∑ i ∈ range N, (-1) ^ i * (finrank A (cohomologyModule f F i) : ℤ) := by
  refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
  rw [coe_range, Set.mem_Iio]
  by_contra hN
  have := h i (not_lt.1 hN)
  exact hi (by simp [finrank_zero_of_subsingleton])

/-- Without higher cohomology the Euler characteristic is the rank of the global sections. -/
theorem eulerCharacteristic_eq_finrank {F : X.Modules}
    (h : ∀ i : ℕ, 0 < i → Subsingleton (cohomologyModule f F i)) :
    eulerCharacteristic f F = finrank A (cohomologyModule f F 0) := by
  rw [eulerCharacteristic_eq_sum_range f h]
  simp

variable [IsNoetherianRing A] [IsProper f]

/-- **Additivity of the Euler characteristic** in short exact sequences of coherent modules on a
proper scheme. -/
theorem eulerCharacteristic_of_shortExact {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₁ : coherent S.X₁) (h₂ : coherent S.X₂) (h₃ : coherent S.X₃) :
    eulerCharacteristic f S.X₂ = eulerCharacteristic f S.X₁ + eulerCharacteristic f S.X₃ := by
  have : X.IsSeparated := isSeparated_of_spec f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have := h₁.1
  have := h₂.1
  have := h₃.1
  obtain ⟨N, U, haff, hU⟩ := X.exists_finite_affine_cover
  have h0 (F : X.Modules) [F.IsQuasicoherent] (i : ℕ) (hi : N ≤ i) :
      Subsingleton (cohomologyModule f F i) :=
    subsingleton_cohomology_of_card_le f hU haff F (by simpa using hi)
  have hfin {F : X.Modules} [F.IsQuasicoherent] (hF : coherent F) (i : ℕ) :
      Module.Finite A ((FinsetComplex.complex (cechModuleSystem f U F)).homology i) :=
    have := finite_cohomology_of_coherent f hF i
    Module.Finite.equiv (cechCohomologyIso f hU haff F i).toLinearEquiv.symm
  have hr (F : X.Modules) [F.IsQuasicoherent] (i : ℕ) : finrank A (cohomologyModule f F i) =
      finrank A ((FinsetComplex.complex (cechModuleSystem f U F)).homology i) :=
    (cechCohomologyIso f hU haff F i).toLinearEquiv.finrank_eq.symm
  rw [eulerCharacteristic_eq_sum_range f (h0 S.X₁), eulerCharacteristic_eq_sum_range f (h0 S.X₂),
    eulerCharacteristic_eq_sum_range f (h0 S.X₃)]
  simp only [hr]
  have := h0 S.X₁ N le_rfl
  exact CochainComplex.sum_finrank_homology_of_shortExact (shortExact_cechSequence f haff hS)
    (hfin h₁) (hfin h₂) (hfin h₃)
    (cechCohomologyIso f hU haff S.X₁ N).toLinearEquiv.injective.subsingleton

/-- For a map of coherent modules the difference of the Euler characteristics of its target and its
source is that of its cokernel and its kernel. -/
theorem eulerCharacteristic_add_cokernel {F G : X.Modules} (φ : F ⟶ G) (hF : coherent F)
    (hG : coherent G) : eulerCharacteristic f F + eulerCharacteristic f (cokernel φ) =
      eulerCharacteristic f G + eulerCharacteristic f (kernel φ) := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have := hF.1
  have := hG.1
  let S : ShortComplex X.Modules := .mk (kernel.ι φ) (Abelian.factorThruImage φ)
    (by rw [← cancel_mono (Abelian.image.ι φ), Category.assoc, Abelian.image.fac, kernel.condition,
      zero_comp])
  let T : ShortComplex X.Modules := .mk (Abelian.image.ι φ) (cokernel.π φ) (kernel.condition _)
  let θ : S ⟶ .mk _ _ (kernel.condition φ) :=
    { τ₁ := 𝟙 _, τ₂ := 𝟙 _, τ₃ := Abelian.image.ι φ, comm₂₃ := by simp [S] }
  have : Epi θ.τ₁ := inferInstanceAs (Epi (𝟙 _))
  have : IsIso θ.τ₂ := inferInstanceAs (IsIso (𝟙 _))
  have : Mono θ.τ₃ := inferInstanceAs (Mono (Abelian.image.ι φ))
  have hS : S.ShortExact :=
    { exact := (ShortComplex.exact_iff_of_epi_of_isIso_of_mono θ).2 (ShortComplex.exact_kernel φ)
      mono_f := inferInstanceAs (Mono (kernel.ι φ))
      epi_g := inferInstanceAs (Epi (Abelian.factorThruImage φ)) }
  have hT : T.ShortExact :=
    { exact := ShortComplex.exact_kernel (cokernel.π φ)
      mono_f := inferInstanceAs (Mono (Abelian.image.ι φ))
      epi_g := inferInstanceAs (Epi (cokernel.π φ)) }
  have h1 := eulerCharacteristic_of_shortExact f hS (coherent_kernel φ hF) hF
    (coherent_image φ hF hG)
  have h2 := eulerCharacteristic_of_shortExact f hT (coherent_image φ hF hG) hG
    (coherent_cokernel φ hG)
  simp only [S, T] at h1 h2
  omega

end AlgebraicGeometry.Scheme.Modules
