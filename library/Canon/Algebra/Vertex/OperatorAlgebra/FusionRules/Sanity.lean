/-
Tests for the fusion rules of a chiral algebra.
-/
import Canon.Algebra.Vertex.OperatorAlgebra.FusionRules
import Canon.Algebra.Vertex.Rational.Fusion
import Canon.Lemmas.VertexOperatorAlgebra.SquareZero

/-!
# Tests for `VertexOperatorAlgebra.fusionRules`

* General facts: the space of couplings is the space of intertwining operators (a coupling is the
  family of modes of exactly one intertwining operator, and these families are their own linear
  span); a label occurs in a fusion rule exactly when a nonzero coupling exists; its multiplicity
  is the number of linearly independent intertwining operators, the dimension of the span of
  their families of modes, and `0` when there are arbitrarily many independent ones; under the
  standing conditions the spaces of couplings are finite-dimensional; isomorphic families of
  modules have the same fusion rules; `CFT.fusionProduct` multiplies labels by the fusion
  rules.
* Over the vertex operator algebra of a finite-dimensional commutative algebra the spaces of
  couplings are finite-dimensional.
* The one-dimensional vertex operator algebra `ℂ`: the fusion coefficient of three vector spaces
  is the product of their dimensions; the fusion rule of the vacuum sector is `[1] · [1] = [1]`;
  the fusion rules of `ℂ⁰`, `ℂ¹`, `ℂ²` have multiplicities `4` and `8`.
* The vertex operator algebra `ℂ × ℂ`: its two simple modules are, up to isomorphism, its
  irreducible modules, each once, and form a spectrum with the fusion rules
  `[i] · [j] = δ_{ij} [i]`; with the regular module added they form none.
* The vertex operator algebra `ℂ[x, y]/(x, y)²` with its trivial module `ℂ` and its regular
  module `R`: the place of the labels matters, `N_{ℂℂ}^R = 2` while `N_{Rℂ}^ℂ = N_{ℂR}^ℂ = 1`,
  and `[ℂ] · [ℂ] = [ℂ] + 2 [R]`.
-/

namespace VertexOperatorAlgebra.FusionRulesTests

noncomputable section

open VertexOperator

section General

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {A : VertexOperatorAlgebra V} {Λ : Type*}

/-- Every intertwining operator is a coupling. -/
theorem mode_mem_couplingSpace {M₁ M₂ M₃ : A.ModuleCat} (𝒴 : IntertwiningOperator M₁ M₂ M₃) :
    𝒴.mode ∈ couplingSpace M₁ M₂ M₃ :=
  ⟨𝒴, rfl⟩

/-- The couplings are the intertwining operators and nothing else: a family of bilinear maps is
a coupling exactly when it is the family of modes of an intertwining operator. -/
theorem mem_couplingSpace_iff {M₁ M₂ M₃ : A.ModuleCat}
    {f : ℂ → M₁.carrier →ₗ[ℂ] M₂.carrier →ₗ[ℂ] M₃.carrier} :
    f ∈ couplingSpace M₁ M₂ M₃ ↔ ∃ 𝒴 : IntertwiningOperator M₁ M₂ M₃, 𝒴.mode = f :=
  Iff.rfl

/-- The space of couplings is the space of intertwining operators: sending an intertwining
operator to its family of modes is a bijection onto the space of couplings. -/
theorem bijective_mode_couplingSpace (M₁ M₂ M₃ : A.ModuleCat) :
    Function.Bijective fun 𝒴 : IntertwiningOperator M₁ M₂ M₃ =>
      (⟨𝒴.mode, mode_mem_couplingSpace 𝒴⟩ : couplingSpace M₁ M₂ M₃) :=
  ⟨fun _ _ h => IntertwiningOperator.mode_injective (congrArg Subtype.val h),
    fun ⟨_, 𝒴, h⟩ => ⟨𝒴, Subtype.ext h⟩⟩

/-- The families of modes of the intertwining operators already form a subspace: the space of
couplings is their linear span. -/
theorem couplingSpace_eq_span (M₁ M₂ M₃ : A.ModuleCat) :
    couplingSpace M₁ M₂ M₃ =
      Submodule.span ℂ (Set.range fun 𝒴 : IntertwiningOperator M₁ M₂ M₃ => 𝒴.mode) :=
  (Submodule.span_eq (couplingSpace M₁ M₂ M₃)).symm

/-- There is no coupling exactly when every intertwining operator is zero. -/
theorem couplingSpace_eq_bot_iff {M₁ M₂ M₃ : A.ModuleCat} :
    couplingSpace M₁ M₂ M₃ = ⊥ ↔ ∀ 𝒴 : IntertwiningOperator M₁ M₂ M₃, 𝒴.mode = 0 := by
  rw [Submodule.eq_bot_iff]
  exact ⟨fun h 𝒴 => h _ ⟨𝒴, rfl⟩, by rintro h _ ⟨𝒴, rfl⟩; exact h 𝒴⟩

/-- The fusion coefficient vanishes exactly when no coupling exists. -/
theorem fusionCoefficient_eq_zero_iff (S : Λ → A.ModuleCat) (α β γ : Λ)
    [Module.Finite ℂ (couplingSpace (S α) (S β) (S γ))] :
    fusionCoefficient S α β γ = 0 ↔
      ∀ 𝒴 : IntertwiningOperator (S α) (S β) (S γ), 𝒴.mode = 0 := by
  rw [fusionCoefficient, Submodule.finrank_eq_zero, couplingSpace_eq_bot_iff]

/-- The fusion coefficient is the number of linearly independent couplings: if `n` intertwining
operators are linearly independent and every intertwining operator is a combination of them,
then the fusion coefficient is `n`. -/
theorem fusionCoefficient_eq_card (S : Λ → A.ModuleCat) (α β γ : Λ) {n : ℕ}
    (I : Fin n → IntertwiningOperator (S α) (S β) (S γ))
    (hli : LinearIndependent ℂ fun i => (I i).mode)
    (hspan : ∀ J : IntertwiningOperator (S α) (S β) (S γ),
      ∃ c : Fin n → ℂ, J.mode = ∑ i, c i • (I i).mode) :
    fusionCoefficient S α β γ = n := by
  have h : couplingSpace (S α) (S β) (S γ) = Submodule.span ℂ (Set.range fun i => (I i).mode) := by
    refine le_antisymm ?_ (Submodule.span_le.2 ?_)
    · rintro _ ⟨J, rfl⟩
      obtain ⟨c, hc⟩ := hspan J
      change J.mode ∈ _
      rw [hc]
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      exact ⟨I i, rfl⟩
  rw [fusionCoefficient, h, finrank_span_eq_card hli, Fintype.card_fin]

/-- Outside the source's domain: when the space of couplings is not finite-dimensional, the
fusion coefficient is `0`. -/
theorem fusionCoefficient_of_not_finite (S : Λ → A.ModuleCat) (α β γ : Λ)
    (h : ¬ FiniteDimensional ℂ (couplingSpace (S α) (S β) (S γ))) :
    fusionCoefficient S α β γ = 0 :=
  Module.finrank_of_infinite_dimensional (K := ℂ) (V := couplingSpace (S α) (S β) (S γ)) h

/-- Under the standing conditions on a vertex operator algebra the spaces of couplings are
finite-dimensional. -/
theorem finite_couplingSpace (hA : A.StandingConditions) (M₁ M₂ M₃ : A.ModuleCat) :
    Module.Finite ℂ (couplingSpace M₁ M₂ M₃) := by
  obtain ⟨n, I, hI⟩ := hA.finite_intertwiningOperator M₁ M₂ M₃
  have h : couplingSpace M₁ M₂ M₃ ≤ Submodule.span ℂ (Set.range fun i => (I i).mode) := by
    rintro _ ⟨J, rfl⟩
    obtain ⟨c, hc⟩ := hI J
    change J.mode ∈ _
    rw [hc]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : Module.Finite ℂ (Submodule.span ℂ (Set.range fun i => (I i).mode)) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  exact Submodule.finiteDimensional_of_le h

/-- The labels that occur in a fusion rule are those that couple: `γ` occurs in `[α] · [β]`
exactly when there is a nonzero intertwining operator from `S α ⊗ S β` to `S γ`. -/
theorem mem_support_fusionSum_iff (S : Λ → A.ModuleCat)
    (hS : ∀ α β, (Function.support (fusionCoefficient S α β)).Finite) (α β γ : Λ)
    [Module.Finite ℂ (couplingSpace (S α) (S β) (S γ))] :
    γ ∈ (fusionSum S hS α β).support ↔
      ∃ 𝒴 : IntertwiningOperator (S α) (S β) (S γ), 𝒴.mode ≠ 0 := by
  rw [Finsupp.mem_support_iff, fusionSum_apply, Ne, fusionCoefficient_eq_zero_iff]
  push Not
  rfl

/-- The multiplicity of `γ` in the fusion rule `[α] · [β]` vanishes exactly when no coupling of
type `(α, β; γ)` exists: every intertwining operator from `S α ⊗ S β` to `S γ` is zero. -/
theorem fusionSum_apply_eq_zero_iff (S : Λ → A.ModuleCat)
    (hS : ∀ α β, (Function.support (fusionCoefficient S α β)).Finite) (α β γ : Λ)
    [Module.Finite ℂ (couplingSpace (S α) (S β) (S γ))] :
    fusionSum S hS α β γ = 0 ↔
      ∀ 𝒴 : IntertwiningOperator (S α) (S β) (S γ), 𝒴.mode = 0 :=
  fusionCoefficient_eq_zero_iff S α β γ

/-- The multiplicity of `γ` in the fusion rule `[α] · [β]` is the number of linearly independent
couplings of type `(α, β; γ)`: if `n` intertwining operators from `S α ⊗ S β` to `S γ` are
linearly independent and every such intertwining operator is a combination of them, then `γ`
occurs `n` times. -/
theorem fusionSum_apply_eq_card (S : Λ → A.ModuleCat)
    (hS : ∀ α β, (Function.support (fusionCoefficient S α β)).Finite) (α β γ : Λ) {n : ℕ}
    (I : Fin n → IntertwiningOperator (S α) (S β) (S γ))
    (hli : LinearIndependent ℂ fun i => (I i).mode)
    (hspan : ∀ J : IntertwiningOperator (S α) (S β) (S γ),
      ∃ c : Fin n → ℂ, J.mode = ∑ i, c i • (I i).mode) :
    fusionSum S hS α β γ = n :=
  fusionCoefficient_eq_card S α β γ I hli hspan

/-- The multiplicity of `γ` in the fusion rule `[α] · [β]` is the dimension of the linear span of
the families of modes of the intertwining operators from `S α ⊗ S β` to `S γ`. -/
theorem fusionSum_apply_eq_finrank_span (S : Λ → A.ModuleCat)
    (hS : ∀ α β, (Function.support (fusionCoefficient S α β)).Finite) (α β γ : Λ) :
    fusionSum S hS α β γ = Module.finrank ℂ (Submodule.span ℂ
      (Set.range fun 𝒴 : IntertwiningOperator (S α) (S β) (S γ) => 𝒴.mode)) := by
  rw [fusionSum_apply, fusionCoefficient, couplingSpace_eq_span]

/-- Outside the source's domain: if there are arbitrarily many linearly independent intertwining
operators from `S α ⊗ S β` to `S γ`, so that their space is not finite-dimensional, then `γ` does
not occur in the fusion rule `[α] · [β]`. -/
theorem fusionSum_apply_of_forall_exists_linearIndependent (S : Λ → A.ModuleCat)
    (hS : ∀ α β, (Function.support (fusionCoefficient S α β)).Finite) (α β γ : Λ)
    (h : ∀ n : ℕ, ∃ I : Fin n → IntertwiningOperator (S α) (S β) (S γ),
      LinearIndependent ℂ fun i => (I i).mode) :
    fusionSum S hS α β γ = 0 := by
  refine fusionCoefficient_of_not_finite S α β γ fun hfin => ?_
  obtain ⟨I, hI⟩ := h (Module.finrank ℂ (couplingSpace (S α) (S β) (S γ)) + 1)
  have hli : LinearIndependent ℂ fun i =>
      (⟨(I i).mode, mode_mem_couplingSpace (I i)⟩ : couplingSpace (S α) (S β) (S γ)) :=
    LinearIndependent.of_comp (couplingSpace (S α) (S β) (S γ)).subtype hI
  have := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at this
  omega

/-- The inverse of an isomorphism of modules commutes with the fields. -/
theorem isHom_symm {M M' : A.ModuleCat} (e : M.carrier ≃ₗ[ℂ] M'.carrier)
    (he : IsHom M.Y M'.Y e.toLinearMap) : IsHom M'.Y M.Y e.symm.toLinearMap := fun a n x => by
  apply e.injective
  have h := he a n (e.symm x)
  simp only [LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h ⊢
  exact h.symm

/-- An intertwining operator carried along isomorphisms of the three modules:
`𝒴'(x₁, z) x₂ = e₃ (𝒴(e₁⁻¹ x₁, z) e₂⁻¹ x₂)`. -/
def transport {M₁ M₂ M₃ M₁' M₂' M₃' : A.ModuleCat}
    (e₁ : M₁.carrier ≃ₗ[ℂ] M₁'.carrier) (he₁ : IsHom M₁.Y M₁'.Y e₁.toLinearMap)
    (e₂ : M₂.carrier ≃ₗ[ℂ] M₂'.carrier) (he₂ : IsHom M₂.Y M₂'.Y e₂.toLinearMap)
    (e₃ : M₃.carrier ≃ₗ[ℂ] M₃'.carrier) (he₃ : IsHom M₃.Y M₃'.Y e₃.toLinearMap)
    (𝒴 : IntertwiningOperator M₁ M₂ M₃) : IntertwiningOperator M₁' M₂' M₃' where
  mode h := LinearEquiv.arrowCongr e₁ (LinearEquiv.arrowCongr e₂ e₃) (𝒴.mode h)
  mode_eq_zero h x₁ x₂ := by
    obtain ⟨N, hN⟩ := 𝒴.mode_eq_zero h (e₁.symm x₁) (e₂.symm x₂)
    exact ⟨N, fun k hk => by
      rw [LinearEquiv.arrowCongr_apply, LinearEquiv.arrowCongr_apply, hN k hk, map_zero]⟩
  jacobi a x₁ x₂ m r n := by
    have hs₁ : ∀ (k : ℤ) (x : M₁'.carrier),
        e₁.symm (ncoeff (M₁'.Y a) k x) = ncoeff (M₁.Y a) k (e₁.symm x) :=
      isHom_symm e₁ he₁ a
    have hs₂ : ∀ (k : ℤ) (x : M₂'.carrier),
        e₂.symm (ncoeff (M₂'.Y a) k x) = ncoeff (M₂.Y a) k (e₂.symm x) :=
      isHom_symm e₂ he₂ a
    have h₃ : ∀ (k : ℤ) (z : M₃.carrier),
        ncoeff (M₃'.Y a) k (e₃ z) = e₃ (ncoeff (M₃.Y a) k z) := fun k z => (he₃ a k z).symm
    have key : ∀ F : ℕ → M₃.carrier, ∑ᶠ j, e₃ (F j) = e₃ (∑ᶠ j, F j) :=
      fun F => (e₃.toAddEquiv.map_finsum F).symm
    have hl : ∀ j : ℕ, Ring.choose (m : ℂ) j •
        (LinearEquiv.arrowCongr e₁ (LinearEquiv.arrowCongr e₂ e₃) (𝒴.mode ((m : ℂ) + n - j)))
          (ncoeff (M₁'.Y a) (r + j) x₁) x₂ =
        e₃ (Ring.choose (m : ℂ) j •
          𝒴.mode ((m : ℂ) + n - j) (ncoeff (M₁.Y a) (r + j) (e₁.symm x₁)) (e₂.symm x₂)) :=
      fun j => by
        rw [LinearEquiv.arrowCongr_apply, LinearEquiv.arrowCongr_apply, hs₁, map_smul]
    have hr : ∀ j : ℕ, ((-1) ^ j * Ring.choose (r : ℂ) j) •
        (ncoeff (M₃'.Y a) (m + r - j)
            ((LinearEquiv.arrowCongr e₁ (LinearEquiv.arrowCongr e₂ e₃) (𝒴.mode (n + j))) x₁ x₂) -
          (-1 : ℂ) ^ r • (LinearEquiv.arrowCongr e₁ (LinearEquiv.arrowCongr e₂ e₃)
            (𝒴.mode (n + (r : ℂ) - j))) x₁ (ncoeff (M₂'.Y a) (m + j) x₂)) =
        e₃ (((-1) ^ j * Ring.choose (r : ℂ) j) •
          (ncoeff (M₃.Y a) (m + r - j) (𝒴.mode (n + j) (e₁.symm x₁) (e₂.symm x₂)) -
            (-1 : ℂ) ^ r •
              𝒴.mode (n + (r : ℂ) - j) (e₁.symm x₁) (ncoeff (M₂.Y a) (m + j) (e₂.symm x₂)))) :=
      fun j => by
        rw [LinearEquiv.arrowCongr_apply, LinearEquiv.arrowCongr_apply,
          LinearEquiv.arrowCongr_apply, LinearEquiv.arrowCongr_apply, hs₂, h₃, map_smul, map_sub,
          map_smul]
    beta_reduce
    rw [finsum_congr hl, finsum_congr hr, key, key]
    exact congrArg e₃ (𝒴.jacobi a (e₁.symm x₁) (e₂.symm x₂) m r n)
  mode_translation h x₁ := by
    ext x₂
    have hs₁ : e₁.symm ((M₁'.Y A.conformalVector).stressCoeff (-1) x₁) =
        (M₁.Y A.conformalVector).stressCoeff (-1) (e₁.symm x₁) :=
      isHom_symm e₁ he₁ A.conformalVector (-1 + 1) x₁
    rw [LinearEquiv.arrowCongr_apply, LinearEquiv.arrowCongr_apply, hs₁, 𝒴.mode_translation,
      LinearMap.smul_apply, map_smul, LinearMap.smul_apply, LinearEquiv.arrowCongr_apply,
      LinearEquiv.arrowCongr_apply]

/-- The fusion coefficients depend only on the isomorphism classes of the representations:
isomorphic families of modules have the same fusion coefficients. -/
theorem fusionCoefficient_congr (S S' : Λ → A.ModuleCat)
    (h : ∀ α, Isomorphic (S α).Y (S' α).Y) (α β γ : Λ) :
    fusionCoefficient S α β γ = fusionCoefficient S' α β γ := by
  obtain ⟨e₁, he₁⟩ := h α
  obtain ⟨e₂, he₂⟩ := h β
  obtain ⟨e₃, he₃⟩ := h γ
  let Φ : (ℂ → (S α).carrier →ₗ[ℂ] (S β).carrier →ₗ[ℂ] (S γ).carrier) ≃ₗ[ℂ]
      (ℂ → (S' α).carrier →ₗ[ℂ] (S' β).carrier →ₗ[ℂ] (S' γ).carrier) :=
    LinearEquiv.piCongrRight fun _ => LinearEquiv.arrowCongr e₁ (LinearEquiv.arrowCongr e₂ e₃)
  have hmap : (couplingSpace (S α) (S β) (S γ)).map (Φ : _ →ₗ[ℂ] _) =
      couplingSpace (S' α) (S' β) (S' γ) := by
    ext g
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨_, ⟨𝒴, rfl⟩, rfl⟩
      exact ⟨transport e₁ he₁ e₂ he₂ e₃ he₃ 𝒴, rfl⟩
    · rintro ⟨𝒴', rfl⟩
      refine ⟨_, ⟨transport e₁.symm (isHom_symm e₁ he₁) e₂.symm (isHom_symm e₂ he₂) e₃.symm
        (isHom_symm e₃ he₃) 𝒴', rfl⟩, ?_⟩
      funext k
      ext x y
      simp [Φ, transport, LinearEquiv.arrowCongr_apply]
  rw [fusionCoefficient, fusionCoefficient, ← hmap, LinearEquiv.finrank_map_eq]

/-- The fusion rules depend only on the isomorphism classes of the representations: isomorphic
families of modules have the same fusion rules. -/
theorem fusionSum_congr (S S' : Λ → A.ModuleCat) (h : ∀ α, Isomorphic (S α).Y (S' α).Y)
    (hS : ∀ α β, (Function.support (fusionCoefficient S α β)).Finite)
    (hS' : ∀ α β, (Function.support (fusionCoefficient S' α β)).Finite) (α β : Λ) :
    fusionSum S hS α β = fusionSum S' hS' α β := by
  ext γ
  exact fusionCoefficient_congr S S' h α β γ

/-- Link with the fusion product of a rational conformal field theory: for finitely many
labels, `CFT.fusionProduct` with the fusion coefficients as structure constants multiplies two
labels by the fusion rule, `[α] · [β] = ∑_γ N_{αβ}^γ [γ]`. -/
theorem cft_fusionProduct_single_single [Finite Λ] (S : Λ → A.ModuleCat) (α β γ : Λ) :
    CFT.fusionProduct (fusionCoefficient S) (Finsupp.single α 1) (Finsupp.single β 1) γ =
      (fusionSum S (fun _ _ => Set.toFinite _) α β γ : ℤ) := by
  simp only [CFT.fusionProduct, Finsupp.linearCombination_single, one_smul,
    Finsupp.coe_equivFunOnFinite_symm, fusionSum_apply]

end General

section OfCommAlgebra

variable {R : Type*} [CommRing R] [Algebra ℂ R] [Nontrivial R] [FiniteDimensional ℂ R]
  {X₁ X₂ X₃ : Type} [AddCommGroup X₁] [Module ℂ X₁] [FiniteDimensional ℂ X₁] [AddCommGroup X₂]
  [Module ℂ X₂] [FiniteDimensional ℂ X₂] [AddCommGroup X₃] [Module ℂ X₃] [FiniteDimensional ℂ X₃]

/-- Over the vertex operator algebra of a finite-dimensional commutative algebra the source's
standing assumption holds: the spaces of couplings are finite-dimensional. -/
theorem finiteDimensional_couplingSpace_module (ρ₁ : R →ₐ[ℂ] Module.End ℂ X₁)
    (ρ₂ : R →ₐ[ℂ] Module.End ℂ X₂) (ρ₃ : R →ₐ[ℂ] Module.End ℂ X₃) :
    FiniteDimensional ℂ (couplingSpace (ofCommAlgebra.module ρ₁) (ofCommAlgebra.module ρ₂)
      (ofCommAlgebra.module ρ₃)) := by
  rw [couplingSpace_eq_span, ofCommAlgebra.span_range_mode]
  infer_instance

end OfCommAlgebra

section Scalar

/-- Over the one-dimensional vertex operator algebra `ℂ` the fusion coefficient of three vector
spaces is the product of their dimensions: every bilinear map is a coupling. -/
theorem fusionCoefficient_scalarModule {Λ : Type*} (X : Λ → Type) [∀ α, AddCommGroup (X α)]
    [∀ α, Module ℂ (X α)] [∀ α, FiniteDimensional ℂ (X α)] (α β γ : Λ) :
    fusionCoefficient (fun α => scalarModule (X α)) α β γ =
      Module.finrank ℂ (X α) * (Module.finrank ℂ (X β) * Module.finrank ℂ (X γ)) := by
  rw [fusionCoefficient, couplingSpace_eq_span]
  exact finrank_span_range_mode_scalarModule (X α) (X β) (X γ)

/-- Over the one-dimensional vertex operator algebra `ℂ`, with finitely many labels: in the
fusion rule of two vector spaces a third one occurs with multiplicity the product of the three
dimensions. -/
theorem fusionSum_scalarModule_apply {Λ : Type*} [Finite Λ] (X : Λ → Type)
    [∀ α, AddCommGroup (X α)] [∀ α, Module ℂ (X α)] [∀ α, FiniteDimensional ℂ (X α)]
    (α β γ : Λ) :
    fusionSum (fun α => scalarModule (X α)) (fun _ _ => Set.toFinite _) α β γ =
      Module.finrank ℂ (X α) * (Module.finrank ℂ (X β) * Module.finrank ℂ (X γ)) :=
  fusionCoefficient_scalarModule X α β γ

/-- The trivial theory: the one-dimensional vertex operator algebra `ℂ` with its vacuum sector
has the single fusion coefficient `1`. -/
theorem fusionCoefficient_vacuum :
    fusionCoefficient (fun _ : Unit => scalarModule ℂ) () () () = 1 := by
  rw [fusionCoefficient_scalarModule fun _ : Unit => ℂ, Module.finrank_self]

/-- The trivial theory has the fusion rule `[1] · [1] = [1]`. -/
theorem fusionSum_vacuum :
    fusionSum (fun _ : Unit => scalarModule ℂ) (fun _ _ => Set.toFinite _) () () =
      Finsupp.single () 1 := by
  ext
  rw [fusionSum_apply, fusionCoefficient_vacuum, Finsupp.single_eq_same]

/-- The modules `ℂ⁰`, `ℂ¹`, `ℂ²` of the one-dimensional vertex operator algebra `ℂ`. -/
def powerModules : Fin 3 → (ofCommAlgebra ℂ).ModuleCat :=
  fun n => scalarModule (Fin n → ℂ)

/-- Multiplicities: the fusion coefficient of `ℂˡ`, `ℂᵐ`, `ℂⁿ` is `l m n`. -/
theorem fusionCoefficient_powerModules (l m n : Fin 3) :
    fusionCoefficient powerModules l m n = l * (m * n) := by
  refine (fusionCoefficient_scalarModule (fun n : Fin 3 => Fin n → ℂ) l m n).trans ?_
  simp

/-- A fusion rule with multiplicities: `[ℂ²] · [ℂ²] = 4 [ℂ¹] + 8 [ℂ²]`. -/
theorem fusionSum_powerModules_two_two :
    fusionSum powerModules (fun _ _ => Set.toFinite _) 2 2 =
      Finsupp.single 1 4 + Finsupp.single 2 8 := by
  ext n
  rw [fusionSum_apply, fusionCoefficient_powerModules]
  fin_cases n <;> simp

/-- Nothing couples to the zero module: `[ℂ⁰] · [ℂᵐ] = 0`. -/
theorem fusionSum_powerModules_zero (m : Fin 3) :
    fusionSum powerModules (fun _ _ => Set.toFinite _) 0 m = 0 := by
  ext n
  rw [fusionSum_apply, fusionCoefficient_powerModules]
  simp

/-- With infinitely many labels the finiteness asked by `fusionSum` can fail: over the
one-dimensional vertex operator algebra `ℂ`, the module `ℂ¹` couples with itself into every
`ℂⁿ`, `n ≥ 1`. -/
theorem not_finite_support_fusionCoefficient :
    ¬ (Function.support
      (fusionCoefficient (fun n : ℕ => scalarModule (Fin n → ℂ)) 1 1)).Finite := by
  have h : Function.support (fusionCoefficient (fun n : ℕ => scalarModule (Fin n → ℂ)) 1 1) =
      Set.Ici 1 := by
    ext n
    rw [Function.mem_support, fusionCoefficient_scalarModule fun n : ℕ => Fin n → ℂ]
    simp [Nat.one_le_iff_ne_zero]
  rw [h]
  exact (Set.Ici_infinite 1)

end Scalar

section TwoVacua

/-- The representation of the algebra `ℂ × ℂ` on `ℂ` through its first factor (`b = false`) or
through its second factor (`b = true`). -/
def factorRep (b : Bool) : ℂ × ℂ →ₐ[ℂ] Module.End ℂ ℂ :=
  (scalarRep ℂ).comp (if b then AlgHom.snd ℂ ℂ ℂ else AlgHom.fst ℂ ℂ ℂ)

theorem factorRep_apply (b : Bool) (a : ℂ × ℂ) (x : ℂ) :
    factorRep b a x = (if b then a.2 else a.1) * x := by
  cases b <;> rfl

/-- The two simple modules of the vertex operator algebra `ℂ × ℂ`: the two vacuum sectors of a
sum of two trivial theories. -/
abbrev factorModules : Bool → (ofCommAlgebra (ℂ × ℂ)).ModuleCat :=
  fun b => ofCommAlgebra.module (factorRep b)

/-- Among three copies of one simple module of `ℂ × ℂ` every bilinear map is balanced. -/
theorem balanced_factorRep_self (i : Bool) :
    ofCommAlgebra.balanced (factorRep i) (factorRep i) (factorRep i) = ⊤ :=
  eq_top_iff.2 fun B _ => ⟨fun a x y => by
    rw [factorRep_apply, factorRep_apply, ← smul_eq_mul, map_smul, LinearMap.smul_apply,
      smul_eq_mul], fun a x y => by
    rw [factorRep_apply, factorRep_apply, ← smul_eq_mul, map_smul, smul_eq_mul]⟩

/-- Among simple modules of `ℂ × ℂ` that are not all the same no nonzero bilinear map is
balanced. -/
theorem balanced_factorRep_of_ne {i j k : Bool} (h : ¬ (i = j ∧ j = k)) :
    ofCommAlgebra.balanced (factorRep i) (factorRep j) (factorRep k) = ⊥ := by
  rw [eq_bot_iff]
  intro B hB
  rw [Submodule.mem_bot]
  refine LinearMap.ext_ring (LinearMap.ext_ring ?_)
  change B 1 1 = 0
  have h1 := hB.1 (1, 0) 1 1
  have h2 := hB.1 (0, 1) 1 1
  have h3 := hB.2 (1, 0) 1 1
  have h4 := hB.2 (0, 1) 1 1
  simp only [factorRep_apply] at h1 h2 h3 h4
  cases i <;> cases j <;> cases k <;>
    simp only [Bool.false_eq_true, ↓reduceIte, mul_one, one_mul, zero_mul, map_zero,
      LinearMap.zero_apply] at h1 h2 h3 h4 <;>
    first
      | exact absurd ⟨rfl, rfl⟩ h
      | exact h1 | exact h1.symm | exact h2 | exact h2.symm
      | exact h3 | exact h3.symm

/-- The fusion coefficients of the two simple modules of `ℂ × ℂ`: `N_{ij}^k = 1` if
`i = j = k`, and `0` otherwise. -/
theorem fusionCoefficient_factorModules (i j k : Bool) :
    fusionCoefficient factorModules i j k = if i = j ∧ j = k then 1 else 0 := by
  rw [fusionCoefficient, couplingSpace_eq_span]
  refine (ofCommAlgebra.finrank_span_range_mode (factorRep i) (factorRep j)
    (factorRep k)).trans ?_
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h
    rw [balanced_factorRep_self, finrank_top, Module.finrank_linearMap,
      Module.finrank_linearMap, Module.finrank_self]
  · rw [balanced_factorRep_of_ne h, finrank_bot]

/-- The fusion rules of the two simple modules of `ℂ × ℂ`: `[i] · [i] = [i]`, and
`[i] · [j] = 0` for `i ≠ j`. -/
theorem fusionSum_factorModules (i j : Bool) :
    fusionSum factorModules (fun _ _ => Set.toFinite _) i j =
      if i = j then Finsupp.single i 1 else 0 := by
  ext k
  rw [fusionSum_apply, fusionCoefficient_factorModules]
  cases i <;> cases j <;> cases k <;> simp

/-- The two sectors of `ℂ × ℂ` do not couple: there is no nonzero intertwining operator from
the product of the two different simple modules to either of them. -/
theorem mode_eq_zero_of_factorModules (k : Bool)
    (𝒴 : IntertwiningOperator (factorModules false) (factorModules true) (factorModules k)) :
    𝒴.mode = 0 := by
  have hB : 𝒴.mode (-1) ∈
      ofCommAlgebra.balanced (factorRep false) (factorRep true) (factorRep k) :=
    ⟨ofCommAlgebra.mode_neg_one_left 𝒴, ofCommAlgebra.mode_neg_one_right 𝒴⟩
  rw [balanced_factorRep_of_ne (by simp), Submodule.mem_bot] at hB
  funext h
  by_cases hh : h = -1
  · rw [hh]
    exact hB
  · exact ofCommAlgebra.mode_eq_zero_of_ne 𝒴 hh

end TwoVacua

section SquareZero

open SquareZero

/-- The trivial module `ℂ` (label `false`) and the regular module (label `true`) of the vertex
operator algebra `ℂ[x, y]/(x, y)²`. -/
def squareZeroModules : Bool → (ofCommAlgebra SquareZero).ModuleCat
  | false => ofCommAlgebra.module trivialRep
  | true => ofCommAlgebra.module regularRep

/-- Two linearly independent couplings from `ℂ ⊗ ℂ` to the regular module `R` of
`ℂ[x, y]/(x, y)²`: `N_{ℂℂ}^R = 2`. -/
theorem fusionCoefficient_squareZeroModules_false_false_true :
    fusionCoefficient squareZeroModules false false true = 2 := by
  rw [fusionCoefficient, couplingSpace_eq_span]
  exact (ofCommAlgebra.finrank_span_range_mode trivialRep trivialRep regularRep).trans
    finrank_balanced_trivial_trivial_regular

/-- One coupling from `R ⊗ ℂ` to `ℂ`: `N_{Rℂ}^ℂ = 1`. -/
theorem fusionCoefficient_squareZeroModules_true_false_false :
    fusionCoefficient squareZeroModules true false false = 1 := by
  rw [fusionCoefficient, couplingSpace_eq_span]
  exact (ofCommAlgebra.finrank_span_range_mode regularRep trivialRep trivialRep).trans
    finrank_balanced_regular_trivial_trivial

/-- One coupling from `ℂ ⊗ R` to `ℂ`: `N_{ℂR}^ℂ = 1`. -/
theorem fusionCoefficient_squareZeroModules_false_true_false :
    fusionCoefficient squareZeroModules false true false = 1 := by
  rw [fusionCoefficient, couplingSpace_eq_span]
  exact (ofCommAlgebra.finrank_span_range_mode trivialRep regularRep trivialRep).trans
    finrank_balanced_trivial_regular_trivial

/-- One coupling from `ℂ ⊗ ℂ` to `ℂ`: `N_{ℂℂ}^ℂ = 1`. -/
theorem fusionCoefficient_squareZeroModules_false_false_false :
    fusionCoefficient squareZeroModules false false false = 1 := by
  rw [fusionCoefficient, couplingSpace_eq_span]
  exact (ofCommAlgebra.finrank_span_range_mode trivialRep trivialRep trivialRep).trans
    finrank_balanced_trivial_trivial_trivial

/-- The place of the labels matters: the label that occurs in a fusion rule is that of the
module of values. The regular module `R` occurs twice in `[ℂ] · [ℂ]`, while `ℂ` occurs once in
`[R] · [ℂ]` and once in `[ℂ] · [R]`. -/
theorem fusionSum_squareZeroModules_apply :
    fusionSum squareZeroModules (fun _ _ => Set.toFinite _) false false true = 2 ∧
      fusionSum squareZeroModules (fun _ _ => Set.toFinite _) true false false = 1 ∧
      fusionSum squareZeroModules (fun _ _ => Set.toFinite _) false true false = 1 :=
  ⟨fusionCoefficient_squareZeroModules_false_false_true,
    fusionCoefficient_squareZeroModules_true_false_false,
    fusionCoefficient_squareZeroModules_false_true_false⟩

/-- The fusion rule `[ℂ] · [ℂ] = [ℂ] + 2 [R]` of the trivial module of `ℂ[x, y]/(x, y)²`. -/
theorem fusionSum_squareZeroModules_false_false :
    fusionSum squareZeroModules (fun _ _ => Set.toFinite _) false false =
      Finsupp.single false 1 + Finsupp.single true 2 := by
  ext k
  rw [fusionSum_apply]
  cases k
  · rw [fusionCoefficient_squareZeroModules_false_false_false]
    simp
  · rw [fusionCoefficient_squareZeroModules_false_false_true]
    simp

/-- The fusion rules of a spectrum are the formal sums of the fusion coefficients, and such sums
have multiplicities that depend on the place of the labels: `[ℂ²] · [ℂ²] = 4 [ℂ¹] + 8 [ℂ²]` over
`ℂ`, and `[ℂ] · [ℂ] = [ℂ] + 2 [R]` over `ℂ[x, y]/(x, y)²`. -/
theorem fusionRules_eq_fusionSum_multiplicities :
    (∀ {V : Type} [AddCommGroup V] [Module ℂ V] {A : VertexOperatorAlgebra V} {Λ : Type}
      {S : Λ → A.ModuleCat} (hS : IsPrimarySpectrum S) (α β : Λ),
      fusionRules hS α β = fusionSum S hS.finite_support α β) ∧
    fusionSum powerModules (fun _ _ => Set.toFinite _) 2 2 =
      Finsupp.single 1 4 + Finsupp.single 2 8 ∧
    fusionSum squareZeroModules (fun _ _ => Set.toFinite _) false false =
      Finsupp.single false 1 + Finsupp.single true 2 :=
  ⟨fun _ _ _ => rfl, fusionSum_powerModules_two_two, fusionSum_squareZeroModules_false_false⟩

end SquareZero

section Spectrum

/-- Over the one-dimensional vertex operator algebra every field of a module is a constant
multiple of the identity in the mode `-1`. -/
theorem ncoeff_Y_scalar (M : (ofCommAlgebra ℂ).ModuleCat) (a : ℂ) (n : ℤ) :
    ncoeff (M.Y a) n = if n = -1 then a • 1 else 0 := by
  have h1 : (ofCommAlgebra ℂ).vacuum = 1 := rfl
  have h := M.ncoeff_Y_vacuum n
  rw [h1] at h
  have ha : a = a • (1 : ℂ) := by simp
  rw [ha, map_smul, map_smul]
  simp only [Pi.smul_apply, h]
  split_ifs <;> simp

/-- The vacuum sector `ℂ` of the one-dimensional vertex operator algebra can serve as the
spectrum of a theory with one primary field. -/
theorem isPrimarySpectrum_vacuum : IsPrimarySpectrum fun _ : Unit => scalarModule ℂ :=
  ⟨fun _ => ⟨inferInstanceAs (Nontrivial ℂ), fun N _ => Ideal.eq_bot_or_top N⟩,
    fun _ _ _ => finiteDimensional_couplingSpace_module _ _ _, fun _ _ => Set.toFinite _⟩

/-- The fusion rule of that theory is `[1] · [1] = [1]`. -/
theorem fusionRules_vacuum_spectrum :
    fusionRules isPrimarySpectrum_vacuum () () = Finsupp.single () 1 :=
  fusionSum_vacuum

/-- Infinitely many labels with the representation `ℂ` are no spectrum: the sum
`[α] · [β] = ∑_γ [γ]` would be infinite. -/
theorem not_isPrimarySpectrum_infinite :
    ¬ IsPrimarySpectrum fun _ : ℕ => scalarModule ℂ := fun h => by
  refine Set.infinite_univ ((h.finite_support 0 0).subset fun n _ => ?_)
  rw [Function.mem_support, fusionCoefficient_scalarModule fun _ : ℕ => ℂ]
  simp

/-- The modules `ℂ⁰`, `ℂ¹`, `ℂ²` are no spectrum: `ℂ⁰` is not irreducible. -/
theorem not_isPrimarySpectrum_powerModules : ¬ IsPrimarySpectrum powerModules := fun h => by
  have h0 : Nontrivial (powerModules 0).carrier := (h.1 0).1
  obtain ⟨x, y, hxy⟩ := h0.exists_pair_ne
  exact hxy (funext fun i : Fin 0 => i.elim0)

/-- The multiplicity in a fusion rule of a theory counts the couplings: if `n` intertwining
operators are linearly independent and every intertwining operator of that type is a combination
of them, the label occurs `n` times. -/
theorem fusionRules_apply_eq_card {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A : VertexOperatorAlgebra V} {Λ : Type*} {S : Λ → A.ModuleCat} (hS : IsPrimarySpectrum S)
    (α β γ : Λ) {n : ℕ} (I : Fin n → IntertwiningOperator (S α) (S β) (S γ))
    (hli : LinearIndependent ℂ fun i => (I i).mode)
    (hspan : ∀ J : IntertwiningOperator (S α) (S β) (S γ),
      ∃ c : Fin n → ℂ, J.mode = ∑ i, c i • (I i).mode) :
    fusionRules hS α β γ = n :=
  fusionSum_apply_eq_card S hS.finite_support α β γ I hli hspan

/-- A label occurs in the fusion rules of a theory exactly when a nonzero coupling exists. -/
theorem mem_support_fusionRules_iff {V : Type*} [AddCommGroup V] [Module ℂ V]
    {A : VertexOperatorAlgebra V} {Λ : Type*} {S : Λ → A.ModuleCat} (hS : IsPrimarySpectrum S)
    (α β γ : Λ) :
    γ ∈ (fusionRules hS α β).support ↔
      ∃ 𝒴 : IntertwiningOperator (S α) (S β) (S γ), 𝒴.mode ≠ 0 := by
  have := hS.2.1 α β γ
  rw [Finsupp.mem_support_iff]
  refine (not_congr (Submodule.finrank_eq_zero (S := couplingSpace (S α) (S β) (S γ)))).trans ?_
  rw [couplingSpace_eq_bot_iff]
  simp only [not_forall, ne_eq]

end Spectrum

section CommAlgebraSpectrum

variable {R : Type} [CommRing R] [Algebra ℂ R] [Nontrivial R] [FiniteDimensional ℂ R]

/-- On every module of the vertex operator algebra of a commutative algebra the fields are
constant: only the mode `-1` is nonzero. -/
theorem ncoeff_Y_eq_zero_of_ne (M : (ofCommAlgebra R).ModuleCat) (a : R) {n : ℤ} (hn : n ≠ -1) :
    ncoeff (M.Y a) n = 0 := by
  have h1 : (ofCommAlgebra R).vacuum = 1 := rfl
  have hvac : ∀ k : ℤ, ncoeff (M.Y (1 : R)) k = if k = -1 then 1 else 0 :=
    h1 ▸ M.ncoeff_Y_vacuum
  have hA : ∀ k : ℤ, k ≠ -1 → ncoeff ((ofCommAlgebra R).Y a) k = 0 := fun k hk => by
    change ncoeff (constantField _ a) k = 0
    rw [ncoeff_constantField, if_neg hk]
  refine LinearMap.ext fun x => ?_
  rcases lt_or_ge n 0 with hneg | hpos
  · have h := M.jacobi a (1 : R) x 0 n (-1)
    rw [finsum_eq_zero_of_forall_eq_zero (fun j => by
        rcases j with _ | j
        · rw [hA _ (by simpa using hn)]; simp
        · rw [Int.cast_zero, Ring.choose_zero_pos ℂ j.succ_pos, zero_smul]),
      finsum_eq_single _ 0 (fun j hj => by
        simp only [hvac]; rw [if_neg (by omega), if_neg (by simp; omega)]; simp)] at h
    simp only [hvac] at h
    rw [if_pos (by simp), if_neg (by simp; omega)] at h
    simpa using h.symm
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hpos
    have h := M.jacobi a (1 : R) x 0 (-2) (k + 1 : ℤ)
    rw [finsum_eq_zero_of_forall_eq_zero (fun j => by
        rcases j with _ | j
        · rw [hA _ (by omega)]; simp
        · rw [Int.cast_zero, Ring.choose_zero_pos ℂ j.succ_pos, zero_smul]),
      finsum_eq_single _ k (fun j hj => by
        simp only [hvac]; rw [if_neg (by omega), if_neg (by simp; omega)]; simp)] at h
    simp only [hvac] at h
    rw [if_neg (by omega), if_pos (by simp; omega)] at h
    have hc : Ring.choose (((-2 : ℤ)) : ℂ) k = (-1) ^ k * (k + 1) := by
      rw [show (((-2 : ℤ)) : ℂ) = -2 by norm_num, Ring.choose_neg,
        show (2 : ℂ) + k - 1 = ((k + 1 : ℕ) : ℂ) by push_cast; ring, Ring.choose_natCast,
        Nat.choose_succ_self_right, Units.smul_def, Int.coe_negOnePow_natCast, zsmul_eq_mul]
      push_cast
      rfl
    rw [hc] at h
    have hk : ((k : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero k
    simpa [hk] using h.symm

/-- On every module of the vertex operator algebra of a commutative algebra the mode `-1`
multiplies. -/
theorem ncoeff_Y_mul (M : (ofCommAlgebra R).ModuleCat) (a b : R) (x : M.carrier) :
    ncoeff (M.Y (a * b)) (-1) x = ncoeff (M.Y a) (-1) (ncoeff (M.Y b) (-1) x) := by
  have h := M.jacobi a b x 0 (-1) (-1)
  rw [finsum_eq_single _ 0 (fun j hj => by
      rw [Int.cast_zero, Ring.choose_zero_pos ℂ (Nat.pos_of_ne_zero hj), zero_smul]),
    finsum_eq_single _ 0 (fun j hj => by
      dsimp only
      rw [ncoeff_Y_eq_zero_of_ne M b (show (-1 : ℤ) + j ≠ -1 by omega),
        ncoeff_Y_eq_zero_of_ne M a (show (0 : ℤ) + j ≠ -1 by omega)]
      simp)] at h
  have hA : ncoeff ((ofCommAlgebra R).Y a) (-1) b = a * b := by
    change ncoeff (constantField _ a) (-1) b = a * b
    rw [ncoeff_constantField, if_pos rfl]
    rfl
  simpa [ncoeff_Y_eq_zero_of_ne M a (show (0 : ℤ) ≠ -1 by omega), hA] using h

/-- The two simple modules of `ℂ × ℂ` form a spectrum. -/
theorem isPrimarySpectrum_factorModules : IsPrimarySpectrum factorModules :=
  ⟨fun _ => ⟨inferInstanceAs (Nontrivial ℂ), fun N _ => Ideal.eq_bot_or_top N⟩,
    fun _ _ _ => finiteDimensional_couplingSpace_module _ _ _, fun _ _ => Set.toFinite _⟩

/-- The two simple modules of `ℂ × ℂ` are not isomorphic. -/
theorem eq_of_isomorphic_factorModules (i j : Bool)
    (h : Isomorphic (factorModules i).Y (factorModules j).Y) : i = j := by
  obtain ⟨e, he⟩ := h
  have h0 := he (1, 0) (-1) 1
  rw [ofCommAlgebra.ncoeff_module_Y, ofCommAlgebra.ncoeff_module_Y, if_pos rfl, if_pos rfl] at h0
  have hne : e 1 ≠ 0 := e.map_ne_zero_iff.2 one_ne_zero
  simp only [LinearEquiv.coe_coe, factorRep_apply, mul_one] at h0
  cases i <;> cases j <;> simp [hne] at h0 ⊢
  exact hne h0.symm

/-- Every irreducible module of `ℂ × ℂ` is one of the two simple modules: this spectrum is the
whole spectrum of irreducible representations, each occurring once. -/
theorem exists_isomorphic_factorModules (M : (ofCommAlgebra (ℂ × ℂ)).ModuleCat)
    (hM : IsIrreducible M.Y) : ∃ b, Isomorphic M.Y (factorModules b).Y := by
  obtain ⟨hnt, hsimple⟩ := hM
  let P : Module.End ℂ M.carrier := ncoeff (M.Y (1, 0)) (-1)
  have hvac : ncoeff (M.Y (1 : ℂ × ℂ)) (-1) = 1 :=
    (M.ncoeff_Y_vacuum (-1)).trans (if_pos rfl)
  have hY : ∀ a : ℂ × ℂ, ncoeff (M.Y a) (-1) = a.2 • 1 + (a.1 - a.2) • P := fun a => by
    have ha : a = a.2 • (1 : ℂ × ℂ) + (a.1 - a.2) • ((1, 0) : ℂ × ℂ) :=
      Prod.ext (by simp) (by simp)
    conv_lhs => rw [ha]
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply]
    rw [hvac]
  have hP : ∀ y, P (P y) = P y := fun y => by
    refine (ncoeff_Y_mul M (1, 0) (1, 0) y).symm.trans ?_
    simp [P]
  have hrange : VertexOperatorAlgebra.IsStable M.Y (LinearMap.range P) := by
    rintro a n y ⟨z, rfl⟩
    by_cases hn : n = -1
    · exact ⟨ncoeff (M.Y a) (-1) z, by
        rw [hn, hY]; simp [hP]⟩
    · rw [ncoeff_Y_eq_zero_of_ne M a hn]; exact Submodule.zero_mem _
  obtain ⟨b, hb⟩ : ∃ b : Bool, ∀ a : ℂ × ℂ,
      ncoeff (M.Y a) (-1) = (if b then a.2 else a.1) • 1 := by
    rcases hsimple _ hrange with h | h
    · refine ⟨true, fun a => ?_⟩
      rw [hY, LinearMap.range_eq_bot.1 h, smul_zero, add_zero, if_pos rfl]
    · refine ⟨false, fun a => ?_⟩
      have h1 : P = 1 := LinearMap.ext fun y => by
        obtain ⟨z, rfl⟩ := LinearMap.range_eq_top.1 h y
        exact hP z
      rw [hY, h1, ← add_smul, add_sub_cancel, if_neg (by simp)]
  obtain ⟨x, hx⟩ := exists_ne (0 : M.carrier)
  have htop : Submodule.span ℂ {x} = ⊤ := by
    refine (hsimple _ fun a n y hy => ?_).resolve_left
      (by simpa [Submodule.span_singleton_eq_bot] using hx)
    by_cases hn : n = -1
    · rw [hn, hb]; exact Submodule.smul_mem _ _ hy
    · rw [ncoeff_Y_eq_zero_of_ne M a hn]; exact Submodule.zero_mem _
  let e : M.carrier ≃ₗ[ℂ] ℂ := (LinearEquiv.ofTop _ htop).symm ≪≫ₗ
    (LinearEquiv.toSpanNonzeroSingleton ℂ M.carrier x hx).symm
  refine ⟨b, e, fun a n y => ?_⟩
  rw [ofCommAlgebra.ncoeff_module_Y]
  by_cases hn : n = -1
  · rw [hn, hb, if_pos rfl, factorRep_apply]; cases b <;> simp
  · rw [ncoeff_Y_eq_zero_of_ne M a hn, if_neg hn]; simp

/-- The fusion rules of the theory of `ℂ × ℂ`: `[i] · [i] = [i]`, and `[i] · [j] = 0` for
`i ≠ j`. -/
theorem fusionRules_factorModules (i j : Bool) :
    fusionRules isPrimarySpectrum_factorModules i j = if i = j then Finsupp.single i 1 else 0 :=
  fusionSum_factorModules i j

/-- The vacuum sector `ℂ × ℂ = [false] + [true]` of this theory is the unit of the fusion rules,
which are symmetric in the two labels. -/
theorem fusionRules_factorModules_unit_symm (i j : Bool) :
    fusionRules isPrimarySpectrum_factorModules false j +
        fusionRules isPrimarySpectrum_factorModules true j = Finsupp.single j 1 ∧
      fusionRules isPrimarySpectrum_factorModules i j =
        fusionRules isPrimarySpectrum_factorModules j i := by
  simp only [fusionRules_factorModules]
  cases i <;> cases j <;> simp

/-- A family with the regular module of `ℂ × ℂ` is no spectrum: that module is not
irreducible, so no primary field generates it. -/
theorem not_isPrimarySpectrum_regular :
    ¬ IsPrimarySpectrum fun _ : Unit =>
      ofCommAlgebra.module (Algebra.lmul ℂ (ℂ × ℂ)) := fun h => by
  have hst : IsStable (ofCommAlgebra.module (Algebra.lmul ℂ (ℂ × ℂ))).Y
      (LinearMap.range (LinearMap.inl ℂ ℂ ℂ)) := by
    rintro a n _ ⟨x, rfl⟩
    rw [ofCommAlgebra.ncoeff_module_Y]
    split_ifs
    · exact ⟨a.1 * x, Prod.ext rfl (mul_zero a.2).symm⟩
    · exact Submodule.zero_mem _
  rcases (h.1 ()).2 _ hst with h0 | h0
  · have h1 : ((1, 0) : ℂ × ℂ) ∈ LinearMap.range (LinearMap.inl ℂ ℂ ℂ) := ⟨1, rfl⟩
    rw [h0, Submodule.mem_bot] at h1
    exact one_ne_zero (congrArg Prod.fst h1)
  · obtain ⟨x, hx⟩ := h0 ▸ Submodule.mem_top (R := ℂ) (x := ((0, 1) : ℂ × ℂ))
    exact zero_ne_one (congrArg Prod.snd hx)

end CommAlgebraSpectrum

end

end VertexOperatorAlgebra.FusionRulesTests
