/-
The Poincaré-Lefschetz pairing of the cohomologies of a polarised manifold.
-/
import Canon.FieldTheory.BVBFV.PolarisedManifold
import Canon.Lemmas.Manifold.LocalCohomology.RelativeDuality

/-!
# The pairing of `H(M, ∂₂M)` with `H(M, ∂₁M)`

On a polarised manifold `M` the integral `∫_M β ∧ α` descends to cohomology, where it is a perfect
pairing of finite-dimensional spaces in complementary degrees.

## Main results

* `BVBFV.PolarisedManifold.finiteDimensional_cohomologyA`, `finiteDimensional_cohomologyB`.
* `BVBFV.PolarisedManifold.exists_cohomologyPairing`: the pairing of classes.
* `BVBFV.PolarisedManifold.eq_zero_of_wedgeIntegral_left`, `eq_zero_of_wedgeIntegral_right`: it is
  nondegenerate.
-/

open scoped Manifold ContDiff
open Manifold Manifold.LocalCohomology Module Set

set_option maxSynthPendingDepth 3

noncomputable section

namespace BVBFV.PolarisedManifold

/-- A bilinear form which vanishes on the kernels of surjections descends along them. -/
theorem exists_descend {A A' B B' : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup A']
    [Module ℝ A'] [AddCommGroup B] [Module ℝ B] [AddCommGroup B'] [Module ℝ B']
    {f : B →ₗ[ℝ] B'} {g : A →ₗ[ℝ] A'} (hf : Function.Surjective f) (hg : Function.Surjective g)
    (F : B →ₗ[ℝ] A →ₗ[ℝ] ℝ) (h₁ : ∀ x, f x = 0 → ∀ y, F x y = 0)
    (h₂ : ∀ y, g y = 0 → ∀ x, F x y = 0) :
    ∃ Φ : B' →ₗ[ℝ] A' →ₗ[ℝ] ℝ, ∀ x y, Φ (f x) (g y) = F x y := by
  obtain ⟨s, hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  obtain ⟨t, ht⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hg)
  refine ⟨F.compl₁₂ s t, fun x y => ?_⟩
  have ex : f (s (f x) - x) = 0 := by
    rw [map_sub, show f (s (f x)) = f x from LinearMap.congr_fun hs (f x), sub_self]
  have ey : g (t (g y) - y) = 0 := by
    rw [map_sub, show g (t (g y)) = g y from LinearMap.congr_fun ht (g y), sub_self]
  have e1 := h₁ _ ex (t (g y))
  have e2 := h₂ _ ey x
  rw [map_sub, LinearMap.sub_apply, sub_eq_zero] at e1
  rw [map_sub, sub_eq_zero] at e2
  exact e1.trans e2

/-- An alternating form of degree above the dimension is zero. -/
theorem alternating_eq_zero {m p : ℕ} (hp : m < p)
    (a : EuclideanSpace ℝ (Fin m) [⋀^Fin p]→L[ℝ] ℝ) : a = 0 := by
  ext v
  exact a.toAlternatingMap.map_linearDependent v fun hv => by
    have := hv.fintype_card_le_finrank
    rw [Fintype.card_fin, finrank_euclideanSpace_fin] at this
    omega

variable {n : ℕ} (P : PolarisedManifold n)

/-- The inclusion of the boundary is an embedding with injective differentials onto the
boundary. -/
theorem incl_spec : Topology.IsEmbedding P.incl ∧
    range P.incl = (𝓡∂ (n + 1)).boundary P.M ∧
    ∀ y, Function.Injective (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl y) :=
  ⟨P.isBoundary.2.1, P.isBoundary.2.2.1, P.isBoundary.2.2.2.1⟩

/-- `H(M, ∂₁M)` is finite-dimensional. -/
theorem finiteDimensional_cohomologyA (p : ℕ) : FiniteDimensional ℝ (P.cohomologyA p) :=
  finiteDimensional_relativeDeRhamCohomology P.smooth_incl P.incl_spec.2.2 P.incl_spec.2.1
    P.incl_spec.1 _ P.isClopen_aPart p

/-- `H(M, ∂₂M)` is finite-dimensional. -/
theorem finiteDimensional_cohomologyB (p : ℕ) : FiniteDimensional ℝ (P.cohomologyB p) :=
  finiteDimensional_relativeDeRhamCohomology P.smooth_incl P.incl_spec.2.2 P.incl_spec.2.1
    P.incl_spec.1 _ P.isClopen_aPart.compl p

/-- Above the dimension every class vanishes. -/
theorem cohomologyA_eq_zero {p : ℕ} (hp : n + 1 < p) (x : P.cohomologyA p) : x = 0 := by
  obtain ⟨α, rfl⟩ := Submodule.mkQ_surjective _ x
  have h : α = 0 := Subtype.ext (Subtype.ext (funext fun z => alternating_eq_zero hp _))
  rw [h]
  exact map_zero _

/-- Above the dimension every class vanishes. -/
theorem cohomologyB_eq_zero {p : ℕ} (hp : n + 1 < p) (x : P.cohomologyB p) : x = 0 := by
  obtain ⟨α, rfl⟩ := Submodule.mkQ_surjective _ x
  have h : α = 0 := Subtype.ext (Subtype.ext (funext fun z => alternating_eq_zero hp _))
  rw [h]
  exact map_zero _

variable {p q : ℕ}

/-- A closed form with Dirichlet condition on `∂₁M` is tangentially zero there. -/
theorem closedA_mem_compactFormsIn (α : P.closedA p) :
    α.1.1 ∈ compactFormsIn (I := 𝓡∂ (n + 1)) (tangentialZero (P.incl '' P.aPart)) univ p :=
  ⟨(mem_cocyclesOn_of_mem_ker P.smooth_incl P.incl_spec.2.2 P.incl_spec.2.1 _ α).1,
    univ, isCompact_univ, subset_rfl, fun x hx => absurd (mem_univ x) hx⟩

/-- A closed form with Dirichlet condition on `∂₂M` is closed and tangentially zero there. -/
theorem closedB_mem_cocyclesOn (β : P.closedB q) :
    β.1.1 ∈ cocyclesOn (I := 𝓡∂ (n + 1)) (tangentialZero (P.incl '' P.bPart)) univ q :=
  mem_cocyclesOn_of_mem_ker P.smooth_incl P.incl_spec.2.2 P.incl_spec.2.1 _ β

/-- The two conditions form a Stokes pair. -/
theorem isStokesPair : IsStokesPair (I := 𝓡∂ (n + 1)) (tangentialZero (P.incl '' P.bPart))
    (tangentialZero (P.incl '' P.aPart)) P.orientation := by
  refine isStokesPair_tangentialZero _ ?_
  rw [← P.incl_spec.2.1, ← image_union, bPart, compl_union_self, image_univ]

/-- The integral vanishes unless the degrees are complementary. -/
theorem wedgeIntegral_eq_zero_of_ne (h : p + q ≠ n + 1)
    (β : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ)
    (α : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin p]→L[ℝ] ℝ) :
    P.wedgeIntegral β α = 0 := by
  rw [wedgeIntegral, Manifold.integral, dif_neg]
  rw [finrank_euclideanSpace_fin]
  omega

/-- **The pairing of classes**: `∫ β ∧ α` depends only on the classes and is bilinear in them. -/
theorem exists_cohomologyPairing (p q : ℕ) :
    ∃ Φ : P.cohomologyB q →ₗ[ℝ] P.cohomologyA p →ₗ[ℝ] ℝ,
      ∀ (β : P.closedB q) (α : P.closedA p),
        Φ (P.classB q β) (P.classA p α) = P.wedgeIntegral β.1.1 α.1.1 := by
  by_cases hpq : q + p = n + 1
  swap
  · exact ⟨0, fun β α => (P.wedgeIntegral_eq_zero_of_ne (by omega) _ _).symm⟩
  have hdim : q + p = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) := by
    rw [finrank_euclideanSpace_fin]; exact hpq
  have hα := P.closedA_mem_compactFormsIn (p := p)
  have hβ := P.closedB_mem_cocyclesOn (q := q)
  let F : P.closedB q →ₗ[ℝ] P.closedA p →ₗ[ℝ] ℝ := LinearMap.mk₂ ℝ
    (fun β α => pairing P.orientation β.1.1 α.1.1)
    (fun β β' α => pairing_add_left P.orientation hdim isOpen_univ (hβ β).1 (hβ β').1 (hα α))
    (fun c β α => pairing_smul_left P.orientation hdim c _ _)
    (fun β α α' => pairing_add_right P.orientation hdim isOpen_univ (hβ β).1 (hα α) (hα α'))
    (fun c β α => pairing_smul_right P.orientation hdim c _ _)
  have hr : ∀ (β : P.closedB q) (α : P.closedA p),
      α.1.1 ∈ relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.aPart p → F β α = 0 := by
    intro β α h
    refine pairing_coboundary_eq_zero P.isStokesPair hdim isOpen_univ (hβ β) ?_
    cases p with
    | zero =>
      exact (Submodule.mem_bot ℝ).1 h
    | succ m =>
      obtain ⟨⟨ν, hν⟩, hd⟩ := h
      exact ⟨ν, ⟨(mem_relativeForms_iff P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 _).1
        hν, univ, isCompact_univ, subset_rfl, fun x hx => absurd (mem_univ x) hx⟩,
        fun x => congrFun hd x⟩
  have hl : ∀ (β : P.closedB q) (α : P.closedA p),
      β.1.1 ∈ relativeExactForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl P.bPart q → F β α = 0 := by
    intro β α h
    cases q with
    | zero =>
      show pairing P.orientation β.1.1 α.1.1 = 0
      rw [show β.1.1 = 0 from (Submodule.mem_bot ℝ).1 h,
        ← zero_smul ℝ (0 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin 0]→L[ℝ] ℝ),
        pairing_smul_left P.orientation hdim, zero_smul]
    | succ m =>
      obtain ⟨⟨ν, hν⟩, hd⟩ := h
      show pairing P.orientation β.1.1 α.1.1 = 0
      rw [show β.1.1 = Manifold.extDeriv (𝓡∂ (n + 1)) ν from hd.symm,
        pairing_extDeriv_left P.isStokesPair
          (show m + p + 1 = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) by omega) isOpen_univ
          ((mem_relativeForms_iff P.smooth_incl P.incl_spec.2.1.subset P.incl_spec.2.2 _).1 hν)
          (hα α),
        show Manifold.extDeriv (𝓡∂ (n + 1)) α.1.1 = 0 from LinearMap.mem_ker.1 α.2,
        ← zero_smul ℝ (0 : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (p + 1)]→L[ℝ] ℝ),
        pairing_smul_right P.orientation
          (show m + (p + 1) = finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) by omega),
        zero_smul, mul_zero, neg_zero]
  exact exists_descend (Submodule.mkQ_surjective _) (Submodule.mkQ_surjective _) F
    (fun β h α => hl β α ((Submodule.Quotient.mk_eq_zero _ (x := β)).1 h))
    (fun α h β => hr β α ((Submodule.Quotient.mk_eq_zero _ (x := α)).1 h))

/-- **Nondegeneracy**: a class of `H(M, ∂₂M)` orthogonal to `H(M, ∂₁M)` is zero. -/
theorem eq_zero_of_wedgeIntegral_right (hpq : q + p = n + 1) (β : P.closedB q)
    (h : ∀ α : P.closedA p, P.wedgeIntegral β.1.1 α.1.1 = 0) : P.classB q β = 0 := by
  refine (Submodule.Quotient.mk_eq_zero _).2 ?_
  refine mem_relativeExactForms_of_integral_wedgeForms_eq_zero P.smooth_incl P.incl_spec.2.2
    P.incl_spec.2.1 P.incl_spec.1 _ P.isClopen_aPart.compl P.orientation hpq β fun θ => ?_
  exact h ⟨⟨θ.1.1, θ.1.2.1, fun y hy => θ.1.2.2 y (by simpa [bPart] using hy)⟩, θ.2⟩

/-- **Surjectivity**: every functional on the cohomology relative to a set equal to the
complement of `∂₂M` is the pairing with a closed form. -/
theorem exists_wedgeIntegral_eq (hpq : q + p = n + 1) {t : Set P.N} {hto : IsOpen t}
    (ht : P.bPartᶜ = t) (φ : P.dirichletCohomology ⟨t, hto⟩ p →ₗ[ℝ] ℝ) :
    ∃ β : P.closedB q,
      ∀ θ : LinearMap.ker (relativeExtDerivLinear (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl t p),
        P.wedgeIntegral β.1.1 θ.1.1 = φ (P.dirichletClass ⟨t, hto⟩ p θ) := by
  subst ht
  exact exists_integral_wedgeForms_eq P.smooth_incl P.incl_spec.2.2 P.incl_spec.2.1
    P.incl_spec.1 P.bPart P.isClopen_aPart.compl P.orientation hpq φ

/-- **Nondegeneracy**: a class of `H(M, ∂₁M)` orthogonal to `H(M, ∂₂M)` is zero. -/
theorem eq_zero_of_wedgeIntegral_left (hpq : q + p = n + 1) (α : P.closedA p)
    (h : ∀ β : P.closedB q, P.wedgeIntegral β.1.1 α.1.1 = 0) : P.classA p α = 0 := by
  by_contra hne
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero ℝ hne
  obtain ⟨β, hβ⟩ := P.exists_wedgeIntegral_eq hpq (compl_compl P.aPart) φ
  exact hφ ((hβ α).symm.trans (h β))

end BVBFV.PolarisedManifold
