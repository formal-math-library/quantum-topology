/-
Relative singular cochains as linear maps on the relative singular chains.
-/
import Canon.AlgebraicTopology.RelativeCohomology
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.SingularCohomology.Kronecker

/-!
# Relative singular cochains are linear maps on the relative singular chains

The relative singular chains of a pair `(X, S)` are the quotient `S_n(X; R) / S_n(S; R)`.  The
relative cochains of the library, which are cochains of `X` vanishing on the simplices of `S`, are
the `R`-linear maps from this quotient to the coefficients `A`, and the coboundary is composition
with the boundary.  So the relative cohomology is the cohomology of the complex of these linear
maps.

## Main definitions

* `Checks.RelativeCohomology.relativeChains R S n`: the module `S_n(X; R) / S_n(S; R)`.
* `Checks.RelativeCohomology.homEquiv`: its linear maps to `A` are the relative cochains.

## Main results

* `Checks.RelativeCohomology.homEquiv_mk`: the linear map of a cochain takes the class of a singular
  simplex to the value of the cochain on it.
* `Checks.RelativeCohomology.homEquiv_coboundary`: the coboundary of a relative cochain, as a
  linear map on relative chains, is the composition of the cochain with the boundary.
* `Checks.RelativeCohomology.exists_relativeCohomology_equiv`: relative cohomology from the linear
  maps on relative chains.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology

universe u v w

namespace Checks.RelativeCohomology

variable (R : Type w) [CommRing R] {X : Type u} [TopologicalSpace X]

/-- The chain map `S_*(S; R) → S_*(X; R)` of the inclusion of a subset `S` of `X`. -/
noncomputable abbrev inclusion (S : Set X) :
    singularChainComplexB R S ⟶ singularChainComplexB R X :=
  ((singularChainComplexFunctor (ModuleCat.{max u w} R)).obj
    (ModuleCat.of R (ULift.{u} R))).map (TopCat.ofHom ((ContinuousMap.id X).restrict S))

/-- The relative singular chains `S_n(X; R) / S_n(S; R)` of a pair `(X, S)`. -/
abbrev relativeChains (S : Set X) (n : ℕ) : Type (max u w) :=
  (singularChainComplexB R X).X n ⧸ LinearMap.range ((inclusion R S).f n).hom

/-- The boundary `S_m(X; R) / S_m(S; R) → S_n(X; R) / S_n(S; R)` of relative chains, which is zero
unless `m = n + 1`. -/
noncomputable def boundary (S : Set X) (m n : ℕ) :
    relativeChains R S m →ₗ[R] relativeChains R S n :=
  Submodule.mapQ _ _ ((singularChainComplexB R X).d m n).hom <| by
    rintro _ ⟨c, rfl⟩
    refine ⟨((singularChainComplexB R S).d m n).hom c, ?_⟩
    exact congrArg (fun f => f.hom c) ((inclusion R S).comm m n).symm

variable {R} {A : Type v} [AddCommGroup A] [Module R A] {S : Set X} {n : ℕ}

/-- A cochain vanishes on the simplices of `S` exactly when its evaluation vanishes on the chains
of `S`. -/
theorem mem_relativeCochains_iff {φ : singularCochain X A n} :
    φ ∈ relativeCochains R X A S n ↔
      LinearMap.range ((inclusion R S).f n).hom ≤ LinearMap.ker (singularChainEval R n φ) := by
  have h : φ ∈ relativeCochains R X A S n ↔
      singularChainEval R n (singularCochainMap R A n ((ContinuousMap.id X).restrict S) φ) = 0 :=
    (LinearEquiv.map_eq_zero_iff (singularChainEvalEquiv R n)).symm
  rw [h, LinearMap.range_le_ker_iff, LinearMap.ext_iff, LinearMap.ext_iff]
  exact forall_congr' fun c => by rw [singularChainEval_singularCochainMap]; rfl

variable (R A S n) in
/-- **Relative cochains are the linear maps on relative chains**: a relative cochain corresponds to
its evaluation on `S_n(X; R) / S_n(S; R)`. -/
noncomputable def homEquiv : relativeCochains R X A S n ≃ₗ[R] relativeChains R S n →ₗ[R] A :=
  LinearEquiv.ofBijective
    { toFun := fun φ => Submodule.liftQ _ (singularChainEval R n φ.1)
        (mem_relativeCochains_iff.1 φ.2)
      map_add' := fun φ ψ => Submodule.linearMap_qext _ <| LinearMap.ext fun c => by
        simp [map_add]
      map_smul' := fun r φ => Submodule.linearMap_qext _ <| LinearMap.ext fun c => by
        simp [map_smul] } <| by
    refine ⟨fun φ ψ h => Subtype.ext ((singularChainEval_bijective R n).1 ?_), fun L => ?_⟩
    · exact LinearMap.ext fun c => congrArg (fun k => k (Submodule.Quotient.mk c)) h
    · obtain ⟨φ, hφ⟩ := (singularChainEval_bijective R n).2 (L.comp (Submodule.mkQ _))
      refine ⟨⟨φ, mem_relativeCochains_iff.2 ?_⟩, Submodule.linearMap_qext _ hφ⟩
      rw [hφ]
      exact fun c hc => by simp [(Submodule.Quotient.mk_eq_zero _).2 hc]

/-- The value of a relative cochain on the class of a singular simplex `σ` is its value at `σ`. -/
theorem homEquiv_mk (φ : relativeCochains R X A S n)
    (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌) :
    homEquiv R A S n φ (Submodule.Quotient.mk (singularSimplexChain R σ)) = φ.1 σ :=
  singularChainEval_singularSimplexChain R φ.1 σ

/-- **The coboundary of relative cochains is composition with the boundary** of relative
chains. -/
theorem homEquiv_coboundary (φ : relativeCochains R X A S n)
    (ψ : relativeCochains R X A S (n + 1)) (h : ψ.1 = singularCoboundary R X A n φ.1) :
    homEquiv R A S (n + 1) ψ = (homEquiv R A S n φ).comp (boundary R S (n + 1) n) := by
  refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
  change singularChainEval R (n + 1) ψ.1 c =
    singularChainEval R n φ.1 (((singularChainComplexB R X).d (n + 1) n).hom c)
  rw [h, singularChainEval_d]

/-- The coboundary into degree `n`, which is zero for `n = 0`, in terms of linear maps. -/
theorem homEquiv_coboundaryTo (φ : relativeCochains R X A S (n - 1)) :
    homEquiv R A S n ⟨_, singularCoboundaryTo_mem_relativeCochains n φ.2⟩ =
      (homEquiv R A S (n - 1) φ).comp (boundary R S n (n - 1)) := by
  cases n with
  | zero =>
    have h : boundary R S 0 0 = 0 := Submodule.linearMap_qext _ <| LinearMap.ext fun c => by
      change Submodule.Quotient.mk (((singularChainComplexB R X).d 0 0).hom c) = 0
      rw [(singularChainComplexB R X).shape 0 0 (by simp)]
      rfl
    refine Eq.trans ?_ (congrArg (homEquiv R A S 0 φ).comp h).symm
    rw [LinearMap.comp_zero, LinearEquiv.map_eq_zero_iff]
    exact Subtype.ext (singularCoboundaryTo_zero φ.1)
  | succ m => exact homEquiv_coboundary φ _ rfl

variable (R A S n) in
/-- **Relative cohomology is the cohomology of the linear maps on the relative chains**: the linear
maps `f : S_n(X; R) / S_n(S; R) → A` with `f ∘ ∂ = 0`, modulo those of the form `g ∘ ∂`.  In degree
`0` only zero is of this form. -/
theorem exists_relativeCohomology_equiv :
    ∃ e : relativeCohomology R X A S n ≃ₗ[R]
        LinearMap.ker (LinearMap.lcomp R A (boundary R S (n + 1) n)) ⧸
          (LinearMap.range (LinearMap.lcomp R A (boundary R S n (n - 1)))).submoduleOf _,
      ∀ (φ : relativeCocycles R X A S n) (f), f.1 = homEquiv R A S n ⟨φ, φ.2.1⟩ →
        e (Submodule.Quotient.mk φ) = Submodule.Quotient.mk f := by
  have hker : ∀ φ : relativeCochains R X A S n, homEquiv R A S n φ ∈
      LinearMap.ker (LinearMap.lcomp R A (boundary R S (n + 1) n)) ↔
        φ.1 ∈ relativeCocycles R X A S n := fun φ => by
    rw [LinearMap.mem_ker, mem_relativeCocycles_iff, and_iff_right φ.2]
    refine Iff.trans (Eq.congr_left (homEquiv_coboundary φ
      ⟨_, singularCoboundary_mem_relativeCochains_of_mem φ.2⟩ rfl).symm) ?_
    rw [LinearEquiv.map_eq_zero_iff]
    exact Subtype.ext_iff
  let f : relativeCocycles R X A S n →ₗ[R]
      LinearMap.ker (LinearMap.lcomp R A (boundary R S (n + 1) n)) :=
    ((homEquiv R A S n).toLinearMap ∘ₗ Submodule.inclusion inf_le_left).codRestrict _
      fun φ => (hker _).2 φ.2
  have hf : Function.Bijective f := by
    refine ⟨fun φ ψ h => ?_, fun L => ?_⟩
    · have h' : (f φ).1 = (f ψ).1 := by rw [h]
      exact Subtype.ext (Subtype.mk.inj ((homEquiv R A S n).injective h'))
    · obtain ⟨φ, hφ⟩ := (homEquiv R A S n).surjective L.1
      exact ⟨⟨φ.1, (hker φ).1 (hφ ▸ L.2)⟩, Subtype.ext hφ⟩
  refine ⟨Submodule.Quotient.equiv _ _ (LinearEquiv.ofBijective f hf) ?_, fun φ L h =>
    congrArg Submodule.Quotient.mk (Subtype.ext h.symm : f φ = L)⟩
  ext L
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    obtain ⟨η, hη, h⟩ := mem_relativeCoboundaries_iff.1 hφ
    exact ⟨homEquiv R A S (n - 1) ⟨η, hη⟩, (homEquiv_coboundaryTo ⟨η, hη⟩).symm.trans
      (congrArg (homEquiv R A S n) (Subtype.ext h))⟩
  · rintro ⟨g, hg⟩
    obtain ⟨η, rfl⟩ := (homEquiv R A S (n - 1)).surjective g
    obtain ⟨φ, rfl⟩ := hf.2 L
    refine ⟨φ, mem_relativeCoboundaries_iff.2 ⟨η.1, η.2, ?_⟩, rfl⟩
    exact congrArg Subtype.val ((homEquiv R A S n).injective ((homEquiv_coboundaryTo η).trans hg))

end Checks.RelativeCohomology
