/-
The homology of a complex that sits in a module with a differential.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ConcreteCategory
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# The homology of a complex that sits in a module with a differential

A complex of modules is often given by one module `M` with an endomorphism `δ` and submodules `B n`,
the chains of degree `n`.  Its homology in the degree `n` is then the space of the classes in
`ker δ / im δ` of the cycles in `B n`.
-/

open CategoryTheory

namespace AdditionalLemmas

/-- **The homology of a complex that sits in a module with a differential.**  Let the maps `J n`
embed the chain groups of a complex in a module with an endomorphism `δ` that extends the
differentials, and let `B n` be their images.  If every boundary in `B (n + 1)` is the boundary of a
chain in `B n`, the homology in the degree `i` consists of the classes of the cycles in `B i`. -/
theorem nonempty_homology_linearEquiv {R M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (K : CochainComplex (ModuleCat.{0} R) ℤ) (δ : M →ₗ[R] M) (B : ℤ → Submodule R M)
    (J : ∀ n : ℤ, K.X n →ₗ[R] M) (hJ : ∀ n, Function.Injective (J n))
    (hδ : ∀ (n : ℤ) (z : K.X n), δ (J n z) = J (n + 1) ((K.d n (n + 1)).hom z))
    (hB : ∀ n, LinearMap.range (J n) = B n)
    (hlift : ∀ n f, δ f ∈ B (n + 1) → ∃ g ∈ B n, δ g = δ f) (i : ℤ) :
    Nonempty (K.homology i ≃ₗ[R] ↥(((B i).submoduleOf (LinearMap.ker δ)).map
      ((LinearMap.range δ).submoduleOf (LinearMap.ker δ)).mkQ)) := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by ring⟩
  have hcycle (c : K.cycles (j + 1)) : J (j + 1) ((K.iCycles (j + 1)).hom c) ∈ LinearMap.ker δ := by
    rw [LinearMap.mem_ker, hδ]
    refine (congrArg (J (j + 1 + 1)) ?_).trans (map_zero _)
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.iCycles_d (j + 1) (j + 1 + 1))) c
  let φ : K.cycles (j + 1) →ₗ[R] LinearMap.ker δ :=
    ((J (j + 1)).comp (K.iCycles (j + 1)).hom).codRestrict _ hcycle
  let ψ := ((LinearMap.range δ).submoduleOf (LinearMap.ker δ)).mkQ.comp φ
  have hker : LinearMap.ker (K.homologyπ (j + 1)).hom = LinearMap.ker ψ := by
    ext c
    have h1 : c ∈ LinearMap.ker ψ ↔ ∃ f, δ f = J (j + 1) ((K.iCycles (j + 1)).hom c) :=
      Submodule.Quotient.mk_eq_zero _
    rw [h1]
    constructor
    · intro hc
      have hex : (ShortComplex.mk (K.toCycles j (j + 1)) (K.homologyπ (j + 1))
          (K.toCycles_comp_homologyπ j (j + 1))).Exact :=
        ShortComplex.exact_of_g_is_cokernel _ (K.homologyIsCokernel j (j + 1) (by simp))
      obtain ⟨y, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex c hc
      refine ⟨J j y, (hδ j y).trans (congrArg (J (j + 1)) ?_)⟩
      exact (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.toCycles_i j (j + 1))) y).symm
    · rintro ⟨f, hf⟩
      obtain ⟨g, hg, hgf⟩ := hlift j f
        (hf ▸ (hB (j + 1)).le (LinearMap.mem_range_self (J (j + 1)) _))
      obtain ⟨y, rfl⟩ := (hB j).ge hg
      rw [hf, hδ] at hgf
      have hy : (K.toCycles j (j + 1)).hom y = c := by
        apply (ModuleCat.mono_iff_injective (K.iCycles (j + 1))).1 inferInstance
        refine (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (K.toCycles_i j (j + 1))) y).trans ?_
        exact hJ _ hgf
      rw [← hy]
      exact LinearMap.congr_fun
        (congrArg ModuleCat.Hom.hom (K.toCycles_comp_homologyπ j (j + 1))) y
  have hrange : LinearMap.range ψ = ((B (j + 1)).submoduleOf (LinearMap.ker δ)).map
      ((LinearMap.range δ).submoduleOf (LinearMap.ker δ)).mkQ := by
    rw [LinearMap.range_comp]
    refine congrArg (Submodule.map _) (le_antisymm ?_ ?_)
    · rintro _ ⟨c, rfl⟩
      exact (hB (j + 1)).le (LinearMap.mem_range_self (J (j + 1)) _)
    · rintro ⟨f, hf⟩ hfB
      obtain ⟨z, rfl⟩ := (hB (j + 1)).ge hfB
      have hz : (K.d (j + 1) (j + 1 + 1)).hom z = 0 := by
        apply hJ
        rw [← hδ, map_zero]
        exact hf
      have hex : (ShortComplex.mk (K.iCycles (j + 1)) (K.d (j + 1) (j + 1 + 1))
          (K.iCycles_d (j + 1) (j + 1 + 1))).Exact :=
        ShortComplex.exact_of_f_is_kernel _ (K.cyclesIsKernel (j + 1) (j + 1 + 1) (by simp))
      obtain ⟨c, rfl⟩ := (ShortComplex.moduleCat_exact_iff _).1 hex z hz
      exact ⟨c, rfl⟩
  exact ⟨((K.homologyπ (j + 1)).hom.quotKerEquivOfSurjective
      ((ModuleCat.epi_iff_surjective _).1 inferInstance)).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker).trans
      (ψ.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ hrange)))⟩

end AdditionalLemmas
