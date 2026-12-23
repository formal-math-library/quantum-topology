import Canon.Lemmas.SingularHomology.CoefficientChange

/-!
# Relative singular homology computed from formal sums of simplices

`AlgebraicTopology.relativeHomology` is defined through Mathlib's singular chain complex and a
cokernel of complexes. This file writes the same groups out by hand. A chain is a finite formal
combination of continuous maps from the standard simplex, its boundary is the alternating sum of
the faces, a relative chain is a chain modulo those whose simplices lie in the subspace, and
relative homology is the module of relative cycles modulo relative boundaries.

## Main results

* `Checks.RelativeHomology.boundary_boundary`: the boundary of a relative boundary is zero.
* `Checks.RelativeHomology.exists_linearEquiv`: `relativeHomology R A B h n` is the quotient of
  the relative `n`-cycles by the relative `n`-boundaries, and the isomorphism takes the class of
  a relative cycle to its class.
-/

open CategoryTheory AlgebraicTopology

universe u v

namespace Checks.RelativeHomology

variable (R : Type v) [CommRing R] {X : Type u} [TopologicalSpace X]

/-- The free `R`-module on the continuous maps from the standard `n`-simplex to `A`. -/
abbrev FormalChain (A : Set X) (n : ℕ) : Type (max u v) :=
  C(stdSimplex ℝ (Fin (n + 1)), A) →₀ R

/-- The alternating sum of the faces of a simplex, extended linearly to formal chains. -/
noncomputable def formalBoundary (A : Set X) (n : ℕ) :
    FormalChain R A (n + 1) →ₗ[R] FormalChain R A n :=
  Finsupp.linearCombination R fun s =>
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (s.comp (stdFace i)) 1

/-- The formal chains of `A` all of whose simplices have their image in `B`. -/
def chainsIn (A B : Set X) (n : ℕ) : Submodule R (FormalChain R A n) :=
  Finsupp.supported R R {s | ∀ x, (s x : X) ∈ B}

/-- The boundary of a chain with all simplices in `B` has all its simplices in `B`. -/
theorem chainsIn_le_comap (A B : Set X) (n : ℕ) :
    chainsIn R A B (n + 1) ≤ (chainsIn R A B n).comap (formalBoundary R A n) := by
  rw [chainsIn, Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨s, hs, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap, formalBoundary,
    Finsupp.linearCombination_single, one_smul]
  refine Submodule.sum_mem _ fun i _ => zsmul_mem ?_ _
  exact Finsupp.single_mem_supported R 1 fun x => hs (stdFace i x)

/-- The boundary of relative chains: the boundary of formal chains, on the quotients by the
chains of `B`. -/
noncomputable def relativeBoundary (A B : Set X) (n : ℕ) :
    (FormalChain R A (n + 1) ⧸ chainsIn R A B (n + 1)) →ₗ[R]
      FormalChain R A n ⧸ chainsIn R A B n :=
  Submodule.mapQ _ _ (formalBoundary R A n) (chainsIn_le_comap R A B n)

/-- The relative cycles: all relative chains in degree `0`, and the kernel of the boundary in
positive degrees. -/
noncomputable def relativeCycles (A B : Set X) :
    ∀ n, Submodule R (FormalChain R A n ⧸ chainsIn R A B n)
  | 0 => ⊤
  | n + 1 => LinearMap.ker (relativeBoundary R A B n)

/-- The singular chains of `A` are the formal chains of `A`. -/
noncomputable def chainEquiv (A : Set X) (n : ℕ) :
    (singularChainComplexB R A).X n ≃ₗ[R] FormalChain R A n :=
  (singularChainLinearEquivFinsupp R A n).trans
    (Finsupp.domLCongr (TopCat.toSSetObjEquiv (TopCat.of A) (.op (.mk n))))

/-- A singular simplex is the formal sum with this simplex alone. -/
theorem chainEquiv_ofSimplex (A : Set X) (n : ℕ) (s : C(stdSimplex ℝ (Fin (n + 1)), A)) :
    chainEquiv R A n (singularChainComplexB.ofSimplex R n s) = Finsupp.single s 1 := by
  rw [chainEquiv, LinearEquiv.trans_apply,
    singularChainComplexB.ofSimplex_eq_singularSimplexChain,
    singularChainLinearEquivFinsupp_singularSimplexChain, Finsupp.domLCongr_single,
    Equiv.apply_symm_apply]

/-- The differential of singular chains is the boundary of formal chains. -/
theorem chainEquiv_d (A : Set X) (n : ℕ) (c : (singularChainComplexB R A).X (n + 1)) :
    chainEquiv R A n (((singularChainComplexB R A).d (n + 1) n).hom c) =
      formalBoundary R A n (chainEquiv R A (n + 1) c) := by
  suffices h : (chainEquiv R A n).toLinearMap ∘ₗ ((singularChainComplexB R A).d (n + 1) n).hom =
      formalBoundary R A n ∘ₗ (chainEquiv R A (n + 1)).toLinearMap from
    congrArg (fun f => f c) h
  refine singularChainComplexB.linearMap_ext R fun s => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [singularChainComplexB.d_ofSimplex, chainEquiv_ofSimplex, map_sum, formalBoundary,
    Finsupp.linearCombination_single, one_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, chainEquiv_ofSimplex]

variable {A B : Set X} (h : B ⊆ A) (n : ℕ)

/-- Under the identification with formal chains, the singular chains of `A` that vanish in the
relative complex are the formal chains with all simplices in `B`. -/
theorem map_ker_toRelativeChainComplex :
    (LinearMap.ker ((toRelativeChainComplex R A B h).f n).hom).map
      (chainEquiv R A n : (singularChainComplexB R A).X n →ₗ[R] FormalChain R A n) =
        chainsIn R A B n := by
  rw [← range_inclusionChainMap_f]
  apply le_antisymm
  · rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
    suffices hb : (chainsIn R A B n).mkQ ∘ₗ (chainEquiv R A n).toLinearMap ∘ₗ
        ((inclusionChainMap R A B h).f n).hom = 0 from
      (Submodule.Quotient.mk_eq_zero _).1 (congrArg (fun f => f b) hb)
    refine singularChainComplexB.linearMap_ext R fun s => ?_
    refine (Submodule.Quotient.mk_eq_zero _).2 ?_
    rw [LinearMap.comp_apply, inclusionChainMap, singularChainComplexB.map_ofSimplex,
      LinearEquiv.coe_coe, chainEquiv_ofSimplex]
    exact Finsupp.single_mem_supported R 1 fun x => (s x).2
  · rw [chainsIn, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨_, ⟨singularChainComplexB.ofSimplex R n
      ⟨fun x => ⟨(s x : X), hs x⟩, (continuous_subtype_val.comp s.continuous).subtype_mk hs⟩,
      singularChainComplexB.map_ofSimplex R _ _⟩, ?_⟩
    exact chainEquiv_ofSimplex R A n _

/-- Every relative chain is the class of a chain. -/
theorem toRelativeChainComplex_surjective :
    Function.Surjective ((toRelativeChainComplex R A B h).f n).hom :=
  (ModuleCat.epi_iff_surjective _).1 inferInstance

/-- The terms of the relative singular chain complex are the relative formal chains. -/
noncomputable def relativeChainEquiv :
    (relativeChainComplex R A B h).X n ≃ₗ[R] FormalChain R A n ⧸ chainsIn R A B n :=
  (LinearMap.quotKerEquivOfSurjective _ (toRelativeChainComplex_surjective R h n)).symm.trans
    (Submodule.Quotient.equiv _ _ (chainEquiv R A n) (map_ker_toRelativeChainComplex R h n))

/-- The class of a chain is the class of its formal sum. -/
theorem relativeChainEquiv_apply (c : (singularChainComplexB R A).X n) :
    relativeChainEquiv R h n (((toRelativeChainComplex R A B h).f n).hom c) =
      (chainsIn R A B n).mkQ (chainEquiv R A n c) := by
  rw [relativeChainEquiv, LinearEquiv.trans_apply]
  have : (LinearMap.quotKerEquivOfSurjective _ (toRelativeChainComplex_surjective R h n)).symm
      (((toRelativeChainComplex R A B h).f n).hom c) = Submodule.Quotient.mk c := by
    rw [LinearEquiv.symm_apply_eq]
    rfl
  rw [this]
  rfl

/-- The identification with classes of formal sums respects the boundaries. -/
theorem relativeChainEquiv_d (c : (relativeChainComplex R A B h).X (n + 1)) :
    relativeChainEquiv R h n (((relativeChainComplex R A B h).d (n + 1) n).hom c) =
      relativeBoundary R A B n (relativeChainEquiv R h (n + 1) c) := by
  obtain ⟨c, rfl⟩ := toRelativeChainComplex_surjective R h (n + 1) c
  have hc := congrArg (fun f => f.hom c) ((toRelativeChainComplex R A B h).comm (n + 1) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
  rw [hc, relativeChainEquiv_apply, relativeChainEquiv_apply, chainEquiv_d]
  rfl

include h in
/-- The boundary of a relative boundary is zero. -/
theorem boundary_boundary :
    relativeBoundary R A B n ∘ₗ relativeBoundary R A B (n + 1) = 0 := by
  refine LinearMap.ext fun c => ?_
  obtain ⟨c, rfl⟩ := (relativeChainEquiv R h (n + 2)).surjective c
  have hc := congrArg (fun f => f.hom c)
    ((relativeChainComplex R A B h).d_comp_d (n + 2) (n + 1) n)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hc
  rw [LinearMap.comp_apply, ← relativeChainEquiv_d, ← relativeChainEquiv_d, hc]
  exact map_zero _

/-- The cycles of the relative singular chain complex are the relative cycles. -/
theorem isCycle_iff (c : (relativeChainComplex R A B h).X n) :
    IsCycle R _ n c ↔ relativeChainEquiv R h n c ∈ relativeCycles R A B n := by
  cases n with
  | zero => exact iff_of_true (isCycle_zero R _) Submodule.mem_top
  | succ n =>
    rw [isCycle_succ_iff, relativeCycles, LinearMap.mem_ker, ← relativeChainEquiv_d,
      LinearEquiv.map_eq_zero_iff]

/-- The relative singular homology of a pair is the module of relative cycles modulo relative
boundaries, and the isomorphism takes the class of a relative cycle to its class. -/
theorem exists_linearEquiv :
    ∃ e : (relativeCycles R A B n ⧸
        (LinearMap.range (relativeBoundary R A B n)).submoduleOf (relativeCycles R A B n)) ≃ₗ[R]
          relativeHomology R A B h n,
      ∀ (c : (relativeChainComplex R A B h).X n)
        (hc : relativeChainEquiv R h n c ∈ relativeCycles R A B n),
        e (Submodule.Quotient.mk ⟨relativeChainEquiv R h n c, hc⟩) = cycleClass R _ n c := by
  let F : relativeCycles R A B n →ₗ[R] relativeHomology R A B h n :=
    cycleClassHom R (relativeChainComplex R A B h) n ∘ₗ
      ((relativeChainEquiv R h n).symm.toLinearMap ∘ₗ (relativeCycles R A B n).subtype).codRestrict
        _ fun z => (isCycle_iff R h n _).2 (by simp)
  have hF : ∀ (c : (relativeChainComplex R A B h).X n)
      (hc : relativeChainEquiv R h n c ∈ relativeCycles R A B n),
      F ⟨relativeChainEquiv R h n c, hc⟩ = cycleClass R _ n c := by
    intro c hc
    rw [cycleClass_eq_cycleClassHom R n c ((isCycle_iff R h n c).2 hc)]
    refine congrArg (cycleClassHom R (relativeChainComplex R A B h) n) (Subtype.ext ?_)
    exact (relativeChainEquiv R h n).symm_apply_apply c
  have hsurj : Function.Surjective F := by
    intro z
    obtain ⟨c, hc, rfl⟩ := exists_cycleClass R n z
    exact ⟨⟨_, (isCycle_iff R h n c).1 hc⟩, hF c _⟩
  have hker : (LinearMap.range (relativeBoundary R A B n)).submoduleOf (relativeCycles R A B n) =
      LinearMap.ker F := by
    ext ⟨z, hz⟩
    obtain ⟨c, rfl⟩ := (relativeChainEquiv R h n).surjective z
    rw [LinearMap.mem_ker, hF c hz, Submodule.submoduleOf, Submodule.mem_comap]
    constructor
    · rintro ⟨b, hb⟩
      obtain ⟨b, rfl⟩ := (relativeChainEquiv R h (n + 1)).surjective b
      rw [← relativeChainEquiv_d] at hb
      rw [← (relativeChainEquiv R h n).injective hb]
      exact cycleClass_d R n b
    · intro hc
      obtain ⟨b, rfl⟩ := exists_d_eq_of_cycleClass_eq_zero R n c ((isCycle_iff R h n c).2 hz) hc
      exact ⟨relativeChainEquiv R h (n + 1) b, (relativeChainEquiv_d R h n b).symm⟩
  exact ⟨(Submodule.quotEquivOfEq _ _ hker).trans (F.quotKerEquivOfSurjective hsurj), hF⟩

end Checks.RelativeHomology
