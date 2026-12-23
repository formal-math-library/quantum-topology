import Canon.Geometry.Manifold.Jet.Transversality

noncomputable section

namespace CorankLocusAgreement

variable (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

/-- The maximal possible rank of a linear map `V → W`: the supremum of the ranks of all of them.
This follows the source's definition of the maximal rank `R`, taken literally.
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), §1.2.1, unnumbered (p. 11). -/
def printedMaxRank : ℕ :=
  sSup (Set.range fun φ : V →ₗ[K] W => Module.finrank K (LinearMap.range φ))

/-- The printed corank-`r` locus: the linear maps `V → W` of rank `R - r`, with `R` the maximal
possible rank and the subtraction taken in the integers. This follows the source's definition
of the corank-`r` locus, taken literally.
See more: Schommer-Pries, *The classification of two-dimensional extended topological field
theories* (thesis), §1.2.1, unnumbered (p. 11). -/
def printedCorankLocus (r : ℕ) : Set (V →ₗ[K] W) :=
  {φ | (Module.finrank K (LinearMap.range φ) : ℤ) = (printedMaxRank K V W : ℤ) - r}

variable [FiniteDimensional K V] [FiniteDimensional K W]

/-- Every linear map between finite-dimensional spaces has rank at most
`min(dim V, dim W)`. -/
theorem finrank_range_le_min (φ : V →ₗ[K] W) :
    Module.finrank K (LinearMap.range φ) ≤
      min (Module.finrank K V) (Module.finrank K W) :=
  le_min (LinearMap.finrank_range_le φ) (Submodule.finrank_le _)

/-- Some linear map between finite-dimensional spaces has rank exactly `min(dim V, dim W)`: it
sends the first basis vectors of `V` to the first basis vectors of `W`, and the rest to zero. -/
theorem exists_finrank_range_eq_min :
    ∃ φ : V →ₗ[K] W, Module.finrank K (LinearMap.range φ) =
      min (Module.finrank K V) (Module.finrank K W) := by
  rcases le_total (Module.finrank K V) (Module.finrank K W) with h | h
  · refine ⟨(Module.finBasis K W).repr.symm.toLinearMap ∘ₗ
      Finsupp.lmapDomain K K (Fin.castLE h) ∘ₗ (Module.finBasis K V).repr.toLinearMap, ?_⟩
    rw [min_eq_left h]
    apply LinearMap.finrank_range_of_inj
    exact (Module.finBasis K W).repr.symm.injective.comp
      ((Finsupp.mapDomain_injective (Fin.castLE_injective h)).comp
        (Module.finBasis K V).repr.injective)
  · refine ⟨(Module.finBasis K W).equivFun.symm.toLinearMap ∘ₗ
      LinearMap.funLeft K K (Fin.castLE h) ∘ₗ (Module.finBasis K V).equivFun.toLinearMap, ?_⟩
    have hs : Function.Surjective ((Module.finBasis K W).equivFun.symm.toLinearMap ∘ₗ
        LinearMap.funLeft K K (Fin.castLE h) ∘ₗ (Module.finBasis K V).equivFun.toLinearMap) :=
      (Module.finBasis K W).equivFun.symm.surjective.comp
        ((LinearMap.funLeft_surjective_of_injective K K _ (Fin.castLE_injective h)).comp
          (Module.finBasis K V).equivFun.surjective)
    rw [min_eq_right h, LinearMap.range_eq_top.2 hs, finrank_top]

/-- Between finite-dimensional spaces, every linear map has rank at most `min(dim V, dim W)` and
some linear map attains it. -/
theorem finrank_range_le_min_and_exists_eq :
    (∀ φ : V →ₗ[K] W, Module.finrank K (LinearMap.range φ) ≤
      min (Module.finrank K V) (Module.finrank K W)) ∧
    ∃ φ : V →ₗ[K] W, Module.finrank K (LinearMap.range φ) =
      min (Module.finrank K V) (Module.finrank K W) :=
  ⟨finrank_range_le_min K V W, exists_finrank_range_eq_min K V W⟩

/-- `min(dim V, dim W)` is the greatest rank of a linear map between finite-dimensional
spaces. -/
theorem isGreatest_finrank_range :
    IsGreatest (Set.range fun φ : V →ₗ[K] W => Module.finrank K (LinearMap.range φ))
      (min (Module.finrank K V) (Module.finrank K W)) := by
  obtain ⟨φ, hφ⟩ := exists_finrank_range_eq_min K V W
  exact ⟨⟨φ, hφ⟩, by rintro _ ⟨ψ, rfl⟩; exact finrank_range_le_min K V W ψ⟩

/-- The maximal possible rank of a linear map between finite-dimensional spaces is
`min(dim V, dim W)`. -/
theorem printedMaxRank_eq_min :
    printedMaxRank K V W = min (Module.finrank K V) (Module.finrank K W) :=
  (isGreatest_finrank_range K V W).csSup_eq

/-- A linear map between finite-dimensional spaces lies in the corank-`r` locus exactly when it
lies in the printed one. -/
theorem mem_corankLocus_iff (r : ℕ) (φ : V →ₗ[K] W) :
    φ ∈ LinearMap.corankLocus K V W r ↔ φ ∈ printedCorankLocus K V W r := by
  simp only [LinearMap.corankLocus, printedCorankLocus, Set.mem_ofPred_eq,
    printedMaxRank_eq_min]
  omega

/-- The corank-`r` locus is the printed corank-`r` locus. -/
theorem corankLocus_eq_printed (r : ℕ) :
    LinearMap.corankLocus K V W r = printedCorankLocus K V W r :=
  Set.ext (mem_corankLocus_iff K V W r)

end CorankLocusAgreement

end
