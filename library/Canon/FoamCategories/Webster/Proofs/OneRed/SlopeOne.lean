/-
Resolutions of slope one for the blocks with one red strand.
-/
import Canon.FoamCategories.Webster.Proofs.OneRed.CornerResolutions
import Canon.FoamCategories.Webster.Proofs.OneRed.CornerTriangle
import Canon.FoamCategories.Webster.Proofs.OneRed.LayerFiniteType
import Canon.FoamCategories.Webster.Proofs.OneRed.LeftDimension
import Canon.FoamCategories.Webster.Proofs.OneRed.QuotientTransfer
import Canon.FoamCategories.Webster.Proofs.OneRed.RedFirstResolution
import Canon.Lemmas.FloerLinks.Webster.BelowBounded

/-!
# Resolutions of slope one for one red strand

In finite type every block with one red strand has resolutions in `C↑`. By induction on the
number of black strands: the smaller blocks give resolutions over the layers, these over the
corner, and the corner over the quotient.

## Main results

* `FloerLinks.Webster.OneRed.hasUpperResolutions_oneRed`
-/

noncomputable section

universe u v

open CategoryTheory Limits

namespace FloerLinks.Webster.OneRed

section Dimension

open Canon Canon.Stendhal

variable {I : Type u} {D : Canon.CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  (lam : Fin 1 → I → ℕ) (ν : I →₀ ℕ)

/-- The quotient of one red strand has finite projective dimension over the diagrams. -/
theorem exists_hasProjectiveDimensionLT_ofStendhal :
    ∃ d, HasProjectiveDimensionLT ((ModuleCat.restrictScalars
      (TensorProductAlgebra.ofStendhal P lam ν : StendhalAlgebra P lam ν →+*
        TensorProductAlgebra P lam ν)).obj
      (ModuleCat.of (TensorProductAlgebra P lam ν) (TensorProductAlgebra P lam ν))) (d + 1) :=
  exists_hasProjectiveDimensionLT_of_redFirst fun z hz => by
    classical
    obtain ⟨t, ht⟩ := List.head?_eq_some_iff.1 hz
    have hsome : ∀ a ∈ t, a ≠ none := fun a ha h => by
      have h2 := z.2
      rw [ht, Multiset.replicate_one, ← Multiset.cons_coe, add_comm,
        Multiset.singleton_add] at h2
      obtain ⟨i, -, hi⟩ := Multiset.mem_map.1 ((Multiset.cons_inj_right none).1 h2 ▸
        Multiset.mem_coe.2 ha)
      simp [← hi] at h
    obtain ⟨l, rfl⟩ : t ∈ Set.range (List.map (some : I → Option I)) := by
      rw [Set.range_list_map]
      exact fun a ha => Option.ne_none_iff_exists.1 (hsome a ha)
    exact ⟨l.length, _, isResolved_violatedPart P lam l z ht⟩

end Dimension

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]
  {l : ℕ} (ls : Fin l → I → ℕ)

/-- Without black strands a block has resolutions of every slope. -/
theorem hasUpperResolutions_zero : HasUpperResolutions C Q D ls 0 := by
  have := (RingEquiv.ofBijective (algebraMap k (TensorProductAlgebra Q ls (0 : Multiset I)))
    (TensorProductAlgebra.algebraMap_zero_bijective Q ls)).isSemisimpleRing
  exact hasUpperResolutions_of_hasFiniteGlobalDimension
    (hasFiniteGlobalDimension_of_isSemisimpleRing _)

variable [Fintype I] [NeZero D] (hC : C.IsFiniteType)

include hC in
/-- **Resolutions of slope one for one red strand.** -/
theorem hasUpperResolutions_oneRed (lam : Fin 1 → I → ℕ) (ν : Multiset I) :
    HasUpperResolutions C Q D lam ν := by
  classical
  induction hn : Multiset.card ν using Nat.strong_induction_on generalizing ν with
  | _ n ih =>
    subst hn
    by_cases hν : ν = 0
    · subst hν
      exact hasUpperResolutions_zero lam
    let hQ := Fact.out (p := IsParameterPolynomials C Q)
    obtain ⟨μ, rfl⟩ : ∃ μ : I →₀ ℕ, Finsupp.toMultiset μ = ν :=
      ⟨Multiset.toFinsupp ν, Multiset.toFinsupp_toMultiset ν⟩
    refine hasUpperResolutions_of_hasCornerResolutions hQ lam μ hC (fun h => hν (by simp [h]))
      (hasCornerResolutions_of_hasLayerResolutions _ lam μ fun ν₀ ν₁ hsum hν₁ => ?_)
    refine hasLayerResolutions_of_isFiniteType (isFiniteType_scaledDatum hC)
      (isParameterPolynomials_scaledDatum hQ) (Int.natCast_nonneg D)
      (exists_hasProjectiveDimensionLT_ofStendhal _ lam ν₀)
      (hasQuotientResolutions_of_hasUpperResolutions hQ lam ν₀ (ih _ ?_ _ rfl))
    rw [← hsum, map_add, Multiset.card_add]
    exact Nat.lt_add_of_pos_right (Multiset.card_pos.2 fun h => hν₁
      (by simpa using congrArg Multiset.toFinsupp h))

end FloerLinks.Webster.OneRed

end
