/-
Singular cohomology classes and cocycles of the constant sheaf.
-/
import Canon.Lemmas.DeligneWeight.Godement.Comparison
import Canon.FurtherNotions.DeligneWeight.SheafClass

/-!
# Singular classes of cocycles of the constant sheaf

On a locally contractible space each singular cocycle is cohomologous, in the complex `RΓ(M, S)`, to
a cocycle of Godement's resolution of `ℚ`.

## Main results

* `ComparisonTheorems.DeligneWeight.exists_ofSingular_eq`.
* `ComparisonTheorems.DeligneWeight.mem_singularClasses_iff`.
-/

open AlgebraicTopology CategoryTheory FarTopology.CochainSheaf Opposite TopologicalSpace

noncomputable section

namespace ComparisonTheorems.DeligneWeight

variable {M : Type} [TopologicalSpace M] {i : ℕ}

/-- The map from the singular cochains to `RΓ(M, S)` commutes with the coboundaries. -/
theorem coboundary_ofSingular (a : singularCochain M ℚ i) :
    DerivedSections.coboundary (cochainPresheafD ℚ (TopCat.of M)) (ofSingular i a) =
      ofSingular (i + 1) (singularCoboundary ℚ M ℚ i a) := by
  rw [← sectionsD_top]
  let b := singularCochainMap ℚ ℚ i (⟨Subtype.val, continuous_subtype_val⟩ : C((⊤ : Opens M), M)) a
  have hb : rowD (cochainPresheaf ℚ (TopCat.of M)) ⊤ 0 i (cochainGerms ⊤ b) = 0 := by
    refine (congrArg ((-1 : ℚ) ^ i • ·) ?_).trans (smul_zero _)
    exact congrArg (fun φ => φ.app (op ⊤) b)
      (godementCoboundary_comp (cochainPresheaf ℚ (TopCat.of M) i) 0)
  refine (totalD_single hb).trans (congrArg (Pi.single 0) (congrArg (Pi.single (i + 1)) ?_))
  exact (cochainGerms_singularCoboundary (X := TopCat.of M) b).symm.trans
    (congrArg (cochainGerms ⊤) (singularCochainMap_singularCoboundary ℚ ℚ i _ a).symm)

/-- **Singular cocycles are cohomologous to cocycles of the constant sheaf.** -/
theorem exists_ofSingular_eq (hM : LocallyContractibleSpace M) {a : singularCochain M ℚ i}
    (ha : singularCoboundary ℚ M ℚ i a = 0) :
    ∃ s v, (godementCoboundary (constantPresheaf (TopCat.of M)) (i + 1)).app (op ⊤) s = 0 ∧
      ofSingular i a =
        ofConstant i s + DerivedSections.coboundary (cochainPresheafD ℚ (TopCat.of M)) v := by
  have h₁ : ∀ b q, b + q ≠ i → ofSingular i a b q = 0 := fun b q hbq =>
    single_single_of_add_ne (by rwa [zero_add]) _
  have h₂ : sectionsD (cochainPresheafD ℚ (TopCat.of M)) ⊤ (ofSingular i a) = 0 := by
    rw [sectionsD_top, coboundary_ofSingular, ha, map_zero]
  obtain ⟨s, v, hs, -, he⟩ := exists_eq_constantGerms_add_sectionsD hM h₁ h₂
  exact ⟨s, v, hs, he.trans (congrArg _ (sectionsD_top _ v))⟩

/-- The class of a singular cocycle belongs to the cocycles in `N` exactly when the cocycle itself
is cohomologous to one of them. -/
theorem mem_singularClasses_iff
    {N : Submodule ℚ ((godement (constantPresheaf (TopCat.of M)) (i + 1)).obj (op ⊤))}
    (a : singularCocyclesB ℚ M ℚ i) : Submodule.Quotient.mk a ∈ singularClasses N ↔
      ∃ s ∈ N, (godementCoboundary (constantPresheaf (TopCat.of M)) (i + 1)).app (op ⊤) s = 0 ∧
        ∃ v, ofSingular i a =
          ofConstant i s + DerivedSections.coboundary (cochainPresheafD ℚ (TopCat.of M)) v := by
  constructor
  · rintro ⟨a', ha', he⟩
    obtain ⟨_, ⟨s, ⟨hs, hs'⟩, rfl⟩, _, ⟨v, rfl⟩, hv⟩ := Submodule.mem_sup.1 ha'
    replace hv : _ = ofSingular i a'.1 := hv
    have h := singularCohomologyB.mk_eq_mk_iff.1 he.symm
    refine ⟨s, hs, hs', ?_⟩
    cases i with
    | zero => exact ⟨v, by rw [sub_eq_zero.1 (mem_singularCoboundaries_zero_iff.1 h), hv]⟩
    | succ i =>
      obtain ⟨c, hc⟩ := mem_singularCoboundaries_succ_iff.1 h
      exact ⟨v + ofSingular i c, by
        rw [map_add, coboundary_ofSingular, hc, map_sub, ← add_assoc, hv, add_sub_cancel]⟩
  · rintro ⟨s, hs, hs', v, hv⟩
    exact ⟨a, Submodule.mem_sup.2 ⟨_, ⟨s, ⟨hs, hs'⟩, rfl⟩, _, ⟨v, rfl⟩, hv.symm⟩, rfl⟩

end ComparisonTheorems.DeligneWeight
