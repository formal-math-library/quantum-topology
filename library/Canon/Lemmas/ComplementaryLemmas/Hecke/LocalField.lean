import Canon.Lemmas.ComplementaryLemmas.Hecke.Level
import Canon.NumberTheory.ClassFieldTheory.IdeleArtinMap

/-!
# The completions of a number field are local fields

The completion of a number field at a finite place is locally compact, and its topology is the one
of its valuation.  So it is a nonarchimedean local field.
-/

open IsDedekindDomain NumberField ValuativeRel

namespace ComplementaryLemmas

attribute [local instance] HeightOneSpectrum.adicCompletionValuativeRel

/-- The completion of a number field at a finite place is a nonarchimedean local field. -/
theorem isNonarchimedeanLocalField_adicCompletion {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) : IsNonarchimedeanLocalField (v.adicCompletion F) := by
  have hc : (Valued.v : Valuation (v.adicCompletion F) _).Compatible :=
    Valuation.Compatible.ofValuation _
  have h1 : IsValuativeTopology (v.adicCompletion F) :=
    { mem_nhds_iff := fun {s x} => by
        simp only [Set.image_add_left, Valued.mem_nhds]
        let e := ValueGroupWithZero.orderMonoidIso
          (Valued.v : Valuation (v.adicCompletion F) _)
        refine e.unitsCongr.symm.exists_congr fun a => ?_
        simp [-OrderMonoidIso.val_unitsCongr_symm_apply, OrderMonoidIso.unitsCongr_symm_apply,
          e.lt_symm_apply, e, ← Valuation.restrict_def, sub_eq_neg_add] }
  have h2 : ValuativeRel.IsNontrivial (v.adicCompletion F) := by
    rw [isNontrivial_iff_isNontrivial (Valued.v : Valuation (v.adicCompletion F) _)]
    obtain ⟨π, hπ⟩ := v.valuation_exists_uniformizer F
    refine ⟨⟨(π : v.adicCompletion F), ?_, ?_⟩⟩ <;>
      rw [v.valuedAdicCompletion_eq_valuation', hπ] <;> decide
  have h3 : LocallyCompactSpace (v.adicCompletion F) :=
    (Level.isCompact_adicCompletionIntegers v).locallyCompactSpace_of_mem_nhds_of_addGroup
      ((Valued.isOpen_valuationSubring (v.adicCompletion F)).mem_nhds (zero_mem _))
  exact { toIsValuativeTopology := h1, toLocallyCompactSpace := h3, toIsNontrivial := h2 }

end ComplementaryLemmas
