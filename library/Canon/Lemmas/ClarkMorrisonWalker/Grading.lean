/-
The disoriented cobordism category is graded.
-/
import Canon.Lemmas.ClarkMorrisonWalker.DegreePart

/-!
# The disoriented cobordism category is graded

Modulo the local relations, the morphisms between two smoothings are the direct sum of those of the
single degrees, identities have degree zero and degrees add under composition.

## Main results

* `ClarkMorrisonWalker.DisCob.isInternal_ofDegree`
* `ClarkMorrisonWalker.DisCob.id_mem_ofDegree_zero`
-/

namespace ClarkMorrisonWalker.DisCob

open CategoryTheory

variable {R : Type} [CommRing R] {ω : Rˣ}

/-- Identities have degree zero. -/
theorem id_mem_ofDegree_zero (S : DisorientedSmoothing) :
    𝟙 (of S : DisCob R ω) ∈ ofDegree R ω 0 S S :=
  Submodule.subset_span ⟨DisorientedCobordism.mk (DisorientedSurface.product S),
    DisorientedSurface.degree_product S, ofSurface_product.symm⟩

/-- **The grading of the disoriented cobordism category.**  Every morphism is in exactly one way a
sum of morphisms of single degrees. -/
theorem isInternal_ofDegree (S T : DisorientedSmoothing) :
    DirectSum.IsInternal fun n => ofDegree R ω n S T := by
  refine (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
    ⟨fun n => disjoint_iff_inf_le.2 ?_, iSup_ofDegree_eq_top S T⟩
  rintro x ⟨hx, hx'⟩
  have h : ⨆ m, ⨆ (_ : m ≠ n), ofDegree R ω m S T ≤ LinearMap.ker (degreePart R ω S T n) :=
    iSup₂_le fun m hm y hy => (degreePart_of_mem hy).trans (if_neg hm)
  exact ((if_pos rfl).symm.trans (degreePart_of_mem hx).symm).trans (h hx')

end ClarkMorrisonWalker.DisCob
