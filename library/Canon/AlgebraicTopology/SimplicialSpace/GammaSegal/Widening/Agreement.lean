import Canon.AlgebraicTopology.SimplicialSpace.GammaSegal

namespace GammaSegalAgreement

open CategoryTheory CategoryTheory.FinPointed

/-- A morphism `f` of finite pointed sets is active exactly when the preimage of the basepoint
under the underlying pointed map is the basepoint alone, `f⁻¹{∗} = {∗}` (the source's
Definition 3.5.1, read on the pointed map `f`). -/
theorem isActive_iff_preimage_none {a b : FinPointed} (f : a ⟶ b) :
    IsActive f ↔ f.hom.toFun ⁻¹' {none} = {none} := by
  constructor
  · intro h
    ext i
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨h i, fun hi => hi ▸ f.hom.map_point⟩
  · intro h i hi
    have hmem : i ∈ f.hom.toFun ⁻¹' {none} := hi
    rw [h] at hmem
    exact hmem

/-- A morphism `f` of finite pointed sets fails to be active exactly when some point other than
the basepoint is sent to the basepoint. -/
theorem not_isActive_iff {a b : FinPointed} (f : a ⟶ b) :
    ¬ IsActive f ↔ ∃ k, k ≠ none ∧ f.hom.toFun k = none := by
  constructor
  · intro h
    by_contra hne
    exact h fun i hi => by_contra fun h' => hne ⟨i, h', hi⟩
  · rintro ⟨k, hk, hfk⟩ h
    exact hk (h k hfk)

end GammaSegalAgreement
