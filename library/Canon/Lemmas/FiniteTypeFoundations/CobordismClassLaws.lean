/-
The laws of a category for classes of cobordisms.
-/
import Canon.FiniteTypeFoundations.Cobordism.Composition
import Canon.Lemmas.FiniteTypeFoundations.Topology.CompositeAssoc
import Canon.Lemmas.FiniteTypeFoundations.Topology.CompositeUnits

/-!
# Classes of cobordisms form a category

Stacking of classes is associative and the classes of products are two-sided units.

## Main results

* `FiniteTypeFoundations.CobordismClass.comp_assoc`, `identity_comp`, `comp_identity`.
-/

namespace FiniteTypeFoundations.CobordismClass

variable {g h l f : ℕ}

/-- Composition of classes is associative. -/
theorem comp_assoc (a : CobordismClass g h) (b : CobordismClass h l) (c : CobordismClass l f) :
    comp (comp a b) c = comp a (comp b c) := by
  induction a using Quot.ind with | mk M => ?_
  induction b using Quot.ind with | mk N => ?_
  induction c using Quot.ind with | mk K => ?_
  obtain ⟨P₁, hP₁⟩ := Cobordism.exists_isComposite M N
  obtain ⟨P, hP⟩ := Cobordism.exists_isComposite P₁ K
  obtain ⟨Q₁, hQ₁⟩ := Cobordism.exists_isComposite N K
  obtain ⟨Q, hQ⟩ := Cobordism.exists_isComposite M Q₁
  show CobordismClass.comp (CobordismClass.comp (CobordismClass.mk M) (CobordismClass.mk N))
    (CobordismClass.mk K) = CobordismClass.comp (CobordismClass.mk M)
      (CobordismClass.comp (CobordismClass.mk N) (CobordismClass.mk K))
  rw [CobordismClass.comp_mk hP₁, CobordismClass.comp_mk hP, CobordismClass.comp_mk hQ₁,
    CobordismClass.comp_mk hQ]
  exact Quot.sound (hP₁.assoc hP hQ₁ hQ)

/-- The class of the product is a left unit. -/
theorem identity_comp (a : CobordismClass g f) : comp (mk (Cobordism.identity g)) a = a := by
  induction a using Quot.ind with | mk M => ?_
  obtain ⟨P, hP⟩ := Cobordism.exists_isComposite (Cobordism.identity g) M
  show comp (mk (Cobordism.identity g)) (mk M) = mk M
  rw [comp_mk hP]
  exact Quot.sound hP.equivalent_of_identity_left

/-- The class of the product is a right unit. -/
theorem comp_identity (a : CobordismClass g f) : comp a (mk (Cobordism.identity f)) = a := by
  induction a using Quot.ind with | mk M => ?_
  obtain ⟨P, hP⟩ := Cobordism.exists_isComposite M (Cobordism.identity f)
  show comp (mk M) (mk (Cobordism.identity f)) = mk M
  rw [comp_mk hP]
  exact Quot.sound hP.equivalent_of_identity_right

end FiniteTypeFoundations.CobordismClass
