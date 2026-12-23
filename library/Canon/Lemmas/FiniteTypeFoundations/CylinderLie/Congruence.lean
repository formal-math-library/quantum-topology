/-
`Y_k`-equivalence is preserved by composition, so it is a congruence on homology cylinders.
-/
import Canon.FiniteTypeFoundations.CylinderLie.Stacking
import Canon.FiniteTypeFoundations.CylinderLie.YEquivalence
import Canon.Lemmas.FiniteTypeFoundations.Topology.CompositePiece

/-!
# `Y_k`-equivalence is a congruence

A surgery along a clasper in a factor is a surgery along a clasper in the composite, so composing
with a fixed class, on either side, carries `Y_k`-equivalent classes to `Y_k`-equivalent ones.

## Main results

* `FiniteTypeFoundations.YkEquivalent.comp`.
* `FiniteTypeFoundations.CylinderLie.yEquivalent_mul`.
-/

noncomputable section

namespace FiniteTypeFoundations

variable {g h f k : ℕ}

/-- A composite with a fixed class below keeps `Y_k`-equivalence. -/
theorem YkEquivalent.comp_right {a a' : CobordismClass g h} (ha : YkEquivalent k a a')
    (b : CobordismClass h f) :
    YkEquivalent k (CobordismClass.comp a b) (CobordismClass.comp a' b) := by
  obtain ⟨N, rfl⟩ := Quot.exists_rep b
  induction ha with
  | rel a a' hr =>
    obtain ⟨M, M', rfl, rfl, hY⟩ := hr
    obtain ⟨P, hP⟩ := Cobordism.exists_isComposite M N
    obtain ⟨P', hP'⟩ := Cobordism.exists_isComposite M' N
    exact .rel _ _ ⟨P, P', (CobordismClass.comp_mk hP).symm, (CobordismClass.comp_mk hP').symm,
      hY.composite_upper hP hP'⟩
  | refl a => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- A composite with a fixed class above keeps `Y_k`-equivalence. -/
theorem YkEquivalent.comp_left (a : CobordismClass g h) {b b' : CobordismClass h f}
    (hb : YkEquivalent k b b') :
    YkEquivalent k (CobordismClass.comp a b) (CobordismClass.comp a b') := by
  obtain ⟨M, rfl⟩ := Quot.exists_rep a
  induction hb with
  | rel b b' hr =>
    obtain ⟨N, N', rfl, rfl, hY⟩ := hr
    obtain ⟨P, hP⟩ := Cobordism.exists_isComposite M N
    obtain ⟨P', hP'⟩ := Cobordism.exists_isComposite M N'
    exact .rel _ _ ⟨P, P', (CobordismClass.comp_mk hP).symm, (CobordismClass.comp_mk hP').symm,
      hY.composite_lower hP hP'⟩
  | refl b => exact .refl _
  | symm a b _ ih => exact .symm _ _ ih
  | trans a b c _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- **Composites of `Y_k`-equivalent classes are `Y_k`-equivalent.** -/
theorem YkEquivalent.comp {a a' : CobordismClass g h} {b b' : CobordismClass h f}
    (ha : YkEquivalent k a a') (hb : YkEquivalent k b b') :
    YkEquivalent k (CobordismClass.comp a b) (CobordismClass.comp a' b') :=
  Relation.EqvGen.trans _ _ _ (ha.comp_right b) (YkEquivalent.comp_left a' hb)

namespace CylinderLie

/-- **`Y_k`-equivalence is a congruence** of the monoid of homology cylinders. -/
theorem yEquivalent_mul (k : ℕ+) {x x' y y' : Cylinder g} (hx : YEquivalent k x x')
    (hy : YEquivalent k y y') : YEquivalent k (x * y) (x' * y') :=
  YkEquivalent.comp hy hx

end CylinderLie

end FiniteTypeFoundations

end
