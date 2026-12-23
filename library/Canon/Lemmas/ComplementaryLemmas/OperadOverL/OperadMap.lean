import Canon.AlgebraicTopology.Operad.Endomorphism
import Canon.AlgebraicTopology.Spectrum.EInfinityRing.OperadOverL
import Mathlib.Topology.Compactness.CompactlyGeneratedSpace

/-!
# Operads with a map to the linear isometries operad

An operad over the linear isometries operad `ℒ` is an operad of spaces with a map of operads to `ℒ`.
The composition of an operad over `ℒ` is continuous for the compactly generated topology of the
product, where an operad of spaces asks this for the product topology. So an operad over `ℒ`
gives an operad of spaces if the composition is continuous, as it is if the products are compactly
generated.

## Main results

* `ComplementaryLemmas.OperadOverL.continuous_comp_compactlyGenerated`: the composition is continuous for
  the compactly generated topology of the product.
-/

universe u w

open CoordinateFree

namespace ComplementaryLemmas

variable {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- Renaming inputs twice is renaming them along the composite. -/
theorem relabel_trans (C : SigmaObjectOverL.{u, w} U) {l m n : ℕ} (e : Fin l ≃ Fin m)
    (f : Fin m ≃ Fin n) (c : C.ops l) :
    relabel C (e.trans f) c = relabel C f (relabel C e c) := by
  obtain rfl : l = m := Fin.equiv_iff_eq.1 ⟨e⟩
  obtain rfl : l = n := Fin.equiv_iff_eq.1 ⟨f⟩
  exact C.act_mul c e.symm f.symm

/-- Renaming inputs is continuous. -/
theorem continuous_relabel (C : SigmaObjectOverL.{u, w} U) {m n : ℕ} (e : Fin m ≃ Fin n) :
    Continuous (relabel C e) := by
  obtain rfl : m = n := Fin.equiv_iff_eq.1 ⟨e⟩
  exact C.continuous_act _

namespace OperadOverL

/-- The composition of an operad over `ℒ` is continuous for the compactly generated topology of the
product. -/
theorem continuous_comp_compactlyGenerated (C : OperadOverL.{u, w} U) {k : ℕ} (js : Fin k → ℕ) :
    @Continuous (C.ops k × ∀ i, C.ops (js i)) (C.ops (∑ i, js i))
      (TopologicalSpace.compactlyGenerated.{w} _) _ fun p => C.comp js p.1 p.2 :=
  continuous_from_compactlyGenerated _ fun P f =>
    C.continuous_comp js P (.comp .fst f) (.comp .snd f)

/-- The operad of spaces under an operad over `ℒ` with continuous composition. -/
def toOperad (C : OperadOverL.{u, w} U) (hC : ∀ {k : ℕ} (js : Fin k → ℕ),
    Continuous fun p : C.ops k × (∀ i, C.ops (js i)) => C.comp js p.1 p.2) :
    UnreducedOperad.{w} where
  ops := C.ops
  one := C.one
  relabel := relabel C.toSigmaObjectOverL
  comp := C.comp
  continuous_relabel := continuous_relabel _
  continuous_comp := hC
  relabel_refl := C.act_one
  relabel_trans := relabel_trans _
  one_comp := C.one_comp
  comp_one := C.comp_one
  comp_assoc := C.comp_assoc
  comp_relabel_left := C.comp_relabel_left
  comp_relabel_right := C.comp_relabel_right

variable {P : UnreducedOperad.{w}}
  {ξ : ∀ n, C(P.ops n, LinearIsometrySpace (PiLp 2 fun _ : Fin n => U) U)}

end OperadOverL

end ComplementaryLemmas
