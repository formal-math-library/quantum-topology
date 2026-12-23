/-
The naturality 2-cell of the Serre automorphisms does not depend on the transport of the
duality data along an equivalence.
-/
import Canon.Lemmas.Bicategory.SerreNatLegs

/-!
# The naturality 2-cell of the Serre automorphisms of an equivalence

The naturality 2-cell `s_f : S_Y ∘ f ⇒ f ∘ S_X` of the Serre automorphisms is pasted from a
transport of the duality data of `X` to those of `Y` along `f`: a 1-cell `g` between the duals
and two comparison 2-cells.  Two transports whose 1-cells between the duals are joined by a
2-cell that commutes with the comparisons of the evaluations give the same `s_f`; for an
equivalence `f` any two transports are so joined, because the pairing with the evaluation of a
dual pair is full.  Hence `s_f` depends on the equivalence `f` alone.

## Main results

* `SymMonBicat.AdjointDualPair.TransportAlong.serreNaturality_eq`: for an equivalence, all
  transports have the same naturality 2-cell.
-/

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory.SymMonBicat.AdjointDualPair.TransportAlong

variable {C : SymMonBicat.{w, v, u}} {D D' : C.AdjointDualPair}
  {f : D.pair.left ⟶ D'.pair.left}

/-- For an equivalence `f`, the naturality 2-cell of the Serre automorphisms does not depend on
the transport of the duality data along `f`. -/
theorem serreNaturality_eq (hf : IsEquivalence f) (T T' : D.TransportAlong D' f) :
    T.serreNaturality = T'.serreNaturality := by
  obtain ⟨θ, hθ⟩ := D'.pair.exists_tensor_map₂_whiskerRight_ev_eq hf
    (T.evIso.inv ≫ T'.evIso.hom)
  have e := serreNaturality_legs T T' (𝟙 f) θ (by rw [hθ, Iso.hom_inv_id_assoc])
  rw [id_whiskerRight, whiskerLeft_id, Category.id_comp, Category.comp_id] at e
  exact Iso.ext e.symm

end CategoryTheory.Bicategory.SymMonBicat.AdjointDualPair.TransportAlong
