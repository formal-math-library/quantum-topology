/-
The complex of moves of the sphere with four holes.
-/
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.FourPotential
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.FusionLabels
import Canon.Lemmas.AdditionalLemmas.Lego.Proofs.PlanarEdges

/-!
# Spheres with four holes

Flat labels of the moves of a sphere with four holes are the differences of a function along the
rotations of the bracketings of three letters, along the braiding moves in their nodes and along the
twists of the holes.  So they are along all moves, and the complex of moves is simply connected.

## Main results

* `AdditionalLemmas.Lego.isSimplyConnectedType_zero_four`: the complexes of moves.
-/

open Surface BordismPresentation.GenusZero

namespace AdditionalLemmas.Lego

/-- **Spheres with four holes** have simply connected complexes of moves. -/
theorem isSimplyConnectedType_zero_four : IsSimplyConnectedType 0 4 := fun X hS => by
  obtain ⟨Φ, hΦ⟩ := exists_isParam X hS (by norm_num)
  refine isSimplyConnectedWith_of_potentials hS (by norm_num) fun Γ _ θ hθ => ?_
  obtain ⟨f, hf, hr⟩ := hθ.exists_isNodePotential_four hS hΦ
  exact ⟨f, fun a b => hθ.isDifference_of_adj hS hΦ (by norm_num) hf fun M N =>
    hθ.isDifference_of_rotates hΦ (by norm_num) hr⟩

end AdditionalLemmas.Lego
