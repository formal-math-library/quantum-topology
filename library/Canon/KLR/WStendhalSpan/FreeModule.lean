/-
The module spanned by diagrams with crossing red strands, after Webster, Knot invariants and
higher representation theory, §6.1.
-/
import Canon.KLR.WStendhalDiagram
import Mathlib.LinearAlgebra.Finsupp.Defs

/-!
# The span of the `w`-Stendhal diagrams

The free module on the `w`-Stendhal diagrams up to isotopy, with given labels of the red and of
the black strands. It carries two actions of the algebra `T̃̃` of Stendhal diagrams, by stacking
on the top and by attaching at the bottom, which are built in `Canon.KLR.WStendhalSpan`.

## Main definitions

* `KLR.WStendhalModule k lam w ν`: the free module on the `w`-Stendhal diagrams with red labels
  `lam` at the top and black labels `ν`.
* `KLR.WStendhalModule.of`: the basis vector of a diagram.
-/

universe u v

namespace KLR

variable {I : Type u} (k : Type v) [CommRing k] {l : ℕ} (lam : Fin l → I → ℕ)
  (w : Equiv.Perm (Fin l)) (ν : Multiset I)

/-- The indices of the basis of `B̃̃_w`: a triple at the bottom, a triple at the top and a
`w`-Stendhal diagram between them. -/
abbrev WStendhalModule.Index : Type u :=
  Σ (s : StendhalTriple (lam ∘ ⇑w⁻¹) ν) (t : StendhalTriple lam ν), WStendhalDiagram lam w s t

/-- The formal span of `w`-Stendhal diagrams: the free `k`-module on the `w`-Stendhal diagrams up
to isotopy with red labels `lam` at the top and `lam ∘ w⁻¹` at the bottom and with the multiset
`ν` of black labels. The blocks of `T̃̃` with these labels act on it from the two sides by
stacking: these two actions are the instances `KLR.WStendhalModule.instModuleTop` and
`KLR.WStendhalModule.instModuleBottom`, and with them it is the bimodule
`KLR.WStendhalModule.bimodule`.

See more: webster-knot-invariants-higher-rep p.63
Convention: the span of Definition 6.2 for given top red labels and black labels ν; the actions of T̃̃ by composition are the instances instModuleTop and instModuleBottom on it, bundled in WStendhalModule.bimodule.
-/
def WStendhalModule : Type (max u v) :=
  WStendhalModule.Index lam w ν →₀ k

set_option backward.inferInstanceAs.wrap false in
noncomputable instance : AddCommGroup (WStendhalModule k lam w ν) :=
  inferInstanceAs (AddCommGroup (WStendhalModule.Index lam w ν →₀ k))

set_option backward.inferInstanceAs.wrap false in
noncomputable instance : Module k (WStendhalModule k lam w ν) :=
  inferInstanceAs (Module k (WStendhalModule.Index lam w ν →₀ k))

variable {k lam w ν}

/-- The basis vector of a diagram. -/
noncomputable def WStendhalModule.of (x : Index lam w ν) : WStendhalModule k lam w ν :=
  Finsupp.single x 1

end KLR
