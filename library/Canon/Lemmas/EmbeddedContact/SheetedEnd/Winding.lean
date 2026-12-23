/-
Windings of functions with several values near a closed orbit.
-/
import Canon.Lemmas.EmbeddedContact.SheetedEnd.Basic
import Canon.Lemmas.EmbeddedContact.Ends.Strands
import Canon.Manifold3.ConleyZehnder

/-!
# Windings of functions with several values

A holomorphic curve near the cylinder over a closed orbit is the graph of a function with several
values. The values turn round each other and round the orbit. As the height grows these windings
grow, too, because intersections are positive. At infinity the rotation number of the orbit bounds
them.

## Main definitions

* `EmbeddedContact.Ends.pairProduct y`: the product of the differences of the values.
* `EmbeddedContact.Ends.writheBound θ a`: the bound for the winding of this product.
* `EmbeddedContact.Ends.HasRotation K θ`: the rotation number of a closed orbit.
-/

open Complex

noncomputable section

namespace EmbeddedContact.Ends

open Classical in
/-- The product of the differences of the values for all pairs of different indices. -/
def pairProduct {ι : Type*} [Fintype ι] (y : ι → ℂ) : ℂ :=
  ∏ p : ι × ι with p.1 ≠ p.2, (y p.1 - y p.2)

open Classical in
/-- The ends at one orbit with the degrees `a` turn round each other at most so often, if `θ` is the
rotation number of the orbit. -/
def writheBound {ι : Type*} [Fintype ι] (θ : ℝ) (a : ι → ℕ) : ℤ :=
  ∑ i, ((a i : ℤ) - 1) * ⌊a i * θ⌋ +
    ∑ i, ∑ j with j ≠ i, max (a j * ⌊a i * θ⌋) (a i * ⌊a j * θ⌋)

/-- The closed orbit has the *rotation number* `θ`: the indices of its covers are those of rotations
by multiples of `θ`. -/
def HasRotation (K : ℝ × ℂ → ℝ × ℝ × ℂ →L[ℝ] ℝ × ℝ × ℂ) (θ : ℝ) : Prop :=
  ∃ Φ : ℝ → ℂ →L[ℝ] ℂ, Φ 0 = ContinuousLinearMap.id ℝ ℂ ∧
    (∀ t, HasDerivAt Φ (I • (normalTerm K t).comp (Φ t)) t) ∧
    ∀ k : ℕ, 0 < k → Manifold3.conleyZehnderIndex Φ k = ⌊k * θ⌋ + ⌈k * θ⌉

end EmbeddedContact.Ends
