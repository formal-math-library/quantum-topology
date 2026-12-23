import Canon.Jacobi.SupportLift
import Canon.Lemmas.Jacobi.SupportReverse

/-!
# The orientation-reversal map of chord diagrams

For a component `C` of the support `X` of the chord diagrams of Le, Murakami and Ohtsuki, the
orientation-reversal map `S(C)` sends a chord diagram to the same diagram on the support in which
`C` has the opposite orientation, with the sign `(-1) ^ m`, where `m` is the number of the
univalent vertices on `C`. It respects the relations AS, IHX and STU and keeps the degree.

## Main definitions

* `Jacobi.SupportSpace.reversal k closed c`: the map `S(C)` on the space `A(X)`.
* `Jacobi.SupportSpace.completedReversal k closed c`: its extension to the completion `Â(X)`.
-/

noncomputable section

namespace Jacobi

namespace SupportSpace

open ListedDiagram

variable (k : Type*) [CommRing k] {X : Type} [DecidableEq X] (closed : X → Bool)

/-- The orientation-reversal map `S(C)` for the component `c` of the support: the linear map from
the space `A(X)` of chord diagrams with support `X` to the space `A(X')`, where `X'` is `X` with
the opposite orientation on `c`, that sends the class of a chord diagram `D` to `(-1) ^ m` times
the class of the diagram with the same dashed graph on `X'`; here `m` is the number of the
univalent vertices of `D` on `c`. Along the reversed component these vertices are met in the
opposite order.

See more: le-murakami-ohtsuki p.4
See more: le-murakami-ohtsuki p.5
Convention: `X` with `c` reversed has the same labelled components, each of the same kind, so its space is again `Jacobi.SupportSpace k closed` and the map goes from this space to itself; any commutative ring and any set of labels, where the source has a field and finitely many components. -/
def reversal (c : X) : SupportSpace k closed →ₗ[k] SupportSpace k closed :=
  lift (fun D => (-1 : k) ^ (D.legs c).length • of k closed (D.reverseAt c))
    (fun _ _ h => reversalTerm_iso c h)
    (fun D v _ _ hij => reversalTerm_swapSlots c D v hij)
    (fun D _ _ hvw hD => reversalTerm_ihx c D hvw hD)
    (fun D _ _ _ _ _ hpq hl => reversalTerm_stu c D hpq hl)

/-- The orientation-reversal map keeps the degree. -/
theorem reversal_mem_degreePart (c : X) {n : ℕ} {a : SupportSpace k closed}
    (ha : a ∈ degreePart k closed n) : reversal k closed c a ∈ degreePart k closed n := by
  have h : degreePart k closed n ≤ (degreePart k closed n).comap (reversal k closed c) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, reversal, lift_of, ← hD]
    exact Submodule.smul_mem _ _ (of_mem_degreePart (D.reverseAt c))
  exact h ha

/-- The orientation-reversal map `S(C)` on the completed space `Â(X)` of chord diagrams, for the
component `c` of the support: the extension of the map `S(C)` of the space `A(X)`, which keeps the
degree, to the formal infinite sums `a₀ + a₁ + a₂ + ⋯`; it is applied to every term.

See more: le-murakami-ohtsuki p.4
See more: le-murakami-ohtsuki p.5
Convention: as for `Jacobi.SupportSpace.reversal`, the completed space for the support with `c` reversed is again `Jacobi.SupportSpace.Completed k closed`; the completion is the product of the parts of each degree, and the extension acts on each term. -/
def completedReversal (c : X) : Completed k closed →ₗ[k] Completed k closed where
  toFun a := ⟨fun n => reversal k closed c (a.1 n),
    fun n => reversal_mem_degreePart k closed c (a.2 n)⟩
  map_add' a b := Subtype.ext (funext fun n => map_add (reversal k closed c) (a.1 n) (b.1 n))
  map_smul' r a := Subtype.ext (funext fun n => map_smul (reversal k closed c) r (a.1 n))

end SupportSpace

end Jacobi
