import Canon.Jacobi.SupportLift
import Canon.Lemmas.Jacobi.SupportSplit

/-!
# The doubling map of chord diagrams

For a component `C` of the support `X` of the chord diagrams of Le, Murakami and Ohtsuki, let
`X^(2,C)` be the support in which `C` is replaced by two copies of itself. The doubling map `Δ_C`
sends a chord diagram with `m` univalent vertices on `C` to the sum of the `2 ^ m` diagrams with
the same dashed graph in which each of these vertices lies on one of the two copies. It respects
the relations AS, IHX and STU and keeps the degree.

## Main definitions

* `Jacobi.SupportSpace.doubling k closed c`: the map `Δ_C` from `A(X)` to `A(X^(2,C))`.
* `Jacobi.SupportSpace.completedDoubling k closed c`: its extension to the completions.
-/

noncomputable section

namespace Jacobi

namespace SupportSpace

open ListedDiagram

variable (k : Type*) [CommRing k] {X : Type} [DecidableEq X] (closed : X → Bool)

/-- The doubling map `Δ_C` for the component `c` of the support `X`: the linear map from the
space `A(X)` of chord diagrams with support `X` to the space `A(X^(2,C))`, where `X^(2,C)` is `X`
with `c` replaced by two copies of itself, both oriented as `c` is, that sends the class of a
chord diagram `D` to the sum of the classes of all chord diagrams on `X^(2,C)` with the dashed
graph of `D` in which every univalent vertex lies over its place in `D`: each of the `m` univalent
vertices on `c` lies on one of the two copies, which gives `2 ^ m` diagrams, one for each set `A`
of univalent vertices on `c`, those that are put on the first copy.

See more: le-murakami-ohtsuki p.5
Convention: `Option X` labels the components of `X^(2,C)`: `some x` is `x`, `some c` the first copy of `c`, `none` the second, a circle exactly when `c` is; along each copy the univalent vertices keep their order along `c`; any commutative ring and any set of labels. -/
def doubling (c : X) : SupportSpace k closed →ₗ[k] SupportSpace k (doubledClosed closed c) :=
  lift (fun D => ∑ A ∈ (D.legs c).toFinset.powerset,
      of k (doubledClosed closed c) (D.split c A))
    (fun _ _ h => doublingTerm_iso c h)
    (fun D v _ _ hij => doublingTerm_swapSlots c D v hij)
    (fun D _ _ hvw hD => doublingTerm_ihx c D hvw hD)
    (fun D _ _ _ _ _ hpq hl => doublingTerm_stu c D hpq hl)

/-- The doubling map keeps the degree. -/
theorem doubling_mem_degreePart (c : X) {n : ℕ} {a : SupportSpace k closed}
    (ha : a ∈ degreePart k closed n) :
    doubling k closed c a ∈ degreePart k (doubledClosed closed c) n := by
  have h : degreePart k closed n
      ≤ (degreePart k (doubledClosed closed c) n).comap (doubling k closed c) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, doubling, lift_of, ← hD]
    exact Submodule.sum_mem _ fun A _ => of_mem_degreePart (D.split c A)
  exact h ha

/-- The doubling map `Δ_C` on the completed space `Â(X)` of chord diagrams, for the component `c`
of the support: the extension of the map `Δ_C` from `A(X)` to `A(X^(2,C))`, which keeps the
degree, to the formal infinite sums `a₀ + a₁ + a₂ + ⋯`; it is applied to every term.

See more: le-murakami-ohtsuki p.5
Convention: as for `Jacobi.SupportSpace.doubling`, the components of the support with `c` doubled are labelled by `Option X`; the completion is the product of the parts of each degree, and the extension acts on each term. -/
def completedDoubling (c : X) :
    Completed k closed →ₗ[k] Completed k (doubledClosed closed c) where
  toFun a := ⟨fun n => doubling k closed c (a.1 n),
    fun n => doubling_mem_degreePart k closed c (a.2 n)⟩
  map_add' a b := Subtype.ext (funext fun n => map_add (doubling k closed c) (a.1 n) (b.1 n))
  map_smul' r a := Subtype.ext (funext fun n => map_smul (doubling k closed c) r (a.1 n))

end SupportSpace

end Jacobi
