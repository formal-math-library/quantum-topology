/-
The largest weak Hausdorff quotient of a compactly generated space.
-/
import Canon.Topology.Category.CompactlyGenerated.SmashWH
import Canon.Topology.Category.CompactlyGenerated.WeakHausdorff

/-!
# The largest weak Hausdorff quotient

The space `weakHausdorffification.obj A` is weak Hausdorff, and every continuous map from `A` to a
weak Hausdorff space factors through it.

## Main statements

* `weakHausdorffSpace_weakHausdorffification`: the quotient is weak Hausdorff.
* `eq_of_weakHausdorffSetoid`: maps to weak Hausdorff spaces are constant on the classes.
-/

universe u

open CategoryTheory CompactlyGenerated KTop Topology TopologicalSpace

namespace ComplementaryLemmas.BoxProduct

/-- A set is closed for the compactly generated topology if its preimages in all compact Hausdorff
test spaces are closed. -/
theorem isClosed_compactlyGenerated_iff (T : Type u) [TopologicalSpace T] (s : Set T) :
    IsClosed[compactlyGenerated.{u} T] s ↔
      ∀ (K : CompHaus.{u}) (f : C(K, T)), IsClosed (f ⁻¹' s) := by
  rw [compactlyGenerated, isClosed_coinduced, isClosed_sigma_iff, Sigma.forall]
  rfl

/-- The relation that defines the largest weak Hausdorff quotient is closed on compact Hausdorff
test spaces. -/
theorem isClosed_weakHausdorffSetoid (A : CompactlyGenerated.{u, u}) (K : CompHaus.{u})
    (f : C(K, A × A)) : IsClosed {k | weakHausdorffSetoid.{u, u} A (f k).1 (f k).2} := by
  have e : {k | weakHausdorffSetoid.{u, u} A (f k).1 (f k).2} = ⋂ r ∈ {r : Setoid A |
      IsClosed[compactlyGenerated.{u} (A × A)] {p : A × A | r p.1 p.2}},
        f ⁻¹' {p : A × A | r p.1 p.2} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact Setoid.sInf_iff
  rw [e]
  exact isClosed_biInter fun r hr => (isClosed_compactlyGenerated_iff _ _).1 hr K f

/-- The largest weak Hausdorff quotient is weak Hausdorff. -/
theorem weakHausdorffSpace_weakHausdorffification (A : CompactlyGenerated.{u, u}) :
    WeakHausdorffSpace.{u} (weakHausdorffification.{u, u}.obj A) := by
  refine wh_quot (X := ofCompactlyGenerated.obj A) (weakHausdorffSetoid.{u, u} A) ?_
  refine (WithGeneratedByTopology.isClosed_iff (X := KTest.{u}) (Y := A × A)).2 fun K f => ?_
  convert isClosed_weakHausdorffSetoid A K f using 1
  ext k
  exact Quotient.eq

/-- A continuous map to a weak Hausdorff space takes points with the same class in the largest weak
Hausdorff quotient to the same point. -/
theorem eq_of_weakHausdorffSetoid {A : CompactlyGenerated.{u, u}} {Z : Type u} [TopologicalSpace Z]
    [WeakHausdorffSpace.{u} Z] {f : A → Z} (hf : Continuous f) {a b : A}
    (h : weakHausdorffSetoid.{u, u} A a b) : f a = f b :=
  Setoid.sInf_iff.1 h (Setoid.ker f) ((isClosed_compactlyGenerated_iff _ _).2 fun K g =>
    isClosed_eq_of_wh K ⟨fun k => f (g k).1, hf.comp g.continuous.fst⟩
      ⟨fun k => f (g k).2, hf.comp g.continuous.snd⟩)

end ComplementaryLemmas.BoxProduct
