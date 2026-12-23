/-
Stable Temperley–Lieb tangles: tangles up to strands added on the right.
-/
import Canon.TemperleyLieb.Algebra
import Canon.Lemmas.TemperleyLieb.Monoidal
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot

/-!
# Stable Temperley–Lieb tangles

Each Temperley–Lieb algebra is mapped to the next by a through-strand added on the right.  The
limit of these maps is the infinite Temperley–Lieb algebra; its elements are the stable tangles.
A strand added on the left is an endomorphism of it.

## Main definitions

* `Export.StableTangle k δ`: the algebra of stable tangles, the infinite Temperley–Lieb algebra.
* `Export.StableTangle.of k δ n`: the map of the algebra on `n` strands into it.
* `Export.StableTangle.shift k δ`: the strand shift.
-/

open TemperleyLiebB

noncomputable section

namespace Export

universe u

variable (k : Type u) [CommRing k] (δ : k)

/-- The relations of stable tangles between diagrams on `n` strands, `n` varying: two diagrams on
the same strands multiply by stacking, the left factor on top, with `δ` for every closed loop; a
diagram equals itself with one through-strand on its right; the empty diagram is `1`.

See more: jones-annular-structure-subfactors p.12
Convention: generators and relations for the union of the Temperley–Lieb algebras along the inclusions by a string on the right. -/
inductive StableTangle.Rel :
    FreeAlgebra k (Σ n : ℕ, Diagram n n) → FreeAlgebra k (Σ n : ℕ, Diagram n n) → Prop
  | comp {n : ℕ} (a b : Diagram n n) :
      StableTangle.Rel (FreeAlgebra.ι k ⟨n, b⟩ * FreeAlgebra.ι k ⟨n, a⟩)
        (δ ^ a.loops b • FreeAlgebra.ι k ⟨n, a.comp b⟩)
  | strand {n : ℕ} (a : Diagram n n) :
      StableTangle.Rel (FreeAlgebra.ι k ⟨n + 1, a.tensor (Diagram.id 1)⟩)
        (FreeAlgebra.ι k ⟨n, a⟩)
  | empty : StableTangle.Rel (FreeAlgebra.ι k ⟨0, Diagram.id 0⟩) 1

/-- The algebra of **stable Temperley–Lieb tangles** with loop value `δ`, the infinite
Temperley–Lieb algebra: the direct limit of the algebras `TL n` along the unital maps that add
a through-strand on the right, as the universal `k`-algebra with linear maps from every `TL n`
that respect products, do not see that strand and take the empty diagram to `1`.

See more: jones-annular-structure-subfactors p.12
See more: standard textbooks
Convention: the union of the nested algebras, given by generators and relations, over any commutative ring; composition is read as in `TemperleyLiebB.TL`, the left factor above. -/
def StableTangle : AlgCat.{u} k :=
  AlgCat.of k (RingQuot (StableTangle.Rel k δ))

namespace StableTangle

/-- The stable tangle of a diagram. -/
def ofDiagram {n : ℕ} (a : Diagram n n) : StableTangle k δ :=
  RingQuot.mkAlgHom k (Rel k δ) (FreeAlgebra.ι k ⟨n, a⟩)

/-- The **map of the Temperley–Lieb algebra on `n` strands** into stable tangles, extended
linearly from diagrams.

See more: jones-annular-structure-subfactors p.12
See more: standard textbooks -/
def of (n : ℕ) : (Diagram n n →₀ k) →ₗ[k] StableTangle k δ :=
  Finsupp.lift _ k _ (ofDiagram k δ)

variable {k δ}

/-- Composable stable tangles multiply by stacking. -/
theorem ofDiagram_mul {n : ℕ} (a b : Diagram n n) :
    ofDiagram k δ b * ofDiagram k δ a = δ ^ a.loops b • ofDiagram k δ (a.comp b) :=
  ((map_mul (RingQuot.mkAlgHom k (Rel k δ)) _ _).symm.trans
    (RingQuot.mkAlgHom_rel k (Rel.comp a b))).trans
    (map_smul (RingQuot.mkAlgHom k (Rel k δ)) _ _)

/-- A through-strand on the right is not seen. -/
theorem ofDiagram_tensor_id {n : ℕ} (a : Diagram n n) :
    ofDiagram k δ (a.tensor (Diagram.id 1)) = ofDiagram k δ a :=
  RingQuot.mkAlgHom_rel k (Rel.strand a)

/-- The empty diagram is the unit. -/
theorem ofDiagram_id_zero : ofDiagram k δ (Diagram.id 0) = 1 :=
  (RingQuot.mkAlgHom_rel k Rel.empty).trans (map_one _)

variable (k δ)

/-- The **strand shift** of stable tangles: the endomorphism of algebras that sends a diagram to
the diagram with one through-strand added on its left, so the `i`-th generator to the next one.

See more: standard textbooks -/
def shift : StableTangle k δ →ₐ[k] StableTangle k δ :=
  RingQuot.liftAlgHom k
    ⟨FreeAlgebra.lift k fun x : Σ n : ℕ, Diagram n n =>
        ofDiagram k δ ((Diagram.id 1).tensor x.2), by
      intro x y h
      cases h with
      | comp a b =>
        simp only [map_mul, map_smul, FreeAlgebra.lift_ι_apply]
        rw [ofDiagram_mul, Diagram.tensor_comp, Diagram.loops_tensor, Diagram.id_comp,
          Diagram.loops_id_left, zero_add]
      | strand a =>
        simp only [FreeAlgebra.lift_ι_apply]
        exact (congrArg (ofDiagram k δ)
          (eq_of_heq (Diagram.tensor_assoc_heq (Diagram.id 1) a (Diagram.id 1))).symm).trans
          (ofDiagram_tensor_id _)
      | empty =>
        simp only [FreeAlgebra.lift_ι_apply, map_one]
        rw [Diagram.tensor_id, ← ofDiagram_id_zero]
        exact (congrArg (ofDiagram k δ) (Diagram.tensor_id 0 1).symm).trans
          (ofDiagram_tensor_id _)⟩

end StableTangle

end Export
