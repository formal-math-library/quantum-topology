/-
The completed algebras of chord diagrams: terms, units, the power series model, module laws.
-/
import Canon.ChordDiagram.Completion
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Data.List.Perm.Basic

/-!
# The completed spaces of chord diagrams

* The terms of products, of the unit and of connected sums in the completed spaces.
* `ChordDiagram.Completed.equivGradedCompletion`: the completed algebra of unframed chord diagrams
  on a circle is the graded completion `GradedCompletion (ReducedSpace.degree R 1)`, an algebra
  of power series; likewise `ChordDiagram.Space.Completed.equivGradedCompletion` for framed
  diagrams.
* `ChordDiagram.Completed.isUnit_of_apply_zero`: a formal sum that starts with the diagram without
  chords is invertible.
* The connected sums along the circles make the completed space on `k` circles a module over the
  completed algebra in `k` commuting ways, so that taking connected sums along all the circles
  can be done in any order.
-/

noncomputable section

namespace ChordDiagram

variable {k : ℕ} {R : Type*} [CommRing R]

/-- The term of degree `n` of a product in the completed algebra of unframed chord diagrams. -/
theorem Completed.mul_apply (x y : Completed R 1) (n : ℕ) :
    ((x * y) n : ReducedSpace R 1)
      = ∑ p ∈ Finset.antidiagonal n, (x p.1 : ReducedSpace R 1) * (y p.2 : ReducedSpace R 1) :=
  rfl

/-- The terms of the unit of the completed algebra of unframed chord diagrams. -/
theorem Completed.one_apply (n : ℕ) :
    ((1 : Completed R 1) n : ReducedSpace R 1) = if n = 0 then 1 else 0 :=
  GradedBilin.cauchyOne_apply (ReducedSpace.degree R 1) n

/-- The term of degree `n` of a connected sum of completed sums of unframed chord diagrams. -/
theorem Completed.connectedSum_apply (i : Fin k) (a : Completed R 1) (x : Completed R k)
    (n : ℕ) :
    (Completed.connectedSum i a x n : ReducedSpace R k)
      = ∑ p ∈ Finset.antidiagonal n,
          ReducedSpace.connectedSum i (a p.1 : ReducedSpace R 1) (x p.2 : ReducedSpace R k) :=
  rfl

/-- The product of the completed algebra of unframed chord diagrams is the connected sum. -/
theorem Completed.mul_eq_connectedSum (x y : Completed R 1) :
    x * y = Completed.connectedSum 0 x y :=
  rfl

/-- The term of degree `n` of a product in the completed algebra of framed chord diagrams. -/
theorem Space.Completed.mul_apply (x y : Space.Completed R 1) (n : ℕ) :
    ((x * y) n : Space R 1)
      = ∑ p ∈ Finset.antidiagonal n, (x p.1 : Space R 1) * (y p.2 : Space R 1) :=
  rfl

/-- The terms of the unit of the completed algebra of framed chord diagrams. -/
theorem Space.Completed.one_apply (n : ℕ) :
    ((1 : Space.Completed R 1) n : Space R 1) = if n = 0 then 1 else 0 :=
  GradedBilin.cauchyOne_apply (Space.degree R 1) n

/-- The term of degree `n` of a connected sum of completed sums of framed chord diagrams. -/
theorem Space.Completed.connectedSum_apply (i : Fin k) (a : Space.Completed R 1)
    (x : Space.Completed R k) (n : ℕ) :
    (Space.Completed.connectedSum i a x n : Space R k)
      = ∑ p ∈ Finset.antidiagonal n,
          Space.connectedSum i (a p.1 : Space R 1) (x p.2 : Space R k) :=
  rfl

/-- The product of the completed algebra of framed chord diagrams is the connected sum. -/
theorem Space.Completed.mul_eq_connectedSum (x y : Space.Completed R 1) :
    x * y = Space.Completed.connectedSum 0 x y :=
  rfl

/-- The completed algebra of unframed chord diagrams on a circle is the graded completion of the
algebra of unframed chord diagrams: a formal sum goes to the power series with its terms as
coefficients. -/
def Completed.equivGradedCompletion :
    Completed R 1 ≃ₐ[R] GradedCompletion (ReducedSpace.degree R 1) :=
  AlgEquiv.ofLinearEquiv
    ((GradedCompletion.equivPi (ReducedSpace.degree R 1)).symm :
      Completed R 1 ≃ₗ[R] GradedCompletion (ReducedSpace.degree R 1))
    (GradedBilin.mk_cauchyOne (ReducedSpace.degree R 1))
    (GradedBilin.mk_cauchyMul (ReducedSpace.degree R 1))

/-- The coefficients of the power series of a formal sum are its terms. -/
theorem Completed.component_equivGradedCompletion (x : Completed R 1) (d : ℕ) :
    GradedCompletion.component (ReducedSpace.degree R 1) d (Completed.equivGradedCompletion x)
      = (x d : ReducedSpace R 1) :=
  GradedCompletion.component_mk x d

/-- The completed algebra of framed chord diagrams on a circle is the graded completion of the
algebra of chord diagrams: a formal sum goes to the power series with its terms as
coefficients. -/
def Space.Completed.equivGradedCompletion :
    Space.Completed R 1 ≃ₐ[R] GradedCompletion (Space.degree R 1) :=
  AlgEquiv.ofLinearEquiv
    ((GradedCompletion.equivPi (Space.degree R 1)).symm :
      Space.Completed R 1 ≃ₗ[R] GradedCompletion (Space.degree R 1))
    (GradedBilin.mk_cauchyOne (Space.degree R 1))
    (GradedBilin.mk_cauchyMul (Space.degree R 1))

/-- The coefficients of the power series of a formal sum are its terms. -/
theorem Space.Completed.component_equivGradedCompletion (x : Space.Completed R 1) (d : ℕ) :
    GradedCompletion.component (Space.degree R 1) d (Space.Completed.equivGradedCompletion x)
      = (x d : Space R 1) :=
  GradedCompletion.component_mk x d

/-- A completed sum of unframed chord diagrams whose term of degree zero is the diagram without
chords is invertible. -/
theorem Completed.isUnit_of_apply_zero (x : Completed R 1)
    (h : (x 0 : ReducedSpace R 1) = 1) : IsUnit x := by
  refine (MulEquiv.isUnit_map (Completed.equivGradedCompletion (R := R))).mp ?_
  exact GradedCompletion.isUnit_of_component_zero_eq_one _
    ((Completed.component_equivGradedCompletion x 0).trans h)

/-- A completed sum of framed chord diagrams whose term of degree zero is the diagram without
chords is invertible. -/
theorem Space.Completed.isUnit_of_apply_zero (x : Space.Completed R 1)
    (h : (x 0 : Space R 1) = 1) : IsUnit x := by
  refine (MulEquiv.isUnit_map (Space.Completed.equivGradedCompletion (R := R))).mp ?_
  exact GradedCompletion.isUnit_of_component_zero_eq_one _
    ((Space.Completed.component_equivGradedCompletion x 0).trans h)

/-- The connected sum with the unit changes nothing. -/
theorem Completed.connectedSum_one (i : Fin k) (x : Completed R k) :
    Completed.connectedSum i 1 x = x := by
  funext n
  apply Subtype.ext
  exact (GradedBilin.extend_single_zero (ReducedSpace.degree R 1) (ReducedSpace.degree R k)
    (ReducedSpace.degree R k) (ReducedSpace.connectedSum i)
    (fun _ _ _ ha _ hx => ReducedSpace.connectedSum_mem_degree i ha hx)
    ⟨1, SetLike.GradedOne.one_mem⟩ x n).trans (ReducedSpace.connectedSum_of_empty i _)

/-- The connected sum with a product is the iterated connected sum: the completed space on `k`
circles is a module over the completed algebra, along each circle. -/
theorem Completed.connectedSum_mul (i : Fin k) (a b : Completed R 1) (x : Completed R k) :
    Completed.connectedSum i (a * b) x
      = Completed.connectedSum i a (Completed.connectedSum i b x) :=
  (GradedBilin.extend_extend_assoc (ReducedSpace.degree R 1) (ReducedSpace.degree R 1)
    (ReducedSpace.degree R 1) (ReducedSpace.degree R k) (ReducedSpace.degree R k)
    (ReducedSpace.degree R k) (ReducedSpace.connectedSum i)
    (fun _ _ _ ha _ hx => ReducedSpace.connectedSum_mem_degree i ha hx)
    (ReducedSpace.connectedSum i)
    (fun _ _ _ ha _ hx => ReducedSpace.connectedSum_mem_degree i ha hx)
    (LinearMap.mul R (ReducedSpace R 1)) (GradedBilin.mul_mem_add (ReducedSpace.degree R 1))
    (ReducedSpace.connectedSum i)
    (fun _ _ _ ha _ hx => ReducedSpace.connectedSum_mem_degree i ha hx)
    (fun c a x => (ReducedSpace.connectedSum_assoc i c a x).symm) a b x).symm

/-- Connected sums along any two circles commute. -/
theorem Completed.connectedSum_connectedSum_comm (i j : Fin k) (a b : Completed R 1)
    (x : Completed R k) :
    Completed.connectedSum i a (Completed.connectedSum j b x)
      = Completed.connectedSum j b (Completed.connectedSum i a x) :=
  GradedBilin.extend_extend_comm (ReducedSpace.degree R 1) (ReducedSpace.degree R 1)
    (ReducedSpace.degree R k) (ReducedSpace.degree R k) (ReducedSpace.degree R k)
    (ReducedSpace.degree R k) (ReducedSpace.connectedSum j)
    (fun _ _ _ ha _ hx => ReducedSpace.connectedSum_mem_degree j ha hx)
    (ReducedSpace.connectedSum i)
    (fun _ _ _ ha _ hx => ReducedSpace.connectedSum_mem_degree i ha hx)
    (ReducedSpace.connectedSum i)
    (fun _ _ _ ha _ hx => ReducedSpace.connectedSum_mem_degree i ha hx)
    (ReducedSpace.connectedSum j)
    (fun _ _ _ ha _ hx => ReducedSpace.connectedSum_mem_degree j ha hx)
    (fun c a x => ReducedSpace.connectedSum_connectedSum_comm i j c a x) a b x

/-- Taking connected sums with `a i` along the circles `i` of a list gives the same result for any
rearrangement of the list: the order in which the circles are treated does not matter. -/
theorem Completed.foldr_connectedSum_perm (a : Fin k → Completed R 1) {l₁ l₂ : List (Fin k)}
    (h : l₁.Perm l₂) (x : Completed R k) :
    l₁.foldr (fun i y => Completed.connectedSum i (a i) y) x
      = l₂.foldr (fun i y => Completed.connectedSum i (a i) y) x :=
  h.foldr_eq' (fun i _ j _ z => Completed.connectedSum_connectedSum_comm j i (a j) (a i) z) x

/-- The connected sum with the unit changes nothing, for framed diagrams. -/
theorem Space.Completed.connectedSum_one (i : Fin k) (x : Space.Completed R k) :
    Space.Completed.connectedSum i 1 x = x := by
  funext n
  apply Subtype.ext
  exact (GradedBilin.extend_single_zero (Space.degree R 1) (Space.degree R k)
    (Space.degree R k) (Space.connectedSum i)
    (fun _ _ _ ha _ hx => Space.connectedSum_mem_degree i ha hx)
    ⟨1, SetLike.GradedOne.one_mem⟩ x n).trans (Space.connectedSum_of_empty i _)

/-- The connected sum with a product is the iterated connected sum, for framed diagrams. -/
theorem Space.Completed.connectedSum_mul (i : Fin k) (a b : Space.Completed R 1)
    (x : Space.Completed R k) :
    Space.Completed.connectedSum i (a * b) x
      = Space.Completed.connectedSum i a (Space.Completed.connectedSum i b x) :=
  (GradedBilin.extend_extend_assoc (Space.degree R 1) (Space.degree R 1)
    (Space.degree R 1) (Space.degree R k) (Space.degree R k)
    (Space.degree R k) (Space.connectedSum i)
    (fun _ _ _ ha _ hx => Space.connectedSum_mem_degree i ha hx)
    (Space.connectedSum i)
    (fun _ _ _ ha _ hx => Space.connectedSum_mem_degree i ha hx)
    (LinearMap.mul R (Space R 1)) (GradedBilin.mul_mem_add (Space.degree R 1))
    (Space.connectedSum i)
    (fun _ _ _ ha _ hx => Space.connectedSum_mem_degree i ha hx)
    (fun c a x => (Space.connectedSum_assoc i c a x).symm) a b x).symm

/-- Connected sums of framed diagrams along any two circles commute. -/
theorem Space.Completed.connectedSum_connectedSum_comm (i j : Fin k) (a b : Space.Completed R 1)
    (x : Space.Completed R k) :
    Space.Completed.connectedSum i a (Space.Completed.connectedSum j b x)
      = Space.Completed.connectedSum j b (Space.Completed.connectedSum i a x) :=
  GradedBilin.extend_extend_comm (Space.degree R 1) (Space.degree R 1)
    (Space.degree R k) (Space.degree R k) (Space.degree R k)
    (Space.degree R k) (Space.connectedSum j)
    (fun _ _ _ ha _ hx => Space.connectedSum_mem_degree j ha hx)
    (Space.connectedSum i)
    (fun _ _ _ ha _ hx => Space.connectedSum_mem_degree i ha hx)
    (Space.connectedSum i)
    (fun _ _ _ ha _ hx => Space.connectedSum_mem_degree i ha hx)
    (Space.connectedSum j)
    (fun _ _ _ ha _ hx => Space.connectedSum_mem_degree j ha hx)
    (fun c a x => Space.connectedSum_connectedSum_comm i j c a x) a b x

/-- Taking connected sums of framed diagrams with `a i` along the circles `i` of a list gives the
same result for any rearrangement of the list. -/
theorem Space.Completed.foldr_connectedSum_perm (a : Fin k → Space.Completed R 1)
    {l₁ l₂ : List (Fin k)} (h : l₁.Perm l₂) (x : Space.Completed R k) :
    l₁.foldr (fun i y => Space.Completed.connectedSum i (a i) y) x
      = l₂.foldr (fun i y => Space.Completed.connectedSum i (a i) y) x :=
  h.foldr_eq'
    (fun i _ j _ z => Space.Completed.connectedSum_connectedSum_comm j i (a j) (a i) z) x

end ChordDiagram

end
