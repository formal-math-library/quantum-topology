/-
Orientation reversal of bordisms: involutivity, equivalence, gluing and disjoint union.
-/
import Canon.Bordism.Reverse
import Canon.Bordism.Gluing
import Canon.Bordism.DisjointUnion
import Canon.Lemmas.Bordism.GluingSwap
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Orientation reversal of bordisms

Reversing the orientation is an involution on closed oriented manifolds and on collared bordisms.
On bordisms it respects the equivalence of bordisms, commutes with the disjoint union, and
exchanges the two factors of a gluing, so it induces a contravariant involution of the bordism
category which is the identity on objects.

## Main results

* `BordismB.reverse_reverse`: `W.reverse.reverse = W`.
* `BordismB.Equiv.reverse`: equivalent bordisms have equivalent reverses.
* `BordismB.IsGluing.reverse`: a gluing of `W₁` and `W₂` is, with the orientation reversed, a
  gluing of `W₂.reverse` and `W₁.reverse`.
* `BordismB.reverse_sum`: `(W.sum W').reverse = W.reverse.sum W'.reverse`.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace BordismB

variable {m : ℕ}

namespace ClosedOrientedManifold

@[simp]
theorem reverse_carrier (M : ClosedOrientedManifold m) : M.reverse.carrier = M.carrier := rfl

@[simp]
theorem reverse_orientation (M : ClosedOrientedManifold m) :
    M.reverse.orientation = -M.orientation := rfl

/-- Reversing the orientation of a closed oriented manifold twice gives it back. -/
@[simp]
theorem reverse_reverse (M : ClosedOrientedManifold m) : M.reverse.reverse = M := by
  cases M
  dsimp only [reverse]
  congr 1
  exact Manifold.Orientation.neg_neg _

/-- A nonempty closed oriented manifold is not equal to its reverse. -/
theorem reverse_ne_self (M : ClosedOrientedManifold m) [Nonempty M.carrier] : M.reverse ≠ M := by
  obtain ⟨x⟩ := ‹Nonempty M.carrier›
  intro h
  have h1 : ∀ N : ClosedOrientedManifold m, N = M → ∀ o : Manifold.Orientation (𝓡 m) M.carrier,
      HEq N.orientation o → o = M.orientation := by
    rintro N rfl o ho
    exact (eq_of_heq ho).symm
  have h2 : -M.orientation = M.orientation := h1 M.reverse h (-M.orientation) HEq.rfl
  have h3 : -M.orientation.toFun x = M.orientation.toFun x := congrArg (fun o => o.toFun x) h2
  exact Module.Ray.ne_neg_self _ h3.symm

/-- The reverse of a disjoint union is the disjoint union of the reverses. -/
theorem reverse_sum (M N : ClosedOrientedManifold m) :
    (M.sum N).reverse = M.reverse.sum N.reverse := by
  dsimp only [reverse, sum]
  congr 1
  exact Manifold.Orientation.neg_sum _ _

end ClosedOrientedManifold

variable {M N P M' N' : ClosedOrientedManifold m}

@[simp]
theorem reverse_carrier (W : BordismB M N) : W.reverse.carrier = W.carrier := rfl

@[simp]
theorem reverse_orientation (W : BordismB M N) : W.reverse.orientation = -W.orientation := rfl

@[simp]
theorem reverse_inCollar (W : BordismB M N) : W.reverse.inCollar = W.outCollar := rfl

@[simp]
theorem reverse_outCollar (W : BordismB M N) : W.reverse.outCollar = W.inCollar := rfl

/-- Reversing the orientation of a bordism twice gives it back. -/
@[simp]
theorem reverse_reverse (W : BordismB M N) : W.reverse.reverse = W := by
  cases W
  dsimp only [reverse]
  congr 1
  exact Manifold.Orientation.neg_neg _

/-- Equivalent bordisms have equivalent reverses: the same diffeomorphism serves. -/
theorem Equiv.reverse {W W' : BordismB M N} (h : W.Equiv W') : W.reverse.Equiv W'.reverse := by
  obtain ⟨ψ, hψ, hin, hout⟩ := h
  exact ⟨ψ, Manifold.Orientation.preserves_neg_neg_iff.2 hψ, hout, hin⟩

/-- Two bordisms are equivalent exactly when their reverses are. -/
theorem reverse_equiv_reverse_iff {W W' : BordismB M N} :
    W.reverse.Equiv W'.reverse ↔ W.Equiv W' :=
  ⟨fun h => by simpa using h.reverse, Equiv.reverse⟩

/-- The reverse of a disjoint union of bordisms is the disjoint union of the reverses. -/
theorem reverse_sum (W : BordismB M N) (W' : BordismB M' N') :
    (W.sum W').reverse = W.reverse.sum W'.reverse := by
  dsimp only [reverse, sum]
  congr 1
  exact Manifold.Orientation.neg_sum _ _

/-- A gluing of `W₁` and `W₂` along `N`, read with the orientation reversed, is a gluing of the
reversed bordisms in the opposite order, by the same two maps. -/
theorem IsGluing.reverse {W₁ : BordismB M N} {W₂ : BordismB N P} {X : BordismB M P}
    {j₁ : W₁.carrier → X.carrier} {j₂ : W₂.carrier → X.carrier} (h : IsGluing W₁ W₂ X j₁ j₂) :
    IsGluing W₂.reverse W₁.reverse X.reverse j₂ j₁ :=
  IsGluing.mk (W₁ := W₂.reverse) (W₂ := W₁.reverse) (X := X.reverse)
    h.continuous_right h.continuous_left h.injective_right h.injective_left
    ((Set.union_comm _ _).trans h.range_union) h.eq_iff_swap
    (fun w hw => h.isLocalDiffeomorphAt_right w hw)
    (fun w hw => Manifold.Orientation.preservesAt_neg_neg_iff.2 (h.preservesAt_right w hw))
    (fun w hw => h.isLocalDiffeomorphAt_left w hw)
    (fun w hw => Manifold.Orientation.preservesAt_neg_neg_iff.2 (h.preservesAt_left w hw))
    h.isLocalDiffeomorphAt_bicollar_swap h.exists_outCollar h.exists_inCollar

end BordismB
