/-
The notions of the splitting of the link-homotopy group of string links.
-/
import Canon.Knot.DiscStringLink.HomotopyClass
import Canon.Knot.DiscStringLink.Meridian
import Canon.GroupTheory.ReducedFreeGroup
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Iterated semidirect products of reduced free groups and the class of a string

## Main definitions

* `DiscStringLink.IsLastStringClass γ c`: `c` is the class of the last string of `γ` in the disc
  punctured at the other points.
* `IsIteratedReducedFreeSemidirect n G`: `G` is an iterated semidirect product of the reduced
  free groups on fewer than `n` generators.
-/

open Set unitInterval

noncomputable section

namespace DiscStringLink

variable {n : ℕ}

/-- The element `c` is the homotopy class of the last string of `γ` in the complement of the
others, which are vertical: that complement is the punctured disc times the interval, and the loop
made of the string and the vertical segment down projects to the string, projected to the disc.

See more: Habegger–Lin 1990, §1
See more: cdm-vassiliev-book p.378
Convention: the class is kept in π₁ of the punctured disc, free on the meridians, before any quotient: link homotopy divides it to RF(n), n-equivalence in cdm to a nilpotent quotient; the opposite group makes the first factor the first loop run. -/
def IsLastStringClass {p : Fin (n + 1) ↪ openDisc} (γ : DiscStringLink p)
    {b : puncturedDisc fun j : Fin n => (p j.castSucc : ℂ)}
    (c : (FundamentalGroup (puncturedDisc fun j : Fin n => (p j.castSucc : ℂ)) b)ᵐᵒᵖ) : Prop :=
  (∀ j : Fin n, γ.IsStraight j.castSucc) ∧
    ∃ l : Path b b, (∀ t : I, (l t : ℂ) = (γ.strand (Fin.last n) t : ℂ)) ∧
      c = MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))

end DiscStringLink

/-- `G` is an iterated semidirect product `RF(n-1) ⋊ (RF(n-2) ⋊ ⋯ ⋊ RF(1))` of reduced free
groups, each acted on by the product of the smaller ones: for `n = 0` it is trivial, and for
`n + 1` it is isomorphic to a semidirect product of `RF(n)` by such a product for `n`.  As
`RF(0)` is trivial, for `n = 1` it is trivial.

See more: Habegger–Lin 1990, §1
Convention: this is the splitting of string links up to link homotopy, so the factors are Milnor's reduced free groups and there is no nilpotency degree (n-equivalence has F_k/γ_(n+1) instead); actions are existentially quantified; RF(k) is on `Fin k`; G need only be a monoid. -/
def IsIteratedReducedFreeSemidirect : ℕ → ∀ (G : Type) [Monoid G], Prop
  | 0, G, _ => Subsingleton G
  | m + 1, G, _ => ∃ (Q : Type) (_ : Group Q) (φ : Q →* MulAut (ReducedFreeGroup (Fin m))),
      IsIteratedReducedFreeSemidirect m Q ∧
        Nonempty (G ≃* SemidirectProduct (ReducedFreeGroup (Fin m)) Q φ)
