import Canon.Jacobi.JoinDiagram
import Canon.Jacobi.StackDiagram
import Canon.Jacobi.TangleLift
import Canon.Lemmas.Jacobi.Join
import Canon.Lemmas.Jacobi.Stack

/-!
# The stacking product of Jacobi diagrams on strands

Jacobi diagrams on a skeleton of strands are multiplied by putting one diagram after the other
along the strands. This is the product of the algebra of diagrams for string links. It is a case
of the pairing of the spaces of diagrams on two skeletons with values in the space of diagrams on
a concatenation of the two, in which the legs on a component are those on its pieces, one piece
after the other.
-/

noncomputable section

namespace Jacobi

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)

/-- The linear map that places a fixed diagram `D` before the diagrams on the same sites: the
class of `E` goes to the class of `D` followed by `E`. -/
def stackRight (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk)
    (D : TangleDiagram S) : TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  lift (fun E => of k κ (D.stack E))
    (fun _ _ h => of_iso (iso_stack_right D h fun t => by rcases hκ t with h | h <;> simp [h]))
    (fun E v _ _ hij => of_stack_swapSlots_right D E v hij)
    (fun E _ _ hD hvw => of_stack_ihx_right D E hD hvw)
    (fun E _ _ _ _ _ hpq ht hl => of_stack_stu_right D E hpq ht hl)
    (fun _ s _ ht _ => absurd ht (by rcases hκ s with h | h <;> simp [h]))

/-- The multiplication of the algebra of Jacobi diagrams on a skeleton `X` of strands, as for
string links: every strand runs from a point of the top boundary to the point below it, so that
`X ∘ X = X` and diagrams on `X` can be stacked. The classes of two diagrams `D` and `E` go to the
class of the diagram whose graph is the disjoint union of the two graphs and on every strand of
which the legs of `D`, in their order, are followed by the legs of `E`, in their order.

The strands may be accompanied by free colours without link relations, as in the spaces of mixed
diagrams; on a colour the legs have no order and the two sets of legs are simply united. For `n`
strands and no colour this is the product of closed Jacobi diagrams for string links on `n`
strands. A skeleton that cannot be concatenated with itself to the same skeleton has no such
product; the pairing of two different skeletons is `Jacobi.TangleSpace.compose`.

See more: cdm-vassiliev-book p.158

Convention: the skeleton `X` is a family of strands, each from a top point down to the bottom point below it, so `X ∘ X = X`; the first factor is on top, its legs come first along each strand. As a generalisation sites may also be free colours without link relations, where the product is disjoint union. -/
def stack (hκ : ∀ s, κ s = SiteKind.interval ∨ κ s = SiteKind.asterisk) :
    TangleSpace k κ →ₗ[k] TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  lift (stackRight k κ hκ)
    (fun D D' h => hom_ext fun E => by
      rw [stackRight, stackRight, lift_of, lift_of]
      exact of_iso (iso_stack_left E h fun t => by rcases hκ t with h | h <;> simp [h]))
    (fun D v i j hij => hom_ext fun E => by
      rw [LinearMap.neg_apply, stackRight, stackRight, lift_of, lift_of]
      exact of_stack_swapSlots_left D E v hij)
    (fun D v w hD hvw => hom_ext fun E => by
      rw [LinearMap.add_apply, stackRight, stackRight, stackRight, lift_of, lift_of, lift_of]
      exact of_stack_ihx_left D E hD hvw)
    (fun D _ _ _ _ _ hpq ht hl => hom_ext fun E => by
      rw [LinearMap.sub_apply, stackRight, stackRight, stackRight, lift_of, lift_of, lift_of]
      exact of_stack_stu_left D E hpq ht hl)
    (fun _ s _ ht _ => absurd ht (by rcases hκ s with h | h <;> simp [h]))

/-- The linear map that places a fixed diagram `D` on one skeleton beside the diagrams on another
skeleton: the class of `E` goes to the class of `D` beside `E`. -/
def besideRight {S₁ S₂ : Type} (κ₁ : S₁ → SiteKind) (κ₂ : S₂ → SiteKind)
    (h₂ : ∀ s, κ₂ s ≠ SiteKind.circledAsterisk) (D : TangleDiagram S₁) :
    TangleSpace k κ₂ →ₗ[k] TangleSpace k (Sum.elim κ₁ κ₂) :=
  lift (fun E => of k (Sum.elim κ₁ κ₂) (D.beside E))
    (fun _ _ h => of_iso (iso_beside_right D h))
    (fun E v _ _ hij => of_beside_swapSlots_right D E v hij)
    (fun E _ _ hD hvw => of_beside_ihx_right D E hD hvw)
    (fun E _ _ _ _ _ hpq ht hl => of_beside_stu_right D E hpq ht hl)
    (fun _ s _ ht _ => absurd ht (h₂ s))

/-- Placing diagrams on two skeletons side by side: the classes of `D` and `E` go to the class of
the diagram on the disjoint union of the two skeletons whose graph is the disjoint union of the
two graphs, with the legs of `D` on the components of the first skeleton and the legs of `E` on
those of the second. -/
def beside {S₁ S₂ : Type} (κ₁ : S₁ → SiteKind) (κ₂ : S₂ → SiteKind)
    (h₁ : ∀ s, κ₁ s ≠ SiteKind.circledAsterisk) (h₂ : ∀ s, κ₂ s ≠ SiteKind.circledAsterisk) :
    TangleSpace k κ₁ →ₗ[k] TangleSpace k κ₂ →ₗ[k] TangleSpace k (Sum.elim κ₁ κ₂) :=
  lift (besideRight k κ₁ κ₂ h₂)
    (fun D D' h => hom_ext fun E => by
      rw [besideRight, besideRight, lift_of, lift_of]
      exact of_iso (iso_beside_left E h))
    (fun D v i j hij => hom_ext fun E => by
      rw [LinearMap.neg_apply, besideRight, besideRight, lift_of, lift_of]
      exact of_beside_swapSlots_left D E v hij)
    (fun D v w hD hvw => hom_ext fun E => by
      rw [LinearMap.add_apply, besideRight, besideRight, besideRight, lift_of, lift_of, lift_of]
      exact of_beside_ihx_left D E hD hvw)
    (fun D _ _ _ _ _ hpq ht hl => hom_ext fun E => by
      rw [LinearMap.sub_apply, besideRight, besideRight, besideRight, lift_of, lift_of, lift_of]
      exact of_beside_stu_left D E hpq ht hl)
    (fun _ s _ ht _ => absurd ht (h₁ s))

/-- Joining the pieces of a skeleton: for a skeleton with components `s` of the kinds `κ`, cut
into the pieces `c s` of the kinds `κT`, the class of a diagram `D` on the pieces goes to the
class of the diagram with the same graph on the skeleton, in which the legs on a component are
those on its pieces, piece after piece. -/
def join {T S : Type} (κT : T → SiteKind) (κ : S → SiteKind) (c : S → List T)
    (hc : IsJoining κT κ c) : TangleSpace k κT →ₗ[k] TangleSpace k κ :=
  lift (fun D => of k κ (D.join c hc.toIsCutting))
    (fun _ _ h => of_iso (h.join hc))
    (fun D v _ _ hij => of_join_swapSlots D hc.toIsCutting v hij)
    (fun D _ _ hD hvw => of_join_ihx D hc.toIsCutting hD hvw)
    (fun D _ _ _ _ _ hpq _ hl => of_join_stu D hc hpq hl)
    (fun _ t _ ht _ => absurd ht (hc.ne_circledAsterisk t))

/-- The pairing of the spaces of Jacobi diagrams on two skeletons `X₁` and `X₂` with values in the
space of diagrams on a concatenation `X₁ ∘ X₂` of the two, obtained by putting one diagram on top
of the other. The concatenation is given by its components: `c s` lists the components of `X₁`
and of `X₂` of which the component `s` is made, in the order in which they follow each other along
`s`; two pieces that follow each other are glued at a bottom end of `X₁` and a top end of `X₂`, so
they come in turn from `X₁` and from `X₂`. The classes of two diagrams `D` and `E` go to the class
of the diagram whose graph is the disjoint union of the two graphs and in which the legs on a
component `s` are the legs of `D` and of `E` on the pieces of `s`, piece after piece, each piece
with its legs in their order. When `X₁ = X₂ = X` is a skeleton of strands and every strand is the
strand of `X₁` followed by that of `X₂`, this is the stacking product `Jacobi.TangleSpace.stack`.

See more: cdm-vassiliev-book p.158
See more: cdm-vassiliev-book p.158

Convention: `X₁ ∘ X₂` is given by its components, each with the list of its pieces along its orientation: a circle of `X₁` or `X₂`, or intervals in turn from `X₁` and `X₂`, two that follow each other being glued at a bottom end of `X₁` and a top end of `X₂`. -/
def compose {S₁ S₂ S : Type} (κ₁ : S₁ → SiteKind) (κ₂ : S₂ → SiteKind) (κ : S → SiteKind)
    (c : S → List (S₁ ⊕ S₂)) (hc : IsConcatenation κ₁ κ₂ κ c) :
    TangleSpace k κ₁ →ₗ[k] TangleSpace k κ₂ →ₗ[k] TangleSpace k κ :=
  (beside k κ₁ κ₂ hc.left_ne hc.right_ne).compr₂ (join k (Sum.elim κ₁ κ₂) κ c hc.toIsJoining)

end TangleSpace

end Jacobi

end
