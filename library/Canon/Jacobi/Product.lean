import Canon.Jacobi.UnionAt
import Canon.Jacobi.TangleLift
import Canon.Lemmas.Jacobi.Product

/-!
# Products on the spaces of Jacobi diagrams

Open diagrams act on diagrams with a free colour by disjoint union, and closed diagrams act on
diagrams with a component of the skeleton, an interval or a circle, by connected sum along that
component. For diagrams on one site these are the products of the spaces of open and of closed
diagrams.
-/

noncomputable section

namespace Jacobi

namespace TangleDiagram

/-- The empty diagram on the sites `S`: no vertices, no legs. -/
def empty (S : Type) : TangleDiagram S where
  V := Empty
  L := Empty
  graph :=
    { pair := Equiv.refl _
      pair_pair := fun _ => rfl
      pair_ne := fun x => by rcases x with ⟨v, _⟩ | l <;> contradiction }
  legs := fun _ => []
  legs_nodup := fun _ => List.nodup_nil
  legs_disjoint := fun _ _ _ => List.disjoint_nil_left _
  legs_cover := fun l => l.elim
  linked_leg := fun v => v.elim

end TangleDiagram

namespace TangleSpace

open TangleDiagram

variable (k : Type*) [CommRing k] [Invertible (2 : k)] {S : Type} [DecidableEq S]
  (κ : S → SiteKind)

/-- The linear map that places a fixed diagram `D` with legs on one site next to the diagrams with
legs on the sites `S`, at the site `s`: the class of `E` goes to the class of the product of `D`
and `E`. -/
def unionAtRight (s : S) (D : TangleDiagram Unit) : TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  lift (fun E => of k κ (unionAt s D E))
    (fun _ _ h => of_unionAt_iso_right s D h)
    (fun E v _ _ hij => of_unionAt_swapSlots_right s D E v hij)
    (fun E _ _ hD hvw => of_unionAt_ihx_right s D E hD hvw)
    (fun E _ _ _ _ _ hpq ht hl => of_unionAt_stu_right s D E hpq ht hl)
    (fun E _ _ ht hℓ => sum_of_unionAt_fuse_right s D E ht hℓ)

/-- Identified open diagrams are placed in the same way at a free colour. -/
theorem unionAtRight_eq_of_iso_asterisk (s : S)
    (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) {D D' : TangleDiagram Unit}
    (h : TangleDiagram.Iso (fun _ : Unit => SiteKind.asterisk) D D') :
    unionAtRight k κ s D' = unionAtRight k κ s D :=
  hom_ext fun E => by
    rw [unionAtRight, unionAtRight, lift_of, lift_of]
    exact of_unionAt_iso_left_of_asterisk s E h hs

/-- Identified closed diagrams are placed in the same way on a component of the skeleton. -/
theorem unionAtRight_eq_of_iso_circle (s : S)
    (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) {D D' : TangleDiagram Unit}
    (h : TangleDiagram.Iso (fun _ : Unit => SiteKind.circle) D D') :
    unionAtRight k κ s D' = unionAtRight k κ s D :=
  hom_ext fun E => by
    rw [unionAtRight, unionAtRight, lift_of, lift_of]
    exact of_unionAt_iso_left_of_circle s E h hs

/-- Placing a diagram respects the AS relation in the diagram that is placed. -/
theorem unionAtRight_swapSlots (s : S) (D : TangleDiagram Unit) (v : D.V) {i j : Fin 3}
    (hij : i ≠ j) : unionAtRight k κ s (D.swapSlots v i j) = -unionAtRight k κ s D :=
  hom_ext fun E => by
    rw [LinearMap.neg_apply, unionAtRight, unionAtRight, lift_of, lift_of]
    exact of_unionAt_swapSlots_left s D E v hij

/-- Placing a diagram respects the IHX relation in the diagram that is placed. -/
theorem unionAtRight_ihx (s : S) (D : TangleDiagram Unit) {v w : D.V}
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hvw : v ≠ w) :
    unionAtRight k κ s D = unionAtRight k κ s (D.ihxSwap v w 1 hD (by decide))
      + unionAtRight k κ s (D.ihxSwap v w 2 hD (by decide)) :=
  hom_ext fun E => by
    rw [LinearMap.add_apply, unionAtRight, unionAtRight, unionAtRight, lift_of, lift_of, lift_of]
    exact of_unionAt_ihx_left s D E hD hvw

/-- Placing a diagram on a component of the skeleton respects the STU relation in the diagram
that is placed. -/
theorem unionAtRight_stu (s : S) (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle)
    (D : TangleDiagram Unit) {t : Unit} {l₁ l₂ : List D.L} {p q : D.L} (hpq : p ≠ q)
    (hl : D.legs t = l₁ ++ p :: q :: l₂) :
    unionAtRight k κ s (D.fuse p q hpq)
      = unionAtRight k κ s D - unionAtRight k κ s (D.permLegs (Equiv.swap p q)) :=
  hom_ext fun E => by
    rw [LinearMap.sub_apply, unionAtRight, unionAtRight, unionAtRight, lift_of, lift_of, lift_of]
    exact of_unionAt_stu_left s D E hpq hs hl

/-- The action of open diagrams on the diagrams with legs on the sites `S`, by disjoint union at
a free colour `s`: the classes of an open diagram `D` and of a diagram `E` go to the class of the
diagram whose graph is the disjoint union of the two graphs, the legs of `D` being added to the
legs of colour `s`. For open diagrams (one colour) this is the product of the space `B`.

See more: cdm-vassiliev-book p.159, cdm-vassiliev-book p.144 -/
def union (s : S) (hs : κ s = SiteKind.asterisk ∨ κ s = SiteKind.circledAsterisk) :
    OpenSpace k →ₗ[k] TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  lift (unionAtRight k κ s)
    (fun _ _ h => unionAtRight_eq_of_iso_asterisk k κ s hs h)
    (fun D v _ _ hij => unionAtRight_swapSlots k κ s D v hij)
    (fun D _ _ hD hvw => unionAtRight_ihx k κ s D hD hvw)
    (fun _ _ _ _ _ _ _ ht _ => absurd ht (by simp))
    (fun _ _ _ ht _ => absurd ht (by simp))

/-- The action of closed diagrams on the diagrams with legs on the sites `S`, by connected sum
along a component `s` of the skeleton, an interval or a circle: the classes of a closed diagram
`D` and of a diagram `E` go to the class of the diagram whose graph is the disjoint union of the
two graphs, the Wilson loop of `D` being cut at one place and inserted into the component `s`, so
that the legs of `D`, in their order, stand together on `s`. For closed diagrams (one circle)
this is the product of the space `C`.

See more: cdm-vassiliev-book p.159, cdm-vassiliev-book p.137

Convention: the legs of the first diagram stand before those of the second on the component; the class depends neither on the place where its Wilson loop is cut nor on the place of insertion. On an interval the acting algebra, diagrams on an interval, is taken as the closed diagrams. -/
def connSum (s : S) (hs : κ s = SiteKind.interval ∨ κ s = SiteKind.circle) :
    ClosedSpace k →ₗ[k] TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  lift (unionAtRight k κ s)
    (fun _ _ h => unionAtRight_eq_of_iso_circle k κ s hs h)
    (fun D v _ _ hij => unionAtRight_swapSlots k κ s D v hij)
    (fun D _ _ hD hvw => unionAtRight_ihx k κ s D hD hvw)
    (fun D _ _ _ _ _ hpq _ hl => unionAtRight_stu k κ s hs D hpq hl)
    (fun _ _ _ ht _ => absurd ht (by simp))

end TangleSpace

end Jacobi
