import Canon.Jacobi.SupportLift
import Canon.Lemmas.Jacobi.SupportConnSum

/-!
# The connected sum of chord diagrams along distinguished components

Le, Murakami and Ohtsuki take two supports `X` and `X'` with distinguished components `C` and
`C'`, all the components of `X` being circles, and join a chord diagram on `X` to a chord diagram
on `X'`: a small arc without univalent vertices is removed from `C` and from `C'`, and what is
left of `C` is glued into `C'` in the place of the removed arc, the orientations being compatible.
The result is a chord diagram on the support made of the other components of `X`, the other
components of `X'` and the new component, and its class does not depend on the two arcs.

## Main definitions

* `Jacobi.SupportSpace.connSumAlong k closed' c c'`: the connected sum along the components `c`
  and `c'`, as a bilinear map on the spaces of chord diagrams.
-/

noncomputable section

namespace Jacobi

namespace SupportSpace

open ListedDiagram

variable (k : Type*) [CommRing k] [Invertible (2 : k)] {X X' : Type} [DecidableEq X']

/-- The connected sum of chord diagrams along distinguished components: for a support `X` all of
whose components are circles, with a chosen component `c`, and a support `X'` with a chosen
component `c'` (a circle when `closed' c'` is true, an interval otherwise), the bilinear map
`A(X) × A(X') → A(X'')` that sends the classes of two chord diagrams `D` and `D'` to the class of
the diagram obtained by removing from `c` and from `c'` an arc without univalent vertices and
gluing what is left of `c` into `c'` in the place of the removed arc, with compatible
orientations. Its dashed graph consists of the two dashed graphs side by side. The support `X''`
is made of the components of `X` other than `c`, which stay circles, and of the components of
`X'`, where `c'` now stands for the new component; along it the univalent vertices that `D` had
on `c` are met one after the other, in their order, and those that `D'` had on `c'` in theirs.

See more: le-murakami-ohtsuki p.5
See more: le-murakami-universal-vk p.4
See more: le-murakami-ohtsuki p.5
Convention: `c` is cut where its list of univalent vertices starts and inserted into `c'` before the first univalent vertex of `D'`; by STU and since `X` has only circles the class depends on neither arc, which is why the map exists; 2 is invertible in the ring, where the source has the complex numbers; any sets of labels. -/
def connSumAlong (closed' : X' → Bool) (c : X) (c' : X') :
    SupportSpace k (fun _ : X => true) →ₗ[k] SupportSpace k closed' →ₗ[k]
      SupportSpace k (Sum.elim (fun _ : {x : X // x ≠ c} => true) closed') :=
  lift
    (fun D => lift (fun D' => of k _ (D.connSumAlong c D' c'))
      (fun _ _ h => of_connSumAlong_iso_right closed' c c' D h)
      (fun D' v _ _ hij => of_connSumAlong_swapSlots_right c c' D D' v hij)
      (fun D' _ _ hvw hD => of_connSumAlong_ihx_right c c' D D' hvw hD)
      (fun D' _ _ _ _ _ hpq hl => of_connSumAlong_stu_right c c' D D' hpq hl))
    (fun _ _ h => hom_ext fun D' => by
      rw [lift_of, lift_of]
      exact of_connSumAlong_iso_left closed' c c' h D')
    (fun D v _ _ hij => hom_ext fun D' => by
      rw [LinearMap.neg_apply, lift_of, lift_of]
      exact of_connSumAlong_swapSlots_left c c' D D' v hij)
    (fun D _ _ hvw hD => hom_ext fun D' => by
      rw [LinearMap.sub_apply, lift_of, lift_of, lift_of]
      exact of_connSumAlong_ihx_left c c' D D' hvw hD)
    (fun D _ _ _ _ _ hpq hl => hom_ext fun D' => by
      rw [LinearMap.sub_apply, lift_of, lift_of, lift_of]
      exact of_connSumAlong_stu_left c c' D D' hpq hl)

end SupportSpace

end Jacobi

end
