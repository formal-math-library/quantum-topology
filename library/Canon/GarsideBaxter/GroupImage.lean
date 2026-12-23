import Canon.FockGoncharov.HigherTeichmuller.FramingActions

/-!
# The group acting on framed local systems

The mapping classes, the Weyl groups at the punctures and the outer automorphisms of `PGL_m` act
on the moduli space of framed `PGL_m` local systems of a decorated surface.  An element of the
product of the three groups is applied here in a fixed order, as a mapping class permutes the
punctures and the involution conjugates the Weyl groups by their longest elements.

## Main definition

* `GarsideBaxter.IsGroupImage`: a framed local system is the image of another under an element of
  the product.
-/

open FockGoncharov

namespace GarsideBaxter

universe u v

variable {K : Type v} [Field K] {m : ℕ} {M : Type u} [TopologicalSpace M] {P : Finset M}

/-- `L'` is an image of the framed local system `L` under the element `(h, w, dual)` of the
product `Γ_S × W ^ n × Out(PGL_m)`: a homeomorphism `h` that preserves the marked points, a
permutation at every puncture, and whether to dualise.  The three actions are applied in that
order: `h` transports `L`, `w` changes the flags at the punctures, and the involution dualises.

See more: goncharov-shen-donaldson-thomas-trasnsformations p.3
Convention: h stands for a mapping class (isotopic h give isomorphic images), maybe reversing orientation; M may be any space; other orders give the same maps, w carried along by h, conjugated by w₀ under *; Out(PGL_m) = powers of *, trivial for m = 2; an image is a representative, not a class. -/
def IsGroupImage (h : M ≃ₜ M) (hh : ∀ x, h x ∈ P ↔ x ∈ P) (w : P → Equiv.Perm (Fin m))
    (dual : Bool) (L L' : FramedLocalSystem K m P) : Prop :=
  ∃ L₁, IsWeylImage w (L.pushforward h hh) L₁ ∧
    if dual then IsDualSystem L₁ L' else L' = L₁

end GarsideBaxter
