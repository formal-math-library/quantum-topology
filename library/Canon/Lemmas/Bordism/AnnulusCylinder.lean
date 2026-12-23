/-
Bordisms whose underlying space is an annulus are determined by their ends.
-/
import Canon.Bordism.Bend
import Canon.Lemmas.Bordism.ConnectedClassification
import Canon.Lemmas.Bordism.Cylinder
import Canon.Lemmas.Bordism.GenusAnnulus

/-!
# Annuli are cylinders

Two two-dimensional bordisms between the same one-manifolds whose underlying spaces are both
homeomorphic to the annulus `Circle × [0, 1]` are equivalent.  In particular a bordism from the
circle to the circle whose space is an annulus is equivalent to the cylinder over the circle,
whatever its collars are.

The proof bends the incoming end to the outgoing side (`BordismB.bendIn`).  This changes neither
the space nor the orientation, so the bent bordisms are connected of genus zero
(`BordismB.genus_eq_zero_of_homeomorph_annulus`) with empty incoming end, and these are classified
by their genus (`BordismB.equiv_of_genus_eq`).  An equivalence of the bent bordisms is an
equivalence of the bordisms themselves, since the out-collar of a bent bordism is made of the two
collars.

## Main results

* `BordismB.equiv_of_bendIn_equiv`: bordisms whose bent forms are equivalent are equivalent.
* `BordismB.equiv_of_homeomorph_annulus`: two bordisms between the same ends whose spaces are
  annuli are equivalent.
* `BordismB.homeomorphCylinderCircle`: the space of the cylinder over the circle is the annulus.
* `BordismB.equiv_cylinder_of_homeomorph_annulus`: a bordism from the circle to the circle whose
  space is an annulus is equivalent to the cylinder over the circle.
-/

open scoped Manifold ContDiff

noncomputable section

namespace BordismB

variable {m : ℕ} {M N : ClosedOrientedManifold m}

/-- Two bordisms from `M` to `N` are equivalent as soon as the bordisms from the empty manifold
to `N ⊔ M̄` obtained by bending their incoming ends are: the out-collar of a bent bordism consists
of the two collars of the bordism, so a diffeomorphism which respects the former respects the
latter. -/
theorem equiv_of_bendIn_equiv {W W' : BordismB M N} (h : W.bendIn.Equiv W'.bendIn) :
    W.Equiv W' := by
  obtain ⟨ψ, hψ, -, ε, hε, hout⟩ := h
  refine ⟨ψ, hψ, ⟨ε, hε, fun p hp => ?_⟩, ⟨ε, hε, fun p hp => ?_⟩⟩
  · exact hout (p.1, Sum.inr p.2) hp
  · exact hout (p.1, Sum.inl p.2) hp

/-- **Annuli with the same ends are equivalent.**  Two two-dimensional bordisms from `M` to `N`
whose underlying spaces are homeomorphic to the annulus `Circle × [0, 1]` are equivalent: there is
an orientation-preserving diffeomorphism between them which respects the collars of the two
ends. -/
theorem equiv_of_homeomorph_annulus {M N : ClosedOrientedManifold 1} (W W' : BordismB M N)
    (e : W.carrier ≃ₜ Circle × unitInterval) (e' : W'.carrier ≃ₜ Circle × unitInterval) :
    W.Equiv W' := by
  have hc : ConnectedSpace W.bendIn.carrier := connectedSpace_of_homeomorph_annulus W.bendIn e
  have hc' : ConnectedSpace W'.bendIn.carrier := connectedSpace_of_homeomorph_annulus W'.bendIn e'
  refine equiv_of_bendIn_equiv (equiv_of_genus_eq W.bendIn W'.bendIn fun c c' => ?_)
  rw [genus_eq_zero_of_homeomorph_annulus W.bendIn e c,
    genus_eq_zero_of_homeomorph_annulus W'.bendIn e' c']

/-- The space of the cylinder over the circle is the annulus `Circle × [0, 1]`. -/
def homeomorphCylinderCircle : (cylinder circle).carrier ≃ₜ Circle × unitInterval :=
  (cylinderDiffeomorph circle).toHomeomorph.trans (Homeomorph.prodComm _ _)

/-- **Recognition of the cylinder over the circle.**  A two-dimensional bordism from the circle to
the circle whose underlying space is homeomorphic to the annulus `Circle × [0, 1]` is equivalent
to the cylinder over the circle, whatever its collars are. -/
theorem equiv_cylinder_of_homeomorph_annulus (X : BordismB circle circle)
    (e : X.carrier ≃ₜ Circle × unitInterval) : X.Equiv (cylinder circle) :=
  equiv_of_homeomorph_annulus X (cylinder circle) e homeomorphCylinderCircle

end BordismB
