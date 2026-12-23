/-
The vector spaces of the theory vanish together with the value of the 3-sphere.
-/
import Canon.Lemmas.WRT.PointStateSpace.Basic
import Canon.Lemmas.WRT.PointStateSpace.Empty
import Canon.Lemmas.WRT.PointStateSpaceEmpty

/-!
# Vector spaces at the roots of unity where `η` vanishes

The number `η` is the value of the 3-sphere.  Where it vanishes, the theory of Blanchet, Habegger,
Masbaum and Vogel has the value zero on every closed 3-manifold with a point, and the vector space
of every surface with a point vanishes.

## Main result

* `ComparisonTheorems.QuantumRepresentation.subsingleton_stateSpace`.
-/

open WRT

namespace ComparisonTheorems.QuantumRepresentation

/-- Where `η` vanishes, so does the vector space of every surface with a point. -/
theorem subsingleton_stateSpace {p : ℕ} {A : ℂˣ} (hη : eta p A = 0) (S : BordismB.ExtendedSurface)
    [Nonempty S.surface.carrier] : Subsingleton (StateSpace p A S) := by
  obtain ⟨ε, -⟩ := PointStateSpace.exists_linearEquiv_stateSpace (p := p) (A := A) S
  have h : (LinearMap.id : PointStateSpace p A (BandedPoints.empty S) →ₗ[ℂ] _) = 0 :=
    PointStateSpace.hom_ext fun M =>
      have : Nonempty M.2.1.toBordismB.carrier :=
        ⟨M.2.1.toBordismB.outEnd (Classical.arbitrary S.surface.carrier)⟩
      PointStateSpace.mk_eq_zero_of_nonempty M hη
  exact ε.toEquiv.subsingleton_congr.2
    (subsingleton_of_forall_eq 0 fun x => LinearMap.congr_fun h x)

end ComparisonTheorems.QuantumRepresentation
