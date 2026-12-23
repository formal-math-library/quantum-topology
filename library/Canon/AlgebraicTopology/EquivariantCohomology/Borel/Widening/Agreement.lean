import Canon.AlgebraicTopology.EquivariantCohomology.Borel

universe u

open CategoryTheory

namespace BorelOrbitAgreement

open Action

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The action on the orbit of the module `Canon.AlgebraicTopology.EquivariantCohomology.Borel`
is left translation of left cosets: `g` sends the coset `xH` to `(gx)H`.
Catalogue: ht-def-finite-g-cw-complex. -/
theorem orbit_ρ_mk (H : Subgroup G) (g x : G) :
    TopCat.Hom.hom ((orbit G H).ρ g) (QuotientGroup.mk x : G ⧸ H) =
      (QuotientGroup.mk (g * x) : G ⧸ H) :=
  rfl

/-- The action `G × G/H → G/H` on the orbit of the module
`Canon.AlgebraicTopology.EquivariantCohomology.Borel` is jointly continuous, for every subgroup
`H`, closed or not; `Action TopCat G` itself records only the continuity of each `g`.
Catalogue: ht-def-finite-g-cw-complex. -/
theorem continuous_orbit_action (H : Subgroup G) :
    Continuous fun p : G × (orbit G H).V => TopCat.Hom.hom ((orbit G H).ρ p.1) p.2 :=
  continuous_smul (M := G) (X := G ⧸ H)

/-- The orbit `G/H` of the module `Canon.AlgebraicTopology.EquivariantCohomology.Borel` is a
`T₁` space exactly when `H` is closed: the definition admits every subgroup, and a non-closed one
gives an orbit whose points are not closed.
Catalogue: ht-def-finite-g-cw-complex. -/
theorem t1Space_orbit_iff (H : Subgroup G) :
    T1Space (orbit G H).V ↔ IsClosed (H : Set G) :=
  QuotientGroup.t1Space_iff

/-- Every cell orbit `G/H` of a finite `G`-CW complex of the module
`Canon.AlgebraicTopology.EquivariantCohomology.Borel` is a `T₁` space: the complex carries the
closedness of each isotropy subgroup.
Catalogue: ht-def-finite-g-cw-complex. -/
theorem FiniteCellComplex.t1Space_orbit_isotropy {X : Action TopCat.{u} G}
    (C : FiniteCellComplex X) (i : Fin C.cells) :
    T1Space (orbit G (C.isotropy i)).V :=
  (t1Space_orbit_iff (C.isotropy i)).mpr (C.isClosed_isotropy i)

end BorelOrbitAgreement
