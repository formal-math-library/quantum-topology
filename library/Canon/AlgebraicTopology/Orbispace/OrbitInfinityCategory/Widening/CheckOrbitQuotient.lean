import Canon.AlgebraicTopology.Orbispace.OrbitInfinityCategory

universe u

open CategoryTheory

namespace OrbitAgreement

variable (G : Type u) [Group G] [TopologicalSpace G] [ContinuousMul G]

/-- The coset space `G ⧸ H` of a closed subgroup `H`, with the quotient topology and `G` acting
by left translation `g · xH = gxH`, as a space with a continuous `G`-action.
Catalogue: qt-def-orbit-infinity-category-of-a-compact-lie-group. -/
noncomputable def quotientObj (H : ClosedSubgroup G) : ContAction TopCat.{u} G :=
  ⟨⟨TopCat.of (G ⧸ H.toSubgroup),
    { toFun g := TopCat.ofHom ⟨(g • ·), continuous_const_smul g⟩
      map_one' := TopCat.ext fun x => one_smul G x
      map_mul' g g' := TopCat.ext fun x => mul_smul g g' x }⟩,
    ⟨show Continuous fun q : G × (G ⧸ H.toSubgroup) => q.1 • q.2 by fun_prop⟩⟩

/-- The action of `G` on the coset space is left translation: `g` sends `xH` to `gxH`.
Catalogue: qt-def-orbit-infinity-category-of-a-compact-lie-group. -/
theorem quotientObj_act (H : ClosedSubgroup G) (g : G) (x : G ⧸ H.toSubgroup) :
    ((quotientObj G H).obj.ρ g).hom x = g • x :=
  rfl

/-- The orbit `G/H × ∗` is isomorphic, as a `G`-space, to the coset space `G ⧸ H` with left
translation; the underlying homeomorphism is `(xH, ∗) ↦ xH`.
Catalogue: qt-def-orbit-infinity-category-of-a-compact-lie-group. -/
noncomputable def orbitIsoQuotient (H : ClosedSubgroup G) :
    ContAction.orbit G H ≅ quotientObj G H :=
  ObjectProperty.isoMk _
    (Action.mkIso (TopCat.isoOfHomeo (Homeomorph.prodPUnit (G ⧸ H.toSubgroup)))
      fun _ => rfl)

/-- The isomorphism `orbit G H ≅ G ⧸ H` forgets the point: its underlying map is
`Homeomorph.prodPUnit`, `(xH, ∗) ↦ xH`.
Catalogue: qt-def-orbit-infinity-category-of-a-compact-lie-group. -/
theorem orbitIsoQuotient_hom_apply (H : ClosedSubgroup G)
    (p : (ContAction.orbit G H).obj.V) :
    (orbitIsoQuotient G H).hom.hom.hom p = Homeomorph.prodPUnit (G ⧸ H.toSubgroup) p :=
  rfl

/-- The inverse of the isomorphism `orbit G H ≅ G ⧸ H` sends the coset `xH` to `(xH, ∗)`.
Catalogue: qt-def-orbit-infinity-category-of-a-compact-lie-group. -/
theorem orbitIsoQuotient_inv_apply (H : ClosedSubgroup G) (x : G ⧸ H.toSubgroup) :
    (orbitIsoQuotient G H).inv.hom.hom x = (x, PUnit.unit) :=
  rfl

/-- Left translation commutes with the isomorphism `orbit G H ≅ G ⧸ H`: the coset of
`g • (xH, ∗)` is `gxH`.
Catalogue: qt-def-orbit-infinity-category-of-a-compact-lie-group. -/
theorem orbitIsoQuotient_hom_smul (H : ClosedSubgroup G) (g x : G) :
    (orbitIsoQuotient G H).hom.hom.hom
        (((ContAction.orbit G H).obj.ρ g).hom ((x : G ⧸ H.toSubgroup), PUnit.unit)) =
      ((g * x : G) : G ⧸ H.toSubgroup) :=
  rfl

end OrbitAgreement
