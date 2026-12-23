import Canon.Lemmas.FurtherNotions.BorelBundle.TorusProjection
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup
import Canon.StatementNotions.InducedBundle

/-!
# The maps between the stacks of bundles of a Borel subgroup, its torus and the group

Let `B` be a Borel subgroup of a connected reductive group `G`, with maximal torus `T` and unipotent
radical `N`. Extension of the structure group along `T → G`, `B → G` and `B → B/N ≅ T` gives maps
between the stacks of bundles on a scheme. The fibre of `Bun_B → Bun_T` at a `T`-torsor `F` is
`Bun_{N,F}`, and it maps to `Bun_G`.

## Main definitions

* `FurtherNotions.BorelBundle.torusToGroup`: the map `Bun_T → Bun_G`.
* `FurtherNotions.BorelBundle.borelToGroup`: the map `Bun_B → Bun_G`.
* `FurtherNotions.BorelBundle.borelToTorus`: the map `Bun_B → Bun_T`.
* `FurtherNotions.BorelBundle.fixedTorusToGroup`: the map `Bun_{N,F} → Bun_G`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra

namespace FurtherNotions.BorelBundle

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]

instance isMonHom_borelInclusion (P : BorelTorus k H X) : IsMonHom P.borelInclusion :=
  BorelTorus.isMonHom_algHomEquivSpec (Bialgebra.Quotient.mkBialgHom (R := k) P.borel)

instance finiteType_torus : Algebra.FiniteType k (AddMonoidAlgebra k X) :=
  have := AddGroup.fg_iff_addMonoid_fg.mp (Module.Finite.iff_addGroup_fg.mp ‹Module.Finite ℤ X›)
  inferInstance

variable [Algebra.FiniteType k H] (P : BorelTorus k H X) (C : Over (Spec (CommRingCat.of k)))

/-- The map `Bun_T → Bun_G` of stacks of bundles on `C` induced by the inclusion of a maximal torus.

See more: standard notion (extension of the structure group) -/
def torusToGroup :
    Bun C ((Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver (Spec (CommRingCat.of k))) ⥤
      Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) :=
  StatementNotions.inducedBundle C (P.torusInclusion ≫ P.borelInclusion)

/-- The map `Bun_B → Bun_G` of stacks of bundles on `C` induced by the inclusion of a Borel
subgroup.

See more: standard notion (extension of the structure group) -/
def borelToGroup :
    Bun C ((Spec (CommRingCat.of (H ⧸ P.borel))).asOver (Spec (CommRingCat.of k))) ⥤
      Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) :=
  StatementNotions.inducedBundle C P.borelInclusion

/-- The projection `B → B/N ≅ T` of a Borel subgroup of a connected reductive group to its maximal
torus: the homomorphism that is the identity on `T` and trivial on the unipotent radical `N`. -/
def torusProjection [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) :
    P.borelGroup ⟶ P.torusGroup :=
  (existsUnique_torusProjection hG P).choose

instance isMonHom_torusProjection [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hG : IsReductive k H) : IsMonHom (torusProjection P hG) :=
  (existsUnique_torusProjection hG P).choose_spec.1.1

/-- The map `Bun_B → Bun_T` of stacks of bundles on `C` induced by the projection `B → B/N ≅ T` of a
Borel subgroup of a connected reductive group to its maximal torus. Here `C` may be any scheme; in
the source it is a smooth complete curve.

See more: glc-i-construction-functor p.10 -/
def borelToTorus [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) :
    Bun C ((Spec (CommRingCat.of (H ⧸ P.borel))).asOver (Spec (CommRingCat.of k))) ⥤
      Bun C ((Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver (Spec (CommRingCat.of k))) :=
  StatementNotions.inducedBundle C (torusProjection P hG)

/-- The map `Bun_{N,F} → Bun_G` from the fibre of `Bun_B → Bun_T` at a `T`-torsor `F`: a `B`-torsor
with an identification of its induced `T`-torsor with `F` goes to its induced `G`-torsor. Here `G`
may be any affine group of finite type with a Borel subgroup and `C` any scheme, over any
algebraically closed field; in the source `G` is reductive, `C` is a smooth complete curve and the
characteristic is zero.

See more: glc-i-construction-functor p.10 -/
def fixedTorusToGroup (F : SchemeTorsor
      ((Spec (CommRingCat.of (AddMonoidAlgebra k X))).asOver (Spec (CommRingCat.of k))) C) :
    P.BunFixedTorus C F ⥤ Bun C ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) :=
  BorelTorus.BunFixedTorus.toBun ⋙ borelToGroup P C

end FurtherNotions.BorelBundle

end
