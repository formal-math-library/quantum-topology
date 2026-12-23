import Canon.Bordism.TQFT
import Canon.DefectTQFT.Orbifold.OrbifoldDatum
import Canon.DefectTQFT.Orbifold.Sum

/-!
# Orbifold theories

A decoration of the triangulated closed manifolds and bordisms by labels `A` makes their duals
objects and morphisms of the category of decorated bordisms.  A closed theory is the `A`-orbifold
of a defect theory `Z` when the labels decorate all triangulations and each of its state spaces is
identified, through every triangulation, with the image of the value of `Z` on the decorated
cylinder, compatibly with changes of triangulation, with bordisms, and with disjoint unions.

## Main definitions

* `DefectTQFT.OrbifoldLabels.Decoration`: the decorated duals as objects and bordisms.
* `DefectTQFT.IsOrbifoldTheory`: the closed orbifold theory, up to the identifications.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped Manifold

noncomputable section

namespace DefectTQFT

universe u w

variable {m : ℕ}

variable {D : DefectData.{u} (m + 1)}

/-- A decoration of all triangulations by the labels `A`: to every ordered triangulation `τ` of
a closed manifold it assigns the object `Σ^{τ,A}`, whose complex is the decorated dual of `τ`, and
to every triangulated bordism `t` the bordism `M^{t,A}` between the objects of its ends, whose
complex is the decorated dual of `t` and in which the ends sit by the maps of barycentres.  To
have one says that these duals are objects and bordisms.  The definition takes labels alone and
asserts no such thing of them: that the labels of an orbifold datum have one is a clause of the
theorem on orbifold theories.  An orbifold datum has one
(`DefectTQFT.OrbifoldDatum.nonempty_decoration`).

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.49
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.47
Convention: the complexes and end maps are prescribed, so a decoration is unique; objects and bordisms are those of the defect bordism category, so their strata have neighbourhoods allowed by the data. -/
structure OrbifoldLabels.Decoration (A : OrbifoldLabels D) where
  /-- The object `Σ^{τ,A}`: the decorated dual of an ordered triangulation of a closed manifold. -/
  obj : ∀ {X : BordismB.ClosedOrientedManifold m}, OrderedTriangulation X → DefectObj D
  /-- Its complex is the decorated dual. -/
  obj_complex : ∀ {X : BordismB.ClosedOrientedManifold m} (τ : OrderedTriangulation X),
    (obj τ).complex = A.dualObjectComplex τ
  /-- The bordism `M^{t,A}`: the decorated dual of a triangulated bordism, from the dual of the
  triangulation of its source to that of its target. -/
  bordism : ∀ {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
    {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y},
    BordismTriangulation W τ₁ τ₂ → DefectBordism (obj τ₁) (obj τ₂)
  /-- Its complex is the decorated dual. -/
  bordism_complex : ∀ {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
    {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
    (t : BordismTriangulation W τ₁ τ₂), (bordism t).complex = A.dualBordismComplex t
  /-- The source sits in it by the map of barycentres. -/
  bordism_inMap : ∀ {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
    {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
    (t : BordismTriangulation W τ₁ τ₂),
    (bordism t).inMap = OrbifoldLabels.endBarycentre t.inVertex
  /-- The target sits in it by the map of barycentres. -/
  bordism_outMap : ∀ {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
    {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
    (t : BordismTriangulation W τ₁ τ₂),
    (bordism t).outMap = OrbifoldLabels.endBarycentre t.outVertex

variable {A : OrbifoldLabels D}

/-- The renumbering, in a triangulation of a disjoint union, of the barycentres of the two parts,
which stand at even and at odd numbers. -/
def sumBarycentre {X Y S : BordismB.ClosedOrientedManifold m} {τ₁ : OrderedTriangulation X}
    {τ₂ : OrderedTriangulation Y} {τ : OrderedTriangulation S}
    (f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices)
    (f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices) (v : ℕ) : ℕ :=
  if v % 2 = 0 then OrbifoldLabels.endBarycentre f₁ (v / 2)
  else OrbifoldLabels.endBarycentre f₂ (v / 2)

variable {k : Type w} [Field k] {Z : DefectObj D ⥤ ModuleCat.{w} k} [Z.Braided]

/-- For an orbifold datum `A` of the defect theory `Z`, the closed theory `T` is an `A`-orbifold
of `Z`.  Every such theory is that of the source: its state spaces are the limits over the decorated
triangulations, and it acts on a bordism `M` by the vector of `M` bent out of the empty manifold
(`DefectTQFT.IsOrbifoldTheory.exists_limit_and_vector`).  The conditions are that the decorated
duals `Σ^{τ,A}` and `M^{t,A}` are objects and bordisms, which are then unique, and that there are
maps `ι τ` from the state space of each closed manifold to the value of `Z` on each of its decorated
triangulations which
* are injective with image that of the decorated cylinder from `τ` to `τ`,
* for two triangulations differ by the decorated cylinder between them,
* carry the map of `T` on a bordism to that of `Z` on each of its decorated triangulations,
* carry the unit of `T` to that of `Z`, and
* carry the product of `T` on a disjoint union to that of `Z`, with the vertices renumbered.

See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.49
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.50
See more: carqueville-runkel-schaumann-orbifolds-defect-tqft p.51
Convention: the limit over triangulations is the compatible injections onto cylinder images; a bordism acts by its own decorated duals, not bent out of the empty manifold; the clauses are asked of the triangulations there are, and that these always exist, and such a theory too, is the theorem. -/
def IsOrbifoldTheory (A : OrbifoldDatum Z) (T : BordismB.TQFT m (ModuleCat.{w} k)) : Prop :=
  letI := T.laxBraided
  ∃ (Δ : A.toOrbifoldLabels.Decoration)
    (ι : ∀ {X : BordismB.ClosedOrientedManifold m} (τ : OrderedTriangulation X),
      T.obj X ⟶ Z.obj (Δ.obj τ)),
    (∀ {X : BordismB.ClosedOrientedManifold m} {τ : OrderedTriangulation X} (W : BordismB X X)
      (t : BordismTriangulation W τ τ), BordismB.Hom.mk W = 𝟙 X →
      Function.Injective (ι τ).hom ∧
        LinearMap.range (ι τ).hom = LinearMap.range (Z.map (Δ.bordism t).toHom).hom) ∧
    (∀ {X : BordismB.ClosedOrientedManifold m} {τ τ' : OrderedTriangulation X}
      (W : BordismB X X) (t : BordismTriangulation W τ τ'), BordismB.Hom.mk W = 𝟙 X →
      ι τ ≫ Z.map (Δ.bordism t).toHom = ι τ') ∧
    (∀ {X Y : BordismB.ClosedOrientedManifold m} {W : BordismB X Y}
      {τ₁ : OrderedTriangulation X} {τ₂ : OrderedTriangulation Y}
      (t : BordismTriangulation W τ₁ τ₂),
      T.map (BordismB.Hom.mk W) ≫ ι τ₂ = ι τ₁ ≫ Z.map (Δ.bordism t).toHom) ∧
    (∀ τ : OrderedTriangulation (𝟙_ (BordismB.ClosedOrientedManifold m)),
      ∃ h : 𝟙_ (DefectObj D) = Δ.obj τ,
        ε T.toFunctor ≫ ι τ = ε Z ≫ Z.map (eqToHom h)) ∧
    ∀ {X Y : BordismB.ClosedOrientedManifold m} {τ₁ : OrderedTriangulation X}
      {τ₂ : OrderedTriangulation Y} {τ : OrderedTriangulation (X ⊗ Y)}
      (f₁ : Fin τ₁.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices)
      (f₂ : Fin τ₂.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices),
      τ.IsSum τ₁ τ₂ f₁ f₂ →
      ∃ (hf : Set.InjOn (sumBarycentre f₁ f₂) (Δ.obj τ₁ ⊗ Δ.obj τ₂).complex.vertices)
        (hN : (Δ.obj τ).complex = (Δ.obj τ₁ ⊗ Δ.obj τ₂).complex.map (sumBarycentre f₁ f₂)),
        μ T.toFunctor X Y ≫ ι τ =
          (ι τ₁ ⊗ₘ ι τ₂) ≫ μ Z _ _ ≫ Z.map (DefectObj.renameHom (sumBarycentre f₁ f₂) hf hN)

end DefectTQFT

end
