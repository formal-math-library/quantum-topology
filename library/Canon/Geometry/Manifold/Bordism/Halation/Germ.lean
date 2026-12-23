import Canon.Geometry.Manifold.Bordism.Halation

/-!
# Germs of smooth maps along an embedded manifold

For an embedding `e` of `X` into the interior of `Y`, the copresheaf of the pro-manifold of
neighbourhoods of `X` in `Y` consists of the germs along `X` of smooth maps defined near `X`.
A map between two such pro-manifolds is the germ of a smooth map between neighbourhoods, and the
derivative of that map at the points of `X` compares the normal spaces of the two embeddings.

## Main definitions

* `SmoothManifoldCat.InteriorEmbedding.toHom`: the smooth map of an embedding.
* `SmoothManifoldCat.InteriorEmbedding.germ`: the germ along `X` of a smooth map on a
  neighbourhood.
* `SmoothManifoldCat.InteriorEmbedding.IsInducedBy`: a map of pro-manifolds of neighbourhoods is
  induced by a smooth map.
* `SmoothManifoldCat.InteriorEmbedding.CarriesCoorientation`: a smooth map carries one
  coorientation to another.
-/

open CategoryTheory Limits Opposite Manifold Module TopologicalSpace
open scoped ContDiff Topology

noncomputable section

/-- The inclusion of the open submanifold on `U` into `Y`, a smooth map. -/
def SmoothManifoldCat.inclusion (Y : SmoothManifoldCat) (U : Opens Y.M) : Y.ofOpens U ⟶ Y :=
  ⟨Subtype.val, (contMDiff_subtype_val (I := Y.I) : ContMDiff Y.I Y.I ∞ (Subtype.val : U → Y.M))⟩

namespace SmoothManifoldCat.InteriorEmbedding

variable {X Y Y' : SmoothManifoldCat}

/-- The smooth map that an embedding of `X` into the interior of `Y` is. -/
def toHom (e : X.InteriorEmbedding Y) : X ⟶ Y :=
  ⟨e.toFun, e.isSmoothEmbedding.contMDiff⟩

/-- The interior of `Y`, the largest of the neighbourhoods of `X` in `Y` that make up the
pro-manifold of an embedding of `X` into the interior of `Y`. -/
def interiorNbhd (e : X.InteriorEmbedding Y) : e.NbhdIndex :=
  ⟨⟨Y.I.interior Y.M, Y.I.isOpen_interior (n := ∞)
    (by simp only [ne_eq, WithTop.coe_eq_zero, ENat.top_ne_zero, not_false_eq_true])⟩,
    e.range_subset_interior, le_rfl⟩

/-- The germ along `X` of a smooth map `g` defined on a neighbourhood `U` of `X` in `Y`: the class
of `g` in the copresheaf of the pro-manifold of neighbourhoods, where two maps have one class
exactly when they agree on a smaller neighbourhood. -/
def germ (e : X.InteriorEmbedding Y) (U : e.NbhdIndex) {Z : SmoothManifoldCat}
    (g : Y.ofOpens U.1 ⟶ Z) : e.nbhd.copresheaf.obj Z :=
  (colimit.ι (e.nbhd.diagram.op ⋙ coyoneda) (op U)).app Z g

/-- The map of pro-manifolds `ψ`, from the neighbourhoods of `X` in `Y` to those of `X` in `Y'`,
*is induced by* the smooth map `g` from a neighbourhood `U` of `X` in `Y` to `Y'`: on copresheaves
`ψ` carries the germ of the inclusion of the interior of `Y'` to the germ of `g`. A map of these
pro-manifolds is induced by a smooth map on some neighbourhood, and that map is determined up to
shrinking the neighbourhood. -/
def IsInducedBy (e : X.InteriorEmbedding Y) (e' : X.InteriorEmbedding Y') (ψ : e.nbhd ⟶ e'.nbhd)
    (U : e.NbhdIndex) (g : Y.ofOpens U.1 ⟶ Y') : Prop :=
  ψ.hom.unop.app Y' (e'.germ e'.interiorNbhd (Y'.inclusion e'.interiorNbhd.1)) = e.germ U g

/-- The smooth map `g`, from a neighbourhood `U` of `X` in `Y` to `Y'`, *carries* the
coorientation `c` of `X` in `Y` to the coorientation `c'` of `X` in `Y'`: at every point of `X`,
whenever the derivative of `g` takes a frame of the normal space in `Y` to a frame of the normal
space in `Y'`, vector by vector, the first frame is positive for `c` exactly when the second is
positive for `c'`. -/
def CarriesCoorientation (e : X.InteriorEmbedding Y) (e' : X.InteriorEmbedding Y')
    (U : e.NbhdIndex) (g : Y.ofOpens U.1 ⟶ Y') (c : e.Coorientation)
    (c' : e'.Coorientation) : Prop :=
  ∀ (x : X.M) (b : Basis (Fin e.codim) ℝ (e.normalSpace x))
    (b' : Basis (Fin e'.codim) ℝ (e'.normalSpace x)),
    (∀ (i : Fin e.codim) (j : Fin e'.codim), i.val = j.val →
      ∃ v : TangentSpace Y.I (e.toFun x), b i = Submodule.Quotient.mk v ∧
        b' j = Submodule.Quotient.mk
          (mfderiv Y.I Y'.I g.1 ⟨e.toFun x, U.2.1 ⟨x, rfl⟩⟩ v)) →
      (b.orientation = c.orientation x ↔ b'.orientation = c'.orientation x)

end SmoothManifoldCat.InteriorEmbedding

end
