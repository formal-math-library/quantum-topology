import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.GInnerProductSpace
import Canon.AlgebraicTopology.Spectrum.Equivariant.Diagram.GSpace
import Canon.AlgebraicTopology.Spectrum.Orthogonal.SemifreeSmash

/-!
# Semifree orthogonal spectra

For an orthogonal representation `V` of a topological group `G`, evaluation at `V` sends an
orthogonal spectrum to a based `G`-space. Its left adjoint sends a based `G`-space `A` to the
semifree spectrum `O(V, -) ∧_G A`.

## Main definitions

* `OrthogonalSpectrum.semifree V`: the functor `A ↦ O(V, -) ∧_G A`.
* `OrthogonalSpectrum.semifreeMk V x a`: the point `x ∧ a` of a value of the functor.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace OrthogonalSpectrum

open OrthogonalEmbeddingSpace

variable {G : Type} [Group G] [TopologicalSpace G] (V : GInnerProductSpace.{0, 0} G)

/-- The inner product space underlying a representation, as an index of orthogonal spectra. -/
abbrev repIndex : LinearIsometryEquivCat.{0} := ⟨V.carrier⟩

variable (G) in
/-- A based `G`-space with continuous action, regarded as a based object of `Action TopCat G`. -/
def basedAction : ContAction.Based G ⥤ Under (𝟙_ (Action TopCat.{0} G)) where
  obj A := Under.mk (Y := A.right.obj)
    { hom := TopCat.ofHom (ContinuousMap.const _ (ContAction.Based.pt A))
      comm := fun g => TopCat.ext fun _ => ConcreteCategory.congr_hom (A.hom.hom.comm g) PUnit.unit }
  map α := Under.homMk α.right.hom
    (Action.Hom.ext (TopCat.ext fun _ => ConcreteCategory.congr_hom
      (congrArg (fun f => f.hom.hom) (Under.w α)) PUnit.unit))

/-- Let `G` be a group with a topology, for instance a compact Lie group, and `V` a finite-dimensional
orthogonal representation of `G`. The semifree orthogonal spectrum functor `F_{G,V}` sends a based
`G`-space `A` to the orthogonal spectrum with value `O(V, W) ∧_G A` at an inner product space `W`,
functorial in `W` by composition in `O`; here `O(V, W)` is the Thom space of the bundle of pairs
of an isometric embedding `φ : V → W` and a vector orthogonal to `φ(V)`, and `G` acts on it
through `V`.

See more: schwede-global-homotopy-theory p.378
See more: schwede-global-homotopy-theory p.379
See more: schwede-global-homotopy-theory p.378
Convention: `G` is any group with a topology (compactness, smoothness and continuity of the multiplication are not needed); spaces are topological spaces in the lowest universe, smash products carry the quotient topology, and orthogonal spectra are coordinate free. -/
def semifree : ContAction.Based G ⥤ CoordinateFreeOrthogonalSpectrum.{0} :=
  basedAction G ⋙ semifreeSmashFunctor (V := repIndex V) V.act

/-- The point `x ∧ a` of the value `O(V, W) ∧_G A` of a semifree spectrum. -/
def semifreeMk {A : ContAction.Based G} {W : LinearIsometryEquivCat.{0}}
    (x : OrthogonalEmbeddingSpace V.carrier W.carrier) (a : A.right.obj.V) :
    ((semifree V).obj A).X W :=
  Quot.mk _ (x, a)

end OrthogonalSpectrum

end
