import Canon.AlgebraicTopology.Spectrum.ChangeOfUniverse.Equivariant

universe w u v

namespace CoordinateFree.GPrespectrum

open OnePoint

variable {G : Type w} [Group G] [TopologicalSpace G]
  {U : Type u} [NormedAddCommGroup U] [InnerProductSpace ℝ U] {𝒰 : GUniverse G U}

/-- The adjoint structure maps of a `G`-prespectrum are equivariant at finite points: for
`b = g a` in `W - V`, `î_{V,W}(g x)(b) = g (î_{V,W}(x)(a))`.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
theorem adjointStructureMap_act (X : GPrespectrum.{w, u, v} 𝒰) (V W : 𝒰.indexingSet)
    (h : V.1 ≤ W.1) (g : G) (x : X.space V) (a b : ↥(W.1 ⊓ V.1ᗮ))
    (hb : (b : U) = 𝒰.act g a) :
    (X.adjointStructureMap V W h (X.act V g x)).1 (OnePoint.some b) =
      X.act W g ((X.adjointStructureMap V W h x).1 (OnePoint.some a)) :=
  X.structureMap_act V W h g x a b hb

/-- The adjoint structure maps of a `G`-prespectrum are equivariant at `∞`:
`î_{V,W}(g x)(∞) = g (î_{V,W}(x)(∞))`, both sides being the basepoint of `X_W`.
Catalogue: ht-def-g-spectrum-indexed-on-a-universe. -/
theorem adjointStructureMap_act_infty (X : GPrespectrum.{w, u, v} 𝒰) (V W : 𝒰.indexingSet)
    (h : V.1 ≤ W.1) (g : G) (x : X.space V) :
    (X.adjointStructureMap V W h (X.act V g x)).1 ∞ =
      X.act W g ((X.adjointStructureMap V W h x).1 ∞) :=
  (X.adjointStructureMap V W h (X.act V g x)).2.trans ((X.act_base W g).symm.trans
    (congrArg (X.act W g) (X.adjointStructureMap V W h x).2.symm))

end CoordinateFree.GPrespectrum
