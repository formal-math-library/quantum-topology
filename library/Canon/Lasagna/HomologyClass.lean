/-
The homology class of a lasagna filling.
-/
import Canon.AlgebraicTopology.RelativeHomology
import Canon.AlgebraicTopology.SingularChainComplex
import Canon.AlgebraicTopology.SingularChainComplex.Homology
import Canon.Lasagna.SkeinModule
import Canon.Manifold.FundamentalCycle

/-!
# Homology classes of lasagna fillings

A filling of `W` has a class in the homology `H₂(W, L; ℤ)` relative to its boundary link `L`: that
of the chain made of its oriented surface and, in each input ball, of a chain bounding the rest,
the cone on the link.  When `L` is empty the class lies in `H₂(W; ℤ)`.

## Main definitions

* `Lasagna.OrientedFramedLink.empty I M`: the empty link.
* `Lasagna.Filling.HasRelativeClass F x`: the filling `F` represents `x ∈ H₂(W, L; ℤ)`.
* `Lasagna.Filling.HasClass F x`: the filling `F` represents `x ∈ H₂(W; ℤ)`, for the empty link.
* `Lasagna.SkeinModule.classPiece o A x`: the span of the fillings that represent `x`.
-/

open scoped Manifold ContDiff
open CategoryTheory Simplicial Opposite AlgebraicTopology Module

noncomputable section

namespace Lasagna

universe v w

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]

/-- The empty oriented framed link of a Hausdorff smooth manifold: the link without components,
which has no tangent vectors and no framing vectors. It is the only link without points
(`Lasagna.OrientedFramedLink.eq_empty_iff_carrier_eq_empty`).

See more: mww-invariants-4-manifolds p.27
Convention: the empty link is a link, with no components. -/
def OrientedFramedLink.empty (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] : OrientedFramedLink I M where
  tangents := ∅
  framing := ∅
  exists_parametrization' := ⟨0,
    { toFun := Fin.elim0
      contMDiff' := fun i => i.elim0
      periodic' := fun i => i.elim0
      mfderiv_ne_zero' := fun i => i.elim0
      injective' := fun i => i.elim0 },
    Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    (Set.eq_empty_iff_forall_notMem.2 fun _ h => h.choose.elim0).symm,
    (Set.eq_empty_iff_forall_notMem.2 fun _ h => h.choose.elim0).symm⟩

variable {I : ModelWithCorners ℝ E H} {W : Type} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {o : Manifold.Orientation I W}

/-- A singular 2-chain of `W`, as a finite combination of simplices, in the singular chain
complex. -/
def complexChain (z : singularChain W 2) : (singularChainComplexB ℤ W).X 2 :=
  Finsupp.linearCombination ℤ
    (fun σ => singularChainComplexB.ofSimplex ℤ 2 (TopCat.toSSetObjEquiv (TopCat.of W) (op ⦋2⦌) σ))
    z

/-- The class in `H₂(W, B; ℤ)` of a singular 2-chain of `W` with boundary in `B`. -/
def relativeClass (B : Set W) (z : singularChain W 2) :
    relativeHomology ℤ (Set.univ : Set W) B (Set.subset_univ B) 2 :=
  cycleClass ℤ (relativeChainComplex ℤ Set.univ B (Set.subset_univ B)) 2
    (((toRelativeChainComplex ℤ Set.univ B (Set.subset_univ B)).f 2).hom
      (((singularChainMap ℤ (⟨fun w => ⟨w, trivial⟩, by fun_prop⟩ :
        C(W, (Set.univ : Set W)))).f 2).hom (complexChain z)))

variable {ι : Type} [Finite ι] {L : ι → SphereLink} {bd : OrientedFramedLink I W}

/-- Some **chain of the filling** `F` has the property `P`.  A chain of `F` is the image of a
fundamental cycle of its oriented surface plus some chain carried by the input balls.

The orientation of the parametrisation of the surface is the one that gives the positive bases of
`F.surface`. -/
def Filling.ExistsChain (F : Filling o bd L) (P : singularChain W 2 → Prop) : Prop :=
  ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S)
    (_ : CompactSpace S) (_ : ChartedSpace (EuclideanHalfSpace 2) S)
    (_ : IsManifold (𝓡∂ 2) ∞ S) (oS : Manifold.Orientation (𝓡∂ 2) S) (j : C(S, W))
    (z : singularChain S 2) (c : singularChain W 2),
    ContMDiff (𝓡∂ 2) I ∞ j ∧ Function.Injective j ∧ Set.range j = F.surface.carrier ∧
    (∀ s, ∀ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oS.toFun s) →
      ((⟨j s, mfderiv (𝓡∂ 2) I j s (b 0)⟩ : TangentBundle I W),
        (⟨j s, mfderiv (𝓡∂ 2) I j s (b 1)⟩ : TangentBundle I W)) ∈ F.surface.frames) ∧
    Manifold.IsFundamentalCycle oS z ∧
    c ∈ singularChainsIn W (⋃ i, (F.ball i).image) 2 ∧
    P (Finsupp.lmapDomain ℤ ℤ ((TopCat.toSSet.map (TopCat.ofHom j)).app (op ⦋2⦌)) z + c)

/-- The filling `F` of `W` with boundary link `bd` represents `x ∈ H₂(W, bd; ℤ)`: some chain of
the filling has its boundary on the link and is of class `x`.

See more: ren-willis-khovanov-homology-exotic p.13
See more: sullivan-zhang-kirby-belts-categorified p.22
Convention: integral singular homology; chains in the balls instead of chosen cones. -/
def Filling.HasRelativeClass (F : Filling o bd L)
    (x : relativeHomology ℤ (Set.univ : Set W) bd.carrier (Set.subset_univ _) 2) : Prop :=
  F.ExistsChain fun y => singularChainBoundary W 2 y ∈ singularChainsIn W bd.carrier 1 ∧
    x = relativeClass bd.carrier y

/-- The filling `F` of `W` with empty boundary link represents `x ∈ H₂(W; ℤ)`: some chain of the
filling is a cycle of class `x`.  Every filling represents exactly one class
(`Lasagna.Filling.existsUnique_hasClass`).  Inserting a filling of a ball does not change the class
(`Lasagna.Filling.hasClass_iff_of_isInsertion`).  This is the case `L = ∅` of
`Lasagna.Filling.HasRelativeClass`, read in `H₂(W; ℤ) = H₂(W, ∅; ℤ)`.  The two agree by
`Lasagna.Filling.hasClass_iff_hasRelativeClass`.

Since balls are contractible, any chain in the balls with the right boundary will do; the cones on
the links from interior points are such chains.

See more: sullivan-zhang-kirby-belts-categorified p.22
See more: ren-willis-khovanov-homology-exotic p.13
Convention: integral singular homology; chains in the balls instead of chosen cones; the boundary link is empty, where the torsor `H₂^L(W)` of the source is `H₂(W; ℤ)`. -/
def Filling.HasClass (F : Filling o (OrientedFramedLink.empty I W) L)
    (x : (singularHomologyB ℤ 2).obj (TopCat.of W)) : Prop :=
  F.ExistsChain fun y => singularChainBoundary W 2 y = 0 ∧
    x = cycleClass ℤ (singularChainComplexB ℤ W) 2 (complexChain y)

variable {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N) (o)

/-- The summand `S₀(W; x)` of the skein lasagna module with empty boundary link at a class
`x ∈ H₂(W; ℤ)`: the span of the classes of the fillings that represent `x`. A labelled filling that
is not zero lies in the summand of its class and in no other
(`Lasagna.SkeinModule.mk_mem_classPiece`). The module is the direct sum of the parts of all classes
and bidegrees: `Lasagna.SkeinModule.iSupIndep_classPiece_inf_gradedPiece`,
`Lasagna.SkeinModule.iSup_classPiece_inf_gradedPiece`.

See more: sullivan-zhang-kirby-belts-categorified p.25
See more: sullivan-zhang-kirby-belts-categorified p.22
Convention: p.25's `S₀(W; ∅, α)`: the boundary link is empty, so p.22's torsor `H₂^L(W)` of homological levels is `H₂(W; ℤ)` itself; the trigraded piece at `(x, i, j)` is the meet with `SkeinModule.gradedPiece` at `(i, j)`. -/
def SkeinModule.classPiece (x : (singularHomologyB ℤ 2).obj (TopCat.of W)) :
    Submodule R (SkeinModule A o (OrientedFramedLink.empty I W)) :=
  Submodule.span R (SkeinModule.mk '' {F | F.filling.HasClass x})

end Lasagna

end
