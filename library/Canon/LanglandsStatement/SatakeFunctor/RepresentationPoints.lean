import Canon.ClassicalLanglands.MarkedPoints
import Canon.InfinityCat.CorrespondenceFamily
import Canon.Lemmas.InfinityCat.ElementsOver
import Canon.LanglandsStatement.CentralTwist
import Canon.LanglandsStatement.SatakeFunctor.ChainNode
import Canon.LanglandsStatement.SatakeFunctor.ClusterTuple

/-!
# Bundles on the formal neighbourhoods of tuples, over the operations

For an operation of the factorisation operad a point over an animated algebra `A` is a tuple `x`
of points of `X` over `(π₀ A)_red`, labelled by the output and disjoint across its clusters, with
a map to a prestack `W` from the de Rham stack, relative to `A`, of the formal neighbourhood of
`x` if the output is of Hecke kind; over a base output it is just the tuple.  A part of an
operation sees fewer labels, and points over it restrict.  For `W = pt/G` these
are the spaces of bundles on which representations live.

## Main definitions

* `LanglandsStatement.operationTuples X`: the tuples over the operations.
* `LanglandsStatement.operationIncidence X`: their incidences.
* `LanglandsStatement.representationPoints X W`: the spaces, with
  `LanglandsStatement.representationPoints.toOperation` and `toAlgebras`.
* `LanglandsStatement.representationTwist X m τ`: their twist by a local system.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- An operation with an algebra. -/
abbrev OperationWithAlgebra (k : Type u) [Field k] : Type (u + 1) :=
  FactorisationOperation.{u + 1} × CommAlgCat.{u} k

/-- The tuples of an operation over an algebra. -/
abbrev OperationTuple (p : OperationWithAlgebra k) : Type u :=
  {x : (FactorisationOperation.colour p.1).Label → (testScheme p.2 ⟶ X) //
    IsClusterDisjoint X (FactorisationOperation.colour p.1) x}

/-- A tuple restricted to a part and moved along a map of algebras. -/
def OperationTuple.map {p p' : OperationWithAlgebra k} (f : p ⟶ p') (x : OperationTuple X p) :
    OperationTuple X p' :=
  ⟨fun i => (algSpec (CommRingCat.of k)).map f.2.op ≫ x.1 (FactorisationOperation.labelMap f.1 i),
    fun i j h => by
      simpa using (x.2 (FactorisationOperation.labelMap f.1 i)
        (FactorisationOperation.labelMap f.1 j)
          (fun h' => h (f.1.post.reflects _ _ _ i j h'))).restrict
            ((algSpec (CommRingCat.of k)).map f.2.op).left⟩

variable {X} in
/-- An identity restricts nothing. -/
theorem OperationTuple.map_id {p : OperationWithAlgebra k} (x : OperationTuple X p) :
    OperationTuple.map X (𝟙 p) x = x := by
  refine Subtype.ext (funext fun i => ?_)
  change (algSpec _).map (𝟙 p.2).op ≫ x.1 i = x.1 i
  simp

variable {X} in
/-- Restrictions compose. -/
theorem OperationTuple.map_comp {p p' p'' : OperationWithAlgebra k} (f : p ⟶ p') (g : p' ⟶ p'')
    (x : OperationTuple X p) :
    OperationTuple.map X (f ≫ g) x = OperationTuple.map X g (OperationTuple.map X f x) := by
  refine Subtype.ext (funext fun i => ?_)
  change (algSpec _).map (f.2 ≫ g.2).op ≫ x.1 (FactorisationOperation.labelMap (f.1 ≫ g.1) i) =
    (algSpec _).map g.2.op ≫ (algSpec _).map f.2.op ≫
      x.1 (FactorisationOperation.labelMap f.1 (FactorisationOperation.labelMap g.1 i))
  rw [op_comp, Functor.map_comp, Category.assoc]
  exact congrArg (fun l => _ ≫ _ ≫ x.1 l)
    (FactorisationOperad.Hom.comp_label g.1.post f.1.post g.1.map_root f.1.map_root i)

/-- The tuples, functorial in the operation and the algebra. -/
def operationTupleFunctor : OperationWithAlgebra k ⥤ Type (u + 1) where
  obj p := ULift.{u + 1} (OperationTuple X p)
  map f := ↾fun x => ⟨OperationTuple.map X f x.down⟩
  map_id p := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact congrArg ULift.up (OperationTuple.map_id x.down)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact congrArg ULift.up (OperationTuple.map_comp f g x.down)

/-- The tuples with a further point. -/
def operationPairFunctor : OperationWithAlgebra k ⥤ Type (u + 1) where
  obj p := ULift.{u + 1} (OperationTuple X p × (testScheme p.2 ⟶ X))
  map f := ↾fun x => ⟨OperationTuple.map X f x.down.1,
    (algSpec (CommRingCat.of k)).map f.2.op ≫ x.down.2⟩
  map_id p := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine congrArg ULift.up (Prod.ext (OperationTuple.map_id x.down.1) ?_)
    change (algSpec _).map (𝟙 p.2).op ≫ x.down.2 = x.down.2
    simp
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine congrArg ULift.up (Prod.ext (OperationTuple.map_comp f g x.down.1) ?_)
    change (algSpec _).map (f.2 ≫ g.2).op ≫ x.down.2 = _
    rw [op_comp, Functor.map_comp, Category.assoc]
    rfl

/-- Forgetting the further point. -/
def operationPairTuple : operationPairFunctor X ⟶ operationTupleFunctor X where
  app _ := ↾fun x => ⟨x.down.1⟩

/-- The pairs over an operation with Hecke output whose point lies in the graphs of the tuple. -/
def operationIncidenceProperty : ObjectProperty (operationPairFunctor X).Elements :=
  fun e => (FactorisationOperation.colour e.1.1).isHecke = true ∧
    LiesInGraphs (fun i => (e.2.down.1.1 i).left) (𝟙 _) e.2.down.2.left

/-- The chains of operations with chains of algebras, as chains in the product. -/
def operationChains : nerve FactorisationOperation.{u + 1} ⊗ nerve (CommAlgCat.{u} k) ⟶
    nerve (OperationWithAlgebra k) where
  app _ := ↾fun x => x.1.prod' x.2
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Chains of operations and of animated algebras, as chains of operations with algebras, by the
reduced quotients of `π₀`. -/
def reducedChains : nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k ⟶
    nerve (OperationWithAlgebra k) :=
  (nerve FactorisationOperation.{u + 1} ◁ animatedAlgebras.reducedPiZero k) ≫ operationChains

/-- The tuples over the operations and animated algebras: over an operation and `A`, the tuples of
points of `X` over `(π₀ A)_red` labelled by the output and disjoint across its clusters.  With one
cluster these are the points of `(X^I)_dR`, with several those of the open locus where points in
different clusters do not meet, and along a surjection of labels a tuple pulls back by the diagonal.
So they contain the diagram of the powers whose colimit is the Ran space, with the loci on which
factorisation is stated.  `X` may be any scheme over any field, where the sources have a smooth
curve.

See more: zhu-intro-affine-grassmannians p.43 ; zhu-intro-affine-grassmannians p.44 ; gaitsgory-outline-gl2 p.31
Convention: the open loci X^(φ) of Zhu 3.2.1 (iii), for all partitions at once and de Rham like the terms (X^J)_dR of Ran(X), those with one cluster; they are kept apart: Ran(X), their colimit along diagonals, is not formed; along a map from an operation to a part a tuple keeps the labels that the part sees. -/
def operationTuples : Over (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k) :=
  nerveElements reducedChains (operationTupleFunctor X)

/-- The algebras of the tuples. -/
abbrev operationTuples.toAlgebras : (operationTuples X).left ⟶ animatedAlgebras k :=
  (operationTuples X).hom ≫ snd _ _

/-- The incidences over the tuples: over an operation with Hecke output, the points of `X` over
`(π₀ A)_red` in the union of the graphs of a tuple, a full simplicial subset of all pairs; over
one with base output, none.  For separated `X` these are the points of the de Rham stack of the
formal completion of `S × X` along the union of the graphs, relative to `S`.  `X` may be any scheme
over any field, where the sources have a smooth curve.  Over reduced rings these are the points of
the formal completion along the union of the graphs
(`LanglandsTheory.GraphUnion.liesInGraphs_iff_exists_pow_le_ker`).

See more: zhu-intro-affine-grassmannians p.38 ; gaitsgory-outline-gl2 p.32
Convention: the union of the graphs of a tuple x, a closed subset, by its points in reduced rings; the completion D_x enters by them alone; an incidence goes to a part only when its point stays in the graphs the part sees; base colours stand for powers of X alone, where the source has no disc, and have none. -/
def operationIncidence : Over (operationTuples X).left :=
  Over.mk (Y := pullback (reducedChains (k := k))
      (nerveMap ((operationIncidenceProperty X).ι ⋙ CategoryOfElements.π (operationPairFunctor X))))
    (pullback.lift (pullback.fst _ _)
      (pullback.snd _ _ ≫ nerveMap ((operationIncidenceProperty X).ι ⋙
        NatTrans.mapElements (operationPairTuple X)))
      (by rw [pullback.condition, Category.assoc]; rfl))

/-- The spaces over the operations on which representations live: a point over an operation with
Hecke output and an animated algebra `A` is a tuple `x` with a map to `W` from the de Rham stack
relative to `A` of the formal neighbourhood of `x`; for `W = pt/G` a `G`-bundle there.  Over a base
output it is a tuple.  These are the spaces `W_{X^I}` and their restrictions to the disjointness
loci, in the form of a factorisation space: one over each power, with restriction along diagonals
and to parts.  Over the identity operation of a Hecke colour this is, up to homotopy, the prestack
`W_Ran(X)` over the Ran space, pulled back along the map that takes a tuple to its set of points.
`X` may be any scheme over any field, where the sources have a smooth curve.

See more: glc-i-construction-functor p.10 ; gaitsgory-outline-gl2 p.32 ; zhu-intro-affine-grassmannians p.45
Convention: the source's Y_Ran(X), restricted to the terms (X^I)_dR of Ran(X) and their loci, those over identity operations; it is not formed over Ran(X), their colimit; Y = W is any prestack, constant over X; the relative de Rham disc is given by its points over maps out of A; base colours have no disc; X is any scheme over any field, where the source has a smooth curve over an algebraically closed field of characteristic zero. -/
def representationPoints (W : Prestack k) : Over (operationTuples X).left :=
  mappingFibration (operationIncidence X)
    ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj)

/-- The operation of a point. -/
def representationPoints.toOperation (W : Prestack k) :
    (representationPoints X W).left ⟶ nerve FactorisationOperation.{u + 1} :=
  (representationPoints X W).hom ≫ (operationTuples X).hom ≫ fst _ _

/-- The algebra of a point. -/
def representationPoints.toAlgebras (W : Prestack k) :
    (representationPoints X W).left ⟶ animatedAlgebras k :=
  (representationPoints X W).hom ≫ operationTuples.toAlgebras X

/-- The point of the curve of an incidence. -/
def operationIncidencePointFunctor : (operationIncidenceProperty X).FullSubcategory ⥤
    ((Scheme.schemePoints (CommRingCat.of k)).obj X).Elements where
  obj e := ⟨e.1.1.2, e.1.2.down.2⟩
  map f := ⟨f.hom.1.2, congrArg (fun x => x.down.2) f.hom.2⟩

/-- The map of the incidences to `X_dR` that forgets the tuple. -/
def operationIncidencePoint : (operationIncidence X).left ⟶ (schemeDeRham X).points :=
  SSet.Subcomplex.lift
    (lift (pullback.snd _ _ ≫ nerveMap (operationIncidencePointFunctor X))
      (pullback.fst _ _ ≫ snd _ _))
    (by
      rintro d _ ⟨p, rfl⟩
      exact (congrArg (fun z : ComposableArrows (OperationWithAlgebra k) _ =>
        z ⋙ CategoryTheory.Prod.snd _ _) (ConcreteCategory.congr_hom (NatTrans.congr_app
          (pullback.condition (f := reducedChains (k := k))
            (g := nerveMap ((operationIncidenceProperty X).ι ⋙
              CategoryOfElements.π (operationPairFunctor X)))) d) p)).symm)

/-- Forgetting the tuple keeps the algebra. -/
theorem operationIncidencePoint_proj :
    operationIncidencePoint X ≫ (schemeDeRham X).proj =
      (operationIncidence X).hom ≫ operationTuples.toAlgebras X :=
  (SSet.Subcomplex.lift_ι_assoc _ _ _).trans ((lift_snd _ _).trans
    (pullback.lift_fst_assoc _ _ _ _).symm)

/-- The twist of bundles on formal neighbourhoods by a local system `τ : X_dR ⟶ V`, for an action
`m` of `V` on `W`: the tuple stays and the map on its neighbourhood is acted on at each point by the
value of `τ`.  For the centre `Z` of `G` acting on `pt/G` it is the twist of `G`-bundles on the
curve by `Z`-torsors with connection (`LanglandsStatement.representationTwist_centreTwist`): every
`τ` is the local system of a torsor `E`, every `E` has one, and the twist of the restriction of a
bundle `P` on the curve is the restriction of `P ×^Z E`.  Every other bundle is twisted value by
value: where it has the value `P` and `τ` the value `E`, the twisted bundle has the torsor of `G`
that `P × E` induces along multiplication `G × Z ⟶ G`
(`LanglandsStatement.areNaturallyEquivalentOver_discValue_representationTwist`).  `X` may be any
scheme over any field, where the sources have a smooth complete curve over a field of characteristic
zero, and no law of an action is asked of `m`.

Convention: the map of these spaces over the tuples induced by the endomorphism of W × X_dR of m and τ, not the evaluation map from local systems; pullback along this map is the twist of representations; the source's case is the centre acting on pt/G. The sources twist bundles on the curve, here bundles on the formal neighbourhoods of tuples of its points, by the restriction of τ; the endomorphism is (w, t) ↦ m (w, τ t); W and V are any prestacks. 

See more: ben-zvi-sakellaridis-venkatesh-relative p.406 ; beilinson-drinfeld-hitchin p.74 ; beilinson-drinfeld-hitchin p.75 ; glc-i-construction-functor p.10 -/
def representationTwist {W V : Prestack k}
    (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj) (τ : schemeDeRham X ⟶ V) :
    representationPoints X W ⟶ representationPoints X W :=
  localSystemTwist X m τ (operationTuples.toAlgebras X) (operationIncidence X)
    (operationIncidencePoint X) (operationIncidencePoint_proj X)

end LanglandsStatement

end
