import Canon.LanglandsStatement.HeckeActionOperad.Slots
import Canon.LanglandsStatement.SatakeFunctor.RepresentationPoints

/-!
# The spectral spaces over the operations of Hecke actions

For an operation of the operad of Hecke actions and an animated algebra `A` a point is a tuple
`x` of points of `X` over `(π₀ A)_red`, labelled by the output, with a map to a prestack `W`: from
the de Rham stack, relative to `A`, of the formal neighbourhood of `x` when the output is a Hecke
colour, from the whole de Rham stack of `X` when it is the module, and nothing more when it is a
base colour or a scalar.  A part sees less, and points restrict along it.  For `W = pt/G` the
points over the module are local systems with a tuple, and their restrictions to parts are those
on the formal neighbourhoods of the points.

## Main definitions

* `LanglandsStatement.heckeTuples X`: the tuples over the operations.
* `LanglandsStatement.heckeSupport X`: the points of `X` where a point is defined.
* `LanglandsStatement.localSystemPoints X W`: the spaces, with
  `LanglandsStatement.localSystemPoints.toOperation` and `toAlgebras`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsStatement

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k)))

/-- The operations of the operad of Hecke actions. -/
abbrev HeckeOperation : Type (u + 1) :=
  Operation HeckeActionOperad.toFinPtd.{u + 1}

/-- An operation of Hecke actions with an algebra. -/
abbrev HeckeOperationWithAlgebra (k : Type u) [Field k] : Type (u + 1) :=
  HeckeOperation.{u} × CommAlgCat.{u} k

/-- The colour of the output of an operation of Hecke actions. -/
abbrev outputSlot (ρ : HeckeOperation.{u}) : Slot ρ.tgt :=
  ρ.tgt.slot ρ.root

/-- The output of a part goes to that of the whole. -/
theorem slotMap_outputSlot {ρ ρ' : HeckeOperation.{u}} (f : ρ ⟶ ρ') :
    slotMap f.post (outputSlot ρ') = some (outputSlot ρ) :=
  slotMap_of_positionsMap f.post f.map_root

/-- The labels of the output of a part, in those of the whole. -/
abbrev outputSlotLabel {ρ ρ' : HeckeOperation.{u}} (f : ρ ⟶ ρ') :
    Fin (outputSlot ρ').labels → Fin (outputSlot ρ).labels :=
  slotLabel f.post _ _ (slotMap_outputSlot f)

/-- The tuples of an operation of Hecke actions over an algebra: points of `X` with the labels of
the output, those in different clusters with disjoint graphs.  `X` is any scheme over any field `k`;
in the source it is a smooth and complete curve over an algebraically closed field of characteristic
zero.

See more: gaitsgory-outline-gl2 p.34
Convention: the x of the source's quadruples, a point of Ran(X) = colim (X^J)_dR, is given by a point of one of the terms X^J, J the labels of the output, with repetitions and, for several clusters, only of the open part of X^J where points of different clusters are disjoint; the labels of the module form one cluster and a scalar has none, so a scalar output has one tuple, the empty one. -/
abbrev HeckeTuple (p : HeckeOperationWithAlgebra k) : Type u :=
  {x : Fin (outputSlot p.1).labels → (testScheme p.2 ⟶ X) //
    ∀ i j, ¬ (outputSlot p.1).SameCluster i j →
      LiesOffGraphs (fun _ : PUnit.{1} => (x i).left) (𝟙 _) (x j).left}

/-- A tuple restricted to a part and moved along a map of algebras: the points carrying the labels
that the part sees, pulled back to the spectrum of the new algebra.  `X` is any scheme over any
field `k`; in the source it is a smooth and complete curve over an algebraically closed field of
characteristic zero.

See more: gaitsgory-outline-gl2 p.32 ; gaitsgory-outline-gl2 p.34
Convention: the source's pull-back of points of the Ran space and its unions, for tuples: along a union the labels of a summand are read among those of the whole, repetitions included. -/
def HeckeTuple.map {p p' : HeckeOperationWithAlgebra k} (f : p ⟶ p') (x : HeckeTuple X p) :
    HeckeTuple X p' :=
  ⟨fun i => (algSpec (CommRingCat.of k)).map f.2.op ≫ x.1 (outputSlotLabel f.1 i), fun i j h => by
    simpa using (x.2 (outputSlotLabel f.1 i) (outputSlotLabel f.1 j)
      (fun h' => h (sameCluster_of_slotLabel f.1.post _ i j h'))).restrict
        ((algSpec (CommRingCat.of k)).map f.2.op).left⟩

variable {X} in
/-- An identity restricts nothing. -/
theorem HeckeTuple.map_id {p : HeckeOperationWithAlgebra k} (x : HeckeTuple X p) :
    HeckeTuple.map X (𝟙 p) x = x := by
  refine Subtype.ext (funext fun i => ?_)
  change (algSpec _).map (𝟙 p.2).op ≫ x.1 (slotLabel (𝟙 p.1.tgt) _ _ _ i) = x.1 i
  rw [slotLabel_id]
  simp

variable {X} in
/-- Restrictions compose. -/
theorem HeckeTuple.map_comp {p p' p'' : HeckeOperationWithAlgebra k} (f : p ⟶ p') (g : p' ⟶ p'')
    (x : HeckeTuple X p) :
    HeckeTuple.map X (f ≫ g) x = HeckeTuple.map X g (HeckeTuple.map X f x) := by
  refine Subtype.ext (funext fun i => ?_)
  change (algSpec _).map (f.2 ≫ g.2).op ≫ x.1 (outputSlotLabel (f.1 ≫ g.1) i) =
    (algSpec _).map g.2.op ≫ (algSpec _).map f.2.op ≫
      x.1 (outputSlotLabel f.1 (outputSlotLabel g.1 i))
  rw [op_comp, Functor.map_comp, Category.assoc]
  exact congrArg (fun l => _ ≫ _ ≫ x.1 l)
    (slotLabel_comp g.1.post f.1.post (slotMap_outputSlot g.1) (slotMap_outputSlot f.1) _ i)

/-- The tuples, functorial in the operation and the algebra. -/
def heckeTupleFunctor : HeckeOperationWithAlgebra k ⥤ Type (u + 1) where
  obj p := ULift.{u + 1} (HeckeTuple X p)
  map f := ↾fun x => ⟨HeckeTuple.map X f x.down⟩
  map_id p := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact congrArg ULift.up (HeckeTuple.map_id x.down)
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    exact congrArg ULift.up (HeckeTuple.map_comp f g x.down)

/-- The tuples with a further point. -/
def heckePairFunctor : HeckeOperationWithAlgebra k ⥤ Type (u + 1) where
  obj p := ULift.{u + 1} (HeckeTuple X p × (testScheme p.2 ⟶ X))
  map f := ↾fun x => ⟨HeckeTuple.map X f x.down.1,
    (algSpec (CommRingCat.of k)).map f.2.op ≫ x.down.2⟩
  map_id p := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine congrArg ULift.up (Prod.ext (HeckeTuple.map_id x.down.1) ?_)
    change (algSpec _).map (𝟙 p.2).op ≫ x.down.2 = x.down.2
    simp
  map_comp f g := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    refine congrArg ULift.up (Prod.ext (HeckeTuple.map_comp f g x.down.1) ?_)
    change (algSpec _).map (f.2 ≫ g.2).op ≫ x.down.2 = _
    rw [op_comp, Functor.map_comp, Category.assoc]
    rfl

/-- Forgetting the further point. -/
def heckePairTuple : heckePairFunctor X ⟶ heckeTupleFunctor X where
  app _ := ↾fun x => ⟨x.down.1⟩

/-- Whether a point of `X` counts at an output: at a Hecke colour when it lies in the graphs of the
tuple, at a base colour or a scalar never, at the module always. -/
def slotSupports {R : CommAlgCat.{u} k} {Y : HeckeActionOperad.{u + 1}} :
    (s : Slot Y) → (Fin s.labels → (testScheme R ⟶ X)) → (testScheme R ⟶ X) → Prop := fun s =>
  match s with
  | .colour a => fun x z => (Y.points.colour a).isHecke = true ∧
      LiesInGraphs (fun i => (x i).left) (𝟙 _) z.left
  | .scalar _ => fun _ _ => False
  | .module => fun _ _ => True

/-- The pairs of a tuple and a point of `X` whose point counts: for a Hecke colour as output those
whose point lies in the union of the graphs of the tuple, for the module as output all, for a base
colour or a scalar none.  `X` is any scheme over any field `k`; in the source it is a smooth and
complete curve over an algebraically closed field of characteristic zero.

See more: gaitsgory-outline-gl2 p.32
Convention: the points of the relative de Rham stack of the formal neighbourhood of the tuple are the points over reduced rings inside the closed union of the graphs; the whole curve for the module; nothing at a base colour, which carries sheaves on tuples alone, and at a scalar. -/
def heckeSupportProperty : ObjectProperty (heckePairFunctor X).Elements :=
  fun e => slotSupports X (outputSlot e.1.1) e.2.down.1.1 e.2.down.2

/-- The chains of operations with chains of algebras, as chains in the product. -/
def heckeOperationChains : nerve HeckeOperation.{u} ⊗ nerve (CommAlgCat.{u} k) ⟶
    nerve (HeckeOperationWithAlgebra k) where
  app _ := ↾fun x => x.1.prod' x.2
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Chains of operations and of animated algebras, as chains of operations with algebras, by the
reduced quotients of `π₀`. -/
def reducedHeckeChains : nerve HeckeOperation.{u} ⊗ animatedAlgebras k ⟶
    nerve (HeckeOperationWithAlgebra k) :=
  (nerve HeckeOperation.{u} ◁ animatedAlgebras.reducedPiZero k) ≫ heckeOperationChains

/-- The tuples over the operations of Hecke actions and animated algebras: over an operation and
`A`, the tuples of points of `X` over `(π₀ A)_red` labelled by the output.  When the labels `J` form
one cluster these are the points of `(X^J)_dR`, and for non-empty `J` the set of entries of a tuple
is a point of the Ran space.  `X` is any scheme over any field `k`; in the source it is a smooth and
complete curve over an algebraically closed field of characteristic zero.

See more: gaitsgory-outline-gl2 p.34
Convention: the x of the source's quadruples (x, P¹, P², β), without the bundles, for all operations of the action at once; Ran(X) = colim (X^I)_dR enters as the system of its terms (X^J)_dR, J the output labels, an equivalent form, and of their open parts where different clusters are disjoint; along a map from an operation to a part a tuple keeps the labels that the part sees. -/
def heckeTuples : Over (nerve HeckeOperation.{u} ⊗ animatedAlgebras k) :=
  nerveElements reducedHeckeChains (heckeTupleFunctor X)

/-- The algebras of the tuples. -/
abbrev heckeTuples.toAlgebras : (heckeTuples X).left ⟶ animatedAlgebras k :=
  (heckeTuples X).hom ≫ snd _ _

/-- Where a point over a tuple is defined: the points of `X` over `(π₀ A)_red` in the graphs of
the tuple for a Hecke colour, all of them for the module and none for a base colour or a
scalar, a full simplicial subset of all pairs.  `X` is any scheme over any field `k`; in the source
it is a smooth and complete curve over an algebraically closed field of characteristic zero.

See more: gaitsgory-outline-gl2 p.32
Convention: the points of the relative de Rham stacks of the formal neighbourhood, of the curve and of the empty scheme, a base colour carrying sheaves on tuples alone; a point goes to a part only when it stays in what the part sees. -/
def heckeSupport : Over (heckeTuples X).left :=
  Over.mk (Y := pullback (reducedHeckeChains (k := k))
      (nerveMap ((heckeSupportProperty X).ι ⋙ CategoryOfElements.π (heckePairFunctor X))))
    (pullback.lift (pullback.fst _ _)
      (pullback.snd _ _ ≫ nerveMap ((heckeSupportProperty X).ι ⋙
        NatTrans.mapElements (heckePairTuple X)))
      (by rw [pullback.condition, Category.assoc]; rfl))

/-- The spectral spaces over the operations of Hecke actions: a point over an operation and an
animated algebra `A` is a tuple `x` with a map to `W` from the de Rham stack relative to `A` of
the formal neighbourhood of `x` for a Hecke output, of `X` for a module output, or of nothing for
a base or scalar one.  For `W = pt/G` and the module these are local systems with a tuple, which
restrict to the formal neighbourhoods of the points as `ev` does.  `X` is any scheme over any field
`k`; in the source it is a smooth and complete curve over an algebraically closed field of
characteristic zero.

See more: gaitsgory-outline-gl2 p.33 ; glc-i-construction-functor p.10
Convention: W_Ran(X) at Hecke outputs and Maps(X_dR, W) × Ran(X) at module outputs, each as the system of its restrictions to the terms (X^J)_dR of Ran(X) = colim (X^I)_dR, an equivalent form; the source has these over the identity operations and the operation by which one colour acts; W is any prestack; relative de Rham stacks are given by their points over maps out of A; along a part maps restrict to the smaller neighbourhood. -/
def localSystemPoints (W : Prestack k) : Over (heckeTuples X).left :=
  mappingFibration (heckeSupport X)
    ((Over.pullback (heckeTuples.toAlgebras X)).obj W.obj)

/-- The operation of a point. -/
def localSystemPoints.toOperation (W : Prestack k) :
    (localSystemPoints X W).left ⟶ nerve HeckeOperation.{u} :=
  (localSystemPoints X W).hom ≫ (heckeTuples X).hom ≫ fst _ _

/-- The algebra of a point. -/
def localSystemPoints.toAlgebras (W : Prestack k) :
    (localSystemPoints X W).left ⟶ animatedAlgebras k :=
  (localSystemPoints X W).hom ≫ heckeTuples.toAlgebras X

end LanglandsStatement

end
