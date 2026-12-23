import Canon.CategoryTheory.Collage
import Canon.LanglandsStatement.HeckeActionOperad.ModuleObject
import Canon.LanglandsStatement.HeckeActionOperad.ScalarPart
import Canon.LanglandsStatement.LocalSystemPoints
import Canon.LanglandsStatement.RootedCrossChain
import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily
import Mathlib.CategoryTheory.Sums.Basic

/-!
# The automorphic spaces over the operations of Hecke actions

Over an operation whose output is the module the space has the chains of modifications of bundles
on the curve with roots of a line at the cuts, over one whose output is a colour the chains on
discs with roots of the relative determinants, over one with a scalar output a point.  The
restriction from the curve to the discs is read through a ratio of the line, which takes a pair of
roots at the ends of a run to a root of its relative determinant.

## Main definitions

* `LanglandsStatement.HeckeChain χ hχ`: the three kinds of chains as one category.
* `LanglandsStatement.globalAutomorphicPoints χ hχ`: the spaces over animated algebras.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsStatement

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- A scalar output with an algebra. -/
abbrev ScalarPoint (k : Type u) [Field k] : Type (u + 1) :=
  ScalarOperation.{u + 1} × CommAlgCat.{u} k

/-- The chains over the outputs other than the module: chains on discs with roots at a colour,
nothing at a scalar. -/
abbrev PartChain (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] : Type (u + 1) :=
  RootedColourChain.{u, u + 1} k H X ⊕ ScalarPoint k

/-- A scalar output with an algebra, as an operation with an algebra. -/
def ScalarPoint.toBase (k : Type u) [Field k] : ScalarPoint k ⥤ HeckeOperationWithAlgebra k :=
  (KeptOperation.toWhole _).prod (𝟭 _)

variable (k H X) in
/-- The operation of a chain on discs with roots. -/
def RootedColourChain.toOperation :
    RootedColourChain.{u, u + 1} k H X ⥤ ColourOperation.{u + 1} where
  obj B := B.operation
  map f := RootedColourChain.Hom.operation f

variable (k H X) in
/-- The operation and the algebra of a chain on discs. -/
def RootedColourChain.toBase :
    RootedColourChain.{u, u + 1} k H X ⥤ HeckeOperationWithAlgebra k :=
  (RootedColourChain.toOperation k H X ⋙ KeptOperation.toWhole _).prod'
    (RootedColourChain.toPoint k H X ⋙ RootedChainPoint.toChain k H X ⋙ ChainPoint.toAlgebra)

/-- The operations under a chain of chains on discs with roots, and the chain, as a chain of
chains on discs with roots over operations with a colour as output. -/
def RootedColourChain.ofChains {n : ℕ} (τ : ComposableArrows ColourOperation.{u + 1} n)
    (c : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) n)
    (h : c ⋙ RootedChainPoint.toChain k H X ⋙ ChainPoint.toOperation =
      τ ⋙ ColourOperation.toFactorisation) :
    ComposableArrows (RootedColourChain.{u, u + 1} k H X) n where
  obj i := ⟨τ.obj i, c.obj i, Functor.congr_obj h i⟩
  map {i j} f := ⟨τ.map f, c.map f, by
    have key : ∀ {a a' b b' : FactorisationOperation.{u + 1}} (M : a ⟶ b) (N : a' ⟶ b')
        (p : a = a') (q : b' = b), M = eqToHom p ≫ N ≫ eqToHom q →
          eqToHom p.symm ≫ M ≫ eqToHom q.symm = N := by
      intro a a' b b' M N p q e
      subst p q
      simpa using e
    exact key _ _ _ _ (Functor.congr_hom h f)⟩
  map_id i := RootedColourChain.Hom.ext' (τ.map_id i) (c.map_id i)
  map_comp f g := RootedColourChain.Hom.ext' (τ.map_comp f g) (c.map_comp f g)

variable (k H X) in
/-- The operations under a point are those of its chain on discs. -/
theorem keptColourChains_compat (d : SimplexCategoryᵒᵖ)
    (x : (pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
      (automorphicPoints.toOperation k H X)).obj d) :
    (pullback.snd (nerveMap (ColourOperation.toFactorisation.{u + 1}))
        (automorphicPoints.toOperation k H X) ≫ automorphicPoints.toChains k H X).app d x ⋙
        RootedChainPoint.toChain k H X ⋙ ChainPoint.toOperation =
      (pullback.fst (nerveMap (ColourOperation.toFactorisation.{u + 1}))
        (automorphicPoints.toOperation k H X)).app d x ⋙ ColourOperation.toFactorisation := by
    have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := nerveMap (ColourOperation.toFactorisation.{u + 1}))
      (g := automorphicPoints.toOperation k H X)) d) x
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := reducedChains (k := k)) (g := nerveMap (RootedChainPoint.toBase k H X))) d)
      ((pullback.snd (nerveMap (ColourOperation.toFactorisation.{u + 1}))
        (automorphicPoints.toOperation k H X)).app d x)
    exact (congrArg (fun z : ComposableArrows (OperationWithAlgebra k) _ =>
      z ⋙ CategoryTheory.Prod.fst _ _) h₂).symm.trans h₁.symm

variable (k H X) in
/-- The chains on discs of the points of the local spaces over the operations under operations with
a colour as output. -/
def keptColourChains :
    pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
        (automorphicPoints.toOperation k H X) ⟶ nerve (RootedColourChain.{u, u + 1} k H X) where
  app d := ↾fun x => RootedColourChain.ofChains
    ((pullback.fst (nerveMap (ColourOperation.toFactorisation.{u + 1}))
      (automorphicPoints.toOperation k H X)).app d x)
    ((pullback.snd (nerveMap (ColourOperation.toFactorisation.{u + 1}))
      (automorphicPoints.toOperation k H X) ≫ automorphicPoints.toChains k H X).app d x)
    (keptColourChains_compat k H X d x)
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    have e₁ := ConcreteCategory.congr_hom ((pullback.fst
      (nerveMap (ColourOperation.toFactorisation.{u + 1}))
      (automorphicPoints.toOperation k H X)).naturality θ) x
    have e₂ := ConcreteCategory.congr_hom ((pullback.snd
      (nerveMap (ColourOperation.toFactorisation.{u + 1}))
      (automorphicPoints.toOperation k H X) ≫ automorphicPoints.toChains k H X).naturality θ) x
    have key : ∀ {n : ℕ} {τ τ' : ComposableArrows ColourOperation.{u + 1} n}
        {c c' : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) n} (hτ : τ = τ') (hc : c = c')
        (h : c ⋙ RootedChainPoint.toChain k H X ⋙ ChainPoint.toOperation =
          τ ⋙ ColourOperation.toFactorisation)
        (h' : c' ⋙ RootedChainPoint.toChain k H X ⋙ ChainPoint.toOperation =
          τ' ⋙ ColourOperation.toFactorisation),
        RootedColourChain.ofChains τ c h = RootedColourChain.ofChains τ' c' h' := by
      intro n τ τ' c c' hτ hc h h'
      subst hτ hc
      rfl
    exact (key e₁ e₂ (keptColourChains_compat k H X d'
      ((pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
        (automorphicPoints.toOperation k H X)).map θ x)) (congrArg (fun z => θ.unop.toOrderHom.monotone.functor ⋙ z)
      (keptColourChains_compat k H X d x))).trans rfl

variable {L : StackLine (bunStack X (hopfGroup k H))}

variable (L) in
/-- The operation and the algebra of a chain on the curve. -/
def RootedGlobalChain.toBase : RootedGlobalChain.{u, u + 1} L ⥤ HeckeOperationWithAlgebra k :=
  (RootedGlobalChain.toOperation L ⋙ ModuleOperation.toOperation).prod'
    (RootedGlobalChain.toAlgebra L)

variable (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- The maps from chains on the curve to the chains over other outputs: restrictions to discs with
their roots, and for a scalar output the maps of operations and algebras.  The source has a smooth
projective curve and a reductive group; any proper scheme and any affine group of finite type will
do here.

See more: gaitsgory-outline-gl2 p.34 ; glc-i-construction-functor p.9
Convention: the source's map from the global Hecke stack to the local one, as the profunctor of all such maps; a scalar output has no space beyond its algebra. -/
def partMaps : (RootedGlobalChain.{u, u + 1} L)ᵒᵖ ⥤ PartChain k H X ⥤ Type u where
  obj A := ((RootedCrossChain.profunctor hχ).obj A).sum'
    (ScalarPoint.toBase k ⋙ coyoneda.obj (op ((RootedGlobalChain.toBase L).obj A.unop)))
  map g := NatTrans.sum' ((RootedCrossChain.profunctor hχ).map g)
    (Functor.whiskerLeft (ScalarPoint.toBase k)
      (coyoneda.map ((RootedGlobalChain.toBase L).map g.unop).op))
  map_id A := by
    refine NatTrans.ext (funext fun B => ?_)
    rcases B with B | B
    · exact congrArg (fun t => NatTrans.app t B) ((RootedCrossChain.profunctor hχ).map_id A)
    · refine ConcreteCategory.hom_ext _ _ fun x => ?_
      exact (congrArg (· ≫ _) ((RootedGlobalChain.toBase L).map_id A.unop)).trans
        (Category.id_comp _)
  map_comp f g := by
    refine NatTrans.ext (funext fun B => ?_)
    rcases B with B | B
    · exact congrArg (fun t => NatTrans.app t B) ((RootedCrossChain.profunctor hχ).map_comp f g)
    · refine ConcreteCategory.hom_ext _ _ fun x => ?_
      exact (congrArg (· ≫ _) ((RootedGlobalChain.toBase L).map_comp g.unop f.unop)).trans
        (Category.assoc _ _ _)

/-- The category of chains over all three kinds of outputs. -/
abbrev HeckeChain : Type (u + 1) :=
  Collage (partMaps χ hχ)

/-- The operation and the algebra of a chain.  The chains for all outputs are the points of all the
Hecke stacks, and this functor, which forgets bundles and modifications, makes them a family of
stacks: its fibre over an operation and an algebra `S` has the `S`-points of the stack for the
operation.  The points carry square roots of the line `L` at the cuts, or of the relative
determinants if the output is a colour, which the source's quadruples do not have.  For a colour the
stack is the local Hecke stack, for a scalar a point.  Any proper scheme `X` and any affine group of
finite type will do.

See more: gaitsgory-outline-gl2 p.34
Convention: a stack is given by the category of its points; this functor sends the points of the source's Hecke stacks, for all operations at once, to the algebras S that they are over and keeps the operation; points carry roots of L at the cuts, the source's do not; other outputs: local Hecke stack or point. -/
def HeckeChain.toBase : HeckeChain χ hχ ⥤ HeckeOperationWithAlgebra k :=
  Collage.mkFunctor (RootedGlobalChain.toBase L)
    ((RootedColourChain.toBase k H X).sum' (ScalarPoint.toBase k))
    (fun A B x => match B, x with
      | .inl B, x =>
        ((x.chain.operation, x.chain.map) :
          (RootedGlobalChain.toBase L).obj A ⟶ (RootedColourChain.toBase k H X).obj B)
      | .inr _, x => x)
    (fun {A A'} f B x => by
      rcases B with B | B
      · rfl
      · rfl)
    (fun A {B B'} h x => by
      induction h with
      | inl B B' h => rfl
      | inr B B' h => rfl)

/-- The de Rham spaces of the stacks along which Hecke functors and their composites pull and push
twisted D-modules, as one family over operations of Hecke actions and animated algebras.

For an operation by which one Hecke colour acts on the module it is the global Hecke stack: tuples
of points with two bundles on the curve, an isomorphism of the two off the points, and a square root
of `L` at each of them.  If no colour acts it is the stack of bundles with a root, if several do it
is a fibre product of Hecke stacks.  For a colour as output it is the local Hecke stack, on discs
around the points, and for a scalar output a point.  The edges are the maps of these stacks:
forgetting bundles, restricting from the curve to discs and along diagonals, and base change.  Roots
on the curve give roots on discs through `χ`.

The source has a smooth projective curve and a reductive group over an algebraically closed field of
characteristic zero, the determinant line as `L` and the canonical identification of its ratios with
relative determinants.  Here any proper scheme and any affine group of finite type over any field
will do, and any line `L` with an identification `χ` that has the laws of the canonical one.

See more: gaitsgory-outline-gl2 p.34 ; glc-i-construction-functor p.9
Convention: the Hecke stacks of all operations at once, with roots of the line; de Rham values, so points over the reduced algebras. As one simplicial set: where one colour acts the quadruples, x a tuple; default values for other outputs: the local Hecke stack for a colour, a point for a scalar. -/
def globalAutomorphicPoints : Over (nerve HeckeOperation.{u} ⊗ animatedAlgebras k) :=
  Over.mk (pullback.fst (reducedHeckeChains (k := k)) (nerveMap (HeckeChain.toBase χ hχ)))

/-- The operation of a point. -/
abbrev globalAutomorphicPoints.toOperation :
    (globalAutomorphicPoints χ hχ).left ⟶ nerve HeckeOperation.{u} :=
  (globalAutomorphicPoints χ hχ).hom ≫ fst _ _

/-- The algebra of a point. -/
abbrev globalAutomorphicPoints.toAlgebras :
    (globalAutomorphicPoints χ hχ).left ⟶ animatedAlgebras k :=
  (globalAutomorphicPoints χ hχ).hom ≫ snd _ _

/-- The chains of a point. -/
abbrev globalAutomorphicPoints.toChains :
    (globalAutomorphicPoints χ hχ).left ⟶ nerve (HeckeChain χ hχ) :=
  pullback.snd (reducedHeckeChains (k := k)) (nerveMap (HeckeChain.toBase χ hχ))


/-- The operation is one between tuples that have no colour but the module without labels. -/
def HeckeChain.IsBunLevel : ObjectProperty (HeckeChain χ hχ) := fun c =>
  ((HeckeChain.toBase χ hχ).obj c).1.src = moduleObject 0 ∧
    ((HeckeChain.toBase χ hχ).obj c).1.tgt = moduleObject 0

variable {χ hχ}

/-- A tuple with the module colour alone has no other colours. -/
theorem HeckeChain.isEmpty_colours {Y : HeckeActionOperad.{u + 1}} (h : Y = moduleObject 0) :
    IsEmpty (Fin Y.points.index.card) ∧ IsEmpty (Fin Y.scalars.card) := by
  subst h
  exact ⟨Fin.isEmpty', Fin.isEmpty'⟩

/-- Where no colour can act a cut is unique. -/
theorem GlobalCut.eq_of_isEmpty {ρ : ModuleOperation.{u + 1}}
    (h : IsEmpty (Fin ρ.src.points.index.card)) (c c' : GlobalCut ρ) : c = c' :=
  Subtype.ext (GlobalNode.ext (Set.ext fun a => h.elim a) (c.2.trans c'.2.symm))

/-- The cut with no modification made. -/
def GlobalCut.start (ρ : ModuleOperation.{u + 1}) : GlobalCut ρ :=
  ⟨{ inputs := ∅
     punctured := ∅
     inputs_subset := Set.empty_subset _
     mem_of_before := fun _ _ _ h => h.elim }, rfl⟩

variable (χ hχ)

/-- The bundle with its root of a chain over a tuple with the module without labels alone. -/
def HeckeChain.rootPoint (c : HeckeChain χ hχ) (h : HeckeChain.IsBunLevel χ hχ c) :
    SquareRootPoint L :=
  match c, h with
  | .left A, _ => A.rootPoint (GlobalCut.start A.chain.operation)
  | .right (.inl B), h => (HeckeChain.isEmpty_colours h.2).1.elim B.operation.root
  | .right (.inr s), h => (HeckeChain.isEmpty_colours h.2).2.elim s.1.root

/-- The map of bundles with roots of a map of such chains. -/
def HeckeChain.rootMap {c c' : HeckeChain χ hχ} (f : c ⟶ c') (h : HeckeChain.IsBunLevel χ hχ c)
    (h' : HeckeChain.IsBunLevel χ hχ c') :
    HeckeChain.rootPoint χ hχ c h ⟶ HeckeChain.rootPoint χ hχ c' h' :=
  match c, c', f, h, h' with
  | .left _, .left _, f, h, _ =>
    RootedGlobalChain.Hom.root f (GlobalCut.eq_of_isEmpty (HeckeChain.isEmpty_colours h.1).1 _ _)
  | .right (.inl B), _, _, h, _ => (HeckeChain.isEmpty_colours h.2).1.elim B.operation.root
  | .right (.inr s), _, _, h, _ => (HeckeChain.isEmpty_colours h.2).2.elim s.1.root
  | .left _, .right (.inl B), _, _, h' => (HeckeChain.isEmpty_colours h'.2).1.elim B.operation.root
  | .left _, .right (.inr s), _, _, h' => (HeckeChain.isEmpty_colours h'.2).2.elim s.1.root

/-- The bundle of a chain is over its algebra. -/
theorem HeckeChain.base_rootPoint (c : HeckeChain χ hχ) (h : HeckeChain.IsBunLevel χ hχ c) :
    (squareRootGerbe L).p.obj (HeckeChain.rootPoint χ hχ c h) =
      ((HeckeChain.toBase χ hχ).obj c).2 := by
  rcases c with A | B | s
  · rfl
  · exact (HeckeChain.isEmpty_colours h.2).1.elim B.operation.root
  · exact (HeckeChain.isEmpty_colours h.2).2.elim s.1.root

/-- The map of bundles is over that of algebras. -/
theorem HeckeChain.base_rootMap {c c' : HeckeChain χ hχ} (f : c ⟶ c')
    (h : HeckeChain.IsBunLevel χ hχ c) (h' : HeckeChain.IsBunLevel χ hχ c') :
    HEq ((squareRootGerbe L).p.map (HeckeChain.rootMap χ hχ f h h'))
      ((HeckeChain.toBase χ hχ).map f).2 := by
  rcases c with A | B | s
  · rcases c' with A' | B | s
    · refine heq_of_eq ?_
      have e := RootedGlobalChain.Hom.root_point (f : RootedGlobalChain.Hom A A')
        (GlobalCut.eq_of_isEmpty (HeckeChain.isEmpty_colours h.1).1
          (GlobalCut.start A.chain.operation)
          ((GlobalCut.start A'.chain.operation).lift
            (f : RootedGlobalChain.Hom A A').chain.operation))
      exact congrArg (fun g => (bunStack X (hopfGroup k H)).p.map g) e
    · exact (HeckeChain.isEmpty_colours h'.2).1.elim B.operation.root
    · exact (HeckeChain.isEmpty_colours h'.2).2.elim s.1.root
  · exact (HeckeChain.isEmpty_colours h.2).1.elim B.operation.root
  · exact (HeckeChain.isEmpty_colours h.2).2.elim s.1.root

/-- The bundles with roots of the chains over the module without labels alone.  The source has a
smooth complete curve over a field of characteristic zero and a connected reductive group; any
proper scheme over any field and any affine group of finite type will do here.

See more: glc-i-construction-functor p.9
Convention: the source's gerbe of square roots of the line on `Bun_G`, met as the chains with no modification. -/
def HeckeChain.bunRoots :
    (HeckeChain.IsBunLevel χ hχ).FullSubcategory ⥤ SquareRootPoint L where
  obj c := HeckeChain.rootPoint χ hχ c.obj c.property
  map {c c'} f := HeckeChain.rootMap χ hχ f.hom c.property c'.property
  map_id c := by
    obtain ⟨c, hc⟩ := c
    rcases c with A | B | s
    · rfl
    · exact (HeckeChain.isEmpty_colours hc.2).1.elim B.operation.root
    · exact (HeckeChain.isEmpty_colours hc.2).2.elim s.1.root
  map_comp {c c' c''} f g := by
    obtain ⟨c, hc⟩ := c
    obtain ⟨c', hc'⟩ := c'
    obtain ⟨c'', hc''⟩ := c''
    rcases c with A | B | s
    · rcases c' with A' | B | s
      · rcases c'' with A'' | B | s
        · exact RootedGlobalChain.Hom.comp_root _ _ _ _ _
        · exact (HeckeChain.isEmpty_colours hc''.2).1.elim B.operation.root
        · exact (HeckeChain.isEmpty_colours hc''.2).2.elim s.1.root
      · exact (HeckeChain.isEmpty_colours hc'.2).1.elim B.operation.root
      · exact (HeckeChain.isEmpty_colours hc'.2).2.elim s.1.root
    · exact (HeckeChain.isEmpty_colours hc.2).1.elim B.operation.root
    · exact (HeckeChain.isEmpty_colours hc.2).2.elim s.1.root


/-- The map of bundles of a change of the signs of all roots is `-1`. -/
theorem HeckeChain.rootMap_neg {A : RootedGlobalChain.{u, u + 1} L} (f : A ⟶ A)
    (hc : f.chain = GlobalChain.Hom.id A.chain)
    (hr : ∀ {D c : GlobalCut A.chain.operation} (h : D = c.lift f.chain.operation) (e : D = c)
      (x : (A.rootPoint D).root),
      (f.root h).root x = -((RootedGlobalChain.castPoint e).root x))
    (h h' : HeckeChain.IsBunLevel χ hχ (.left A)) :
    HeckeChain.rootMap χ hχ ((Collage.inclLeft (P := partMaps χ hχ)).map f) h h' =
      (gerbeNeg L).hom.app (HeckeChain.rootPoint χ hχ (.left A) h) := by
  have e : GlobalCut.start A.chain.operation =
      (GlobalCut.start A.chain.operation).lift f.chain.operation :=
    GlobalCut.eq_of_isEmpty (HeckeChain.isEmpty_colours h.1).1 _ _
  refine SquareRootPoint.Hom.ext ?_ (AddMonoidHom.ext fun x => hr e rfl x)
  refine (f.root_point e).trans ?_
  have key : ∀ (g : GlobalChain.Hom A.chain A.chain) (_ : g = GlobalChain.Hom.id A.chain)
      (hle : (GlobalCut.start A.chain.operation).1 ≤
        (GlobalCut.start A.chain.operation).1.lift g.operation),
      GlobalChain.cutMap g (D := GlobalCut.start A.chain.operation)
        (c := GlobalCut.start A.chain.operation) hle = 𝟙 _ := by
    rintro g rfl hle
    exact GlobalChain.cutMap_id _ _
  exact key f.chain hc _

/-- A point of the local spaces under an operation with a colour as output, as a point of the
spaces over the operations of Hecke actions. Here `k`, `X` and the group are as general as for
`globalAutomorphicPoints`.

See more: gaitsgory-outline-gl2 p.34
Convention: the local Hecke spaces, as the part of the global family over the outputs that are colours. -/
def globalAutomorphicPoints.keptColour :
    pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
        (automorphicPoints.toOperation k H X) ⟶ (globalAutomorphicPoints χ hχ).left :=
  pullback.lift
    (lift (pullback.fst _ _ ≫
        nerveMap (KeptOperation.toWhole HeckeActionOperad.algebraEmbedding.{u + 1}))
      (pullback.snd _ _ ≫ automorphicPoints.toAlgebras k H X))
    (keptColourChains k H X ≫ nerveMap (CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight))
    (by
      ext d x
      have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
        (f := reducedChains (k := k)) (g := nerveMap (RootedChainPoint.toBase k H X))) d)
        ((pullback.snd (nerveMap (ColourOperation.toFactorisation.{u + 1}))
          (automorphicPoints.toOperation k H X)).app d x)
      exact congrArg
        (fun b : ComposableArrows (CommAlgCat.{u} k) _ =>
          ((pullback.fst (nerveMap (ColourOperation.toFactorisation.{u + 1}))
            (automorphicPoints.toOperation k H X)).app d x ⋙
              KeptOperation.toWhole HeckeActionOperad.algebraEmbedding.{u + 1}).prod' b)
        (congrArg (fun z : ComposableArrows (OperationWithAlgebra k) _ =>
          z ⋙ CategoryTheory.Prod.snd _ _) h₂))

/-- A point over an operation with a scalar output, as a point of the spaces over the operations of
Hecke actions. -/
def globalAutomorphicPoints.keptScalar :
    pullback (nerveMap (KeptOperation.toKept HeckeActionOperad.scalarEmbedding.{u + 1}))
        (fst (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k)) ⟶
      (globalAutomorphicPoints χ hχ).left :=
  pullback.lift
    (lift (pullback.fst _ _ ≫
        nerveMap (KeptOperation.toWhole HeckeActionOperad.scalarEmbedding.{u + 1}))
      (pullback.snd _ _ ≫ snd _ _))
    (lift (pullback.fst _ _) (pullback.snd _ _ ≫ snd _ _ ≫ animatedAlgebras.reducedPiZero k) ≫
      (show nerve ScalarOperation.{u + 1} ⊗ nerve (CommAlgCat.{u} k) ⟶ nerve (ScalarPoint k) from
        { app := fun _ => ↾fun x => x.1.prod' x.2
          naturality := fun _ _ _ => ConcreteCategory.hom_ext _ _ fun _ => rfl }) ≫
      nerveMap (CategoryTheory.Sum.inr_ _ _ ⋙ Collage.inclRight))
    (by
      ext d x
      rfl)

/-- It lies over the operations of Hecke actions. -/
theorem globalAutomorphicPoints.keptColour_toOperation :
    keptColour χ hχ ≫ toOperation χ hχ = pullback.fst _ _ ≫
      nerveMap (KeptOperation.toWhole HeckeActionOperad.algebraEmbedding.{u + 1}) :=
  (pullback.lift_fst_assoc _ _ _ _).trans (lift_fst _ _)

/-- It keeps the algebras. -/
theorem globalAutomorphicPoints.keptColour_toAlgebras :
    keptColour χ hχ ≫ toAlgebras χ hχ = pullback.snd _ _ ≫ automorphicPoints.toAlgebras k H X :=
  (pullback.lift_fst_assoc _ _ _ _).trans (lift_snd _ _)

/-- It lies over the operations of Hecke actions. -/
theorem globalAutomorphicPoints.keptScalar_toOperation :
    keptScalar χ hχ ≫ toOperation χ hχ = pullback.fst _ _ ≫
      nerveMap (KeptOperation.toWhole HeckeActionOperad.scalarEmbedding.{u + 1}) :=
  (pullback.lift_fst_assoc _ _ _ _).trans (lift_fst _ _)

/-- It keeps the algebras. -/
theorem globalAutomorphicPoints.keptScalar_toAlgebras :
    keptScalar χ hχ ≫ toAlgebras χ hχ = pullback.snd _ _ ≫ snd _ _ :=
  (pullback.lift_fst_assoc _ _ _ _).trans (lift_snd _ _)

end LanglandsStatement
