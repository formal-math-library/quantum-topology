import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.CorrespondenceFibre
import Canon.LanglandsStatement.HalfTwist
import Canon.LanglandsStatement.SatakeFunctor.RepresentationObject
import Canon.LanglandsStatement.GlobalAutomorphicPoints

/-!
# Sheaves on the automorphic spaces over the operations of Hecke actions

Over a tuple of colours, scalars and the module the family has the half-twisted crystals on the
local Hecke spaces, complexes and the half-twisted crystals on bundles with a tuple of points, and
over an operation the maps from the tensor product of the pullbacks of the inputs to the pullback
of the output.  An operation by which colours act thus stands for `h^*F ⊗ r^*M → h'^*G`, and its
locally coCartesian edges, where they exist, for the Hecke functors.

## Main definitions

* `LanglandsStatement.globalAutomorphicFamily χ hχ`: the family, with `proj`.
* `globalAutomorphicFamily.keepColours`, `globalAutomorphicFamily.keepScalars`: its restrictions
  to the factorisation part and to the scalars.
* `globalAutomorphicFamily.fromBunSheaves`: the half-twisted crystals on bundles in its fibre over
  the module without labels.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement.HeckeActionOperad

noncomputable section

namespace LanglandsStatement

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}
  (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- The morphism changes the sign of the root at every cut and nothing else. -/
def RootedGlobalChain.IsNegation {A : RootedGlobalChain.{u, u + 1} L} (f : A ⟶ A) : Prop :=
  f.chain = GlobalChain.Hom.id A.chain ∧
    ∀ {D c : GlobalCut A.chain.operation} (h : D = c.lift f.chain.operation) (e : D = c)
      (x : (A.rootPoint D).root), (f.root h).root x = -((castPoint e).root x)

variable [CharZero k]

/-- A loop of dg points that changes the signs of the roots of a chain on the curve and is constant
on the operation and on the algebras.  Here `k`, `X` and the group are as general as for
`globalHeckeSheaves`.

See more: glc-i-construction-functor p.9
Convention: the loop of `-1` of the gerbe of square roots, at every cut of a chain. -/
def IsGlobalNegationLoop
    (e : (dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ)) _⦋1⦌) : Prop :=
  let z := (pullback.fst (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ e
  let S := nerve HeckeOperation.{u} ⊗ animatedAlgebras k
  let R := (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ e
  (globalAutomorphicPoints χ hχ).hom.app _ z =
      S.σ 0 (S.δ 1 ((globalAutomorphicPoints χ hχ).hom.app _ z)) ∧
    R = (DGAlgebra k).σ 0 ((DGAlgebra k).δ 1 R) ∧
    ∃ (A : RootedGlobalChain.{u, u + 1} L) (f : A ⟶ A), RootedGlobalChain.IsNegation f ∧
      (globalAutomorphicPoints.toChains χ hχ).app _ z =
        ComposableArrows.mk₁ ((Collage.inclLeft (P := partMaps χ hχ)).map f)

/-- The operation of a dg point of the global spaces. -/
abbrev globalOperations :
    dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ) ⟶ nerve HeckeOperation.{u} :=
  pullback.fst _ _ ≫ globalAutomorphicPoints.toOperation χ hχ

/-- All crystals on the global spaces, over the operations of Hecke actions: the ambient family of
`globalAutomorphicFamily`, in which the objects need not be twisted.  It lies over the operations by
`correspondenceFamily.proj`.

An object over a tuple of colours has a module over the algebra at every point of the space of a
colour, compatibly with base change.  A point over `A` is a chain of bundles over the reduced
quotient of `π₀ A`, so these are D-modules.  A map over an operation is, at every chain of
modifications, a map from the tensor product of the modules of the inputs to that of the output.
When one colour acts on the module it is a map `h^*F ⊗ r^*M → h'^*G` on the stack of
modifications, which is the same as a map from `h'_!(h^*F ⊗ r^*M)` to `G` wherever `h'^*` has a left
adjoint `h'_!`.

Every bundle comes with a square root of `L`, so the crystals on the spaces without roots, pulled
back, and the half-twisted ones are both among these.

Here `k` is any field of characteristic zero, `X` any proper scheme over it and the group any affine
group of finite type; in the source `k` is algebraically closed, `X` a smooth projective curve and
the group reductive.

See more: gaitsgory-outline-gl2 p.34
Convention: the categories of sheaves on all the Hecke stacks with their pull-backs and tensor products, before any twist or finiteness is asked: D-modules on gerbes of roots, with D-mod (4.4.2) and D-mod_1/2 (glc-i 1.1.4) as summands; push-forward is left adjoint to pull-back (4.2.3); X^I for Ran(X). -/
abbrev globalHeckeSheaves : SSet.{u + 1} :=
  correspondenceFamily (globalOperations χ hχ)
    (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k)

/-- At each part that stays the same along a loop changing the signs of the roots of a chain on the
curve, the loop acts on the modules by negation. -/
def IsHalfTwistedOnCurve (x : (globalHeckeSheaves χ hχ) _⦋0⦌) : Prop :=
  let ω := globalOperations χ hχ
  let P := partPoints ω x.1
  let q : P ⟶ _ := pullback.fst (nerveMap (SubOperation.toOperation x.1)) ω
  let r : P ⟶ dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ) :=
    pullback.snd (nerveMap (SubOperation.toOperation x.1)) ω
  ∀ e : P _⦋1⦌, q.app _ e = (nerve (SubOperation HeckeActionOperad.toFinPtd x.1)).σ 0
      ((nerve (SubOperation HeckeActionOperad.toFinPtd x.1)).δ 1 (q.app _ e)) →
    IsGlobalNegationLoop χ hχ (r.app _ e) →
    Prestack.IsNegationEdge
      ((r ≫ pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)).app _ (P.δ 1 e))
      (x.2.1.app _ (P.δ 1 e)) (x.2.1.app _ e)

/-- The dg points under operations with a colour as output, from those of the local spaces. -/
def keptColourDgPoints :
    pullback (nerveMap (KeptOperation.toKept HeckeActionOperad.algebraEmbedding.{u + 1}))
        (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X) ⟶
      dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ) :=
  pullback.lift
    (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
      (pullback.condition.trans (Category.assoc _ _ _).symm) ≫
        globalAutomorphicPoints.keptColour χ hχ)
    (pullback.snd _ _ ≫ pullback.snd _ _)
    (by
      rw [Category.assoc, globalAutomorphicPoints.keptColour_toAlgebras, pullback.lift_snd_assoc,
        Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) pullback.condition)

omit [CharZero k] in
/-- It lies over the operations. -/
theorem keptColourDgPoints_operations :
    keptColourDgPoints χ hχ ≫ globalOperations χ hχ = pullback.fst _ _ ≫
      nerveMap (KeptOperation.toWhole HeckeActionOperad.algebraEmbedding.{u + 1}) := by
  refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
  rw [globalAutomorphicPoints.keptColour_toOperation]
  exact pullback.lift_fst_assoc _ _ _ _

/-- The restriction of sheaves on the global spaces to the colours of the factorisation part. -/
def globalHeckeSheaves.keepColours : globalHeckeSheaves χ hχ ⟶ localHeckeSheaves k H X :=
  correspondenceFamily.keep HeckeActionOperad.algebraEmbedding (moduleFamilyProj k)
    (keptColourDgPoints χ hχ) (keptColourDgPoints_operations χ hχ)
    (pullback.lift_snd _ _ _)

/-- The dg points under operations with a scalar output, from those over the algebras. -/
def keptScalarDgPoints :
    pullback (nerveMap (KeptOperation.toKept HeckeActionOperad.scalarEmbedding.{u + 1}))
        (pullback.fst (snd (nerve (Operation (𝟭 FinPtd.{u + 1}))) (animatedAlgebras k))
          (toAnimated k) ≫ fst _ _) ⟶
      dgPointsOver (globalAutomorphicPoints.toAlgebras χ hχ) :=
  pullback.lift
    (pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ pullback.fst _ _)
      (pullback.condition.trans (Category.assoc _ _ _).symm) ≫
        globalAutomorphicPoints.keptScalar χ hχ)
    (pullback.snd _ _ ≫ pullback.snd _ _)
    (by
      rw [Category.assoc, globalAutomorphicPoints.keptScalar_toAlgebras, pullback.lift_snd_assoc,
        Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) pullback.condition)

omit [CharZero k] in
/-- It lies over the operations. -/
theorem keptScalarDgPoints_operations :
    keptScalarDgPoints χ hχ ≫ globalOperations χ hχ = pullback.fst _ _ ≫
      nerveMap (KeptOperation.toWhole HeckeActionOperad.scalarEmbedding.{u + 1}) := by
  refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
  rw [globalAutomorphicPoints.keptScalar_toOperation]
  exact pullback.lift_fst_assoc _ _ _ _

/-- **The automorphic family**: over the category of operators of Hecke actions, at a colour the
half-twisted crystals on the local Hecke spaces, at a scalar complexes, at the module the crystals
on bundles with a tuple of points half-twisted by `L`, and along an operation pullback to the
chains of modifications and tensor product.  For a connected reductive group on a smooth projective
curve a half-twisted D-module `M` on the local Hecke stack acts on those on bundles as the Hecke
functor `F ↦ h'_!(h^*F ⊗ r^*M)`, naturally in both:
`SatakeTheory.HeckeTransport.carries_heckeMap_iff`, with the identification of the twists given by
`SatakeTheory.HeckeTransport.exists_isRatioIso_heckeMap`.  These `M` are all objects over a colour
(`SatakeTheory.HeckeTransport.isEquivalence_heckeKernelToFibre`), and two in turn act as their
convolution (`LanglandsStatement.globalAutomorphicFamily.IsHeckePullPush.convolution`).

Convention: D-mod_1/2(Bun_G) with its Hecke action (Rep through Satake), for L = det with the ratios of det; a push-forward is no part of the data: the Hecke functors are the locally coCartesian edges; the twists are asked of objects and read through the given ratio of the line.

It is the half-twisted category of the stack of bundles together with the Hecke action on it, in
the form of a family over operations.  The line `L` is the determinant line, with its ratios along
modifications identified with the relative determinants.

Here `k` is any field of characteristic zero, `X` any proper scheme over it and the group any affine
group of finite type; in the source `k` is algebraically closed, `X` a smooth projective curve and
the group reductive.

See more: gaitsgory-outline-gl2 p.34 ; glc-i-construction-functor p.10 -/
def globalAutomorphicFamily : (globalHeckeSheaves χ hχ).Subcomplex :=
  InfinityCat.fullSubcomplex _ {x | IsHalfTwistedOnCurve χ hχ x ∧
    IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ x)}

/-- The family lies over the operators of Hecke actions; `k`, `X` and the group are as general as
for the family.

See more: gaitsgory-outline-gl2 p.34 -/
abbrev globalAutomorphicFamily.proj :
    (globalAutomorphicFamily χ hχ : SSet.{u + 1}) ⟶ nerve HeckeActionOperad.{u + 1} :=
  (globalAutomorphicFamily χ hχ).ι ≫ correspondenceFamily.proj _ _ _

/-- Restricted to colours the family is half-twisted. -/
theorem globalAutomorphicFamily.range_keepColours_le :
    SSet.Subcomplex.range ((globalAutomorphicFamily χ hχ).ι ≫
      globalHeckeSheaves.keepColours χ hχ) ≤ automorphicFamily k H X := by
  rintro d _ ⟨⟨x, hx⟩, rfl⟩ v
  have key : ∀ (f : globalHeckeSheaves χ hχ ⟶ localHeckeSheaves k H X)
      (_ : IsHalfTwisted (f.app (op ⦋0⦌) ((globalHeckeSheaves χ hχ).map v.op x))),
      IsHalfTwisted ((localHeckeSheaves k H X).map v.op (f.app d x)) :=
    fun f h => NatTrans.naturality_apply f v.op x ▸ h
  exact key (globalHeckeSheaves.keepColours χ hχ) (hx v).2

/-- The restriction to the half-twisted crystals on the local Hecke spaces.  Here `k`, `X` and the
group are as general as for the family.

See more: gaitsgory-outline-gl2 p.34 ; glc-i-construction-functor p.10
Convention: the monoidal category that acts, as the part of the family over colours. -/
def globalAutomorphicFamily.keepColours :
    (globalAutomorphicFamily χ hχ : SSet.{u + 1}) ⟶ automorphicFamily k H X :=
  SSet.Subcomplex.lift _ (globalAutomorphicFamily.range_keepColours_le χ hχ)

/-- The restriction to colours lies over forgetting the module and the scalars. -/
theorem globalAutomorphicFamily.keepColours_proj :
    globalAutomorphicFamily.keepColours χ hχ ≫ automorphicFamily.proj k H X =
      globalAutomorphicFamily.proj χ hχ ≫ nerveMap HeckeActionOperad.algebraPart :=
  rfl

/-- The restriction to the scalars.  Here `k`, `X` and the group are as general as for the family.

See more: glc-i-construction-functor p.10
Convention: complexes of vector spaces, by which all the categories in the source are linear. -/
def globalAutomorphicFamily.keepScalars :
    (globalAutomorphicFamily χ hχ : SSet.{u + 1}) ⟶ scalarFamily k :=
  (globalAutomorphicFamily χ hχ).ι ≫
    correspondenceFamily.keep HeckeActionOperad.scalarEmbedding (moduleFamilyProj k)
      (keptScalarDgPoints χ hχ) (keptScalarDgPoints_operations χ hχ) (pullback.lift_snd _ _ _)

/-- The position of the module without labels. -/
abbrev bunPosition : Fin (HeckeActionOperad.moduleObject.{u + 1} 0).positions :=
  ModuleOperation.modulePosition _

/-- It is the only position. -/
theorem eq_bunPosition (s : Fin (HeckeActionOperad.moduleObject.{u + 1} 0).positions) :
    s = bunPosition :=
  Subsingleton.elim (α := Fin 1) s bunPosition

/-- The points over the identity of the module without labels. -/
abbrev bunIdentityPoints : SSet.{u + 1} :=
  pullback (SSet.const (nerveEquiv.symm (Operation.identity (π := HeckeActionOperad.toFinPtd)
      (HeckeActionOperad.moduleObject.{u + 1} 0) bunPosition)) :
    Δ[0] ⟶ nerve HeckeOperation.{u}) (globalOperations χ hχ)

omit [CharZero k] in
/-- The chains of such a point are over the module without labels alone. -/
theorem bunIdentityPoints.isBunLevel {d : SimplexCategoryᵒᵖ} (x : (bunIdentityPoints χ hχ).obj d)
    (i : Fin (d.unop.len + 1)) :
    HeckeChain.IsBunLevel χ hχ (((pullback.snd _ _ ≫ pullback.fst _ _ ≫
      globalAutomorphicPoints.toChains χ hχ).app d x).obj i) := by
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := (SSet.const (nerveEquiv.symm (Operation.identity (π := HeckeActionOperad.toFinPtd)
      (HeckeActionOperad.moduleObject.{u + 1} 0) bunPosition)) : Δ[0] ⟶ nerve HeckeOperation.{u}))
    (g := globalOperations χ hχ)) d) x
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := reducedHeckeChains (k := k)) (g := nerveMap (HeckeChain.toBase χ hχ))) d)
    (((pullback.snd _ _ ≫ pullback.fst _ _ :
      bunIdentityPoints χ hχ ⟶ (globalAutomorphicPoints χ hχ).left)).app d x)
  have h₃ := congrArg (fun z : ComposableArrows (HeckeOperationWithAlgebra k) _ => (z.obj i).1) h₂
  have h₄ := congrArg (fun z : ComposableArrows HeckeOperation.{u} _ => z.obj i) h₁
  exact ⟨congrArg InfinityCat.Operation.src (h₃.symm.trans h₄.symm),
    congrArg InfinityCat.Operation.tgt (h₃.symm.trans h₄.symm)⟩

/-- The bundles with roots of the points over the identity of the module without labels. -/
def bunIdentityRoots : bunIdentityPoints χ hχ ⟶ (squareRootGerbe L).points where
  app d := ↾fun x => (HeckeChain.IsBunLevel χ hχ).lift
    ((pullback.snd _ _ ≫ pullback.fst _ _ ≫ globalAutomorphicPoints.toChains χ hχ).app d x)
    (bunIdentityPoints.isBunLevel χ hχ x) ⋙ HeckeChain.bunRoots χ hχ
  naturality {d d'} θ := by
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    have key : ∀ {n : ℕ} {c c' : ComposableArrows (HeckeChain χ hχ) n} (_ : c = c')
        (h : ∀ i, HeckeChain.IsBunLevel χ hχ (c.obj i))
        (h' : ∀ i, HeckeChain.IsBunLevel χ hχ (c'.obj i)),
        (HeckeChain.IsBunLevel χ hχ).lift c h ⋙ HeckeChain.bunRoots χ hχ =
          (HeckeChain.IsBunLevel χ hχ).lift c' h' ⋙ HeckeChain.bunRoots χ hχ := by
      intro n c c' e h h'
      subst e
      rfl
    exact (key (ConcreteCategory.congr_hom ((pullback.snd _ _ ≫ pullback.fst _ _ ≫
      globalAutomorphicPoints.toChains χ hχ).naturality θ) x)
      (bunIdentityPoints.isBunLevel χ hχ _)
      (fun i => bunIdentityPoints.isBunLevel χ hχ x (θ.unop.toOrderHom i))).trans rfl

omit [CharZero k] in
/-- The bundle of a point lies over its algebra. -/
theorem range_bunIdentityPoint_le :
    SSet.Subcomplex.range (lift (bunIdentityRoots χ hχ) (pullback.snd _ _ ≫ pullback.fst _ _ ≫
      globalAutomorphicPoints.toAlgebras χ hχ)) ≤
      DerivedGeometry.fibreProduct (squareRootGerbe L).pointsProjection
        (animatedAlgebras.reducedPiZero k) := by
  rintro d _ ⟨x, rfl⟩
  have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := reducedHeckeChains (k := k)) (g := nerveMap (HeckeChain.toBase χ hχ))) d)
    (((pullback.snd _ _ ≫ pullback.fst _ _ :
      bunIdentityPoints χ hχ ⟶ (globalAutomorphicPoints χ hχ).left)).app d x)
  refine Eq.trans ?_ (congrArg (fun z : ComposableArrows (HeckeOperationWithAlgebra k) _ =>
    z ⋙ CategoryTheory.Prod.snd _ _) h₂).symm
  refine CategoryTheory.Functor.hext (fun i => ?_) fun i j f => ?_
  · exact HeckeChain.base_rootPoint χ hχ _ _
  · exact HeckeChain.base_rootMap χ hχ _ _ _

/-- A point over the identity of the module without labels as a dg point of the gerbe of square
roots: the bundle and the root at its one cut.  Here `k`, `X` and the group are as general as for
`globalHeckeSheaves`.

See more: glc-i-construction-functor p.9
Convention: the source's point of the gerbe of square roots over `Bun_G`, for a chain with no modification. -/
def bunIdentityPoint :
    bunIdentityPoints χ hχ ⟶ (Prestack.dgPoints (squareRootGerbe L).deRham : SSet.{u + 1}) :=
  toDgPoints
    (SSet.Subcomplex.lift _ (range_bunIdentityPoint_le χ hχ))
    (pullback.snd _ _ ≫ pullback.snd _ _)
    (by
      refine (SSet.Subcomplex.lift_ι_assoc _ _ _).trans ?_
      rw [lift_snd, Category.assoc]
      exact congrArg (_ ≫ ·) pullback.condition)

omit [CharZero k] in
/-- It keeps the algebras. -/
theorem bunIdentityPoint_algebra :
    bunIdentityPoint χ hχ ≫ Prestack.dgPoints.algebra (squareRootGerbe L).deRham =
      pullback.snd _ _ ≫ pullback.snd _ _ := by
  dsimp only [bunIdentityPoint, toDgPoints, Prestack.dgPoints.algebra]
  erw [SSet.Subcomplex.lift_ι_assoc, lift_snd]

/-- The half-twisted crystals on bundles in the fibre over the module without labels: a crystal
gives at every point the module at its bundle and root. -/
def globalHeckeSheaves.ofBunSheaves :
    (halfTwisted L : SSet.{u + 1}) ⟶
      fibre (correspondenceFamily.proj (globalOperations χ hχ)
        (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k))
        (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0)) :=
  (halfTwisted L).ι ≫ correspondenceFamily.sectionsToFibre
    eq_bunPosition.{u}
    (globalOperations χ hχ) (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k))
    (moduleFamilyProj k) (Prestack.dgPoints.algebra (squareRootGerbe L).deRham)
    (bunIdentityPoint χ hχ)
    (bunIdentityPoint_algebra χ hχ)

omit [CharZero k] in
/-- A change of the signs of the roots of a chain over the identity of the module without labels
goes to the loop of `-1`. -/
theorem bunIdentityPoint_mem_negLoops (e : (bunIdentityPoints χ hχ) _⦋1⦌)
    (he : IsGlobalNegationLoop χ hχ ((pullback.snd _ _ :
      bunIdentityPoints χ hχ ⟶ _).app _ e)) :
    (bunIdentityPoint χ hχ).app _ e ∈ negLoops L := by
  obtain ⟨hz, hR, A, f, ⟨hc, hr⟩, hf⟩ := he
  have h := bunIdentityPoints.isBunLevel χ hχ e
  have hc0 : (((pullback.snd _ _ ≫ pullback.fst _ _ :
      bunIdentityPoints χ hχ ⟶ (globalAutomorphicPoints χ hχ).left) ≫
        globalAutomorphicPoints.toChains χ hχ).app _ e) =
      ComposableArrows.mk₁ ((Collage.inclLeft (P := partMaps χ hχ)).map f) := hf
  have hA : HeckeChain.IsBunLevel χ hχ (Collage.left A : HeckeChain χ hχ) := by
    have h0 := h 0
    rw [← Category.assoc, hc0] at h0
    exact h0
  have key : ∀ (c : ComposableArrows (HeckeChain χ hχ) 1)
      (_ : c = ComposableArrows.mk₁ ((Collage.inclLeft (P := partMaps χ hχ)).map f))
      (hlev : ∀ i, HeckeChain.IsBunLevel χ hχ (c.obj i)),
      (HeckeChain.IsBunLevel χ hχ).lift c hlev ⋙ HeckeChain.bunRoots χ hχ =
        ComposableArrows.mk₁ ((gerbeNeg L).hom.app
          (HeckeChain.rootPoint χ hχ (.left A) hA)) := by
    rintro _ rfl hlev
    exact ComposableArrows.ext₁ rfl rfl
      ((HeckeChain.rootMap_neg χ hχ f hc hr hA hA).trans
        ((Category.comp_id _).symm.trans (Category.id_comp _).symm))
  let z := (pullback.snd _ _ ≫ pullback.fst _ _ :
    bunIdentityPoints χ hχ ⟶ (globalAutomorphicPoints χ hχ).left).app _ e
  let a : (animatedAlgebras k) _⦋0⦌ :=
    (animatedAlgebras k).δ 1 ((globalAutomorphicPoints χ hχ).hom.app _ z).2
  refine ⟨HeckeChain.rootPoint χ hχ (.left A) hA, a,
    (DGAlgebra k).δ 1 ((pullback.snd _ _ ≫ pullback.snd _ _ :
      bunIdentityPoints χ hχ ⟶ DGAlgebra k).app _ e), ?_, hR⟩
  change ((bunIdentityRoots χ hχ).app _ e, ((globalAutomorphicPoints χ hχ).hom.app _ z).2) = _
  exact congrArg₂ (fun x y => (x, y)) (key _ (by rw [← Category.assoc]; exact hc0) _)
    (congrArg (fun x => x.2) hz)

/-- The module of a sheaf of the fibre at a point is the value of the sheaf at its bundle and
root. -/
theorem globalHeckeSheaves.sectionsToSimplex_eq
    (hr : ∀ s : Fin (HeckeActionOperad.moduleObject.{u + 1} 0).positions, s = bunPosition)
    (F : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌) :
    sectionsToSimplex hr (globalOperations χ hχ) (moduleFamilyProj k)
        (Prestack.dgPoints.algebra (squareRootGerbe L).deRham) (bunIdentityPoint χ hχ) F =
      partPoints.toIdentity hr (globalOperations χ hχ) 0 ≫ bunIdentityPoint χ hχ ≫
        Prestack.sectionMap (squareRootGerbe L).deRham F := by
  have h : SSet.yonedaEquiv.symm F ≫ ((Prestack.QCoh (squareRootGerbe L).deRham).ι ≫
      (Prestack.QCohTensor (squareRootGerbe L).deRham).ι ≫ fst _ _) =
      MonoidalClosed.curry (fst _ Δ[0] ≫ Prestack.sectionMap (squareRootGerbe L).deRham F) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Prestack.sectionMap,
      ← homVertexEquiv_eq_yonedaEquiv, Equiv.apply_symm_apply]
    rfl
  have h' := congrArg MonoidalClosed.uncurry h
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry] at h'
  refine (congrArg (partPoints.toSpace hr _ (bunIdentityPoint χ hχ) 0 ≫ ·) h').trans ?_
  dsimp only [partPoints.toSpace]
  rw [lift_fst_assoc, Category.assoc]

omit [CharZero k] in
/-- A point over a part of the constant chain keeps its dg point over the identity. -/
theorem bunIdentityPoints.toIdentity_snd (n : ℕ) :
    partPoints.toIdentity eq_bunPosition.{u} (globalOperations χ hχ) n ≫ pullback.snd _ _ =
      pullback.snd (nerveMap (SubOperation.toOperation
        (constChain (HeckeActionOperad.moduleObject.{u + 1} 0) n))) (globalOperations χ hχ) := by
  unfold partPoints.toIdentity
  exact pullback.lift_snd _ _ _

/-- A half-twisted sheaf gives an object that is half-twisted on the curve and has no colours. -/
theorem globalHeckeSheaves.isHalfTwisted_ofSections
    (F : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌)
    (hF : ∀ e ∈ negLoops L, Prestack.IsNegatedBy (squareRootGerbe L).deRham F e) :
    let x := (correspondenceFamily.ofSections eq_bunPosition.{u} (globalOperations χ hχ)
      (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (squareRootGerbe L).deRham) (bunIdentityPoint χ hχ)
      (bunIdentityPoint_algebra χ hχ)).app _ F
    IsHalfTwistedOnCurve χ hχ x ∧
      IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ x) := by
  refine ⟨fun e _ hloop => ?_, fun e _ _ =>
    Fin.elim0 ((((pullback.fst (nerveMap (SubOperation.toOperation _)) _).app _ e).obj 0).root)⟩
  have hm := bunIdentityPoint_mem_negLoops χ hχ
    ((partPoints.toIdentity eq_bunPosition.{u} (globalOperations χ hχ) 0).app _ e)
    (by
      have h := ConcreteCategory.congr_hom
        (NatTrans.congr_app (bunIdentityPoints.toIdentity_snd χ hχ 0) (op ⦋1⦌)) e
      exact h.symm ▸ hloop)
  have hneg := hF _ hm
  let P := partPoints (globalOperations χ hχ)
    (constChain (HeckeActionOperad.moduleObject.{u + 1} 0) 0)
  let j' := partPoints.toIdentity eq_bunPosition.{u} (globalOperations χ hχ) 0 ≫
    bunIdentityPoint χ hχ
  have ha : j' ≫ Prestack.dgPoints.algebra (squareRootGerbe L).deRham =
      pullback.snd _ _ ≫ pullback.snd _ _ := by
    rw [Category.assoc, bunIdentityPoint_algebra, ← Category.assoc]
    exact congrArg (· ≫ _) (pullback.lift_snd _ _ _)
  have key : ∀ {A B : SSet.{u + 1}} (f : A ⟶ B) (e : A _⦋1⦌),
      f.app _ (A.δ 1 e) = B.δ 1 (f.app _ e) :=
    fun f e => NatTrans.naturality_apply f (SimplexCategory.δ 1).op e
  have hy := key j' e
  have hs := globalHeckeSheaves.sectionsToSimplex_eq χ hχ eq_bunPosition.{u} F
  have hr := ConcreteCategory.congr_hom (NatTrans.congr_app ha (op ⦋0⦌)) (P.δ 1 e)
  let m : P ⟶ _ := j' ≫ Prestack.sectionMap (squareRootGerbe L).deRham F
  have h₀ : Prestack.IsNegationEdge ((pullback.snd _ _ ≫ pullback.snd _ _ :
      P ⟶ DGAlgebra k).app _ (P.δ 1 e)) (m.app _ (P.δ 1 e)) (m.app _ e) :=
    Eq.mp ((congrArg (fun y => Prestack.IsNegationEdge
      ((Prestack.dgPoints.algebra (squareRootGerbe L).deRham).app _ y)
      ((Prestack.sectionMap (squareRootGerbe L).deRham F).app _ y)
      ((Prestack.sectionMap (squareRootGerbe L).deRham F).app _ (j'.app _ e))) hy.symm).trans
        (congrArg (fun a => Prestack.IsNegationEdge a (m.app _ (P.δ 1 e)) (m.app _ e)) hr)) hneg
  refine Eq.mp (congrArg (fun g : P ⟶ moduleFamily k => Prestack.IsNegationEdge ((pullback.snd _ _ ≫ pullback.snd _ _ :
      P ⟶ DGAlgebra k).app _ (P.δ 1 e)) (g.app _ (P.δ 1 e)) (g.app _ e)) ?_) h₀
  exact ((Category.assoc _ _ _).trans hs.symm : m = _)

/-- The loops that change the signs of the roots act by negation on the sheaves of the fibre
that come from half-twisted ones, which have no colours. -/
theorem globalAutomorphicFamily.range_ofBunSheaves_le :
    SSet.Subcomplex.range (globalHeckeSheaves.ofBunSheaves χ hχ ≫
      (fibre (correspondenceFamily.proj (globalOperations χ hχ)
        (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k))
        (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0))).ι) ≤
      globalAutomorphicFamily χ hχ := by
  rintro d _ ⟨F, rfl⟩ v
  have hnat := NatTrans.naturality_apply (globalHeckeSheaves.ofBunSheaves χ hχ ≫
      (fibre (correspondenceFamily.proj (globalOperations χ hχ)
        (pullback.snd (globalAutomorphicPoints.toAlgebras χ hχ) (toAnimated k)) (moduleFamilyProj k))
        (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0))).ι) v.op F
  refine Eq.mp (congrArg (fun y => y ∈ {x | IsHalfTwistedOnCurve χ hχ x ∧
    IsHalfTwisted ((globalHeckeSheaves.keepColours χ hχ).app _ x)}) hnat) ?_
  exact globalHeckeSheaves.isHalfTwisted_ofSections χ hχ
    ((halfTwisted L).ι.app _ ((halfTwisted L : SSet.{u + 1}).map v.op F))
    (((halfTwisted L : SSet.{u + 1}).map v.op F).2 (𝟙 _) |>
      fun h => (congrArg (fun y => ∀ e ∈ negLoops L,
        Prestack.IsNegatedBy (squareRootGerbe L).deRham y e)
          ((Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}).map_id_apply _ _)).mp h)

/-- The half-twisted crystals on bundles as sheaves of the family over the module without labels.
Here `k`, `X` and the group are as general as for the family.

See more: glc-i-construction-functor p.10
Convention: it sends a crystal to the modules at the bundle and root of each point; that it is an equivalence is not claimed. -/
def globalAutomorphicFamily.fromBunSheaves :
    (halfTwisted L : SSet.{u + 1}) ⟶
      fibre (globalAutomorphicFamily.proj χ hχ)
        (nerveEquiv.symm (HeckeActionOperad.moduleObject.{u + 1} 0)) :=
  SSet.Subcomplex.lift
    (SSet.Subcomplex.lift _ (globalAutomorphicFamily.range_ofBunSheaves_le χ hχ)) (by
      rintro d _ ⟨F, rfl⟩
      exact ((globalHeckeSheaves.ofBunSheaves χ hχ).app d F).2)

/-- It is the map to all sheaves. -/
theorem globalAutomorphicFamily.fromBunSheaves_ι :
    globalAutomorphicFamily.fromBunSheaves χ hχ ≫
        (fibre (globalAutomorphicFamily.proj χ hχ) _).ι ≫ (globalAutomorphicFamily χ hχ).ι =
      globalHeckeSheaves.ofBunSheaves χ hχ ≫ (fibre _ _).ι :=
  rfl

end LanglandsStatement
