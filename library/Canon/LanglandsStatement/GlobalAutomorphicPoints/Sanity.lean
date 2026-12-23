import Canon.LanglandsStatement.GlobalAutomorphicPoints
import Canon.LanglandsStatement.HeckeActionOperad.HeckeMap
import Canon.LanglandsStatement.HeckeActionOperad.PairObject.Sanity
import Canon.LanglandsStatement.RootedGlobalChain.Sanity
import Canon.Lemmas.LanglandsTheory.DetRatio.Exists
import Canon.Lemmas.LanglandsTheory.DiscSectionsExamples.SpecialLinear
import Canon.Lemmas.LanglandsTheory.Hecke.DetLineExists
import Canon.Lemmas.LanglandsStatement.DiscRestrictions
import Canon.Lemmas.LanglandsStatement.HeckeStackPoints
import Canon.Lemmas.LanglandsStatement.HeckeStackRoots.InTurn
import Canon.Lemmas.LanglandsStatement.ScalarAction
import Canon.Lemmas.LanglandsStatement.UnitRootsTrivialGroup

/-!
# Tests for the automorphic spaces over the operations of Hecke actions

* A point over an animated algebra is a chain over the reduced quotient of its `π₀`.
* Where one Hecke colour acts the chains are the points of the Hecke stack with square roots of the
  line at both bundles, and where no colour acts they are bundles with a root; the points over
  animated algebras are those of the de Rham prestacks of these stacks.  Where two colours act in
  turn the chains are pairs of modifications, with roots at the three bundles.
* For a connected reductive group on a smooth projective curve the chains and the points form
  families of stacks, and a chain on the curve restricts to discs over every map of operations and
  algebras, in one way up to an isomorphism.  The determinant line is an example.
* The roots of a restriction come from those on the curve through the given ratios.  They are data,
  which a map of operations and algebras does not determine.  Over a map to a scalar output there is
  exactly one map of chains.
* At the bundles without points the change of signs is `-1`, and for the trivial line with the
  algebra as root the square of `1` is `1`.
* A point of the local spaces is sent to the same chain on discs, over the same algebra, and all
  maps to points with such chains come from the local spaces, each from one map there.
-/

noncomputable section

namespace LanglandsStatement.GlobalAutomorphicPointsSanity

universe u

open scoped TensorProduct

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands LanglandsTheory CartesianMonoidalCategory
open HeckeActionOperad (heckeMap heckeObject moduleObject)
open HeckeActionOperad.PairObject.Sanity (actingInputs_bothAct bijective_down bothAct)
open HeckeStackChains (IsPairOfSteps allLabels exists_isEquivalence_rootedPairs
  isEquivalence_toRootedHeckeStack reaches_iff)
open ClassicalPrestack (fiberProduct fiberProductFst fiberProductSnd)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio @χ}

/-! ## The points over an animated algebra -/

/-- The operation of a chain. -/
abbrev operation (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio @χ) :
    HeckeChain @χ hχ ⥤ HeckeOperation.{u} :=
  HeckeChain.toBase @χ hχ ⋙ CategoryTheory.Prod.fst _ _

/-- The algebra of a chain. -/
abbrev algebra (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio @χ) :
    HeckeChain @χ hχ ⥤ CommAlgCat.{u} k :=
  HeckeChain.toBase @χ hχ ⋙ CategoryTheory.Prod.snd _ _

/-- The operation of a point is that of its chain. -/
theorem toOperation_eq {n : ℕ} (v : (globalAutomorphicPoints @χ hχ).left _⦋n⦌) :
    (globalAutomorphicPoints.toOperation @χ hχ).app _ v =
      ((globalAutomorphicPoints.toChains @χ hχ).app _ v : ComposableArrows (HeckeChain @χ hχ) n) ⋙
        operation @χ hχ := by
  have h : (reducedHeckeChains (k := k)).app _ ((globalAutomorphicPoints @χ hχ).hom.app _ v) =
      (nerveMap (HeckeChain.toBase @χ hχ)).app _
        ((globalAutomorphicPoints.toChains @χ hχ).app _ v) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := reducedHeckeChains (k := k)) (g := nerveMap (HeckeChain.toBase @χ hχ))) _) v
  exact congrArg (fun b : ComposableArrows (HeckeOperationWithAlgebra k) n =>
    b ⋙ CategoryTheory.Prod.fst _ _) h

/-- **De Rham values**: a chain over the reduced quotient of `π₀` of an animated algebra is a point
over that algebra, and only one. -/
theorem existsUnique_point (c : HeckeChain @χ hχ) (a : (animatedAlgebras k) _⦋0⦌)
    (h : (animatedAlgebras.reducedPiZero k).app _ a =
      ComposableArrows.mk₀ ((HeckeChain.toBase @χ hχ).obj c).2) :
    ∃! v : (globalAutomorphicPoints @χ hχ).left _⦋0⦌,
      (globalAutomorphicPoints.toAlgebras @χ hχ).app _ v = a ∧
        (globalAutomorphicPoints.toChains @χ hχ).app _ v = ComposableArrows.mk₀ c := by
  let o : (nerve HeckeOperation.{u}) _⦋0⦌ :=
    ComposableArrows.mk₀ ((HeckeChain.toBase @χ hχ).obj c).1
  let d : (nerve (HeckeChain @χ hχ)) _⦋0⦌ := ComposableArrows.mk₀ c
  have e : SSet.yonedaEquiv.symm (o, a) ≫ reducedHeckeChains (k := k) =
      SSet.yonedaEquiv.symm d ≫ nerveMap (HeckeChain.toBase @χ hχ) := by
    refine (SSet.yonedaEquiv_symm_comp _ _).trans (Eq.trans ?_
      (SSet.yonedaEquiv_symm_comp _ _).symm)
    refine congrArg _ ?_
    refine (congrArg (fun b : ComposableArrows (CommAlgCat.{u} k) 0 =>
      (o : ComposableArrows HeckeOperation.{u} 0).prod' b) h).trans (ComposableArrows.ext₀ rfl)
  refine ⟨SSet.yonedaEquiv (pullback.lift _ _ e), ⟨?_, ?_⟩, fun v ⟨h₁, h₂⟩ => ?_⟩
  · exact congrArg Prod.snd ((congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ e)).trans
      (Equiv.apply_symm_apply _ (o, a)))
  · exact (congrArg SSet.yonedaEquiv (pullback.lift_snd _ _ e)).trans (Equiv.apply_symm_apply _ d)
  · have ho : (globalAutomorphicPoints.toOperation @χ hχ).app _ v = o :=
      (toOperation_eq v).trans ((congrArg (fun b : ComposableArrows (HeckeChain @χ hχ) 0 =>
        b ⋙ operation @χ hχ) h₂).trans (ComposableArrows.ext₀ rfl))
    refine SSet.yonedaEquiv.symm.injective ((pullback.hom_ext ?_ ?_).trans
      (Equiv.symm_apply_apply _ _).symm)
    · exact (SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm
        (Prod.ext ho h₁)).trans (pullback.lift_fst _ _ e).symm)
    · exact (SSet.yonedaEquiv_symm_comp _ _).trans ((congrArg SSet.yonedaEquiv.symm h₂).trans
        (pullback.lift_snd _ _ e).symm)

/-! ## The stacks over an operation -/

/-- The operation by which one Hecke colour acts on the module, at `n + 1` points of the curve. -/
abbrev heckeStep (n : ℕ) : ModuleOperation.{u + 1} :=
  ⟨heckeObject n, moduleObject (n + 1), heckeMap n⟩

/-- The operation without points, by which no colour acts. -/
abbrev noStep : ModuleOperation.{u + 1} :=
  ⟨moduleObject 0, moduleObject 0, 𝟙 _⟩

/-- **Where no colour acts the chains are the bundles with a square root of the line.** -/
theorem exists_equivalence_bundles :
    ∃ e : (operation @χ hχ).Fiber noStep.toOperationObj ≌ (squareRootGerbe L).obj,
      e.functor ⋙ (squareRootGerbe L).p = Functor.Fiber.fiberInclusion ⋙ algebra @χ hχ :=
  HeckeStackPoints.exists_equivalence χ hχ (HeckeStackPoints.isEquivalence_rootFunctor L)

/-- **Where no colour acts the points** over animated algebras are those of the de Rham prestack of
the stack of bundles with a square root of the line. -/
theorem exists_points_bundles :
    ∃ (Y : Prestack k) (i : Y.points ⟶ (globalAutomorphicPoints @χ hχ).left)
      (e : Y.points ⟶ (squareRootGerbe L).deRham.points),
      IsPullback i (SSet.stdSimplex.isTerminalObj₀.from _)
          (globalAutomorphicPoints.toOperation @χ hχ)
          (SSet.const (nerveEquiv.symm noStep.toOperationObj)) ∧
        i ≫ globalAutomorphicPoints.toAlgebras @χ hχ = Y.proj ∧
        IsEquivalenceOver Y.proj (squareRootGerbe L).deRham.proj e :=
  HeckeStackPoints.exists_isEquivalenceOver χ hχ (HeckeStackPoints.isEquivalence_rootFunctor L)

section HeckeStack

variable [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L}
  {hχ : IsDetRatio @χ} (n : ℕ)

variable (L) in
/-- The Hecke stack at `n + 1` points, with a square root of the line at both bundles. -/
abbrev rootedHecke : ClassicalPrestack k :=
  fiberProduct ((fiberProductFst (heckeModified X (hopfGroup k H) (ULift.{u} (Fin (n + 1))))
    (squareRootGerbeProj L)).comp (heckeSource X (hopfGroup k H) _)) (squareRootGerbeProj L)

variable (L) in
/-- The bundle before the modification, with its root. -/
abbrev oldRoot : (rootedHecke L n).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory :=
  fiberProductSnd _ _

variable (L) in
/-- The modified bundle, with its root. -/
abbrev newRoot : (rootedHecke L n).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory :=
  (fiberProductFst _ _).comp (fiberProductSnd _ _)

/-- One Hecke colour acts, at all labels. -/
theorem isStep_heckeStep : SatakeTheory.HeckeKernel.IsStep (allLabels (heckeStep.{u} n)) where
  exists_actingInputs := ⟨(0 : Fin 1),
    Set.eq_singleton_iff_unique_mem.2 ⟨⟨rfl, rfl⟩, fun (a : Fin 1) _ => Subsingleton.elim a 0⟩,
    fun j => iff_of_true ⟨fun i => i, rfl, j, rfl⟩ ⟨⟨j⟩, rfl⟩⟩

/-- **Where one Hecke colour acts the chains are the points of the Hecke stack** with a square root
of the line at both bundles. -/
theorem exists_equivalence_heckeStack :
    ∃ e : (operation @χ hχ).Fiber (heckeStep n).toOperationObj ≌
        (rootedHecke L n).obj,
      e.functor ⋙ (rootedHecke L n).p = Functor.Fiber.fiberInclusion ⋙ algebra @χ hχ :=
  HeckeStackPoints.exists_equivalence χ hχ
    (isEquivalence_toRootedHeckeStack L (isStep_heckeStep n))

/-- **Where one Hecke colour acts the points** over animated algebras are those of the de Rham
prestack of the Hecke stack with a square root of the line at both bundles. -/
theorem exists_points_heckeStack :
    ∃ (Y : Prestack k) (i : Y.points ⟶ (globalAutomorphicPoints @χ hχ).left)
      (e : Y.points ⟶ (rootedHecke L n).deRham.points),
      IsPullback i (SSet.stdSimplex.isTerminalObj₀.from _)
          (globalAutomorphicPoints.toOperation @χ hχ)
          (SSet.const (nerveEquiv.symm (heckeStep n).toOperationObj)) ∧
        i ≫ globalAutomorphicPoints.toAlgebras @χ hχ = Y.proj ∧
        IsEquivalenceOver Y.proj (rootedHecke L n).deRham.proj e :=
  HeckeStackPoints.exists_isEquivalenceOver χ hχ
    (isEquivalence_toRootedHeckeStack L (isStep_heckeStep n))

/-- **Where two Hecke colours act in turn the chains are pairs of modifications**: the points of the
fibre product of two Hecke stacks with roots, the second of which starts from the bundle and the
root where the first ends. -/
theorem exists_equivalence_heckePairs {m p : ℕ} {x : Fin (n + 1) → Fin p} {y : Fin (m + 1) → Fin p}
    (h : Function.Bijective (Sum.elim x y)) :
    ∃ e : (operation @χ hχ).Fiber (bothAct x y false).toOperationObj ≌
        (fiberProduct (newRoot L n) (oldRoot L m)).obj,
      e.functor ⋙ (fiberProduct (newRoot L n) (oldRoot L m)).p =
        Functor.Fiber.fiberInclusion ⋙ algebra @χ hχ :=
  have hs : IsPairOfSteps (ρ := bothAct.{u + 1} x y false)
      (fun i : ULift.{u} (Fin (n + 1)) => x i.down) fun j : ULift.{u} (Fin (m + 1)) => y j.down :=
    ⟨(0 : Fin 2), (1 : Fin 2), ⟨rfl, rfl, (fun e => nomatch e),
      iff_of_false (fun e => nomatch e) Bool.false_ne_true⟩, actingInputs_bothAct false,
      reaches_iff rfl, reaches_iff rfl⟩
  have ⟨_, hF⟩ := exists_isEquivalence_rootedPairs L hs (bijective_down h)
  HeckeStackPoints.exists_equivalence χ hχ hF

end HeckeStack

/-! ## For a reductive group on a curve -/

section Reductive

variable [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H) {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio @χ}

include hH in
/-- **The chains are a family of stacks** over operations and algebras. -/
theorem leftFibrations_toBase : SSet.leftFibrations (nerveMap (HeckeChain.toBase @χ hχ)) :=
  (leftFibrations_chains hH).2 L χ hχ

include hH in
/-- **The points are a family of spaces** over operations and animated algebras. -/
theorem leftFibrations_hom : SSet.leftFibrations (globalAutomorphicPoints @χ hχ).hom :=
  MorphismProperty.pullback_fst (P := SSet.leftHornInclusions.{u + 1}.rlp) _ _
    (leftFibrations_toBase hH)

include hH in
/-- **A chain on the curve restricts to discs** over every map of operations and algebras. -/
theorem exists_restriction (A : RootedGlobalChain.{u, u + 1} L) {τ : ColourOperation.{u + 1}}
    {R : CommAlgCat.{u} k} (f : (RootedGlobalChain.toBase L).obj A ⟶ (τ.whole, R)) :
    ∃ (B : RootedColourChain.{u, u + 1} k H X) (x : ((partMaps @χ hχ).obj (op A)).obj (.inl B))
      (e : (RootedColourChain.toBase k H X).obj B = (τ.whole, R)),
      DiscRestrictions.base x ≫ eqToHom e = f :=
  DiscRestrictions.exists_restriction hH A f

include hH in
/-- Two restrictions of a chain are compared by one map of chains on discs over each map of
operations and algebras that compares their bases. -/
theorem existsUnique_comparison (A : RootedGlobalChain.{u, u + 1} L)
    {B C : RootedColourChain.{u, u + 1} k H X} (x : ((partMaps @χ hχ).obj (op A)).obj (.inl B))
    (y : ((partMaps @χ hχ).obj (op A)).obj (.inl C))
    (w : (RootedColourChain.toBase k H X).obj B ⟶ (RootedColourChain.toBase k H X).obj C)
    (h : DiscRestrictions.base x ≫ w = DiscRestrictions.base y) :
    ∃! m : B ⟶ C, (RootedColourChain.toBase k H X).map m = w ∧
      ((partMaps @χ hχ).obj (op A)).map ((CategoryTheory.Sum.inl_ _ _).map m) x = y :=
  DiscRestrictions.existsUnique_factor hH A x y w h

/-- Over a field every bundle has a square root of the line. -/
theorem exists_root_of_isField {k : Type u} [CommRing k] {Y : ClassicalPrestack k} (L : StackLine Y)
    (y : Y.obj) (hy : IsField (Y.p.obj y)) : ∃ P : SquareRootPoint L, P.point = y := by
  let := hy.toField
  obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.1
    (inferInstance : Module.Free (Y.p.obj y) (L.module y))
  exact ⟨⟨y, ModuleCat.of _ (Y.p.obj y),
    inferInstanceAs (Module.Invertible (Y.p.obj y) (Y.p.obj y)),
    (LinearMap.mul (Y.p.obj y) (Y.p.obj y)).compr₂ e.symm.toLinearMap, fun z =>
      ⟨1 ⊗ₜ e z, by simp⟩⟩, rfl⟩

include hH in
/-- **Example: the determinant line.** It has ratios, and where one Hecke colour acts there is a
point over every animated algebra. -/
theorem exists_detLine_points (X : Over (Spec (CommRingCat.of k))) [IsSmoothProjectiveCurve X.hom]
    (p : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ (L : StackLine (bunStack X (hopfGroup k H))) (χ : RatioFamily.{u, u + 1} L)
      (hχ : IsDetRatio @χ), IsDetLine L ∧ ∀ (n : ℕ) (a : (animatedAlgebras k) _⦋0⦌),
        ∃ v : (globalAutomorphicPoints @χ hχ).left _⦋0⦌,
          (globalAutomorphicPoints.toAlgebras @χ hχ).app _ v = a ∧
            (globalAutomorphicPoints.toOperation @χ hχ).app _ v =
              ComposableArrows.mk₀ (heckeStep n).toOperationObj := by
  have := LanglandsTheory.DiscSections.flat_hopfGroup k H
  have := LanglandsTheory.DiscSections.locallyOfFinitePresentation_hopfGroup k H
  obtain ⟨L, hL⟩ := exists_detLine H X
  obtain ⟨χ, hχ⟩ := exists_isDetRatio.{u, u + 1} hH hL
  refine ⟨L, χ, hχ, hL, fun n a => ?_⟩
  obtain ⟨P, hP⟩ := exists_root_of_isField L
    (⟨CommAlgCat.of k k, SchemeTorsor.trivial (hopfGroup k H) _⟩ : BunPoint X (hopfGroup k H))
    (Field.toIsField k)
  have hR : P.point.algebra = CommAlgCat.of k k := congrArg BunPoint.algebra hP
  obtain ⟨A, hA, hc⟩ := RootedGlobalChain.Sanity.exists_rooted P (heckeStep n) fun _ =>
    eqToHom (congrArg testScheme hR) ≫ p
  let S : CommAlgCat.{u} k :=
    ((animatedAlgebras.reducedPiZero k).app _ a : ComposableArrows _ 0).left
  obtain ⟨f⟩ : Nonempty (A.chain.algebra ⟶ S) := by
    obtain ⟨m, hm⟩ := hc (GlobalCut.start _)
    exact ⟨@inv _ _ _ _ _ hm ≫ eqToHom hR ≫ CommAlgCat.ofHom (Algebra.ofId k S)⟩
  obtain ⟨⟨ρ, R, x, t, r, h₁, h₂⟩, N, hN, sq, hs⟩ := A
  obtain rfl : ρ = heckeStep n := hA
  let B := LanglandsSpectral.RootedGlobalChain.push ⟨⟨_, R, x, t, r, h₁, h₂⟩, N, hN, sq, hs⟩ (𝟙 _) f
  obtain ⟨v, ⟨hv, hc⟩, -⟩ := existsUnique_point (hχ := hχ) (.left B) a (ComposableArrows.ext₀ rfl)
  refine ⟨v, hv, (toOperation_eq v).trans (Eq.trans ?_ (ComposableArrows.ext₀ rfl))⟩
  exact congrArg (fun c : ComposableArrows (HeckeChain @χ hχ) 0 => c ⋙ operation @χ hχ) hc

end Reductive

/-! ## The maps to chains over other outputs -/

/-- The functions on the disc at a node of a chain on discs, away from the points that are
punctured there. -/
abbrev disc (B : RootedColourChain.{u, u + 1} k H X) (n : ChainNode B.point.chain.operation) :
    Over (Spec (CommRingCat.of k)) :=
  testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc B.point.chain.points))

/-- The node on the curve of a node on discs, at which the same colours have acted. -/
abbrev nodeOnCurve {A : RootedGlobalChain.{u, u + 1} L} {B : RootedColourChain.{u, u + 1} k H X}
    (x : ((partMaps @χ hχ).obj (op A)).obj (.inl B)) (n : ChainNode B.point.chain.operation) :
    GlobalNode A.chain.operation :=
  x.chain.operation.lift (B.colourChain.node n)

/-- **The bundles on the discs are those on the curve**: at every node the bundle on the disc is the
inverse image of the one on the curve along the inclusion of the disc. -/
theorem exists_bundle_map {A : RootedGlobalChain.{u, u + 1} L}
    {B : RootedColourChain.{u, u + 1} k H X} (x : ((partMaps @χ hχ).obj (op A)).obj (.inl B))
    (n : ChainNode B.point.chain.operation) :
    ∃ b : disc B n ⟶ (nodeOnCurve x n).domain A.chain.points,
      IsDiscToCurve (n.disc B.point.chain.points) (DiscRestrictions.base x).2
          (b ≫ graphsComplementι _) ∧
        Nonempty (SchemeTorsor.MapOver b (B.point.chain.torsor n)
          (A.chain.torsor (nodeOnCurve x n))) :=
  ⟨(x.chain.restriction n).base, (x.chain.restriction n).isDiscToCurve,
    ⟨(x.chain.restriction n).torsor⟩⟩

/-- **The roots on the discs come from those on the curve**: a ratio of the roots before and after a
run of steps gives an element of the root of the run, and the product of two of these is the value
of `χ` at the product of the ratios. -/
theorem exists_root_square {A : RootedGlobalChain.{u, u + 1} L}
    {B : RootedColourChain.{u, u + 1} k H X} (x : ((partMaps @χ hχ).obj (op A)).obj (.inl B))
    (D : RootSet B.colourChain.chain.operation) :
    ∃ r : x.chain.RootRatio D →ₛₗ[x.chain.map.hom.toRingHom] B.rootModule D,
      ∀ (u v : x.chain.RootRatio D) (w : x.chain.LineRatio L D.before D.after rfl rfl),
        x.chain.IsRatioProduct D u v w → B.square D (r u ⊗ₜ r v) = χ x.chain D w :=
  ⟨x.root D, x.root_square D⟩

/-- These elements span the root of the run. -/
theorem exists_root_span {A : RootedGlobalChain.{u, u + 1} L}
    {B : RootedColourChain.{u, u + 1} k H X} (x : ((partMaps @χ hχ).obj (op A)).obj (.inl B))
    (D : RootSet B.colourChain.chain.operation) :
    ∃ r : x.chain.RootRatio D →ₛₗ[x.chain.map.hom.toRingHom] B.rootModule D,
      Submodule.span B.colourChain.chain.algebra (Set.range r) = ⊤ ∧
        ∀ (u v : x.chain.RootRatio D) (w : x.chain.LineRatio L D.before D.after rfl rfl),
          x.chain.IsRatioProduct D u v w → B.square D (r u ⊗ₜ r v) = χ x.chain D w :=
  ⟨x.root D, x.span_root D, x.root_square D⟩

/-- **The roots are data**: where an odd number of steps is run through a map to a chain on discs is
not the only one over its map of operations and algebras. -/
theorem exists_ne_toColour [CharZero k] (A : RootedGlobalChain.{u, u + 1} L)
    (B : RootedColourChain.{u, u + 1} k H X) [Nontrivial B.point.chain.algebra]
    (D : RootSet B.point.chain.operation) (hD : Odd D.carrier.ncard)
    (f : (Collage.left A : HeckeChain @χ hχ) ⟶ .right (.inl B)) :
    ∃ g : (Collage.left A : HeckeChain @χ hχ) ⟶ .right (.inl B),
      (HeckeChain.toBase @χ hχ).map g = (HeckeChain.toBase @χ hχ).map f ∧ g ≠ f :=
  DiscRestrictions.exists_ne D hD f

/-- To a scalar output a map of operations and algebras is a map of chains, and only one. -/
theorem existsUnique_toScalar (A : RootedGlobalChain.{u, u + 1} L) (s : ScalarPoint k)
    (g : (HeckeChain.toBase @χ hχ).obj (.left A) ⟶
      (HeckeChain.toBase @χ hχ).obj (.right (.inr s))) :
    ∃! f : (Collage.left A : HeckeChain @χ hχ) ⟶ .right (.inr s),
      (HeckeChain.toBase @χ hχ).map f = g :=
  ⟨g, rfl, fun _ h => h⟩

/-- Nothing goes from a part back to the curve. -/
theorem isEmpty_toCurve (A : RootedGlobalChain.{u, u + 1} L) (b : PartChain k H X) :
    IsEmpty ((Collage.right b : HeckeChain @χ hχ) ⟶ .left A) :=
  ⟨fun f => PEmpty.elim f⟩

/-- **Example: a scalar that acts on the module.** There are chains over this operation, and they
map to the scalar. -/
theorem exists_toScalar [Flat (hopfGroup k H).hom]
    [LocallyOfFinitePresentation (hopfGroup k H).hom]
    {χ : RatioFamily.{u, u + 1} (StackLine.trivial (bunStack X (hopfGroup k H)))}
    {hχ : IsDetRatio @χ} (R : CommAlgCat.{u} k) :
    ∃ (A : RootedGlobalChain.{u, u + 1} (StackLine.trivial (bunStack X (hopfGroup k H))))
      (s : ScalarPoint k),
      A.chain.operation.src.scalars.card = 1 ∧
        Nonempty ((Collage.left A : HeckeChain @χ hχ) ⟶ .right (.inr s)) := by
  let P : SquareRootPoint (StackLine.trivial (bunStack X (hopfGroup k H))) :=
    ⟨⟨R, SchemeTorsor.trivial (hopfGroup k H) _⟩, ModuleCat.of R R,
      inferInstanceAs (Module.Invertible R R), LinearMap.mul R R,
      fun y => ⟨(1 : R) ⊗ₜ[R] y, one_mul (M := R) y⟩⟩
  obtain ⟨A, hA, -⟩ := RootedGlobalChain.Sanity.exists_rooted P HeckeExamples.scalarStep
    fun i => Fin.elim0 i
  obtain ⟨⟨σ, S, x, t, r, h₁, h₂⟩, root, inv, q, hq⟩ := A
  obtain rfl : σ = HeckeExamples.scalarStep := hA
  exact ⟨⟨⟨_, S, x, t, r, h₁, h₂⟩, root, inv, q, hq⟩, (HeckeExamples.scalar, S), rfl,
    ⟨(show ((_, S) : HeckeOperationWithAlgebra k) ⟶ (HeckeExamples.scalar.whole, S) from
      (HeckeExamples.toScalar, 𝟙 S))⟩⟩

/-! ## The bundles with roots -/

/-- At a chain without points the bundle with its root is that of any cut. -/
theorem bunRoots_obj (A : RootedGlobalChain.{u, u + 1} L)
    (h : HeckeChain.IsBunLevel @χ hχ (.left A)) (D : GlobalCut A.chain.operation) :
    (HeckeChain.bunRoots @χ hχ).obj ⟨.left A, h⟩ = A.rootPoint D :=
  congrArg A.rootPoint (GlobalCut.eq_of_isEmpty (HeckeChain.isEmpty_colours h.1).1 _ D)

/-- Every point of the gerbe is one of them, up to an isomorphism of algebras. -/
theorem exists_bunRoots_over (P : SquareRootPoint L) :
    ∃ (c : (HeckeChain.IsBunLevel @χ hχ).FullSubcategory)
      (f : P ⟶ (HeckeChain.bunRoots @χ hχ).obj c), IsIso (BunPoint.Hom.map f.point) := by
  let ρ : ModuleOperation.{u + 1} :=
    ⟨HeckeActionOperad.moduleObject 0, HeckeActionOperad.moduleObject 0, 𝟙 _⟩
  obtain ⟨A, hA, hc⟩ := RootedGlobalChain.Sanity.exists_rooted P ρ fun i => Fin.elim0 i
  obtain ⟨⟨σ, S, x, t, r, h₁, h₂⟩, root, inv, q, hq⟩ := A
  obtain rfl : σ = ρ := hA
  exact ⟨⟨.left _, rfl, rfl⟩, hc _⟩

/-- Changing all signs is `-1` on the bundle with its root. -/
theorem bunRoots_map_negEnd (A : RootedGlobalChain.{u, u + 1} L)
    (h : HeckeChain.IsBunLevel @χ hχ (.left A)) :
    (HeckeChain.bunRoots @χ hχ).map (X := ⟨.left A, h⟩) (Y := ⟨.left A, h⟩)
        (ObjectProperty.homMk
          ((Collage.inclLeft (P := partMaps @χ hχ)).map (RootedGlobalChain.Sanity.negEnd A))) =
      (gerbeNeg L).hom.app ((HeckeChain.bunRoots @χ hχ).obj ⟨.left A, h⟩) := by
  refine HeckeChain.rootMap_neg χ hχ (RootedGlobalChain.Sanity.negEnd A) rfl
    (fun {D c} h e x => ?_) h h
  exact (SquareRootPoint.comp_root _ _ x).trans
    ((SquareRootPoint.Hom.root (RootedGlobalChain.castPoint e)).map_neg x)

/-- The chains without points are the points of the gerbe of square roots. -/
theorem isEquivalence_bunRoots : (HeckeChain.bunRoots @χ hχ).IsEquivalence where
  faithful := ⟨fun {c c'} f g h => by
    obtain ⟨A | B | s, hc⟩ := c
    · obtain ⟨A' | B | s, hc'⟩ := c'
      · exact ObjectProperty.hom_ext _ (PlainChain.hom_ext hc hc' _ _ h)
      · exact (HeckeChain.isEmpty_colours hc'.2).1.elim B.operation.root
      · exact (HeckeChain.isEmpty_colours hc'.2).2.elim s.1.root
    · exact (HeckeChain.isEmpty_colours hc.2).1.elim B.operation.root
    · exact (HeckeChain.isEmpty_colours hc.2).2.elim s.1.root⟩
  full := ⟨fun {c c'} m => by
    obtain ⟨A | B | s, hc⟩ := c
    · obtain ⟨A' | B | s, hc'⟩ := c'
      · obtain ⟨f, h, e⟩ := PlainChain.exists_hom hc hc' _ _ m
        exact ⟨ObjectProperty.homMk f, e⟩
      · exact (HeckeChain.isEmpty_colours hc'.2).1.elim B.operation.root
      · exact (HeckeChain.isEmpty_colours hc'.2).2.elim s.1.root
    · exact (HeckeChain.isEmpty_colours hc.2).1.elim B.operation.root
    · exact (HeckeChain.isEmpty_colours hc.2).2.elim s.1.root⟩
  essSurj := ⟨fun P => ⟨⟨.left (SingleBundle.rootedChain P), rfl, rfl⟩,
    ⟨(asIso (SingleBundle.toStart P)).symm⟩⟩⟩

/-- Example: for the trivial line with the algebra as root the square of `1` is `1`. -/
theorem bunRoots_square_one
    {χ : RatioFamily.{u, u + 1} (StackLine.trivial (bunStack X (hopfGroup k H)))}
    {hχ : IsDetRatio @χ} (A : GlobalChain.{u, u + 1} X (hopfGroup k H))
    (h : HeckeChain.IsBunLevel @χ hχ (.left (DetRatioTrivialGroup.unitGlobal A))) :
    ((HeckeChain.bunRoots @χ hχ).obj ⟨.left (DetRatioTrivialGroup.unitGlobal A), h⟩).square
      (1 : A.algebra) (1 : A.algebra) = (1 : A.algebra) :=
  mul_one (1 : A.algebra)

/-! ## The points of the local spaces -/

/-- The chains of the points and simplices of the local spaces are kept, as chains on discs. -/
theorem keptColour_chain :
    ∃ c : pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
        (automorphicPoints.toOperation k H X) ⟶ nerve (RootedColourChain.{u, u + 1} k H X),
      globalAutomorphicPoints.keptColour @χ hχ ≫ globalAutomorphicPoints.toChains @χ hχ =
          c ≫ nerveMap (CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight) ∧
        c ≫ nerveMap (RootedColourChain.toPoint k H X) =
          pullback.snd _ _ ≫ automorphicPoints.toChains k H X :=
  ⟨keptColourChains k H X, pullback.lift_snd _ _ _, rfl⟩

/-- Chains on discs are determined by their images among all chains. -/
theorem colourChain_injective {n : ℕ}
    {c c' : ComposableArrows (RootedColourChain.{u, u + 1} k H X) n}
    (h : (c ⋙ CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight :
      ComposableArrows (HeckeChain @χ hχ) n) =
        c' ⋙ CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight) : c = c' := by
  let I : RootedColourChain.{u, u + 1} k H X ⥤ HeckeChain @χ hχ :=
    CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight
  have key : ∀ {a b a' b' : RootedColourChain.{u, u + 1} k H X} (_ : a = a') (_ : b = b')
      (g : a ⟶ b) (g' : a' ⟶ b'), HEq (I.map g) (I.map g') → HEq g g' := by
    rintro a b _ _ rfl rfl g g' hg
    exact heq_of_eq (congrArg ULift.down (eq_of_heq hg))
  have ho : ∀ i, c.obj i = c'.obj i := fun i =>
    Sum.inl_injective (Collage.right.inj (CategoryTheory.Functor.congr_obj h i))
  exact CategoryTheory.Functor.hext ho fun i j f =>
    key (ho i) (ho j) _ _ (CategoryTheory.Functor.hcongr_hom h f)

/-- The operations of chains on discs are those of their chains of points. -/
theorem toPoint_toOperation {n : ℕ} (c : ComposableArrows (RootedColourChain.{u, u + 1} k H X) n) :
    (c ⋙ RootedColourChain.toPoint k H X) ⋙ RootedChainPoint.toChain k H X ⋙
        ChainPoint.toOperation =
      (c ⋙ RootedColourChain.toOperation k H X) ⋙ ColourOperation.toFactorisation := by
  refine CategoryTheory.Functor.ext (fun i => (c.obj i).operation_eq) fun i j f => ?_
  have key : ∀ {a a' b b' : FactorisationOperation.{u + 1}} (M : a ⟶ b) (N : a' ⟶ b')
      (p : a = a') (q : b = b'), eqToHom p.symm ≫ M ≫ eqToHom q = N →
        M = eqToHom p ≫ N ≫ eqToHom q.symm := by
    intro a a' b b' M N p q e
    subst p q
    simpa using e
  exact key _ _ _ _ (RootedColourChain.Hom.operation_eq (c.map f))

/-- The maps to the points whose chains are on discs are those through the local spaces, each for
one map there. -/
theorem existsUnique_keptColour {T : SSet.{u + 1}} (w : T ⟶ (globalAutomorphicPoints @χ hχ).left)
    (c : T ⟶ nerve (RootedColourChain.{u, u + 1} k H X))
    (h : w ≫ globalAutomorphicPoints.toChains @χ hχ =
      c ≫ nerveMap (CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight)) :
    ∃! v, v ≫ globalAutomorphicPoints.keptColour @χ hχ = w := by
  let I : RootedColourChain.{u, u + 1} k H X ⥤ HeckeChain @χ hχ :=
    CategoryTheory.Sum.inl_ _ _ ⋙ Collage.inclRight
  let o : T ⟶ nerve ColourOperation.{u + 1} :=
    c ≫ LanglandsSpectral.smallNerveMap (RootedColourChain.toOperation k H X)
  let a := w ≫ globalAutomorphicPoints.toAlgebras @χ hχ
  -- The operations and the algebras of `w` are those of `c`.
  have hb : w ≫ (globalAutomorphicPoints @χ hχ).hom ≫ reducedHeckeChains (k := k) =
      c ≫ nerveMap (I ⋙ HeckeChain.toBase @χ hχ) := by
    have e : (globalAutomorphicPoints @χ hχ).hom ≫ reducedHeckeChains (k := k) =
      globalAutomorphicPoints.toChains @χ hχ ≫ nerveMap (HeckeChain.toBase @χ hχ) :=
      pullback.condition
    rw [e]
    exact congrArg (· ≫ nerveMap (HeckeChain.toBase @χ hχ)) h
  have hb' : ∀ (n : SimplexCategoryᵒᵖ) (t : T.obj n),
      (reducedHeckeChains (k := k)).app n ((globalAutomorphicPoints @χ hχ).hom.app n (w.app n t)) =
        (show ComposableArrows (RootedColourChain.{u, u + 1} k H X) n.unop.len from c.app n t) ⋙
          I ⋙ HeckeChain.toBase @χ hχ := fun n t => congrArg (fun φ => φ.app n t) hb
  have ho : w ≫ globalAutomorphicPoints.toOperation @χ hχ =
      o ≫ nerveMap (KeptOperation.toWhole HeckeActionOperad.algebraEmbedding.{u + 1}) :=
    SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun t =>
      congrArg (fun b : ComposableArrows (HeckeOperationWithAlgebra k) n.unop.len =>
        b ⋙ CategoryTheory.Prod.fst _ _) (hb' n t)
  have hy : lift (o ≫ nerveMap (ColourOperation.toFactorisation.{u + 1})) a ≫
      reducedChains (k := k) = (c ≫ nerveMap (RootedColourChain.toPoint k H X)) ≫
        nerveMap (RootedChainPoint.toBase k H X) :=
    SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun t =>
      congrArg₂ (fun (a : ComposableArrows FactorisationOperation.{u + 1} n.unop.len)
        (b : ComposableArrows (CommAlgCat.{u} k) n.unop.len) => a.prod' b)
          (toPoint_toOperation (c.app n t)).symm
          (congrArg (fun b : ComposableArrows (HeckeOperationWithAlgebra k) n.unop.len =>
            b ⋙ CategoryTheory.Prod.snd _ _) (hb' n t))
  -- The map to the local spaces with the chains `c` and the algebras of `w`.
  let y : T ⟶ (automorphicPoints k H X).left := pullback.lift _ _ hy
  have hy₁ : y ≫ automorphicPoints.toOperation k H X =
      o ≫ nerveMap (ColourOperation.toFactorisation.{u + 1}) :=
    (pullback.lift_fst_assoc _ _ hy _).trans (lift_fst _ _)
  have hy₂ : y ≫ automorphicPoints.toAlgebras k H X = a :=
    (pullback.lift_fst_assoc _ _ hy _).trans (lift_snd _ _)
  have hy₃ : y ≫ automorphicPoints.toChains k H X =
      c ≫ nerveMap (RootedColourChain.toPoint k H X) := pullback.lift_snd _ _ hy
  let p := pullback.fst (nerveMap (ColourOperation.toFactorisation.{u + 1}))
    (automorphicPoints.toOperation k H X)
  let q := pullback.snd (nerveMap (ColourOperation.toFactorisation.{u + 1}))
    (automorphicPoints.toOperation k H X)
  have hk : globalAutomorphicPoints.keptColour @χ hχ ≫ globalAutomorphicPoints.toChains @χ hχ =
      keptColourChains k H X ≫ nerveMap I := pullback.lift_snd _ _ _
  have hc : ∀ v : T ⟶ pullback (nerveMap (ColourOperation.toFactorisation.{u + 1}))
      (automorphicPoints.toOperation k H X), v ≫ p = o →
        v ≫ q ≫ automorphicPoints.toChains k H X = c ≫ nerveMap (RootedColourChain.toPoint k H X) →
          v ≫ keptColourChains k H X = c := fun v h₁ h₂ =>
    SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun t => by
      have key : ∀ (b : ComposableArrows (RootedColourChain.{u, u + 1} k H X) n.unop.len)
          (τ : ComposableArrows ColourOperation.{u + 1} n.unop.len)
          (d : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) n.unop.len) (e),
          τ = b ⋙ RootedColourChain.toOperation k H X → d = b ⋙ RootedColourChain.toPoint k H X →
            RootedColourChain.ofChains τ d e = b := by
        rintro b _ _ e rfl rfl
        rfl
      exact key (c.app n t) _ _ (keptColourChains_compat k H X n (v.app n t))
        (congrArg (fun φ => φ.app n t) h₁) (congrArg (fun φ => φ.app n t) h₂)
  refine ⟨pullback.lift o y hy₁.symm, pullback.hom_ext
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_, fun v hv => ?_⟩
  · refine Eq.trans ?_ ho.symm
    exact (congrArg (pullback.lift o y hy₁.symm ≫ ·)
      (globalAutomorphicPoints.keptColour_toOperation χ hχ)).trans
        (pullback.lift_fst_assoc _ _ hy₁.symm _)
  · exact (congrArg (pullback.lift o y hy₁.symm ≫ ·)
      (globalAutomorphicPoints.keptColour_toAlgebras χ hχ)).trans
        ((pullback.lift_snd_assoc _ _ hy₁.symm _).trans hy₂)
  · refine Eq.trans ?_ h.symm
    refine (congrArg (pullback.lift o y hy₁.symm ≫ ·) hk).trans ?_
    exact congrArg (· ≫ nerveMap I) (hc _ (pullback.lift_fst _ _ hy₁.symm)
      ((pullback.lift_snd_assoc _ _ hy₁.symm _).trans hy₃))
  · have hv' : v ≫ keptColourChains k H X = c :=
      SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun t =>
        colourChain_injective (χ := χ) (hχ := hχ) (congrArg (fun φ => φ.app n t)
          ((congrArg (v ≫ ·) hk).symm.trans
            ((congrArg (· ≫ globalAutomorphicPoints.toChains @χ hχ) hv).trans h)))
    have h₁ : v ≫ p = o :=
      congrArg (· ≫ LanglandsSpectral.smallNerveMap (RootedColourChain.toOperation k H X)) hv'
    refine pullback.hom_ext (h₁.trans (pullback.lift_fst _ _ hy₁.symm).symm)
      (Eq.trans ?_ (pullback.lift_snd _ _ hy₁.symm).symm)
    refine pullback.hom_ext (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_
    · refine Eq.trans ?_ hy₁.symm
      exact (congrArg (v ≫ ·) pullback.condition.symm).trans
        (congrArg (· ≫ nerveMap (ColourOperation.toFactorisation.{u + 1})) h₁)
    · refine Eq.trans ?_ hy₂.symm
      exact (congrArg (v ≫ ·) (globalAutomorphicPoints.keptColour_toAlgebras χ hχ)).symm.trans
        (congrArg (· ≫ globalAutomorphicPoints.toAlgebras @χ hχ) hv)
    · exact (congrArg (· ≫ nerveMap (RootedColourChain.toPoint k H X)) hv').trans hy₃.symm

end LanglandsStatement.GlobalAutomorphicPointsSanity

end
