import Canon.LanglandsStatement.SatakeFunctor.AutomorphicFamily.Witnesses.Convolution
import Canon.DerivedGeometry.NegatedSheaves.Sanity
import Canon.Lemmas.LanglandsTheory.BaseColourCrystals
import Canon.Lemmas.LanglandsTheory.HalfTwist.BaseRoots
import Canon.Lemmas.LanglandsTheory.HalfTwist.ConstantLoops
import Canon.Lemmas.LanglandsTheory.HalfTwist.HeckeWitness
import Canon.Lemmas.LanglandsTheory.HalfTwist.SplitRootSets
import Canon.Lemmas.ClassicalLanglands.Semistable.ProjectiveLineCurve
import Canon.Lemmas.LanglandsTheory.DiscSectionsExamples.SpecialLinear
import Canon.Lemmas.LanglandsTheory.Grassmannian.Examples
import Canon.Lemmas.LanglandsTheory.Hecke.ColourCrystals
import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Fibrations
import Canon.Lemmas.LanglandsTheory.LoopFamilies.RationalPoint
import Canon.Lemmas.LanglandsTheory.UnitAssociative.SpaceMorphisms
import Canon.Lemmas.LanglandsTheory.UnitSection.Point
import Canon.Lemmas.LanglandsSpectral.SL.UnitAlgebraSection
import Canon.Lemmas.LanglandsStatement.GrassmannianValueFixtures
import Canon.Lemmas.LanglandsStatement.TrivialGroupChain
import Canon.Lemmas.LanglandsStatement.ZeroSatakeFixtures
import Canon.Lemmas.SatakeTheory.Existence.JoinOperations
import Canon.Lemmas.SatakeTheory.HeckeColourSheaf.TorusSheaf

/-!
# Tests for the half-twisted crystals over the operations

* A point over an operation and an animated algebra is a chain over that operation and over a
  reduced algebra; for the trivial group one is over every tuple.
* The points form a left fibration, so their strict fibres are homotopy fibres: over each operation
  the de Rham prestack of its chains.  Over one step at a rational point of a curve they are the
  double cosets of the loops by the group over the disc, and two steps compose these by the product
  of loops.
* Over one colour the sheaves are the D-modules on the local Hecke stack with its gerbe of roots.
* A chain of one step has the change of sign of its root, an involution; the identity is none
  when `2` is invertible, and none exists on a chain of two steps or over a base output.
* A loop changes signs only over an output of Hecke kind; constant loops change none, and for
  the trivial group there are loops that do.  Over outputs of base kind alone every sheaf is
  half-twisted.  The zero modules are half-twisted over every tuple; the algebras are not over a
  colour of Hecke kind, where the loop would have to act on them by the identity.  On a curve some
  half-twisted sheaf over such a colour is not zero at a point of it, for the trivial group and for
  every torus.
* Every point over a Hecke colour of a tuple has exactly one loop changing the sign of its root,
  so the twist is asked at each of them, at whichever place the colour stands.
* The family has all the edges between its objects.
* Over base colours the family is the crystals on tuples, and each chain of operations is that of a
  chain of sheaves.
* A sheaf has values at the chains of modifications over the parts of the operation to which it
  projects, so over a join of steps at those that make the steps in this order.
* An edge of sheaves over two steps is, at each dg point over both, a map from the tensor product
  of the values of its source at the steps to the value of its target at their composite.  For the
  structure sheaves there is such an edge of isomorphisms.
-/

noncomputable section

namespace LanglandsStatement.AutomorphicFamilySanity

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory
open scoped TensorProduct

open FactorisationOperation GrassmannianValueFixtures

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- The chain of a point lies over the operation of the point and over the reduced quotient of
`π₀` of its algebra. -/
theorem chain_over (v : (automorphicPoints k H X).left _⦋0⦌) :
    let A : RootedChainPoint.{u, u + 1} k H X :=
      ((automorphicPoints.toChains k H X).app _ v : ComposableArrows _ 0).left
    A.chain.operation =
        ((automorphicPoints.toOperation k H X).app _ v : ComposableArrows _ 0).left ∧
      A.chain.algebra = ((animatedAlgebras.reducedPiZero k).app _
        ((automorphicPoints.toAlgebras k H X).app _ v) : ComposableArrows _ 0).left := by
  intro A
  have h := congrArg (fun φ => (φ.app _ v : ComposableArrows (OperationWithAlgebra k) 0).left)
    (pullback.condition (f := reducedChains (k := k))
      (g := nerveMap (RootedChainPoint.toBase k H X)))
  exact ⟨(congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩

/-- So its algebra is reduced. -/
theorem isReduced_algebra (v : (automorphicPoints k H X).left _⦋0⦌) :
    IsReduced (((automorphicPoints.toChains k H X).app _ v :
      ComposableArrows (RootedChainPoint.{u, u + 1} k H X) 0).left.chain.algebra : Type u) := by
  rw [(chain_over v).2]
  exact Ideal.isRadical_iff_quotient_reduced _ |>.1 (Ideal.radical_isRadical _)

/-- A point for every chain with roots over the reduced quotient. -/
theorem exists_point (a : (animatedAlgebras k) _⦋0⦌) (A : RootedChainPoint.{u, u + 1} k H X)
    (h : A.chain.algebra =
      ((animatedAlgebras.reducedPiZero k).app _ a : ComposableArrows _ 0).left) :
    ∃ v : (automorphicPoints k H X).left _⦋0⦌,
      ((automorphicPoints.toChains k H X).app _ v : ComposableArrows _ 0).left = A ∧
        (automorphicPoints.toAlgebras k H X).app _ v = a := by
  let z : (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k) _⦋0⦌ :=
    (ComposableArrows.mk₀ A.chain.operation, a)
  let c : (nerve (RootedChainPoint.{u, u + 1} k H X)) _⦋0⦌ := ComposableArrows.mk₀ A
  have h₀ : (reducedChains (k := k)).app _ z = (nerveMap (RootedChainPoint.toBase k H X)).app _ c :=
    ComposableArrows.ext₀ (Prod.ext rfl h.symm)
  have e : SSet.yonedaEquiv.symm z ≫ reducedChains (k := k) =
      SSet.yonedaEquiv.symm c ≫ nerveMap (RootedChainPoint.toBase k H X) :=
    (SSet.yonedaEquiv_symm_comp _ _).trans
      ((congrArg _ h₀).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
  let w := SSet.yonedaEquiv (pullback.lift _ _ e)
  have h₁ : (pullback.fst (reducedChains (k := k))
      (nerveMap (RootedChainPoint.toBase k H X))).app _ w = z :=
    (congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ e)).trans (Equiv.apply_symm_apply _ z)
  have h₂ : (pullback.snd (reducedChains (k := k))
      (nerveMap (RootedChainPoint.toBase k H X))).app _ w = c :=
    (congrArg SSet.yonedaEquiv (pullback.lift_snd _ _ e)).trans (Equiv.apply_symm_apply _ c)
  exact ⟨w, congrArg ComposableArrows.left h₂, congrArg Prod.snd h₁⟩

/-- A point is an algebra with a chain with roots over its reduced quotient, and nothing more. -/
theorem existsUnique_point (a : (animatedAlgebras k) _⦋0⦌) (A : RootedChainPoint.{u, u + 1} k H X)
    (h : A.chain.algebra =
      ((animatedAlgebras.reducedPiZero k).app _ a : ComposableArrows _ 0).left) :
    ∃! v : (automorphicPoints k H X).left _⦋0⦌,
      ((automorphicPoints.toChains k H X).app _ v : ComposableArrows _ 0).left = A ∧
        (automorphicPoints.toAlgebras k H X).app _ v = a := by
  obtain ⟨v, hv, ha⟩ := exists_point a A h
  refine ⟨v, ⟨hv, ha⟩, fun w ⟨hw, hwa⟩ => pullback_ext _ _ (Prod.ext ?_ (hwa.trans ha.symm))
    (ComposableArrows.ext₀ (hw.trans hv.symm))⟩
  exact ComposableArrows.ext₀ ((chain_over w).1.symm.trans
    ((congrArg (fun B : RootedChainPoint.{u, u + 1} k H X => B.chain.operation)
      (hw.trans hv.symm)).trans (chain_over v).1))

/-- **Over a base colour there are tuples and nothing else**: with no node and no run, a point
over an algebra is no more than a chain over its reduced quotient. -/
theorem existsUnique_point_of_base (a : (animatedAlgebras k) _⦋0⦌)
    (B : ChainPoint.{u, u + 1} X (hopfGroup k H)) (hB : (colour B.operation).isHecke = false)
    (h : B.algebra = ((animatedAlgebras.reducedPiZero k).app _ a : ComposableArrows _ 0).left) :
    ∃! v : (automorphicPoints k H X).left _⦋0⦌,
      ((automorphicPoints.toChains k H X).app _ v : ComposableArrows _ 0).left.chain = B ∧
        (automorphicPoints.toAlgebras k H X).app _ v = a := by
  obtain ⟨A, rfl, hA⟩ := LanglandsTheory.existsUnique_rooted_of_isHecke_eq_false B hB
  obtain ⟨v, ⟨hv, ha⟩, hu⟩ := existsUnique_point a A h
  exact ⟨v, ⟨congrArg (·.chain) hv, ha⟩, fun w ⟨hw, hwa⟩ => hu w ⟨hA _ hw, hwa⟩⟩

section Convolution

open LanglandsTheory LanglandsTheory.RationalPoint

variable {Y : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve Y.hom]

/-- **The local Hecke spaces of a reductive group are a left fibration** over the operations and
the algebras: the strict fibre product is one up to homotopy, and the fibres are groupoids. -/
theorem leftFibrations_hom [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) : SSet.leftFibrations (automorphicPoints k H Y).hom :=
  MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
    (IsPullback.of_hasPullback (reducedChains (k := k))
      (nerveMap (RootedChainPoint.toBase k H Y))).flip (leftFibrations_chains hH).1

/-- The reduced quotient of `π₀` of an animated algebra. -/
abbrev reducedOf (a : (animatedAlgebras k) _⦋0⦌) : CommAlgCat.{u} k :=
  ((animatedAlgebras.reducedPiZero k).app _ a : ComposableArrows _ 0).left

/-- The chain with roots of a point. -/
abbrev chainOf (v : (automorphicPoints k H Y).left _⦋0⦌) : RootedChainPoint.{u, u + 1} k H Y :=
  ((automorphicPoints.toChains k H Y).app _ v : ComposableArrows _ 0).left

variable (H) in
/-- The points over the operation `ρ` and the animated algebra `a` with all labels at the rational
point `y` of the curve. -/
abbrev PointAt (a : (animatedAlgebras k) _⦋0⦌) (y : testScheme (CommAlgCat.of k k) ⟶ Y)
    (ρ : FactorisationOperation.{u + 1}) : Type _ :=
  {v : (automorphicPoints k H Y).left _⦋0⦌ //
    (automorphicPoints k H Y).hom.app _ v = (ComposableArrows.mk₀ ρ, a) ∧
      ∀ i, (chainOf v).chain.points i = testHom (CommAlgCat.ofHom (Algebra.ofId k _)) ≫ y}

variable {a : (animatedAlgebras k) _⦋0⦌} {y : testScheme (CommAlgCat.of k k) ⟶ Y}
  {ρ ρ' : FactorisationOperation.{u + 1}}

/-- An edge joins the points that is `f` on the operations and constant on the algebras. -/
def HasEdge (f : ρ ⟶ ρ') (v : PointAt H a y ρ) (w : PointAt H a y ρ') : Prop :=
  ∃ e : (automorphicPoints k H Y).left _⦋1⦌, (automorphicPoints k H Y).left.δ 1 e = v.1 ∧
    (automorphicPoints k H Y).left.δ 0 e = w.1 ∧ (automorphicPoints k H Y).hom.app _ e =
      (ComposableArrows.mk₁ f, (animatedAlgebras k).σ 0 a)

/-- The algebra of the chain of a point. -/
theorem algebra_chainOf (v : PointAt H a y ρ) : (chainOf v.1).chain.algebra = reducedOf a :=
  have h : (automorphicPoints.toAlgebras k H Y).app _ v.1 = a := congrArg Prod.snd v.2.1
  (chain_over v.1).2.trans (congrArg reducedOf h)

/-- The chain of a point lies at the rational point. -/
theorem isAt_chainOf (ha : Function.Bijective (algebraMap k (reducedOf a))) (v : PointAt H a y ρ) :
    IsAt y (chainOf v.1).chain :=
  ⟨by rwa [algebra_chainOf v], v.2.2⟩

/-- And over the operation. -/
theorem operation_chainOf (v : PointAt H a y ρ) : (chainOf v.1).chain.operation = ρ :=
  have h : (automorphicPoints.toOperation k H Y).app _ v.1 = ComposableArrows.mk₀ ρ :=
    congrArg Prod.fst v.2.1
  (chain_over v.1).1.trans (congrArg ComposableArrows.left h)

/-- The image of an edge that is constant on the algebras. -/
theorem reducedChains_mk (f : ρ ⟶ ρ') (a : (animatedAlgebras k) _⦋0⦌) :
    (reducedChains (k := k)).app (op ⦋1⦌) (ComposableArrows.mk₁ f, (animatedAlgebras k).σ 0 a) =
      ComposableArrows.mk₁ ((f, 𝟙 (reducedOf a)) :
        ((ρ, reducedOf a) : OperationWithAlgebra k) ⟶ (ρ', reducedOf a)) := by
  have h : (animatedAlgebras.reducedPiZero k).app _ ((animatedAlgebras k).σ 0 a) =
      ComposableArrows.mk₁ (𝟙 (reducedOf a)) :=
    (SSet.σ_naturality_apply (animatedAlgebras.reducedPiZero k) 0 a).trans
      ((congrArg ((nerve _).σ 0) (ComposableArrows.ext₀ rfl :
        ((animatedAlgebras.reducedPiZero k).app _ a : ComposableArrows _ 0) =
          ComposableArrows.mk₀ (reducedOf a))).trans (nerve.σ₀_mk₀_eq _))
  refine (congrArg (fun d : ComposableArrows (CommAlgCat.{u} k) 1 =>
    (ComposableArrows.mk₁ f).prod' d) h).trans (ComposableArrows.ext₁ rfl rfl ?_)
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Edges are morphisms of chains over maps of operations. -/
theorem hasEdge_iff (ha : Function.Bijective (algebraMap k (reducedOf a)))
    (f : ρ ⟶ ρ') (v : PointAt H a y ρ) (w : PointAt H a y ρ') :
    HasEdge f v w ↔ ∃ m : chainOf v.1 ⟶ chainOf w.1,
      ChainPoint.toOperation.IsHomLift f (RootedChainPoint.Hom.chain m) := by
  refine (exists_edge_iff (v.2.1.trans ?_) (w.2.1.trans ?_) (reducedChains_mk f a)).trans
    (exists_congr fun m => (isHomLift_toBase_iff m).trans (and_iff_left
      (isHomLift_toAlgebra _ ha (algebra_chainOf v) (algebra_chainOf w))))
  · exact Prod.ext (ComposableArrows.ext₀ rfl) (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) a).symm
  · exact Prod.ext (ComposableArrows.ext₀ rfl) (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) a).symm

variable (k H) in
/-- The double cosets of the group of loops by the group over the disc. -/
abbrev LoopCosets : Type _ :=
  DoubleCoset.Quotient ((ArcGroup.toLoopGroup k H k).range : Set (LoopGroup k H k))
    (ArcGroup.toLoopGroup k H k).range

/-- Some point over two steps has `p` and `q` as its steps and `r` as their composite. -/
def IsComposite (p : PointAt H a y (oneStep (0 : Fin 2))) (q : PointAt H a y (oneStep (1 : Fin 2)))
    (r : PointAt H a y (oneStep (0 : Fin 1))) : Prop :=
  ∃ v : PointAt H a y twoSteps,
    HasEdge (toStep 0) v p ∧ HasEdge (toStep 1) v q ∧ HasEdge toComposite v r

/-- **The local Hecke stack and its convolution**: over one step at a rational point the points are,
up to isomorphism, the double cosets of the group of loops by the group over the disc, and points
over the first of two steps, over the second and over their composite come from one over both steps
exactly when they are the classes of some loops `g` and `g'` and of `g * g'`. -/
theorem exists_doubleCosets [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) (a : (animatedAlgebras k) _⦋0⦌)
    (ha : Function.Bijective (algebraMap k (reducedOf a)))
    (y : testScheme (CommAlgCat.of k k) ⟶ Y) :
    ∃ c : ∀ {n : ℕ} (s : Fin n), PointAt H a y (oneStep s) → LoopCosets k H,
      (∀ {n : ℕ} (s : Fin n),
        Function.Surjective (c s) ∧ ∀ v w, c s v = c s w ↔ HasEdge (𝟙 _) v w) ∧
      ∀ p q r, IsComposite p q r ↔ ∃ g g' : LoopGroup k H k,
        c 0 p = Quotient.mk _ g ∧ c 1 q = Quotient.mk _ g' ∧ c 0 r = Quotient.mk _ (g * g') := by
  classical
  obtain ⟨φ, ψ, hφ⟩ := exists_coordinate y
  have hw {ρ : FactorisationOperation.{u + 1}} {hρ U h h'} : IsWhole (stage ρ hρ U h h') :=
    ⟨rfl, rfl⟩
  have hl {n : ℕ} (s : Fin n) (v : PointAt H a y (oneStep s)) :
      ∃ g, HasRootedLoop ψ (chainOf v.1) (before s) (after s) g := by
    obtain ⟨g, -, h, -, -⟩ := exists_hasRootedLoop_mul φ ψ (isAt_chainOf ha v) (operation_chainOf v)
      (hw : IsWhole (before s)) (hw : IsWhole (after s)) (hw : IsWhole (after s))
    exact ⟨g, h⟩
  choose l hl using @hl
  have hc {n : ℕ} (s : Fin n) (v : PointAt H a y (oneStep s)) (g : LoopGroup k H k) :
      (Quotient.mk (DoubleCoset.setoid (arcs k H : Set (LoopGroup k H k)) (arcs k H)) (l s v) =
        Quotient.mk _ g) ↔ HasRootedLoop ψ (chainOf v.1) (before s) (after s) g :=
    Quotient.eq.trans ((hl s v).iff_doubleCoset hφ (isAt_chainOf ha v) hw hw g).symm
  have he {ρ : FactorisationOperation.{u + 1}} [Subsingleton (Label ρ)] {n : ℕ} {s : Fin n}
      {f : ρ ⟶ oneStep s} {b c : ChainNode ρ} (hb : (before s).lift f = b)
      (hc : (after s).lift f = c) (hb' : IsWhole b) (hc' : IsWhole c) (v : PointAt H a y ρ)
      (w : PointAt H a y (oneStep s)) :
      HasEdge f v w ↔ HasRootedLoop ψ (chainOf v.1) b c (l s w) := by
    subst hb hc
    exact (hasEdge_iff ha f v w).trans (exists_rootedHom_iff hH hφ (isAt_chainOf ha v)
      (isAt_chainOf ha w) f (operation_chainOf v) hw hw hb' hc' (before_le_or_after_le s)
      (fun _ => offNode_le_of_le s) (hl s w))
  have hp {ρ : FactorisationOperation.{u + 1}} {A : RootedChainPoint.{u, u + 1} k H Y}
      (h : A.chain.operation = ρ) (h' : A.chain.algebra = reducedOf a) (hA : IsAt y A.chain) :
      ∃ v : PointAt H a y ρ, chainOf v.1 = A := by
    obtain ⟨v, rfl, hv⟩ := exists_point a A h'
    refine ⟨⟨v, Prod.ext (ComposableArrows.ext₀ ?_) hv, hA.2⟩, rfl⟩
    exact (chain_over v).1.symm.trans h
  refine ⟨fun s v => Quotient.mk _ (l s v), fun s => ⟨fun q => ?_, fun v w => ?_⟩, fun p q r =>
    ⟨?_, ?_⟩⟩
  · obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    obtain ⟨A, h, h', hA, hg⟩ := exists_rootedChain ψ hH (ρ := oneStep s) rfl (fun b hb c hc e =>
      absurd (((heckeInputs_oneStep s).le hb).trans ((heckeInputs_oneStep s).le hc).symm) e) ha
        fun U => if s ∈ U then g else 1
    obtain ⟨v, rfl⟩ := hp h h' hA
    refine ⟨v, (hc s v g).2 ?_⟩
    have n₀ : s ∉ (before s).inputs := fun h => h
    have n₁ : s ∈ (after s).inputs := (heckeInputs_oneStep s).ge rfl
    have e := hg (hw : IsWhole (before s)) (hw : IsWhole (after s))
    rwa [if_neg n₀, if_pos n₁, inv_one, one_mul] at e
  · exact (hc s v (l s w)).trans
      (he (ChainNode.lift_id _) (ChainNode.lift_id _) hw hw v w).symm
  · rintro ⟨v, hvp, hvq, hvr⟩
    obtain ⟨g, g', h₁, h₂, h₃⟩ := exists_hasRootedLoop_mul φ ψ (isAt_chainOf ha v)
      (operation_chainOf v) (hw : IsWhole (twoStage 0)) (hw : IsWhole (twoStage 1))
      (hw : IsWhole (twoStage 2))
    have hv := isAt_chainOf ha v
    refine ⟨g, g', Quotient.sound (HasRootedLoop.iff_doubleCoset hφ hv hw hw ?_ g |>.1 h₁),
      Quotient.sound (HasRootedLoop.iff_doubleCoset hφ hv hw hw ?_ g' |>.1 h₂),
      Quotient.sound (HasRootedLoop.iff_doubleCoset hφ hv hw hw ?_ (g * g') |>.1 h₃)⟩
    · exact (he (before_lift_toStep 0) (after_lift_toStep 0) hw hw v p).1 hvp
    · exact (he (before_lift_toStep 1) (after_lift_toStep 1) hw hw v q).1 hvq
    · exact (he before_lift_toComposite after_lift_toComposite hw hw v r).1 hvr
  · rintro ⟨g, g', h₁, h₂, h₃⟩
    obtain ⟨A, h, h', hA, hg⟩ := exists_rootedChain ψ hH (ρ := twoSteps) rfl
      (fun (b : Fin 2) _ (c : Fin 2) _ e => (lt_or_gt_of_ne e).imp (fun h => ⟨(0 : Fin 1), h⟩)
        fun h => ⟨(0 : Fin 1), h⟩) ha
        fun U : Set (Fin 2) => if 1 ∈ U then g * g' else if 0 ∈ U then g else 1
    obtain ⟨v, rfl⟩ := hp h h' hA
    have n₀ (b : Fin 2) : b ∉ (twoStage 0).inputs := Nat.not_lt_zero b.val
    have n₁ : (0 : Fin 2) ∈ (twoStage 1).inputs ∧ (1 : Fin 2) ∉ (twoStage 1).inputs :=
      ⟨Nat.one_pos, lt_irrefl 1⟩
    have n₂ : (1 : Fin 2) ∈ (twoStage 2).inputs := Nat.one_lt_two
    have e₁ := hg (hw : IsWhole (twoStage 0)) (hw : IsWhole (twoStage 1))
    have e₂ := hg (hw : IsWhole (twoStage 1)) (hw : IsWhole (twoStage 2))
    have e₃ := hg (hw : IsWhole (twoStage 0)) (hw : IsWhole (twoStage 2))
    rw [if_neg (n₀ 1), if_neg (n₀ 0), if_neg n₁.2, if_pos n₁.1, inv_one, one_mul] at e₁
    rw [if_neg n₁.2, if_pos n₁.1, if_pos n₂, inv_mul_cancel_left] at e₂
    rw [if_neg (n₀ 1), if_neg (n₀ 0), if_pos n₂, inv_one, one_mul] at e₃
    refine ⟨v, (he (before_lift_toStep 0) (after_lift_toStep 0) hw hw v p).2 ?_,
      (he (before_lift_toStep 1) (after_lift_toStep 1) hw hw v q).2 ?_,
      (he before_lift_toComposite after_lift_toComposite hw hw v r).2 ?_⟩
    · exact (e₁.iff_doubleCoset hφ hA hw hw _).2 (Quotient.exact h₁.symm)
    · exact (e₂.iff_doubleCoset hφ hA hw hw _).2 (Quotient.exact h₂.symm)
    · exact (e₃.iff_doubleCoset hφ hA hw hw _).2 (Quotient.exact h₃.symm)

end Convolution

/-- For the trivial group a point over every operation and every tuple. -/
theorem exists_trivial_point (a : (animatedAlgebras k) _⦋0⦌) (ρ : FactorisationOperation.{u + 1})
    (x : Label ρ → (testScheme
      ((animatedAlgebras.reducedPiZero k).app _ a : ComposableArrows _ 0).left ⟶ X))
    (hx : IsClusterDisjoint X (colour ρ) x) :
    ∃ v : (automorphicPoints k k X).left _⦋0⦌,
      ((automorphicPoints.toChains k k X).app _ v : ComposableArrows _ 0).left =
        TrivialGroupChain.rooted ρ x hx :=
  (exists_point a (TrivialGroupChain.rooted ρ x hx) rfl).imp fun _ h => h.1

/-- The change of sign needs a root, so a Hecke output. -/
theorem isHecke_of_isNegation {A : RootedChainPoint.{u, u + 1} k H X} {f : A ⟶ A}
    (hf : RootedChainPoint.IsNegation f) : (colour A.chain.operation).isHecke = true :=
  hf.1.some.isHecke

/-- Twice the change of sign is the identity. -/
theorem isNegation_comp_self {A : RootedChainPoint.{u, u + 1} k H X} {f : A ⟶ A}
    (hf : RootedChainPoint.IsNegation f) : f ≫ f = 𝟙 A := by
  obtain ⟨-, -, hc, hr⟩ := hf
  refine RootedChainPoint.Hom.ext'
    (show ChainPoint.Hom.comp f.chain f.chain = ChainPoint.Hom.id A.chain by
      rw [hc, ChainPoint.Hom.id_comp]) fun {D D'} h h' x => ?_
  obtain rfl := RootSet.isComap_id_iff.1 h'
  have e : RootSet.IsComap f.chain.operation D D := by rw [hc]; exact RootSet.isComap_id_iff.2 rfl
  refine (RootedChainPoint.Hom.comp_root f f h e e x).trans ?_
  rw [hr e rfl, hr e rfl, RootedChainPoint.rootCast_rfl, RootedChainPoint.rootCast_rfl, neg_neg]
  rfl

/-- An invertible module over a non-zero algebra in which `2` is a unit has an element that is
not its own negative. -/
theorem false_of_eq_neg {R : Type u} [CommRing R] [Nontrivial R] (h2 : IsUnit (2 : R))
    (M : Type u) [AddCommGroup M] [Module R M] [Module.Invertible R M] (h : ∀ x : M, x = -x) :
    False := by
  have hz : ∀ x : M, x = 0 := fun x => (h2.smul_eq_zero).1 (by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.1 (h x))
  have : Subsingleton (Module.Dual R M ⊗[R] M) := ⟨fun a b => by
    have h0 : ∀ t : Module.Dual R M ⊗[R] M, t = 0 := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => rfl
      | tmul y w => rw [hz w, TensorProduct.tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    rw [h0 a, h0 b]⟩
  exact not_subsingleton R
    (Module.Invertible.bijective (R := R) (M := M)).surjective.subsingleton

/-- The identity is no change of sign where `2` is invertible. -/
theorem not_isNegation_id (A : RootedChainPoint.{u, u + 1} k H X) [Nontrivial A.chain.algebra]
    (h2 : IsUnit (2 : A.chain.algebra)) : ¬ RootedChainPoint.IsNegation (𝟙 A) := by
  rintro ⟨⟨D⟩, -, -, hr⟩
  have := A.invertible D
  exact false_of_eq_neg h2 (A.root D) fun x => hr (RootSet.isComap_id_iff.2 rfl) rfl x

omit [IsProper X.hom] in
/-- Lines are squared by the change of sign as by the identity. -/
theorem neg_tmul_neg {R : Type u} [CommRing R] {M N : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] (x : M) (y : N) : (-x) ⊗ₜ[R] (-y) = x ⊗ₜ y := by
  rw [TensorProduct.neg_tmul, TensorProduct.tmul_neg, neg_neg]

/-- The change of sign of the root of a run, over the identity of chains. -/
def negRoot (A : RootedChainPoint.{u, u + 1} k H X) {D D' : RootSet A.chain.operation}
    (h : RootSet.IsComap (ChainPoint.Hom.id A.chain).operation D D') :
    A.root D →ₛₗ[(ChainPoint.Hom.id A.chain).map.hom.toRingHom] A.root D' :=
  -(RootedChainPoint.Hom.id A).root h

/-- It squares to the identity of relative determinants. -/
theorem isRootSquare_negRoot (A : RootedChainPoint.{u, u + 1} k H X)
    {D D' : RootSet A.chain.operation}
    (h : RootSet.IsComap (ChainPoint.Hom.id A.chain).operation D D') :
    ChainPoint.IsRootSquare (ChainPoint.Hom.id A.chain) h (A.isRoot D) (A.isRoot D')
      (negRoot A h) := by
  intro x y
  have e : negRoot A h x ⊗ₜ[A.chain.algebra] negRoot A h y =
      (RootedChainPoint.Hom.id A).root h x ⊗ₜ (RootedChainPoint.Hom.id A).root h y :=
    neg_tmul_neg _ _
  exact Eq.mpr (congrArg (ChainPoint.IsRunPushed _ h _) (congrArg (A.square D') e))
    ((RootedChainPoint.Hom.id A).root_square h x y)

/-- Its image spans. -/
theorem span_negRoot (A : RootedChainPoint.{u, u + 1} k H X)
    {D D' : RootSet A.chain.operation}
    (h : RootSet.IsComap (ChainPoint.Hom.id A.chain).operation D D') :
    Submodule.span A.chain.algebra (Set.range (negRoot A h)) = ⊤ := by
  obtain rfl := RootSet.isComap_id_iff.1 h
  exact top_unique fun x _ => Submodule.subset_span ⟨-x, neg_neg x⟩

omit [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [IsProper X.hom] in
/-- With one Hecke input a run is that input. -/
theorem eq_singleton {ρ : FactorisationOperation.{u + 1}} {a : Fin ρ.src.index.card}
    (ha : heckeInputs ρ = {a}) (D : RootSet ρ) : D.carrier = {a} :=
  Set.eq_singleton_iff_nonempty_unique_mem.2
    ⟨D.nonempty, fun _ hb => ha.subset (D.subset_heckeInputs hb)⟩

/-- A part of a tuple of colours is the identity of a colour: over one of Hecke kind it has one
Hecke input. -/
theorem exists_heckeInputs_part (σ : ComposableArrows FactorisationOperad.{u + 1} 0)
    (p : SubOperation FactorisationOperad.toFinPtd σ)
    (hp : (colour ((SubOperation.toOperation σ).obj p)).isHecke = true) :
    ∃ a, heckeInputs ((SubOperation.toOperation σ).obj p) = {a} := by
  obtain ⟨i, j, l, hij, hjl, root⟩ := p
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : l = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have e : ∀ a, (σ.map (homOfLE (hij.trans hjl))).index a = some a := fun a => by
    rw [show σ.map (homOfLE (hij.trans hjl)) = 𝟙 _ from σ.map_id _]
    rfl
  exact ⟨root, Set.eq_singleton_iff_unique_mem.2 ⟨⟨hp, e root⟩,
    fun a ha => Option.some_injective _ ((e a).symm.trans ha.2)⟩⟩

/-- A chain of one step has the change of sign. -/
theorem exists_isNegation (A : RootedChainPoint.{u, u + 1} k H X)
    (a : Fin A.chain.operation.src.index.card) (ha : heckeInputs A.chain.operation = {a}) :
    ∃ f : A ⟶ A, RootedChainPoint.IsNegation f := by
  have hD : Nonempty (RootSet A.chain.operation) :=
    ⟨{ carrier := heckeInputs A.chain.operation
       subset_heckeInputs := subset_rfl
       nonempty := ⟨a, ha ▸ rfl⟩
       mem_of_between := fun {a b c} _ _ h _ => by
        obtain ⟨d, -, hd⟩ := Relation.TransGen.tail'_iff.1 h
        exact (mem_heckeInputs_of_precedes hd).2 }⟩
  have hsplit : ∀ {D₁ D₂ D₃ : RootSet A.chain.operation}, ¬ RootSet.IsSplit D₁ D₂ D₃ :=
    fun {D₁ D₂ D₃} h => by
      obtain ⟨b, hb⟩ := D₁.nonempty
      obtain ⟨c, hc⟩ := D₂.nonempty
      have e : ∀ {D : RootSet A.chain.operation} {b}, b ∈ D.carrier → b = a := fun {D b} hb =>
        (ha.subset (D.subset_heckeInputs hb) : b ∈ ({a} : Set _))
      exact Set.disjoint_left.1 h.disjoint hb (by rw [e hb, ← e hc]; exact hc)
  exact ⟨⟨ChainPoint.Hom.id A.chain, negRoot A, span_negRoot A, isRootSquare_negRoot A,
    fun _ _ _ h _ _ _ => absurd h hsplit⟩, hD,
    ⟨fun D D' => RootSet.ext ((eq_singleton ha D).trans (eq_singleton ha D').symm)⟩,
    rfl, fun {D D'} h e x => rfl⟩

/-- There is one change of sign at most. -/
theorem isNegation_unique {A : RootedChainPoint.{u, u + 1} k H X} {f g : A ⟶ A}
    (hf : RootedChainPoint.IsNegation f) (hg : RootedChainPoint.IsNegation g) : f = g := by
  obtain ⟨-, -, hc, hr⟩ := hf
  obtain ⟨-, -, hc', hr'⟩ := hg
  refine RootedChainPoint.Hom.ext' (hc.trans hc'.symm) fun {D D'} h h' x => ?_
  have e : D = D' := RootSet.isComap_id_iff.1 (by rw [hc] at h; exact h)
  rw [hr h e x, hr' h' e x]

/-- For the trivial group the points over the identity of a colour have the change of sign. -/
theorem exists_isNegation_trivial {R : CommAlgCat.{u} k} (n : ℕ)
    (x : Fin (n + 1) → (testScheme R ⟶ X)) :
    ∃ f : TrivialGroupChain.rooted (identity (FactorisationColour.whole.{u + 1} n true)) x
        (fun _ _ h => absurd trivial h) ⟶
        TrivialGroupChain.rooted (identity (FactorisationColour.whole.{u + 1} n true)) x
          (fun _ _ h => absurd trivial h), RootedChainPoint.IsNegation f :=
  exists_isNegation _ (0 : Fin 1) (Set.eq_singleton_iff_unique_mem.2
    ⟨⟨rfl, rfl⟩, fun a _ => Subsingleton.elim (α := Fin 1) a 0⟩)

/-- A chain of two steps has none where `2` is invertible: the root of both steps is the product. -/
theorem not_isNegation_of_split {A : RootedChainPoint.{u, u + 1} k H X}
    [Nontrivial A.chain.algebra] (h2 : IsUnit (2 : A.chain.algebra))
    {D₁ D₂ D₃ : RootSet A.chain.operation} (h : RootSet.IsSplit D₁ D₂ D₃) (f : A ⟶ A) :
    ¬ RootedChainPoint.IsNegation f := by
  rintro ⟨-, -, hc, hr⟩
  have e : ∀ D, RootSet.IsComap f.chain.operation D D := fun D => by
    rw [hc]; exact RootSet.isComap_id_iff.2 rfl
  have := A.invertible D₃
  refine false_of_eq_neg h2 (A.root D₃) fun z => ?_
  obtain ⟨t, rfl⟩ := (A.mul_bijective h).2 z
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    have q := f.root_mul (e D₁) (e D₂) (e D₃) h h x y
    rw [hr (e D₁) rfl, hr (e D₂) rfl, hr (e D₃) rfl] at q
    simp only [RootedChainPoint.rootCast_rfl] at q
    exact (congrArg (A.mul h) (neg_tmul_neg x y)).symm.trans q.symm
  | add a b ha hb => rw [map_add, neg_add, ← ha, ← hb]

/-- Where `2` is invertible there is no change of sign on a chain with several runs, so asking for
one run adds nothing there. -/
theorem not_isNegation_of_ne {A : RootedChainPoint.{u, u + 1} k H X} [Nontrivial A.chain.algebra]
    (h2 : IsUnit (2 : A.chain.algebra)) {D D' : RootSet A.chain.operation} (h : D ≠ D')
    (f : A ⟶ A) : ¬ RootedChainPoint.IsNegation f :=
  have ⟨_, _, _, hs⟩ := LanglandsTheory.exists_isSplit_of_ne h
  not_isNegation_of_split h2 hs f

variable (k H X) in
/-- The operation of a dg point. -/
abbrev pointOperation :
    dgPointsOver (automorphicPoints.toAlgebras k H X) ⟶ nerve FactorisationOperation.{u + 1} :=
  pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X

variable (k H X) in
/-- The dg algebra of a dg point. -/
abbrev pointAlgebra : dgPointsOver (automorphicPoints.toAlgebras k H X) ⟶ DGAlgebra k :=
  pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)

variable (k H X) in
/-- The chain of a dg point. -/
abbrev pointChains :
    dgPointsOver (automorphicPoints.toAlgebras k H X) ⟶ nerve (RootedChainPoint.{u, u + 1} k H X) :=
  pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toChains k H X

variable (k H X) in
/-- The dg points over the parts of a tuple of colours. -/
abbrev tuplePoints (σ : ComposableArrows FactorisationOperad.{u + 1} 0) : SSet.{u + 1} :=
  partPoints (pointOperation k H X) σ

/-- The part of a dg point over the parts of a tuple. -/
abbrev tuplePart (σ : ComposableArrows FactorisationOperad.{u + 1} 0) :
    tuplePoints k H X σ ⟶ nerve (SubOperation FactorisationOperad.toFinPtd σ) :=
  pullback.fst (nerveMap (SubOperation.toOperation σ)) (pointOperation k H X)

/-- An edge of dg points over the parts of a tuple is constant on the part. -/
abbrev IsOverOnePart (σ : ComposableArrows FactorisationOperad.{u + 1} 0)
    (e : (tuplePoints k H X σ) _⦋1⦌) : Prop :=
  (tuplePart σ).app _ e = (nerve (SubOperation FactorisationOperad.toFinPtd σ)).σ 0
    ((nerve (SubOperation FactorisationOperad.toFinPtd σ)).δ 1 ((tuplePart σ).app _ e))

/-- The dg point of a dg point over the parts of a tuple. -/
abbrev tuplePoint (σ : ComposableArrows FactorisationOperad.{u + 1} 0) :
    tuplePoints k H X σ ⟶ dgPointsOver (automorphicPoints.toAlgebras k H X) :=
  pullback.snd (nerveMap (SubOperation.toOperation σ)) (pointOperation k H X)

section Crystals

open LanglandsTheory.ColourCrystals

variable {Y : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve Y.hom] [IsAlgClosed k]
  [CharZero k] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)

variable (Y) in
/-- The chains with roots over an operation, as a prestack in groupoids on algebras: over the
identity of a colour of Hecke kind with one label the local Hecke stack, with its gerbe of roots. -/
def heckePrestack (ρ : FactorisationOperation.{u + 1}) : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (Functor.Fiber.fiberInclusion
    (p := RootedChainPoint.toBase k H Y ⋙ CategoryTheory.Prod.fst _ _) (S := ρ) ⋙
      RootedChainPoint.toBase k H Y ⋙ CategoryTheory.Prod.snd _ _)
  exists_lift := (chainPrestack (LanglandsTheory.leftFibrations_chains hH).1 ρ).exists_lift
  isStronglyCocartesian :=
    (chainPrestack (LanglandsTheory.leftFibrations_chains hH).1 ρ).isStronglyCocartesian

variable (Y) in
/-- The points over an operation, as a prestack on animated algebras. -/
abbrev pointsOver (ρ : FactorisationOperation.{u + 1}) : Prestack k :=
  LanglandsSpectral.operationPrestack (automorphicPoints.toOperation k H Y)
    (automorphicPoints.toAlgebras k H Y)
    (leftFibrations_points (LanglandsTheory.leftFibrations_chains hH).1) ρ

/-- **Over each operation the space is the de Rham prestack** of the chains with roots over it. -/
theorem nonempty_deRham_iso (ρ : FactorisationOperation.{u + 1}) :
    Nonempty ((heckePrestack Y hH ρ).deRham ≅ pointsOver Y hH ρ) :=
  have hL := (LanglandsTheory.leftFibrations_chains hH).1
  ⟨LanglandsSpectral.operationFibreIso (LanglandsTheory.exists_isHomLift_of_leftFibrations hL)
    (LanglandsTheory.existsUnique_factor_of_leftFibrations hL) (isPullback_chains k H Y) _ ρ⟩

variable (Y) in
/-- The sheaves of the family over one colour. -/
abbrev colourSheaves (H : Type u) [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
    (c : FactorisationColour.{u + 1}) : (localHeckeSheaves k H Y).Subcomplex :=
  fibre (sheafFamily.proj (automorphicPoints.toOperation k H Y)
    (automorphicPoints.toAlgebras k H Y)) (nerveEquiv.symm (FactorisationOperad.single c))

variable {hH} in
/-- The sheaf has the values of the crystal on the Hecke stack, along a correspondence of points. -/
def HasValues {c : FactorisationColour.{u + 1}}
    (P : (Prestack.dgPoints (heckePrestack Y hH (identity c)).deRham : SSet.{u + 1}) ≅
      tuplePoints k H Y (ComposableArrows.mk₀ (FactorisationOperad.single c)))
    (x : (localHeckeSheaves k H Y) _⦋0⦌)
    (N : (Prestack.QCoh (heckePrestack Y hH (identity c)).deRham : SSet.{u + 1}) _⦋0⦌) : Prop :=
  ∃ h, x = ⟨_, P.inv ≫ Prestack.sectionMap _ N, h⟩

/-- **Over one colour the sheaves are the D-modules on the local Hecke stack**: the
quasi-coherent sheaves on its de Rham prestack, with the same values at all dg points. -/
theorem exists_crystals (c : FactorisationColour.{u + 1}) :
    ∃ (P : (Prestack.dgPoints (heckePrestack Y hH (identity c)).deRham : SSet.{u + 1}) ≅
        tuplePoints k H Y (ComposableArrows.mk₀ (FactorisationOperad.single c)))
      (F : (Prestack.QCoh (heckePrestack Y hH (identity c)).deRham : SSet.{u + 1}) ⟶
        colourSheaves Y H c),
      IsEquivalence F ∧ ∀ N, HasValues P (F.app _ N).1 N :=
  ⟨partsIso (LanglandsTheory.leftFibrations_chains hH).1 c, crystals _ c, isEquivalence_crystals _ c,
    exists_crystals_eq _ c⟩

end Crystals

/-- The part of a point has a Hecke output. -/
abbrev IsOverHecke (σ : ComposableArrows FactorisationOperad.{u + 1} 0)
    (v : (tuplePoints k H X σ) _⦋0⦌) : Prop :=
  (colour ((SubOperation.toOperation σ).obj
    ((tuplePart σ).app _ v : ComposableArrows _ 0).left)).isHecke = true

variable [CharZero k]

omit [CharZero k] [IsProper X.hom] in
/-- An edge lies in a full subcomplex exactly when its two ends do. -/
theorem edge_mem_fullSubcomplex_iff (Y : SSet.{u + 1}) (P : Set (Y _⦋0⦌)) (e : Y _⦋1⦌) :
    e ∈ (fullSubcomplex Y P).obj _ ↔
      Y.δ 0 e ∈ (fullSubcomplex Y P).obj _ ∧ Y.δ 1 e ∈ (fullSubcomplex Y P).obj _ := by
  refine ⟨fun h => ⟨(fullSubcomplex Y P).map _ h, (fullSubcomplex Y P).map _ h⟩, fun h v => ?_⟩
  have hv : v = SimplexCategory.δ 0 ∨ v = SimplexCategory.δ 1 := by
    obtain h0 | h1 : (v.toOrderHom (0 : Fin 1)).val = 0 ∨ (v.toOrderHom (0 : Fin 1)).val = 1 := by
      have := (v.toOrderHom (0 : Fin 1)).isLt
      change _ < 2 at this
      omega
    · refine Or.inr (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact Fin.ext h0
    · refine Or.inl (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      exact Fin.ext h1
  rcases hv with rfl | rfl
  · simpa [SimplicialObject.δ] using h.1 (𝟙 _)
  · simpa [SimplicialObject.δ] using h.2 (𝟙 _)

/-- An edge lies in the family exactly when its two ends do. -/
theorem edge_mem_iff (e : (localHeckeSheaves k H X) _⦋1⦌) :
    e ∈ (automorphicFamily k H X).obj _ ↔
      (localHeckeSheaves k H X).δ 0 e ∈ (automorphicFamily k H X).obj _ ∧
        (localHeckeSheaves k H X).δ 1 e ∈ (automorphicFamily k H X).obj _ :=
  edge_mem_fullSubcomplex_iff _ _ e

omit [CharZero k] in
/-- The chain at the start of a loop changing the signs. -/
theorem chains_δ_of_isNegationLoop {e : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋1⦌}
    {A : RootedChainPoint.{u, u + 1} k H X} {f : A ⟶ A}
    (h : (automorphicPoints.toChains k H X).app _
      ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ e) =
        ComposableArrows.mk₁ f) :
    ((automorphicPoints.toChains k H X).app _
      ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _
        ((dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 1 e)) :
          ComposableArrows _ 0).left = A :=
  congrArg (fun c : ComposableArrows _ 0 => c.left)
    ((congrArg ((automorphicPoints.toChains k H X).app _)
      (SSet.δ_naturality_apply _ (1 : Fin 2) e)).trans
      ((SSet.δ_naturality_apply _ (1 : Fin 2) _).trans
        (congrArg ((nerve (RootedChainPoint.{u, u + 1} k H X)).δ 1) h)))

omit [CharZero k] in
/-- A loop changes signs only over operations with an output of Hecke kind. -/
theorem isHecke_of_isNegationLoop (e : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋1⦌)
    (he : IsNegationLoop e) :
    (colour (((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X).app _
        ((dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 1 e) :
          ComposableArrows _ 0).left)).isHecke = true := by
  obtain ⟨-, -, A, f, hf, h⟩ := he
  let v := (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app (op ⦋0⦌)
    ((dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 1 e)
  exact (congrArg (fun ρ => (colour ρ).isHecke) ((chain_over v).1.symm.trans
    (congrArg (fun B : RootedChainPoint.{u, u + 1} k H X => B.chain.operation)
      (chains_δ_of_isNegationLoop h)))).trans (isHecke_of_isNegation hf)

/-- A constant loop changes no sign at a point over a non-zero algebra. -/
theorem not_isNegationLoop_degenerate
    (y : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    [Nontrivial (((automorphicPoints.toChains k H X).app _
      ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ y) :
        ComposableArrows (RootedChainPoint.{u, u + 1} k H X) 0).left.chain.algebra : Type u)] :
    ¬ IsNegationLoop ((dgPointsOver (automorphicPoints.toAlgebras k H X)).σ 0 y) := by
  rintro ⟨-, -, A, f, hf, h⟩
  rw [SSet.σ_naturality_apply, SSet.σ_naturality_apply] at h
  let v : ComposableArrows (RootedChainPoint.{u, u + 1} k H X) 0 :=
    (automorphicPoints.toChains k H X).app _
      ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ y)
  have h' : ComposableArrows.mk₁ (𝟙 v.left) = ComposableArrows.mk₁ f :=
    ((congrArg ((nerve (RootedChainPoint.{u, u + 1} k H X)).σ 0)
      (ComposableArrows.ext₀ rfl : v = ComposableArrows.mk₀ v.left)).trans
        (nerve.σ₀_mk₀_eq v.left)).symm.trans h
  obtain rfl : v.left = A := congrArg (fun c : ComposableArrows _ 1 => c.left) h'
  obtain rfl : f = 𝟙 _ := by
    have e := Functor.congr_hom h'.symm (homOfLE (Fin.zero_le (1 : Fin 2)))
    exact e.trans ((Category.id_comp _).trans (Category.comp_id _))
  refine not_isNegation_id _ ?_ hf
  have h2 := (isUnit_iff_ne_zero.2 (two_ne_zero : (2 : k) ≠ 0)).map
    (algebraMap k v.left.chain.algebra)
  rwa [map_ofNat] at h2

omit [CharZero k] in
/-- A negation loop is the identity of the chain of modifications and sends every root to its
opposite; done twice it is the identity. -/
theorem isNegationLoop_sign (e : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋1⦌)
    (he : IsNegationLoop e) :
    ∃ (A : RootedChainPoint.{u, u + 1} k H X) (f : A ⟶ A),
      (automorphicPoints.toChains k H X).app _
          ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ e) =
        ComposableArrows.mk₁ f ∧
      f.chain = ChainPoint.Hom.id A.chain ∧ f ≫ f = 𝟙 A ∧
      ∀ {D : RootSet A.chain.operation} (h : RootSet.IsComap f.chain.operation D D) (x : A.root D),
        f.root h x = -x :=
  have ⟨_, _, A, f, hf, hc⟩ := he
  ⟨A, f, hc, hf.2.2.1, isNegation_comp_self hf, fun h x => hf.2.2.2 h rfl x⟩

omit [CharZero k] in
/-- Where a chain has two runs, so two roots, there is no negation loop. -/
theorem not_isNegationLoop_of_two_runs
    (e : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋1⦌)
    {D D' : RootSet ((automorphicPoints.toChains k H X).app _
      ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _
        ((dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 1 e)) :
          ComposableArrows (RootedChainPoint.{u, u + 1} k H X) 0).left.chain.operation}
    (hD : D ≠ D') : ¬ IsNegationLoop e := by
  rintro ⟨-, -, A, f, hf, hc⟩
  have hA := chains_δ_of_isNegationLoop hc
  revert D D'
  rw [hA]
  exact fun hD => hD (hf.2.1.elim _ _)

section BaseTuples

variable {ρ : FactorisationOperation.{u + 1}} (hρ : (colour ρ).isHecke = false)
  {R S : CommAlgCat.{u} k} (x : Label ρ → (testScheme R ⟶ X))
  (hx : IsClusterDisjoint X (colour ρ) x)

include hρ in
/-- A base output has no node. -/
theorem no_node (m : ChainNode ρ) : False := Bool.false_ne_true (hρ.symm.trans m.isHecke)

include hρ in
/-- A base output has no run, so no root. -/
theorem no_run (D : RootSet ρ) : False := Bool.false_ne_true (hρ.symm.trans D.isHecke)

/-- A disjoint tuple with some bundles at the (absent) nodes. -/
def baseChainOf (T : ∀ m : ChainNode ρ,
    SchemeTorsor (hopfGroup k H) (testScheme (PuncturedDiscData.functionsFunctor.obj (m.disc x)))) :
    ChainPoint.{u, u + 1} X (hopfGroup k H) where
  operation := ρ
  algebra := R
  points := x
  disjoint := hx
  torsor := T
  restrict {m} _ _ := (no_node hρ m).elim
  restrict_refl m := (no_node hρ m).elim
  restrict_trans {m} _ _ _ _ := (no_node hρ m).elim

/-- A disjoint tuple of points as a chain over a base output. -/
def baseChain : ChainPoint.{u, u + 1} X (hopfGroup k H) :=
  baseChainOf (H := H) hρ x hx fun m => (no_node hρ m).elim

/-- Chains without nodes map along maps of operations and algebras carrying the points. -/
def homOfNoNode {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (g : A.operation ⟶ B.operation)
    (φ : A.algebra ⟶ B.algebra) (hp : ∀ i, B.points i = testHom φ ≫ A.points (labelMap g i))
    (hB : ChainNode B.operation → False) : ChainPoint.Hom A B where
  operation := g
  map := φ
  points_eq := hp
  torsor m := (hB m).elim
  naturality {m} _ _ := (hB m).elim

/-- A chain without runs has its roots. -/
def rootless (A : ChainPoint.{u, u + 1} X (hopfGroup k H)) (hD : RootSet A.operation → False) :
    RootedChainPoint.{u, u + 1} k H X where
  chain := A
  root D := (hD D).elim
  invertible D := (hD D).elim
  square D := (hD D).elim
  square_bijective D := (hD D).elim
  mul {D} _ _ _ := (hD D).elim
  mul_bijective {D} _ _ _ := (hD D).elim
  square_mul {D} _ _ _ := (hD D).elim
  mul_mul {D} _ _ _ _ _ _ _ _ _ := (hD D).elim
  mul_swap {D} _ _ _ _ := (hD D).elim

/-- A map of chains without runs. -/
def rootlessMap {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} (f : ChainPoint.Hom A B)
    (hA : RootSet A.operation → False) (hB : RootSet B.operation → False) :
    rootless A hA ⟶ rootless B hB where
  chain := f
  root {D} _ _ := (hA D).elim
  span_root {D} _ _ := (hA D).elim
  root_square {D} _ _ := (hA D).elim
  root_mul {D} _ _ _ _ _ _ _ _ _ _ _ _ := (hA D).elim

variable (hc : ∀ i j, (colour ρ).cluster i j)

/-- A tuple of points over a base output with one cluster, as a point: there is nothing else. -/
def baseTuple : RootedChainPoint.{u, u + 1} k H X :=
  rootless (baseChainOf (H := H) hρ x (fun i j h => absurd (hc i j) h)
    fun m => (no_node hρ m).elim) (no_run hρ)

/-- A tuple restricts along every map of algebras. -/
def baseTupleMap (φ : R ⟶ S) :
    baseTuple (H := H) hρ x hc ⟶ baseTuple hρ (fun i => testHom φ ≫ x i) hc :=
  rootlessMap (homOfNoNode
    (A := baseChainOf (H := H) hρ x (fun i j h => absurd (hc i j) h) fun m => (no_node hρ m).elim)
    (B := baseChainOf hρ (fun i => testHom φ ≫ x i) (fun i j h => absurd (hc i j) h)
      fun m => (no_node hρ m).elim) (𝟙 ρ) φ
    (fun i => congrArg (fun j => testHom φ ≫ x j) (labelMap_id (ρ := ρ) i).symm) (no_node hρ))
    (no_run hρ) (no_run hρ)

omit [CharZero k] x in
/-- **Tuples pull back along every edge of animated algebras**: over a base output with one
cluster an edge of points goes, over each edge of algebras, from each tuple at its start to the
restricted tuple, so edges are base changes and need not be invertible. -/
theorem exists_edge_baseTuple (a : (animatedAlgebras k) _⦋1⦌)
    (y : Label ρ → (testScheme
      (((animatedAlgebras.reducedPiZero k).app _ a : ComposableArrows _ 1).left) ⟶ X)) :
    ∃ e : (automorphicPoints k H X).left _⦋1⦌, (automorphicPoints.toAlgebras k H X).app _ e = a ∧
      (automorphicPoints.toChains k H X).app _ e =
        ComposableArrows.mk₁ (baseTupleMap (H := H) hρ y hc
          ((animatedAlgebras.reducedPiZero k).app _ a : ComposableArrows _ 1).hom) := by
  let g := baseTupleMap (H := H) hρ y hc
    ((animatedAlgebras.reducedPiZero k).app _ a : ComposableArrows _ 1).hom
  let z : (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k) _⦋1⦌ :=
    (ComposableArrows.mk₁ (𝟙 ρ), a)
  have h : (reducedChains (k := k)).app _ z =
      (nerveMap (RootedChainPoint.toBase k H X)).app (op ⦋1⦌) (ComposableArrows.mk₁ g) := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact Prod.ext rfl rfl
  obtain ⟨w, hw, hw'⟩ := exists_pair _ _ _ _ h
  exact ⟨w, congrArg Prod.snd hw, hw'⟩

end BaseTuples

/-- The reduced quotient of `π₀` of a dg algebra. -/
abbrev reducedAlgebra (R : (DGAlgebra k) _⦋0⦌) : CommAlgCat.{u} k :=
  ((animatedAlgebras.reducedPiZero k).app _ ((toAnimated k).app _ R) :
    ComposableArrows (CommAlgCat.{u} k) 0).left

omit [CharZero k] in
/-- A change of sign over the reduced quotient of a dg algebra gives a negation loop. -/
theorem exists_isNegationLoop_over (R : (DGAlgebra k) _⦋0⦌) {A : RootedChainPoint.{u, u + 1} k H X}
    (h : A.chain.algebra = reducedAlgebra R) {f : A ⟶ A} (hf : RootedChainPoint.IsNegation f) :
    ∃ e : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋1⦌, IsNegationLoop e ∧
      (pointOperation k H X).app _ e =
        (nerve FactorisationOperation.{u + 1}).σ 0 (ComposableArrows.mk₀ A.chain.operation) ∧
      (pointAlgebra k H X).app _ e = (DGAlgebra k).σ 0 R ∧
      (pointChains k H X).app _ e = ComposableArrows.mk₁ f := by
  let S := nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k
  let s₀ : S _⦋0⦌ := (ComposableArrows.mk₀ A.chain.operation, (toAnimated k).app _ R)
  have h₀ : (reducedChains (k := k)).app _ s₀ =
      (nerveMap (RootedChainPoint.toBase k H X)).app (op ⦋0⦌) (ComposableArrows.mk₀ A) :=
    ComposableArrows.ext₀ (Prod.ext rfl h.symm)
  have hf' : (RootedChainPoint.toBase k H X).map f = 𝟙 _ := by
    refine Prod.ext ?_ ?_
    · exact congrArg (fun g : ChainPoint.Hom _ _ => g.operation) hf.2.2.1
    · exact congrArg (fun g : ChainPoint.Hom _ _ => g.map) hf.2.2.1
  have h₁ : (reducedChains (k := k)).app (op ⦋1⦌) (S.σ 0 s₀) =
      (nerveMap (RootedChainPoint.toBase k H X)).app (op ⦋1⦌) (ComposableArrows.mk₁ f) := by
    rw [SSet.σ_naturality_apply, h₀]
    exact (congrArg ((nerve (OperationWithAlgebra k)).σ 0)
      (ComposableArrows.ext₀ rfl :
        _ = ComposableArrows.mk₀ ((RootedChainPoint.toBase k H X).obj A))).trans
          ((nerve.σ₀_mk₀_eq _).trans (ComposableArrows.ext₁ rfl rfl
            (hf'.symm.trans ((Category.comp_id _).symm.trans (Category.id_comp _).symm))))
  obtain ⟨z, hz, hc⟩ := exists_pair _ _ _ _ h₁
  obtain ⟨e, he, hR⟩ := exists_pair (automorphicPoints.toAlgebras k H X) (toAnimated k) z
    ((DGAlgebra k).σ 0 R)
    ((congrArg Prod.snd hz).trans (SSet.σ_naturality_apply (toAnimated k) 0 R).symm)
  refine ⟨e, ⟨?_, ?_, A, f, hf, ?_⟩, ?_, hR, (congrArg _ he).trans hc⟩
  · rw [he]
    refine hz.trans ?_
    refine congrArg (S.σ 0) ?_
    exact ((congrArg (S.δ 1) hz).trans (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) s₀)).symm
  · rw [hR]
    exact congrArg _ (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) R).symm
  · rw [he]; exact hc
  · exact (congrArg (fun t => (automorphicPoints.toOperation k H X).app _ t) he).trans
      ((congrArg Prod.fst hz).trans rfl)

omit [CharZero k] in
/-- For the trivial group every tuple of points over the identity of a colour of Hecke kind has a
loop changing the sign of its root. -/
theorem exists_isNegationLoop (a : (DGAlgebra k) _⦋0⦌) (n : ℕ)
    (x : Fin (n + 1) → (testScheme (((animatedAlgebras.reducedPiZero k).app _
      ((toAnimated k).app _ a) : ComposableArrows (CommAlgCat.{u} k) 0).left) ⟶ X)) :
    ∃ e : (dgPointsOver (automorphicPoints.toAlgebras k k X)) _⦋1⦌, IsNegationLoop e :=
  let ⟨f, hf⟩ := exists_isNegation_trivial n x
  (exists_isNegationLoop_over a rfl (f := f) hf).imp fun _ h => h.1

/-- The family consists of the half-twisted sheaves. -/
theorem mem_automorphicFamily_iff (x : (localHeckeSheaves k H X) _⦋0⦌) :
    x ∈ (automorphicFamily k H X).obj _ ↔ IsHalfTwisted x :=
  InfinityCat.vertex_mem_fullSubcomplex_iff _

/-- A sheaf on parts with outputs of base kind only is half-twisted: there is no sign to change. -/
theorem isHalfTwisted_of_base (x : (localHeckeSheaves k H X) _⦋0⦌)
    (hx : ∀ v : (partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) x.1) _⦋0⦌,
      (colour (((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X).app _
          ((pullback.snd (nerveMap (SubOperation.toOperation x.1))
            (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
              automorphicPoints.toOperation k H X)).app _ v) :
            ComposableArrows _ 0).left)).isHecke = false) :
    IsHalfTwisted x := by
  intro e _ he
  have h := hx ((partPoints _ x.1).δ 1 e)
  rw [SSet.δ_naturality_apply] at h
  exact Bool.noConfusion ((isHecke_of_isNegationLoop _ he).symm.trans h)

/-- The projection sends a sheaf to the chain of tuples of colours over which it lives. -/
theorem proj_apply {d : SimplexCategoryᵒᵖ} (x : (automorphicFamily k H X : SSet.{u + 1}).obj d) :
    (automorphicFamily.proj k H X).app d x = x.1.1 :=
  rfl

/-- **Over base colours the family is the crystals on tuples**: a chain of sheaves that projects to
tuples of base colours is the pullback of exactly one chain of crystals on the tuples. -/
theorem existsUnique_of_proj_eq {n : ℕ} {σ : ComposableArrows FactorisationOperad.{u + 1} n}
    (hσ : ∀ i a, ((σ.obj i).colour a).isHecke = false)
    {x : (automorphicFamily k H X : SSet.{u + 1}) _⦋n⦌}
    (hx : (automorphicFamily.proj k H X).app _ x = σ) :
    ∃! y : (tupleSheaves X : SSet.{u + 1}) _⦋n⦌, (automorphicPullback H X).app _ y = x.1 := by
  subst hx
  exact LanglandsTheory.existsUnique_automorphicPullback_eq x.1 hσ

variable (k H X) in
/-- **Operations lift**: the projection has a section, of zero sheaves, so each chain of operations
is that of a chain of sheaves. -/
theorem exists_section_proj :
    ∃ s : nerve FactorisationOperad.{u + 1} ⟶ (automorphicFamily k H X : SSet.{u + 1}),
      s ≫ automorphicFamily.proj k H X = 𝟙 _ := by
  refine ⟨SSet.Subcomplex.lift (ZeroSatakeFixtures.zeroHeckeSheaves H X) ?_,
    ZeroSatakeFixtures.zeroHeckeSheaves_proj H X⟩
  exact range_le_fullSubcomplex _ fun _ => ZeroSatakeFixtures.isHalfTwisted_zero _

/-- A sheaf over an operation has a value at a dg point: the point lies over one of its parts. -/
abbrev HasValueAt {n : ℕ} (x : (automorphicFamily k H X : SSet.{u + 1}) _⦋n⦌)
    (v : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌) : Prop :=
  ∃ w : (partPoints (pointOperation k H X) x.1.1) _⦋0⦌,
    (pullback.snd (nerveMap (SubOperation.toOperation x.1.1)) (pointOperation k H X)).app _ w = v

/-- **Where a sheaf lives**: one that projects to the operations `σ` has values exactly at the
chains of modifications over the parts of `σ`. -/
theorem hasValueAt_iff {n : ℕ} {σ : ComposableArrows FactorisationOperad.{u + 1} n}
    {x : (automorphicFamily k H X : SSet.{u + 1}) _⦋n⦌}
    (hx : (automorphicFamily.proj k H X).app _ x = σ)
    (v : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌) :
    HasValueAt x v ↔ ∃ p : SubOperation FactorisationOperad.toFinPtd σ,
      (SubOperation.toOperation σ).obj p =
        ((pointOperation k H X).app _ v : ComposableArrows _ 0).left := by
  subst hx
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨((pullback.fst (nerveMap (SubOperation.toOperation x.1.1))
        (pointOperation k H X)).app _ w : ComposableArrows _ 0).left,
      congrArg ComposableArrows.left (ConcreteCategory.congr_hom (NatTrans.congr_app
        (pullback.condition (f := nerveMap (SubOperation.toOperation x.1.1))
          (g := pointOperation k H X)) (op ⦋0⦌)) w)⟩
  · rintro ⟨p, hp⟩
    obtain ⟨w, -, hw⟩ := exists_pair (nerveMap (SubOperation.toOperation x.1.1))
      (pointOperation k H X) (ComposableArrows.mk₀ p) v (ComposableArrows.ext₀ hp)
    exact ⟨w, hw⟩

omit [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [IsProper X.hom]
  [CharZero k] in
/-- Different orders of steps are different operations. -/
theorem joinSteps_injective {n : ℕ} :
    Function.Injective (SatakeTheory.joinSteps.{u} n) := fun o o' h => by
  have hb : ∀ a a' : Fin (n + 1), o a < o a' ↔ o' a < o' a' := fun a a' =>
    iff_of_eq (congrFun (congrFun (congrFun (congrFun
      (congrArg FactorisationOperad.Hom.before h) (0 : Fin 1)) (0 : Fin (n + 1))) a) a')
  let e : Fin (n + 1) ≃o Fin (n + 1) := StrictMono.orderIsoOfSurjective (o.symm.trans o')
    (fun a b hab => (hb _ _).1 (by simpa using hab)) (o.symm.trans o').surjective
  refine Equiv.ext fun a => ?_
  have := DFunLike.congr_fun (Subsingleton.elim e (OrderIso.refl _)) (o a)
  simpa [e] using this.symm

/-- **The steps come in the order of the operation**: at a chain that makes `n + 1` steps in the
order `o'` a sheaf over the join of these steps in the order `o` has a value only if `o' = o`. -/
theorem hasValueAt_join_iff {n : ℕ} {o o' : Equiv.Perm (Fin (n + 1))}
    {x : (automorphicFamily k H X : SSet.{u + 1}) _⦋1⦌}
    (hx : (automorphicFamily.proj k H X).app _ x =
      ComposableArrows.mk₁ (SatakeTheory.joinSteps.{u + 1} n o))
    (v : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (hv : ((pointOperation k H X).app _ v : ComposableArrows _ 0).left =
      ⟨_, _, SatakeTheory.joinSteps n o', (0 : Fin 1)⟩) :
    HasValueAt x v ↔ o' = o := by
  rw [hasValueAt_iff hx, hv]
  constructor
  · rintro ⟨⟨i, j, l, hij, hjl, r⟩, hp⟩
    have hn : i = l → o' = o := fun h => by
      subst h
      have hc := congrArg (fun ρ : FactorisationOperation.{u + 1} =>
        ρ.src.index.card = ρ.tgt.index.card) hp
      obtain rfl : n = 0 := Nat.succ_injective (hc.mp rfl)
      exact Subsingleton.elim (α := Equiv.Perm (Fin 1)) _ _
    obtain rfl | h : l = i ∨ i < l := (hij.trans hjl).eq_or_lt.imp Eq.symm id
    · exact hn rfl
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ l = 1 :=
      (by decide : ∀ i l : Fin (1 + 1), i < l → i = 0 ∧ l = 1) i l h
    exact joinSteps_injective (eq_of_heq (Operation.mk.inj hp).2.2.1).symm
  · rintro rfl
    exact ⟨⟨0, 0, 1, le_rfl, Fin.zero_le _, (0 : Fin 1)⟩, rfl⟩

/-- **What convolution is**: an edge of sheaves over two steps has at each dg point over both one
value that is a map from the tensor product of the values of its source at the two steps to the
value of its target at their composite. -/
theorem existsUnique_convolutionMap (x : (localHeckeSheaves k H X) _⦋1⦌)
    (hx : x.1 = ComposableArrows.mk₁ joinTwo)
    (v : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋0⦌)
    (hv : (pointOperation k H X).app _ v = ComposableArrows.mk₀ twoSteps) :
    ∃! m : (moduleFamily k) _⦋1⦌,
      IsValueAt x ((dgPointsOver (automorphicPoints.toAlgebras k H X)).σ 0 v) m ∧
        IsConvolutionMap ((localHeckeSheaves k H X).δ 1 x) ((localHeckeSheaves k H X).δ 0 x)
          v m :=
  existsUnique_value_joinTwo x hx v hv

/-- For a reductive group each dg point has its parts, over the same algebra. -/
theorem exists_isPart {Y : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve Y.hom]
    [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
    {ρ ρ' : FactorisationOperation.{u + 1}} (f : ρ ⟶ ρ')
    (v : (dgPointsOver (automorphicPoints.toAlgebras k H Y)) _⦋0⦌)
    (hv : (pointOperation k H Y).app _ v = ComposableArrows.mk₀ ρ) :
    ∃ e, IsPart (pointOperation k H Y) f v e ∧
      (pointAlgebra k H Y).app _ e = (DGAlgebra k).σ 0 ((pointAlgebra k H Y).app _ v) := by
  let z := (pullback.fst (automorphicPoints.toAlgebras k H Y) (toAnimated k)).app _ v
  let R := (pointAlgebra k H Y).app _ v
  have hR : (automorphicPoints.toAlgebras k H Y).app _ z = (toAnimated k).app _ R :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := automorphicPoints.toAlgebras k H Y) (g := toAnimated k)) (op ⦋0⦌)) v
  have hf : (nerve FactorisationOperation.{u + 1}).δ 1 (ComposableArrows.mk₁ f) =
    ComposableArrows.mk₀ ρ := ComposableArrows.ext₀ rfl
  obtain ⟨e₀, he₀, he₀'⟩ := (leftFibrations_hom (Y := Y) hH).exists_lift_edge z
    (ComposableArrows.mk₁ f, (animatedAlgebras k).σ 0 ((toAnimated k).app _ R))
    (Prod.ext (hf.trans hv.symm)
      ((SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _).trans hR.symm))
  obtain ⟨e, he, heR⟩ := exists_pair (automorphicPoints.toAlgebras k H Y) (toAnimated k) e₀
    ((DGAlgebra k).σ 0 R)
    ((congrArg Prod.snd he₀').trans (SSet.σ_naturality_apply (toAnimated k) 0 R).symm)
  refine ⟨e, ⟨pullback_ext _ _ ?_ ?_, ?_⟩, heR⟩
  · exact (SSet.δ_naturality_apply _ 1 e).trans ((congrArg _ he).trans he₀)
  · exact (SSet.δ_naturality_apply _ 1 e).trans ((congrArg _ heR).trans
      (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) R))
  · exact (congrArg ((automorphicPoints.toOperation k H Y).app _) he).trans (congrArg Prod.fst he₀')

/-- **The structure sheaves multiply**: along two steps there is an edge whose values are the
algebras and are isomorphisms out of the tensor products. -/
theorem exists_algebras_joinTwo :
    ∃ x : (localHeckeSheaves k H X) _⦋1⦌, x.1 = ComposableArrows.mk₁ joinTwo ∧
      (∀ v M, IsValueAt (m := 0) x v M → ∀ a, (tupleOf M).obj a = SemifreeModule.unit _) ∧
      ∀ v m, IsValueAt (m := 1) x v m → IsCoCartesianEdge (moduleFamilyProj k) m := by
  refine ⟨⟨ComposableArrows.mk₁ joinTwo,
    partPoints.base (pointOperation k H X) (pointAlgebra k H X) _ ≫
      LanglandsSpectral.UnitPower.section_ k, ?_, fun e _ => ?_⟩, rfl, ?_, ?_⟩
  · rw [Category.assoc, LanglandsSpectral.UnitPower.section_comp_proj, Category.comp_id]
  · exact LanglandsSpectral.UnitPower.isCoCartesianEdge_section _
  · rintro v _ ⟨w, -, rfl⟩ a
    rfl
  · rintro v _ ⟨w, -, rfl⟩
    exact LanglandsSpectral.UnitPower.isCoCartesianEdge_section _

omit [CharZero k] in
/-- A negation loop starts and ends at one point. -/
theorem δ_eq_of_isNegationLoop {e : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋1⦌}
    (he : IsNegationLoop e) :
    (dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 0 e =
      (dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 1 e := by
  obtain ⟨hz, hR, A, f, -, hc⟩ := he
  refine pullback_ext _ _ (pullback_ext _ _ ?_ ?_) ?_
  · change (automorphicPoints k H X).hom.app _ _ = (automorphicPoints k H X).hom.app _ _
    simp only [SSet.δ_naturality_apply]
    exact (congrArg ((nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k).δ 0) hz).trans
      (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _)
  · change (automorphicPoints.toChains k H X).app _ _ = (automorphicPoints.toChains k H X).app _ _
    simp only [SSet.δ_naturality_apply]
    exact (congrArg ((nerve (RootedChainPoint.{u, u + 1} k H X)).δ 0) hc).trans
      ((show (nerve _).δ 0 (ComposableArrows.mk₁ f) = (nerve _).δ 1 (ComposableArrows.mk₁ f) from
        ComposableArrows.ext₀ rfl).trans
          (congrArg ((nerve (RootedChainPoint.{u, u + 1} k H X)).δ 1) hc).symm)
  · simp only [SSet.δ_naturality_apply]
    exact (congrArg ((DGAlgebra k).δ 0) hR).trans (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) _)

omit [CharZero k] in
/-- A vertex of the family of modules is the vertex of its tuple. -/
theorem eq_tupleVertex (v : (moduleFamily k) _⦋0⦌) : v = tupleVertex (tupleOf v) := by
  let i₀ : SimplicialThickening (ULift.{u} (Fin 1)) := ⟨⟨0⟩⟩
  let w : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
    (moduleTuples k).Obj := v
  let w' : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
    (moduleTuples k).Obj := tupleVertex (tupleOf v)
  have hp : ∀ p : i₀ ⟶ i₀, p = 𝟙 i₀ := fun p => by
    ext t
    obtain rfl : t = ⟨0⟩ := Subsingleton.elim _ _
    exact ⟨fun _ => SimplicialThickening.Path.left (𝟙 i₀), fun _ => p.left⟩
  have hi : ∀ i : SimplicialThickening (ULift.{u} (Fin 1)), i = i₀ := fun i => by
    obtain ⟨⟨i⟩⟩ := i
    rw [Subsingleton.elim i 0]
  refine EnrichedFunctor.ext _ (fun i => by obtain rfl := hi i; rfl)
    (fun i j => ?_)
  obtain rfl := hi i
  obtain rfl := hi j
  refine (Category.comp_id _).trans ?_
  ext e τ
  refine (CoherentNerve.map_app_eq_constSimplex w (𝟙 _) hp e τ).trans
    (Eq.trans ?_ (CoherentNerve.map_app_eq_constSimplex w' (𝟙 _) hp e τ).symm)
  exact congrArg (fun g => CoherentNerve.constSimplex g e)
    (((CoherentNerve.underlying w).map_id _).trans ((CoherentNerve.underlying w').map_id _).symm)

/-- Negation of zero modules is homotopic to the identity. -/
theorem isNegationEdge_zero (R : (DGAlgebra k) _⦋0⦌) :
    Prestack.IsNegationEdge R ((zeroModules k).map.app _ R)
      ((moduleFamily k).σ 0 ((zeroModules k).map.app _ R)) := by
  set v := (zeroModules k).map.app _ R with hv
  have halg : (moduleFamilyToAlgebra k).app _ v = R :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (zeroModules k).toAlgebra (op ⦋0⦌)) R
  have hneg : (tupleOf v).negHom = 𝟙 _ := by
    refine Subtype.ext (NatTrans.ext (funext fun n => ?_))
    refine ModuleTuple.Hom.ext rfl rfl fun a x => ?_
    exact Finsupp.ext fun (i : PEmpty.{u + 1}) => i.elim
  have hedge : SemifreeTuple.negEdge (tupleOf v) =
      (moduleFamily k).σ 0 (tupleVertex (tupleOf v)) := by
    rw [SemifreeTuple.negEdge, hneg]
    exact ((SSet.σ_naturality_apply (CoherentNerve.ofNerve (moduleTuples k).Obj) (0 : Fin 1)
      (ComposableArrows.mk₀ (show (moduleTuples k).Obj from tupleOf v))).symm.trans
        (congrArg ((CoherentNerve.ofNerve (moduleTuples k).Obj).app (op ⦋1⦌))
          (nerve.σ₀_mk₀_eq _))).symm
  rw [← eq_tupleVertex v] at hedge
  refine ⟨(moduleFamily k).σ 0 ((moduleFamily k).σ 0 v), ?_, ?_, ?_, ?_⟩
  · refine (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2
      ⟨(SimplexCategory.σ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1)), ?_⟩
    rw [SSet.σ_naturality_apply, SSet.σ_naturality_apply, halg, op_comp, Functor.map_comp]
    rfl
  · exact (SSet.δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by simp) _).trans
      (congrArg _ (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) v))
  · exact (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 2)) _).trans hedge.symm
  · exact SSet.δ_comp_σ_self_apply (i := (0 : Fin 2)) _

/-- The zero modules are half-twisted. -/
theorem isHalfTwisted_zero (σ : ComposableArrows FactorisationOperad.{u + 1} 0) :
    IsHalfTwisted (sectionObject H X (zeroModules k) σ) := by
  intro e hq he
  let r := (pullback.snd (nerveMap (SubOperation.toOperation σ))
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X))
  let s := (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k))
  have hR : s.app _ (r.app _ e) = (DGAlgebra k).σ 0 ((DGAlgebra k).δ 1 (s.app _ (r.app _ e))) :=
    he.2.1
  let d := s.app _ (r.app _ e)
  have hd : s.app _ (r.app _ ((partPoints _ σ).δ 1 e)) = (DGAlgebra k).δ 1 d :=
    (congrArg (s.app _) (SSet.δ_naturality_apply r 1 e)).trans (SSet.δ_naturality_apply s 1 _)
  refine Eq.mpr (congrArg₂ (fun t t' => Prestack.IsNegationEdge t ((zeroModules k).map.app _ t) t')
    hd ((congrArg ((zeroModules k).map.app _) hR).trans (SSet.σ_naturality_apply _ 0 _))) ?_
  exact isNegationEdge_zero _

omit [CharZero k] in
/-- A loop changing the sign is fixed by the point where it starts. -/
theorem isNegationLoop_ext {e e' : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋1⦌}
    (he : IsNegationLoop e) (he' : IsNegationLoop e')
    (h : (dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 1 e =
      (dgPointsOver (automorphicPoints.toAlgebras k H X)).δ 1 e') : e = e' := by
  obtain ⟨hz, hR, A, f, hf, hc⟩ := he
  obtain ⟨hz', hR', A', f', hf', hc'⟩ := he'
  let P := dgPointsOver (automorphicPoints.toAlgebras k H X)
  let a := pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)
  let b := pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)
  have hA : A = A' := (chains_δ_of_isNegationLoop hc).symm.trans
    ((congrArg (fun y => ((automorphicPoints.toChains k H X).app _ (a.app _ y) :
      ComposableArrows _ 0).left) h).trans (chains_δ_of_isNegationLoop hc'))
  subst hA
  obtain rfl := isNegation_unique hf hf'
  refine pullback_ext _ _ (pullback_ext _ _ ?_ (hc.trans hc'.symm)) ?_
  · refine hz.trans (Eq.trans ?_ hz'.symm)
    refine congrArg _ ?_
    have h' := congrArg ((automorphicPoints k H X).hom.app _) (congrArg (a.app _) h)
    simp only [SSet.δ_naturality_apply] at h'
    exact h'
  · refine hR.trans (Eq.trans ?_ hR'.symm)
    refine congrArg _ ?_
    have h' := congrArg (b.app _) h
    simp only [SSet.δ_naturality_apply] at h'
    exact h'

omit [CharZero k] in
/-- Every point over a part with a Hecke output of a tuple of colours carries one loop changing
the sign of its root, and it is constant on the part. -/
theorem existsUnique_isNegationLoop_at (σ : ComposableArrows FactorisationOperad.{u + 1} 0)
    (v : (tuplePoints k H X σ) _⦋0⦌) (hv : IsOverHecke σ v) :
    ∃! e : (tuplePoints k H X σ) _⦋1⦌,
      (tuplePart σ).app _ e = (nerve (SubOperation FactorisationOperad.toFinPtd σ)).σ 0
          ((tuplePart σ).app _ v) ∧
        IsNegationLoop ((tuplePoint σ).app _ e) ∧ (tuplePoints k H X σ).δ 1 e = v := by
  let D := dgPointsOver (automorphicPoints.toAlgebras k H X)
  let ω := pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X
  let q := pullback.fst (nerveMap (SubOperation.toOperation σ)) ω
  let r := pullback.snd (nerveMap (SubOperation.toOperation σ)) ω
  let N := nerve (SubOperation FactorisationOperad.toFinPtd σ)
  let y := r.app _ v
  let z := (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ y
  let R := (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ y
  let A : RootedChainPoint.{u, u + 1} k H X :=
    ((automorphicPoints.toChains k H X).app _ z : ComposableArrows _ 0).left
  have hw : (nerveMap (SubOperation.toOperation σ)).app _ (q.app _ v) =
      (automorphicPoints.toOperation k H X).app _ z :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := nerveMap (SubOperation.toOperation σ)) (g := ω)) (op ⦋0⦌)) v
  have hop : (SubOperation.toOperation σ).obj ((q.app _ v : ComposableArrows _ 0).left) =
      A.chain.operation :=
    (congrArg ComposableArrows.left hw).trans (chain_over z).1.symm
  have ha : (automorphicPoints.toAlgebras k H X).app _ z = (toAnimated k).app _ R :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := automorphicPoints.toAlgebras k H X) (g := toAnimated k)) (op ⦋0⦌)) y
  have hstep : ∃ a, heckeInputs A.chain.operation = {a} := hop ▸ exists_heckeInputs_part σ _ hv
  obtain ⟨a, hstep⟩ := hstep
  obtain ⟨f, hf⟩ := exists_isNegation A a hstep
  obtain ⟨e', he', hω, hR, hc⟩ := exists_isNegationLoop_over R
    ((chain_over z).2.trans (congrArg (fun t => (((animatedAlgebras.reducedPiZero k).app _ t :
      ComposableArrows (CommAlgCat.{u} k) 0)).left) ha)) hf
  have hv₀ : (nerveMap (SubOperation.toOperation σ)).app _ (q.app _ v) =
      ComposableArrows.mk₀ A.chain.operation :=
    ComposableArrows.ext₀ hop
  have hδ : D.δ 1 e' = y := by
    refine pullback_ext _ _ (pullback_ext _ _ (Prod.ext ?_ ?_) ?_) ?_
    · refine Eq.trans ?_ (hv₀.symm.trans hw)
      exact (SSet.δ_naturality_apply (pullback.fst _ _ ≫ automorphicPoints.toOperation k H X) 1
        e').trans ((congrArg _ hω).trans (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _))
    · refine Eq.trans ?_ ha.symm
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
        (f := automorphicPoints.toAlgebras k H X) (g := toAnimated k)) (op ⦋0⦌))
          (D.δ 1 e')).trans (congrArg ((toAnimated k).app _) ((SSet.δ_naturality_apply _ 1 e').trans
            ((congrArg _ hR).trans (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) R))))
    · exact ComposableArrows.ext₀ (chains_δ_of_isNegationLoop hc)
    · exact (SSet.δ_naturality_apply _ 1 e').trans
        ((congrArg _ hR).trans (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) R))
  obtain ⟨e, hq, hr⟩ := exists_pair (nerveMap (SubOperation.toOperation σ)) ω
    (N.σ 0 (q.app _ v)) e'
    ((SSet.σ_naturality_apply _ 0 _).trans ((congrArg _ hv₀).trans hω.symm))
  have hev : (partPoints ω σ).δ 1 e = v :=
    pullback_ext _ _
      ((SSet.δ_naturality_apply q 1 e).trans
        ((congrArg _ hq).trans (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) _)))
      ((SSet.δ_naturality_apply r 1 e).trans ((congrArg _ hr).trans hδ))
  refine ⟨e, ⟨hq, Eq.mpr (congrArg IsNegationLoop hr) he', hev⟩, ?_⟩
  rintro e₂ ⟨hq₂, hl₂, hev₂⟩
  refine pullback_ext _ _ (hq₂.trans hq.symm)
    (isNegationLoop_ext hl₂ (Eq.mpr (congrArg IsNegationLoop hr) he') ?_)
  exact (SSet.δ_naturality_apply r 1 e₂).symm.trans
    ((congrArg (r.app _) (hev₂.trans hev.symm)).trans (SSet.δ_naturality_apply r 1 e))

omit [CharZero k] in
/-- A loop that is constant on the algebras and changes the sign is constant on the base, so
asking for that constancy changes nothing. -/
theorem isNegationLoop_iff (e : (dgPointsOver (automorphicPoints.toAlgebras k H X)) _⦋1⦌) :
    IsNegationLoop e ↔
      let R := (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ e
      R = (DGAlgebra k).σ 0 ((DGAlgebra k).δ 1 R) ∧
        ∃ (A : RootedChainPoint.{u, u + 1} k H X) (f : A ⟶ A), RootedChainPoint.IsNegation f ∧
          (automorphicPoints.toChains k H X).app _
            ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _ e) =
              ComposableArrows.mk₁ f :=
  ⟨fun h => h.2, fun h => ⟨have ⟨_, _, hf, hc⟩ := h.2
    LanglandsTheory.hom_constant_of_chains e h.1 hf.2.2.1 hc, h⟩⟩

/-- The half-twist may be asked at all the loops changing a sign: each lies over one part. -/
theorem isHalfTwisted_iff_forall_loops (x : (localHeckeSheaves k H X) _⦋0⦌) :
    IsHalfTwisted x ↔ ∀ e : (tuplePoints k H X x.1) _⦋1⦌,
      IsNegationLoop ((tuplePoint x.1).app _ e) →
        Prestack.IsNegationEdge
          ((tuplePoint x.1 ≫ pointAlgebra k H X).app _ ((tuplePoints k H X x.1).δ 1 e))
          (x.2.1.app _ ((tuplePoints k H X x.1).δ 1 e)) (x.2.1.app _ e) :=
  ⟨fun h e he => h e (LanglandsTheory.part_constant_of_isNegationLoop x.1 e he) he,
    fun h e _ he => h e he⟩

/-- A half-twisted sheaf is negated at every point over a Hecke colour of its tuple. -/
theorem exists_negated_of_isHalfTwisted {x : (localHeckeSheaves k H X) _⦋0⦌}
    (hx : IsHalfTwisted x) (v : (tuplePoints k H X x.1) _⦋0⦌) (hv : IsOverHecke x.1 v) :
    ∃ e : (tuplePoints k H X x.1) _⦋1⦌, (tuplePoints k H X x.1).δ 1 e = v ∧
      IsNegationLoop ((tuplePoint x.1).app _ e) ∧
      Prestack.IsNegationEdge ((tuplePoint x.1 ≫ pointAlgebra k H X).app _ v)
        (x.2.1.app _ v) (x.2.1.app _ e) := by
  obtain ⟨e, ⟨hq, hl, hev⟩, -⟩ := existsUnique_isNegationLoop_at x.1 v hv
  refine ⟨e, hev, hl, ?_⟩
  have hq' := hq.trans (congrArg _ ((congrArg _ hev).symm.trans (SSet.δ_naturality_apply _ 1 e)))
  have h := hx e hq' hl
  exact hev ▸ h

/-- For any group the algebras are not half-twisted over a tuple with a colour of Hecke kind when
a chain with roots lies over that colour. -/
theorem not_isHalfTwisted_unit_of_chain (σ : ComposableArrows FactorisationOperad.{u + 1} 0)
    (p : SubOperation FactorisationOperad.toFinPtd σ)
    (hp : (colour ((SubOperation.toOperation σ).obj p)).isHecke = true)
    (A : RootedChainPoint.{u, u + 1} k H X)
    (hρ : A.chain.operation = (SubOperation.toOperation σ).obj p)
    (hA : A.chain.algebra = reducedAlgebra (algebraVertex (groundSemifree k))) :
    ¬ IsHalfTwisted (sectionObject H X (unitModules k) σ) := by
  intro h
  let R := algebraVertex (groundSemifree k)
  obtain ⟨w, hw, hwa⟩ := exists_point ((toAnimated k).app _ R) A hA
  obtain ⟨y, hy, hR⟩ := exists_pair (automorphicPoints.toAlgebras k H X) (toAnimated k) w R hwa
  obtain ⟨v, hq, hr⟩ := exists_pair (nerveMap (SubOperation.toOperation σ))
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X) (ComposableArrows.mk₀ p) y (by
      refine ComposableArrows.ext₀ ?_
      refine Eq.trans ?_ (congrArg (fun t => ((automorphicPoints.toOperation k H X).app _ t :
        ComposableArrows _ 0).left) hy).symm
      exact (hρ.symm.trans (congrArg
        (fun B : RootedChainPoint.{u, u + 1} k H X => B.chain.operation) hw).symm).trans
          (chain_over w).1)
  obtain ⟨e, hev, hl, hn⟩ := exists_negated_of_isHalfTwisted h v
    (show (colour ((SubOperation.toOperation σ).obj ((pullback.fst
      (nerveMap (SubOperation.toOperation σ)) (pullback.fst (automorphicPoints.toAlgebras k H X)
        (toAnimated k) ≫ automorphicPoints.toOperation k H X)).app _ v :
          ComposableArrows _ 0).left)).isHecke = true by rw [hq]; exact hp)
  let s := pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)
  let r := pullback.snd (nerveMap (SubOperation.toOperation σ))
    (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
      automorphicPoints.toOperation k H X)
  have hv : s.app _ (r.app _ v) = R := (congrArg (s.app _) hr).trans hR
  obtain ⟨-, hloop, -⟩ := hl
  have he : s.app _ (r.app _ e) = (DGAlgebra k).σ 0 R :=
    hloop.trans (congrArg _ ((SSet.δ_naturality_apply s 1 _).symm.trans
      ((congrArg (s.app _) ((SSet.δ_naturality_apply r 1 e).symm.trans
        (congrArg (r.app _) hev))).trans hv)))
  have hu : (unitModules k).map.app _ R = tupleVertex (NegatedSheavesSanity.unitTuple k) :=
    (eq_tupleVertex _).trans (congrArg tupleVertex rfl)
  refine NegatedSheavesSanity.not_isNegationEdge_id (k := k) R (Eq.mp ?_ hn)
  exact (congrArg₂ (fun t t' => Prestack.IsNegationEdge t ((unitModules k).map.app _ t) t')
    hv ((congrArg ((unitModules k).map.app _) he).trans (SSet.σ_naturality_apply _ 0 _))).trans
      (congrArg (fun t => Prestack.IsNegationEdge R t ((moduleFamily k).σ 0 t)) hu)

/-- The algebras are not half-twisted over a tuple with a colour of Hecke kind, at whichever
place it stands. -/
theorem not_isHalfTwisted_unit_at (σ : ComposableArrows FactorisationOperad.{u + 1} 0)
    (p : SubOperation FactorisationOperad.toFinPtd σ)
    (hp : (colour ((SubOperation.toOperation σ).obj p)).isHecke = true)
    (x : Label ((SubOperation.toOperation σ).obj p) →
      (testScheme (reducedAlgebra (algebraVertex (groundSemifree k))) ⟶ X))
    (hx : IsClusterDisjoint X (colour ((SubOperation.toOperation σ).obj p)) x) :
    ¬ IsHalfTwisted (sectionObject k X (unitModules k) σ) :=
  not_isHalfTwisted_unit_of_chain σ p hp
    (TrivialGroupChain.rooted ((SubOperation.toOperation σ).obj p) x hx) rfl rfl

/-- The algebras are not half-twisted over a Hecke colour. -/
theorem not_isHalfTwisted_unit (n : ℕ)
    (x : Fin (n + 1) →
      (testScheme (reducedAlgebra (algebraVertex (groundSemifree k))) ⟶ X)) :
    ¬ IsHalfTwisted (sectionObject k X (unitModules k) (ComposableArrows.mk₀
      (FactorisationOperad.single (FactorisationColour.whole.{u + 1} n true)))) :=
  not_isHalfTwisted_unit_at _ ⟨0, 0, 0, le_rfl, le_rfl, (0 : Fin 1)⟩ rfl x
    fun _ _ h => absurd trivial h

/-- Nor for the multiplicative group on the projective line. -/
theorem exists_not_isHalfTwisted_multiplicative (K : Type) [Field K] [IsAlgClosed K] [CharZero K] :
    ∃ (_ : IsProper (projectiveLine K).hom)
      (x : (localHeckeSheaves K (LaurentPolynomial K) (projectiveLine K)) _⦋0⦌),
      x.1 = ComposableArrows.mk₀
        (FactorisationOperad.single (FactorisationColour.whole.{1} 0 true)) ∧
      ¬ IsHalfTwisted x := by
  have := AlgebraicGeometry.projectiveLine.isSmoothProjectiveCurve_hom K
  have := LanglandsTheory.DiscSections.flat_hopfGroup K (LaurentPolynomial K)
  have := LanglandsTheory.DiscSections.locallyOfFinitePresentation_hopfGroup K (LaurentPolynomial K)
  obtain ⟨y, hy⟩ := AlgebraicGeometry.projectiveLine.nonempty_closedPoints K
  let q : testScheme (reducedAlgebra (algebraVertex (groundSemifree K))) ⟶ projectiveLine K :=
    testHom (CommAlgCat.ofHom (Algebra.ofId K
        (reducedAlgebra (algebraVertex (groundSemifree K))))) ≫
      (Over.homMk (pointOfClosedPoint (projectiveLine K).hom y hy)
        ((pointOfClosedPoint_comp _ _ _).trans (Spec.map_id _).symm) :
          testScheme (CommAlgCat.of K K) ⟶ projectiveLine K)
  have h : IsProper (projectiveLine K).hom := inferInstance
  exact ⟨h, _, rfl, not_isHalfTwisted_unit_of_chain
    (ComposableArrows.mk₀ (FactorisationOperad.single (FactorisationColour.whole.{1} 0 true)))
    ⟨0, 0, 0, le_rfl, le_rfl, (0 : Fin 1)⟩ rfl
    (LanglandsTheory.UnitSection.unitRooted
      (LanglandsTheory.Grassmannian.isReductive_multiplicativeGroup K) (n := 0) fun _ => q) rfl rfl⟩

/-- **A positive example other than the zero modules**: the structure sheaf is half-twisted over a
base colour, where there is no sign to change, while over a Hecke colour it is not. -/
theorem isHalfTwisted_unit_base (m : ℕ) :
    IsHalfTwisted (sectionObject H X (unitModules k) (ComposableArrows.mk₀
      (FactorisationOperad.single (FactorisationColour.whole.{u + 1} m false)))) := by
  refine isHalfTwisted_of_base _ fun v => ?_
  let σ := ComposableArrows.mk₀
    (FactorisationOperad.single (FactorisationColour.whole.{u + 1} m false))
  let ω := pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
    automorphicPoints.toOperation k H X
  have hp := congrArg ComposableArrows.left (ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := nerveMap (SubOperation.toOperation σ)) (g := ω)) (op ⦋0⦌)) v)
  refine Eq.trans
    (congrArg (fun ρ : FactorisationOperation.{u + 1} => (colour ρ).isHecke) hp.symm) ?_
  rfl

/-- Over every tuple of colours the family has an object: the zero modules. -/
theorem exists_proj_eq (σ : ComposableArrows FactorisationOperad.{u + 1} 0) :
    ∃ x : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌,
      x.1 = sectionObject H X (zeroModules k) σ ∧ (automorphicFamily.proj k H X).app _ x = σ :=
  ⟨⟨_, (vertex_mem_fullSubcomplex_iff _).2 (isHalfTwisted_zero σ)⟩, rfl, rfl⟩

/-- So the family has an object over every tuple of colours, the empty one included. -/
theorem exists_over (σ : ComposableArrows FactorisationOperad.{u + 1} 0) :
    ∃ x : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌,
      (automorphicFamily.proj k H X).app _ x = σ :=
  (exists_proj_eq σ).imp fun _ h => h.2

/-- So over the point there is a sheaf that is not half-twisted. -/
theorem exists_not_isHalfTwisted [IsProper (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom] (n : ℕ) :
    ∃ x : (localHeckeSheaves k k (Over.mk (𝟙 (Spec (CommRingCat.of k))))) _⦋0⦌,
      x.1 = ComposableArrows.mk₀
        (FactorisationOperad.single (FactorisationColour.whole.{u + 1} n true)) ∧
      ¬ IsHalfTwisted x :=
  ⟨_, rfl, not_isHalfTwisted_unit n fun _ =>
    Over.homMk (testScheme (reducedAlgebra (algebraVertex (groundSemifree k)))).hom
      (Category.comp_id _)⟩

/-- The algebras are not half-twisted over a pair of colours of which only the second is of Hecke
kind. -/
theorem exists_not_isHalfTwisted_second [IsProper (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom] :
    ∃ x : (localHeckeSheaves k k (Over.mk (𝟙 (Spec (CommRingCat.of k))))) _⦋0⦌,
      x.1 = ComposableArrows.mk₀ (⟨FinPtd.of 2, fun a => FactorisationColour.whole.{u + 1} 0
        (decide (a.val = 1))⟩ : FactorisationOperad.{u + 1}) ∧ ¬ IsHalfTwisted x :=
  ⟨_, rfl, not_isHalfTwisted_unit_at (ComposableArrows.mk₀ (⟨FinPtd.of 2, fun a =>
      FactorisationColour.whole.{u + 1} 0 (decide (a.val = 1))⟩ : FactorisationOperad.{u + 1}))
    ⟨0, 0, 0, le_rfl, le_rfl, (⟨1, Nat.lt_succ_self 1⟩ : Fin 2)⟩ rfl
    (fun _ => Over.homMk (testScheme (reducedAlgebra (algebraVertex (groundSemifree k)))).hom
      (Category.comp_id _)) fun _ _ h => absurd trivial h⟩

omit [IsProper X.hom] [CharZero k] in
/-- A smooth projective curve has a point over the ground field. -/
theorem nonempty_groundPoint [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] :
    Nonempty (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) := by
  let : X.left.Over (Spec (CommRingCat.of k)) := ⟨X.hom⟩
  have : LocallyOfFiniteType (BeilinsonDrinfeldGrassmannian.toBase k X.left) :=
    inferInstanceAs (LocallyOfFiniteType X.hom)
  have := IsSmoothProjectiveCurve.connectedSpace (f := X.hom)
  obtain ⟨x⟩ : Nonempty X.left := inferInstance
  obtain ⟨q, hq, -⟩ :=
    BeilinsonDrinfeldGrassmannian.exists_rationalPoint_specializes (X := X.left) (k := k) x
  exact ⟨Over.homMk q hq⟩

/-- On every smooth projective curve some object of the family over a single colour of Hecke kind
is not zero: at a point over that colour doing nothing is no negation of its value. -/
theorem exists_mem_automorphicFamily_ne_zero [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]
    (n : ℕ) :
    ∃ x : (localHeckeSheaves k k X) _⦋0⦌, x ∈ (automorphicFamily k k X).obj _ ∧
      x.1 = ComposableArrows.mk₀
        (FactorisationOperad.single (FactorisationColour.whole.{u + 1} n true)) ∧
      ∃ v : (tuplePoints k k X x.1) _⦋0⦌, IsOverHecke x.1 v ∧
        ¬ Prestack.IsNegationEdge ((tuplePoint x.1 ≫ pointAlgebra k k X).app _ v)
          (x.2.1.app _ v) ((moduleFamily k).σ 0 (x.2.1.app _ v)) := by
  obtain ⟨q⟩ := nonempty_groundPoint (X := X)
  obtain ⟨x, hσ, hx, e, hq, he, hne⟩ :=
    LanglandsTheory.exists_isHalfTwisted_not_isNegationEdge_degenerate (X := X) n q
  refine ⟨x, (mem_automorphicFamily_iff x).2 hx, hσ, (tuplePoints k k X x.1).δ 1 e, ?_, hne⟩
  have h := isHecke_of_isNegationLoop _ he
  erw [← SSet.δ_naturality_apply] at h
  have hc := ConcreteCategory.congr_hom (NatTrans.congr_app
    (pullback.condition (f := nerveMap (SubOperation.toOperation x.1))
      (g := pointOperation k k X)) (op ⦋0⦌)) ((tuplePoints k k X x.1).δ 1 e)
  have hc' := congrArg (fun w : ComposableArrows FactorisationOperation.{u + 1} 0 =>
    (colour w.left).isHecke) hc
  exact Eq.trans hc' h

/-- On a curve some half-twisted sheaf is moved by minus one: at a loop where the twist is asked
its value is not the identity, so the twisted crystals are not the untwisted ones. -/
theorem exists_isHalfTwisted_moved [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] (n : ℕ) :
    ∃ x : (localHeckeSheaves k k X) _⦋0⦌, IsHalfTwisted x ∧
      x.1 = ComposableArrows.mk₀
        (FactorisationOperad.single (FactorisationColour.whole.{u + 1} n true)) ∧
      ∃ e : (tuplePoints k k X x.1) _⦋1⦌,
        IsOverOnePart x.1 e ∧ IsNegationLoop ((tuplePoint x.1).app _ e) ∧
          x.2.1.app _ e ≠ (moduleFamily k).σ 0 (x.2.1.app _ ((tuplePoints k k X x.1).δ 1 e)) := by
  obtain ⟨q⟩ := nonempty_groundPoint (X := X)
  obtain ⟨x, hσ, hx, e, hq, he, hne⟩ :=
    LanglandsTheory.exists_isHalfTwisted_not_isNegationEdge_degenerate (X := X) n q
  exact ⟨x, hx, hσ, e, hq, he, fun h => hne (h ▸ hx e hq he)⟩

/-- **For a torus too**: on every smooth projective curve some object of its family over a single
colour of Hecke kind is not zero at a point over that colour. -/
theorem exists_mem_automorphicFamily_ne_zero_of_torus [IsAlgClosed k]
    [IsSmoothProjectiveCurve X.hom] [Coalgebra.IsCocomm k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) (n : ℕ) :
    ∃ x : (localHeckeSheaves k H X) _⦋0⦌, x ∈ (automorphicFamily k H X).obj _ ∧
      x.1 = ComposableArrows.mk₀
        (FactorisationOperad.single (FactorisationColour.whole.{u + 1} n true)) ∧
      ∃ v : (tuplePoints k H X x.1) _⦋0⦌, IsOverHecke x.1 v ∧
        ¬ Prestack.IsNegationEdge ((tuplePoint x.1 ≫ pointAlgebra k H X).app _ v)
          (x.2.1.app _ v) ((moduleFamily k).σ 0 (x.2.1.app _ v)) := by
  obtain ⟨q⟩ := nonempty_groundPoint (X := X)
  obtain ⟨F⟩ := SatakeTheory.FreeRuns.nonempty_torus.{u, u + 1} hH X
  obtain ⟨⟨σ, x⟩, rfl, hx, v, hv⟩ := F.exists_isHalfTwisted_ne_zero n q
  refine ⟨⟨_, x⟩, (mem_automorphicFamily_iff _).2 hx, rfl, v, ?_, hv⟩
  dsimp only [IsOverHecke]
  generalize ((tuplePart _).app _ v : ComposableArrows _ 0).left = p
  obtain ⟨i, l, j, _, _, a⟩ := p
  obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  rfl

/-- On the projective line minus one moves a half-twisted sheaf for the multiplicative group. -/
theorem exists_isHalfTwisted_moved_multiplicative (K : Type) [Field K] [IsAlgClosed K] [CharZero K]
    (n : ℕ) :
    ∃ (_ : IsProper (projectiveLine K).hom)
      (x : (localHeckeSheaves K (LaurentPolynomial K) (projectiveLine K)) _⦋0⦌), IsHalfTwisted x ∧
      x.1 = ComposableArrows.mk₀
        (FactorisationOperad.single (FactorisationColour.whole.{1} n true)) ∧
      ∃ e : (tuplePoints K (LaurentPolynomial K) (projectiveLine K) x.1) _⦋1⦌,
        IsNegationLoop ((tuplePoint x.1).app _ e) ∧
          x.2.1.app _ e ≠ (moduleFamily K).σ 0
            (x.2.1.app _ ((tuplePoints K (LaurentPolynomial K) _ x.1).δ 1 e)) := by
  have := AlgebraicGeometry.projectiveLine.isSmoothProjectiveCurve_hom K
  obtain ⟨x, hx, hσ, v, hv, hne⟩ := exists_mem_automorphicFamily_ne_zero_of_torus
    (X := projectiveLine K) (LanglandsTheory.Grassmannian.isReductive_multiplicativeGroup K) n
  have hx' := (mem_automorphicFamily_iff x).1 hx
  obtain ⟨e, rfl, he, h⟩ := exists_negated_of_isHalfTwisted hx' v hv
  exact ⟨inferInstance, x, hx', hσ, e, he, fun h' => hne (h' ▸ h)⟩

/-- The half twist is asked: for the multiplicative group on the projective line some crystal over
a colour of Hecke kind does not belong to the family. -/
theorem exists_notMem_automorphicFamily (K : Type) [Field K] [IsAlgClosed K] [CharZero K] :
    ∃ (_ : IsProper (projectiveLine K).hom)
      (x : (localHeckeSheaves K (LaurentPolynomial K) (projectiveLine K)) _⦋0⦌),
      x.1 = ComposableArrows.mk₀
        (FactorisationOperad.single (FactorisationColour.whole.{1} 0 true)) ∧
      x ∉ (automorphicFamily K (LaurentPolynomial K) (projectiveLine K)).obj _ := by
  obtain ⟨h, x, hσ, hx⟩ := exists_not_isHalfTwisted_multiplicative K
  exact ⟨h, x, hσ, fun h' => hx ((mem_automorphicFamily_iff x).1 h')⟩

end LanglandsStatement.AutomorphicFamilySanity

end
