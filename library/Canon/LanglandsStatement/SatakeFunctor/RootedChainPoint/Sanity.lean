import Canon.ClassicalLanglands.BunSemistable.Witnesses.SpecialLinear
import Canon.LanglandsStatement.RootedCrossChain
import Canon.LanglandsStatement.SatakeFunctor.RootedChainPoint
import Canon.Lemmas.LanglandsTheory.ChainSections.Commensurable
import Canon.Lemmas.LanglandsTheory.DiscSectionsExamples.SpecialLinear
import Canon.Lemmas.LanglandsTheory.GraphUnion.Cofinal
import Canon.Lemmas.LanglandsTheory.GraphUnion.Values
import Canon.Lemmas.LanglandsTheory.RootErrors.Associativity
import Canon.Lemmas.LanglandsTheory.RootErrors.GraphsIdeal
import Canon.Lemmas.LanglandsTheory.RootedMorphisms.Examples
import Canon.Lemmas.LanglandsTheory.RunDetExamples.SpecialLinearStage
import Canon.Lemmas.LanglandsTheory.RunMul.CompositeAssociative
import Canon.Lemmas.LanglandsTheory.RunMul.CompositeValues
import Canon.Lemmas.LanglandsTheory.RunMul.RunComposite
import Canon.Lemmas.LanglandsTheory.RunMul.RunCompositeAssociative
import Canon.Lemmas.LanglandsTheory.RunMul.RunSwap
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushComposite
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.LanglandsTheory.SegalLocal.InputRuns
import Canon.Lemmas.LanglandsTheory.UnitAssociative.FieldRoots
import Canon.Lemmas.LanglandsSpectral.HK.DiscBandFunctions
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine
import Canon.Lemmas.LanglandsSpectral.HK.RunLattices
import Canon.Lemmas.LanglandsSpectral.HK.Segal.RatioMaps
import Canon.Lemmas.LanglandsStatement.MobiusRoots
import Canon.Lemmas.FurtherNotions.CrossChains.RootedStep
import Canon.Lemmas.FurtherNotions.CrossChains.TorusPush

/-!
# Tests of chains with square roots of their relative determinants

* The ideal of the union of the graphs of some points is that of the functions with value zero at
  all of them.  It is radical over a reduced algebra, and at one point it is the ideal of its graph.
* For a group with no Lie algebra relative determinants are scalars, which compose by multiplying
  and are pulled back by the map of algebras.  For a connected reductive group on a curve they are
  lines, and composing and pulling back are maps of lines, associative and without signs.
* For `SL₂` a step at a point has lattices of codimension two, and the diagonal matrices act on its
  relative determinant and on the root of it.
* Roots exist over a field, and over one step exactly where the relative determinant has a square
  root.  The morphisms over the identity of a chain are one sign for each of its steps.
* Where bundles on the curve restrict to a chain on discs the square of a root is the ratio of
  `detBunG` at the bundles after and before its run.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands TensorProduct

namespace LanglandsStatement.RootedChainPointSanity

open FactorisationOperation RootedPointFixtures RelativeDet LanglandsTheory.GraphUnion

section General

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] (A : RootedChainPoint.{u, w} k H X)

/-- Over a non-zero algebra no square is zero. -/
theorem square_ne_zero [Nontrivial A.chain.algebra] (D : RootSet A.chain.operation) :
    A.square D ≠ 0 := fun h => by
  have := A.invertible D
  have hs : Subsingleton (A.root D ⊗[A.chain.algebra] A.root D) :=
    ⟨fun a b => (A.square_bijective D).1 ((LinearMap.congr_fun h a).trans
      ((LinearMap.zero_apply a).trans ((LinearMap.zero_apply b).symm.trans
        (LinearMap.congr_fun h b).symm)))⟩
  have : Module.Invertible A.chain.algebra (A.root D ⊗[A.chain.algebra] A.root D) := inferInstance
  exact not_subsingleton A.chain.algebra
    ⟨fun r r' => FaithfulSMul.eq_of_smul_eq_smul (α := A.root D ⊗[A.chain.algebra] A.root D)
      fun m => Subsingleton.elim _ _⟩

/-- The sign of a run: the parity of its number of steps. -/
def sign (D : RootSet A.chain.operation) : A.chain.algebra :=
  (-1) ^ D.carrier.ncard

/-- The signs multiply over a split run. -/
theorem sign_mul {D₁ D₂ D₃ : RootSet A.chain.operation} (h : RootSet.IsSplit D₁ D₂ D₃) :
    sign A D₃ = sign A D₁ * sign A D₂ := by
  simp only [sign]
  rw [← h.union_eq, Set.ncard_union_eq h.disjoint, pow_add]

/-- Multiplying every root by the sign of its run. -/
def signAut : A ⟶ A where
  chain := ChainPoint.Hom.id A.chain
  root {D D'} h :=
    { toFun := fun x => sign A D' • A.rootCast (RootSet.isComap_id_iff.1 h) x
      map_add' := fun x y => by rw [map_add, smul_add]
      map_smul' := fun r x => by
        rw [map_smul, smul_comm]
        rfl }
  span_root {D D'} h := by
    obtain rfl := RootSet.isComap_id_iff.1 h
    refine top_unique fun x _ => Submodule.subset_span ⟨sign A D • x, ?_⟩
    change sign A D • sign A D • x = x
    rw [smul_smul, sign, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  root_square {D D'} h := by
    obtain rfl := RootSet.isComap_id_iff.1 h
    intro x y
    have e : (sign A D • x) ⊗ₜ[A.chain.algebra] (sign A D • y) = x ⊗ₜ y := by
      rw [smul_tmul_smul, sign, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
    exact Eq.mpr (congrArg (ChainPoint.IsRunPushed _ h _) (congrArg (A.square D) e))
      (ChainPoint.isRunPushed_self h _)
  root_mul {D₁ D₂ D₃ E₁ E₂ E₃} h₁ h₂ h₃ h h' x y := by
    obtain rfl := RootSet.isComap_id_iff.1 h₁
    obtain rfl := RootSet.isComap_id_iff.1 h₂
    obtain rfl := RootSet.isComap_id_iff.1 h₃
    change sign A D₃ • A.mul h (x ⊗ₜ y) = A.mul h ((sign A D₁ • x) ⊗ₜ (sign A D₂ • y))
    rw [smul_tmul_smul, map_smul, sign_mul A h]

/-- The roots of a run can be changed by a sign without changing the chain. -/
theorem signAut_root (D : RootSet A.chain.operation) (hD : D.carrier.ncard = 1) (x : A.root D) :
    (RootedChainPoint.toChain k H X).map (signAut A) = 𝟙 A.chain ∧
      (signAut A).root (RootSet.isComap_id_iff.2 (rfl : D = D)) x = -x := by
  refine ⟨rfl, ?_⟩
  change sign A D • x = -x
  rw [sign, hD, pow_one, neg_smul, one_smul]

/-- Changing the roots twice by the sign changes nothing. -/
theorem signAut_comp_self : signAut A ≫ signAut A = 𝟙 A := by
  refine RootedChainPoint.Hom.ext' (ChainPoint.Hom.id_comp _) fun {D D'} h h' x => ?_
  obtain rfl := RootSet.isComap_id_iff.1 h'
  change sign A D • A.rootCast _ (sign A _ • A.rootCast _ x) = x
  have key : ∀ {E : RootSet A.chain.operation} (e : D = E) (e' : E = D),
      sign A D • A.rootCast e' (sign A E • A.rootCast e x) = x := fun e e' => by
    subst e
    simp only [RootedChainPoint.rootCast_rfl, map_smul, smul_smul, sign, ← mul_pow, neg_one_mul,
      neg_neg, one_pow, one_smul]
  exact key _ _

/-- The sign of a step changes its roots but not the chain, so forgetting the roots is not
faithful. -/
theorem not_faithful_of_step (D : RootSet A.chain.operation) (hD : D.carrier.ncard = 1)
    [Nontrivial A.chain.algebra] (h2 : ∀ r : A.chain.algebra, 2 * r = 0 → r = 0) :
    ¬ (RootedChainPoint.toChain.{u, w} k H X).Faithful := fun h => by
  have key : ∀ {f : A ⟶ A} (_ : f = 𝟙 A) (h : RootSet.IsComap f.chain.operation D D)
      (x : A.root D), f.root h x = x := by
    rintro _ rfl h x
    exact A.rootCast_rfl (RootSet.isComap_id_iff.1 h) x
  have := A.invertible D
  refine one_ne_zero (α := A.chain.algebra) (h2 1 ?_)
  rw [mul_one]
  refine FaithfulSMul.eq_of_smul_eq_smul (α := A.root D) fun x => ?_
  rw [two_smul, zero_smul]
  exact add_eq_zero_iff_eq_neg.2
    ((key (h.map_injective (signAut_root A D hD 0).1) _ x).symm.trans (signAut_root A D hD x).2)

/-- Every run of the target of a morphism has exactly one run over it, so the morphism has a map
of lines for every root of its target, and these span it. -/
theorem existsUnique_run_over {B : RootedChainPoint.{u, w} k H X} (f : A ⟶ B)
    (E : RootSet B.chain.operation) :
    ∃! D : RootSet A.chain.operation, ∃ h : RootSet.IsComap f.chain.operation D E,
      Submodule.span B.chain.algebra (Set.range (f.root h)) = ⊤ :=
  ⟨RootSet.comap f.chain.operation E, ⟨RootSet.isComap_comap _ E, f.span_root _⟩,
    fun _ ⟨h, _⟩ => h.eq_comap⟩

/-- Over a base output a chain carries roots and they are no data. -/
theorem exists_of_isHecke_eq_false (B : ChainPoint.{u, w} X (hopfGroup k H))
    (hB : (colour B.operation).isHecke = false) :
    ∃ A : RootedChainPoint.{u, w} k H X, A.chain = B :=
  have hD : RootSet B.operation → False := fun D => Bool.false_ne_true (hB.symm.trans D.isHecke)
  ⟨{ chain := B
     root := fun D => (hD D).elim
     invertible := fun D => (hD D).elim
     square := fun D => (hD D).elim
     square_bijective := fun D => (hD D).elim
     mul := fun {D₁} _ _ _ => (hD D₁).elim
     mul_bijective := fun {D₁} _ _ _ => (hD D₁).elim
     square_mul := fun {D₁} _ _ _ => (hD D₁).elim
     mul_mul := fun {D₁} _ _ _ _ _ _ _ _ _ => (hD D₁).elim
     mul_swap := fun {D₁} _ _ _ _ => (hD D₁).elim }, rfl⟩

/-- Products in the two orders of runs that are not comparable differ by no sign. -/
theorem not_anticommute {D₁ D₂ D₃ : RootSet A.chain.operation} (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit D₂ D₁ D₃) (x : A.root D₁) (y : A.root D₂)
    (e : A.mul h' (y ⊗ₜ x) = -A.mul h (x ⊗ₜ y)) :
    (2 : A.chain.algebra) • A.mul h (x ⊗ₜ y) = 0 := by
  rw [A.mul_swap h h' x y] at e
  rw [two_smul]
  exact add_eq_zero_iff_eq_neg.2 e

end General

section Ideals

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] (A : ChainPoint.{u, w} X (hopfGroup k H))

/-- The disc around some labels has no puncture. -/
theorem bijective_toPuncturedAt (L : Set (Label A.operation)) : Function.Bijective
    (toPuncturedAt (A.discOn L).tuple (A.discOn L).puncturedLabels).hom :=
  LanglandsSpectral.bijective_toPuncturedAt (Finset.eq_empty_of_forall_notMem fun _ hq => by
    obtain ⟨_, hi, -⟩ := (ChainNode.mem_pointsAt _).1 hq
    exact hi)

/-- **The ideal of the union of the graphs** is that of the functions with value zero at all the
points. -/
theorem mem_graphsUnionIdeal_iff (L : Set (Label A.operation)) (f : discRing (A.discOn L).tuple) :
    (toPuncturedAt (A.discOn L).tuple (A.discOn L).puncturedLabels).hom f ∈ A.graphsUnionIdeal L ↔
      ∀ i, discValue (A.discOn L).tuple i f = 0 := by
  have h := bijective_toPuncturedAt A L
  have hi : ∀ i, discValue (A.discOn L).tuple i f = 0 ↔ f ∈ pointDiscIdeal (A.discOn L).tuple i :=
    fun i => by rw [← ker_discValue, RingHom.mem_ker]
  refine (Ideal.mem_map_iff_of_surjective _ h.2).trans ⟨?_, fun hf =>
    ⟨f, Ideal.mem_iInf.2 fun i => (hi i).1 (hf i), rfl⟩⟩
  rintro ⟨g, hg, e⟩ i
  obtain rfl := h.1 e
  exact (hi i).2 (Ideal.mem_iInf.1 hg i)

/-- A function on the curve is on the disc in the ideal exactly when it vanishes at the points. -/
theorem exists_mem_graphsUnionIdeal_iff (L : Set (Label A.operation)) (f : Γ(X.left, ⊤)) :
    ∃ g : discRing (A.discOn L).tuple,
      (∀ i, discValue (A.discOn L).tuple i g = ((A.discOn L).tuple i).left.appTop.hom f) ∧
        ((toPuncturedAt (A.discOn L).tuple (A.discOn L).puncturedLabels).hom g ∈
            A.graphsUnionIdeal L ↔ ∀ i, ((A.discOn L).tuple i).left.appTop.hom f = 0) := by
  obtain ⟨g, hg⟩ := exists_discValue_eq (A.discOn L).tuple f
  exact ⟨g, hg, (mem_graphsUnionIdeal_iff A L g).trans (forall_congr' fun i => by rw [hg i])⟩

/-- Over a reduced algebra the union of the graphs is reduced: a function with a power in the ideal
is in the ideal, also where the graphs meet. -/
theorem isRadical_graphsUnionIdeal [IsReduced A.algebra] (L : Set (Label A.operation)) :
    (A.graphsUnionIdeal L).IsRadical := fun g ⟨n, hn⟩ => by
  obtain ⟨f, rfl⟩ := (bijective_toPuncturedAt A L).2 g
  have : IsReduced Γ((testScheme A.algebra).left, ⊤) :=
    isReduced_of_injective _ (Scheme.ΓSpecIso (.of A.algebra)).commRingCatIsoToRingEquiv.injective
  refine (mem_graphsUnionIdeal_iff A L f).2 fun i => eq_zero_of_pow_eq_zero (n := n) ?_
  rw [← map_pow]
  exact (mem_graphsUnionIdeal_iff A L _).1 (by rwa [map_pow]) i

/-- Around a non-empty set of labels over a non-zero algebra not all functions vanish on the
graphs. -/
theorem graphsUnionIdeal_ne_top [Nontrivial A.algebra] {L : Set (Label A.operation)}
    (hL : L.Nonempty) : A.graphsUnionIdeal L ≠ ⊤ := fun h => by
  obtain ⟨j, hj⟩ := hL
  let D := A.discOn L
  let i : {p // p ∈ D.points} := ⟨A.points j, (ChainNode.mem_pointsAt _).2 ⟨j, hj, rfl⟩⟩
  have h1 := (mem_graphsUnionIdeal_iff A L 1).1 (by
    rw [map_one]
    exact (Ideal.eq_top_iff_one _).1 h) i
  have : Nontrivial Γ((testScheme A.algebra).left, ⊤) :=
    (Scheme.ΓSpecIso (.of A.algebra)).commRingCatIsoToRingEquiv.symm.injective.nontrivial
  exact one_ne_zero ((map_one _).symm.trans h1)

/-- The ideal of the union of the graphs contains the product of their ideals, and that product
contains a power of it: both define the topology of the disc. -/
theorem exists_pow_le_prod (L : Set (Label A.operation)) :
    (∏ i, pointDiscIdeal (A.discOn L).tuple i).map
        (toPuncturedAt (A.discOn L).tuple (A.discOn L).puncturedLabels).hom ≤ A.graphsUnionIdeal L ∧
      ∃ n : ℕ, A.graphsUnionIdeal L ^ n ≤ (∏ i, pointDiscIdeal (A.discOn L).tuple i).map
        (toPuncturedAt (A.discOn L).tuple (A.discOn L).puncturedLabels).hom := by
  refine ⟨Ideal.map_mono (le_iInf fun i =>
    Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ i))), _,
    (Ideal.map_pow _ _ _).ge.trans (Ideal.map_mono (iInf_pow_le_prod _))⟩

/-- Around one label the ideal is that of the functions vanishing on the graph of its point. -/
theorem graphsUnionIdeal_singleton (j : Label A.operation)
    (i : {p // p ∈ (A.discOn {j}).points}) :
    A.graphsUnionIdeal {j} = (pointDiscIdeal (A.discOn {j}).tuple i).map
      (toPuncturedAt (A.discOn {j}).tuple (A.discOn {j}).puncturedLabels).hom := by
  have hu : ∀ l : {p // p ∈ (A.discOn {j}).points}, l = i := fun l => by
    refine Subtype.ext ?_
    obtain ⟨a, rfl, ea⟩ := (ChainNode.mem_pointsAt _).1 l.2
    obtain ⟨b, rfl, eb⟩ := (ChainNode.mem_pointsAt _).1 i.2
    exact ea.symm.trans eb
  exact congrArg (Ideal.map _) (le_antisymm (iInf_le _ i) (le_iInf fun l => (hu l) ▸ le_rfl))

end Ideals

/-- Around some labels, over a non-zero algebra on a curve, functions other than zero vanish on the
graphs. -/
theorem graphsUnionIdeal_ne_bot {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H]
    [HopfAlgebra k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (A : ChainPoint.{u, w} X (hopfGroup k H)) [Nontrivial A.algebra] {L : Set (Label A.operation)}
    (hL : L.Nonempty) : A.graphsUnionIdeal L ≠ ⊥ :=
  LanglandsTheory.graphsUnionIdeal_ne_bot A hL

section Pullback

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {P Q : ChainPoint.{u, w} X (hopfGroup k H)}
  (g : ChainPoint.Hom P Q) {D : RootSet P.operation} {D' : RootSet Q.operation}
  (hD : RootSet.IsComap g.operation D D')

/-- Law: for a group with no Lie algebra the relative determinants are the scalars, and a scalar is
pulled back to its image alone. -/
theorem isRunPushed_multiple_iff [Subsingleton (HopfAlgebra.PointDerivation k H)] (a : P.algebra)
    (b : Q.algebra) :
    ChainPoint.IsRunPushed g hD (multiple _ _ _ a) (multiple _ _ _ b) ↔ b = g.map.hom a :=
  isPushedBy_multiple_iff

end Pullback

section Torus

open LanglandsTheory.RunDetExamples (sl2Chain chainRun)
open FurtherNotions.CrossChains (torusHom exists_isRunPushed_iff)
open SatakeTheory (offNode)

attribute [local instance] LanglandsTheory.DiscSections.flat_hopfGroup
  LanglandsTheory.DiscSections.locallyOfFinitePresentation_hopfGroup

variable {k : Type} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (x : testScheme (CommAlgCat.of k k) ⟶ X)

/-- Example: on a curve the trivial `SL₂`-bundle is modified at a point by `diag(t, t⁻¹)`.  The
automorphism `diag(c, c⁻¹)` multiplies the relative determinant of this step, a line, by `c⁸`. -/
theorem isRunPushed_torus :
    ∃ u : (PuncturedDiscData.functionsFunctor.obj (offNode.{w}.disc fun _ => x) : Type)ˣ,
      Module.finrank (sl2Chain u).algebra ((sl2Chain u).RunDet (chainRun x u)) = 1 ∧
        ∀ (c : kˣ) (hD : RootSet.IsComap (torusHom u c).operation (chainRun x u) (chainRun x u))
          (ω ζ : (sl2Chain u).RunDet (chainRun x u)),
            ChainPoint.IsRunPushed (torusHom u c) hD ω ζ ↔
              ζ = (show (sl2Chain u).algebra from (c : k)) ^ 8 • ω :=
  exists_isRunPushed_iff x

end Torus

section Reductive

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {P Q : ChainPoint.{u, w} X (hopfGroup k H)} (g : ChainPoint.Hom P Q)

include hH

/-- Law: for a connected reductive group on a curve every element of the relative determinant of a
run has exactly one pullback along a map of chains, semilinearly, and the pullbacks span. -/
theorem exists_pullback {D : RootSet P.operation} {D' : RootSet Q.operation}
    (hD : RootSet.IsComap g.operation D D') :
    ∃ p : P.RunDet D →ₛₗ[g.map.hom.toRingHom] Q.RunDet D',
      Submodule.span Q.algebra (Set.range p) = ⊤ ∧
        ∀ ω ω', ChainPoint.IsRunPushed g hD ω ω' ↔ ω' = p ω :=
  LanglandsTheory.exists_runPushMap hH g hD

/-- Law: for a connected reductive group on a curve composites over a split run are pulled back to
the composites of the pullbacks. -/
theorem isRunComposite_pullback {D₁ D₂ D₃ : RootSet P.operation} {E₁ E₂ E₃ : RootSet Q.operation}
    (h₁ : RootSet.IsComap g.operation D₁ E₁) (h₂ : RootSet.IsComap g.operation D₂ E₂)
    (h₃ : RootSet.IsComap g.operation D₃ E₃) (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit E₁ E₂ E₃) {a₁ : P.RunDet D₁} {a₂ : P.RunDet D₂} {a₃ : P.RunDet D₃}
    {b₁ : Q.RunDet E₁} {b₂ : Q.RunDet E₂} {b₃ : Q.RunDet E₃}
    (p₁ : ChainPoint.IsRunPushed g h₁ a₁ b₁) (p₂ : ChainPoint.IsRunPushed g h₂ a₂ b₂)
    (p₃ : ChainPoint.IsRunPushed g h₃ a₃ b₃) (hc : P.IsRunComposite h a₁ a₂ a₃) :
    Q.IsRunComposite h' b₁ b₂ b₃ :=
  LanglandsTheory.isRunComposite_of_isRunPushed hH g h₁ h₂ h₃ h h' p₁ p₂ p₃ hc

end Reductive

section NoLieAlgebra

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Subsingleton (HopfAlgebra.PointDerivation k H)] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom]

/-- For a group with no Lie algebra the relative determinant of a run is the ring: the multiples of
the identity of the determinant of zero. -/
def runScalar (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation) :
    A.algebra ≃ₗ[A.algebra] A.RunDet D :=
  multiple A.algebra (A.graphsUnionIdeal D.labels) (A.agreeing D.agreesOff_before_after)

/-- There scalars of runs compose by multiplying. -/
theorem isRunComposite_iff (A : ChainPoint.{u, w} X (hopfGroup k H))
    {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃) (a b c : A.algebra) :
    A.IsRunComposite h (runScalar A D₁ a) (runScalar A D₂ b) (runScalar A D₃ c) ↔ a * b = c :=
  (DetRatioTrivialGroup.isRunComposite_runMultiple_iff h).trans eq_comm

/-- Multiplication of scalars as the square of the unit line. -/
def unitSquare (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation) :
    A.SquareMap D (ModuleCat.of A.algebra A.algebra) :=
  ((TensorProduct.lid A.algebra A.algebra).trans (runScalar A D)).toLinearMap

/-- With it the unit line is a square root of the relative determinant. -/
theorem isRoot_unitSquare (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation) :
    ChainPoint.SquareMap.IsRoot (unitSquare A D) :=
  ⟨inferInstanceAs (Module.Invertible A.algebra A.algebra),
    ((TensorProduct.lid A.algebra A.algebra).trans (runScalar A D)).bijective⟩

/-- For a group with no Lie algebra the unit lines are roots over any chain. -/
def unitRoots (A : ChainPoint.{u, w} X (hopfGroup k H)) : RootedChainPoint.{u, w} k H X where
  chain := A
  root _ := ModuleCat.of A.algebra A.algebra
  invertible D := (isRoot_unitSquare A D).1
  square D := unitSquare A D
  square_bijective D := (isRoot_unitSquare A D).2
  mul _ := (TensorProduct.lid A.algebra A.algebra).toLinearMap
  mul_bijective _ := (TensorProduct.lid A.algebra A.algebra).bijective
  square_mul h x₁ y₁ x₂ y₂ :=
    (isRunComposite_iff A h _ _ _).2 (mul_mul_mul_comm (x₁ : A.algebra) y₁ x₂ y₂)
  mul_mul _ _ _ _ x y z := mul_assoc (x : A.algebra) y z
  mul_swap _ _ x y := mul_comm (y : A.algebra) x

/-- Two steps at any pair of points, equal or not, have roots with all three runs. -/
theorem exists_two_steps [Flat (hopfGroup k H).hom]
    [LocallyOfFinitePresentation (hopfGroup k H).hom] {R : CommAlgCat.{u} k}
    (x : Fin 2 → (testScheme R ⟶ X)) :
    ∃ A : RootedChainPoint.{u, w} k H X, A.chain.operation = ChainPoint.Sanity.pairConv ∧
      ∃ D₁ D₂ D₃ : RootSet A.chain.operation, RootSet.IsSplit D₁ D₂ D₃ :=
  ⟨unitRoots (ChainPoint.Sanity.trivialPoint ChainPoint.Sanity.pairConv x
      (fun _ _ h => absurd trivial h)), rfl,
    pairRun {0} ⟨0, rfl⟩, pairRun {1} ⟨1, rfl⟩, pairRun Set.univ ⟨0, trivial⟩, isSplit_pairRun⟩

/-- The scalar of the square of two elements of a line. -/
def squareScalar (A : RootedChainPoint.{u, w} k H X) (D : RootSet A.chain.operation)
    (x y : A.root D) : A.chain.algebra :=
  (runScalar A.chain D).symm (A.square D (x ⊗ₜ y))

/-- It determines the square. -/
theorem runScalar_squareScalar (A : RootedChainPoint.{u, w} k H X) (D : RootSet A.chain.operation)
    (x y : A.root D) : runScalar A.chain D (squareScalar A D x y) = A.square D (x ⊗ₜ y) :=
  (runScalar A.chain D).apply_symm_apply _

/-- Over a split run the squares of products have as scalars the products of scalars. -/
theorem squareScalar_mul (A : RootedChainPoint.{u, w} k H X) {D₁ D₂ D₃ : RootSet A.chain.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) (x₁ y₁ : A.root D₁) (x₂ y₂ : A.root D₂) :
    squareScalar A D₃ (A.mul h (x₁ ⊗ₜ x₂)) (A.mul h (y₁ ⊗ₜ y₂)) =
      squareScalar A D₁ x₁ y₁ * squareScalar A D₂ x₂ y₂ := by
  have key := A.square_mul h x₁ y₁ x₂ y₂
  rw [← runScalar_squareScalar, ← runScalar_squareScalar, ← runScalar_squareScalar] at key
  exact ((isRunComposite_iff A.chain h _ _ _).1 key).symm

/-- A morphism takes the scalar of a square to that of the square of the images. -/
theorem squareScalar_map {A B : RootedChainPoint.{u, w} k H X} (f : A ⟶ B)
    {D : RootSet A.chain.operation} {D' : RootSet B.chain.operation}
    (h : RootSet.IsComap f.chain.operation D D') (x y : A.root D) :
    f.chain.map.hom (squareScalar A D x y) = squareScalar B D' (f.root h x) (f.root h y) := by
  have key := f.root_square h x y
  rw [← runScalar_squareScalar, ← runScalar_squareScalar] at key
  exact ((isRunPushed_multiple_iff f.chain h _ _).1 key).symm

/-- The square of the unit line has the product as scalar. -/
theorem squareScalar_unitRoots (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation)
    (x y : A.algebra) : squareScalar (unitRoots A) D x y = x * y :=
  (runScalar A D).symm_apply_apply (x * y)

/-- No roots over a split run have squares with scalars one on the parts and, at a generator, an
inverse non-square on the union. -/
theorem not_isSquare_scalar (A : RootedChainPoint.{u, w} k H X)
    {D₁ D₂ D₃ : RootSet A.chain.operation} (h : RootSet.IsSplit D₁ D₂ D₃) (x₁ : A.root D₁)
    (x₂ : A.root D₂) (x₃ : A.root D₃) (e₁ : squareScalar A D₁ x₁ x₁ = 1)
    (e₂ : squareScalar A D₂ x₂ x₂ = 1) (c : A.chain.algebra) (hc : ¬ IsSquare c)
    (hx : ∀ y : A.root D₃, ∃ r : A.chain.algebra, y = r • x₃) :
    squareScalar A D₃ x₃ x₃ * c ≠ 1 := fun e₃ => by
  obtain ⟨r, hr⟩ := hx (A.mul h (x₁ ⊗ₜ x₂))
  have e := squareScalar_mul A h x₁ x₁ x₂ x₂
  have e' : squareScalar A D₃ (r • x₃) (r • x₃) = r * r * squareScalar A D₃ x₃ x₃ := by
    simp only [squareScalar, smul_tmul_smul, map_smul, smul_eq_mul]
  rw [e₁, e₂, one_mul, hr, e'] at e
  exact hc ⟨r, by rw [← mul_one (r * r), ← e₃, ← mul_assoc, e, one_mul]⟩

/-- A morphism of unit lines over the identity scales by a square root of one. -/
theorem root_sq_eq_one (A : ChainPoint.{u, w} X (hopfGroup k H)) (f : unitRoots A ⟶ unitRoots A)
    {D : RootSet A.operation} (h : RootSet.IsComap f.chain.operation D D) (c : A.algebra)
    (hc : f.root h (1 : A.algebra) = c) : c * c = 1 := by
  have key := squareScalar_map f h (1 : A.algebra) (1 : A.algebra)
  rw [hc] at key
  exact (squareScalar_unitRoots A D c c).symm.trans (key.symm.trans
    ((congrArg _ ((squareScalar_unitRoots A D 1 1).trans (one_mul 1))).trans (map_one _)))

/-- A morphism of unit lines scales a union of two runs by the product of its scalars on them. -/
theorem root_one_mul (A : ChainPoint.{u, w} X (hopfGroup k H)) (f : unitRoots A ⟶ unitRoots A)
    {D₁ D₂ D₃ : RootSet A.operation} (h₁ : RootSet.IsComap f.chain.operation D₁ D₁)
    (h₂ : RootSet.IsComap f.chain.operation D₂ D₂) (h₃ : RootSet.IsComap f.chain.operation D₃ D₃)
    (h : RootSet.IsSplit D₁ D₂ D₃) (c₁ c₂ c₃ : A.algebra) (e₁ : f.root h₁ (1 : A.algebra) = c₁)
    (e₂ : f.root h₂ (1 : A.algebra) = c₂) (e₃ : f.root h₃ (1 : A.algebra) = c₃) : c₃ = c₁ * c₂ := by
  have key := f.root_mul h₁ h₂ h₃ h h (1 : A.algebra) (1 : A.algebra)
  have e : (unitRoots A).mul h ((1 : A.algebra) ⊗ₜ (1 : A.algebra)) = show A.algebra from 1 :=
    one_mul (1 : A.algebra)
  rw [e₁, e₂, e, e₃] at key
  exact key

/-- Scaling the unit line, over the identity of the chain. -/
def scaleRoot (A : ChainPoint.{u, w} X (hopfGroup k H)) (c : A.algebra) :
    A.algebra →ₛₗ[(ChainPoint.Hom.id A).map.hom.toRingHom] A.algebra where
  toFun x := c * x
  map_add' x y := mul_add c x y
  map_smul' r x := mul_left_comm c r x

/-- Scaling respects the squares exactly for square roots of one. -/
theorem isRootSquare_scale_iff (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation)
    (h : RootSet.IsComap (ChainPoint.Hom.id A).operation D D) (c : A.algebra) :
    ChainPoint.IsRootSquare (ChainPoint.Hom.id A) h (isRoot_unitSquare A D) (isRoot_unitSquare A D)
      (scaleRoot A c) ↔ c * c = 1 := by
  refine ⟨fun hc => ?_, fun hc (x : A.algebra) (y : A.algebra) =>
    (isRunPushed_multiple_iff _ h (x * y) (c * x * (c * y))).2 ?_⟩
  · have key : (c * 1) * (c * 1) = (1 : A.algebra) * 1 :=
      (isRunPushed_multiple_iff (ChainPoint.Hom.id A) h _ _).1 (hc (1 : A.algebra) (1 : A.algebra))
    simpa using key
  · change c * x * (c * y) = x * y
    rw [mul_mul_mul_comm, hc, one_mul]

/-- Multiplication of scalars as products squares to composites. -/
theorem isSquareMul_unit (A : ChainPoint.{u, w} X (hopfGroup k H))
    {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃) :
    A.IsSquareMul h (M₁ := ModuleCat.of A.algebra A.algebra)
      (M₂ := ModuleCat.of A.algebra A.algebra) (M₃ := ModuleCat.of A.algebra A.algebra)
      (unitSquare A D₁) (unitSquare A D₂) (unitSquare A D₃)
      (TensorProduct.lid A.algebra A.algebra).toLinearMap :=
  (unitRoots A).square_mul h

/-- For a group with no Lie algebra any two elements over the parts have exactly one composite. -/
theorem existsUnique_isRunComposite (A : ChainPoint.{u, w} X (hopfGroup k H))
    {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃) (ω₁ : A.RunDet D₁)
    (ω₂ : A.RunDet D₂) : ∃! ω₃, A.IsRunComposite h ω₁ ω₂ ω₃ := by
  obtain ⟨a, rfl⟩ := (runScalar A D₁).surjective ω₁
  obtain ⟨b, rfl⟩ := (runScalar A D₂).surjective ω₂
  refine ⟨runScalar A D₃ (a * b), (isRunComposite_iff A h a b _).2 rfl, fun ω hω => ?_⟩
  obtain ⟨c, rfl⟩ := (runScalar A D₃).surjective ω
  rw [(isRunComposite_iff A h a b c).1 hω]

end NoLieAlgebra

/-- Scalars multiply associatively. -/
theorem isAssociativeMul_lid (R : Type u) [CommRing R] :
    ChainPoint.IsAssociativeMul (M₁ := ModuleCat.of R R) (M₂ := ModuleCat.of R R)
      (M₃ := ModuleCat.of R R) (M₁₂ := ModuleCat.of R R) (M₂₃ := ModuleCat.of R R)
      (M := ModuleCat.of R R) (TensorProduct.lid R R).toLinearMap
      (TensorProduct.lid R R).toLinearMap (TensorProduct.lid R R).toLinearMap
      (TensorProduct.lid R R).toLinearMap :=
  fun x y z => mul_assoc (x : R) y z

/-- Scalars multiply in either order alike. -/
theorem isSwappedMul_lid (R : Type u) [CommRing R] :
    ChainPoint.IsSwappedMul (M₁ := ModuleCat.of R R) (M₂ := ModuleCat.of R R)
      (M₃ := ModuleCat.of R R) (TensorProduct.lid R R).toLinearMap
      (TensorProduct.lid R R).toLinearMap :=
  fun x y => mul_comm (y : R) x

/-- Scalars multiply associatively and in either order alike, and so the roots of two runs of which
neither is before the other have one product. -/
theorem mul_swap_of_scalars :
    (∀ (R : Type u) [CommRing R],
      ChainPoint.IsAssociativeMul (M₁ := ModuleCat.of R R) (M₂ := ModuleCat.of R R)
          (M₃ := ModuleCat.of R R) (M₁₂ := ModuleCat.of R R) (M₂₃ := ModuleCat.of R R)
          (M := ModuleCat.of R R) (TensorProduct.lid R R).toLinearMap
          (TensorProduct.lid R R).toLinearMap (TensorProduct.lid R R).toLinearMap
          (TensorProduct.lid R R).toLinearMap ∧
        ChainPoint.IsSwappedMul (M₁ := ModuleCat.of R R) (M₂ := ModuleCat.of R R)
          (M₃ := ModuleCat.of R R) (TensorProduct.lid R R).toLinearMap
          (TensorProduct.lid R R).toLinearMap) ∧
      ∀ {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
        {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] (A : RootedChainPoint.{u, w} k H X)
        {D₁ D₂ D₃ : RootSet A.chain.operation} (h : RootSet.IsSplit D₁ D₂ D₃)
        (h' : RootSet.IsSplit D₂ D₁ D₃) (x : A.root D₁) (y : A.root D₂),
        A.mul h' (y ⊗ₜ x) = A.mul h (x ⊗ₜ y) :=
  ⟨fun R _ => ⟨isAssociativeMul_lid R, isSwappedMul_lid R⟩, fun A _ _ _ h h' => A.mul_swap h h'⟩

section Maps

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {A : ChainPoint.{u, w} X (hopfGroup k H)}

/-- The map of `ω₃` is the composite of the maps of `ω₁` and `ω₂`: let the lattices `L₁` and `L₃`
have the same sections before the run and `L₁` and `L₂` the same between its parts.  If `ω₁` carries
`x` to `y` and `ω₂` carries `y` to `z`, then `ω₃` carries `x` to `z`. -/
def ComposesMaps {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃)
    (ω₁ : A.RunDet D₁) (ω₂ : A.RunDet D₂) (ω₃ : A.RunDet D₃) : Prop :=
  ∀ {L₁ L₂ L₃},
    (∀ v, v ∈ L₃.left ↔ A.sectionsRestrict h.labels_left h.around_before_left v ∈ L₁.left) →
    (∀ v, A.sectionsRestrict h.labels_left h.around_middle_left v ∈ L₁.right ↔
      A.sectionsRestrict h.labels_right h.around_middle_right v ∈ L₂.left) → ∀ {x y z},
    Carries ω₁.1 L₁ (.map (A.sectionsRestrict h.labels_left h.around_before_left) x)
      (.map (A.sectionsRestrict h.labels_left h.around_middle_left) y) →
    Carries ω₂.1 L₂ (.map (A.sectionsRestrict h.labels_right h.around_middle_right) y)
      (.map (A.sectionsRestrict h.labels_right h.around_after_right) z) →
    Carries ω₃.1 L₃ x z

/-- The element `ω` is the identity: it carries `1` to `1` for the lattice of all sections. -/
def IsIdentity {D : RootSet A.operation} (ω : A.RunDet D) : Prop :=
  ∃ L, L.left = ⊤ ∧ L.right = ⊤ ∧ Carries ω.1 L 1 1

end Maps

section Curve

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A B : ChainPoint.{u, w} X (hopfGroup k H)}

include hH in
/-- For a connected reductive group on a curve the relative determinant of every run is a line. -/
theorem invertible_runDet (D : RootSet A.operation) : Module.Invertible A.algebra (A.RunDet D) :=
  LanglandsSpectral.invertible_runDet_chainPoint hH A D

include hH in
/-- For a connected reductive group on a curve an element of the relative determinant of a run is
the same as a map `det (Λ₁ / L) → det (Λ₂ / L)` for any one lattice `L` contained in the sections
before the run and in those after it, and such lattices exist: the order is `det(Λ₁|Λ₂)`. -/
theorem bijective_value (D : RootSet A.operation) :
    Nonempty (CommonLattice A.algebra (A.graphsUnionIdeal D.labels)
      (A.agreeing D.agreesOff_before_after)) ∧
      ∀ L : CommonLattice A.algebra (A.graphsUnionIdeal D.labels)
        (A.agreeing D.agreesOff_before_after),
        Function.Bijective fun ω : A.RunDet D => ω.1 L :=
  have h := LanglandsSpectral.eq_zero_of_mem_agreeing hH A D.agreesOff_before_after
  ⟨(LanglandsSpectral.nonempty_stage_agreeing hH A D.agreesOff_before_after).map
      (ofStage (exists_graphsUnionIdeal_pow_le A _)), bijective_valueAt h.1 h.2
    (LanglandsSpectral.exists_lattice_le_agreeing hH A D.agreesOff_before_after)⟩

include hH in
/-- For a connected reductive group on a curve the relative determinant pulls back by one
semilinear map whose values span, and maps of lines respect squares exactly when they lie over
it. -/
theorem exists_pullback_isRootSquare_iff (f : ChainPoint.Hom A B) {D : RootSet A.operation}
    {D' : RootSet B.operation} (h : RootSet.IsComap f.operation D D') :
    ∃ p : A.RunDet D →ₛₗ[f.map.hom.toRingHom] B.RunDet D',
      Submodule.span B.algebra (Set.range p) = ⊤ ∧
        ∀ {M : ModuleCat.{u} A.algebra} {N : ModuleCat.{u} B.algebra} {sq : A.SquareMap D M}
          {sq' : B.SquareMap D' N} (hs : ChainPoint.SquareMap.IsRoot sq)
          (hs' : ChainPoint.SquareMap.IsRoot sq') (φ : M →ₛₗ[f.map.hom.toRingHom] N),
          ChainPoint.IsRootSquare f h hs hs' φ ↔ ∀ x y, p (sq (x ⊗ₜ y)) = sq' (φ x ⊗ₜ φ y) := by
  obtain ⟨p, hp, hiff⟩ := LanglandsTheory.exists_runPushMap hH f h
  exact ⟨p, hp, fun _ _ _ =>
    ⟨fun hs x y => ((hiff _ _).1 (hs x y)).symm, fun hs x y => (hiff _ _).2 (hs x y).symm⟩⟩

include hH in
/-- For a connected reductive group on a curve the elements of the parts of a split run have
exactly one composite, bilinearly, and composing is an isomorphism of lines. -/
theorem exists_compositeMap {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃) :
    ∃ c : A.RunDet D₁ ⊗[A.algebra] A.RunDet D₂ →ₗ[A.algebra] A.RunDet D₃, Function.Bijective c ∧
      ∀ ω₁ ω₂ ω₃, A.IsRunComposite h ω₁ ω₂ ω₃ ↔ ω₃ = c (ω₁ ⊗ₜ ω₂) :=
  LanglandsTheory.RunMul.exists_bijective_runCompositeMap hH A h

include hH in
/-- For a connected reductive group on a curve composing elements composes their maps, with no
factor and no sign: let the lattices `L₁` and `L₃` have the same sections before the run and `L₁`
and `L₂` the same between its parts.  If `ω₁` carries `x` to `y` and `ω₂` carries `y` to `z`, then
`ω₃` carries `x` to `z`. -/
theorem composite_carries {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃)
    {ω₁ ω₂ ω₃} (hω : A.IsRunComposite h ω₁ ω₂ ω₃) {L₁ L₂ L₃}
    (h₀ : ∀ v, v ∈ L₃.left ↔ A.sectionsRestrict h.labels_left h.around_before_left v ∈ L₁.left)
    (h₁ : ∀ v, A.sectionsRestrict h.labels_left h.around_middle_left v ∈ L₁.right ↔
      A.sectionsRestrict h.labels_right h.around_middle_right v ∈ L₂.left) {x y z}
    (hxy : Carries ω₁.1 L₁ (.map (A.sectionsRestrict h.labels_left h.around_before_left) x)
      (.map (A.sectionsRestrict h.labels_left h.around_middle_left) y))
    (hyz : Carries ω₂.1 L₂ (.map (A.sectionsRestrict h.labels_right h.around_middle_right) y)
      (.map (A.sectionsRestrict h.labels_right h.around_after_right) z)) : Carries ω₃.1 L₃ x z :=
  LanglandsTheory.RunMul.isRunComposite_carries hH h hω h₀ h₁ hxy hyz

include hH in
/-- The same in short: composing elements composes their maps. -/
theorem composesMaps {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃)
    {ω₁ ω₂ ω₃} (hω : A.IsRunComposite h ω₁ ω₂ ω₃) : ComposesMaps h ω₁ ω₂ ω₃ :=
  composite_carries hH h hω

include hH in
/-- Example: over a chain of trivial bundles the relative determinant of every run contains the
identity, which carries `1` to `1` for the lattice of all sections, and identities compose to the
identity. -/
theorem exists_identities [Flat (hopfGroup k H).hom]
    [LocallyOfFinitePresentation (hopfGroup k H).hom] {ρ : FactorisationOperation.{w}}
    {R : CommAlgCat.{u} k} (x : Label ρ → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (colour ρ) x) :
    ∃ ι : ∀ D, (ChainPoint.Sanity.trivialPoint (G := hopfGroup k H) ρ x hx).RunDet D,
      (∀ D, ∃ L, L.left = ⊤ ∧ L.right = ⊤ ∧ Carries (ι D).1 L 1 1) ∧
        ∀ {D₁ D₂ D₃} (h : RootSet.IsSplit D₁ D₂ D₃),
          (ChainPoint.Sanity.trivialPoint ρ x hx).IsRunComposite h (ι D₁) (ι D₂) (ι D₃) := by
  have h := LanglandsTheory.RunMul.exists_identities hH (A := ChainPoint.Sanity.trivialPoint ρ x hx)
    (fun _ v => ⟨(v, v), rfl, rfl⟩) fun _ v => ⟨(v, v), rfl, rfl⟩
  exact h

include hH in
/-- The same in short: identities compose to the identity. -/
theorem exists_isIdentity [Flat (hopfGroup k H).hom]
    [LocallyOfFinitePresentation (hopfGroup k H).hom] {ρ : FactorisationOperation.{w}}
    {R : CommAlgCat.{u} k} (x : Label ρ → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (colour ρ) x) :
    ∃ ι : ∀ D, (ChainPoint.Sanity.trivialPoint (G := hopfGroup k H) ρ x hx).RunDet D,
      (∀ D, IsIdentity (ι D)) ∧ ∀ {D₁ D₂ D₃} (h : RootSet.IsSplit D₁ D₂ D₃),
        (ChainPoint.Sanity.trivialPoint ρ x hx).IsRunComposite h (ι D₁) (ι D₂) (ι D₃) :=
  exists_identities hH x hx

include hH in
/-- For a connected reductive group on a curve the composite of two scalars is exactly their
product, with no factor and no sign. -/
theorem isRunComposite_iff_isScalar {D₁ D₂ D₃ : RootSet A.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) {ω₁ : A.RunDet D₁} {ω₂ : A.RunDet D₂} {ω₃ : A.RunDet D₃}
    {r s : A.algebra} (h₁ : IsScalar ω₁ r) (h₂ : IsScalar ω₂ s) :
    A.IsRunComposite h ω₁ ω₂ ω₃ ↔ IsScalar ω₃ (r * s) :=
  LanglandsTheory.RunMul.isRunComposite_iff_isScalar hH h h₁ h₂

include hH in
/-- Example: over a chain of trivial bundles the relative determinant of a run has exactly one
element of each scalar. -/
theorem existsUnique_isScalar [Flat (hopfGroup k H).hom]
    [LocallyOfFinitePresentation (hopfGroup k H).hom] {ρ : FactorisationOperation.{w}}
    {R : CommAlgCat.{u} k} (x : Label ρ → (testScheme R ⟶ X))
    (hx : IsClusterDisjoint X (colour ρ) x) (D : RootSet ρ) (r : R) :
    ∃! ω : (ChainPoint.Sanity.trivialPoint (G := hopfGroup k H) ρ x hx).RunDet D, IsScalar ω r :=
  LanglandsTheory.RunMul.existsUnique_isScalar hH (A := ChainPoint.Sanity.trivialPoint ρ x hx)
    (fun v => ⟨(v, v), rfl, rfl⟩) (fun v => ⟨(v, v), rfl, rfl⟩) r

include hH in
/-- For a connected reductive group on a curve composites of three runs do not depend on the
bracketing, whether roots exist or not: `γ₁₃₄ γ₁₂₃ = γ₁₂₄ γ₂₃₄`. -/
theorem composites_associate_of_reductive {D₁ D₂ D₃ D₁₂ D₂₃ D : RootSet A.operation}
    (h₁₂ : RootSet.IsSplit D₁ D₂ D₁₂) (h : RootSet.IsSplit D₁₂ D₃ D)
    (h₂₃ : RootSet.IsSplit D₂ D₃ D₂₃) (h' : RootSet.IsSplit D₁ D₂₃ D) {a b c ab bc abc}
    (e₁₂ : A.IsRunComposite h₁₂ a b ab) (e : A.IsRunComposite h ab c abc)
    (e₂₃ : A.IsRunComposite h₂₃ b c bc) : A.IsRunComposite h' a bc abc :=
  LanglandsTheory.RunMul.isRunComposite_assoc hH A h₁₂ h h₂₃ h' e₁₂ e e₂₃

include hH in
/-- For a connected reductive group on a curve two runs of which neither is before the other
compose to the same element in both orders, with no sign. -/
theorem composite_swap {D₁ D₂ D₃ : RootSet A.operation} (h : RootSet.IsSplit D₁ D₂ D₃)
    (h' : RootSet.IsSplit D₂ D₁ D₃) {a : A.RunDet D₁} {b : A.RunDet D₂} {c : A.RunDet D₃}
    (e : A.IsRunComposite h a b c) : A.IsRunComposite h' b a c :=
  LanglandsTheory.RunMul.isRunComposite_swap A hH h h' e

include hH in
/-- For a connected reductive group on a curve the two lattices of a run have relative rank zero:
the pairs that agree have the same corank in both.  So the sign `(-1) ^ (r * s)` of two relative
determinants of ranks `r` and `s` is `1`. -/
theorem finrank_before_eq_finrank_after (D : RootSet A.operation) [IsDomain A.algebra] :
    Module.finrank A.algebra (A.SectionsOn D.labels D.before ⧸
        (A.agreeing D.agreesOff_before_after).map (LinearMap.fst _ _ _)) =
      Module.finrank A.algebra (A.SectionsOn D.labels D.after ⧸
        (A.agreeing D.agreesOff_before_after).map (LinearMap.snd _ _ _)) :=
  LanglandsTheory.ChainSections.finrank_quotient_map_agreeing hH A D.agreesOff_before_after

include hH in
/-- Example: for a connected reductive group on a curve every chain over a field has roots of all
its runs, whatever the steps and their order. -/
theorem exists_roots_of_isField (hA : IsField A.algebra) :
    ∃ B : RootedChainPoint.{u, w} k H X, B.chain = A :=
  LanglandsTheory.UnitAssociative.exists_rootedChainPoint_of_field hH A hA
    fun {_ _ _} h h' {_ _ _} e => LanglandsTheory.RunMul.isRunComposite_swap A hH h h' e

include hH in
/-- For a connected reductive group on a curve the relative determinant of a run is not zero over
an algebra that is not. -/
theorem nontrivial_runDet (D : RootSet A.operation) [Nontrivial A.algebra] :
    Nontrivial (A.RunDet D) :=
  have := invertible_runDet hH D
  not_subsingleton_iff_nontrivial.1 fun _ => not_subsingleton A.algebra ⟨fun _ _ =>
    FaithfulSMul.eq_of_smul_eq_smul (α := A.RunDet D) fun _ => Subsingleton.elim _ _⟩

include hH in
/-- For a connected reductive group and a curve with a point forgetting the roots is not faithful:
a step has its sign as an automorphism. -/
theorem not_faithful_toChain (p : testScheme (CommAlgCat.of k k) ⟶ X) :
    ¬ (RootedChainPoint.toChain.{u, w} k H X).Faithful := by
  have := LanglandsTheory.DiscSections.flat_hopfGroup k H
  have := LanglandsTheory.DiscSections.locallyOfFinitePresentation_hopfGroup k H
  have hA : ∃ (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation),
      D.carrier.ncard = 1 ∧ IsField A.algebra ∧ ∀ r : A.algebra, 2 * r = 0 → r = 0 :=
    ⟨ChainPoint.Sanity.trivialPoint ChainPoint.Sanity.pairConv.{w} (fun _ => p)
      (fun _ _ h => absurd trivial h), pairRun.{w} {0} ⟨0, rfl⟩, Set.ncard_singleton (0 : Fin 2),
      Field.toIsField k, fun r (hr : (2 : k) * (show k from r) = 0) =>
        (mul_eq_zero.1 hr).resolve_left two_ne_zero⟩
  refine hA.elim fun A h => h.elim fun D h => ?_
  refine (exists_roots_of_isField (A := A) hH h.2.1).elim fun B hB => ?_
  subst hB
  have := h.2.1.nontrivial
  exact not_faithful_of_step B D h.1 h.2.2

end Curve

section OneRun

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- With one run only, as for one step, every line whose square is identified with the relative
determinant is a root. -/
def oneRunRoots (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation)
    (hD : ∀ D' : RootSet A.operation, D' = D) (M : ModuleCat.{u} A.algebra)
    (hM : Module.Invertible A.algebra M) (sq : A.SquareMap D M) (hsq : Function.Bijective sq) :
    RootedChainPoint.{u, w} k H X :=
  have hno : ∀ {D₁ D₂ D₃ : RootSet A.operation}, ¬ RootSet.IsSplit D₁ D₂ D₃ :=
    fun {D₁ D₂ _} h => by
      obtain ⟨a, ha⟩ := D₁.nonempty
      exact Set.disjoint_left.1 h.disjoint ha (by rwa [hD D₂, ← hD D₁])
  { chain := A
    root := fun _ => M
    invertible := fun _ => hM
    square := fun D' => hD D' ▸ sq
    square_bijective := fun D' => by obtain rfl := hD D'; exact hsq
    mul := fun h => (hno h).elim
    mul_bijective := fun h => (hno h).elim
    square_mul := fun h => (hno h).elim
    mul_mul := fun h => (hno h).elim
    mul_swap := fun h => (hno h).elim }

/-- With one run only a chain has roots exactly when its relative determinant has a square root. -/
theorem exists_roots_iff (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation)
    (hD : ∀ D' : RootSet A.operation, D' = D) :
    (∃ B : RootedChainPoint.{u, w} k H X, B.chain = A) ↔
      ∃ (M : ModuleCat.{u} A.algebra) (sq : A.SquareMap D M),
        Module.Invertible A.algebra M ∧ Function.Bijective sq := by
  refine ⟨?_, fun ⟨M, sq, hM, hsq⟩ => ⟨oneRunRoots A D hD M hM sq hsq, rfl⟩⟩
  rintro ⟨B, rfl⟩
  exact ⟨B.root D, B.square D, B.invertible D, B.square_bijective D⟩

end OneRun

section DetBunG

open LanglandsSpectral (bijective_of_span_range invertible_linearMap)

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {C : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}

section Ratio

variable (L : StackLine (bunStack X (hopfGroup k H))) (f : CrossChain C B)
  (D : RootSet B.chain.operation)

/-- The square of a line is the ratio of `L` at the bundles on the curve after and before a run. -/
abbrev SquaresToRatio (M : ModuleCat.{u} B.chain.algebra) : Prop :=
  ∃ e : M ⊗[B.chain.algebra] M ≃+ f.LineRatio L D.before D.after rfl rfl,
    ∀ (r : C.algebra) t, e (f.map.hom r • t) = r • e t

omit [Algebra.FiniteType k H] in
/-- The ratio of a line at the bundles after and before a run is a line. -/
theorem invertible_lineRatio :
    Module.Invertible C.algebra (f.LineRatio L D.before D.after rfl rfl) :=
  have : Module.Invertible C.algebra (f.cutLine L D.before rfl) :=
    L.invertible (f.cutPoint D.before rfl)
  have : Module.Invertible C.algebra (f.cutLine L D.after rfl) :=
    L.invertible (f.cutPoint D.after rfl)
  invertible_linearMap (M := f.cutLine L D.before rfl) (M' := f.cutLine L D.after rfl)

end Ratio

variable {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, w} L} (hχ : IsDetRatio χ)

include hχ

/-- A square root of the relative determinant of a run is one of the ratio of `detBunG`. -/
theorem squaresToRatio_of_isRoot (f : CrossChain C B)
    (hf : Function.Bijective f.map.hom.toRingHom) {D : RootSet B.chain.operation}
    {M : ModuleCat.{u} B.chain.algebra} {sq : B.chain.SquareMap D M}
    (hs : ChainPoint.SquareMap.IsRoot sq) : SquaresToRatio L f D M := by
  have := hs.1
  let s := LinearEquiv.ofBijective sq hs.2
  have : Module.Invertible B.chain.algebra (B.chain.RunDet D) := Module.Invertible.congr s
  have := invertible_lineRatio L f D
  let c := AddEquiv.ofBijective (χ f D).toAddMonoidHom
    (bijective_of_span_range hf (χ f D) (hχ.span_range f D))
  refine ⟨s.toAddEquiv.trans c.symm, fun r t => ?_⟩
  refine c.injective ((c.apply_symm_apply _).trans ((map_smul s _ t).trans ?_))
  refine Eq.trans ?_ ((χ f D).map_smulₛₗ r (c.symm (s t))).symm
  exact congrArg _ (c.apply_symm_apply (s t)).symm

/-- **The roots are those of `detBunG`**: where bundles on the curve restrict to a chain on discs,
the square of the root of a run is the ratio of `detBunG` at the bundles after and before it. -/
theorem root_squaresToRatio (A : RootedColourChain.{u, w} k H X) (f : CrossChain C A.colourChain)
    (hf : Function.Bijective f.map.hom.toRingHom) (D : RootSet A.colourChain.chain.operation) :
    SquaresToRatio L f D (A.rootModule D) :=
  squaresToRatio_of_isRoot hχ f hf (sq := A.square D)
    ⟨A.point.invertible D, A.point.square_bijective D⟩

end DetBunG

/-- For a connected reductive group on a curve one step has roots exactly where the ratio of
`detBunG` at the bundles after and before it has a square root. -/
theorem exists_roots_iff_squaresToRatio {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {L : StackLine (bunStack X (hopfGroup k H))}
    {χ : RatioFamily.{u, w} L} (hχ : IsDetRatio χ) {C : GlobalChain.{u, w} X (hopfGroup k H)}
    {B : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain C B)
    (hf : Function.Bijective f.map.hom.toRingHom) (D : RootSet B.chain.operation)
    (hD : ∀ D' : RootSet B.chain.operation, D' = D) :
    (∃ A : RootedChainPoint.{u, w} k H X, A.chain = B.chain) ↔
      ∃ M : ModuleCat.{u} B.chain.algebra,
        Module.Invertible B.chain.algebra M ∧ SquaresToRatio L f D M := by
  refine (exists_roots_iff B.chain D hD).trans (exists_congr fun M => ⟨fun ⟨sq, hM, hsq⟩ =>
    ⟨hM, squaresToRatio_of_isRoot hχ f hf (sq := sq) ⟨hM, hsq⟩⟩, fun ⟨hM, e, he⟩ => ?_⟩)
  have := LanglandsSpectral.invertible_runDet_chainPoint hH B.chain D
  have := invertible_lineRatio L f D
  exact ⟨{  toFun := fun t => χ f D (e t)
            map_add' := fun s t => by rw [map_add, map_add]
            map_smul' := fun s t => by
              obtain ⟨r, rfl⟩ := hf.2 s
              exact (congrArg (χ f D) (he r t)).trans ((χ f D).map_smulₛₗ r (e t)) }, hM,
    (LanglandsSpectral.bijective_of_span_range hf (χ f D) (hχ.span_range f D)).comp e.bijective⟩

section Roots

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] (A : RootedChainPoint.{u, w} k H X)

/-- Where composing is a map of lines and roots exist it is an isomorphism, as `γ₁₂₃` is. -/
theorem bijective_compositeMap {D₁ D₂ D₃ : RootSet A.chain.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃)
    (c : A.chain.RunDet D₁ ⊗[A.chain.algebra] A.chain.RunDet D₂ →ₗ[A.chain.algebra]
      A.chain.RunDet D₃)
    (hc : ∀ ω₁ ω₂ ω₃, A.chain.IsRunComposite h ω₁ ω₂ ω₃ ↔ ω₃ = c (ω₁ ⊗ₜ ω₂)) :
    Function.Bijective c := by
  let e₁ := LinearEquiv.ofBijective (A.square D₁) (A.square_bijective D₁)
  let e₂ := LinearEquiv.ofBijective (A.square D₂) (A.square_bijective D₂)
  let e₃ := LinearEquiv.ofBijective (A.square D₃) (A.square_bijective D₃)
  let μ := LinearEquiv.ofBijective (A.mul h) (A.mul_bijective h)
  have key : c ∘ₗ (TensorProduct.congr e₁ e₂).toLinearMap =
      ((TensorProduct.tensorTensorTensorComm A.chain.algebra _ _ _ _).trans
        ((TensorProduct.congr μ μ).trans e₃)).toLinearMap :=
    TensorProduct.ext_fourfold' fun x₁ y₁ x₂ y₂ =>
      ((hc _ _ _).1 (A.square_mul h x₁ y₁ x₂ y₂)).symm
  have hb : Function.Bijective (c ∘ₗ (TensorProduct.congr e₁ e₂).toLinearMap) :=
    key ▸ LinearEquiv.bijective _
  exact (Function.Bijective.of_comp_iff _ (TensorProduct.congr e₁ e₂).bijective).1 hb

end Roots

section Signs

open LanglandsTheory.RootedMorphisms

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- The systems of signs of the runs of a chain with roots. -/
abbrev Signs (A : RootedChainPoint.{u, w} k H X) :=
  {ε : RootSet A.chain.operation → A.chain.algebra //
    (∀ D, ε D * ε D = 1) ∧ ∀ {D₁ D₂ D₃}, RootSet.IsSplit D₁ D₂ D₃ → ε D₃ = ε D₁ * ε D₂}

/-- The product of two systems of signs, run by run. -/
abbrev mulSigns (A : RootedChainPoint.{u, w} k H X) (ε ε' : Signs A) : Signs A :=
  ⟨ε.1 * ε'.1, IsSigns.mul ε.2 ε'.2⟩

/-- A system of signs is one sign for each step, as for a product of gerbes over the steps. -/
theorem bijective_stepSigns (A : RootedChainPoint.{u, w} k H X) : Function.Bijective
    fun (ε : Signs A) (x : heckeInputs A.chain.operation) =>
      (⟨ε.1 (LanglandsTheory.inputRun x.2), ε.2.1 _⟩ : {r : A.chain.algebra // r * r = 1}) := by
  classical
  refine ⟨fun ε ε' h => Subtype.ext (funext fun D => ?_), fun s => ?_⟩
  · induction D using LanglandsTheory.runs_induction with
    | h₁ D hD =>
      obtain ⟨x, hx⟩ := D.nonempty
      have e : D = LanglandsTheory.inputRun (D.subset_heckeInputs hx) :=
        RootSet.ext (hD.eq_singleton_of_mem hx)
      rw [e]
      exact congrArg Subtype.val (congrFun h ⟨x, D.subset_heckeInputs hx⟩)
    | h₂ hs e₁ e₂ => rw [ε.2.2 hs, ε'.2.2 hs, e₁, e₂]
  · let t x : A.chain.algebra :=
      if h : x ∈ heckeInputs A.chain.operation then (s ⟨x, h⟩).1 else 1
    have ht x : t x * t x = 1 := by
      by_cases h : x ∈ heckeInputs A.chain.operation
      · simpa only [t, dif_pos h] using (s ⟨x, h⟩).2
      · simp only [t, dif_neg h, mul_one]
    refine ⟨⟨fun D => ∏ᶠ x ∈ D.carrier, t x, fun D => ?_, fun {D₁ D₂ D₃} h => ?_⟩,
      funext fun x => Subtype.ext ((finprod_mem_singleton (f := t)).trans (dif_pos x.2))⟩
    · rw [← finprod_mem_mul_distrib D.carrier.toFinite]
      exact (finprod_mem_congr rfl fun x _ => ht x).trans (finprod_mem_one _)
    · change ∏ᶠ x ∈ D₃.carrier, t x = _
      rw [← h.union_eq]
      exact finprod_mem_union h.disjoint D₁.carrier.toFinite D₂.carrier.toFinite

/-- With a root the relative determinant is invertible, whatever the group. -/
theorem invertible_runDet_of_root (A : RootedChainPoint.{u, w} k H X)
    (D : RootSet A.chain.operation) : Module.Invertible A.chain.algebra (A.chain.RunDet D) :=
  LanglandsTheory.RootedMorphisms.invertible_runDet D

end Signs

section Morphisms

open LanglandsTheory.RootedMorphisms

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

include hH in
/-- For a connected reductive group on a curve the identity of a chain pulls each element of a
relative determinant back to itself alone. -/
theorem isRunPushed_id_iff (A : ChainPoint.{u, w} X (hopfGroup k H)) (D : RootSet A.operation)
    (h : RootSet.IsComap (ChainPoint.Hom.id A).operation D D) (ω ω' : A.RunDet D) :
    ChainPoint.IsRunPushed (ChainPoint.Hom.id A) h ω ω' ↔ ω = ω' := by
  obtain ⟨p, -, hp⟩ := LanglandsTheory.exists_runPushMap hH (ChainPoint.Hom.id A) h
  exact ⟨fun e => ((hp _ _).1 (ChainPoint.isRunPushed_self h ω)).trans ((hp _ _).1 e).symm,
    fun e => e ▸ ChainPoint.isRunPushed_self h ω⟩

include hH in
/-- Law: for a connected reductive group on a curve pushing along a composite is pushing twice. -/
theorem isRunPushed_comp_iff {P Q S : ChainPoint.{u, w} X (hopfGroup k H)}
    {f : ChainPoint.Hom P Q} {g : ChainPoint.Hom Q S} {D : RootSet P.operation}
    {D' : RootSet Q.operation} {D'' : RootSet S.operation}
    (h : RootSet.IsComap f.operation D D') (h' : RootSet.IsComap g.operation D' D'')
    (h'' : RootSet.IsComap (ChainPoint.Hom.comp f g).operation D D'') (ω : P.RunDet D)
    (ω'' : S.RunDet D'') :
    ChainPoint.IsRunPushed (ChainPoint.Hom.comp f g) h'' ω ω'' ↔
      ∃ ω', ChainPoint.IsRunPushed f h ω ω' ∧ ChainPoint.IsRunPushed g h' ω' ω'' := by
  obtain ⟨p, -, hp⟩ := LanglandsTheory.exists_runPushMap hH f h
  obtain ⟨q, -, hq⟩ := LanglandsTheory.exists_runPushMap hH g h'
  obtain ⟨r, -, hr⟩ := LanglandsTheory.exists_runPushMap hH (ChainPoint.Hom.comp f g) h''
  have key : ChainPoint.IsRunPushed (ChainPoint.Hom.comp f g) h'' ω (q (p ω)) :=
    ((hp _ _).2 rfl).trans ((hq _ _).2 rfl) h''
  refine ⟨fun e => ⟨p ω, (hp _ _).2 rfl, (hq _ _).2 ?_⟩, fun ⟨ω', e, e'⟩ => e.trans e' h''⟩
  exact ((hr _ _).1 e).trans ((hr _ _).1 key).symm

include hH in
/-- For a connected reductive group on a curve the morphisms over the identity of a chain are the
systems of signs, one for each run, multiplicative in split runs, and composing multiplies them. -/
theorem exists_signEquiv (A : RootedChainPoint.{u, w} k H X) :
    ∃ e : Signs A ≃ {f : A ⟶ A // f.chain = ChainPoint.Hom.id A.chain},
      ∀ ε ε', ((e ε).1 ≫ (e ε').1) = (e (mulSigns A ε ε')).1 :=
  have h : IsRigid A.chain := fun D h ω ω' => (isRunPushed_id_iff hH A.chain D h ω ω').1
  ⟨signEquiv h, fun ε ε' => signEquiv_comp h ε ε'⟩

include hH in
/-- There every morphism over the identity of a chain is an isomorphism, as in a gerbe. -/
theorem isIso_over_id {A : RootedChainPoint.{u, w} k H X} {f : A ⟶ A}
    (hf : f.chain = ChainPoint.Hom.id A.chain) : IsIso f :=
  isIso_of_chain_eq_id (fun D h ω ω' => (isRunPushed_id_iff hH A.chain D h ω ω').1) hf

end Morphisms

section Twists

open LanglandsTheory.RootedMorphisms

/-- On the two steps over the base over `ℚ`: roots twisted by two per step have no map over the
identity to the untwisted ones, roots twisted by four do, and one of the two steps alone can have
its sign changed. -/
theorem exists_morphisms_rat :
    ∃ two : (baseChain.{0, w} ℚ).algebraˣ, (show ℚ from two.val) = 2 ∧
      (¬ ∃ f : twistRoots (baseChain.{0, w} ℚ) two ⟶ twistRoots (baseChain.{0, w} ℚ) 1,
        f.chain = ChainPoint.Hom.id (baseChain.{0, w} ℚ)) ∧
      ∃ f : twistRoots (baseChain.{0, w} ℚ) (two ^ 2 * 1) ⟶ twistRoots (baseChain.{0, w} ℚ) 1,
        f.chain = ChainPoint.Hom.id (baseChain.{0, w} ℚ) := by
  refine ⟨Units.mk0 (2 : ℚ) two_ne_zero, rfl,
    not_exists_twist _ _ _ (D := pairRun.{w} {0} ⟨0, rfl⟩) (Set.ncard_singleton (0 : Fin 2)) ?_,
    exists_twist _ _ _⟩
  · have h2 : ¬ IsSquare ((Units.mk0 (2 : ℚ) two_ne_zero / 1 : ℚˣ) : ℚ) := by
      rw [div_one, Units.val_mk0, ← Nat.cast_two, Rat.isSquare_natCast_iff]
      exact Nat.prime_two.not_isSquare
    exact h2

/-- On the two steps over the base over `ℚ` a morphism over the identity negates the root of the
first step. -/
theorem exists_morphism_neg_rat :
    ∃ f : twistRoots (baseChain.{0, w} ℚ) 1 ⟶ twistRoots (baseChain.{0, w} ℚ) 1,
      f.chain = ChainPoint.Hom.id (baseChain.{0, w} ℚ) ∧
        ∀ h : RootSet.IsComap f.chain.operation (pairRun {0} ⟨0, rfl⟩) (pairRun {0} ⟨0, rfl⟩),
          f.root h (1 : ℚ) = (-1 : ℚ) :=
  have ⟨f, hf, hs⟩ := exists_sign_first.{0, w} ℚ
  ⟨f, hf, fun h => (hs _ h).1 rfl⟩

end Twists

section Circle

open MobiusLine

/-- Over the functions on a circle a step has free roots and roots that are not free, those of the
Möbius line. -/
theorem exists_roots_not_free : ∃ A B : RootedChainPoint.{0, w} ℝ ℝ (base ℝ), A.chain = B.chain ∧
    (∀ D, Module.Free A.chain.algebra (A.root D)) ∧
      ∃ D, ¬ Module.Free B.chain.algebra (B.root D) :=
  have x : testScheme (CommAlgCat.of ℝ ℝ) ⟶ base ℝ := Over.mkIdTerminal.from _
  ⟨(MobiusRoots.unitRoots ℝ x).point, (MobiusRoots.mobiusRoots ℝ x).point, rfl,
    fun _ => inferInstanceAs (Module.Free periodic periodic), HeckePointCrossing.run, not_free⟩

set_option synthInstance.maxHeartbeats 40000 in
/-- The Möbius line maps to the free root along the double cover of the circle, where not every
function comes from the circle.  Nothing maps back: the line has no generator. -/
theorem exists_hom_one_way : ∃ (A B : RootedChainPoint.{0, w} ℝ ℝ (base ℝ)) (f : A ⟶ B),
    ¬ Function.Surjective (RootedChainPoint.Hom.chain f).map.hom ∧ IsEmpty (B ⟶ A) := by
  have x : testScheme (CommAlgCat.of ℝ ℝ) ⟶ base ℝ := Over.mkIdTerminal.from _
  refine ⟨(MobiusRoots.mobiusRoots ℝ x).point, (MobiusRoots.unitRoots ℝ x).point,
    RootedColourChain.Hom.point (MobiusRoots.doubleCover ℝ x), not_surjective_doubling,
    ⟨fun g => ?_⟩⟩
  have h := RootSet.isComap_comap (RootedChainPoint.Hom.chain g).operation HeckePointCrossing.run
  let r : periodic → mobius := RootedChainPoint.Hom.root g h
  have hr : ∀ f, ∃ c : periodic, c • r 1 = r f := fun f =>
    ⟨_, ((congrArg r (mul_one f).symm).trans
      ((RootedChainPoint.Hom.root g h).map_smulₛₗ f (1 : periodic))).symm⟩
  refine span_singleton_ne_top (r 1) (top_unique
    ((RootedChainPoint.Hom.span_root g h).ge.trans (Submodule.span_le.2 ?_)))
  rintro _ ⟨f, rfl⟩
  exact show r f ∈ Submodule.span periodic {r 1} from Submodule.mem_span_singleton.2 (hr f)

/-- Half a turn `t` of the double cover and the sign `s`, over the identity of the chain, have the
same composite with the map `f` from the Möbius line, and it is not `f`. -/
theorem exists_half_turn : ∃ (A B : RootedChainPoint.{0, w} ℝ ℝ (base ℝ)) (f : A ⟶ B)
    (t s : B ⟶ B), RootedChainPoint.Hom.chain s = ChainPoint.Hom.id B.chain ∧
      f ≫ t = f ≫ s ∧ f ≫ s ≠ f :=
  have x : testScheme (CommAlgCat.of ℝ ℝ) ⟶ base ℝ := Over.mkIdTerminal.from _
  ⟨(MobiusRoots.mobiusRoots ℝ x).point, (MobiusRoots.unitRoots ℝ x).point,
    RootedColourChain.Hom.point (MobiusRoots.doubleCover ℝ x),
    RootedColourChain.Hom.point (MobiusRoots.turn ℝ x),
    RootedColourChain.Hom.point (MobiusRoots.sign ℝ x), rfl,
    congrArg RootedColourChain.Hom.point (MobiusRoots.doubleCover_turn (H := ℝ) x),
    fun e => MobiusRoots.doubleCover_sign_ne (H := ℝ) x
      (RootedColourChain.Hom.ext' (Category.comp_id _) e)⟩

end Circle

section ThreeRuns

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- Three runs, each after the one before, with the unions of neighbours and of all. -/
structure ThreeRuns (P : ChainPoint.{u, w} X (hopfGroup k H)) where
  (D₁ D₂ D₃ D₁₂ D₂₃ D : RootSet P.operation)
  h₁₂ : RootSet.IsSplit D₁ D₂ D₁₂
  h : RootSet.IsSplit D₁₂ D₃ D
  h₂₃ : RootSet.IsSplit D₂ D₃ D₂₃
  h' : RootSet.IsSplit D₁ D₂₃ D

variable (A : RootedChainPoint.{u, w} k H X) (t : ThreeRuns A.chain)

/-- The product of three roots, the first two first. -/
abbrev mulLeft (x : A.root t.D₁) (y : A.root t.D₂) (z : A.root t.D₃) : A.root t.D :=
  A.mul t.h (A.mul t.h₁₂ (x ⊗ₜ y) ⊗ₜ z)

/-- The product of three roots, the last two first. -/
abbrev mulRight (x : A.root t.D₁) (y : A.root t.D₂) (z : A.root t.D₃) : A.root t.D :=
  A.mul t.h' (x ⊗ₜ A.mul t.h₂₃ (y ⊗ₜ z))

/-- As for `γ₁₃₄ γ₁₂₃ = γ₁₂₄ γ₂₃₄`, the scalar between the two bracketings of a product of three
roots is one. -/
theorem bracketing_scalar (x : A.root t.D₁) (y : A.root t.D₂) (z : A.root t.D₃)
    (c : A.chain.algebra) (e : mulLeft A t x y z = c • mulRight A t x y z) :
    c • mulRight A t x y z = mulRight A t x y z :=
  e.symm.trans (A.mul_mul t.h₁₂ t.h t.h₂₃ t.h' x y z)

/-- A linear map that sends every pair of elements of two runs to their composite, if any. -/
abbrev Composes (P : ChainPoint.{u, w} X (hopfGroup k H)) {E₁ E₂ E : RootSet P.operation}
    (h : RootSet.IsSplit E₁ E₂ E)
    (c : P.RunDet E₁ ⊗[P.algebra] P.RunDet E₂ →ₗ[P.algebra] P.RunDet E) : Prop :=
  ∀ a b ω, P.IsRunComposite h a b ω → ω = c (a ⊗ₜ b)

/-- The four compositions of three runs as linear maps. -/
structure Compositions (P : ChainPoint.{u, w} X (hopfGroup k H)) (t : ThreeRuns P) where
  c₁₂ : P.RunDet t.D₁ ⊗[P.algebra] P.RunDet t.D₂ →ₗ[P.algebra] P.RunDet t.D₁₂
  c : P.RunDet t.D₁₂ ⊗[P.algebra] P.RunDet t.D₃ →ₗ[P.algebra] P.RunDet t.D
  c₂₃ : P.RunDet t.D₂ ⊗[P.algebra] P.RunDet t.D₃ →ₗ[P.algebra] P.RunDet t.D₂₃
  c' : P.RunDet t.D₁ ⊗[P.algebra] P.RunDet t.D₂₃ →ₗ[P.algebra] P.RunDet t.D
  composes : Composes P t.h₁₂ c₁₂ ∧ Composes P t.h c ∧ Composes P t.h₂₃ c₂₃ ∧ Composes P t.h' c'

variable {P : ChainPoint.{u, w} X (hopfGroup k H)} {s : ThreeRuns P} (C : Compositions P s)

/-- Composing the first two first. -/
abbrev Compositions.left :
    (P.RunDet s.D₁ ⊗[P.algebra] P.RunDet s.D₂) ⊗[P.algebra] P.RunDet s.D₃ →ₗ[P.algebra]
      P.RunDet s.D :=
  C.c ∘ₗ C.c₁₂.rTensor (P.RunDet s.D₃)

/-- Composing the last two first. -/
abbrev Compositions.right :
    (P.RunDet s.D₁ ⊗[P.algebra] P.RunDet s.D₂) ⊗[P.algebra] P.RunDet s.D₃ →ₗ[P.algebra]
      P.RunDet s.D :=
  C.c' ∘ₗ C.c₂₃.lTensor (P.RunDet s.D₁) ∘ₗ
    (TensorProduct.assoc P.algebra (P.RunDet s.D₁) (P.RunDet s.D₂) (P.RunDet s.D₃)).toLinearMap

/-- Composing relative determinants is associative as maps of the lines of three runs, where roots
exist: `γ₁₃₄ γ₁₂₃ = γ₁₂₄ γ₂₃₄`. -/
theorem composites_associate (C : Compositions A.chain t) : C.left = C.right :=
  TensorProduct.ext_threefold fun a b d => LanglandsTheory.RunMul.compositeMap_assoc A t.h₁₂ t.h
    t.h₂₃ t.h' C.composes.1 C.composes.2.1 C.composes.2.2.1 C.composes.2.2.2 a b d

end ThreeRuns

/-- The unit line over three steps at a point. -/
abbrev unitLine (k : Type u) [Field k] :
    ModuleCat.{u} (LanglandsTheory.RootErrors.threeSteps.{u, w} k).algebra :=
  ModuleCat.of _ (LanglandsTheory.RootErrors.threeSteps.{u, w} k).algebra

/-- Maps of the unit lines over three steps with the properties of products of roots other than
associativity. -/
structure IsProductFamily {k : Type u} [Field k]
    (μ : RootSet (LanglandsTheory.RootErrors.threeSteps.{u, w} k).operation →
      (unitLine.{u, w} k ⊗[(LanglandsTheory.RootErrors.threeSteps.{u, w} k).algebra]
        unitLine.{u, w} k →ₗ[(LanglandsTheory.RootErrors.threeSteps.{u, w} k).algebra]
          unitLine.{u, w} k)) : Prop where
  bijective : ∀ D, Function.Bijective (μ D)
  square : ∀ {D₁ D₂ D₃} (h : RootSet.IsSplit D₁ D₂ D₃),
    (LanglandsTheory.RootErrors.threeSteps.{u, w} k).IsSquareMul h
      (LanglandsTheory.RootedMorphisms.twistSquare _ 1 D₁)
      (LanglandsTheory.RootedMorphisms.twistSquare _ 1 D₂)
      (LanglandsTheory.RootedMorphisms.twistSquare _ 1 D₃) (μ D₁)
  swap : ∀ {D₁ D₂ D₃}, RootSet.IsSplit D₁ D₂ D₃ → RootSet.IsSplit D₂ D₁ D₃ →
    ChainPoint.IsSwappedMul (μ D₁) (μ D₂)

open LanglandsTheory in
/-- Non-example: over three steps the unit lines have products, bijective, compatible with the
squares and the same in both orders, that do not associate. -/
theorem exists_nonassociative (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) :
    ∃ μ, IsProductFamily.{u, w} (k := k) μ ∧ ∃ D₁ D₂ D₁₂, RootSet.IsSplit D₁ D₂ D₁₂ ∧
      ¬ ChainPoint.IsAssociativeMul (μ D₁) (μ D₁₂) (μ D₂) (μ D₁) :=
  ⟨RootErrors.negatedMul (k := k),
    ⟨RootErrors.bijective_negatedMul, fun h => RootErrors.isSquareMul_negatedMul h,
      fun h h' => RootErrors.isSwappedMul_negatedMul h h'⟩,
    have ⟨D₁, D₂, _, D₁₂, _, _, h, _, _, _, hn⟩ :=
      RootErrors.exists_not_isAssociativeMul.{u, w} h2
    ⟨D₁, D₂, D₁₂, h, hn⟩⟩

section SpecialLinear

open HopfAlgebra LanglandsTheory.RunDetExamples SatakeTheory

/-- Over the complex numbers the group `SL₂` is connected and reductive. -/
theorem isReductive_specialLinear : ConnectedSpace (PrimeSpectrum (SpecialLinearFunctions ℂ 2)) ∧
    IsReductive ℂ (SpecialLinearFunctions ℂ 2) :=
  have := FurtherNotions.SemistableBundles.isDomain_functions 1
  ⟨inferInstanceAs (ConnectedSpace (PrimeSpectrum (SpecialLinearFunctions ℂ (1 + 1)))),
    FurtherNotions.SemistableBundles.isReductive 1⟩

/-- Example: at every point of a smooth projective curve some step glues the trivial `SL₂`-bundle to
itself by a diagonal matrix so that the sections common to both bundles have codimension two in
those of either, and its relative determinant has dimension one. -/
theorem exists_commonLattice_two {k : Type} [Field k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ (A : ChainPoint.{0, w} X (hopfGroup k (SpecialLinearFunctions k 2)))
      (D : RootSet A.operation) (L : CommonLattice A.algebra (A.graphsUnionIdeal D.labels)
        (A.agreeing D.agreesOff_before_after)),
      L.pairs = A.agreeing D.agreesOff_before_after ∧
        Module.finrank A.algebra (A.SectionsOn D.labels D.before ⧸ L.left) = 2 ∧
          Module.finrank A.algebra (A.SectionsOn D.labels D.after ⧸ L.right) = 2 ∧
            Module.finrank A.algebra (A.RunDet D) = 1 := by
  have := LanglandsTheory.DiscSections.flat_hopfGroup k (SpecialLinearFunctions k 2)
  have := LanglandsTheory.DiscSections.locallyOfFinitePresentation_hopfGroup k
    (SpecialLinearFunctions k 2)
  obtain ⟨u, ⟨L, hL, h₀, h₁⟩, h⟩ := exists_commonLattice_runDet.{w} x
  exact ⟨sl2Chain u, chainRun x u, L, hL, h₀, h₁, h⟩

/-- **Example: a step for `SL₂`.**  At every point of a smooth projective curve there is a step for
`SL₂` with a root of its relative determinant, which is not zero.  The matrix `diag(c, c⁻¹)` gives
an automorphism `f c` of the step with its root.  It multiplies the relative determinant by `c⁸` and
the root by `c⁴`, and these automorphisms compose as the matrices do. -/
theorem exists_step_specialLinear {k : Type} [Field k] [IsAlgClosed k] [CharZero k]
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    (x : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ (A : RootedChainPoint.{0, w} k (SpecialLinearFunctions k 2) X)
      (D : RootSet A.chain.operation) (f : kˣ → (A ⟶ A)), Nontrivial (A.chain.RunDet D) ∧
      (∀ c h (ω ζ : A.chain.RunDet D),
        ChainPoint.IsRunPushed (RootedChainPoint.Hom.chain (f c)) h ω ζ ↔
          ζ = algebraMap k A.chain.algebra (c ^ 8) • ω) ∧
      (∀ c h (v : A.root D), RootedChainPoint.Hom.root (D := D) (D' := D) (f c) h v =
        algebraMap k A.chain.algebra (c ^ 4) • v) ∧ ∀ c c', f c ≫ f c' = f (c * c') := by
  obtain ⟨A, D, t, f, hD, ht, hf, -, hr, hc⟩ := FurtherNotions.CrossChains.exists_rootedStep x
  have h1 : ∀ c, RootedChainPoint.Hom.chain (f 1 c) = t c := fun c => (hf c _).2 (.inl rfl)
  refine ⟨A, D, f 1, hD, fun c => ?_, fun c h v => ?_, fun c c' => ?_⟩
  · rw [h1]
    exact ht c
  · simpa using hr 1 c h v
  · simpa using hc 1 1 c c'

end SpecialLinear

end LanglandsStatement.RootedChainPointSanity

end
