import Canon.ClassicalLanglands.BunSemistable.Witnesses.SpecialLinear
import Canon.LanglandsStatement.DetLine.Sanity
import Canon.LanglandsStatement.RootedCrossChain
import Canon.Lemmas.LanglandsTheory.DetRatio.Exists
import Canon.Lemmas.LanglandsTheory.DiscSectionsExamples.SpecialLinear
import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Factor
import Canon.Lemmas.LanglandsTheory.Hecke.CrossRoots.Lift
import Canon.Lemmas.LanglandsTheory.Hecke.DetLineExists
import Canon.Lemmas.LanglandsTheory.RootedCross.CutSigns
import Canon.Lemmas.LanglandsTheory.RootedCross.GlobalSigns
import Canon.Lemmas.LanglandsTheory.RootedMorphisms.Examples
import Canon.Lemmas.LanglandsTheory.RootedMorphisms.Rigidity
import Canon.Lemmas.LanglandsTheory.RunMul.RunSwap
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.LanglandsTheory.UnitAssociative.FieldRoots
import Canon.Lemmas.LanglandsStatement.DetRatioTrivialGroup
import Canon.Lemmas.LanglandsStatement.HeckePointPair
import Canon.Lemmas.LanglandsStatement.MobiusRoots
import Canon.Lemmas.LanglandsStatement.UnitRootsTrivialGroup
import Canon.Lemmas.MainEquivalence.InducedRoots.RatioProducts
import Canon.Lemmas.FurtherNotions.CrossChains.RootedStep
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.RatioUnits
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.LinearCombination

/-!
# Tests for maps from chains with roots on the curve to chains with roots on discs

For a group with no Lie algebra the trivial line with its value at one identifies ratios with
relative determinants, and unit lines are roots on both sides.

* Every map of chains has roots: a ratio of unit roots goes to its value at one.  A sign for each
  step gives other roots over the same map, so the roots are data.
* If the roots of the discs square to twice the product, no map has roots at a rational point, as
  half is no square there.
* A line with such a map is the determinant line, so it is trivial.
* Signs are morphisms of discs with roots over the identity of the discs, other than the identity,
  and following by them signs the roots.
* Identities before and after keep the values at one.
* The image of the identity ratio squares to one, and along two steps values multiply, which maps
  negated on every run do not.

For any group and any line two ratios of roots have exactly one product.  A morphism over the
identity of the discs is a system of signs, so it undoes itself, and the roots of a run can be
negated from the curve.  If two identifications of the ratios differ by squares, roots for one are
roots for the other up to scalars.

Over the functions on a circle the Möbius line is a root of one step that is not free.  It maps to
free roots along the double cover, which half a turn changes by a sign, and nothing maps back.

For a connected reductive group on a smooth projective curve chains on discs over a field have
roots, as have all maps to discs from such a chain on the curve; exactly one morphism of roots leads
from one map to another over a map of discs.  For `SL₂` diagonal matrices act on a step and its
root.
-/

noncomputable section

namespace LanglandsStatement.RootedCrossChainSanity

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands DetRatioTrivialGroup HeckePointCrossing
open scoped TensorProduct

section Group

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [Subsingleton (HopfAlgebra.PointDerivation k H)] {X : Over (Spec (CommRingCat.of k))}
  [IsProper X.hom] {A : GlobalChain.{u, w} X (hopfGroup k H)}
  {B : ColourChain.{u, w} X (hopfGroup k H)}

/-- The discs with unit roots. -/
@[reducible] def unitColour (B : ColourChain.{u, w} X (hopfGroup k H)) :
    RootedColourChain.{u, w} k H X :=
  ⟨B.operation, unitPoint B.chain, B.operation_eq⟩

/-- The ratios of unit roots at the cuts of a run. -/
abbrev UnitRatio (f : CrossChain A B) (D : RootSet B.chain.operation) : Type u :=
  CrossChain.RootRatio (A := unitGlobal A) f D

/-- The identity as a ratio of unit roots. -/
def idRoot (f : CrossChain A B) (D : RootSet B.chain.operation) : UnitRatio f D :=
  (LinearMap.id : A.algebra →ₗ[A.algebra] A.algebra)

/-- The value at one of a ratio of unit roots. -/
def ratioValue (f : CrossChain A B) {D : RootSet B.chain.operation} (u : UnitRatio f D) :
    A.algebra :=
  u (1 : A.algebra)

/-- A ratio of unit roots to the image of its value at one, times a scalar. -/
def scaledRoot (f : CrossChain A B) (D : RootSet B.chain.operation) (c : B.chain.algebra) :
    UnitRatio f D →ₛₗ[f.map.hom.toRingHom] ModuleCat.of B.chain.algebra B.chain.algebra where
  toFun u := (c * f.map.hom (ratioValue f u) : B.chain.algebra)
  map_add' u v := by
    change c * f.map.hom (ratioValue f u + ratioValue f v) = _
    rw [map_add, mul_add]
  map_smul' r u := by
    change c * f.map.hom (r * ratioValue f u) = _
    rw [map_mul, mul_left_comm]
    rfl

omit [Algebra.FiniteType k H] [Subsingleton (HopfAlgebra.PointDerivation k H)] in
/-- Roots at equal cuts of unit roots are identified by the identity. -/
theorem unit_rootCast {c c' : GlobalCut A.operation} (e : c = c') (x : A.algebra) :
    (unitGlobal A).rootCast e x = x := by
  subst e
  rfl

omit [Subsingleton (HopfAlgebra.PointDerivation k H)] in
/-- The value of a composite is the product of the values. -/
theorem ratioValue_composeRatio (f : CrossChain A B) {D₁ D₂ D₃ : RootSet B.chain.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) (u₁ : UnitRatio f D₁) (u₂ : UnitRatio f D₂) :
    ratioValue f (CrossChain.composeRatio (A := unitGlobal A) f h u₁ u₂) =
      ratioValue f u₁ * ratioValue f u₂ := by
  simp only [ratioValue, CrossChain.composeRatio, LinearMap.comp_apply]
  refine (unit_rootCast _ _).trans ((congrArg u₂ ((unit_rootCast _ _).trans
    (congrArg u₁ (unit_rootCast _ _)))).trans ?_)
  exact (congrArg u₂ (mul_one (u₁ (1 : A.algebra))).symm).trans (u₂.map_smul _ _)

omit [Algebra.FiniteType k H] [Subsingleton (HopfAlgebra.PointDerivation k H)] in
/-- A map of lines is the product of two ratios of unit roots exactly if its value is the product
of theirs. -/
theorem isRatioProduct_iff (f : CrossChain A B) (D : RootSet B.chain.operation)
    (u v : UnitRatio f D) (w : f.LineRatio line D.before D.after rfl rfl) :
    CrossChain.IsRatioProduct (A := unitGlobal A) f D u v w ↔
      value f w = ratioValue f u * ratioValue f v := by
  have hw : ∀ z : A.algebra, w z = (z * value f w : A.algebra) := fun z =>
    (congrArg w (mul_one z).symm).trans (w.map_smul _ _)
  have hu : ∀ z : A.algebra, u z = (z * ratioValue f u : A.algebra) := fun z =>
    (congrArg u (mul_one z).symm).trans (u.map_smul _ _)
  have hv : ∀ z : A.algebra, v z = (z * ratioValue f v : A.algebra) := fun z =>
    (congrArg v (mul_one z).symm).trans (v.map_smul _ _)
  refine ⟨fun h => ?_, fun h x y => ?_⟩
  · exact (congrArg w (mul_one (1 : A.algebra)).symm).trans (h (1 : A.algebra) (1 : A.algebra))
  · refine (hw _).trans (Eq.trans ?_ (congrArg₂ (· * ·) (hu x) (hv y)).symm)
    change (x * y) * value f w = (x * ratioValue f u) * (y * ratioValue f v)
    rw [h, mul_mul_mul_comm]

omit [Algebra.FiniteType k H] [Subsingleton (HopfAlgebra.PointDerivation k H)] in
/-- The image of a scaled root spans if its scalar squares to one. -/
theorem rootSpans_scaledRoot (f : CrossChain A B) (D : RootSet B.chain.operation)
    (c : B.chain.algebra) (hc : c * c = 1) :
    Submodule.span B.chain.algebra (Set.range (scaledRoot f D c)) = ⊤ := by
  refine top_unique fun z _ => ?_
  have hm : ((z * c) • scaledRoot f D c (idRoot f D)) = z := by
    change z * c * (c * f.map.hom 1) = z
    rw [map_one, mul_one, mul_assoc, hc, mul_one]
  rw [← hm]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

omit [Algebra.FiniteType k H] [Subsingleton (HopfAlgebra.PointDerivation k H)] in
/-- The product of two scaled images, read on the product of the values. -/
theorem scaled_mul (f : CrossChain A B) {c : B.chain.algebra} {d : k}
    (hc : c * c = algebraMap k B.chain.algebra d) {p q r : A.algebra} (e : r = p * q) :
    (c * f.map.hom p) * (c * f.map.hom q) = algebraMap k B.chain.algebra d * f.map.hom r := by
  rw [e, map_mul, mul_mul_mul_comm, hc]

/-- A scaled family takes a map of lines to the multiple by the scaled value. -/
theorem scaledMap_apply (f : CrossChain A B) (D : RootSet B.chain.operation) (d : k)
    (w : f.LineRatio line D.before D.after rfl rfl) :
    scaledMap f D d w =
      runMultiple B.chain D (algebraMap k B.chain.algebra d * f.map.hom (value f w)) :=
  rfl

/-- Values times a scalar square to the values times its square. -/
theorem rootSquaresTo_scaledRoot (f : CrossChain A B) (D : RootSet B.chain.operation)
    (c : B.chain.algebra) (d : k) (hc : c * c = algebraMap k B.chain.algebra d) :
    CrossChain.RootSquaresTo (A := unitGlobal A) f (scaledRoot f D c) (runSquare B.chain D)
      (scaledMap f D d) := by
  intro u v w hw
  have e := scaled_mul f hc ((isRatioProduct_iff f D u v w).1 hw)
  exact Eq.trans (runSquare_tmul B.chain D _ _)
    ((congrArg (runMultiple B.chain D) e).trans (scaledMap_apply f D d w).symm)

omit [Subsingleton (HopfAlgebra.PointDerivation k H)] in
/-- Multiplicative scalars take composites to products. -/
theorem scaledRoot_composeRatio (f : CrossChain A B) {D₁ D₂ D₃ : RootSet B.chain.operation}
    (h : RootSet.IsSplit D₁ D₂ D₃) (c₁ c₂ c₃ : B.chain.algebra) (hc : c₃ = c₁ * c₂)
    (u₁ : UnitRatio f D₁) (u₂ : UnitRatio f D₂) :
    scaledRoot f D₃ c₃ (CrossChain.composeRatio (A := unitGlobal A) f h u₁ u₂) =
      runProduct B.chain (scaledRoot f D₁ c₁ u₁ ⊗ₜ scaledRoot f D₂ c₂ u₂) := by
  change c₃ * f.map.hom (ratioValue f (CrossChain.composeRatio (A := unitGlobal A) f h u₁ u₂)) =
    (c₁ * f.map.hom (ratioValue f u₁)) * (c₂ * f.map.hom (ratioValue f u₂))
  rw [ratioValue_composeRatio, map_mul, hc, mul_mul_mul_comm]

omit [Subsingleton (HopfAlgebra.PointDerivation k H)] in
/-- Negated values on every run do not take composites to products. -/
theorem scaledRoot_neg_composeRatio_ne (f : CrossChain A B)
    {D₁ D₂ D₃ : RootSet B.chain.operation} (h : RootSet.IsSplit D₁ D₂ D₃)
    (h2 : (-1 : B.chain.algebra) ≠ 1) :
    scaledRoot f D₃ (-1)
        (CrossChain.composeRatio (A := unitGlobal A) f h (idRoot f D₁) (idRoot f D₂)) ≠
      runProduct B.chain (scaledRoot f D₁ (-1) (idRoot f D₁) ⊗ₜ
        scaledRoot f D₂ (-1) (idRoot f D₂)) := fun e => by
  change (-1 : B.chain.algebra) *
      f.map.hom (ratioValue f (CrossChain.composeRatio (A := unitGlobal A) f h (idRoot f D₁)
        (idRoot f D₂))) =
    ((-1) * f.map.hom 1) * ((-1) * f.map.hom 1) at e
  rw [ratioValue_composeRatio] at e
  change (-1 : B.chain.algebra) * f.map.hom (1 * 1) = _ at e
  simp only [mul_one, map_one, neg_mul, one_mul, neg_neg] at e
  exact h2 e

/-- The values at one of ratios, times a square root of one, are roots. -/
theorem square_scaledRoot (f : CrossChain A B) (D : RootSet B.chain.operation)
    (c : B.chain.algebra) (hc : c * c = algebraMap k B.chain.algebra 1) (u v : UnitRatio f D)
    (w : f.LineRatio line D.before D.after rfl rfl)
    (h : CrossChain.IsRatioProduct (A := unitGlobal A) f D u v w) :
    (unitColour B).square D (scaledRoot f D c u ⊗ₜ scaledRoot f D c v) = family f D w :=
  rootSquaresTo_scaledRoot f D c 1 hc u v w h

/-- Over every map of chains the values at one are roots. -/
def unitCross (f : CrossChain A B) :
    RootedCrossChain family (unitGlobal A) (unitColour B) where
  chain := f
  root D := scaledRoot f D 1
  span_root D := rootSpans_scaledRoot f D 1 (mul_one 1)
  root_square D u v w h := by
    with_reducible exact square_scaledRoot f D 1 ((mul_one 1).trans (map_one _).symm) u v w h
  root_mul h := scaledRoot_composeRatio f h 1 1 1 (mul_one 1).symm
  isDetRatio := isDetRatio_family

/-- The sign of a run: minus one for each step. -/
def runSign (B : ColourChain.{u, w} X (hopfGroup k H)) (D : RootSet B.chain.operation) :
    B.chain.algebra :=
  (-1) ^ D.carrier.ncard

omit [Algebra.FiniteType k H] [Subsingleton (HopfAlgebra.PointDerivation k H)] in
/-- Signs square to one. -/
theorem runSign_mul_self (B : ColourChain.{u, w} X (hopfGroup k H))
    (D : RootSet B.chain.operation) :
    runSign B D * runSign B D = algebraMap k B.chain.algebra 1 := by
  rw [runSign, ← mul_pow, neg_one_mul, neg_neg, one_pow, map_one]

/-- A sign for each step gives roots over every map as well. -/
def signCross (f : CrossChain A B) :
    RootedCrossChain family (unitGlobal A) (unitColour B) where
  chain := f
  root D := scaledRoot f D (runSign B D)
  span_root D := rootSpans_scaledRoot f D _ (by
    rw [runSign, ← mul_pow, neg_one_mul, neg_neg, one_pow])
  root_square D u v w h := by
    with_reducible exact square_scaledRoot f D (runSign B D) (runSign_mul_self B D) u v w h
  root_mul {D₁ D₂ D₃} h := scaledRoot_composeRatio f h _ _ _ (by
    simp only [runSign]
    rw [← h.union_eq, Set.ncard_union_eq h.disjoint, pow_add])
  isDetRatio := isDetRatio_family

/-- Roots over one map of chains need not be equal. -/
theorem signCross_ne_unitCross (f : CrossChain A B) (D : RootSet B.chain.operation)
    (hD : D.carrier.ncard = 1) (h2 : (-1 : B.chain.algebra) ≠ 1) :
    (signCross f).chain = (unitCross f).chain ∧
      (signCross f).root D (idRoot f D) ≠ (unitCross f).root D (idRoot f D) := by
  refine ⟨rfl, fun e => h2 ?_⟩
  change runSign B D * f.map.hom 1 = 1 * f.map.hom 1 at e
  rwa [runSign, hD, pow_one, map_one, mul_one, mul_one] at e

/-- Multiplication by a scalar, over the identity of the discs. -/
def signMap (B : ColourChain.{u, w} X (hopfGroup k H)) (c : B.chain.algebra) :
    ModuleCat.of B.chain.algebra B.chain.algebra →ₛₗ[(ChainPoint.Hom.id B.chain).map.hom.toRingHom]
      ModuleCat.of B.chain.algebra B.chain.algebra where
  toFun x := (c * x : B.chain.algebra)
  map_add' x y := mul_add c x y
  map_smul' r x := mul_left_comm c r x

/-- A square root of one respects the squares. -/
theorem isRootSquare_signMap (B : ColourChain.{u, w} X (hopfGroup k H)) {c : B.chain.algebra}
    (hc : c * c = algebraMap k B.chain.algebra 1) {D D' : RootSet B.chain.operation}
    (h : RootSet.IsComap (ChainPoint.Hom.id B.chain).operation D D') :
    ∀ x y : B.chain.algebra, ChainPoint.IsRunPushed (ChainPoint.Hom.id B.chain) h
      (runSquare B.chain D (x ⊗ₜ y)) (runSquare B.chain D' (signMap B c x ⊗ₜ signMap B c y)) := by
  intro x y
  have e : (c * x) * (c * y) = x * y := by
    rw [mul_mul_mul_comm, hc, map_one, one_mul]
  exact (isRunPushed_runMultiple_iff (ChainPoint.Hom.id B.chain) h).2 e

omit [Algebra.FiniteType k H] [Subsingleton (HopfAlgebra.PointDerivation k H)] in
/-- Square roots of one span. -/
theorem span_signMap (B : ColourChain.{u, w} X (hopfGroup k H)) {c : B.chain.algebra}
    (hc : c * c = algebraMap k B.chain.algebra 1) :
    Submodule.span B.chain.algebra (Set.range (signMap B c)) = ⊤ := by
  refine top_unique fun z _ => ?_
  have hm : c * (c * (z : B.chain.algebra)) = z := by
    rw [← mul_assoc, hc, map_one, one_mul]
  exact Submodule.subset_span ⟨(c * z : B.chain.algebra), hm⟩

omit [Algebra.FiniteType k H] [Subsingleton (HopfAlgebra.PointDerivation k H)] in
/-- The sign of a union of two runs is the product of their signs. -/
theorem runSign_split (B : ColourChain.{u, w} X (hopfGroup k H))
    {D₁ D₂ D₃ : RootSet B.chain.operation} (h : RootSet.IsSplit D₁ D₂ D₃) (x y : B.chain.algebra) :
    runSign B D₃ * (x * y) = (runSign B D₁ * x) * (runSign B D₂ * y) := by
  simp only [runSign]
  rw [← h.union_eq, Set.ncard_union_eq h.disjoint, pow_add, mul_mul_mul_comm]

/-- Signs on the roots, over the identity of the discs. -/
@[reducible] def signPoint (B : ColourChain.{u, w} X (hopfGroup k H)) :
    RootedChainPoint.Hom (unitPoint B.chain) (unitPoint B.chain) where
  chain := ChainPoint.Hom.id B.chain
  root {_ D'} _ := signMap B (runSign B D')
  span_root {_ D'} _ := span_signMap B (runSign_mul_self B D')
  root_square {_ D'} h := isRootSquare_signMap B (runSign_mul_self B D') h
  root_mul _ _ _ _ h' x y := runSign_split B h' x y

omit [Subsingleton (HopfAlgebra.PointDerivation k H)] in
/-- Ratios pulled back along a map of discs keep their values. -/
theorem ratioValue_pullRatio {B' : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain A B)
    (h : B ⟶ B') {D : RootSet B.chain.operation} {D' : RootSet B'.chain.operation}
    (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D')
    (u : UnitRatio (f.postcomp h) D') :
    ratioValue f (CrossChain.pullRatio (A := unitGlobal A) f h hD u) =
      ratioValue (f.postcomp h) u :=
  (unit_rootCast _ _).trans (congrArg u (unit_rootCast _ _))

/-- The signs are a morphism of discs with unit roots. -/
def signHom (B : ColourChain.{u, w} X (hopfGroup k H)) :
    RootedColourChain.Hom (unitColour B) (unitColour B) :=
  ⟨𝟙 B.operation, signPoint B, (𝟙 B : B ⟶ B).operation_eq⟩

omit [Subsingleton (HopfAlgebra.PointDerivation k H)] in
/-- A signed value at one of a ratio pulled back is the sign. -/
theorem signMap_pullRatio (f : CrossChain A B) {D : RootSet B.chain.operation}
    (h : B ⟶ B) (hD : RootSet.IsComap (ChainPoint.Hom.operation (ColourChain.Hom.chain h)) D D) :
    signMap B (runSign B D) (scaledRoot f D 1
      (CrossChain.pullRatio (A := unitGlobal A) f h hD (idRoot (f.postcomp h) D))) =
      runSign B D := by
  have e : ratioValue f (CrossChain.pullRatio (A := unitGlobal A) f h hD
      (idRoot (f.postcomp h) D)) = (1 : A.algebra) := ratioValue_pullRatio f h hD _
  change runSign B D * (1 * f.map.hom (ratioValue f (CrossChain.pullRatio (A := unitGlobal A) f h hD
      (idRoot (f.postcomp h) D)))) = runSign B D
  rw [e, map_one, mul_one, mul_one]

/-- Followed by the signs the values at one become the signed values. -/
theorem postcomp_signHom_root (f : CrossChain A B) (D : RootSet B.chain.operation)
    (hD : RootSet.IsComap
      (ChainPoint.Hom.operation (RootedColourChain.Hom.colourChain (signHom B)).chain) D D) :
    ((unitCross f).postcomp isDetRatio_family (signHom B : unitColour B ⟶ unitColour B)).root D
        (idRoot (f.postcomp (RootedColourChain.Hom.colourChain (signHom B))) D) = runSign B D :=
  (RootedCrossChain.postcomp_root isDetRatio_family (unitCross f)
    (signHom B : unitColour B ⟶ unitColour B) hD _).trans
      (signMap_pullRatio f (RootedColourChain.Hom.colourChain (signHom B)) hD)

/-- The signs are not the identity, though the maps of discs under them are identities. -/
theorem signHom_ne_id (B : ColourChain.{u, w} X (hopfGroup k H)) (D : RootSet B.chain.operation)
    (hD : D.carrier.ncard = 1) (h2 : (-1 : B.chain.algebra) ≠ 1) :
    RootedColourChain.Hom.colourChain (signHom B) = 𝟙 B ∧
      signHom B ≠ (𝟙 (unitColour B) : unitColour B ⟶ unitColour B) := by
  refine ⟨rfl, fun e => h2 ?_⟩
  have key : ∀ g : unitColour B ⟶ unitColour B, g = 𝟙 _ → ∀ (h : RootSet.IsComap
      (ChainPoint.Hom.operation (RootedColourChain.Hom.colourChain g).chain) D D)
      (x : B.chain.algebra), RootedChainPoint.Hom.root (RootedColourChain.Hom.point g) h x = x := by
    rintro g rfl h x
    exact (unitPoint B.chain).rootCast_rfl rfl x
  have e' : runSign B D * 1 = 1 := key _ e (RootSet.isComap_id_iff.2 rfl) (1 : B.chain.algebra)
  rwa [runSign, hD, pow_one, mul_one] at e'

/-- An identity before keeps the values. -/
theorem precomp_id_root (f : CrossChain A B) (D : RootSet B.chain.operation) :
    (unitCross f).precompRoot (𝟙 (unitGlobal A)) D (idRoot (f.precomp (𝟙 A)) D) =
      (1 : B.chain.algebra) := by
  refine (RootedCrossChain.precomp_root (𝟙 (unitGlobal A)) (unitCross f) isDetRatio_family D
    _).trans ?_
  have e : ratioValue f (CrossChain.transferRatio (A := unitGlobal A) f (𝟙 (unitGlobal A)) D
      (idRoot (f.precomp (𝟙 A)) D)) = (1 : A.algebra) := by
    have h := CrossChain.transferRatio_apply (A := unitGlobal A) f (𝟙 (unitGlobal A)) D
      (idRoot (f.precomp (𝟙 A)) D) (1 : A.algebra)
    have hb := (RootedGlobalChain.rootMap_id (A := unitGlobal A)
      (CrossChain.cutBefore_precomp (A := unitGlobal A) f (𝟙 (unitGlobal A)) D)
      (1 : A.algebra)).trans
        (unit_rootCast _ _)
    have ha := (RootedGlobalChain.rootMap_id (A := unitGlobal A)
      (CrossChain.cutAfter_precomp (A := unitGlobal A) f (𝟙 (unitGlobal A)) D)
      (1 : A.algebra)).trans
        (unit_rootCast _ _)
    exact ((congrArg _ hb.symm).trans h).trans ha
  exact (congrArg (fun z => (1 : B.chain.algebra) * f.map.hom z) e).trans
    ((one_mul _).trans (map_one f.map.hom))

/-- An identity after keeps the values. -/
theorem postcomp_id_root (f : CrossChain A B) (D : RootSet B.chain.operation)
    (hD : RootSet.IsComap (ChainPoint.Hom.operation
      (RootedColourChain.Hom.colourChain
        (𝟙 (unitColour B) : unitColour B ⟶ unitColour B)).chain) D D) :
    ((unitCross f).postcomp isDetRatio_family (𝟙 (unitColour B))).root D
      (idRoot (f.postcomp (𝟙 B)) D) = (1 : B.chain.algebra) := by
  refine (RootedCrossChain.postcomp_root isDetRatio_family (unitCross f) (𝟙 (unitColour B)) hD
    _).trans ?_
  refine ((unitPoint B.chain).rootCast_rfl rfl _).trans ?_
  have e : ratioValue f (CrossChain.pullRatio (A := unitGlobal A) f (𝟙 B) hD
      (idRoot (f.postcomp (𝟙 B)) D)) = (1 : A.algebra) := ratioValue_pullRatio f (𝟙 B) hD _
  exact (congrArg (fun z => (1 : B.chain.algebra) * f.map.hom z) e).trans
    ((one_mul _).trans (map_one f.map.hom))

/-- The square of the discs with unit roots is the multiple by the product. -/
theorem square_tmul (B : ColourChain.{u, w} X (hopfGroup k H)) (D : RootSet B.chain.operation)
    (x y : B.chain.algebra) :
    (unitColour B).square D (x ⊗ₜ y) = runMultiple B.chain D (x * y) :=
  runSquare_tmul B.chain D x y

/-- The discs with unit roots that square to the product times `d` for each step. -/
abbrev scaledColour (B : ColourChain.{u, w} X (hopfGroup k H)) (d : kˣ) :
    RootedColourChain.{u, w} k H X :=
  ⟨B.operation, scaledPoint B.chain d, B.operation_eq⟩

/-- There squares are multiples by these scalars times the product. -/
theorem square_scaledColour (B : ColourChain.{u, w} X (hopfGroup k H)) (d : kˣ)
    (D : RootSet B.chain.operation) (x y : B.chain.algebra) :
    (scaledColour B d).square D (x ⊗ₜ y) =
      runMultiple B.chain D ((stepUnit B.chain d D : B.chain.algebra) * (x * y)) :=
  rfl

/-- The identity of the line goes to the multiple by one. -/
theorem family_id (f : CrossChain A B) (D : RootSet B.chain.operation) :
    family f D (LinearMap.id : A.algebra →ₗ[A.algebra] A.algebra) = runMultiple B.chain D 1 :=
  (scaledMap_apply f D 1 _).trans (congrArg (runMultiple B.chain D)
    ((congrArg₂ (· * ·) (map_one _) (map_one f.map.hom)).trans (mul_one _)))

/-- The image of the identity is a square root of the inverse of these scalars. -/
theorem root_idRoot_mul_self {d : kˣ}
    (c : RootedCrossChain family (unitGlobal A) (scaledColour B d))
    (D : RootSet B.chain.operation) :
    (stepUnit B.chain d D : B.chain.algebra) * ((show B.chain.algebra from
      c.root D (idRoot c.chain D)) * (show B.chain.algebra from c.root D (idRoot c.chain D))) =
        1 := by
  let f : CrossChain A B := c.chain
  let r : B.chain.algebra := c.root D (idRoot f D)
  have hp := (isRatioProduct_iff f D (idRoot f D) (idRoot f D)
    (LinearMap.id : A.algebra →ₗ[A.algebra] A.algebra)).2 (mul_one (1 : A.algebra)).symm
  have h : (scaledColour B d).square D (r ⊗ₜ r) =
      family f D (LinearMap.id : A.algebra →ₗ[A.algebra] A.algebra) := by
    with_reducible exact c.root_square D _ _ _ hp
  exact (runMultiple B.chain D).injective
    ((square_scaledColour B d D r r).symm.trans (h.trans (family_id f D)))

/-- The value of the root of a composite is the product of those of the parts. -/
theorem root_idRoot_split
    (c : RootedCrossChain family (unitGlobal A) (unitColour B))
    {D₁ D₂ D₃ : RootSet B.chain.operation} (h : RootSet.IsSplit D₁ D₂ D₃) :
    (show B.chain.algebra from
      c.root D₃ (CrossChain.composeRatio (A := unitGlobal A) c.chain h (idRoot c.chain D₁)
        (idRoot c.chain D₂))) =
      (show B.chain.algebra from c.root D₁ (idRoot c.chain D₁)) *
        (show B.chain.algebra from c.root D₂ (idRoot c.chain D₂)) :=
  (c.root_mul h (idRoot c.chain D₁) (idRoot c.chain D₂)).trans (runProduct_tmul B.chain _ _)

/-- Law: only the determinant line has such maps, and for a group with no Lie algebra, as a finite one
in characteristic zero, it is trivial. -/
theorem nonempty_iso_trivial {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, w} L}
    {A : RootedGlobalChain.{u, w} L} {B : RootedColourChain.{u, w} k H X}
    (c : RootedCrossChain χ A B) : Nonempty (StackLine.Iso L (StackLine.trivial _)) :=
  DetLineTests.nonempty_iso_of_isDetLine c.isDetRatio.isDetLine isDetLine_trivial_of_subsingleton

end Group

/-! ## Signs -/

section Signs

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, w} L}
  {A : RootedGlobalChain.{u, w} L} {B C D : RootedColourChain.{u, w} k H X}

/-- Two ratios of roots have exactly one product, so the law of squares binds every pair. -/
theorem existsUnique_isRatioProduct (f : CrossChain A.chain B.colourChain)
    (D : RootSet B.colourChain.chain.operation) (u v : f.RootRatio D) :
    ∃! w, f.IsRatioProduct D u v w :=
  have ⟨w, h⟩ := MainEquivalence.exists_isRatioProduct f u v
  ⟨w, h, fun _ h' => h'.unique h⟩

/-- If the identity of the discs pulls each relative determinant back to itself alone, a morphism
over it multiplies the root of every run by a sign, and the sign of a run in two parts is the
product of theirs. -/
theorem exists_signs_of_over_id (hB : ∀ D h (ω ω' : B.point.chain.RunDet D),
      ChainPoint.IsRunPushed (ChainPoint.Hom.id B.point.chain) h ω ω' → ω = ω')
    (f : B.Hom B) (hf : f.colourChain = 𝟙 B.colourChain) :
    ∃ ε : RootSet B.point.chain.operation → B.point.chain.algebra, (∀ D, ε D * ε D = 1) ∧
      (∀ {D₁ D₂ D₃}, RootSet.IsSplit D₁ D₂ D₃ → ε D₃ = ε D₁ * ε D₂) ∧
        ∀ D h (x : B.point.root D), f.point.root (D := D) (D' := D) h x = ε D • x := by
  obtain ⟨⟨ε, hε⟩, h⟩ := LanglandsTheory.RootedMorphisms.exists_signs hB
    (congrArg ColourChain.Hom.chain hf)
  have key : ∀ {g g' : B.point ⟶ B.point}, g = g' → ∀ {D : RootSet B.point.chain.operation}
      (e : RootSet.IsComap g.chain.operation D D) (e' : RootSet.IsComap g'.chain.operation D D)
      (x : B.point.root D), g'.root e' x = g.root e x := fun e => by subst e; intros; rfl
  exact ⟨ε, hε.1, hε.2, fun D e x => key h (RootSet.isComap_id_iff.2 rfl) e x⟩

/-- The identity of the discs pulls each relative determinant back to itself alone. -/
def IsRigid (B : RootedColourChain.{u, w} k H X) : Prop :=
  ∀ D h (ω ω' : B.point.chain.RunDet D),
    ChainPoint.IsRunPushed (ChainPoint.Hom.id B.point.chain) h ω ω' → ω = ω'

/-- Then a morphism over it multiplies the root of each run by a sign. -/
theorem exists_sign_of_isRigid (hB : IsRigid B) (f : B.Hom B)
    (hf : f.colourChain = 𝟙 B.colourChain) (D : RootSet B.point.chain.operation) :
    ∃ ε : B.point.chain.algebra, ε * ε = 1 ∧
      ∀ h (x : B.point.root D), f.point.root (D := D) (D' := D) h x = ε • x :=
  have ⟨ε, h₁, _, h₂⟩ := exists_signs_of_over_id hB f hf
  ⟨ε D, h₁ D, h₂ D⟩

/-- So it undoes itself. -/
theorem comp_self_of_over_id (hB : ∀ D h (ω ω' : B.point.chain.RunDet D),
      ChainPoint.IsRunPushed (ChainPoint.Hom.id B.point.chain) h ω ω' → ω = ω') {f : B ⟶ B}
    (hf : RootedColourChain.Hom.colourChain f = 𝟙 B.colourChain) : f ≫ f = 𝟙 B := by
  obtain ⟨⟨ε, hε⟩, h⟩ := LanglandsTheory.RootedMorphisms.exists_signs hB
    (congrArg ColourChain.Hom.chain hf)
  have h1 : ∀ {η} (hη : LanglandsTheory.RootedMorphisms.IsSigns B.point η), η = 1 →
      LanglandsTheory.RootedMorphisms.signHom hη = 𝟙 B.point := fun hη e => by
    subst e
    exact LanglandsTheory.RootedMorphisms.signHom_one hη
  refine RootedColourChain.Hom.ext' ?_ ?_
  · exact (congrArg₂ (· ≫ ·) (congrArg ColourChain.Hom.operation hf)
      (congrArg ColourChain.Hom.operation hf)).trans (Category.comp_id _)
  · refine (congrArg₂ (· ≫ ·) h.symm h.symm).trans ?_
    exact (LanglandsTheory.RootedMorphisms.signHom_comp hε hε (hε.mul hε)).trans
      (h1 _ (funext hε.1))

/-- The signs of the steps of discs with unit roots undo themselves. -/
theorem signHom_comp_self [Subsingleton (HopfAlgebra.PointDerivation k H)]
    (B : ColourChain.{u, w} X (hopfGroup k H)) :
    (signHom B ≫ signHom B : unitColour B ⟶ unitColour B) = 𝟙 (unitColour B) :=
  comp_self_of_over_id (LanglandsTheory.RootedMorphisms.isRigid _) rfl

/-- Following by one morphism and then by another is following by their composite. -/
theorem postcomp_comp (hχ : IsDetRatio χ) (f : RootedCrossChain χ A B) (h : B ⟶ C) (h' : C ⟶ D) :
    f.postcomp hχ (h ≫ h') = (f.postcomp hχ h).postcomp hχ h' :=
  f.postcomp_comp hχ h h'

/-- So following twice by the signs of the steps gives back the values at one. -/
theorem postcomp_signHom_signHom [Subsingleton (HopfAlgebra.PointDerivation k H)]
    {A : GlobalChain.{u, w} X (hopfGroup k H)} {B : ColourChain.{u, w} X (hopfGroup k H)}
    (f : CrossChain A B) :
    ((unitCross f).postcomp isDetRatio_family (signHom B : unitColour B ⟶ unitColour B)).postcomp
      isDetRatio_family (signHom B : unitColour B ⟶ unitColour B) = unitCross f := by
  rw [← postcomp_comp, signHom_comp_self, RootedCrossChain.postcomp_id]

/-- Whatever the group and the line, some morphism over the identity of the chain on the curve
negates the roots of a run. -/
theorem exists_precompRoot_eq_neg (f : RootedCrossChain χ A B)
    (D : RootSet B.colourChain.chain.operation) :
    ∃ g : A ⟶ A, g.chain = (𝟙 A : A ⟶ A).chain ∧
      ∀ u u', HEq u u' → f.precompRoot g D u = -f.precompRoot (𝟙 A) D u' := by
  obtain ⟨⟨g, r, hr⟩, rfl, h⟩ :=
    LanglandsTheory.RootedCross.exists_precompRoot_eq_neg_root f D
  refine ⟨⟨_, r, hr⟩, rfl, ?_⟩
  intro u u' e
  obtain rfl : u = u' := eq_of_heq e
  refine h u (f.chain.transferRatio (𝟙 A) D u) fun eb ea x => ?_
  have hb := f.chain.cutBefore_precomp (𝟙 A) D
  have ha := f.chain.cutAfter_precomp (𝟙 A) D
  refine (congrArg _ (RootedGlobalChain.rootMap_id hb x).symm).trans
    ((f.chain.transferRatio_apply (𝟙 A) D u x).trans (RootedGlobalChain.rootMap_id ha _))

/-- If another identification differs from `χ` by the squares of scalars that multiply along
composites, the roots times these scalars are roots for it. -/
def rescale {χ' : RatioFamily.{u, w} L} (hχ' : IsDetRatio χ') (f : RootedCrossChain χ A B)
    {s : RootSet B.colourChain.chain.operation → (B.colourChain.chain.algebra)ˣ}
    (hs : ∀ D a, χ' f.chain D a = (s D * s D) • χ f.chain D a)
    (hm : ∀ {D₁ D₂ D₃}, RootSet.IsSplit D₁ D₂ D₃ → s D₃ = s D₁ * s D₂) :
    RootedCrossChain χ' A B where
  chain := f.chain
  root D := s D • f.root D
  span_root D := top_unique <| (f.span_root D).ge.trans <| Submodule.span_le.2 <| by
    rintro _ ⟨x, rfl⟩
    rw [SetLike.mem_coe, ← inv_smul_smul (s D) (f.root D x)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)
  root_square D u v a h := by
    refine Eq.trans ?_ (hs D a).symm
    rw [← f.root_square D u v a h]
    exact (congrArg (B.square D) (TensorProduct.smul_tmul_smul _ _ _ _)).trans
      (map_smul (B.square D) _ _)
  root_mul h u₁ u₂ := by
    refine (congrArg₂ (· • ·) (hm h) (f.root_mul h u₁ u₂)).trans ?_
    exact ((congrArg (B.point.mul h) (TensorProduct.smul_tmul_smul _ _ _ _)).trans
      (map_smul (B.point.mul h) _ _)).symm

end Signs

/-! ## Over a circle -/

section Circle

variable {H : Type} [CommRing H] [HopfAlgebra ℝ H] [Algebra.FiniteType ℝ H]
  [Subsingleton (HopfAlgebra.PointDerivation ℝ H)] [Flat (hopfGroup ℝ H).hom]
  [LocallyOfFinitePresentation (hopfGroup ℝ H).hom] {X : Over (Spec (CommRingCat.of ℝ))}
  [IsProper X.hom] (x : testScheme (CommAlgCat.of ℝ ℝ) ⟶ X)

include x

/-- Over the functions on a circle the discs of one step have free roots and roots that are not
free, those of the Möbius line. -/
theorem exists_roots_not_free :
    ∃ B C : RootedColourChain.{0, w} ℝ H X, B.colourChain = C.colourChain ∧
      (∀ D, Module.Free B.point.chain.algebra (B.rootModule D)) ∧
        ∃ D, ¬ Module.Free C.point.chain.algebra (C.rootModule D) :=
  ⟨MobiusRoots.unitRoots H x, MobiusRoots.mobiusRoots H x, rfl,
    fun _ => inferInstanceAs (Module.Free MobiusLine.periodic MobiusLine.periodic),
    run, MobiusLine.not_free⟩

/-- The Möbius line maps to free roots along the double cover, which is no isomorphism, and free
roots do not map to it. -/
theorem exists_hom_one_way :
    ∃ (B C : RootedColourChain.{0, w} ℝ H X) (f : B.Hom C),
      ¬ Function.Surjective (RootedChainPoint.Hom.chain f.point).map.hom ∧ IsEmpty (C.Hom B) :=
  ⟨MobiusRoots.mobiusRoots H x, MobiusRoots.unitRoots H x, MobiusRoots.doubleCover H x,
    MobiusLine.not_surjective_doubling, MobiusRoots.isEmpty_hom x⟩

/-- So an arrow between discs with roots need not be onto on algebras, nor have one back. -/
theorem exists_arrow_one_way :
    ∃ (B C : RootedColourChain.{0, w} ℝ H X) (f : B ⟶ C),
      ¬ Function.Surjective (RootedChainPoint.Hom.chain (RootedColourChain.Hom.point f)).map.hom ∧
        IsEmpty (C ⟶ B) :=
  exists_hom_one_way x

/-- After this map half a turn of the double cover is a sign: `s` is half a turn, `t` the sign. -/
theorem exists_half_turn :
    ∃ (B C : RootedColourChain.{0, w} ℝ H X) (f : B ⟶ C) (s t : C ⟶ C),
      RootedColourChain.Hom.colourChain t = 𝟙 C.colourChain ∧ t ≫ t = 𝟙 C ∧ f ≫ s = f ≫ t ∧
        f ≫ t ≠ f :=
  ⟨_, _, MobiusRoots.doubleCover H x, MobiusRoots.turn H x, MobiusRoots.sign H x, rfl,
    comp_self_of_over_id (LanglandsTheory.RootedMorphisms.isRigid _) rfl,
    MobiusRoots.doubleCover_turn x, MobiusRoots.doubleCover_sign_ne x⟩

end Circle

/-! ## Reductive groups -/

section Reductive

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, w} L}

include hH in
/-- For a connected reductive group on a curve every chain of discs over a field has roots. -/
theorem exists_roots_of_isField (B : ColourChain.{u, w} X (hopfGroup k H))
    (hB : IsField B.chain.algebra) : ∃ C : RootedColourChain.{u, w} k H X, C.colourChain = B := by
  obtain ⟨P, hP⟩ := LanglandsTheory.UnitAssociative.exists_rootedChainPoint_of_field hH B.chain hB
    fun {_ _ _} h h' {_ _ _} e => LanglandsTheory.RunMul.isRunComposite_swap B.chain hH h h' e
  obtain ⟨τ, c, e⟩ := B
  dsimp only at hP
  subst hP
  exact ⟨⟨τ, P, e⟩, rfl⟩

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  [IsSmoothProjectiveCurve X.hom] in
/-- Over a field every chain on the curve has roots at its cuts. -/
theorem exists_rootedGlobalChain [IsProper X.hom] (L : StackLine (bunStack X (hopfGroup k H)))
    (A : GlobalChain.{u, w} X (hopfGroup k H)) (hA : IsField A.algebra) :
    ∃ B : RootedGlobalChain.{u, w} L, B.chain = A := by
  let := hA.toField
  have h (M : ModuleCat.{u} A.algebra) (hM : Module.Invertible A.algebra M) :
      ∃ q : A.algebra →ₗ[A.algebra] A.algebra →ₗ[A.algebra] M,
        Function.Surjective (TensorProduct.lift q) := by
    obtain ⟨e⟩ := Module.Invertible.free_iff_linearEquiv.1
      (inferInstance : Module.Free A.algebra M)
    exact ⟨(LinearMap.mul A.algebra A.algebra).compr₂ e.symm.toLinearMap, fun y =>
      ⟨1 ⊗ₜ e y, by simp⟩⟩
  choose q hq using fun c : GlobalCut A.operation =>
    h (L.module (A.cutBundle c.1 c.2)) (L.invertible (A.cutBundle c.1 c.2))
  exact ⟨⟨A, fun _ => ModuleCat.of A.algebra A.algebra,
    fun _ => inferInstanceAs (Module.Invertible A.algebra A.algebra), q, hq⟩, rfl⟩

include hH in
/-- For a connected reductive group on a curve and the ratios of its determinant line every map
from a chain over a field on the curve to discs has roots. -/
theorem exists_roots_over (hχ : IsDetRatio χ) {A : GlobalChain.{u, w} X (hopfGroup k H)}
    (hA : IsField A.algebra) {B : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain A B) :
    ∃ (A' : RootedGlobalChain.{u, w} L) (B' : RootedColourChain.{u, w} k H X)
      (x : RootedCrossChain χ A' B'), A'.chain = A ∧ B'.colourChain = B ∧ HEq x.chain f := by
  obtain ⟨A, rfl⟩ := exists_rootedGlobalChain L A hA
  obtain ⟨N, hN, sq, μ, i, hb, hμ, hass, hswap, hi, hsq⟩ := LanglandsTheory.exists_runRoots hχ
    (LanglandsSpectral.invertible_runDet_chainPoint hH B.chain)
    (LanglandsTheory.RunMul.exists_runCompositeMap hH B.chain) f
  exact ⟨A, ⟨B.operation, ⟨B.chain, N, hN, sq, hb, μ, fun h => (hμ h).1, fun h => (hμ h).2.1, hass,
    hswap⟩, B.operation_eq⟩, ⟨f, i, hi, hsq, fun h => (hμ h).2.2, hχ⟩, rfl, rfl, .rfl⟩

include hH in
/-- For a connected reductive group on a curve the morphisms over the identity of the discs are
signs. -/
theorem exists_signs_of_isReductive {B : RootedColourChain.{u, w} k H X} (f : B.Hom B)
    (hf : f.colourChain = 𝟙 B.colourChain) :
    ∃ ε : RootSet B.point.chain.operation → B.point.chain.algebra, (∀ D, ε D * ε D = 1) ∧
      (∀ {D₁ D₂ D₃}, RootSet.IsSplit D₁ D₂ D₃ → ε D₃ = ε D₁ * ε D₂) ∧
        ∀ D h (x : B.point.root D), f.point.root (D := D) (D' := D) h x = ε D • x :=
  exists_signs_of_over_id (LanglandsTheory.RootedMorphisms.isRigid_of_isReductive hH _) f hf

include hH in
/-- Over a map of discs exactly one morphism of roots leads from one map from the curve to
another. -/
theorem existsUnique_postcomp_eq (hχ : IsDetRatio χ) {A : RootedGlobalChain.{u, w} L}
    {B C : RootedColourChain.{u, w} k H X} (x : RootedCrossChain χ A B) (y : RootedCrossChain χ A C)
    (m : B.colourChain ⟶ C.colourChain) (hm : x.chain.postcomp m = y.chain) :
    ∃! h : B ⟶ C, RootedColourChain.Hom.colourChain h = m ∧ x.postcomp hχ h = y := by
  obtain ⟨h, hc, hy⟩ := LanglandsTheory.exists_rootedHom_over x m
    (fun f _ _ h => LanglandsTheory.exists_runPushMap hH f h) hχ y hm
  exact ⟨h, ⟨hc, hy⟩, fun h' e =>
    LanglandsTheory.rootedHom_ext_of_postcomp x hχ (e.1.trans hc.symm) (e.2.trans hy.symm)⟩

include hH in
/-- So for a single step over an algebraically closed field the choice of the identification does
not matter. -/
theorem exists_chain_eq_of_isDetRatio {χ' : RatioFamily.{u, w} L} (hχ' : IsDetRatio χ')
    {A : RootedGlobalChain.{u, w} L} {B : RootedColourChain.{u, w} k H X}
    (f : RootedCrossChain χ A B) (hB : ∀ u : (B.colourChain.chain.algebra)ˣ, IsSquare u)
    (h1 : ∀ {D₁ D₂ D₃ : RootSet B.colourChain.chain.operation}, ¬ RootSet.IsSplit D₁ D₂ D₃) :
    ∃ f' : RootedCrossChain χ' A B, f'.chain = f.chain := by
  choose u hu _ using SatakeTheory.CoarseFunctor.existsUnique_ratio_eq_smul hH f.isDetRatio hχ'
    f.chain
  choose s hs using fun D => hB (u D)
  exact ⟨rescale hχ' f (fun D a => (hu D a).trans (congrArg (· • _) (hs D))) fun h => (h1 h).elim,
    rfl⟩

include hH in
/-- The determinant line of a connected reductive group on a curve with a point: a Hecke step there
has roots on the curve and on the disc, and a map between them. -/
theorem exists_step (p : testScheme (CommAlgCat.of k k) ⟶ X) :
    ∃ (L : StackLine (bunStack X (hopfGroup k H))) (χ : RatioFamily.{u, w} L)
      (A : RootedGlobalChain.{u, w} L) (B : RootedColourChain.{u, w} k H X),
      IsDetLine L ∧ IsDetRatio χ ∧ Nonempty (RootSet B.colourChain.chain.operation) ∧
        Nonempty (RootedCrossChain χ A B) := by
  have := LanglandsTheory.DiscSections.flat_hopfGroup k H
  have := LanglandsTheory.DiscSections.locallyOfFinitePresentation_hopfGroup k H
  obtain ⟨L, hL⟩ := LanglandsTheory.exists_detLine H X
  obtain ⟨χ, hχ⟩ := LanglandsTheory.exists_isDetRatio.{u, w} hH hL
  obtain ⟨t, r, h₁, h₂, -⟩ := GlobalCutFixtures.exists_constant (ρ := GlobalCutFixtures.oneStep.{w})
    (fun _ => p) (SchemeTorsor.trivial (hopfGroup k H) _)
  let A : GlobalChain.{u, w} X (hopfGroup k H) := ⟨_, _, fun _ => p, t, r, h₁, h₂⟩
  obtain ⟨A', B, x, -, hB, -⟩ := exists_roots_over hH hχ (A := A) (Field.toIsField k)
    (LanglandsSpectral.CrossChain.toRestrict A part (𝟙 _))
  exact ⟨L, χ, A', B, hL, hχ, hB ▸ ⟨run⟩, ⟨x⟩⟩

end Reductive

/-- On every smooth projective complex curve, at every point, some step for `SL₂` has a relative
determinant that is not zero, with a root.  The matrices `diag(c, c⁻¹)` act on the root by `c⁴` and
by `-c⁴`, and composites multiply these scalars. -/
theorem exists_specialLinear_step {X : Over (Spec (CommRingCat.of ℂ))}
    [IsSmoothProjectiveCurve X.hom] (x : testScheme (CommAlgCat.of ℂ ℂ) ⟶ X) :
    ∃ (B : RootedColourChain.{0, w} ℂ (HopfAlgebra.SpecialLinearFunctions ℂ 2) X)
      (D : RootSet B.point.chain.operation) (f : ℤˣ → ℂˣ → (B ⟶ B)),
      Nontrivial (B.point.chain.RunDet D) ∧ (∀ c, f 1 c ≠ f (-1) c) ∧
      (∀ ε c h (v : B.point.root D),
        RootedChainPoint.Hom.root (D := D) (D' := D) (RootedColourChain.Hom.point (f ε c)) h v =
          algebraMap ℂ B.point.chain.algebra ((ε : ℤ) * c ^ 4) • v) ∧
      ∀ ε ε' c c', f ε c ≫ f ε' c' = f (ε * ε') (c * c') := by
  obtain ⟨B, D, t, f, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    FurtherNotions.CrossChains.exists_rootedColourStep.{w} x
  refine ⟨B, D, f, h₁, h₄, fun ε c h v => ?_, h₆⟩
  convert h₅ ε c h v

/-- These matrices multiply the relative determinant of such a step by `c⁸`, and over each of them
there are exactly two automorphisms of the root. -/
theorem exists_specialLinear_pairs {X : Over (Spec (CommRingCat.of ℂ))}
    [IsSmoothProjectiveCurve X.hom] (x : testScheme (CommAlgCat.of ℂ ℂ) ⟶ X) :
    ∃ (B : RootedColourChain.{0, w} ℂ (HopfAlgebra.SpecialLinearFunctions ℂ 2) X)
      (D : RootSet B.colourChain.chain.operation) (t : ℂˣ → (B.colourChain ⟶ B.colourChain)),
      Nontrivial (B.colourChain.chain.RunDet D) ∧
      (∀ c h (ω ζ : B.colourChain.chain.RunDet D),
        ChainPoint.IsRunPushed (ColourChain.Hom.chain (t c)) h ω ζ ↔
          ζ = algebraMap ℂ B.colourChain.chain.algebra (c ^ 8) • ω) ∧
      ∀ c, {g : B ⟶ B | RootedColourChain.Hom.colourChain g = t c}.ncard = 2 := by
  obtain ⟨B, D, t, f, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
    FurtherNotions.CrossChains.exists_rootedColourStep.{w} x
  refine ⟨B, D, t, h₁, fun c h ω ζ => ?_, fun c => ?_⟩
  · convert h₂ c h ω ζ
  · exact (congrArg Set.ncard (Set.ext (h₃ c))).trans (Set.ncard_pair (h₄ c))

/-! ## At the rational point -/

/-- Half is no square. -/
theorem two_mul_mul_self_ne_one (q : ℚ) : 2 * (q * q) ≠ 1 := fun e =>
  Nat.prime_two.prime.not_isSquare
    (Rat.isSquare_natCast_iff.1 ⟨2 * q, by push_cast; linear_combination -2 * e⟩)

section Point

variable (H : Type) [CommRing H] [HopfAlgebra ℚ H] [Algebra.FiniteType ℚ H]
  [Flat (hopfGroup ℚ H).hom] [LocallyOfFinitePresentation (hopfGroup ℚ H).hom]
  [Subsingleton (HopfAlgebra.PointDerivation ℚ H)]

/-- One Hecke step at the rational point has roots, and two of them. -/
theorem exists_two_roots :
    ∃ c c' : RootedCrossChain family (unitGlobal (global.{w} (hopfGroup ℚ H)))
      (unitColour (discs (hopfGroup ℚ H))), c ≠ c' := by
  refine ⟨signCross (crossing _), unitCross (crossing _), fun e => ?_⟩
  have h : ∀ c c' : RootedCrossChain family (unitGlobal (global.{w} (hopfGroup ℚ H)))
      (unitColour (discs (hopfGroup ℚ H))), c = c' → ∀ (hc : c.chain = crossing _)
      (hc' : c'.chain = crossing _), c.root run (idRoot c.chain run) =
        c'.root run (idRoot c'.chain run) := by
    rintro c c' rfl _ _
    rfl
  exact (signCross_ne_unitCross (crossing (hopfGroup ℚ H)) run
    (show (Set.univ : Set (Fin 1)).ncard = 1 from (Set.ncard_univ _).trans (Nat.card_fin 1))
    (show (-1 : ℚ) ≠ 1 by norm_num)).2 (h _ _ e rfl rfl)

/-- The identity of the discs of one step lifts to two morphisms of discs with unit roots. -/
theorem exists_two_morphisms :
    ∃ g g' : RootedColourChain.Hom (unitColour (discs.{w} (hopfGroup ℚ H)))
        (unitColour (discs (hopfGroup ℚ H))),
      g.colourChain = g'.colourChain ∧ g ≠ g' :=
  ⟨signHom _, (𝟙 (unitColour (discs (hopfGroup ℚ H))) :
    unitColour (discs (hopfGroup ℚ H)) ⟶ unitColour (discs (hopfGroup ℚ H))),
    (signHom_ne_id (discs (hopfGroup ℚ H)) run
      (show (Set.univ : Set (Fin 1)).ncard = 1 from (Set.ncard_univ _).trans (Nat.card_fin 1))
      (show (-1 : ℚ) ≠ 1 by norm_num))⟩

/-- So at the rational point discs with unit roots that square to twice the product have no roots
over any map. -/
theorem isEmpty_twice :
    IsEmpty (RootedCrossChain family (unitGlobal (global.{w} (hopfGroup ℚ H)))
      (scaledColour (discs (hopfGroup ℚ H)) (Units.mk0 2 two_ne_zero))) := by
  refine ⟨fun c => ?_⟩
  have hu : ((Units.mk0 (2 : ℚ) two_ne_zero ^ (run.{w}).carrier.ncard : ℚˣ) : ℚ) = 2 := by
    rw [show (run.{w}).carrier.ncard = 1 from (Set.ncard_univ _).trans (Nat.card_fin 1), pow_one]
    rfl
  let q : ℚ := c.root run (idRoot c.chain run)
  exact two_mul_mul_self_ne_one q
    ((congrArg (· * (q * q)) hu.symm).trans (root_idRoot_mul_self c run))

omit [Subsingleton (HopfAlgebra.PointDerivation ℚ H)] in
/-- There are two steps in succession at the rational point, and along them negated values do not
take composites to products. -/
theorem exists_pair_neg_ne :
    ∃ (D₁ D₂ D₃ : RootSet (pairDiscs.{w} (hopfGroup ℚ H)).chain.operation)
      (h : RootSet.IsSplit D₁ D₂ D₃),
      scaledRoot (pairCrossing (hopfGroup ℚ H)) D₃ (-1)
          (CrossChain.composeRatio (A := unitGlobal (pairGlobal.{w} (hopfGroup ℚ H)))
            (pairCrossing (hopfGroup ℚ H)) h (idRoot _ D₁) (idRoot _ D₂)) ≠
        runProduct (pairDiscs.{w} (hopfGroup ℚ H)).chain
          (scaledRoot (pairCrossing (hopfGroup ℚ H)) D₁ (-1) (idRoot _ D₁) ⊗ₜ
            scaledRoot (pairCrossing (hopfGroup ℚ H)) D₂ (-1) (idRoot _ D₂)) :=
  ⟨firstRun, secondRun, bothRuns, isSplit_runs,
    scaledRoot_neg_composeRatio_ne _ _ (show (-1 : ℚ) ≠ 1 by norm_num)⟩

/-- So no roots over these two steps take the identity to minus one on every run. -/
theorem exists_root_idRoot_ne_neg
    (c : RootedCrossChain family (unitGlobal (pairGlobal.{w} (hopfGroup ℚ H)))
      (unitColour (pairDiscs (hopfGroup ℚ H)))) :
    ∃ D, c.root D (idRoot c.chain D) ≠ (-1 : ℚ) := by
  by_contra! h
  have e := root_idRoot_split c isSplit_runs
  have hi : CrossChain.composeRatio (A := unitGlobal (pairGlobal.{w} (hopfGroup ℚ H))) c.chain
      isSplit_runs (idRoot c.chain firstRun) (idRoot c.chain secondRun) =
        idRoot c.chain bothRuns :=
    LinearMap.ext_ring ((ratioValue_composeRatio c.chain isSplit_runs _ _).trans (mul_one _))
  rw [hi] at e
  have e' : (-1 : ℚ) = -1 * -1 :=
    (h bothRuns).symm.trans (e.trans (congrArg₂ (· * ·) (h firstRun) (h secondRun)))
  norm_num at e'

/-- Negating the root at the cut before the step, a morphism other than the identity, changes the
value at one to minus one. -/
theorem exists_precompRoot_eq_neg_one :
    ∃ g : unitGlobal (global.{w} (hopfGroup ℚ H)) ⟶ unitGlobal (global (hopfGroup ℚ H)),
      (unitCross (crossing.{w} (hopfGroup ℚ H))).precompRoot g run
        (idRoot ((crossing (hopfGroup ℚ H)).precomp g.chain) run) = (-1 : ℚ) := by
  refine (LanglandsTheory.RootedCross.exists_precompRoot_eq_neg
    (unitCross (crossing.{w} (hopfGroup ℚ H))) run
      (LanglandsTheory.RootedCross.cutBefore_crossing_ne_cutAfter H)).imp fun g hg => hg.trans ?_
  exact congrArg Neg.neg ((one_mul _).trans (map_one (crossing.{w} (hopfGroup ℚ H)).map.hom))

end Point

end LanglandsStatement.RootedCrossChainSanity

end
