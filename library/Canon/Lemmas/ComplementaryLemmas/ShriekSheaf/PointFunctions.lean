import Canon.AlgebraicGeometry.Perverse.FourierDeligne
import Canon.Lemmas.ComplementaryLemmas.ShriekSheaf.FibreSum
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Discrete

/-!
# Functions on the rational points of spaces

The spaces over a field `k` are the functors of points on finitely generated `k`-algebras. Functions
on their `k`-points form a sheaf formalism: the inverse image is composition, the direct image with
compact supports is the sum over the fibres. For a finite field this is what remains of `ℓ`-adic
sheaves when only the values of their functions are kept.

* `ComplementaryLemmas.ShriekSheaf.comap`: a formalism pulled back along a functor between categories of
  spaces.
* `ComplementaryLemmas.ShriekSheaf.functions`: functions on sets, with a shift that is multiplication.
* `ComplementaryLemmas.ShriekSheaf.pointFunctions`: functions on the `k`-points of spaces.
* `ComplementaryLemmas.ShriekSheaf.fibreSum_lineSpace`: the direct image of the constant function on the
  affine line is the number of elements of `k`.
-/

universe w v u v' u'

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace ComplementaryLemmas.ShriekSheaf

section Comap

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {B : Type u'}
  [Category.{v'} B] [CartesianMonoidalCategory B] (P : C ⥤ B)
  [PreservesLimitsOfShape WalkingCospan P] (G : ShriekSheafFormalism.{w} B)

/-- The formalism whose sheaves on `X` are the sheaves on `P X`. -/
def comap : ShriekSheafFormalism.{w} C where
  D X := G.D (P.obj X)
  category X := G.category (P.obj X)
  monoidal X := G.monoidal (P.obj X)
  hasShift X := G.hasShift (P.obj X)
  pull f := G.pull (P.map f)
  pushShriek f := G.pushShriek (P.map f)
  pullMonoidal f := G.pullMonoidal (P.map f)
  pullId X := eqToIso (congrArg G.pull (P.map_id X)) ≪≫ G.pullId _
  pullComp f g := eqToIso (congrArg G.pull (P.map_comp f g)) ≪≫ G.pullComp _ _
  pushShriekId X := eqToIso (congrArg G.pushShriek (P.map_id X)) ≪≫ G.pushShriekId _
  compactifiable := G.compactifiable.inverseImage P
  compactifiable_comp {_ _ _ f g} hf hg := by
    have h := G.compactifiable_comp hf hg
    rwa [← P.map_comp] at h
  compactifiable_baseChange sq hf := G.compactifiable_baseChange (sq.map P) hf
  compactifiable_section {_ _ s f} hs hf :=
    G.compactifiable_section (s := P.map s) (by rw [← P.map_comp, hs, P.map_id]) hf
  pushShriekComp {_ _ _ f g} hf hg := by
    obtain ⟨e⟩ := G.pushShriekComp hf hg
    exact ⟨eqToIso (congrArg G.pushShriek (P.map_comp f g)) ≪≫ e⟩
  pushShriekShift hf n := G.pushShriekShift hf n
  baseChange sq hf := G.baseChange (sq.map P) hf
  projectionRight hf := G.projectionRight hf
  projectionLeft hf := G.projectionLeft hf

end Comap

section Functions

variable {K : Type} [Field K] (s : Kˣ)

/-- Composition with a map, as a homomorphism for the pointwise product of functions. -/
def functionPull {X Y : Type} (f : X ⟶ Y) : (Y → K) →* (X → K) :=
  MonoidHom.pi fun x => Pi.evalMonoidHom (fun _ : Y => K) (f x)

/-- The shift by `n` of a function is its product with `s ^ n`. -/
def functionShift (X : Type) : ShiftMkCore (Discrete (X → K)) ℤ where
  F n := Discrete.functor fun φ => ⟨fun x => (s ^ n : Kˣ) * φ x⟩
  zero := Discrete.natIso fun _ => eqToIso (Discrete.ext (funext fun _ => by simp))
  add a b := Discrete.natIso fun φ => eqToIso (Discrete.ext (funext fun x => by
    show ((s ^ (a + b) : Kˣ) : K) * φ.as x = (s ^ b : Kˣ) * ((s ^ a : Kˣ) * φ.as x)
    rw [zpow_add, Units.val_mul, ← mul_assoc, mul_comm ((s ^ b : Kˣ) : K)]))
  assoc_hom_app _ _ _ _ := Subsingleton.elim _ _
  zero_add_hom_app _ _ := Subsingleton.elim _ _
  add_zero_hom_app _ _ := Subsingleton.elim _ _

/-- The formalism whose sheaves on a set are the functions with values in `K`. The shift is
multiplication by `s`, the maps with finite fibres are compactifiable. -/
def functions : ShriekSheafFormalism.{0} Type where
  D X := Discrete (X → K)
  monoidal X := Discrete.monoidal (X → K)
  hasShift X := hasShiftMk _ _ (functionShift s X)
  pull f := Discrete.monoidalFunctor (functionPull f)
  pushShriek f := Discrete.functor fun φ => ⟨fibreSum f φ⟩
  pullId _ := Discrete.natIso fun _ => Iso.refl _
  pullComp _ _ := Discrete.natIso fun _ => Iso.refl _
  pushShriekId _ := Discrete.natIso fun _ => eqToIso (Discrete.ext (funext fun y => by
    simp [fibreSum]))
  compactifiable := finiteFibres
  compactifiable_comp := finiteFibres_comp
  compactifiable_baseChange := finiteFibres_baseChange
  compactifiable_section hs _ := finiteFibres_section hs
  pushShriekComp hf hg := ⟨Discrete.natIso fun φ => eqToIso (Discrete.ext
    (fibreSum_comp hf hg φ.as))⟩
  pushShriekShift {X Y f} hf n := ⟨Discrete.natIso fun φ => eqToIso (Discrete.ext
    (fibreSum_mul_left hf φ.as fun _ : Y => ((s ^ n : Kˣ) : K)))⟩
  baseChange sq _ := ⟨Discrete.natIso fun φ => eqToIso (Discrete.ext
    (funext fun y => fibreSum_baseChange sq φ.as y))⟩
  projectionRight hf := ⟨NatIso.ofComponents (fun p => eqToIso (Discrete.ext
    (fibreSum_mul hf p.1.as p.2.as))) fun _ => Subsingleton.elim _ _⟩
  projectionLeft hf := ⟨NatIso.ofComponents (fun p => eqToIso (Discrete.ext
    (fibreSum_mul_left hf p.2.as p.1.as))) fun _ => Subsingleton.elim _ _⟩

end Functions

section Spaces

open Polynomial

variable (k : Type) [Field k]

/-- Spaces over `k`: functors of points on finitely generated `k`-algebras. -/
abbrev Space := FGAlgCat.{0} k ⥤ Type

/-- The functor of `k`-points of spaces. -/
abbrev rationalPoints : Space k ⥤ Type := (evaluation _ _).obj ⟨.of k k, inferInstance⟩

/-- The formalism of functions on the `k`-points of spaces. -/
abbrev pointFunctions {K : Type} [Field K] (s : Kˣ) : ShriekSheafFormalism.{0} (Space k) :=
  comap (rationalPoints k) (functions s)

/-- The affine line over `k` as a space. -/
abbrev lineSpace : Space k := coyoneda.obj (op ⟨.of k k[X], inferInstance⟩)

/-- The `k`-points of the affine line are the elements of `k`. -/
def linePoints : (rationalPoints k).obj (lineSpace k) ≃ k where
  toFun f := f.hom.hom X
  invFun a := ⟨CommAlgCat.ofHom (aeval a)⟩
  left_inv _ := ObjectProperty.hom_ext _ (CommAlgCat.hom_ext (algHom_ext (aeval_X _)))
  right_inv a := aeval_X a

variable {k} {K : Type} [Field K] (s r : Kˣ)

/-- The affine line over a finite field has a direct image with compact supports. -/
lemma compactifiable_lineSpace [Finite k] :
    (pointFunctions k s).compactifiable (toUnit (lineSpace k)) := fun _ =>
  have := Finite.of_equiv k (linePoints k).symm
  Set.toFinite _

/-- The direct image of the constant function one on the affine line is the number of elements of
the ground field. -/
lemma fibreSum_lineSpace [Finite k] {T : Type} [Subsingleton T]
    (f : (rationalPoints k).obj (lineSpace k) → T) (y : T) :
    fibreSum f (fun _ => (1 : K)) y = Nat.card k := by
  have := Finite.of_equiv k (linePoints k).symm
  have := Fintype.ofFinite ((rationalPoints k).obj (lineSpace k))
  have h : {x | f x = y} = Set.univ := Set.eq_univ_of_forall fun x => Subsingleton.elim _ _
  rw [fibreSum, h, finsum_mem_univ, finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, Nat.card_congr (linePoints k), nsmul_one]

/-- The constant function `r ^ m` on the point. -/
def constantPower (m : ℤ) : (pointFunctions k s).D (𝟙_ (Space k)) :=
  (⟨fun _ => (r ^ m : Kˣ)⟩ : Discrete (PUnit → K))

/-- The power with exponent zero is the constant function one. -/
def constantPowerZero : constantPower (k := k) s r 0 ≅ 𝟙_ _ :=
  eqToIso (Discrete.ext (funext fun _ => show ((r ^ (0 : ℤ) : Kˣ) : K) = 1 by simp))

/-- Powers add their exponents. -/
def constantPowerAdd (a b : ℤ) : constantPower (k := k) s r (a + b) ≅
    constantPower s r a ⊗ constantPower s r b :=
  eqToIso (Discrete.ext (funext fun _ =>
    show ((r ^ (a + b) : Kˣ) : K) = (r ^ a : Kˣ) * (r ^ b : Kˣ) by rw [zpow_add, Units.val_mul]))

/-- When `q (r s)² = 1`, the direct image of the constant function one on the affine line over the
field with `q` elements is `r⁻²` shifted by `-2`. -/
def lineSpaceIso [Finite k] (h : (Nat.card k : K) * (r * s : Kˣ) ^ 2 = 1) :
    ((pointFunctions k s).pushShriek (toUnit (lineSpace k))).obj (𝟙_ _) ≅
      (constantPower s r (-2))⟦(-2 : ℤ)⟧ :=
  eqToIso (Discrete.ext (funext fun y => by
    refine (fibreSum_lineSpace (T := PUnit) _ y).trans ?_
    show (Nat.card k : K) = (s ^ (-2 : ℤ) : Kˣ) * (r ^ (-2 : ℤ) : Kˣ)
    rw [← Units.val_mul, ← mul_zpow, mul_comm s, zpow_neg, eq_comm]
    exact Units.inv_eq_of_mul_eq_one_left h))

end Spaces

end ComplementaryLemmas.ShriekSheaf
