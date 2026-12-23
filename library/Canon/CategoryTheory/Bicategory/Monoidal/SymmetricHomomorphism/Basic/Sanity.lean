/-
Tests for symmetric monoidal homomorphisms and transformations: the double
delooping of `ℤ/4`, the thin bicategories of ordered commutative monoids, the bilinear pairings
of `ℤ/4`, braided functors between symmetric monoidal categories, and a connected model of
integers.
-/
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricHomomorphism.Basic
import Canon.CategoryTheory.Bicategory.Monoidal.SymmetricIdentity.Sanity
import Canon.Lemmas.Bicategory.ConnectedIntegerModel
import Canon.Lemmas.Bicategory.CompositeTransformationAssoc
import Canon.Lemmas.Bicategory.DeloopFourCochain
import Canon.Lemmas.Bicategory.DeloopFourPairing
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.Bicategory.SymBicatGeneral
import Canon.Lemmas.Bicategory.ThinSymmetric
import Canon.Lemmas.Bicategory.LocallyDiscreteMonoidal
import Canon.Lemmas.CategoryTheory.Monoidal.ConstantMaps
import Mathlib.Algebra.Order.Monoid.Prod
import Canon.Lemmas.Bicategory.IdentityHomomorphism
import Canon.Lemmas.Bicategory.IdentityHomomorphismBHA2
import Canon.Lemmas.Bicategory.IdentityHomomorphismHTA2
import Canon.Lemmas.Bicategory.IdentityTransformation

namespace CategoryTheory.Bicategory.SymmetricHomomorphismSanity

universe v u v₁ u₁ v₂ u₂

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

section Deloop

open DeloopFour

/-- The double delooping of `ℤ/4` (one object `pt`, one 1-cell, 2-cells the elements of `ℤ/4`
under addition, tensor product of 2-cells their sum) as a symmetric monoidal bicategory, with
pentagonator `π = p`, 2-unitors `λ⁻¹ = ρ⁻¹ = p` and `μ⁻¹ = m`, zero braiding cells, hexagonators
`R = 2p + y` and `S = y`, and syllepsis `-(R + S)`. -/
def deloop (p m y : ZMod 4) : SymMonBicat.{0, 0, 0} where
  carrier := Deloop
  monoidal := monoidal p m
  sylleptic := (symmetricOver p m y).toSyllepticMonoidalBicategory
  isSymmetric := (symmetricOver p m y).symmetric

/-- The symmetric monoidal homomorphism `deloop p m y → deloop p' m' y'` that multiplies
2-cells by `k`, with zero `χ` and `ι` and with the cells `ω = kp - p'`, `γ = g`,
`δ = ω - km + m' - g` and `u = ky - y' + ω`. -/
def deloopHom (p m y p' m' y' k g : ZMod 4) :
    SymmetricMonoidalHomomorphism (deloop p m y) (deloop p' m' y') where
  __ :=
    syllepticData p m y p' m' y' k (k * p - p') g (k * p - p' - k * m + m' - g)
      (k * y - y' + (k * p - p')) (by revert p y p' y' k; decide)
  hta1 := (hta1_iff p m p' m' k _ g _).2 rfl
  hta2 := (hta2_iff p m p' m' k _ g _).2 (by ring)
  bha1 := (bha1_iff p m y p' m' y' k _ g _ _).2 (by ring)
  bha2 := (bha2_iff p m y p' m' y' k _ g _ _).2 rfl

/-- `deloopHom p m y p' m' y' k g` multiplies 2-cells by `k`. -/
theorem deloopHom_map₂ (p m y p' m' y' k g : ZMod 4) {f f' : (pt : deloop p m y) ⟶ pt}
    (η : f ⟶ f') : val ((deloopHom p m y p' m' y' k g).map₂ η) = k * val η :=
  rfl

/-- The cells of `deloopHom p m y p' m' y' k g`. -/
theorem deloopHom_cells (p m y p' m' y' k g : ZMod 4) :
    val ((deloopHom p m y p' m' y' k g).ω pt pt pt).hom = k * p - p' ∧
      val ((deloopHom p m y p' m' y' k g).γ pt).hom = g ∧
        val ((deloopHom p m y p' m' y' k g).δ pt).hom = k * p - p' - k * m + m' - g ∧
          val ((deloopHom p m y p' m' y' k g).u pt pt).hom = k * y - y' + (k * p - p') :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Which data are symmetric monoidal homomorphisms: the sylleptic data on multiplication by
`k` with cells `ω = w`, `γ = g`, `δ = d`, `u = v`, which satisfy (SHA1), underlie a symmetric
monoidal homomorphism `deloop p m y → deloop p' m' y'` exactly when `w = kp - p'` (HTA1),
`g + d = w - km + m'` (HTA2) and `v = ky - y' + w` (BHA1, BHA2). -/
theorem exists_symmetricMonoidalHomomorphism_iff (p m y p' m' y' k w g d v : ZMod 4)
    (h : 2 * v = 2 * (k * (p + y) + p' + y')) :
    (∃ H : SymmetricMonoidalHomomorphism (deloop p m y) (deloop p' m' y'),
        H.toSyllepticMonoidalHomomorphismData = syllepticData p m y p' m' y' k w g d v h) ↔
      w = k * p - p' ∧ g + d = w - k * m + m' ∧ v = k * y - y' + w := by
  constructor
  · rintro ⟨H, hH⟩
    have h1 : (homData k w g d).HTA1 (monoidal p m) (monoidal p' m') := by
      have : H.toSyllepticMonoidalHomomorphismData.toMonoidalHomomorphismData.HTA1 _ _ :=
        H.hta1
      rw [hH] at this
      exact this
    have h2 : (homData k w g d).HTA2 (monoidal p m) (monoidal p' m') := by
      have : H.toSyllepticMonoidalHomomorphismData.toMonoidalHomomorphismData.HTA2 _ _ :=
        H.hta2
      rw [hH] at this
      exact this
    have h3 : (braidedData p m y p' m' y' k w g d v).BHA2 := by
      have : H.toSyllepticMonoidalHomomorphismData.toBraidedMonoidalHomomorphismData.BHA2 :=
        H.bha2
      rw [hH] at this
      exact this
    exact ⟨(hta1_iff p m p' m' k w g d).1 h1, (hta2_iff p m p' m' k w g d).1 h2,
      (bha2_iff p m y p' m' y' k w g d v).1 h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨{
      __ := syllepticData p m y p' m' y' k w g d v h
      hta1 := (hta1_iff p m p' m' k w g d).2 h1
      hta2 := (hta2_iff p m p' m' k w g d).2 h2
      bha1 := (bha1_iff p m y p' m' y' k w g d v).2 ?_
      bha2 := (bha2_iff p m y p' m' y' k w g d v).2 h3 }, rfl⟩
    rw [h3, h1]
    ring

/-- The underlying homomorphism of `deloopHom p m y p' m' y' k g` is an equivalence of
bicategories exactly when `k` is invertible in `ℤ/4`. -/
theorem deloopHom_isBiequivalence_iff (p m y p' m' y' k g : ZMod 4) :
    (deloopHom p m y p' m' y' k g).toPseudofunctor.IsBiequivalence ↔ k = 1 ∨ k = 3 :=
  scale_isBiequivalence_iff k

/-- The symmetric monoidal transformation from `deloopHom p m y p' m' y' k g` to
`deloopHom p m y p' m' y' k g'` on the identity transformation, with `Π = q` and
`M = q + g' - g`. -/
def deloopTrans (p m y p' m' y' k g g' q : ZMod 4) :
    SymmetricMonoidalTransformation (deloopHom p m y p' m' y' k g)
      (deloopHom p m y p' m' y' k g') where
  __ :=
    braidedTransData p m y p' m' y' k (k * p - p') g (k * p - p' - k * m + m' - g) (k * p - p')
      g' (k * p - p' - k * m + m' - g') (k * y - y' + (k * p - p')) q (q + g' - g)
  mbta1 := (mbta1_iff k _ g _ _ g' _ q _).2 rfl
  mbta2 := (mbta2_iff k _ g _ _ g' _ q _).2 (by ring)
  mbta3 := (mbta3_iff k _ g _ _ g' _ q _).2 (by ring)

/-- The cells of `deloopTrans p m y p' m' y' k g g' q`. -/
theorem deloopTrans_cells (p m y p' m' y' k g g' q : ZMod 4) :
    val ((deloopTrans p m y p' m' y' k g g' q).tensorMod pt pt).hom = q ∧
      val (deloopTrans p m y p' m' y' k g g' q).unitMod.hom = q + g' - g :=
  ⟨rfl, rfl⟩

/-- Which data are symmetric monoidal transformations: the data `Π = q`, `M = e` on the
identity transformation, which satisfy (BTA1), underlie a symmetric monoidal transformation
from `deloopHom p m y p' m' y' k g` to `deloopHom p m y p' m' y' k g'` exactly when
`e - q = g' - g`, the unit axioms (MBTA2), (MBTA3). -/
theorem exists_symmetricMonoidalTransformation_iff (p m y p' m' y' k g g' q e : ZMod 4) :
    (∃ θ : SymmetricMonoidalTransformation (deloopHom p m y p' m' y' k g)
          (deloopHom p m y p' m' y' k g'),
        θ.toBraidedMonoidalTransformationData =
          braidedTransData p m y p' m' y' k (k * p - p') g (k * p - p' - k * m + m' - g)
            (k * p - p') g' (k * p - p' - k * m + m' - g') (k * y - y' + (k * p - p')) q e) ↔
      e - q = g' - g := by
  constructor
  · rintro ⟨θ, hθ⟩
    have h2 : θ.toBraidedMonoidalTransformationData.MBTA2 := θ.mbta2
    rw [hθ] at h2
    exact (mbta2_iff k _ g _ _ g' _ q e).1 h2
  · intro h
    refine ⟨{
      __ := braidedTransData p m y p' m' y' k (k * p - p') g (k * p - p' - k * m + m' - g)
        (k * p - p') g' (k * p - p' - k * m + m' - g') (k * y - y' + (k * p - p')) q e
      mbta1 := (mbta1_iff k _ g _ _ g' _ q e).2 rfl
      mbta2 := (mbta2_iff k _ g _ _ g' _ q e).2 h
      mbta3 := (mbta3_iff k _ g _ _ g' _ q e).2 ?_ }, rfl⟩
    rw [h]
    ring

end Deloop

section Thin

variable {P Q : Type u} [AddCommMonoid P] [PartialOrder P] [IsOrderedAddMonoid P]
  [AddCommMonoid Q] [PartialOrder Q] [IsOrderedAddMonoid Q]

variable (P) in
/-- The symmetric monoidal bicategory of an ordered commutative monoid `P`: objects the
elements of `P`, a 1-cell `a ⟶ b` exactly when `a ≤ b`, only identity 2-cells, and addition as
tensor product. -/
abbrev thin : SymMonBicat.{u, u, u} where
  carrier := LocallyDiscrete P
  monoidal := ThinModel.monoidal P
  sylleptic := (ThinModel.symmetric P).toSyllepticMonoidalBicategory
  isSymmetric := (ThinModel.symmetric P).symmetric

/-- A monotone additive map `f : P → Q` is a symmetric monoidal homomorphism `thin P → thin Q`
(the symmetric monoidal functors of symmetric monoidal posets). -/
def thinHom (f : P →+o Q) : SymmetricMonoidalHomomorphism (thin P) (thin Q) where
  __ := ThinModel.syllepticData f
  hta1 := ThinModel.hta1 f
  hta2 := ThinModel.hta2 f
  bha1 := ThinModel.bha1 f
  bha2 := ThinModel.bha2 f

/-- `thinHom f` is `f` on objects. -/
theorem thinHom_obj (f : P →+o Q) (a : P) : ((thinHom f).obj ⟨a⟩).as = f a :=
  rfl

/-- The object map of a symmetric monoidal homomorphism `thin P → thin Q` is additive: the
comparison `χ` is an equivalence, so `H a + H b = H (a + b)`. -/
theorem thin_obj_add (H : SymmetricMonoidalHomomorphism (thin P) (thin Q))
    (a b : LocallyDiscrete P) :
    (H.obj a).as + (H.obj b).as = (H.obj ⟨a.as + b.as⟩).as :=
  le_antisymm (ThinModel.le_of_hom (H.χ.hom.app (a, b)))
    (ThinModel.le_of_hom (H.χ.inv.app (a, b)))

/-- The object map of a symmetric monoidal homomorphism `thin P → thin Q` preserves the unit:
the comparison `ι` is an equivalence, so `0 = H 0`. -/
theorem thin_obj_zero (H : SymmetricMonoidalHomomorphism (thin P) (thin Q)) :
    (0 : Q) = (H.obj ⟨0⟩).as :=
  ThinModel.eq_of_equivalence H.ι

/-- The object map of a symmetric monoidal homomorphism `thin P → thin Q` is monotone. -/
theorem thin_obj_mono (H : SymmetricMonoidalHomomorphism (thin P) (thin Q))
    {a b : LocallyDiscrete P} (h : a.as ≤ b.as) : (H.obj a).as ≤ (H.obj b).as :=
  ThinModel.le_of_hom (H.map (ThinModel.ofLE h))

/-- Doubling `n ↦ n + n` on `ℕ`, a monotone additive map. -/
def double : ℕ →+o ℕ where
  toFun n := n + n
  map_zero' := rfl
  map_add' a b := by omega
  monotone' a b h := by
    change a + a ≤ b + b
    omega

/-- The first projection `ℕ ×ₗ ℕ → ℕ` of the lexicographic product, a monotone additive
map. -/
def lexFst : ℕ ×ₗ ℕ →+o ℕ where
  toFun x := (ofLex x).1
  map_zero' := rfl
  map_add' _ _ := rfl
  monotone' a b h := by
    rcases Prod.Lex.le_iff.1 h with h1 | h1
    · exact h1.le
    · exact h1.1.le

/-- The inclusion `n ↦ (n, 0)` of `ℕ` into the lexicographic product `ℕ ×ₗ ℕ`, a monotone
additive map; the first projection `lexFst` undoes it. -/
def lexInl : ℕ →+o ℕ ×ₗ ℕ where
  toFun n := toLex (n, 0)
  map_zero' := rfl
  map_add' _ _ := rfl
  monotone' _ _ h := Prod.Lex.le_iff.2 (h.lt_or_eq.imp id fun e => ⟨e, le_rfl⟩)

/-- A pointwise inequality `f ≤ g` of monotone additive maps is a symmetric monoidal
transformation `thinHom f → thinHom g`. -/
def thinTransformation (f g : P →+o Q) (h : ∀ a, f a ≤ g a) :
    SymmetricMonoidalTransformation (thinHom f) (thinHom g) where
  __ := ThinModel.transData f g h
  mbta1 := (ThinModel.isMonoidalTransformation f g h).mbta1
  mbta2 := (ThinModel.isMonoidalTransformation f g h).mbta2
  mbta3 := (ThinModel.isMonoidalTransformation f g h).mbta3

/-- A symmetric monoidal transformation `thinHom f → thinHom g` exists exactly when `f ≤ g`
pointwise. -/
theorem nonempty_thinTransformation_iff (f g : P →+o Q) :
    Nonempty (SymmetricMonoidalTransformation (thinHom f) (thinHom g)) ↔ ∀ a, f a ≤ g a :=
  ⟨fun ⟨θ⟩ a => ThinModel.le_of_strongTrans θ.toStrongTrans a,
    fun h => ⟨thinTransformation f g h⟩⟩

/-- The direction of a symmetric monoidal transformation: there is one from the identity of
`ℕ` to doubling, since `n ≤ n + n`, and none from doubling to the identity. -/
theorem nonempty_transformation_id_double :
    Nonempty (SymmetricMonoidalTransformation (thinHom (OrderAddMonoidHom.id ℕ))
        (thinHom double)) ∧
      ¬ Nonempty (SymmetricMonoidalTransformation (thinHom double)
        (thinHom (OrderAddMonoidHom.id ℕ))) := by
  refine ⟨⟨thinTransformation _ _ fun a => Nat.le_add_right a a⟩, fun h => ?_⟩
  have h1 : 1 + 1 ≤ 1 := (nonempty_thinTransformation_iff double (OrderAddMonoidHom.id ℕ)).1 h 1
  exact absurd h1 (by decide)

/-- The direction of a symmetric monoidal homomorphism: from `ℕ` to `ℤ` there are two with no
transformation from one to the other, the inclusion and zero, whereas every additive map from
`ℤ` to `ℕ` is zero. -/
theorem exists_no_transformation_thin_nat_int :
    ∃ H H' : SymmetricMonoidalHomomorphism (thin ℕ) (thin ℤ),
      ¬ Nonempty (SymmetricMonoidalTransformation H H') :=
  let incl : ℕ →+o ℤ := ⟨Nat.castAddMonoidHom ℤ, fun _ _ h => Int.ofNat_le.2 h⟩
  let zero : ℕ →+o ℤ := ⟨0, fun _ _ _ => le_rfl⟩
  ⟨thinHom incl, thinHom zero, fun h => absurd
    (show (1 : ℤ) ≤ 0 from (nonempty_thinTransformation_iff incl zero).1 h 1) (by decide)⟩

end Thin

section Pairing

open DeloopFour

/-- (SHA1) does not follow from the other four axioms. The source is the discrete symmetric
monoidal bicategory of the group `ℤ/4` (`Disc` is `ℤ/4` with the discrete order: the objects are
the elements, the tensor product is the sum, and all 1-cells and 2-cells are identities); the
target is the double delooping of `ℤ/4` with zero structure cells. The braided data
`pairingData t` send every object to the object, have zero cells `χ`, `ι`, `ω`, `γ`, `δ`, and
have the bilinear pairing `u_{a,b} = t·a·b` for braiding constraint. They satisfy (HTA1),
(HTA2), (BHA1), (BHA2) for every `t`, and they are the data of a symmetric monoidal
homomorphism exactly when `2t = 0`, that is, when `u_{a,b} + u_{b,a} = 0` for all `a`, `b`. -/
theorem exists_symmetricMonoidalHomomorphism_pairing_iff (t : ZMod 4) :
    (pairingData t).toMonoidalHomomorphismData.HTA1 (ThinModel.monoidal Disc) (monoidal 0 0) ∧
      (pairingData t).toMonoidalHomomorphismData.HTA2 (ThinModel.monoidal Disc) (monoidal 0 0) ∧
        (pairingData t).BHA1 ∧ (pairingData t).BHA2 ∧
          ((∃ H : SymmetricMonoidalHomomorphism (thin Disc) (deloop 0 0 0),
              H.toBraidedMonoidalHomomorphismData = pairingData t) ↔ 2 * t = 0) := by
  refine ⟨pairing_hta1, pairing_hta2, pairing_bha1 t, pairing_bha2 t, ?_, fun h => ?_⟩
  · rintro ⟨H, hK⟩
    have hs : TensorComparison.SyllepsisCompatible
        H.toBraidedMonoidalHomomorphismData.χ.hom H.toBraidedMonoidalHomomorphismData.u := H.sha1
    rw [hK] at hs
    have key : ∀ t : ZMod 4, 2 * t * (Disc.of 1).toZMod * (Disc.of 1).toZMod = 0 → 2 * t = 0 := by
      decide
    exact key t ((pairing_sha1_iff t (Disc.of 1) (Disc.of 1)).1 (hs ⟨Disc.of 1⟩ ⟨Disc.of 1⟩))
  · exact ⟨{
      __ := pairingSyllepticData t h
      hta1 := pairing_hta1
      hta2 := pairing_hta2
      bha1 := pairing_bha1 t
      bha2 := pairing_bha2 t }, rfl⟩

/-- Braided data that satisfy (HTA1), (HTA2), (BHA1), (BHA2) and underlie no symmetric monoidal
homomorphism: `pairingData 1`, with `u_{a,b} = a·b`, for which `u_{1,1} + u_{1,1} = 2`. -/
theorem not_exists_symmetricMonoidalHomomorphism_pairing_one :
    ¬ ∃ H : SymmetricMonoidalHomomorphism (thin Disc) (deloop 0 0 0),
      H.toBraidedMonoidalHomomorphismData = pairingData 1 := fun h =>
  absurd ((exists_symmetricMonoidalHomomorphism_pairing_iff 1).2.2.2.2.1 h) (by decide)

/-- The symmetric monoidal homomorphism with the pairing `u_{a,b} = t·a·b` for braiding
constraint, for `2t = 0`: the data `pairingData t` with their proof of (SHA1). -/
def pairingHom (t : ZMod 4) (h : 2 * t = 0) :
    SymmetricMonoidalHomomorphism (thin Disc) (deloop 0 0 0) where
  __ := pairingSyllepticData t h
  hta1 := pairing_hta1
  hta2 := pairing_hta2
  bha1 := pairing_bha1 t
  bha2 := pairing_bha2 t

/-- (BTA1) does not follow from (MBTA1)–(MBTA3). The homomorphisms `pairingHom t` all have the
same monoidal homomorphism data, and the identity transformation data of these satisfy
(MBTA1)–(MBTA3); yet a symmetric monoidal transformation from `pairingHom t` to `pairingHom t'`
exists only when `t = t'`: at the objects `(1, 1)` the cell `Π_{1,1}` occurs on both sides of
(BTA1), which compares the braiding constraints `u_{1,1} = t` and `u'_{1,1} = t'`. -/
theorem nonempty_symmetricMonoidalTransformation_pairingHom_iff (t t' : ZMod 4) (h : 2 * t = 0)
    (h' : 2 * t' = 0) :
    (pairingHom t h).toMonoidalHomomorphismData = (pairingHom t' h').toMonoidalHomomorphismData ∧
      (SymBicatGeneral.idMTD
        (pairingHom t h).toMonoidalHomomorphismData).IsMonoidalTransformation ∧
        (Nonempty (SymmetricMonoidalTransformation (pairingHom t h) (pairingHom t' h')) ↔
          t = t') := by
  refine ⟨rfl, ⟨fun _ _ _ => rfl, fun _ => rfl, fun _ => rfl⟩, ?_, ?_⟩
  · rintro ⟨θ⟩
    exact pairing_eq_of_transformation t t' θ.toBraidedMonoidalTransformationData
  · rintro rfl
    exact ⟨{
      __ := SymBicatGeneral.idData (pairingSyllepticData t h)
      mbta1 := fun _ _ _ => rfl
      mbta2 := fun _ => rfl
      mbta3 := fun _ => rfl }⟩

/-- (MBTA1) is the cocycle condition on the cells `Π`, and does not follow from (MBTA2),
(MBTA3) and (BTA1). On the identity transformation of `pairingHom t` take `Π_{a,b} = c a b`,
for a symmetric function `c` on `ℤ/4`, and `M = e`: these data satisfy (BTA1), and they are the
data of a symmetric monoidal transformation exactly when `c` is a 2-cocycle (MBTA1) with
`c 0 a = e` (MBTA2) and `c a 0 = e` (MBTA3). -/
theorem exists_symmetricMonoidalTransformation_cochain_iff (t : ZMod 4) (h : 2 * t = 0)
    (c : Disc → Disc → ZMod 4) (hc : ∀ a b, c a b = c b a) (e : ZMod 4) :
    (∃ θ : SymmetricMonoidalTransformation (pairingHom t h) (pairingHom t h),
        θ.toBraidedMonoidalTransformationData = cochainBraidedTransData t c hc e) ↔
      (∀ a b d : Disc, c a b + c (a + b) d = c b d + c a (b + d)) ∧ (∀ a : Disc, c 0 a = e) ∧
        ∀ a : Disc, c a 0 = e := by
  constructor
  · rintro ⟨θ, hθ⟩
    have h1 : θ.toBraidedMonoidalTransformationData.MBTA1 := θ.mbta1
    have h2 : θ.toBraidedMonoidalTransformationData.MBTA2 := θ.mbta2
    have h3 : θ.toBraidedMonoidalTransformationData.MBTA3 := θ.mbta3
    rw [hθ] at h1 h2 h3
    exact ⟨(cochain_mbta1_iff c e).1 h1, (cochain_mbta2_iff c e).1 h2,
      (cochain_mbta3_iff c e).1 h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨{
      __ := cochainBraidedTransData t c hc e
      mbta1 := (cochain_mbta1_iff c e).2 h1
      mbta2 := (cochain_mbta2_iff c e).2 h2
      mbta3 := (cochain_mbta3_iff c e).2 h3 }, rfl⟩

/-- A symmetric monoidal transformation whose cells `Π` are not zero: for every `s`, the
bilinear form `Π_{a,b} = s·a·b` with `M = 0` on the identity transformation of `pairingHom t`.
A bilinear form is a cocycle, and it vanishes when an argument is zero. -/
theorem exists_symmetricMonoidalTransformation_bilinear (t : ZMod 4) (h : 2 * t = 0)
    (s : ZMod 4) :
    ∃ θ : SymmetricMonoidalTransformation (pairingHom t h) (pairingHom t h),
      (∀ a b : Disc, val (θ.tensorMod ⟨a⟩ ⟨b⟩).hom = s * a.toZMod * b.toZMod) ∧
        val θ.unitMod.hom = 0 :=
  ⟨{
    __ := cochainBraidedTransData t (bilinearCochain s) (bilinearCochain_symm s) 0
    mbta1 := (cochain_mbta1_iff _ _).2 (bilinearCochain_cocycle s)
    mbta2 := (cochain_mbta2_iff _ _).2 fun a => (bilinearCochain_zero s a).1
    mbta3 := (cochain_mbta3_iff _ _).2 fun a => (bilinearCochain_zero s a).2 },
    fun _ _ => rfl, rfl⟩

/-- Data that satisfy (MBTA2), (MBTA3) and (BTA1) and are not those of a symmetric monoidal
transformation: on the identity transformation of `pairingHom t`, the cell `Π_{1,1} = 1` with
all other cells zero. This function is symmetric and vanishes when an argument is zero, but it
is not a cocycle: `Π_{1,1} + Π_{2,2} = 1`, while `Π_{1,2} + Π_{1,3} = 0`. -/
theorem not_exists_symmetricMonoidalTransformation_delta (t : ZMod 4) (h : 2 * t = 0) :
    (cochainTransData deltaCochain 0).MBTA2 ∧ (cochainTransData deltaCochain 0).MBTA3 ∧
      ¬ ∃ θ : SymmetricMonoidalTransformation (pairingHom t h) (pairingHom t h),
        θ.toBraidedMonoidalTransformationData =
          cochainBraidedTransData t deltaCochain deltaCochain_symm 0 :=
  ⟨(cochain_mbta2_iff _ _).2 fun a => (deltaCochain_zero a).1,
    (cochain_mbta3_iff _ _).2 fun a => (deltaCochain_zero a).2, fun hθ =>
    deltaCochain_not_cocycle
      ((exists_symmetricMonoidalTransformation_cochain_iff t h _ deltaCochain_symm 0).1 hθ).1⟩

/-- (BTA1) pairs `Π_{a,b}` with `Π_{b,a}`: the cells `Π` of every symmetric monoidal
transformation from a pairing to itself form a symmetric function of the two objects. -/
theorem tensorMod_pairingHom_comm (t : ZMod 4) (h : 2 * t = 0)
    (θ : SymmetricMonoidalTransformation (pairingHom t h) (pairingHom t h)) (a b : Disc) :
    val (θ.tensorMod ⟨a⟩ ⟨b⟩).hom = val (θ.tensorMod ⟨b⟩ ⟨a⟩).hom := by
  have key : ∀ u u' x y n : ZMod 4, n = 0 → u = u' →
      u + (0 + (x + (0 + n))) = 0 + (0 + (0 + (y + (0 + (u' + 0))))) → x = y := by decide
  refine key _ _ _ _ _ ?_ rfl (θ.bta1 ⟨a⟩ ⟨b⟩)
  have inv0 : ∀ {x y : LocallyDiscrete Disc} (f : x ⟶ y),
      val (θ.naturality f).inv = 0 := by
    rintro ⟨x⟩ ⟨y⟩ f
    obtain rfl : x = y := ThinModel.le_of_hom f
    exact (by decide : ∀ a b : ZMod 4, a = 0 → a + b = 0 → b = 0) _ _
      (val_naturality_constPt θ.toStrongTrans f) (congrArg val (θ.naturality f).hom_inv_id)
  exact inv0 _

end Pairing

section Category

open MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [SymmetricCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]

variable (C) in
/-- The symmetric monoidal bicategory of a symmetric monoidal category `C`: the objects and
morphisms of `C` with only identity 2-cells, and the tensor product, unit, associator, unitors
and braiding of `C`. -/
abbrev ofCategory : SymMonBicat.{v₁, v₁, u₁} where
  carrier := LocallyDiscrete C
  monoidal := LocallyDiscrete.monoidalBicategory C
  sylleptic := (LocallyDiscrete.symmetricMonoidalBicategory C).toSyllepticMonoidalBicategory
  isSymmetric := (LocallyDiscrete.symmetricMonoidalBicategory C).symmetric

/-- A braided monoidal functor `F : C ⥤ D` between symmetric monoidal categories is a
symmetric monoidal homomorphism: `χ` is the tensorator `μ` of `F`, `ι` is its unit `ε`, and the
modifications `ω`, `γ`, `δ`, `u` are the associativity, the unitalities and the braiding
compatibility of `F`. -/
def ofFunctor (F : C ⥤ D) [F.Braided] :
    SymmetricMonoidalHomomorphism (ofCategory C) (ofCategory D) where
  __ := LocallyDiscrete.syllepticMonoidalHomomorphismData F
  hta1 := LocallyDiscrete.hta1 F
  hta2 := LocallyDiscrete.hta2 F
  bha1 := LocallyDiscrete.bha1 F
  bha2 := LocallyDiscrete.bha2 F

/-- `ofFunctor F` is `F` on objects and on 1-cells, and its comparisons `χ` and `ι` are the
tensorator and the unit of `F`. -/
theorem ofFunctor_apply (F : C ⥤ D) [F.Braided] {X Y : C} (f : X ⟶ Y) :
    ((ofFunctor F).obj ⟨X⟩).as = F.obj X ∧
      ((ofFunctor F).map (X := ⟨X⟩) (Y := ⟨Y⟩) ⟨f⟩).as = F.map f ∧
        ((ofFunctor F).χ.hom.app (⟨X⟩, ⟨Y⟩)).as = Functor.LaxMonoidal.μ F X Y ∧
          (ofFunctor F).ι.hom.as = Functor.LaxMonoidal.ε F :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The underlying homomorphism of `ofFunctor F` is an equivalence of bicategories exactly when
`F` is an equivalence of categories. -/
theorem ofFunctor_isBiequivalence_iff (F : C ⥤ D) [F.Braided] :
    (ofFunctor F).toPseudofunctor.IsBiequivalence ↔ F.IsEquivalence :=
  LocallyDiscrete.toPseudofunctor_isBiequivalence_iff F

/-- A monoidal natural transformation `τ : F ⟶ G` between braided monoidal functors is a
symmetric monoidal transformation: its components are those of `τ`, and `Π` and `M` are the
compatibilities of `τ` with the tensorators and with the units. -/
def ofNatTrans {F G : C ⥤ D} [F.Braided] [G.Braided] (τ : F ⟶ G) [NatTrans.IsMonoidal τ] :
    SymmetricMonoidalTransformation (ofFunctor F) (ofFunctor G) where
  __ := LocallyDiscrete.braidedMonoidalTransformationData τ
  mbta1 := LocallyDiscrete.mbta1 τ
  mbta2 := LocallyDiscrete.mbta2 τ
  mbta3 := LocallyDiscrete.mbta3 τ

/-- The components of `ofNatTrans τ` are those of `τ`. -/
theorem ofNatTrans_app {F G : C ⥤ D} [F.Braided] [G.Braided] (τ : F ⟶ G)
    [NatTrans.IsMonoidal τ] (X : C) : ((ofNatTrans τ).app ⟨X⟩).as = τ.app X :=
  rfl

end Category

section Connected

open ConnectedIntegerModel TensorComparison

/-- The connected model of integers: the objects are the integers, every two of them are joined
by one 1-cell of each degree, the 2-cells between 1-cells of equal degree are the integers, and
the tensor product adds objects, degrees and values. -/
abbrev connectedModel : SymMonBicat.{0, 0, 0} where
  carrier := KObj
  monoidal := kM
  sylleptic := kSm.toSyllepticMonoidalBicategory
  isSymmetric := kSm.symmetric

/-- The identity of the connected model of integers, with constraint cells of value zero. -/
def connectedId : SymmetricMonoidalHomomorphism connectedModel connectedModel where
  toPseudofunctor := Pseudofunctor.id KObj
  χ := kχ
  ι := Bicategory.Equivalence.id (⟨0⟩ : KObj)
  ω _ _ _ := iso₀ rfl
  ω_naturality _ _ _ := hom₂_ext rfl
  γ _ := iso₀ rfl
  γ_naturality _ := hom₂_ext rfl
  δ _ := iso₀ rfl
  δ_naturality _ := hom₂_ext rfl
  hta1 _ _ _ _ := hom₂_ext rfl
  hta2 _ _ := hom₂_ext rfl
  u _ _ := iso₀ rfl
  u_naturality _ _ := hom₂_ext rfl
  bha1 _ _ _ := hom₂_ext rfl
  bha2 _ _ _ := hom₂_ext rfl
  sha1 _ _ := hom₂_ext rfl

/-- The transformation from the identity of the connected model to itself with components of
degree zero and the naturality cell `p b - p a` at every 1-cell from `a` to `b`. -/
def potentialTrans (p : ℤ → ℤ) :
    Pseudofunctor.StrongTrans (Pseudofunctor.id KObj) (Pseudofunctor.id KObj) where
  app a := oneCell a a 0
  naturality {a b} f := isoOfInt (show deg f + 0 = 0 + deg f by simp) (p b.n - p a.n)
  naturality_naturality η := hom₂_ext (add_comm (val η) _)
  naturality_id a := hom₂_ext (show p a.n - p a.n + 0 = 0 + 0 by simp)
  naturality_comp {a b c} _ _ := hom₂_ext (show p c.n - p a.n + 0 =
    0 + (0 + (p c.n - p b.n + (0 + (p b.n - p a.n + 0)))) by omega)

/-- On `potentialTrans p` the cells `Π_{a,b} = c a b` and `M = e` satisfy (MBTA1), (MBTA2), (MBTA3)
and (BTA1) if `c` is a symmetric 2-cocycle with `c 0 a = e`. (In the proof `(0 + ·)^[n]` stands for
`n` constraint cells of value zero.) -/
theorem potentialTrans_axioms (p : ℤ → ℤ) (c : ℤ → ℤ → ℤ) (e : ℤ)
    (h : ∀ a b d, c a b + c (a + b) d = c b d + c a (b + d)) (h₀ : ∀ a, c 0 a = e)
    (hc : ∀ a b, c a b = c b a) :
    MBTA1 (χ₁ := kχ.hom) (χ₂ := kχ.hom) (potentialTrans p) (fun A B => isoOfInt rfl (c A.n B.n))
        connectedId.ω connectedId.ω ∧
      MBTA2 (χ₁ := kχ.hom) (χ₂ := kχ.hom) (potentialTrans p) (fun A B => isoOfInt rfl (c A.n B.n))
        (isoOfInt rfl e) connectedId.γ connectedId.γ ∧
      MBTA3 (χ₁ := kχ.hom) (χ₂ := kχ.hom) (potentialTrans p) (fun A B => isoOfInt rfl (c A.n B.n))
        (isoOfInt rfl e) connectedId.δ connectedId.δ ∧
      BraidingCompatible (χ₁ := kχ.hom) (χ₂ := kχ.hom) (potentialTrans p)
        (fun A B => isoOfInt rfl (c A.n B.n)) connectedId.u connectedId.u := by
  refine ⟨fun A B C => hom₂_ext ?_, fun A => hom₂_ext ?_, fun A => hom₂_ext ?_,
    fun A B => hom₂_ext ?_⟩
  · change (0 + ·)^[11] ((0 + ·)^[2] ((0 + ·)^[2] (c A.n B.n) + 0 + 0) + (0 + ·)^[3]
        ((0 + ·)^[2] (c (A.n + B.n) C.n) +
          (0 + (-(p (A.n + (B.n + C.n)) - p (A.n + B.n + C.n)) + 0)))) =
      (0 + ·)^[9] ((0 + ·)^[2] (0 + (0 + ·)^[2] (c B.n C.n) + 0) +
        (0 + ·)^[9] (c A.n (B.n + C.n)))
    simp [h, add_assoc A.n]
  · change (0 + ·)^[2] ((0 + ·)^[2] (c 0 A.n) + (0 + (-(p A.n - p (0 + A.n)) + 0))) =
      0 + (0 + (e + 0) + 0)
    simp [h₀]
  · change (0 + ·)^[5] ((0 + ·)^[2] (c A.n 0) + (0 + (-(p A.n - p (A.n + 0)) + 0))) =
      0 + (0 + (0 + e) + 0)
    simp [h₀, hc A.n 0]
  · change (0 + ·)^[2] (c A.n B.n + (0 + -(p (B.n + A.n) - p (A.n + B.n)))) =
      (0 + ·)^[3] (c B.n A.n + 0)
    simp [hc A.n B.n, add_comm A.n B.n]

/-- `Π` is a modification. In the connected model every two objects are joined by a 1-cell, so `Π`
is determined by its value at one pair of objects: a symmetric monoidal transformation of the
identity with naturality cells `p b - p a`, with `Π_{a,b} = c a b` and with `M = e` exists exactly
when `c a b = e - p 0 + p a + p b - p (a + b)`. -/
theorem exists_symmetricMonoidalTransformation_connected_iff (p : ℤ → ℤ) (c : ℤ → ℤ → ℤ) (e : ℤ) :
    (∃ θ : SymmetricMonoidalTransformation connectedId connectedId,
        (∀ {a b : KObj} (f : a ⟶ b), val (θ.naturality f).hom = p b.n - p a.n) ∧
          (∀ a b, val (θ.tensorMod ⟨a⟩ ⟨b⟩).hom = c a b) ∧ val θ.unitMod.hom = e) ↔
      ∀ a b, c a b = e - p 0 + p a + p b - p (a + b) := by
  constructor
  · rintro ⟨θ, hn, hc, rfl⟩ a b
    have h₂ : (0 + ·)^[2] ((0 + ·)^[2] (val (θ.tensorMod ⟨0⟩ ⟨0⟩).hom) +
        (0 + (val (θ.naturality (kU.lApp ⟨0⟩)).inv + 0))) = 0 + (0 + (val θ.unitMod.hom + 0) + 0) :=
      congrArg val (θ.mbta2 ⟨0⟩)
    have hm : val (θ.tensorMod ⟨a⟩ ⟨b⟩).hom + (0 + ·)^[3] (val (θ.naturality
          (kS.tensorHom (oneCell ⟨0⟩ ⟨a⟩ 0) (oneCell ⟨0⟩ ⟨b⟩ 0))).hom + 0) =
        0 + (0 + (val (θ.naturality (oneCell ⟨0⟩ ⟨a⟩ 0)).hom +
          val (θ.naturality (oneCell ⟨0⟩ ⟨b⟩ 0)).hom + 0) + 0) +
            val (θ.tensorMod ⟨0⟩ ⟨0⟩).hom :=
      congrArg val (θ.tensorMod_naturality (oneCell ⟨0⟩ ⟨a⟩ 0) (oneCell ⟨0⟩ ⟨b⟩ 0))
    rw [hc, val_inv (θ.naturality _), hn] at h₂
    rw [hc, hc, hn, hn, hn] at hm
    change (0 + ·)^[2] (_ + (0 + (-(p 0 - p (0 + 0)) + 0))) = _ at h₂
    change _ + (0 + ·)^[3] (p (a + b) - p (0 + 0) + 0) =
      0 + (0 + (p a - p 0 + (p b - p 0) + 0) + 0) + _ at hm
    simp at hm h₂
    omega
  · intro h
    obtain ⟨h₁, h₂, h₃, h₄⟩ := potentialTrans_axioms p c e
      (fun a b d => by simp only [h, add_assoc]; omega) (fun a => by simp [h])
      fun a b => by rw [h, h, add_comm b]; omega
    exact ⟨{
      toStrongTrans := potentialTrans p
      tensorMod A B := isoOfInt rfl (c A.n B.n)
      tensorMod_naturality {A B A' B'} f g := hom₂_ext (by
        change c A'.n B'.n + (0 + ·)^[3] (p (A'.n + B'.n) - p (A.n + B.n) + 0) =
          0 + (0 + (p A'.n - p A.n + (p B'.n - p B.n) + 0) + 0) + c A.n B.n
        simp [h]
        omega)
      unitMod := isoOfInt rfl e
      mbta1 := h₁
      mbta2 := h₂
      mbta3 := h₃
      bta1 := h₄ }, fun _ => rfl, fun _ _ => rfl, rfl⟩

/-- That `Π` is a modification does not follow from the four axioms. By `potentialTrans_axioms` the
bilinear form `Π_{a,b} = a·b` with `M = 0` satisfies them over the transformation with naturality
cells of value zero; but no symmetric monoidal transformation has these cells, since `Π` would have
one value at all pairs of objects. -/
theorem not_exists_symmetricMonoidalTransformation_mul :
    ¬ ∃ θ : SymmetricMonoidalTransformation connectedId connectedId,
      (∀ {a b : KObj} (f : a ⟶ b), val (θ.naturality f).hom = 0) ∧
        ∀ a b, val (θ.tensorMod ⟨a⟩ ⟨b⟩).hom = a * b := by
  rintro ⟨θ, hn, hc⟩
  have h := (exists_symmetricMonoidalTransformation_connected_iff 0 (· * ·) _).1 ⟨θ, hn, hc, rfl⟩
  exact absurd ((h 1 1).trans (h 0 0).symm) (by decide)

end Connected

section Identity

universe w₁ w₂ v₃ v₄ u₃ u₄

variable (M : SymMonBicat.{w₁, v₃, u₃}) {M' : SymMonBicat.{w₂, v₄, u₄}}

/-- On an arbitrary symmetric monoidal bicategory, with nothing strict or commutative, the
identity data (identity 1-cells for `χ` and `ι`, unit constraints for `ω`, `γ`, `δ`, `u`)
satisfy (HTA1), (HTA2), (BHA1), (BHA2): they are a symmetric monoidal homomorphism. -/
theorem exists_symmetricMonoidalHomomorphism_symId :
    ∃ H : SymmetricMonoidalHomomorphism M M,
      H.toSyllepticMonoidalHomomorphismData = SymBicatId.symId M.symmetric :=
  ⟨{
    __ := SymBicatId.symId M.symmetric
    hta1 := SymBicatId.monoidalId_hta1 M.monoidal
    hta2 := SymBicatId.monoidalId_hta2 M.monoidal
    bha1 := SymBicatId.braidedId_bha1
    bha2 := SymBicatId.braidedId_bha2 M.symmetric }, rfl⟩

/-- Every symmetric monoidal homomorphism between arbitrary symmetric monoidal bicategories has
an identity symmetric monoidal transformation: the identity data satisfy (MBTA1)–(MBTA3). Its
components are identity 1-cells. -/
theorem exists_symmetricMonoidalTransformation_idData (H : SymmetricMonoidalHomomorphism M M') :
    ∃ θ : SymmetricMonoidalTransformation H H,
      θ.toBraidedMonoidalTransformationData =
          SymBicatGeneral.idData (Sm := M.symmetric) (Sm' := M'.symmetric)
            H.toSyllepticMonoidalHomomorphismData ∧
        ∀ a : M, θ.app a = 𝟙 (H.obj a) :=
  ⟨{
    __ := SymBicatGeneral.idData (Sm := M.symmetric) (Sm' := M'.symmetric)
      H.toSyllepticMonoidalHomomorphismData
    mbta1 := SymBicatGeneral.idMTD_mbta1 _
    mbta2 := SymBicatGeneral.idMTD_mbta2 _
    mbta3 := SymBicatGeneral.idMTD_mbta3 _ },
    rfl, fun _ => rfl⟩

/-- Symmetric monoidal transformations between arbitrary symmetric monoidal bicategories compose
(Definition 2.10): the pasted cells satisfy (MBTA1)–(MBTA3) and (BTA1), and the components are the
composites. -/
theorem exists_symmetricMonoidalTransformation_comp {H₁ H₂ H₃ : SymmetricMonoidalHomomorphism M M'}
    (θ : SymmetricMonoidalTransformation H₁ H₂) (θ' : SymmetricMonoidalTransformation H₂ H₃) :
    ∃ τ : SymmetricMonoidalTransformation H₁ H₃, ∀ a : M, τ.app a = θ.app a ≫ θ'.app a :=
  have h := SymBicatGeneral.isMonoidalTransformation_compMTD θ.toMonoidalTransformationData
    θ'.toMonoidalTransformationData ⟨θ.mbta1, θ.mbta2, θ.mbta3⟩ ⟨θ'.mbta1, θ'.mbta2, θ'.mbta3⟩
  ⟨{
    __ := SymBicatGeneral.compData (Sm := M.symmetric) (Sm' := M'.symmetric)
      (H₁ := H₁.toSyllepticMonoidalHomomorphismData)
      (H₂ := H₂.toSyllepticMonoidalHomomorphismData)
      (H₃ := H₃.toSyllepticMonoidalHomomorphismData)
      θ.toBraidedMonoidalTransformationData θ'.toBraidedMonoidalTransformationData
    mbta1 := h.mbta1
    mbta2 := h.mbta2
    mbta3 := h.mbta3 }, fun _ => rfl⟩

end Identity

end CategoryTheory.Bicategory.SymmetricHomomorphismSanity

namespace CategoryTheory.Bicategory.SymmetricMonoidalHomomorphism

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {M : SymMonBicat.{w₁, v₁, u₁}} {M' : SymMonBicat.{w₂, v₂, u₂}}

/-- The cells of a symmetric monoidal transformation satisfy all four axioms of the source,
(MBTA1), (MBTA2), (MBTA3) and (BTA1). -/
theorem _root_.CategoryTheory.Bicategory.SymmetricMonoidalTransformation.axioms
    {H₁ H₂ : SymmetricMonoidalHomomorphism M M'} (θ : SymmetricMonoidalTransformation H₁ H₂) :
    θ.toMonoidalTransformationData.MBTA1 ∧ θ.toMonoidalTransformationData.MBTA2 ∧
      θ.toMonoidalTransformationData.MBTA3 ∧
        TensorComparison.BraidingCompatible θ.toStrongTrans θ.tensorMod H₁.u H₂.u :=
  ⟨θ.mbta1, θ.mbta2, θ.mbta3, θ.bta1⟩

end CategoryTheory.Bicategory.SymmetricMonoidalHomomorphism
