/-
Blanchet's special linear skein category with N-valent coupons.
-/
import Canon.Homfly.SkeinCategory
import Canon.Homfly.YoungIdempotent
import Canon.Lemmas.TensorCat.QuotientRibbon
import Canon.TensorCat.AdjoinMorphisms

/-!
# The skein category with `N`-valent coupons

The framed tangles with two kinds of coupons, one where `N` upward strands end and one where
`N` upward strands begin, modulo the framed HOMFLY-PT relations with `v = s⁻ᴺ` and the relation
that a pair of coupons is the quantum antisymmetriser.

* `Homfly.CouponSkeinCategory k N x s`: the category, with its braiding, duals and twist.
* `Homfly.CouponSkeinCategory.obj`, `Homfly.CouponSkeinCategory.twist`.
-/

open CategoryTheory MonoidalCategory TangleB

universe w

noncomputable section

namespace Homfly

variable (k : Type w) [Field k] (N : ℕ)

/-- The row of `N` upward points, the ends of a coupon. -/
abbrev couponPoints : FT := (BraidRep.tensorPow (wordObj k [false]) N).obj

/-- The source of a coupon: `N` upward points for `true`, no point for `false`. -/
def couponSource (b : Bool) : FT := if b then couponPoints k N else FT.of []

/-- The target of a coupon: no point for `true`, `N` upward points for `false`. -/
def couponTarget (b : Bool) : FT := if b then FT.of [] else couponPoints k N

/-- Framed tangles with the two coupons: the coupon `true` has `N` strands going into it, the
coupon `false` has `N` strands coming out of it. -/
abbrev CouponTangle := TensorCat.WithCoupons (couponSource k N) (couponTarget k N)

variable {k N}

/-- An object of the linearised tangles, in the linearised tangles with coupons. -/
abbrev withCouponObj (X : FreeLinear k FT) : FreeLinear k (CouponTangle k N) :=
  ⟨TensorCat.WithCoupons.inclusion.obj X.obj⟩

/-- A combination of tangles as a combination of tangles with coupons, none of which occurs. -/
def ofTangles {X Y : FreeLinear k FT} (f : X ⟶ Y) :
    withCouponObj (N := N) X ⟶ withCouponObj Y :=
  Finsupp.mapDomain (TensorCat.WithCoupons.inclusion.map (X := X.obj) (Y := Y.obj)) f

variable (k N) in
/-- The pair of coupons on `N` upward strands: they all enter the coupon `true`, and `N` strands
leave the coupon `false` above it. -/
def couponPair :
    withCouponObj (N := N) (BraidRep.tensorPow (wordObj k [false]) N) ⟶
      withCouponObj (BraidRep.tensorPow (wordObj k [false]) N) :=
  FreeLinear.single
    (TensorCat.WithCoupons.coupon (dom := couponSource k N) (cod := couponTarget k N) true ≫
      TensorCat.WithCoupons.coupon (dom := couponSource k N) (cod := couponTarget k N) false)

/-- The relations of Blanchet's category for one parameter `q`, with `x = q^(-1/2N)` and
`s = q^(1/2)`: those of the framed HOMFLY-PT skein with `z = s - s⁻¹`, `v = s⁻ᴺ` and `δ = [N]`,
and the two coupon relations.

Convention: `q` enters by its roots `x` and `s`, here any units of a field; on the page they are tied, `x^N = s⁻¹`, which a theorem that needs it asks. The second coupon relation, on downward strands, is the first turned round. Where `[N]! = 0`, a pair of coupons is zero.

See more: andersen-ueno-rt-from-cft p.9 -/
inductive CouponSkeinRelator (x s : kˣ) :
    ∀ {X Y : FreeLinear k (CouponTangle k N)}, (X ⟶ Y) → Prop
  /-- The relations between tangles without coupons. -/
  | tangle {X Y : FreeLinear k FT} {f : X ⟶ Y}
      (h : SkeinRelator x (s ^ N)⁻¹ ((s : k) - (↑s⁻¹ : k)) (QuantumGroup.qInt s N) f) :
      CouponSkeinRelator x s (ofTangles f)
  /-- A pair of coupons on `N` upward strands is the quantum antisymmetriser `g_N`. -/
  | couponPair :
      CouponSkeinRelator x s
        (Homfly.couponPair k N - ofTangles (antisymmetriser x s (wordObj k [false]) N))
  /-- A pair of coupons on `N` downward strands is the quantum antisymmetriser turned round. -/
  | couponPairTurned :
      CouponSkeinRelator x s
        ((Homfly.couponPair k N)ᘁ - (ofTangles (antisymmetriser x s (wordObj k [false]) N))ᘁ)

variable (k N) in
/-- The tensor ideal of the relations. -/
def couponSkeinIdeal (x s : kˣ) : TensorIdeal k (FreeLinear k (CouponTangle k N)) :=
  TensorIdeal.generate fun _ _ => {f | CouponSkeinRelator x s f}

variable (k N) in
/-- Blanchet's skein category `H` for `SU(N)` and one parameter `q`, given by `x = q^(-1/2N)` and
`s = q^(1/2)` in the field `k`, so that `x^N = s⁻¹`.  The relations make sense for any two units.
An object is a sign word, standing for a row of framed points, each with a sign.  A morphism is a
linear combination of framed oriented tangles that may contain coupons at which exactly `N`
strands end, either all oriented into the coupon or all out of it, up to isotopy, taken modulo

* `x⁻¹ L₊ - x L₋ = (s - s⁻¹) L₀`, a positive kink is `x sᴺ` times the strand and a trivial circle
  is `[N] = (sᴺ - s⁻ᴺ)/(s - s⁻¹)` times the empty tangle: the framed HOMFLY-PT relations with
  `v = s⁻ᴺ`;
* a coupon that `N` upward strands enter followed by one that they leave is the quantum
  antisymmetriser `g_N`, which so factors through the empty object;
* the same relation turned round, so on `N` downward strands.

These tangles with coupons are exactly the framed oriented ribbon graphs in the cube with such
coupons, up to deformation (`Homfly.CouponSkeinCategory.cubeGraphMorphism_eq_iff`,
`Homfly.CouponSkeinCategory.cubeGraphMorphism_surjective`).

Convention: x, s are any units of a field; on the page s = q^(1/2), x = q^(-1/2N), so x^N = s⁻¹, which the theorems ask. The second coupon relation is the first turned round by duality. Points are sign words; isotopy is Turaev's algebraic one, free coupons on framed tangles.

See more: andersen-ueno-rt-from-cft p.10
See more: blanchet-hecke-algebras-modular p.12
See more: andersen-ueno-rt-from-cft p.9 -/
def CouponSkeinCategory (x s : kˣ) : LinearMonoidalCat.{w, w, 0} k :=
  (couponSkeinIdeal k N x s).Quotient

namespace CouponSkeinCategory

variable (x s : kˣ)

/-- The braiding of the skein category with coupons: the class of the braiding of tangles.

See more: andersen-ueno-rt-from-cft p.10 -/
instance braidedCategory : BraidedCategory (CouponSkeinCategory k N x s) :=
  inferInstanceAs (BraidedCategory (couponSkeinIdeal k N x s).Quotient)

/-- The duals of the skein category with coupons: reversed words of opposite signs, with nested
caps and cups.

See more: andersen-ueno-rt-from-cft p.10 -/
instance rightRigidCategory : RightRigidCategory (CouponSkeinCategory k N x s) :=
  (couponSkeinIdeal k N x s).quotientRightRigid

/-- A sign word as an object of the skein category with coupons.

See more: andersen-ueno-rt-from-cft p.10 -/
def obj (u : List Bool) : CouponSkeinCategory k N x s :=
  (couponSkeinIdeal k N x s).quotientFunctor.obj (withCouponObj (wordObj k u))

/-- The twist: on every word the class of the full positive turn of all its strands.

See more: andersen-ueno-rt-from-cft p.10 -/
def twist : 𝟭 (CouponSkeinCategory k N x s) ≅ 𝟭 (CouponSkeinCategory k N x s) :=
  TensorIdeal.Quotient.natIsoId (couponSkeinIdeal k N x s)
    (FreeLinear.twist TensorCat.WithCoupons.twist)

/-- The twist is a ribbon structure. -/
theorem isRibbon_twist : TensorCat.IsRibbon (twist (k := k) (N := N) x s) :=
  (FreeLinear.isRibbon_twist TensorCat.WithCoupons.isRibbon_twist).quotient _

/-- The twist is balanced with the braiding. -/
theorem isTwist_twist : TensorCat.IsTwist (twist (k := k) (N := N) x s) :=
  (isRibbon_twist x s).1

end CouponSkeinCategory

end Homfly

end
