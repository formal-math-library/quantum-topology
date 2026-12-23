import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.HomCongr
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.SetTheory.Cardinal.Finite

universe u v w

namespace MulAction

/-- A Frobenius on a group action: an endomorphism `σ` of the group `P = P(k̄)` and a map `σ` of
the set `M = M(k̄)`, compatible with the action, `σ (p • m) = σ p • σ m`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1.3, p. 136.
Catalogue: nt-def-frobenius-fixed-point-groupoid-x-k. -/
structure FrobeniusData (P : Type u) (M : Type v) [Group P] [MulAction P M] where
  /-- The Frobenius of the group `P(k̄)`. -/
  onGroup : P →* P
  /-- The Frobenius of the set `M(k̄)`. -/
  onSet : M → M
  /-- Compatibility of the two Frobenii with the action. -/
  map_smul (p : P) (m : M) : onSet (p • m) = onGroup p • onSet m

namespace FrobeniusData

variable {P : Type u} {M : Type v} [Group P] [MulAction P M] (F : FrobeniusData P M)

/-- An object of the Frobenius-fixed-point groupoid `X(k)`: a pair `(m, p)` with `p • σ m = m`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1.3, p. 136.
Catalogue: nt-def-frobenius-fixed-point-groupoid-x-k. -/
@[ext]
structure FixedPair where
  /-- The point `m ∈ M(k̄)`. -/
  m : M
  /-- The element `p ∈ P(k̄)` carrying `σ m` back to `m`. -/
  p : P
  /-- The fixed-point condition `p • σ m = m`. -/
  fixed : p • F.onSet m = m

/-- The twisted action `h · (m, p) = (h • m, h p σ(h)⁻¹)` of `P` on the fixed pairs.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1.3, p. 136.
Catalogue: nt-def-frobenius-fixed-point-groupoid-x-k. -/
instance : SMul P F.FixedPair where
  smul h x := ⟨h • x.m, h * x.p * (F.onGroup h)⁻¹, by
    rw [F.map_smul, smul_smul, inv_mul_cancel_right, mul_smul, x.fixed]⟩

/-- The point of `h · (m, p)` is `h • m`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1.3, p. 136.
Catalogue: nt-def-frobenius-fixed-point-groupoid-x-k. -/
@[simp]
theorem smul_m (h : P) (x : F.FixedPair) : (h • x).m = h • x.m := rfl

/-- The group element of `h · (m, p)` is `h p σ(h)⁻¹`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1.3, p. 136.
Catalogue: nt-def-frobenius-fixed-point-groupoid-x-k. -/
@[simp]
theorem smul_p (h : P) (x : F.FixedPair) : (h • x).p = h * x.p * (F.onGroup h)⁻¹ := rfl

/-- The twisted action of `P` on the fixed pairs is an action.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1.3, p. 136.
Catalogue: nt-def-frobenius-fixed-point-groupoid-x-k. -/
instance : MulAction P F.FixedPair where
  one_smul x := FixedPair.ext (one_smul P x.m)
    (by simp only [smul_p, one_mul, map_one, inv_one, mul_one])
  mul_smul a b x := FixedPair.ext (mul_smul a b x.m)
    (by simp only [smul_p, mul_assoc, map_mul, mul_inv_rev])

/-- The Frobenius-fixed-point groupoid `X(k)` of `X = [M/P]`. Its objects are the pairs `(m, p)`
with `p • σ m = m`. A morphism `(m, p) ⟶ (m', p')` is an `h ∈ P` with `h • m = m'` and
`p' = h p σ(h)⁻¹`, and composition is multiplication in `P`. It is implemented as the action
category of `P` acting on the fixed pairs by the twisted action.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1.3, p. 136.
Catalogue: nt-def-frobenius-fixed-point-groupoid-x-k. -/
abbrev FixedPointGroupoid := CategoryTheory.ActionCategory P F.FixedPair

end FrobeniusData

/-- The group `P` as a set on which `P` acts by `σ`-twisted conjugation `h · p = h p σ(h)⁻¹`, for
a group endomorphism `σ` of `P`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1.4, p. 137.
Catalogue: nt-def-weighted-point-count-of-a-groupoid. -/
def TwistedConj {P : Type u} [Group P] (_σ : P →* P) : Type u := P

namespace TwistedConj

variable {P : Type u} [Group P] (σ : P →* P)

/-- The identification of `P` with the set `TwistedConj σ`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1.4, p. 137.
Catalogue: nt-def-weighted-point-count-of-a-groupoid. -/
def of : P ≃ TwistedConj σ := Equiv.refl P

/-- The `σ`-twisted conjugation action `h · p = h p σ(h)⁻¹` of `P` on itself.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1.4, p. 137.
Catalogue: nt-def-weighted-point-count-of-a-groupoid. -/
instance : MulAction P (TwistedConj σ) where
  smul h p := of σ (h * (of σ).symm p * (σ h)⁻¹)
  one_smul p := show 1 * (of σ).symm p * (σ 1)⁻¹ = p by
    simp only [one_mul, map_one, inv_one, mul_one]; rfl
  mul_smul a b p := show a * b * (of σ).symm p * (σ (a * b))⁻¹ =
      a * (b * (of σ).symm p * (σ b)⁻¹) * (σ a)⁻¹ by
    simp only [mul_assoc, map_mul, mul_inv_rev]

/-- Twisted conjugation on `TwistedConj σ` is `h · p = h p σ(h)⁻¹`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1.4, p. 137.
Catalogue: nt-def-weighted-point-count-of-a-groupoid. -/
@[simp]
theorem smul_of (h p : P) : h • of σ p = of σ (h * p * (σ h)⁻¹) := rfl

end TwistedConj

/-- The set of `σ`-conjugacy classes of `P`, the orbits of the twisted conjugation action
`h · p = h p σ(h)⁻¹`. Ngô identifies it with `H¹(k, P)` (and, by Lang's theorem, with
`H¹(k, π₀(P))`); that identification is not made here.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1.4, p. 137.
Catalogue: nt-def-weighted-point-count-of-a-groupoid. -/
abbrev TwistedConjClasses {P : Type u} [Group P] (σ : P →* P) : Type u :=
  orbitRel.Quotient P (TwistedConj σ)

namespace TwistedConjClasses

variable {P : Type u} [Group P] {σ : P →* P}

/-- The pairing `⟨c, κ⟩ = κ p` of a `σ`-conjugacy class `c = [p]` with a `σ`-invariant character
`κ` of `P` (`κ ∘ σ = κ`) into a commutative group. It is well defined because
`κ (h p σ(h)⁻¹) = κ p`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1.4, p. 137.
Catalogue: nt-def-weighted-point-count-of-a-groupoid. -/
def pairing {A : Type w} [CommGroup A] (κ : P →* A) (hκ : κ.comp σ = κ) :
    TwistedConjClasses σ → A :=
  Quotient.lift (fun p => κ ((TwistedConj.of σ).symm p)) (fun _ q hpq => by
    obtain ⟨h, rfl⟩ := mem_orbit_iff.1 (orbitRel_apply.1 hpq)
    have hσ : κ (σ h) = κ h := DFunLike.congr_fun hκ h
    show κ (h * (TwistedConj.of σ).symm q * (σ h)⁻¹) = _
    rw [map_mul, map_mul, map_inv, hσ, mul_right_comm, mul_inv_cancel, one_mul])

end TwistedConjClasses

namespace FrobeniusData

open CategoryTheory

variable {P : Type u} {M : Type v} [Group P] [MulAction P M] (F : FrobeniusData P M)

/-- The class `cl x` of an isomorphism class of `X(k)`: for `x = (m, p)` it is the
`σ`-conjugacy class of `p`. It is well defined because a morphism `h : (m, p) ⟶ (m', p')` has
`p' = h p σ(h)⁻¹`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1.4, p. 137.
Catalogue: nt-def-weighted-point-count-of-a-groupoid. -/
def cl : Quotient (isIsomorphicSetoid F.FixedPointGroupoid) → TwistedConjClasses F.onGroup :=
  Quotient.lift (s := isIsomorphicSetoid F.FixedPointGroupoid)
    (fun x => Quotient.mk _ (TwistedConj.of F.onGroup (ActionCategory.back x).p))
    (fun _ _ h => by
      obtain ⟨e⟩ := h
      exact Quotient.sound (orbitRel_apply.2 (mem_orbit_iff.2
        ⟨e.inv.val, congrArg FixedPair.p e.inv.2⟩)))

end FrobeniusData

end MulAction

namespace CategoryTheory.Groupoid

/-- The groupoid cardinality (mass) `|C| = Σ_{[x]} 1 / |Aut x|`, summed over the isomorphism
classes of `C`. It is `0` for the empty groupoid. Outside the source's finiteness hypotheses it
takes junk values: `0` for infinitely many classes, and `0` contributed by a class with infinite
automorphism group.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1.3, p. 137.
See more: Douglas–Reutter, Fusion 2-categories and a state-sum invariant for 4-manifolds, §1.2.4,
unnumbered (recalled, citing [BHW10]), p. 20.
Catalogue: nt-not-groupoid-cardinality. -/
noncomputable def ratCard (C : Type u) [Groupoid.{v} C] : ℚ :=
  ∑ᶠ c : Quotient (isIsomorphicSetoid C),
    Quotient.lift (s := isIsomorphicSetoid C) (fun x : C => ((Nat.card (x ⟶ x) : ℚ))⁻¹)
      (fun _ _ h => by obtain ⟨e⟩ := h; rw [Nat.card_congr (e.homCongr e)]) c

end CategoryTheory.Groupoid

namespace MulAction.FrobeniusData

open CategoryTheory

variable {P : Type u} {M : Type v} [Group P] [MulAction P M] (F : FrobeniusData P M)

/-- The `κ`-weighted point count `|X(k)|_κ = Σ_{[x]} ⟨cl x, κ⟩ / |Aut x|` of the
Frobenius-fixed-point groupoid. Here `κ : P(k̄) → Kˣ` is a `σ`-invariant character, `cl x` is the
`σ`-conjugacy class of `p` for `x = (m, p)` (`FrobeniusData.cl`), and `⟨cl x, κ⟩ = κ p` is
`TwistedConjClasses.pairing`.
See more: Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1.4, p. 137.
Catalogue: nt-def-weighted-point-count-of-a-groupoid. -/
noncomputable def weightedPointCount {K : Type w} [Field K] (κ : P →* Kˣ)
    (hκ : κ.comp F.onGroup = κ) : K :=
  ∑ᶠ c : Quotient (isIsomorphicSetoid F.FixedPointGroupoid),
    ((TwistedConjClasses.pairing κ hκ (F.cl c) : Kˣ) : K) /
      Quotient.lift (s := isIsomorphicSetoid F.FixedPointGroupoid)
        (fun x : F.FixedPointGroupoid => (Nat.card (x ⟶ x) : K))
        (fun _ _ h => by obtain ⟨e⟩ := h; rw [Nat.card_congr (e.homCongr e)]) c

end MulAction.FrobeniusData
