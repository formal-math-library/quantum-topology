import Mathlib.Algebra.Category.Grp.Adjunctions
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.GroupTheory.Torsion
import Mathlib.RingTheory.Nilpotent.Lemmas

universe u

open CategoryTheory

/-- The subgroup `Ĝm(R) = {x ∈ Rˣ : x − 1 is nilpotent}` of the units of a commutative ring.
See more: lurie-ec2, §2, unnumbered bullet, prose, p. 67.
See more: lurie-elliptic-survey, Example 1.3, p. 5.
See more: rezk-hopkins-miller-notes, Example 3.3, p. 3.
See more: rezk-hopkins-miller-notes, Example 3.3, p. 3.
See more: hazewinkel-formal-groups, Example (1.1.7), p. 2.
Catalogue: ht-def-formal-multiplicative-group. -/
def formalMultiplicativeUnits (R : Type*) [CommRing R] : Subgroup Rˣ where
  carrier := {x | IsNilpotent ((x : R) - 1)}
  one_mem' := by
    show IsNilpotent (((1 : Rˣ) : R) - 1)
    rw [Units.val_one, sub_self]
    exact IsNilpotent.zero
  mul_mem' {x y} hx hy := by
    have h : ((x * y : Rˣ) : R) - 1 = (x : R) * ((y : R) - 1) + ((x : R) - 1) := by
      rw [Units.val_mul]; ring
    show IsNilpotent (((x * y : Rˣ) : R) - 1)
    rw [h, ← mem_nilradical]
    exact add_mem (Ideal.mul_mem_left _ _ (mem_nilradical.2 hy)) (mem_nilradical.2 hx)
  inv_mem' {x} hx := by
    have h : ((x⁻¹ : Rˣ) : R) - 1 = -(((x⁻¹ : Rˣ) : R) * ((x : R) - 1)) := by
      rw [mul_sub, Units.inv_mul]; ring
    show IsNilpotent (((x⁻¹ : Rˣ) : R) - 1)
    rw [h, ← mem_nilradical]
    exact neg_mem (Ideal.mul_mem_left _ _ (mem_nilradical.2 hx))

namespace AlgebraicGeometry

/-- The subfunctor `R ↦ H(R) ⊆ Rˣ` of `Gm` cut out by subgroups `H(R)` of the units
which ring homomorphisms carry into one another.
See more: lurie-ec2, §2, unnumbered bullet, prose, p. 67.
Catalogue: ht-def-formal-multiplicative-group. -/
def unitsSubfunctor (H : ∀ R : CommRingCat.{u}, Subgroup Rˣ)
    (hH : ∀ {R S : CommRingCat.{u}} (f : R ⟶ S) (x : Rˣ),
      x ∈ H R → Units.map f.hom.toMonoidHom x ∈ H S) :
    CommRingCat.{u} ⥤ CommGrpCat.{u} where
  obj R := CommGrpCat.of (H R)
  map f := CommGrpCat.ofHom
    { toFun x := ⟨Units.map f.hom.toMonoidHom x, hH f x x.2⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' x y := Subtype.ext (map_mul _ x.1 y.1) }
  map_id _ := CommGrpCat.ext fun _ => Subtype.ext (Units.ext rfl)
  map_comp _ _ := CommGrpCat.ext fun _ => Subtype.ext (Units.ext rfl)

/-- The formal additive group `Ĝa`, the formal completion of `Ga` at `0`: on a commutative ring
`A` it is the additive group `Ĝa(A) = {x ∈ A : x nilpotent}` (the nilradical), functorial along
ring homomorphisms; it is represented by `Spf ℤ[[t]]`.
See more: lurie-ec2, §1.6.4, unnumbered, prose, p. 63.
See more: lurie-elliptic-survey, Example 1.2, p. 5.
See more: rezk-hopkins-miller-notes, Example 3.2, p. 3.
See more: rezk-hopkins-miller-notes, Example 3.2, p. 3.
See more: hazewinkel-formal-groups, Example (1.1.6), p. 2.
Catalogue: ht-def-formal-additive-group. -/
def formalAdditiveGroup : CommRingCat.{u} ⥤ AddCommGrpCat.{u} where
  obj A := AddCommGrpCat.of (nilradical A)
  map f := AddCommGrpCat.ofHom
    { toFun x := ⟨f.hom x.1, mem_nilradical.2 ((mem_nilradical.1 x.2).map f.hom)⟩
      map_zero' := Subtype.ext (map_zero f.hom)
      map_add' x y := Subtype.ext (map_add f.hom x.1 y.1) }
  map_id _ := AddCommGrpCat.ext fun _ => rfl
  map_comp _ _ := AddCommGrpCat.ext fun _ => rfl

/-- The additive group scheme `Ga = Spec ℤ[t]` (comultiplication `t ↦ t ⊗ 1 + 1 ⊗ t`), as its
functor of points on commutative rings: `Ga(A) = A` under addition.
See more: lurie-ec2, §1.6.4, unnumbered, prose, p. 63.
See more: lurie-elliptic-survey, p. 22, prose (§3.2).
Catalogue: ht-def-additive-group-scheme. -/
def additiveGroupFunctor : CommRingCat.{u} ⥤ AddCommGrpCat.{u} :=
  forget₂ CommRingCat RingCat ⋙ forget₂ RingCat AddCommGrpCat

/-- The multiplicative group scheme `Gm = Spec ℤ[t, t⁻¹]`, as its functor of points on
commutative rings: `Gm(A) = Aˣ`. This is the classical case of the strict multiplicative group
`Gm,S = Spec(S ⊗ Σ^∞_+ ℤ)` over an E∞-ring `S`, for `S` an ordinary commutative ring.
See more: lurie-ec2, §1.6.3, prose, p. 60.
Catalogue: ht-def-multiplicative-group-scheme-units-functor. -/
def multiplicativeGroupFunctor : CommRingCat.{u} ⥤ CommGrpCat.{u} :=
  forget₂ CommRingCat CommMonCat ⋙ CommMonCat.units

/-- The formal multiplicative group `Ĝm ⊆ Gm`: `Ĝm(R) = {x ∈ Rˣ : x − 1 nilpotent}`, a subfunctor
of `Gm` represented by `Spf ℤ[[t − 1]] = lim_m Spec ℤ[t]/(t − 1)^m`.
See more: lurie-ec2, §2, unnumbered bullet, prose, p. 67.
See more: lurie-elliptic-survey, Example 1.3, p. 5.
See more: rezk-hopkins-miller-notes, Example 3.3, p. 3.
See more: rezk-hopkins-miller-notes, Example 3.3, p. 3.
See more: hazewinkel-formal-groups, Example (1.1.7), p. 2.
Catalogue: ht-def-formal-multiplicative-group. -/
def formalMultiplicativeGroup : CommRingCat.{u} ⥤ CommGrpCat.{u} :=
  unitsSubfunctor (fun R => formalMultiplicativeUnits R) fun f x hx => by
    show IsNilpotent (f.hom x.val - 1)
    rw [← map_one f.hom, ← map_sub]
    exact (show IsNilpotent (x.val - 1) from hx).map f.hom

/-- The `p`-divisible multiplicative group `µ_{p^∞} ⊆ Gm` for a prime `p`:
`µ_{p^∞}(R) = {x ∈ Rˣ : x^{p^m} = 1 for m ≫ 0}`, represented by the ind-scheme
`colim_m Spec ℤ[t]/(t^{p^m} − 1)`. The value `µ_{p^∞}(R)` is Mathlib's `p`-primary component
`CommGroup.primaryComponent Rˣ p` of the units (the union of the `rootsOfUnity (p ^ m) R`).
See more: lurie-ec2, §2, unnumbered bullet, prose, p. 67.
See more: milne-adt, §10, prose, before Lemma 10.3, p. 301.
Catalogue: ht-def-p-the-p-divisible-multiplicative-group. -/
def multiplicativePDivisibleGroup (p : ℕ) [Fact p.Prime] : CommRingCat.{u} ⥤ CommGrpCat.{u} :=
  unitsSubfunctor (fun R => CommGroup.primaryComponent Rˣ p) fun f x hx => by
    obtain ⟨m, hm⟩ := hx
    exact ⟨m, by rw [← map_pow, hm, map_one]⟩

end AlgebraicGeometry
