import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-- A bicharacter on an abelian group `E` with values in a commutative monoid `M` (the source's
`k×`): a map `b : E × E → M` multiplicative in each variable, `b(x + x', y) = b(x, y) b(x', y)` and
`b(x, y + y') = b(x, y) b(x, y')`. It is stored curried, as an additive character of `E` with values
in the character group `E* = AddChar E M`, so `⇑b : E → E*` is the homomorphism `b̂ : x ↦ b(x, ·)`
obtained by acting on the first argument.
See more: Etingof, Nikshych, Ostrik, *Fusion categories and homotopy theory*, §2.4, unnumbered, p. 7.
Catalogue: rt-def-bicharacter. -/
abbrev Bicharacter (E M : Type*) [AddCommGroup E] [CommMonoid M] : Type _ :=
  AddChar E (AddChar E M)

namespace Bicharacter

variable {E M : Type*} [AddCommGroup E] [CommMonoid M] (b : Bicharacter E M)

/-- A bicharacter `b` is symmetric (an inner product, a symmetric bilinear form) if
`b(x, y) = b(y, x)` for all `x, y`.
See more: Etingof, Nikshych, Ostrik, *Fusion categories and homotopy theory*, §2.4, unnumbered, p. 7.
Catalogue: rt-def-symmetric-bicharacter. -/
def IsSymmetric : Prop := ∀ x y : E, b x y = b y x

/-- A bicharacter `b` is skew-symmetric (a skew-symmetric bilinear form) if `b(x, x) = 1` for all
`x`, i.e. it is alternating.
See more: Etingof, Nikshych, Ostrik, *Fusion categories and homotopy theory*, §2.4, unnumbered, p. 7.
Catalogue: rt-def-skew-symmetric-bicharacter. -/
def IsSkewSymmetric : Prop := ∀ x : E, b x x = 1

/-- A bicharacter `b` is *nondegenerate* when the map `b` is bijective.
See more: Etingof, Nikshych, Ostrik, *Fusion categories and homotopy theory*, §2.4, unnumbered, p. 7.
Catalogue: rt-def-nondegenerate-bicharacter. -/
def Nondegenerate : Prop := Function.Bijective b

/-- Given subgroups `L₁, L₂` on which `b` is trivial (`b`-isotropic), the bicharacter `c` on
`L₁ + L₂` with `c(x, y) = b(x, y₂)`, where `y = y₁ + y₂` with `yᵢ ∈ Lᵢ`; the value does not depend
on the decomposition, and `c(x, y) = b(x₁, y₂)`. The source's `c` is its restriction to
`A = (L₁ + L₂) ∩ L₃`, for `b` the bicharacter of a metric group and `Lᵢ` Lagrangian.
See more: Etingof, Nikshych, Ostrik, *Fusion categories and homotopy theory*, p. 10, unnumbered (in
the proof of Proposition 2.4).
Catalogue: rt-con-bicharacter-built-decomposition-two-lagrangian-subgroups. -/
noncomputable def decompPairing (L₁ L₂ : AddSubgroup E) (h₁ : ∀ x ∈ L₁, ∀ y ∈ L₁, b x y = 1)
    (h₂ : ∀ x ∈ L₂, ∀ y ∈ L₂, b x y = 1) : Bicharacter (L₁ ⊔ L₂ : AddSubgroup E) M :=
  have indep : ∀ x ∈ L₁ ⊔ L₂, ∀ u z u' z' : E, u ∈ L₁ → z ∈ L₂ → u' ∈ L₁ → z' ∈ L₂ →
      u + z = u' + z' → b x z = b x z' := by
    intro x hx u z u' z' hu hz hu' hz' h
    have hl : z - z' = u' - u := by rw [sub_eq_sub_iff_add_eq_add, add_comm, h]
    have key : b x (z - z') = 1 := by
      obtain ⟨s, hs, t, ht, rfl⟩ := AddSubgroup.mem_sup.1 hx
      rw [AddChar.map_add_eq_mul, AddChar.mul_apply, h₁ s hs _ (hl ▸ L₁.sub_mem hu' hu),
        h₂ t ht _ (L₂.sub_mem hz hz'), one_mul]
    rw [← sub_add_cancel z z', AddChar.map_add_eq_mul, key, one_mul]
  { toFun := fun x =>
      { toFun := fun y => b x (AddSubgroup.mem_sup.1 y.2).choose_spec.2.choose
        map_zero_eq_one' := by
          have hs := (AddSubgroup.mem_sup.1 (0 : ↥(L₁ ⊔ L₂)).2).choose_spec
          exact (indep x x.2 _ _ 0 0 hs.1 hs.2.choose_spec.1 (zero_mem _) (zero_mem _)
            (hs.2.choose_spec.2.trans (add_zero 0).symm)).trans (AddChar.map_zero_eq_one _)
        map_add_eq_mul' := fun y y' => by
          have h₀ := (AddSubgroup.mem_sup.1 (y + y').2).choose_spec
          have k₁ := (AddSubgroup.mem_sup.1 y.2).choose_spec
          have k₂ := (AddSubgroup.mem_sup.1 y'.2).choose_spec
          refine (indep x x.2 _ _ _ _ h₀.1 h₀.2.choose_spec.1 (L₁.add_mem k₁.1 k₂.1)
            (L₂.add_mem k₁.2.choose_spec.1 k₂.2.choose_spec.1) ?_).trans
            (AddChar.map_add_eq_mul _ _ _)
          rw [h₀.2.choose_spec.2, add_add_add_comm, k₁.2.choose_spec.2, k₂.2.choose_spec.2]
          rfl }
    map_zero_eq_one' := by
      ext y
      simp only [ZeroMemClass.coe_zero, AddChar.map_zero_eq_one, AddChar.one_apply, AddChar.coe_mk]
    map_add_eq_mul' := fun x x' => by
      ext y
      simp only [AddSubgroup.coe_add, AddChar.map_add_eq_mul, AddChar.mul_apply, AddChar.coe_mk] }

end Bicharacter

/-- The set `C(A)` of pairs `(H, ψ)` with `H ≤ A` a subgroup and `ψ` a skew-symmetric bicharacter
of `H`.
See more: Etingof, Nikshych, Ostrik, *Fusion categories and homotopy theory*, §10.2, unnumbered,
p. 57.
Catalogue: rt-def-set-c-subgroups-skew-symmetric-bicharacter. -/
abbrev SkewBicharacterPair (A M : Type*) [AddCommGroup A] [CommMonoid M] : Type _ :=
  Σ H : AddSubgroup A, {ψ : Bicharacter H M // ψ.IsSkewSymmetric}

namespace AddSubgroup

/-- The annihilator `B^⊥ ≤ A*` of a subgroup `B ≤ A`: the characters of `A` trivial on `B`. (Not
the orthogonal complement of `B` in `A` for a bicharacter, which the source writes alike.)
See more: Etingof, Nikshych, Ostrik, *Fusion categories and homotopy theory*, p. 21, unnumbered
(notation preceding Proposition 3.19).
Catalogue: rt-not-annihilator-subgroup. -/
def dualAnnihilator {A : Type*} [AddCommGroup A] (M : Type*) [CommMonoid M] (B : AddSubgroup A) :
    Subgroup (AddChar A M) where
  carrier := {χ | ∀ a ∈ B, χ a = 1}
  one_mem' := by intro a _; exact AddChar.one_apply a
  mul_mem' := by
    intro χ ψ hχ hψ a ha
    rw [AddChar.mul_apply, hχ a ha, hψ a ha, one_mul]
  inv_mem' := by
    intro χ hχ a ha
    rw [AddChar.inv_apply, hχ (-a) (B.neg_mem ha)]

end AddSubgroup

namespace AddChar

variable (A M : Type*) [AddCommGroup A] [CommMonoid M]

/-- The hyperbolic quadratic form on `A ⊕ A*`, `q(a, f) = f(a)`; here `A* = AddChar A M`, written
additively as a factor of the product. With its bicharacter `((a, f), (a', f')) ↦ f(a') f'(a)` it
is a metric group when `|A*| = |A|` (e.g. `M = k×`, `k` algebraically closed of characteristic
prime to `|A|`).
See more: Etingof, Nikshych, Ostrik, *Fusion categories and homotopy theory*, §2.4, unnumbered, p. 8.
Catalogue: rt-con-hyperbolic-quadratic-form. -/
def hyperbolicForm (p : A × AddChar A M) : M := p.2 p.1

/-- The split orthogonal group `O(A ⊕ A*)`: the automorphisms of `A ⊕ A*` preserving the
hyperbolic form. (Mathlib writes the group law of `AddAut` additively, as composition.)
See more: Etingof, Nikshych, Ostrik, *Fusion categories and homotopy theory*, §2.4, unnumbered, p. 8.
Catalogue: rt-con-hyperbolic-quadratic-form. -/
def hyperbolicOrthogonalGroup : AddSubgroup (AddAut (A × AddChar A M)) where
  carrier := {φ | ∀ p, hyperbolicForm A M (φ p) = hyperbolicForm A M p}
  zero_mem' := by intro p; rfl
  add_mem' := by
    intro φ ψ hφ hψ p
    rw [AddAut.add_apply, hφ (ψ p), hψ p]
  neg_mem' := by
    intro φ hφ p
    rw [← hφ ((-φ) p), AddAut.apply_neg_self]

end AddChar

/-- The group `ℚ×_{>0}/(ℚ×_{>0})²` of square classes of positive rationals, the value group of the
distance between Lagrangian subgroups.
See more: Etingof, Nikshych, Ostrik, *Fusion categories and homotopy theory*, §2.6, unnumbered.
Catalogue: rt-con-distance-between-two-lagrangian-subgroups-metric-group. -/
abbrev NNRat.SquareClass : Type := (ℚ≥0)ˣ ⧸ (powMonoidHom 2 : (ℚ≥0)ˣ →* (ℚ≥0)ˣ).range

/-- The distance `d(L₁, L₂)`: the square class of `|L₁| / |L₁ ∩ L₂|`. For Lagrangian subgroups of a
metric group `M` this integer equals `|L₂| / |L₁ ∩ L₂| = |M|^{1/2} / |L₁ ∩ L₂|`; here it is defined
for any two subgroups of a finite group.
See more: Etingof, Nikshych, Ostrik, *Fusion categories and homotopy theory*, §2.6, unnumbered.
Catalogue: rt-con-distance-between-two-lagrangian-subgroups-metric-group. -/
noncomputable def AddSubgroup.lagrangianDistance {E : Type*} [AddGroup E] [Finite E]
    (L₁ L₂ : AddSubgroup E) : NNRat.SquareClass :=
  QuotientGroup.mk (Units.mk0 ((Nat.card L₁ : ℚ≥0) / Nat.card ↥(L₁ ⊓ L₂))
    (div_ne_zero (Nat.cast_ne_zero.2 Nat.card_pos.ne') (Nat.cast_ne_zero.2 Nat.card_pos.ne')))
