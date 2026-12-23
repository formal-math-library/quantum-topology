import Mathlib.Analysis.Complex.Circle
import Mathlib.GroupTheory.GroupExtension.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.DeriveFintype

/-!
# Symmetry classes of free fermions

The Altland–Zirnbauer symmetry classes in the formulation by twisted extensions: the Klein
four-group of time reversal, particle-hole conjugation and their product, twisted extensions of a
group by the circle, and the ten Cartan labels with the data attached to each.
-/

noncomputable section

namespace AltlandZirnbauer

/-- The Klein four-group of symmetry types: an element records whether it is antiunitary (first
sign `-1`) and whether it anticommutes with the Hamiltonian (second sign `-1`).

See more: Freed–Moore, Twisted equivariant matter, Section 6 (the group of T, C and TC)
-/
abbrev KleinGroup : Type := ℤˣ × ℤˣ

/-- The homomorphism `φ`: `-1` on the antiunitary elements.

See more: Freed–Moore, Twisted equivariant matter, Section 6 (the group of T, C and TC)
-/
abbrev antiunitarySign : KleinGroup →* ℤˣ := MonoidHom.fst ℤˣ ℤˣ

/-- The homomorphism `c`: `-1` on the elements that anticommute with the Hamiltonian.

See more: Freed–Moore, Twisted equivariant matter, Section 6 (the group of T, C and TC)
-/
abbrev hamiltonianSign : KleinGroup →* ℤˣ := MonoidHom.snd ℤˣ ℤˣ

/-- Time reversal `T`: antiunitary, commuting with the Hamiltonian.

See more: Freed–Moore, Twisted equivariant matter, Section 6 (the group of T, C and TC)
-/
def timeReversal : KleinGroup := (-1, 1)

/-- Particle-hole conjugation `C`: antiunitary, anticommuting with the Hamiltonian.

See more: Freed–Moore, Twisted equivariant matter, Section 6 (the group of T, C and TC)
-/
def particleHole : KleinGroup := (-1, -1)

/-- The chiral symmetry `S = TC`: unitary, anticommuting with the Hamiltonian.

See more: Freed–Moore, Twisted equivariant matter, Section 6 (the group of T, C and TC)
-/
def chiral : KleinGroup := (1, -1)

/-- The action of a sign on the circle: trivial for `1`, complex conjugation (which is inversion)
for `-1`. -/
def signAct (s : ℤˣ) (z : Circle) : Circle := z ^ (s : ℤ)

/-- The two real points of the circle. -/
def signCircle : ℤˣ →* Circle where
  toFun s := if s = 1 then 1 else -1
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;>
      simp

/-- A `φ`-twisted extension of a group `A` by the circle: a group extension
`1 → U(1) → A^τ → A → 1` in which an element over `g` acts on the circle by conjugation as the
identity if `φ g = 1` and as complex conjugation if `φ g = -1`. The groups are abstract groups;
no topology is put on `A^τ`.

See more: Freed–Moore, Twisted equivariant matter, Definition 1.7
See more: freed-hopkins-reflection-positivity-invertible-phases p.79
-/
structure TwistedExtension {A : Type*} [Group A] (φ : A →* ℤˣ) where
  /-- The extended group `A^τ`. -/
  carrier : Type
  /-- Its group structure. -/
  [group : Group carrier]
  /-- The short exact sequence. -/
  ext : GroupExtension Circle carrier A
  /-- Conjugation by an element over `g` acts on the circle through the sign `φ g`. -/
  conj_inl : ∀ (e : carrier) (z : Circle),
    e * ext.inl z * e⁻¹ = ext.inl (signAct (φ (ext.rightHom e)) z)

instance {A : Type*} [Group A] {φ : A →* ℤˣ} (τ : TwistedExtension φ) : Group τ.carrier :=
  τ.group

namespace TwistedExtension

variable {A : Type*} [Group A] {φ : A →* ℤˣ}

/-- Two twisted extensions are isomorphic if an isomorphism of the extended groups is the identity
on the circle and commutes with the projections to the base.

See more: standard textbooks
-/
def Iso (τ τ' : TwistedExtension φ) : Prop := Nonempty (τ.ext.Equiv τ'.ext)

/-- Isomorphism of twisted extensions as an equivalence relation. -/
instance isoSetoid (φ : A →* ℤˣ) : Setoid (TwistedExtension φ) where
  r := Iso
  iseqv := ⟨fun _ => ⟨.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩

/-- Every lift of `g` to the extended group has square `ε`, a sign regarded as a point of the
circle.

See more: standard textbooks
-/
def HasLiftSquare (τ : TwistedExtension φ) (g : A) (ε : ℤˣ) : Prop :=
  ∀ e : τ.carrier, τ.ext.rightHom e = g → e * e = τ.ext.inl (signCircle ε)

end TwistedExtension

/-- The restriction of `φ` to a subgroup of the Klein four-group.

See more: Freed–Moore, Twisted equivariant matter, Section 6 (the group of T, C and TC)
-/
abbrev restrictedSign (A : Subgroup KleinGroup) : A →* ℤˣ := antiunitarySign.comp A.subtype

/-- A free-fermion symmetry class: a subgroup `A` of the Klein four-group of `T`, `C`, `S`
together with an isomorphism class of `φ`-twisted extensions of `A` by the circle.

See more: freed-hopkins-reflection-positivity-invertible-phases p.79
Convention: the condensed-matter formulation by twisted extensions of subgroups of {1, T, C, S} is used in place of the relativistic symmetry groups of the page.
-/
def SymmetryClass : Type 1 :=
  Σ A : Subgroup KleinGroup, Quotient (TwistedExtension.isoSetoid (restrictedSign A))

/-- The symmetry class of a twisted extension of a subgroup.

See more: Freed–Moore, Twisted equivariant matter, Section 6 (the group of T, C and TC)
-/
def SymmetryClass.mk (A : Subgroup KleinGroup) (τ : TwistedExtension (restrictedSign A)) :
    SymmetryClass :=
  ⟨A, Quotient.mk _ τ⟩

/-- The Cartan labels of the eight real classes.

See more: freed-hopkins-reflection-positivity-invertible-phases p.79
-/
inductive RealLabel
  | AI | BDI | D | DIII | AII | CII | C | CI
  deriving DecidableEq

instance : Fintype RealLabel := Fintype.ofEquiv _ (proxy_equiv% RealLabel)

/-- The ten Cartan labels of the Altland–Zirnbauer classes: the two complex ones A and AIII and
the eight real ones AI, BDI, D, DIII, AII, CII, C, CI.

See more: freed-hopkins-reflection-positivity-invertible-phases p.79
-/
inductive CartanLabel
  | A | AIII | real (r : RealLabel)
  deriving DecidableEq, Fintype

namespace CartanLabel

/-- The square of time reversal in a class, where time reversal is present.

See more: freed-hopkins-reflection-positivity-invertible-phases p.79
Convention: the presence and square of time reversal are those of the condensed-matter literature, so AIII has no time reversal.
-/
def timeReversalSquare : CartanLabel → Option ℤˣ
  | .real .AI | .real .BDI | .real .CI => some 1
  | .real .AII | .real .DIII | .real .CII => some (-1)
  | _ => none

/-- The square of particle-hole conjugation in a class, where it is present.

See more: freed-hopkins-reflection-positivity-invertible-phases p.79
-/
def particleHoleSquare : CartanLabel → Option ℤˣ
  | .real .D | .real .BDI | .real .DIII => some 1
  | .real .C | .real .CI | .real .CII => some (-1)
  | _ => none

/-- The subgroup of symmetries present in a class.

See more: freed-hopkins-reflection-positivity-invertible-phases p.79
Convention: the class AIII consists of the chiral symmetry alone, as in the condensed-matter literature.
-/
def symmetries : CartanLabel → Subgroup KleinGroup
  | .A => ⊥
  | .AIII => Subgroup.zpowers chiral
  | .real .AI | .real .AII => Subgroup.zpowers timeReversal
  | .real .D | .real .C => Subgroup.zpowers particleHole
  | _ => ⊤

/-- Kitaev's Clifford index `q` of a class: `q = p + 2` for `p` negative Clifford symmetries, and
`p` is `0` for superconductors without symmetry (D), `1` for those with time reversal (DIII) and
`2` for insulators with time reversal (AII), so these have `2`, `3`, `4`; the class BDI, with one
positive generator (`p = -1`), has `1`.  Continued in this order it is taken modulo `8` on AI, BDI,
D, DIII, AII, CII, C, CI and modulo `2` on A, AIII; the phases in dimension `d` are governed by
`q - d`.

See more: kitaev-periodic-table-topological p.14
See more: kitaev-periodic-table-topological p.10
See more: kitaev-periodic-table-topological p.9
Convention: q (= p + 2) as on these pages (p: three symmetry types on p.9; q = 1 for T² = 1 on p.14), extended to ten labels in Bott's order from AI = 0. The type of Freed–Hopkins, 2 − q, is another index and not meant.
-/
def degree : CartanLabel → ZMod 8 ⊕ ZMod 2
  | .real .AI => .inl 0
  | .real .BDI => .inl 1
  | .real .D => .inl 2
  | .real .DIII => .inl 3
  | .real .AII => .inl 4
  | .real .CII => .inl 5
  | .real .C => .inl 6
  | .A => .inr 0
  | .AIII => .inr 1
  | _ => .inl 7

/-- The pair of a subgroup and a twisted extension has label `L`: the subgroup is the one of `L`
and the lifts of `T` and `C`, where present, square to the signs of `L`.

See more: freed-hopkins-reflection-positivity-invertible-phases p.79
-/
def Describes (L : CartanLabel) (A : Subgroup KleinGroup)
    (τ : TwistedExtension (restrictedSign A)) : Prop :=
  A = L.symmetries ∧
    (∀ g : A, ∀ ε ∈ L.timeReversalSquare, (g : KleinGroup) = timeReversal →
      τ.HasLiftSquare g ε) ∧
    ∀ g : A, ∀ ε ∈ L.particleHoleSquare, (g : KleinGroup) = particleHole →
      τ.HasLiftSquare g ε

end CartanLabel

end AltlandZirnbauer
