import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Twisted skyscraper categories of a torus

A torus is given by its Lie algebra `V` and its integral lattice `L`. A twisting `τ` is an even
symmetric form on the lattice; a refinement `b` of it defines the line bundle `K` over the square
of the torus.

## Main definitions

* `TwistedSkyscraper.Twisting`, `TwistedSkyscraper.Twisting.Refinement`: twistings and refinements.
* `TwistedSkyscraper.Twisting.Refinement.action`, `TwistedSkyscraper.Twisting.Refinement.fibre`:
  the bundle `K` and its fibres.
* `TwistedSkyscraper.TwistedSkyscraperCategory`: the tensor category `Sky_τ[T]`.
* `TwistedSkyscraper.BraidedSkyscraperCategory`: braided categories of skyscrapers on an abelian
  group with a prescribed self-braiding.
* `TwistedSkyscraper.diagonalLattice`: the lattice inside `V × Λ`, `Λ` the weights.
* `TwistedSkyscraper.CorrespondenceSkyscraperCategory`: the braided category `Sky_τ[C]`.
-/

open CategoryTheory MonoidalCategory Limits

universe u v w w'

namespace TwistedSkyscraper

variable {V : Type w} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]

/-- A twisting of the torus `T = t / Π`, with Lie algebra `t = V` and integral lattice `Π = L`: a
class in `H⁴(BT; ℤ)`, given by the form that corresponds to it.  This is a symmetric bilinear form
on `Π` with integer values and even squares, recorded by its extension to `t`; as `Π` spans `t`,
the form on `Π` determines the extension.  The class is non-degenerate exactly when the extension
is; this is not part of the data.  The field `isLattice` says that `t` is finite-dimensional and
`Π` is a lattice in it: discrete and spanning.

See more: fhlt-tqft-compact-lie-groups p.17
Convention: the torus is given by its Lie algebra `V`, a finite-dimensional real vector space, and its integral lattice `L`; a class in `H⁴(BT; ℤ)` is given by its even symmetric form `⟨·,·⟩` on `L`, recorded as its real bilinear extension to `V`. -/
structure Twisting where
  form : LinearMap.BilinForm ℝ V
  isSymm : form.IsSymm
  integral : ∀ x ∈ L, ∀ y ∈ L, ∃ n : ℤ, form x y = n
  even : ∀ x ∈ L, ∃ n : ℤ, form x x = 2 * n
  isLattice : FiniteDimensional ℝ V ∧ DiscreteTopology L ∧ Submodule.span ℝ (L : Set V) = ⊤

variable {L}

/-- A refinement of the form of a twisting: a bilinear form `B` on the lattice
`Π`, not necessarily symmetric, with integer values and with `B(π, π') + B(π', π) = ⟨π, π'⟩`,
recorded by its extension to `t`.

See more: fhlt-tqft-compact-lie-groups p.19
Convention: `B` is recorded as its real bilinear extension to `V`, which its values on the lattice `L` determine; the symmetrisation identity then holds on all of `V`. -/
structure Twisting.Refinement (τ : Twisting L) where
  toBilin : LinearMap.BilinForm ℝ V
  integral : ∀ x ∈ L, ∀ y ∈ L, ∃ n : ℤ, toBilin x y = n
  symmetrize : ∀ x y, toBilin x y + toBilin y x = τ.form x y

namespace Twisting.Refinement

variable {τ : Twisting L} (b : τ.Refinement)

/-- The scalar `e((B(π, ξ') - B(ξ, π') + B(π, π')) / 2)`, `e(x) = exp (2 π i x)`, by which the
element `g = (π, π')` of `Π × Π` acts on the fibre at `p = (ξ, ξ')`. -/
noncomputable def multiplier (g : L × L) (p : V × V) : ℂ :=
  Complex.exp (Real.pi * Complex.I *
    ((b.toBilin g.1 p.2 - b.toBilin p.1 g.2 + b.toBilin g.1 g.2 : ℝ) : ℂ))

/-- The lift to the trivial line bundle `K` over `t × t` of the translation action of `Π × Π`:
the element `g` multiplies the fibre at `p` by `multiplier g p`.

See more: fhlt-tqft-compact-lie-groups p.19
Convention: the total space of `K` is `(V × V) × ℂ`; the action is an `AddAction` on it. -/
@[instance_reducible] noncomputable def action : AddAction (L × L) ((V × V) × ℂ) where
  vadd g x := (x.1 + ((g.1 : V), (g.2 : V)), b.multiplier g x.1 * x.2)
  zero_vadd x := by
    show (x.1 + (((0 : L × L).1 : V), ((0 : L × L).2 : V)), b.multiplier 0 x.1 * x.2) = x
    simp only [Prod.fst_zero, ZeroMemClass.coe_zero, Prod.snd_zero, Prod.mk_zero_zero, add_zero,
      multiplier, map_zero, LinearMap.zero_apply, sub_zero, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul, Prod.mk.eta]
  add_vadd g h x := by
    refine Prod.ext ?_ ?_
    · show x.1 + _ = x.1 + _ + _
      ext <;> simp only [Prod.fst_add, Submodule.coe_add, Prod.snd_add, add_left_comm, add_comm,
        Prod.mk_add_mk]
    · show b.multiplier (g + h) x.1 * x.2 =
        b.multiplier g (x.1 + ((h.1 : V), (h.2 : V))) * (b.multiplier h x.1 * x.2)
      obtain ⟨n, hn⟩ := b.integral h.1 h.1.2 g.2 g.2.2
      have hn' : ((b.toBilin (h.1 : V) (g.2 : V) : ℝ) : ℂ) = (n : ℂ) := by
        rw [hn]; exact Complex.ofReal_intCast n
      rw [← mul_assoc, multiplier, multiplier, multiplier, ← Complex.exp_add]
      congr 1
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨n, ?_⟩
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, map_add, LinearMap.add_apply]
      push_cast
      linear_combination (2 * (Real.pi : ℂ) * Complex.I) * hn'

/-- The fibre of the quotient line bundle `K → T × T` over the image of a point `p` of `t × t`:
the sections of the trivial bundle over the orbit of `p` that are invariant under the lifted
action, that is the functions `f` on `Π × Π`, `f g` being the value at `p + g`, with
`f (g + h) = multiplier h (p + g) * f g`.  Evaluation at `0` identifies it with `ℂ`.

See more: fhlt-tqft-compact-lie-groups p.19
Convention: a fibre of the quotient bundle is the space of invariant sections over the orbit, indexed by the lattice from the chosen lift `p`; changing the lift shifts the index. -/
def fibre (p : V × V) : Submodule ℂ (L × L → ℂ) where
  carrier := {f | ∀ g h, f (g + h) = b.multiplier h (p + ((g.1 : V), (g.2 : V))) * f g}
  add_mem' {f f'} hf hf' := by
    simp only [Set.mem_ofPred_eq, Pi.add_apply] at hf hf' ⊢
    intro g h; rw [hf g h, hf' g h, mul_add]
  zero_mem' := by
    simp only [Prod.forall, Subtype.forall, Prod.mk_add_mk, AddMemClass.mk_add_mk,
      Set.mem_ofPred_eq, Pi.zero_apply, mul_zero, implies_true]
  smul_mem' c f hf := by
    simp only [Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul] at hf ⊢
    intro g h; rw [hf g h, mul_left_comm]

end Twisting.Refinement

set_option linter.checkUnivs false in
/-- The twisted skyscraper category `Sky_τ[T]` of the torus: a `ℂ`-linear monoidal category with a
simple skyscraper at each point of `T`, every object a finite direct sum of skyscrapers, in which
the morphisms from the skyscraper at `x + y` to the product of those at `x` and `y` are trivialised
by the fibre of the line bundle `K` at each lift, the associativity constraint being that of `K`.

The twisting may be degenerate: neither the bundle `K` nor its cocycle property uses that the
form is non-degenerate. For a non-degenerate twisting this is the category `Sky_τ[T]` of Freed,
Hopkins, Lurie and Teleman.

See more: fhlt-tqft-compact-lie-groups p.22
See more: fhlt-tqft-compact-lie-groups p.22
Convention: generalisation: the twisting may be degenerate, the source's being the case where `τ.form` is non-degenerate; the line bundle is formed with a refinement `b` of the twisting, and another refinement gives an equivalent linear monoidal category. -/
structure TwistedSkyscraperCategory {τ : Twisting L} (b : τ.Refinement) where
  carrier : Type u
  [cat : Category.{v} carrier]
  [preadditive : Preadditive carrier]
  [linear : Linear ℂ carrier]
  [monoidal : MonoidalCategory carrier]
  [monoidalPreadditive : MonoidalPreadditive carrier]
  [monoidalLinear : MonoidalLinear ℂ carrier]
  [biproducts : HasFiniteBiproducts carrier]
  sky : V ⧸ L.toAddSubgroup → carrier
  finrank_endo : ∀ x, Module.finrank ℂ (sky x ⟶ sky x) = 1
  hom_eq_zero : ∀ x y, x ≠ y → ∀ f : sky x ⟶ sky y, f = 0
  generates : ∀ X : carrier, ∃ (n : ℕ) (f : Fin n → V ⧸ L.toAddSubgroup),
    Nonempty (X ≅ ⨁ fun i => sky (f i))
  unit : Nonempty (𝟙_ carrier ≅ sky 0)
  tensor : ∀ x y, Nonempty (sky x ⊗ sky y ≅ sky (x + y))
  mul : ∀ (x y : V ⧸ L.toAddSubgroup) (ξ η : V), (ξ : V ⧸ L.toAddSubgroup) = x →
    (η : V ⧸ L.toAddSubgroup) = y → (sky (x + y) ⟶ sky x ⊗ sky y) ≃ₗ[ℂ] b.fibre (ξ, η)
  mul_translate : ∀ x y (ξ η : V) (g : L × L) hξ hη hξ' hη'
    (φ : sky (x + y) ⟶ sky x ⊗ sky y),
    (mul x y (ξ + g.1) (η + g.2) hξ' hη' φ).1 0 = (mul x y ξ η hξ hη φ).1 g
  mul_assoc : ∀ x y z (ξ η ζ : V) hξ hη hζ hξη hηζ
    (φ₁ : sky (x + y) ⟶ sky x ⊗ sky y) (φ₂ : sky (x + y + z) ⟶ sky (x + y) ⊗ sky z)
    (ψ₁ : sky (y + z) ⟶ sky y ⊗ sky z) (ψ₂ : sky (x + (y + z)) ⟶ sky x ⊗ sky (y + z)),
    (mul x y ξ η hξ hη φ₁).1 0 * (mul (x + y) z (ξ + η) ζ hξη hζ φ₂).1 0 =
      (mul y z η ζ hη hζ ψ₁).1 0 * (mul x (y + z) ξ (η + ζ) hξ hηζ ψ₂).1 0 →
    φ₂ ≫ (φ₁ ▷ sky z) ≫ (α_ _ _ _).hom =
      eqToHom (by rw [add_assoc]) ≫ ψ₂ ≫ (sky x ◁ ψ₁)

attribute [instance] TwistedSkyscraperCategory.cat TwistedSkyscraperCategory.preadditive
  TwistedSkyscraperCategory.linear TwistedSkyscraperCategory.monoidal
  TwistedSkyscraperCategory.monoidalPreadditive TwistedSkyscraperCategory.monoidalLinear
  TwistedSkyscraperCategory.biproducts

noncomputable def liftedBraiding (τ : Twisting L) (ξ η : V) : ℂ :=
  Complex.exp (-(Real.pi * Complex.I * (τ.form ξ η : ℂ)))

set_option linter.checkUnivs false in
/-- A braided skyscraper category on an abelian group `X` with a function `q`: a `ℂ`-linear braided
monoidal category with a simple skyscraper at each point of `X`, every object a finite direct sum
of skyscrapers, the skyscrapers multiplying as the points add, in which the braiding of the
skyscraper at `x` with itself is the scalar `q x`.

This is the braided category of vector bundles on a group that a quadratic function on it
determines, with `q` the diagonal of the braiding. The torus, its bundle `K` and the continuity of
the braiding play no part in it; they are those of `CorrespondenceSkyscraperCategory`, the case
`X = C`, `q = θ`.

See more: fhlt-tqft-compact-lie-groups p.31
See more: fhlt-tqft-compact-lie-groups p.23
Convention: generalisation of `Vect[π₂]` with a circle-valued quadratic form (Rem. 8.3): any abelian group and any complex `q`, the structure existing only if `q 0 = 1`, `q` has no zero and `q (x + x) = q x ^ 4`; the associativity constraint is any one that occurs with such a braiding. -/
structure BraidedSkyscraperCategory (X : Type w') [AddCommGroup X] (q : X → ℂ) where
  carrier : Type u
  [cat : Category.{v} carrier]
  [preadditive : Preadditive carrier]
  [linear : Linear ℂ carrier]
  [monoidal : MonoidalCategory carrier]
  [monoidalPreadditive : MonoidalPreadditive carrier]
  [monoidalLinear : MonoidalLinear ℂ carrier]
  [braided : BraidedCategory carrier]
  [biproducts : HasFiniteBiproducts carrier]
  sky : X → carrier
  finrank_endo : ∀ x, Module.finrank ℂ (sky x ⟶ sky x) = 1
  hom_eq_zero : ∀ x y, x ≠ y → ∀ f : sky x ⟶ sky y, f = 0
  generates : ∀ Y : carrier, ∃ (n : ℕ) (f : Fin n → X),
    Nonempty (Y ≅ ⨁ fun i => sky (f i))
  tensor : ∀ x y, Nonempty (sky x ⊗ sky y ≅ sky (x + y))
  unit : Nonempty (𝟙_ carrier ≅ sky 0)
  selfBraiding : ∀ x, (β_ (sky x) (sky x)).hom = q x • 𝟙 _

attribute [instance] BraidedSkyscraperCategory.cat BraidedSkyscraperCategory.preadditive
  BraidedSkyscraperCategory.linear BraidedSkyscraperCategory.monoidal
  BraidedSkyscraperCategory.monoidalPreadditive BraidedSkyscraperCategory.monoidalLinear
  BraidedSkyscraperCategory.braided BraidedSkyscraperCategory.biproducts





variable (L) in
def weightLattice : AddSubgroup (Module.Dual ℝ V) where
  carrier := {μ | ∀ x ∈ L, ∃ n : ℤ, μ x = n}
  add_mem' {μ ν} hμ hν x hx := by
    obtain ⟨m, hm⟩ := hμ x hx; obtain ⟨n, hn⟩ := hν x hx
    exact ⟨m + n, by simp only [LinearMap.add_apply, hm, hn, Int.cast_add]⟩
  zero_mem' x _ := ⟨0, by simp only [LinearMap.zero_apply, Int.cast_zero]⟩
  neg_mem' {μ} hμ x hx := by
    obtain ⟨m, hm⟩ := hμ x hx
    exact ⟨-m, by simp only [LinearMap.neg_apply, hm, Int.cast_neg]⟩

/-- The lattice `Π` inside `t × Λ`: the pairs `(π, τ(π))`, where `τ(π)` is the weight `⟨π, ·⟩` of
the twisting `τ`.

See more: fhlt-tqft-compact-lie-groups p.23
See more: fhlt-tqft-compact-lie-groups p.24
See more: fhlt-tqft-compact-lie-groups p.22
Convention: stated for every twisting, degenerate or not. -/
def diagonalLattice (τ : Twisting L) : AddSubgroup (V × weightLattice L) :=
  AddMonoidHom.range (L.subtype.toAddMonoidHom.prod (AddMonoidHom.codRestrict
    (τ.form.toAddMonoidHom.comp L.subtype.toAddMonoidHom) (weightLattice L)
    fun π x hx => τ.integral π π.2 x hx))

abbrev CorrespondenceSpace (τ : Twisting L) := (V × weightLattice L) ⧸ diagonalLattice τ

/-- The ribbon function of the correspondence space,
`θ(ξ, λ) = exp (π i (2 λ(ξ) - ⟨ξ, ξ⟩))`, which for a non-degenerate twisting is
`exp (π i (‖τ⁻¹ λ‖² - ‖ξ - τ⁻¹ λ‖²))`. -/
noncomputable def ribbonFunction (τ : Twisting L) (x : CorrespondenceSpace τ) : ℂ :=
  Complex.exp (Real.pi * Complex.I *
    ((2 * ((Quotient.out x).2 : Module.Dual ℝ V) (Quotient.out x).1 -
      τ.form (Quotient.out x).1 (Quotient.out x).1 : ℝ) : ℂ))

/-- The projection `p(ξ, λ) = exp ξ` of the correspondence space to the torus. -/
def toTorus (τ : Twisting L) : CorrespondenceSpace τ →+ V ⧸ L.toAddSubgroup :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' L.toAddSubgroup).comp (AddMonoidHom.fst V _))
    fun _ hp => by
      obtain ⟨π, rfl⟩ := hp
      exact (QuotientAddGroup.eq_zero_iff _).2 π.2

set_option linter.checkUnivs false in
/-- The braided skyscraper category `Sky_τ[C]` of the correspondence space `C = (t × Λ) / Π`: a
braided skyscraper category on `C` with the self-braiding `θ`, whose tensor product is the
convolution twisted by the pull-back along `p : C → T` of the line bundle `K` of the refinement:
the morphisms from the skyscraper at `x + y` to the product of the skyscrapers at `x` and `y` are
trivialised by the fibre of `K` at each lift `(ξ, η)` of `(p x, p y)`, compatibly with the action
of the lattice and with the trivial cocycle structure on `t`.  The braiding is continuous: on
each component `t × {μ}`, `t × {ν}` its coordinate in these trivialisations depends continuously
on the lifts.

See more: fhlt-tqft-compact-lie-groups p.23
See more: fhlt-tqft-compact-lie-groups p.24
See more: fhlt-tqft-compact-lie-groups p.22
See more: fhlt-tqft-compact-lie-groups p.23
Convention: the twisting may be degenerate; `θ` is written `exp (π i (2 λ(ξ) - ⟨ξ, ξ⟩))`, the source's value when it is non-degenerate; `Λ` is discrete, so continuity is asked in the coordinates in `t`. -/
structure CorrespondenceSkyscraperCategory {τ : Twisting L} (b : τ.Refinement) extends
    BraidedSkyscraperCategory.{u, v} (CorrespondenceSpace τ) (ribbonFunction τ) where
  /-- The trivialisations of the pull-back of `K` at the lifts of a pair of points. -/
  mul : ∀ (x y : CorrespondenceSpace τ) (ξ η : V), (ξ : V ⧸ L.toAddSubgroup) = toTorus τ x →
    (η : V ⧸ L.toAddSubgroup) = toTorus τ y →
      (sky (x + y) ⟶ sky x ⊗ sky y) ≃ₗ[ℂ] b.fibre (ξ, η)
  /-- The trivialisations at two lifts differ by the action of the lattice on `K`. -/
  mul_translate : ∀ x y (ξ η : V) (g : L × L) hξ hη hξ' hη'
    (φ : sky (x + y) ⟶ sky x ⊗ sky y),
    (mul x y (ξ + g.1) (η + g.2) hξ' hη' φ).1 0 = (mul x y ξ η hξ hη φ).1 g
  /-- In the trivialisations at lifts the associativity constraint is that of `K`. -/
  mul_assoc : ∀ x y z (ξ η ζ : V) hξ hη hζ hξη hηζ
    (φ₁ : sky (x + y) ⟶ sky x ⊗ sky y) (φ₂ : sky (x + y + z) ⟶ sky (x + y) ⊗ sky z)
    (ψ₁ : sky (y + z) ⟶ sky y ⊗ sky z) (ψ₂ : sky (x + (y + z)) ⟶ sky x ⊗ sky (y + z)),
    (mul x y ξ η hξ hη φ₁).1 0 * (mul (x + y) z (ξ + η) ζ hξη hζ φ₂).1 0 =
      (mul y z η ζ hη hζ ψ₁).1 0 * (mul x (y + z) ξ (η + ζ) hξ hηζ ψ₂).1 0 →
    φ₂ ≫ (φ₁ ▷ sky z) ≫ (α_ _ _ _).hom =
      eqToHom (by rw [add_assoc]) ≫ ψ₂ ≫ (sky x ◁ ψ₁)
  /-- The braiding is continuous in the lifts. -/
  braiding_continuous : ∀ μ ν : weightLattice L, ∃ c : V × V → ℂ, Continuous c ∧
    ∀ (ξ η : V) (φ : sky (QuotientAddGroup.mk (ξ, μ) + QuotientAddGroup.mk (η, ν)) ⟶
      sky (QuotientAddGroup.mk (ξ, μ)) ⊗ sky (QuotientAddGroup.mk (η, ν))),
      (mul (QuotientAddGroup.mk (η, ν)) (QuotientAddGroup.mk (ξ, μ)) η ξ rfl rfl
          (eqToHom (congrArg sky (add_comm _ _)) ≫ φ ≫ (β_ _ _).hom)).1 0 =
        c (ξ, η) * (mul (QuotientAddGroup.mk (ξ, μ)) (QuotientAddGroup.mk (η, ν)) ξ η rfl rfl φ).1 0

variable (L) in
abbrev DualTorus := Module.Dual ℝ V ⧸ weightLattice L

def isogeny (τ : Twisting L) : V ⧸ L.toAddSubgroup →+ DualTorus L :=
  QuotientAddGroup.map _ _ τ.form.toAddMonoidHom fun π hπ x hx => τ.integral π hπ x hx

variable (L) in
abbrev dualTorsion (n : ℕ+) : AddSubgroup (DualTorus L) :=
  AddSubgroup.torsionBy (DualTorus L) n

variable (L) in
abbrev CoveringTorus (n : ℕ+) :=
  V ⧸ L.toAddSubgroup.map (DistribSMul.toAddMonoidHom V (n : ℤ))

variable (L) in
def coveringMap (n : ℕ+) : CoveringTorus L n →+ V ⧸ L.toAddSubgroup :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id V) fun _ ⟨_, hπ, h⟩ =>
    h ▸ L.toAddSubgroup.zsmul_mem hπ _

variable (L) in
abbrev galoisGroup (n : ℕ+) : AddSubgroup (CoveringTorus L n) := (coveringMap L n).ker

abbrev twistedTorsion (τ : Twisting L) (n : ℕ+) : AddSubgroup (V ⧸ L.toAddSubgroup) :=
  (dualTorsion L n).comap (isogeny τ)

abbrev liftedTorsion (τ : Twisting L) (n : ℕ+) : AddSubgroup (CoveringTorus L n) :=
  (twistedTorsion τ n).comap (coveringMap L n)

abbrev LiftedTorsionDual (τ : Twisting L) (n : ℕ+) := liftedTorsion τ n →+ AddCircle (1 : ℝ)

abbrev TwistedTorsionDual (τ : Twisting L) (n : ℕ+) :=
  twistedTorsion τ n →+ AddCircle (1 : ℝ)

variable (L) in
def weightCharacter (μ : weightLattice L) : V ⧸ L.toAddSubgroup →+ AddCircle (1 : ℝ) :=
  QuotientAddGroup.lift _ ((QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))).comp
    (μ : Module.Dual ℝ V).toAddMonoidHom) fun x hx => by
      obtain ⟨k, hk⟩ := μ.2 x hx
      exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).2
        ⟨k, by simp only [zsmul_eq_mul, mul_one, LinearMap.toAddMonoidHom_coe, hk]⟩

def finiteDiagonal (τ : Twisting L) (n : ℕ+) (π : L) :
    liftedTorsion τ n × TwistedTorsionDual τ n :=
  (⟨(π : V), by
      have h : coveringMap L n (π : V) = 0 := (QuotientAddGroup.eq_zero_iff (π : V)).2 π.2
      exact show coveringMap L n (π : V) ∈ twistedTorsion τ n by rw [h]; exact zero_mem _⟩,
    (weightCharacter L ⟨τ.form π, fun x hx => τ.integral π π.2 x hx⟩).comp
      (twistedTorsion τ n).subtype)

abbrev FiniteCorrespondenceSpace (τ : Twisting L) (n : ℕ+) :=
  (liftedTorsion τ n × TwistedTorsionDual τ n) ⧸
    AddSubgroup.closure (Set.range (finiteDiagonal τ n))

noncomputable def finiteRibbonFunction (τ : Twisting L) (n : ℕ+)
    (x : FiniteCorrespondenceSpace τ n) : ℂ :=
  (AddCircle.toCircle
      ((Quotient.out x).2 ⟨coveringMap L n (Quotient.out x).1.1, (Quotient.out x).1.2⟩) : ℂ) *
    Complex.exp (-(Real.pi * Complex.I *
      (τ.form (Quotient.out (Quotient.out x).1.1) (Quotient.out (Quotient.out x).1.1) : ℂ)))

set_option linter.checkUnivs false in
abbrev FiniteCorrespondenceSkyscraperCategory (τ : Twisting L) (n : ℕ+) :=
  BraidedSkyscraperCategory.{u, v} (FiniteCorrespondenceSpace τ n)
    fun x => finiteRibbonFunction τ n x

end TwistedSkyscraper
