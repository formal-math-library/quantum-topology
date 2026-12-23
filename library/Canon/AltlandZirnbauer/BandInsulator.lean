import Canon.KTheory.TwistedBundle
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Band insulators with symmetry

Symmetry groups containing a lattice of translations, the Brillouin torus, gapped systems of
finite rank in their Bloch description, and the groups of their topological phases.
-/

noncomputable section

open KTheory MeasureTheory
open scoped InnerProductSpace

namespace AltlandZirnbauer

/-- The symmetry data of a band insulator in dimension `d`: a group with homomorphisms `φ` and
`c` to the signs, a normal subgroup of finite index isomorphic to `ℤ^d` on which both are
trivial, a `φ`-twisted extension, and a splitting over that subgroup that conjugation respects. The
last condition costs nothing: all such data with a non-zero bundle of Bloch states on which the
extended group acts are a lattice symmetry
(`AltlandZirnbauer.exists_latticeSymmetry_of_mulAction`). Without a bundle it can fail
(`AltlandZirnbauer.exists_isometry_conj_section_ne`).

See more: Freed–Moore, Twisted equivariant matter, Hypothesis 10.4
Convention: the splitting over the translations commutes with conjugation, without which the representation does not cover the stated action on the Brillouin torus and the theorem is false.
-/
structure LatticeSymmetry (d : ℕ) where
  /-- The symmetry group. -/
  sym : Type
  /-- Its group structure. -/
  [group : Group sym]
  /-- The sign `φ`. -/
  antiunitary : sym →* ℤˣ
  /-- The sign `c`. -/
  hamiltonian : sym →* ℤˣ
  /-- The translations. -/
  translations : Subgroup sym
  /-- They form a normal subgroup. -/
  normal : translations.Normal
  /-- They have finite index. -/
  finiteIndex : translations.FiniteIndex
  /-- They form a free abelian group of rank `d`. -/
  basis : Multiplicative (Fin d → ℤ) ≃* translations
  /-- `φ` is trivial on translations. -/
  antiunitary_translation : ∀ n ∈ translations, antiunitary n = 1
  /-- `c` is trivial on translations. -/
  hamiltonian_translation : ∀ n ∈ translations, hamiltonian n = 1
  /-- The twisted extension. -/
  extension : TwistedExtension antiunitary
  /-- The splitting over the translations. -/
  splitting : translations →* extension.carrier
  /-- It is a section. -/
  rightHom_splitting : ∀ n, extension.ext.rightHom (splitting n) = n
  /-- Conjugation respects the splitting. -/
  conj_splitting : ∀ (e : extension.carrier) (n : translations),
    e * splitting n * e⁻¹ = splitting ⟨extension.ext.rightHom e * n * (extension.ext.rightHom e)⁻¹,
      normal.conj_mem n n.2 (extension.ext.rightHom e)⟩

instance {d : ℕ} (σ : LatticeSymmetry d) : Group σ.sym := σ.group

/-- The Brillouin torus of a group of translations: its characters with values in the circle,
with the topology of pointwise convergence.  It is the Pontryagin dual of the discrete group:
`AltlandZirnbauer.BrillouinTorus.exists_homeomorph_pontryaginDual`.  For a lattice in a real vector
space it is the space of momenta modulo the reciprocal lattice, the momentum `k` being the character
with the values `exp(i k(n))` (`AltlandZirnbauer.BrillouinTorus.exists_homeomorph_momentum`).

See more: standard textbooks
-/
def BrillouinTorus (N : Type) [Group N] : Type := N →* Circle

namespace BrillouinTorus

variable {N : Type} [Group N]

instance : FunLike (BrillouinTorus N) N Circle :=
  inferInstanceAs (FunLike (N →* Circle) N Circle)

instance : TopologicalSpace (BrillouinTorus N) :=
  TopologicalSpace.induced (fun χ : BrillouinTorus N => (χ : N → Circle)) inferInstance

/-- The value at an element is continuous in the character. -/
theorem continuous_value (n : N) : Continuous fun χ : BrillouinTorus N => χ n :=
  (continuous_apply n).comp continuous_induced_dom

/-- The value of a character at an element, as a continuous function of the character. -/
def eval (n : N) : C(BrillouinTorus N, Circle) :=
  ⟨fun χ => χ n, continuous_value n⟩

/-- A map of the torus to itself whose values are fixed powers of values of its argument is
continuous. -/
theorem continuous_of_apply_eq_zpow {F : BrillouinTorus N → BrillouinTorus N} (φ : N → N) (e : ℤ)
    (h : ∀ χ n, F χ n = χ (φ n) ^ e) : Continuous F :=
  continuous_induced_rng.2 <| continuous_pi fun n =>
    ((eval (φ n)).continuous.zpow e).congr fun χ => (h χ n).symm

/-- A character of the translations given by angles: the `j`-th basis vector goes to
`exp (2π i k j)`. -/
def ofAngles {d : ℕ} (b : Multiplicative (Fin d → ℤ) ≃* N) (k : Fin d → ℝ) : BrillouinTorus N :=
  { toFun := fun n => Circle.exp (2 * Real.pi * ∑ j, k j * ((b.symm n).toAdd j : ℝ))
    map_one' := by simp
    map_mul' := fun m n => by
      rw [← Circle.exp_add]
      simp [mul_add, Finset.sum_add_distrib] }

end BrillouinTorus

namespace LatticeSymmetry

variable {d : ℕ} (σ : LatticeSymmetry d)

/-- The Brillouin torus of a lattice symmetry. -/
abbrev Torus : Type := BrillouinTorus σ.translations

/-- The conjugate of a translation. -/
def conjTranslation (g : σ.sym) (n : σ.translations) : σ.translations :=
  ⟨g * n * g⁻¹, σ.normal.conj_mem n n.2 g⟩

/-- The action of the symmetry group on the Brillouin torus: `(g χ)(n) = χ(g⁻¹ n g)` raised to
the power `φ g`, so antiunitary elements also invert characters. It is the one action for which an
operator over `g`, linear or antilinear as `φ g` says, carries states of momentum `χ` to states of
momentum `g χ`: `AltlandZirnbauer.LatticeSymmetry.momentumAct_eq_iff`.

See more: Freed–Moore, Twisted equivariant matter, Section 10
-/
def momentumAct (g : σ.sym) : C(σ.Torus, σ.Torus) where
  toFun χ :=
    { toFun := fun n => signAct (σ.antiunitary g) (χ (σ.conjTranslation g⁻¹ n))
      map_one' := by
        have h : σ.conjTranslation g⁻¹ 1 = 1 := Subtype.ext (by simp [conjTranslation])
        have h' : χ (1 : σ.translations) = 1 := MonoidHom.map_one (χ : σ.translations →* Circle)
        rw [h, h', signAct, one_zpow]
      map_mul' := fun m n => by
        have h : σ.conjTranslation g⁻¹ (m * n) =
            σ.conjTranslation g⁻¹ m * σ.conjTranslation g⁻¹ n :=
          Subtype.ext (by simp [conjTranslation, mul_assoc])
        have h' : χ (σ.conjTranslation g⁻¹ m * σ.conjTranslation g⁻¹ n) =
            χ (σ.conjTranslation g⁻¹ m) * χ (σ.conjTranslation g⁻¹ n) :=
          MonoidHom.map_mul (χ : σ.translations →* Circle) _ _
        rw [h, h', signAct, signAct, signAct, mul_zpow] }
  continuous_toFun := BrillouinTorus.continuous_of_apply_eq_zpow (σ.conjTranslation g⁻¹)
    (σ.antiunitary g : ℤ) fun _ _ => rfl

/-- The action is by the stated formula. -/
theorem momentumAct_apply (g : σ.sym) (χ : σ.Torus) (n : σ.translations) :
    σ.momentumAct g χ n = signAct (σ.antiunitary g) (χ (σ.conjTranslation g⁻¹ n)) := rfl

/-- The unit acts as the identity. -/
theorem momentumAct_one (χ : σ.Torus) : σ.momentumAct 1 χ = χ := by
  refine DFunLike.ext _ _ fun n => ?_
  rw [momentumAct_apply, map_one, signAct, Units.val_one, zpow_one,
    show σ.conjTranslation 1⁻¹ n = n from Subtype.ext (by simp [conjTranslation])]

/-- The action is multiplicative. -/
theorem momentumAct_mul (g h : σ.sym) (χ : σ.Torus) :
    σ.momentumAct (g * h) χ = σ.momentumAct g (σ.momentumAct h χ) := by
  refine DFunLike.ext _ _ fun n => ?_
  rw [momentumAct_apply, momentumAct_apply, momentumAct_apply, map_mul, signAct, signAct, signAct,
    Units.val_mul, ← zpow_mul, mul_comm (σ.antiunitary g : ℤ),
    show σ.conjTranslation (g * h)⁻¹ n = σ.conjTranslation h⁻¹ (σ.conjTranslation g⁻¹ n) from
      Subtype.ext (by simp [conjTranslation, mul_assoc])]

/-- Translations act trivially, being an abelian group with `φ = 1`. -/
theorem momentumAct_translation (m : σ.sym) (hm : m ∈ σ.translations) (χ : σ.Torus) :
    σ.momentumAct m χ = χ := by
  refine DFunLike.ext _ _ fun n => ?_
  have h : (⟨m, hm⟩ : σ.translations) * n = n * ⟨m, hm⟩ :=
    σ.basis.symm.injective (by simp [mul_comm])
  have h' : σ.conjTranslation m⁻¹ n = n := by
    refine Subtype.ext ?_
    have h₁ : m * (n : σ.sym) = n * m := congrArg Subtype.val h
    simp [conjTranslation, mul_assoc, ← h₁]
  rw [momentumAct_apply, σ.antiunitary_translation m hm, signAct, Units.val_one, zpow_one, h']

/-- The twisting of the groupoid of the Brillouin torus acted on by the point group: the group,
signs and extension of the lattice symmetry, the translations acting on the fibre over `χ` by
`χ`. On this groupoid the elements of the extended group are families of elements of the lines of
Freed and Moore's twisting, and translations are phases
(`AltlandZirnbauer.LatticeSymmetry.exists_groupoidTwist`). Its twisted `K`-group is the group of
gapped systems modulo the relations of Freed and Moore:
`AltlandZirnbauer.FreedMoorePhases.existsUnique_addEquiv_blochTransform`.

See more: Freed–Moore, Twisted equivariant matter, Section 10
-/
def twist : EquivariantTwist where
  space := σ.Torus
  sym := σ.sym
  antilinearSign := σ.antiunitary
  paritySign := σ.hamiltonian
  extension := σ.extension
  act := σ.momentumAct
  act_one := σ.momentumAct_one
  act_mul := σ.momentumAct_mul
  kernel := σ.translations
  act_kernel := σ.momentumAct_translation
  lift := σ.splitting
  rightHom_lift := σ.rightHom_splitting
  scalar n := BrillouinTorus.eval n
  scalar_mul m n χ := MonoidHom.map_mul (χ : σ.translations →* Circle) m n
  normal := σ.normal
  antilinearSign_kernel := σ.antiunitary_translation
  paritySign_kernel := σ.hamiltonian_translation
  conj_lift := σ.conj_splitting
  scalar_conj g n χ := by
    show σ.momentumAct g χ _ = signAct (σ.antiunitary g) (χ n)
    rw [σ.momentumAct_apply,
      show σ.conjTranslation g⁻¹ ⟨g * n * g⁻¹, σ.normal.conj_mem n n.2 g⟩ = n from
        Subtype.ext (by simp [conjTranslation, mul_assoc])]

instance : σ.twist.kernel.FiniteIndex := σ.finiteIndex

/-- The space `ℓ²(Π) ⊗ ℂ^m` of square-summable functions on the translations. -/
abbrev LatticeSpace (m : ℕ) : Type := lp (fun _ : σ.translations => EuclideanSpace ℂ (Fin m)) 2

open Classical in
/-- The function supported at `n` with value `v`. -/
def point {m : ℕ} (n : σ.translations) (v : EuclideanSpace ℂ (Fin m)) : σ.LatticeSpace m :=
  lp.single 2 n v

/-- The Fourier coefficient at `n` of a vector-valued function on the Brillouin torus, the
transform of `f` being `χ ↦ ∑ f(n) χ(n)`. -/
def fourierCoefficient {m : ℕ} (F : σ.Torus → EuclideanSpace ℂ (Fin m)) (n : σ.translations) :
    EuclideanSpace ℂ (Fin m) :=
  ∫ k in Set.Icc (0 : Fin d → ℝ) 1,
    (((BrillouinTorus.ofAngles σ.basis k n : Circle)⁻¹ : Circle) : ℂ) •
      F (BrillouinTorus.ofAngles σ.basis k)

/-- `U` is the Bloch symbol over `g` of the lattice operator `A`. The operator is continuous,
additive, and linear or conjugate-linear as `φ g` is `1` or `-1`; the symbol is continuous and of
the same kind on every fibre; and, the Bloch transform of the function at `n` with value `v` being
`χ ↦ χ(n) v`, that of its image is `g χ ↦ U χ (χ(n) v)`. The operator acts so on every lattice
function with a continuous Bloch transform
(`AltlandZirnbauer.LatticeSymmetry.hasBlochSymbol_iff_fourierCoefficient`); it has at most one
symbol (`AltlandZirnbauer.LatticeSymmetry.HasBlochSymbol.unique`), and every symbol is that of an
operator (`AltlandZirnbauer.LatticeSymmetry.hasBlochSymbol_symbolOp`).

See more: standard textbooks
Convention: the transform of a lattice function f is χ ↦ ∑ f(n) χ(n), so that a translation π acts on the fibre over χ by χ(π) as in Freed–Moore; Kitaev's Ã(q) is the same transform read at the character χ(n) = exp(−i q·n).
-/
structure HasBlochSymbol {m m' : ℕ} (g : σ.sym) (A : σ.LatticeSpace m → σ.LatticeSpace m')
    (U : σ.Torus → EuclideanSpace ℂ (Fin m) → EuclideanSpace ℂ (Fin m')) : Prop where
  /-- The symbol is continuous. -/
  continuous_symbol : Continuous fun p : σ.Torus × EuclideanSpace ℂ (Fin m) => U p.1 p.2
  /-- The operator on the function at a point. -/
  apply_point : ∀ (n : σ.translations) (v : EuclideanSpace ℂ (Fin m)) (l : σ.translations),
    (A (σ.point n v) : σ.translations → EuclideanSpace ℂ (Fin m')) l =
      σ.fourierCoefficient (fun χ =>
        U (σ.momentumAct g⁻¹ χ) (((σ.momentumAct g⁻¹ χ n : Circle) : ℂ) • v)) l
  /-- The operator is continuous. -/
  continuous_op : Continuous A
  /-- The operator is additive. -/
  op_add : ∀ f f', A (f + f') = A f + A f'
  /-- The operator is linear or conjugate-linear by `φ g`. -/
  op_smul : ∀ (z : ℂ) (f), A (z • f) = signConj (σ.antiunitary g) z • A f
  /-- The symbol is additive on every fibre. -/
  symbol_add : ∀ χ v w, U χ (v + w) = U χ v + U χ w
  /-- The symbol is linear or conjugate-linear by `φ g` on every fibre. -/
  symbol_smul : ∀ χ (z : ℂ) (v), U χ (z • v) = signConj (σ.antiunitary g) z • U χ v

end LatticeSymmetry

/-- A gapped system of finite rank without its Hamiltonian: a complex Hilbert space with a
representation of the extended group, scalars acting as scalars and an element over `g` unitarily
or antiunitarily by `φ g`, together with its Bloch description: an isometric embedding that
intertwines translations, onto the range of a continuous Hermitian projection-valued function on
the Brillouin torus, in which every element acts by a continuous symbol.  Up to isomorphism the
systems are the twisted bundles of finite rank on the torus: every such bundle is the Bloch bundle
of a system (`AltlandZirnbauer.LatticeSystem.exists_isBlochFrame`), and two systems have a common
one exactly if they are isomorphic (`AltlandZirnbauer.LatticeSystem.exists_isBlochFrame_iff`).
Kitaev's translation-invariant systems of Majorana modes are such systems, and their Hamiltonians
are his matrices: `AltlandZirnbauer.exists_majorana_latticeSystem`.

See more: Freed–Moore, Twisted equivariant matter, Definition 10.5
See more: kitaev-periodic-table-topological p.14
Convention: Freed–Moore's complex form, not Majorana modes at given sites; it contains Kitaev's: complexified Majorana modes have their conjugation as an element with φ = c = −1 and square 1, taking χ to χ⁻¹, his generators as further elements; the Bloch bundle is a projection, symbols continuous.
-/
structure LatticeSystem {d : ℕ} (σ : LatticeSymmetry d) where
  /-- The Hilbert space. -/
  space : Type
  /-- Its norm. -/
  [normedAddCommGroup : NormedAddCommGroup space]
  /-- Its inner product. -/
  [innerProductSpace : InnerProductSpace ℂ space]
  /-- It is complete: a Hilbert space. -/
  [completeSpace : CompleteSpace space]
  /-- The representation. -/
  rep : σ.extension.carrier →* (space →L[ℝ] space)
  /-- The circle acts by scalars. -/
  rep_inl : ∀ (z : Circle) (v : space), rep (σ.extension.ext.inl z) v = (z : ℂ) • v
  /-- Elements with `φ = 1` are unitary and those with `φ = -1` antiunitary. -/
  rep_inner : ∀ (e : σ.extension.carrier) (v w : space), ⟪rep e v, rep e w⟫_ℂ =
    signConj (σ.antiunitary (σ.extension.ext.rightHom e)) ⟪v, w⟫_ℂ
  /-- The dimension of the ambient trivial bundle. -/
  rank : ℕ
  /-- The projection onto the bundle. -/
  proj : C(σ.Torus, EuclideanSpace ℂ (Fin rank) →L[ℂ] EuclideanSpace ℂ (Fin rank))
  /-- It is a Hermitian projection. -/
  proj_isProjection : ∀ χ,
    (proj χ).comp (proj χ) = proj χ ∧
      (proj χ : EuclideanSpace ℂ (Fin rank) →ₗ[ℂ] EuclideanSpace ℂ (Fin rank)).IsSymmetric
  /-- The operator with that symbol. -/
  projOp : σ.LatticeSpace rank →L[ℂ] σ.LatticeSpace rank
  /-- Its symbol is the projection. -/
  projOp_symbol : σ.HasBlochSymbol 1 projOp fun χ => proj χ
  /-- The Bloch frame. -/
  frame : space →ₗᵢ[ℂ] σ.LatticeSpace rank
  /-- Its range is that of the projection operator. -/
  frame_range : ∀ f, f ∈ Set.range frame ↔ projOp f = f
  /-- Translations become translations of lattice functions. -/
  frame_translation : ∀ (n l : σ.translations) (v : space),
    (frame (rep (σ.splitting n) v) : σ.translations → EuclideanSpace ℂ (Fin rank)) l =
      (frame v : σ.translations → EuclideanSpace ℂ (Fin rank)) (n⁻¹ * l)
  /-- Every element has a continuous symbol. -/
  rep_symbol : ∀ e : σ.extension.carrier, ∃ U,
    σ.HasBlochSymbol (σ.extension.ext.rightHom e)
      (fun f => frame (rep e (Function.invFun frame (projOp f)))) U

instance {d : ℕ} {σ : LatticeSymmetry d} (S : LatticeSystem σ) : NormedAddCommGroup S.space :=
  S.normedAddCommGroup

instance {d : ℕ} {σ : LatticeSymmetry d} (S : LatticeSystem σ) : InnerProductSpace ℂ S.space :=
  S.innerProductSpace

instance {d : ℕ} {σ : LatticeSymmetry d} (S : LatticeSystem σ) : CompleteSpace S.space :=
  S.completeSpace

namespace LatticeSystem

variable {d : ℕ} {σ : LatticeSymmetry d}

/-- An operator of a system read on lattice functions, extended by zero outside the bundle. -/
def inFrame (S : LatticeSystem σ) (A : S.space → S.space) :
    σ.LatticeSpace S.rank → σ.LatticeSpace S.rank :=
  fun f => S.frame (A (Function.invFun S.frame (S.projOp f)))

/-- The system is free over the translations: a continuous family of linear isometries carries
the trivial bundle with fibre `ℂ^N` onto its Bloch bundle, the range of the projection.  It is
enough that the Bloch bundle is a trivial complex vector bundle, the trivialisation isometric or not
(`AltlandZirnbauer.LatticeSystem.isFree_iff_exists_injective`).  By
`AltlandZirnbauer.LatticeSystem.isFree_iff_exists_latticeSpace` this holds exactly when a unitary
map with a continuous Bloch symbol carries the system onto `ℓ²(Π) ⊗ ℂ^N`, the lattice functions with
values in `ℂ^N`.

See more: kitaev-periodic-table-topological p.14
Convention: free means that the Bloch bundle is isometrically isomorphic to a trivial bundle; the trivialisation need not be the embedding in which the projection is given.
-/
def IsFree (S : LatticeSystem σ) : Prop :=
  ∃ (N : ℕ) (ψ : C(σ.Torus, EuclideanSpace ℂ (Fin N) →L[ℂ] EuclideanSpace ℂ (Fin S.rank))),
    ∀ χ, (∀ v w, ⟪ψ χ v, ψ χ w⟫_ℂ = ⟪v, w⟫_ℂ) ∧ Set.range (ψ χ) = Set.range (S.proj χ)

/-- An admissible local gapped Hamiltonian: a bounded symmetric complex-linear operator with a
bounded inverse (so `0` is not in its spectrum) and `ρ H ρ⁻¹ = c H`, whose Bloch symbol is a
continuous family of linear operators on the bands. It is the same as a continuous family of
invertible Hermitian operators `H(k)` on the fibres of the Bloch bundle over the Brillouin torus,
compatible with the symmetries (`AltlandZirnbauer.LatticeSystem.existsUnique_hamiltonian_iff`). For
Majorana modes these are the translation-invariant gapped Hamiltonians that are quadratic in the
modes (`AltlandZirnbauer.exists_majorana_latticeSystem`).

See more: Freed–Moore, Twisted equivariant matter, Definition 10.5
See more: kitaev-periodic-table-topological p.14
Convention: local means a continuous Bloch symbol, as translation-invariant finite range gives; gapped means 0 outside the spectrum, so bounded both sides; ρ H ρ⁻¹ = c H, which for the Majorana conjugation (φ = c = −1) is the reality A(p)* = A(−p) of Kitaev's A, where H = iA.
-/
structure Hamiltonian (S : LatticeSystem σ) where
  /-- The operator. -/
  op : S.space →L[ℂ] S.space
  /-- It is symmetric, hence self-adjoint. -/
  isSymmetric : (op : S.space →ₗ[ℂ] S.space).IsSymmetric
  /-- It has a bounded inverse. -/
  isUnit : IsUnit op
  /-- The relation with the representation. -/
  rep_comm : ∀ (e : σ.extension.carrier) (v : S.space),
    S.rep e (op v) = ((σ.hamiltonian (σ.extension.ext.rightHom e) : ℤ) : ℂ) • op (S.rep e v)
  /-- Its symbol is a continuous operator-valued function on the torus. -/
  symbol : ∃ U : C(σ.Torus, EuclideanSpace ℂ (Fin S.rank) →L[ℂ] EuclideanSpace ℂ (Fin S.rank)),
    σ.HasBlochSymbol 1 (S.inFrame op) fun χ => U χ

/-- An isometry presents `S` as the orthogonal sum of `Q` and `R`: it intertwines the
representations and has continuous Bloch symbols. -/
def IsSumMap (S Q R : LatticeSystem σ) (e : S.space ≃ₗᵢ[ℂ] WithLp 2 (Q.space × R.space)) : Prop :=
  (∀ g v, e (S.rep g v) = WithLp.toLp 2 (Q.rep g (e v).fst, R.rep g (e v).snd)) ∧
    (∃ U, σ.HasBlochSymbol 1
      (fun f => Q.frame (e (Function.invFun S.frame (S.projOp f))).fst) U) ∧
    ∃ U, σ.HasBlochSymbol 1
      (fun f => R.frame (e (Function.invFun S.frame (S.projOp f))).snd) U

/-- A linear identification of the Bloch bundle of `S` with a twisted bundle `E`: fibrewise maps
from `E` onto the images of the projection, continuous with continuous inverse, which carry the
action of `E` to the symbols of the representation. -/
def IsBlochFrame (S : LatticeSystem σ) (E : TwistedBundle σ.twist)
    (ψ : ∀ χ : σ.twist.space, E.bundle.E χ →ₗ[ℂ] EuclideanSpace ℂ (Fin S.rank)) : Prop :=
  (∀ χ, Function.Injective (ψ χ) ∧ Set.range (ψ χ) = Set.range (S.proj χ)) ∧
    Topology.IsEmbedding (fun p : Bundle.TotalSpace ℂ E.bundle.E =>
      ((p.proj, ψ p.proj p.snd) : σ.Torus × EuclideanSpace ℂ (Fin S.rank))) ∧
    ∀ e : σ.extension.carrier, ∃ U,
      σ.HasBlochSymbol (σ.extension.ext.rightHom e) (S.inFrame (S.rep e)) U ∧
      ∀ (χ : σ.twist.space) (v : E.bundle.E χ), U χ (ψ χ v) = ψ _ (E.op e rfl v)

/-- A gradation of the Bloch bundle is the sign of a Hamiltonian: it commutes with the symbol of
the Hamiltonian and their product is positive. -/
def IsSignOf (S : LatticeSystem σ) (E : TwistedBundle σ.twist)
    (ψ : ∀ χ : σ.twist.space, E.bundle.E χ →ₗ[ℂ] EuclideanSpace ℂ (Fin S.rank))
    (H : S.Hamiltonian) (η : E.Gradation) : Prop :=
  ∃ U, σ.HasBlochSymbol 1 (S.inFrame H.op) U ∧ ∀ (χ : σ.twist.space) (v : E.bundle.E χ),
    (∀ w, ψ χ w = U χ (ψ χ v) → ψ χ (η.toFun χ w) = U χ (ψ χ (η.toFun χ v))) ∧
      (v ≠ 0 → 0 < (⟪ψ χ v, U χ (ψ χ (η.toFun χ v))⟫_ℂ).re)

end LatticeSystem

/-- A free system with two admissible local gapped Hamiltonians, the generators of the group of
topological phases. Their group is that of Fredholm families
(`AltlandZirnbauer.TopologicalPhases.existsUnique_addEquiv_fredholmK`).

See more: kitaev-periodic-table-topological p.14
Convention: the complex one-particle form of a difference of band insulators: two admissible Hamiltonians on one system that is ℓ²(Π) ⊗ ℂ^N over the translations, the trivial system of Kitaev being the second one when it is constant.
-/
structure InsulatorPair {d : ℕ} (σ : LatticeSymmetry d) where
  /-- The system. -/
  system : LatticeSystem σ
  /-- It is free over the translations. -/
  isFree : system.IsFree
  /-- The first Hamiltonian. -/
  first : system.Hamiltonian
  /-- The second Hamiltonian. -/
  second : system.Hamiltonian

namespace InsulatorPair

variable {d : ℕ} {σ : LatticeSymmetry d}

/-- `P` is a direct sum of `Q` and `R`, with both Hamiltonians. Any two pairs have a direct sum,
unique up to isomorphism: `AltlandZirnbauer.InsulatorPair.exists_forall_isDirectSum_iff`.

See more: standard textbooks
-/
def IsDirectSum (P Q R : InsulatorPair σ) : Prop :=
  ∃ e : P.system.space ≃ₗᵢ[ℂ] WithLp 2 (Q.system.space × R.system.space),
    P.system.IsSumMap Q.system R.system e ∧
    (∀ v, e (P.first.op v) = WithLp.toLp 2 (Q.first.op (e v).fst, R.first.op (e v).snd)) ∧
    ∀ v, e (P.second.op v) = WithLp.toLp 2 (Q.second.op (e v).fst, R.second.op (e v).snd)

/-- Norm-continuous paths of admissible local gapped Hamiltonians join the first Hamiltonians and
the second ones of two pairs on one system.  One gap may be asked along the paths
(`AltlandZirnbauer.InsulatorPair.homotopic_iff_exists_gap`).  Homotopic pairs have the same class in
the twisted K-theory of the Brillouin torus
(`AltlandZirnbauer.InsulatorPair.mk_bandTriple_of_homotopic`).

See more: standard textbooks
-/
def Homotopic (P Q : InsulatorPair σ) : Prop :=
  ∃ (S : LatticeSystem σ) (h : S.IsFree) (a b : unitInterval → S.Hamiltonian),
    Continuous (fun t => (a t).op) ∧ Continuous (fun t => (b t).op) ∧
    P = ⟨S, h, a 0, b 0⟩ ∧ Q = ⟨S, h, a 1, b 1⟩

/-- The triple `T` is the Bloch transform of the pair: its bundle is the Bloch bundle with the
action given by the symbols, and its gradations are the signs of the two Hamiltonians. Every pair
has one, and the others are the triples isomorphic to it:
`AltlandZirnbauer.InsulatorPair.exists_forall_isBlochTransform_iff`. For two translation-invariant
gapped Hamiltonians of Majorana modes, with Kitaev's matrices `A(p)` and `A'(p)`, it is the product
bundle with complex conjugation, graded by the signs of `i A(p)` and `i A'(p)`:
`AltlandZirnbauer.InsulatorPair.exists_majorana_isBlochTransform`.

See more: kitaev-periodic-table-topological p.14
See more: Freed–Moore, Twisted equivariant matter, Section 10
Convention: the complex form of the momentum representation: the gradations are the signs of the Bloch Hamiltonians H(χ), which is i A(q) in Majorana language, on the Bloch bundle with the symbols of the extended group as action.
-/
def IsBlochTransform (P : InsulatorPair σ) (T : GradationTriple σ.twist) : Prop :=
  ∃ ψ, P.system.IsBlochFrame T.toTwistedBundle ψ ∧
    P.system.IsSignOf T.toTwistedBundle ψ P.first T.first ∧
    P.system.IsSignOf T.toTwistedBundle ψ P.second T.second

end InsulatorPair

/-- The relations of the group of topological phases. -/
def insulatorRelations {d : ℕ} (σ : LatticeSymmetry d) :
    AddSubgroup (FreeAbelianGroup (InsulatorPair σ)) :=
  AddSubgroup.closure
    ({a | ∃ P Q : InsulatorPair σ, P.Homotopic Q ∧ a = .of P - .of Q} ∪
      {a | ∃ P Q R : InsulatorPair σ, P.IsDirectSum Q R ∧ a = .of P - .of Q - .of R} ∪
      {a | ∃ P : InsulatorPair σ, P.first = P.second ∧ a = .of P})

/-- The group `TP` of topological phases of band insulators: pairs of Hamiltonians on systems of
finite rank up to homotopy, added by direct sum, equal Hamiltonians giving zero.  By
`AltlandZirnbauer.TopologicalPhases.existsUnique_addEquiv_fredholmK` it is the twisted equivariant
`K`-group of the Brillouin torus, the gradations of the Bloch bundle being the signs of the
Hamiltonians.

See more: kitaev-periodic-table-topological p.14
-/
def TopologicalPhases {d : ℕ} (σ : LatticeSymmetry d) : Type 1 :=
  FreeAbelianGroup (InsulatorPair σ) ⧸ insulatorRelations σ

instance {d : ℕ} (σ : LatticeSymmetry d) : AddCommGroup (TopologicalPhases σ) :=
  inferInstanceAs (AddCommGroup (FreeAbelianGroup (InsulatorPair σ) ⧸ insulatorRelations σ))

/-- The phase of a pair. Exactly one isomorphism onto the twisted equivariant `K`-group takes it to
the class of the Bloch transform:
`AltlandZirnbauer.TopologicalPhases.existsUnique_addEquiv_fredholmK`. Every phase is that of a pair
(`AltlandZirnbauer.TopologicalPhases.exists_mk_eq`), and two pairs have one phase exactly if bundles
with two homotopic gradations can be added to their Bloch transforms so that the sums are isomorphic
(`AltlandZirnbauer.TopologicalPhases.mk_eq_mk_iff`).

See more: standard textbooks
-/
def TopologicalPhases.mk {d : ℕ} {σ : LatticeSymmetry d} (P : InsulatorPair σ) :
    TopologicalPhases σ :=
  QuotientAddGroup.mk (FreeAbelianGroup.of P)

/-- A gapped crystalline free-fermion system with finitely many bands: a system with one admissible
Hamiltonian.  Modulo Freed and Moore's relations the systems form their twisted `K`-group, by
exactly one isomorphism that takes a system to its Bloch transform:
`AltlandZirnbauer.FreedMoorePhases.existsUnique_addEquiv_blochTransform`.  Up to isomorphism and
homotopy they are the graded twisted bundles of finite rank on the torus:
`AltlandZirnbauer.GappedSystem.exists_isBlochTransform` and
`AltlandZirnbauer.GappedSystem.exists_isBlochTransform_iff`.  The Hamiltonian commutes with the
translations of the lattice, so disordered systems are not among them.

See more: Freed–Moore, Twisted equivariant matter, Definition 10.5
Convention: Freed and Moore's translation-invariant one-particle system with finitely many bands and continuous Bloch symbols, on a complex Hilbert space; not Kitaev's r-local Majorana matrices on arbitrary sites.
-/
structure GappedSystem {d : ℕ} (σ : LatticeSymmetry d) where
  /-- The system. -/
  system : LatticeSystem σ
  /-- The Hamiltonian. -/
  hamiltonian : system.Hamiltonian

namespace GappedSystem

variable {d : ℕ} {σ : LatticeSymmetry d}

/-- `P` is a direct sum of `Q` and `R`. Any two systems have a direct sum, unique up to isomorphism:
`FurtherTheory.BandInsulator.exists_isDirectSum`, `FurtherTheory.BandInsulator.isDirectSum_unique`.

See more: standard textbooks
-/
def IsDirectSum (P Q R : GappedSystem σ) : Prop :=
  ∃ e : P.system.space ≃ₗᵢ[ℂ] WithLp 2 (Q.system.space × R.system.space),
    P.system.IsSumMap Q.system R.system e ∧
    ∀ v, e (P.hamiltonian.op v) =
      WithLp.toLp 2 (Q.hamiltonian.op (e v).fst, R.hamiltonian.op (e v).snd)

/-- A norm-continuous path of admissible Hamiltonians joins two gapped systems.  Over one momentum
and without symmetry two Hamiltonians on one system are homotopic exactly if they have equally many
negative eigenvalues (`AltlandZirnbauer.GappedSystem.homotopic_iff_finrank_eq`).  One gap may be
asked along the path (`AltlandZirnbauer.GappedSystem.homotopic_iff_exists_gap`).  The representation
stays fixed; the ends of a path that moves it too have one phase, by
`FurtherTheory.BandInsulator.phase_mk_eq_of_moving`.

See more: standard textbooks
Convention: the path runs in gapped Hamiltonians on one system and is norm continuous; the interval being compact, one bound α then holds along the whole path.
-/
def Homotopic (P Q : GappedSystem σ) : Prop :=
  ∃ (S : LatticeSystem σ) (a : unitInterval → S.Hamiltonian),
    Continuous (fun t => (a t).op) ∧ P = ⟨S, a 0⟩ ∧ Q = ⟨S, a 1⟩

/-- The graded bundle `T` is the Bloch transform of the system, graded by the sign of the
Hamiltonian. Every system has one, and the others are the graded bundles isomorphic to it:
`AltlandZirnbauer.GappedSystem.exists_forall_isBlochTransform_iff`. Every graded bundle is one of a
system (`AltlandZirnbauer.GappedSystem.exists_isBlochTransform`), and two systems have a common one
exactly if an isomorphism takes one of them to a system that is homotopic to the other
(`AltlandZirnbauer.GappedSystem.exists_isBlochTransform_iff`).

See more: Freed–Moore, Twisted equivariant matter, Section 10
-/
def IsBlochTransform (P : GappedSystem σ) (T : GradedTwistedBundle σ.twist (.trivial _)) :
    Prop :=
  ∃ ψ, P.system.IsBlochFrame T.toTwistedBundle ψ ∧
    P.system.IsSignOf T.toTwistedBundle ψ P.hamiltonian T.grading

end GappedSystem

/-- The relations of the group of phases of gapped systems. -/
def gappedRelations {d : ℕ} (σ : LatticeSymmetry d) : Set (FreeAbelianGroup (GappedSystem σ)) :=
  {a | ∃ P Q : GappedSystem σ, P.Homotopic Q ∧ a = .of P - .of Q} ∪
    {a | ∃ P Q R : GappedSystem σ, P.IsDirectSum Q R ∧ a = .of P - .of Q - .of R}

/-- The group of phases of gapped systems, the Grothendieck group of their homotopy classes: formal
differences of systems (`FurtherTheory.BandInsulator.exists_eq_phase_sub`), added by direct sum,
where two systems have one phase if, up to isomorphism, a homotopy joins them after augmentation by
a common system (`FurtherTheory.BandInsulator.phase_mk_eq_mk_iff`).  It is Mathlib's Grothendieck
group of the monoid of gapped systems up to homotopy after augmentation by a common system:
`FurtherTheory.BandInsulator.exists_phaseGroup_addEquiv`. The phase of one Hamiltonian relative to
another on the same system is an element of `TopologicalPhases`. If no symmetry reverses the sign of
the Hamiltonian, it is given by the difference of the two phases here
(`FurtherTheory.BandInsulator.injective_relativePhase`); otherwise it may be non-zero where both
have one phase.

See more: kitaev-periodic-table-topological p.6
-/
def PhaseGroup {d : ℕ} (σ : LatticeSymmetry d) : Type 1 :=
  FreeAbelianGroup (GappedSystem σ) ⧸ AddSubgroup.closure (gappedRelations σ)

instance {d : ℕ} (σ : LatticeSymmetry d) : AddCommGroup (PhaseGroup σ) :=
  inferInstanceAs (AddCommGroup (FreeAbelianGroup (GappedSystem σ) ⧸
    AddSubgroup.closure (gappedRelations σ)))

/-- The phase of a gapped system. Two systems have one phase exactly when a homotopy joins their
sums with a common system: `FurtherTheory.BandInsulator.phase_mk_eq_mk_iff`.

See more: standard textbooks
-/
def PhaseGroup.mk {d : ℕ} {σ : LatticeSymmetry d} (P : GappedSystem σ) : PhaseGroup σ :=
  QuotientAddGroup.mk (FreeAbelianGroup.of P)

end AltlandZirnbauer

end
