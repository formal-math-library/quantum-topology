import Canon.Algebra.Vertex.Rational.ModularInvariant
import Canon.Lie.RootLength
import Mathlib.Algebra.Lie.TraceForm
import Mathlib.LinearAlgebra.BilinearForm.Properties

open VertexOperator

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w₁ w₂

namespace LieAlgebra

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g]

/-- The Kac–Moody current algebra of level `k`: the affine algebra `ĝ_{k·tr}` spanned by the modes
`Jᵃₙ = a ⊗ tⁿ` of the currents and a central `𝟏`, with the OPE (4.23)
`Jᵃ(z)Jᵇ(w) ~ k tr(a, b)/(z - w)² + J^{[a,b]}(w)/(z - w)`, i.e.
`[aₘ, bₙ] = [a, b]ₘ₊ₙ + m k tr(a, b) δₘ₊ₙ,₀ 𝟏`. Its level-`k` modules are the modules on which `𝟏`
acts by `1`.
The carrier is the polynomial loop algebra with its central line, `g[t, t⁻¹] ⊕ ℂ𝟏`: Frenkel's
`ĝ^pol_κ` (*Langlands correspondence for loop groups*, §2.1.2, p. 33, where it is defined as the
central extension of `g ⊗ ℂ[t, t⁻¹]`). It is not the extension `ĝ_κ` of `g((t))` that his p. 28,
his Preface and the Lectures' (7.1) define; that algebra is `FormalAffineKacMoody` of
`Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.Center`. The two have the same
smooth modules (p. 33). Of the source lines below, those of Frenkel say in brackets which carrier
their page has; the carrier on the pages of the other lines has not been compared.
See more: Dijkgraaf thesis, Eq. (4.23), p. 44.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§7.15.1, unnumbered.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras,
Introduction, p. 2 (prose).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §5.1, p. 47, unnumbered.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence, §4.3, p. 39, unnumbered.
See more: Frenkel, Langlands correspondence for loop groups, §A.5, p. 385 (prose) [both carriers:
`ĝ^pol_κ` on `g ⊗ ℂ[t, t⁻¹]`, which is this one, then `ĝ_κ` on `g((t))`].
See more: Frenkel, Langlands correspondence for loop groups, §1.3.6, p. 28, unnumbered [the
extension of `g((t))`].
See more: Frenkel, Langlands correspondence for loop groups, Preface, p. vi (prose) [the extension
of `g((t))`].
See more: Frenkel, Lectures on the Langlands program and conformal field theory, (7.1)-(7.2), p. 73
[the extension of `g ⊗ ℂ((t))`].
See more: Gaitsgory, Outline of the proof of geometric Langlands for GL(2), §10.1.1.
See more: Raskin, W-algebras and Whittaker categories, §1.7, unnumbered.
See more: Zhu, An introduction to affine Grassmannians and the geometric Satake equivalence,
Remark 2.5.4.
See more: Zhu, An introduction to affine Grassmannians, §2.5 (prose).
Catalogue: qt-def-affine-kac-moody-algebra-current-algebra. -/
abbrev currentAlgebra (tr : LinearMap.BilinForm ℂ g) (htr : tr.lieInvariant g) (hs : tr.IsSymm)
    (k : ℂ) : Type _ :=
  AffineKacMoody ℂ g (k • tr) (fun x y z => by simp only [LinearMap.smul_apply, htr x y z,
    smul_neg]) ⟨fun x y => by simp only [LinearMap.smul_apply, hs.eq x y]⟩

variable [FiniteDimensional ℂ g] {M : Type*} [AddCommGroup M] [Module ℂ M]

open Classical in
/-- The Sugawara stress tensor `L_n = ½ ∑ᵢ ∑ₘ :Jᵇⁱₘ J^{bⁱ}ₙ₋ₘ:` (4.24) of currents with modes
`J a m` satisfying the relations of `ĝ_κ`, `bᵢ` a basis of `g` and `bⁱ` its dual basis for
`κ - κ_crit = κ + ½ Killing` (for `κ = k tr`, `g` simple: `L_n = (1/2(k + h^∨)) ∑ :JJ:`), with
normal order `:JₘJ'ₗ: = JₘJ'ₗ` for `m < 0` and `J'ₗJₘ` for `m ≥ 0`. A function on vectors (finite
sums on smooth modules, junk `0` otherwise), and junk `0` at the critical level, where the form is
degenerate.
See more: Dijkgraaf thesis, Eq. (4.24), p. 44.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§3.6.14, unnumbered.
Catalogue: qt-con-sugawara-construction. -/
def sugawaraMode (κ : LinearMap.BilinForm ℂ g) (J : g → ℤ → Module.End ℂ M) (n : ℤ) (v : M) : M :=
  let β := κ + (2 : ℂ)⁻¹ • killingForm ℂ g
  let b := Module.finBasis ℂ g
  if hβ : β.Nondegenerate then
    (2 : ℂ)⁻¹ • ∑ i, ∑ᶠ m : ℤ, if m < 0 then J (b i) m (J (β.dualBasis hβ b i) (n - m) v)
      else J (β.dualBasis hβ b i) (n - m) (J (b i) m v)
  else 0

end LieAlgebra

set_option linter.checkUnivs false in
open LieAlgebra in
/-- The Wess–Zumino–Witten model of level `k`, a positive integer, on the group manifold of a
compact simply connected `G` with complexified Lie algebra `g`, a semisimple Lie algebra, as a
conformal field theory. The level is measured against the invariant form `tr` of `g` for which the
long roots of every simple factor have square length `2`. The chiral algebra `A(G)` of the model is
generated from `|0⟩` by the spin-one currents `Jᵃ(z) = Y(Jᵃ, z)`, whose modes represent the
current algebra of level `k` (4.23), and is simple, so `A(G) = L_k(g)` is the simple quotient of
the vacuum module `V^k(g)` of the current algebra (without simplicity `V^k(g)` itself, with a
sector for every highest weight, would qualify); its stress tensor is the Sugawara tensor (4.24);
and the state space is the diagonal sum `⊕ᵢ [φᵢ] ⊗ [φ̄ᵢ]` over all irreducible representations of
`A(G)`. The correlation functions of the fields are not part of the structure.
See more: Dijkgraaf thesis, §4.2.2, p. 44 (prose).
Catalogue: qt-con-wess-zumino-witten-model. -/
structure WZWModel (g : Type*) [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    (tr : LinearMap.BilinForm ℂ g) (htr : tr.lieInvariant g) (hs : tr.IsSymm) (k : ℤ)
    (V : Type w₁) [AddCommGroup V] [Module ℂ V] (H : Type w₂) [AddCommGroup H] [Module ℂ H] where
  isSemisimple : LieAlgebra.IsSemisimple ℂ g
  /-- The long roots have square length `2` in the form `tr`. -/
  exists_isLongRootNormalized : ∃ T : LieSubalgebra ℂ g, T.IsLongRootNormalized tr
  level_pos : 0 < k
  /-- The chiral algebra `A(G)`. -/
  chiralAlgebra : ChiralAlgebra V
  /-- The current states `Jᵃ = Jᵃ₋₁|0⟩`. -/
  current : g →ₗ[ℂ] V
  /-- The action of the level-`k` current algebra by the modes of the currents. -/
  currentAction : currentAlgebra tr htr hs k →ₗ⁅ℂ⁆ Module.End ℂ V
  currentAction_mode : ∀ (a : g) (n : ℤ), currentAction (AffineKacMoody.mode ℂ g _ _ _ a n) =
    ncoeff (chiralAlgebra.field (current a)) n
  currentAction_center : currentAction (AffineKacMoody.center ℂ g _ _ _) = 1
  eq_top_of_vacuum_mem : ∀ N : Submodule ℂ V, chiralAlgebra.vacuum ∈ N →
    (∀ (a : g) (n : ℤ), ∀ x ∈ N, ncoeff (chiralAlgebra.field (current a)) n x ∈ N) → N = ⊤
  /-- `A(G)` is simple: `L_k(g)`, not the universal vacuum module `V^k(g)`. -/
  isIrreducible_field : ChiralAlgebra.IsIrreducible chiralAlgebra.field
  ncoeff_conformalVector : ∀ (n : ℤ) (x : V), ncoeff (chiralAlgebra.field
    chiralAlgebra.conformalVector) (n + 1) x =
      sugawaraMode ((k : ℂ) • tr) (fun a m => ncoeff (chiralAlgebra.field (current a)) m) n x
  /-- The left action of `A(G)` on the state space. -/
  Y : V →ₗ[ℂ] VertexOperator ℂ H
  /-- The right action of `Ā(G)` on the state space. -/
  Ybar : V →ₗ[ℂ] VertexOperator ℂ H
  /-- The decomposition `H = ⊕ᵢ [φᵢ] ⊗ [φ̄ᵢ]`. -/
  decomposition : ChiralAlgebra.HilbertSpaceDecomposition.{u, v, w₁, w₂} chiralAlgebra Y Ybar
  isDiagonal : decomposition.IsDiagonal
  exists_sector : ∀ (N : Type v) [AddCommGroup N] [Module ℂ N] (YN : V →ₗ[ℂ] VertexOperator ℂ N),
    chiralAlgebra.IsRepresentation YN → ChiralAlgebra.IsIrreducible YN →
    (∀ μ : ℂ, FiniteDimensional ℂ (Module.End.eigenspace (ncoeff (YN
      chiralAlgebra.conformalVector) 1) μ)) → (∃ x h, chiralAlgebra.IsHighestWeightVector YN x h) →
    ∃ (i : decomposition.Label) (f : N ≃ₗ[ℂ] decomposition.Sector i), ∀ (a : V) (n : ℤ),
      f.toLinearMap ∘ₗ ncoeff (YN a) n = ncoeff (decomposition.action i a) n ∘ₗ f.toLinearMap

namespace ChiralAlgebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (A : ChiralAlgebra V)

/-- The commutant of a set `S` of states: the states whose modes commute with all modes of the
states of `S`. For `H ⊂ G` and `S` the currents of `Lie(H)` in `A(G)`, it is the Casimir algebra
of the coset model `G/H`: the operators of `A(G)` commuting with the subalgebra `A(H)`.
See more: Dijkgraaf thesis, §4.2.2, p. 46 (prose; cited from [13, 138]).
Catalogue: qt-def-coset-construction-casimir-algebra. -/
def commutant (S : Set V) : Submodule ℂ V where
  carrier := {x | ∀ w ∈ S, ∀ m n : ℤ, ⁅ncoeff (A.field x) m, ncoeff (A.field w) n⁆ = 0}
  add_mem' {x y} hx hy w hw m n := by
    simp only [map_add, Pi.add_apply, add_lie, hx w hw m n, hy w hw m n, add_zero]
  zero_mem' _ _ _ _ := by simp only [map_zero, Pi.zero_apply, zero_lie]
  smul_mem' c x hx w hw m n := by
    simp only [map_smul, Pi.smul_apply, smul_lie, hx w hw m n, smul_zero]

end ChiralAlgebra

namespace WZWModel

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  {tr : LinearMap.BilinForm ℂ g} {htr : tr.lieInvariant g} {hs : tr.IsSymm} {k : ℤ}
  {V : Type w₁} [AddCommGroup V] [Module ℂ V] {H : Type w₂} [AddCommGroup H] [Module ℂ H]

/-- The extended chiral algebra `A(SO(3))` of a `D_even` model, for `M` the `SU(2)` model of level
`k` (`g = sl₂`, `tr` the trace form): a chiral algebra on `A ⊕ [φ_{k/2}]` extending `A` by the
field `W = φ_{k/2}`, whose sector is the one with a highest weight vector of weight `k/4`
(`h_j = j(j+1)/(k+2)`), the fields of `A` acting on `A` and on `[φ_{k/2}]` as in `M`, and closing
since `W × W = 1`: the products `W_(n) W'` lie in `A` and are not all `0` (so `[φ_{k/2}]` is not an
ideal, which excludes the square-zero extension `A ⋉ [φ_{k/2}]`).
See more: Dijkgraaf thesis, §4.3.1, p. 48 (prose; cited from [122]).
Catalogue: qt-def-a-so-3-extended-chiral-algebra. -/
structure SO3Extension (M : WZWModel g tr htr hs k V H) where
  /-- The label of the sector `[φ_{k/2}]`. -/
  label : M.decomposition.Label
  exists_isHighestWeightVector : ∃ w, M.chiralAlgebra.IsHighestWeightVector
    (M.decomposition.action label) w ((k : ℂ) / 4)
  /-- The extended chiral algebra on `A ⊕ [φ_{k/2}]`. -/
  ext : ChiralAlgebra (V × M.decomposition.Sector label)
  ext_vacuum : ext.vacuum = (M.chiralAlgebra.vacuum, 0)
  ext_conformalVector : ext.conformalVector = (M.chiralAlgebra.conformalVector, 0)
  ncoeff_ext_field : ∀ (a : V) (n : ℤ) (x : V) (y : M.decomposition.Sector label),
    ncoeff (ext.field (a, 0)) n (x, y) =
      (ncoeff (M.chiralAlgebra.field a) n x, ncoeff (M.decomposition.action label a) n y)
  /-- `W × W ∋ 1`: some product `W_(n) W'` has a nonzero component in `A`. -/
  exists_ncoeff_fst_ne_zero : ∃ (y y' : M.decomposition.Sector label) (n : ℤ),
    (ncoeff (ext.field ((0 : V), y)) n ((0 : V), y')).1 ≠ 0
  /-- `W × W ⊆ A`: the products `W_(n) W'` have no component in `[φ_{k/2}]`. -/
  ncoeff_snd_eq_zero : ∀ (y y' : M.decomposition.Sector label) (n : ℤ),
    (ncoeff (ext.field ((0 : V), y)) n ((0 : V), y')).2 = 0

end WZWModel

namespace CFT

/-- The `ℤ₂` charge of the level-`k` `SU(2)` representation `[φ_j]`, indexed by `n = 2j ≤ k`: even
(`0`) for `j < k/4`, odd (`1`) for `j > k/4`, and `none` for `j = k/4`, which doubles in the `D`
series and is treated separately. Meaningful for `k ≡ 0 (mod 4)`.
See more: Dijkgraaf thesis, §4.3.1, p. 48 (prose).
Catalogue: qt-def-z2-grading-of-su-2-affine-representations-in-the-d-series. -/
def su2DSeriesGrading (k : ℕ) (n : Fin (k + 1)) : Option (ZMod 2) :=
  if 2 * (n : ℕ) < k then some 0 else if k < 2 * (n : ℕ) then some 1 else none

namespace RadialQuantization

variable {Φ H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The part of charge `s` of the three-point vertex `|V⟩` for a `ℤ₂` grading `p` of the fields:
the matrix elements `V^α_{βγ}` with `p α + p β + p γ = s`, the others set to `0`, so that
`|V⟩ = |V⟩₊ + |V⟩₋` (4.36) with `|V⟩₊` the part `s = 0` and `|V⟩₋` the part `s = 1`.
See more: Dijkgraaf thesis, Eq. (4.36), p. 48.
Catalogue: qt-def-even-odd-decomposition-of-the-interaction-vertex. -/
def threePointVertexPart (Q : RadialQuantization Φ H) (p : Φ → ZMod 2) (s : ZMod 2)
    (α β γ : Φ) : ℂ :=
  if p α + p β + p γ = s then Q.threePointVertex α β γ else 0

end RadialQuantization

end CFT
