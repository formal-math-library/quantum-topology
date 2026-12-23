import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.Graded
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Map

open DirectSum TensorProduct

noncomputable section

universe u v w

/-- The space of semi-infinite forms `Λ^{∞/2} g^∨` of a `ℤ`-graded space `g = ⊕ₙ gₙ`, cut at `s`:
the exterior algebra on `(⊕_{n<s} gₙ^*) × (⊕_{n≥s} gₙ)`. The unit is the vacuum monomial
`∧_{n≥s} (top form of gₙ^*)`; a covector of degree `< s` is wedged onto it, a vector of degree
`≥ s` records a covector removed from the tail, so the monomials are exactly the semi-infinite
wedges `e_{i₁} ∧ e_{i₂} ∧ ⋯` with `i_{k+1} = i_k + 1` for `k ≫ 0`.
See more: none live (retired: drinfeld-icm-1986 §8.2, p. 834); construction as `Spin(g, g_{<s})` in
Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody algebras, §19.8.
Catalogue: qt-def-semi-infinite-exterior-power. -/
abbrev SemiInfiniteForms (K : Type u) [Field K] (g : ℤ → Type v) [∀ n, AddCommGroup (g n)]
    [∀ n, Module K (g n)] (s : ℤ) : Type _ :=
  ExteriorAlgebra K ((⨁ n : {n : ℤ // n < s}, Module.Dual K (g n)) × ⨁ n : {n : ℤ // s ≤ n}, g n)

namespace SemiInfiniteForms

variable (K : Type u) [Field K] (g : ℤ → Type v) [∀ n, AddCommGroup (g n)] [∀ n, Module K (g n)]
  (s : ℤ)

/-- The charge-`c` subspace of `Λ^{∞/2} g^∨`: spanned by `a` covectors of degree `< s` times `b`
vectors of degree `≥ s` with `a - b = c`. The vacuum has charge `0`; wedging a covector raises the
charge by one, removing one from the tail lowers it by one.
See more: none; Frenkel–Gaitsgory §19.8 (grading).
Catalogue: qt-def-semi-infinite-exterior-power. -/
def charge (c : ℤ) : Submodule K (SemiInfiniteForms K g s) :=
  ⨆ (a : ℕ) (b : ℕ) (_ : (a : ℤ) - b = c),
    LinearMap.range ((ExteriorAlgebra.ι K : _ →ₗ[K] SemiInfiniteForms K g s) ∘ₗ
        LinearMap.inl K _ _) ^ a *
      LinearMap.range ((ExteriorAlgebra.ι K : _ →ₗ[K] SemiInfiniteForms K g s) ∘ₗ
        LinearMap.inr K _ _) ^ b

/-- The annihilation operator `i(x)` of a homogeneous `x ∈ gₙ` on `Λ^{∞/2} g^∨`: contraction with
`x` on the covectors if `n < s`, wedging `x` on (removing its dual from the tail) if `n ≥ s`.
See more: none; Frenkel–Gaitsgory §19.8 (`i`).
Catalogue: qt-def-semi-infinite-exterior-power. -/
def annihilation (n : ℤ) (x : g n) : Module.End K (SemiInfiniteForms K g s) :=
  if h : n < s then
    CliffordAlgebra.contractLeft (Q := 0) ((LinearMap.applyₗ x ∘ₗ
      DirectSum.component K {n : ℤ // n < s} (fun m => Module.Dual K (g m)) ⟨n, h⟩) ∘ₗ
        LinearMap.fst K _ _)
  else
    LinearMap.mulLeft K (ExteriorAlgebra.ι K ((0 : ⨁ m : {n : ℤ // n < s}, Module.Dual K (g m)),
      DirectSum.lof K {n : ℤ // s ≤ n} (fun m => g m) ⟨n, not_lt.mp h⟩ x))

/-- The creation operator `i*(φ)` of a homogeneous covector `φ ∈ gₙ^*` on `Λ^{∞/2} g^∨`: wedging
`φ` on if `n < s`, contraction with `φ` (restoring it to the tail) if `n ≥ s`.
See more: none; Frenkel–Gaitsgory §19.8 (`i*`).
Catalogue: qt-def-semi-infinite-exterior-power. -/
def creation (n : ℤ) (φ : Module.Dual K (g n)) : Module.End K (SemiInfiniteForms K g s) :=
  if h : n < s then
    LinearMap.mulLeft K (ExteriorAlgebra.ι K
      (DirectSum.lof K {n : ℤ // n < s} (fun m => Module.Dual K (g m)) ⟨n, h⟩ φ,
        (0 : ⨁ m : {n : ℤ // s ≤ n}, g m)))
  else
    CliffordAlgebra.contractLeft (Q := 0) ((φ ∘ₗ
      DirectSum.component K {n : ℤ // s ≤ n} (fun m => g m) ⟨n, not_lt.mp h⟩) ∘ₗ
        LinearMap.snd K _ _)

end SemiInfiniteForms

open SemiInfiniteForms

variable {K : Type u} [Field K] {L : Type v} [LieRing L] [LieAlgebra K L] (𝓖 : ℤ → Submodule K L)
  [GradedLieAlgebra 𝓖] (s : ℤ) (V : Type w) [AddCommGroup V] [Module K V] [LieRingModule L V]
  [LieModule K L V]

/-- The bracket with a homogeneous `x ∈ gₘ`, as a linear map `gₙ → g_{m+n}` of graded pieces.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §18.1, unnumbered.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §10.1, unnumbered.
Catalogue: qt-def-semi-infinite-brst-cohomology. -/
def GradedLieAlgebra.adRestrict {m : ℤ} (x : 𝓖 m) (n : ℤ) : 𝓖 n →ₗ[K] 𝓖 (m + n) where
  toFun y := ⟨⁅(x : L), (y : L)⁆, SetLike.GradedBracket.bracket_mem x.2 y.2⟩
  map_add' _ _ := by ext; simp only [Submodule.coe_add, lie_add, AddMemClass.mk_add_mk]
  map_smul' _ _ := by
    ext; simp only [SetLike.val_smul, lie_smul, RingHom.id_apply, SetLike.mk_smul_mk]

/-- The diagonal action `Lie(x) = spin(x) ⊗ 1 + 1 ⊗ x_V` on `Λ^{∞/2} g^∨ ⊗ V`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §18.1, unnumbered.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §10.1, unnumbered.
Catalogue: qt-def-semi-infinite-brst-cohomology. -/
def semiInfiniteDiagonal (spin : L →ₗ[K] Module.End K (SemiInfiniteForms K (fun n => 𝓖 n) s))
    (x : L) : Module.End K (SemiInfiniteForms K (fun n => 𝓖 n) s ⊗[K] V) :=
  (spin x).rTensor V + (LieModule.toEnd K L V x).lTensor _

/-- The charge-`c` part `Λ^{∞/2}_c g^∨ ⊗ V` of the semi-infinite complex.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §18.1, unnumbered.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §10.1, unnumbered.
Catalogue: qt-def-semi-infinite-brst-cohomology. -/
def semiInfiniteComplexCharge (c : ℤ) :
    Submodule K (SemiInfiniteForms K (fun n => 𝓖 n) s ⊗[K] V) :=
  LinearMap.range ((charge K (fun n => 𝓖 n) s c).subtype.rTensor V)

/-- Feigin's semi-infinite complex `C^{∞/2}(g, V) = Λ^{∞/2} g^∨ ⊗ V` of a `ℤ`-graded Lie algebra
with finite-dimensional pieces: `spin` is an action of `g` on the forms (its commutators with
`i(y)`, `i*(φ)` are `i([x, y])`, `i*(x · φ)`), the diagonal action `Lie = spin ⊗ 1 + 1 ⊗ ρ_V` is
a representation (`diagonal_lie`), and `d` is a charge-one differential with `d² = 0` and
`[d, i(y)] = Lie(y)`.

`V` is an honest `g`-module, so the cross terms of `diagonal_lie` cancel: for `V ≠ 0` the law says
exactly that `spin` is itself a representation of `g`
(`SemiInfiniteComplex.Sanity.diagonal_lie_iff_spin_lie`). The structure therefore requires the
Tate class of the grading to vanish (as the source's `H²(g) = 0` does). `V` is an honest
`L`-module. On a central extension the level is the action of the central element, and `spin`
may absorb the Tate cocycle `γ` by a linear functional `α` with `α([x, y]) = -γ(x, y)` (not a
character). For `L = Vir` (`C ∈ 𝓖 0`), `spin` = normal-ordered action + `α` with
`α(C) = -26` is a representation, the diagonal action is one for every `Vir`-module `V`,
`Lie(C) = c_V - 26`, and for `c_V = 26` the relative complex over `ℂC` is the standard BRST
complex. For a grading whose Tate class is nonzero and is not split by a central extension
(the Witt algebra, loop algebras of simple Lie algebras), taken without the extension and with
`V ≠ 0`, there is no such structure.

`spin` is an explicit parameter, the *semi-infinite structure* (Frenkel–Garland–Zuckerman's `β`):
its laws determine it only up to adding `λ(x) • 1` for a character `λ` of `g`, and the cohomology
depends on that choice, since `spin + λ` on `V` is `spin` on `V ⊗ K_λ`. Frenkel–Gaitsgory's
`H^{∞/2}(g, V)` is the canonical normalisation, `spin` the normal-ordered action of the Tate
extension (for an abelian `g` below the cut, the coadjoint action `spin = 0`). For the line in
degree `0`, cut `1`, with coefficients in a nontrivial character, `spin = 0` gives
`H^{∞/2+0} = H⁰(K, K_χ) = 0`, while `spin = -χ`, `d = 0` gives `H^{∞/2+0} ≠ 0`
(`SemiInfiniteComplex.Sanity.cohomology_zero_line_character`).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §18.1, unnumbered.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §10.1, unnumbered.
Catalogue: qt-def-semi-infinite-brst-cohomology. -/
structure SemiInfiniteComplex [∀ n, FiniteDimensional K (𝓖 n)] where
  /-- The semi-infinite structure: the action of `g` on `Λ^{∞/2} g^∨` through the Tate central
  extension, fixed by the laws below up to a character of `g` (a parameter of the cohomology). -/
  spin : L →ₗ[K] Module.End K (SemiInfiniteForms K (fun n => 𝓖 n) s)
  spin_annihilation : ∀ {m n : ℤ} (x : 𝓖 m) (y : 𝓖 n),
    spin x * annihilation K (fun n => 𝓖 n) s n y - annihilation K (fun n => 𝓖 n) s n y * spin x =
      annihilation K (fun n => 𝓖 n) s (m + n) (GradedLieAlgebra.adRestrict 𝓖 x n y)
  spin_creation : ∀ {m n : ℤ} (x : 𝓖 m) (φ : Module.Dual K (𝓖 (m + n))),
    spin x * creation K (fun n => 𝓖 n) s (m + n) φ -
        creation K (fun n => 𝓖 n) s (m + n) φ * spin x =
      creation K (fun n => 𝓖 n) s n (-(φ ∘ₗ GradedLieAlgebra.adRestrict 𝓖 x n))
  diagonal_lie : ∀ (x y : L) (w : SemiInfiniteForms K (fun n => 𝓖 n) s ⊗[K] V),
    semiInfiniteDiagonal 𝓖 s V spin x (semiInfiniteDiagonal 𝓖 s V spin y w) -
      semiInfiniteDiagonal 𝓖 s V spin y (semiInfiniteDiagonal 𝓖 s V spin x w) =
        semiInfiniteDiagonal 𝓖 s V spin ⁅x, y⁆ w
  /-- The BRST differential. -/
  d : Module.End K (SemiInfiniteForms K (fun n => 𝓖 n) s ⊗[K] V)
  d_d : ∀ w, d (d w) = 0
  d_annihilation : ∀ {n : ℤ} (y : 𝓖 n) (w : SemiInfiniteForms K (fun n => 𝓖 n) s ⊗[K] V),
    d ((annihilation K (fun n => 𝓖 n) s n y).rTensor V w) +
      (annihilation K (fun n => 𝓖 n) s n y).rTensor V (d w) = semiInfiniteDiagonal 𝓖 s V spin y w
  d_charge : ∀ c : ℤ,
    (semiInfiniteComplexCharge 𝓖 s V c).map d ≤ semiInfiniteComplexCharge 𝓖 s V (c + 1)

namespace SemiInfiniteComplex

variable {𝓖 s V} [∀ n, FiniteDimensional K (𝓖 n)] (C : SemiInfiniteComplex 𝓖 s V)

/-- The semi-infinite cocycles of charge `c`: `ker d ∩ C^{∞/2+c}`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §18.1, unnumbered.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §10.1, unnumbered.
Catalogue: qt-def-semi-infinite-brst-cohomology. -/
def cycles (c : ℤ) : Submodule K (SemiInfiniteForms K (fun n => 𝓖 n) s ⊗[K] V) :=
  LinearMap.ker C.d ⊓ semiInfiniteComplexCharge 𝓖 s V c

/-- The semi-infinite coboundaries of charge `c`: `d (C^{∞/2+c-1})`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §18.1, unnumbered.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §10.1, unnumbered.
Catalogue: qt-def-semi-infinite-brst-cohomology. -/
def boundaries (c : ℤ) : Submodule K (SemiInfiniteForms K (fun n => 𝓖 n) s ⊗[K] V) :=
  (semiInfiniteComplexCharge 𝓖 s V (c - 1)).map C.d

/-- The semi-infinite cohomology `H^{∞/2+c}(g, V)`: cocycles modulo coboundaries in charge `c`,
realised as the image of the cocycles in `(Λ^{∞/2} g^∨ ⊗ V) ⧸ B_c` (equal to `Z_c ⧸ B_c`, as
`B_c ≤ Z_c`).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §18.1, unnumbered.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §10.1, unnumbered.
Catalogue: qt-def-semi-infinite-brst-cohomology. -/
abbrev cohomology (c : ℤ) : Type _ :=
  ↥((C.cycles c).map (C.boundaries c).mkQ)

/-- The relative subcomplex for a Lie subalgebra `𝔥` (meant inside `g₀`): the vectors killed by
`i(y)` and by `Lie(y)` for every `y ∈ 𝔥 ∩ g₀`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §18.1, unnumbered.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §10.1, unnumbered.
Catalogue: qt-def-semi-infinite-brst-cohomology. -/
def relativeSubcomplex (𝔥 : LieSubalgebra K L) :
    Submodule K (SemiInfiniteForms K (fun n => 𝓖 n) s ⊗[K] V) :=
  ⨅ (y : 𝓖 0) (_ : (y : L) ∈ 𝔥), LinearMap.ker ((annihilation K (fun n => 𝓖 n) s 0 y).rTensor V) ⊓
    LinearMap.ker (semiInfiniteDiagonal 𝓖 s V C.spin y)

/-- The relative semi-infinite cohomology `H^{∞/2+c}(g, 𝔥; V)`: relative cocycles modulo
`d` of the relative cochains of charge `c - 1`, realised as an image in a quotient as above.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §18.1, unnumbered.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac–Moody
algebras, §10.1, unnumbered.
Catalogue: qt-def-semi-infinite-brst-cohomology. -/
abbrev relativeCohomology (𝔥 : LieSubalgebra K L) (c : ℤ) : Type _ :=
  ↥((C.cycles c ⊓ C.relativeSubcomplex 𝔥).map
    ((semiInfiniteComplexCharge 𝓖 s V (c - 1) ⊓ C.relativeSubcomplex 𝔥).map C.d).mkQ)

end SemiInfiniteComplex
