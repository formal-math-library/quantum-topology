import Canon.Skein.Hecke.RibbonCategory
import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Lie.Classical
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Matrix.IsDiag

open Finset YoungDiagram Homfly Homfly.LabelledFramedPoints HeckeAlgebra TensorProduct
open scoped DirectSum

noncomputable section

namespace LieAlgebra.SpecialLinear

variable (n R : Type*) [DecidableEq n] [Fintype n] [CommRing R]

/-- The Cartan subalgebra `𝔥 = ⊕ C H_i` of `sl(N)`: its diagonal (traceless) matrices.
See more: andersen-ueno-rt-from-cft, p. 22, prose.
Catalogue: qt-con-root-space-decomposition-of-sl-n-c. -/
def cartan : LieSubalgebra R (sl n R) where
  carrier := {A | (A : Matrix n n R).IsDiag}
  add_mem' ha hb := Matrix.IsDiag.add ha hb
  zero_mem' := Matrix.isDiag_zero
  smul_mem' c _ ha := Matrix.IsDiag.smul c ha
  lie_mem' {A B} ha hb := by
    have ha : (A : Matrix n n R).IsDiag := ha
    have hb : (B : Matrix n n R).IsDiag := hb
    change (⁅A, B⁆ : sl n R).val.IsDiag
    rw [sl_bracket, ← ha.diagonal_diag, ← hb.diagonal_diag, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    exact (Matrix.isDiag_diagonal _).sub (Matrix.isDiag_diagonal _)

/-- `𝔥` is abelian (diagonal matrices commute), hence nilpotent, so the root spaces
`LieAlgebra.rootSpace (cartan n K) χ` are defined.
See more: andersen-ueno-rt-from-cft, p. 22, prose.
Catalogue: qt-con-root-space-decomposition-of-sl-n-c. -/
instance : IsLieAbelian (cartan n R) where
  trivial A B := by
    have ha : ((A : sl n R) : Matrix n n R).IsDiag := A.2
    have hb : ((B : sl n R) : Matrix n n R).IsDiag := B.2
    refine Subtype.ext (Subtype.ext ?_)
    change ((A : sl n R) : Matrix n n R) * (B : sl n R) - (B : sl n R) * (A : sl n R) = 0
    rw [← ha.diagonal_diag, ← hb.diagonal_diag, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal, sub_eq_zero]
    simp only [mul_comm]

variable {n R}

/-- The coordinate `ε_i ∈ 𝔥^*`, `ε_i(H) = H_ii` (restriction of the dual basis of `⊕_i C E_ii`).
See more: andersen-ueno-rt-from-cft, p. 22, prose.
Catalogue: qt-con-root-space-decomposition-of-sl-n-c. -/
def diagCoord (i : n) : cartan n R →ₗ[R] R where
  toFun H := ((H : sl n R) : Matrix n n R) i i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The root `α_ij = ε_i − ε_j`; for `i ≠ j` the root space of `α_ij` is spanned by `E_ij`.
See more: andersen-ueno-rt-from-cft, p. 22, prose.
Catalogue: qt-con-root-space-decomposition-of-sl-n-c. -/
def root (i j : n) : cartan n R →ₗ[R] R := diagCoord i - diagCoord j

variable (n R) in
/-- The root system `Δ = {α_ij | i ≠ j}` of `(sl(N), 𝔥)`.
See more: andersen-ueno-rt-from-cft, p. 22, prose.
Catalogue: qt-con-root-space-decomposition-of-sl-n-c. -/
def roots : Set (cartan n R →ₗ[R] R) := {χ | ∃ i j, i ≠ j ∧ χ = root i j}

/-- The simple root `α_i = ε_i − ε_{i+1}`, `i = 1, …, N − 1` (here `0, …, N − 2`).
See more: andersen-ueno-rt-from-cft, p. 22, prose.
Catalogue: qt-con-root-space-decomposition-of-sl-n-c. -/
def simpleRoot {N : ℕ} (i : Fin (N - 1)) : cartan (Fin N) R →ₗ[R] R :=
  root ⟨i, by omega⟩ ⟨i + 1, by omega⟩

/-- The coroot `H_i = E_ii − E_{i+1,i+1} ∈ 𝔥`, `i = 1, …, N − 1` (here `0, …, N − 2`).
See more: andersen-ueno-rt-from-cft, p. 22, prose.
Catalogue: qt-con-root-space-decomposition-of-sl-n-c. -/
def coroot {N : ℕ} (i : Fin (N - 1)) : cartan (Fin N) R :=
  ⟨singleSubSingle ⟨i, by omega⟩ ⟨i + 1, by omega⟩ 1, fun a b hab => by
    have key : ∀ c : Fin N, ¬(c = a ∧ c = b) := fun c h => hab (h.1.symm.trans h.2)
    simp only [val_singleSubSingle, Matrix.sub_apply, Matrix.single_apply, key, if_false,
      sub_zero]⟩

end LieAlgebra.SpecialLinear

open LieAlgebra.SpecialLinear

/-- The weight `Σ_i λ_i ε_i ∈ 𝔥^*` of `sl(N)` of a Young diagram (row lengths `λ_i`), the
highest weight of the `SU(N)`-representation labelled by `λ`; `□` is the defining
representation `Fin N → R` (Mathlib's `LieModule (Matrix _ _ R) (Fin N → R)`), of weight `ε_1`.
See more: andersen-ueno-rt-from-cft, p. 23, prose.
Catalogue: qt-def-defining-standard-vector-representation-of-su-n. -/
def YoungDiagram.diagWeight (R : Type*) [CommRing R] (N : ℕ) (μ : YoungDiagram) :
    cartan (Fin N) R →ₗ[R] R :=
  ∑ i : Fin N, (μ.rowLen i : R) • diagCoord i

namespace Homfly

variable {N K : ℕ}

/-- The vacua `H_K^{SU(N)}(λ, 0) = π_λ H_K^{SU(N)}(λ̃, 0)`: the purified morphisms from `λ` to
the empty object `0` (no points; the object `n` for `n = 0`), computed on the expansion
`λ̃ = E(λ)` (`hom α β = π_α H(E α, E β) π_β`).
See more: andersen-ueno-rt-from-cft, p. 26, prose ('By definition').
Catalogue: qt-def-h-k-su-n-0-via-the-expansion. -/
abbrev CompletedHeckeCategory.vacua {k : Type*} [Field k] {x : kˣ}
    (C : CompletedHeckeCategory x N K) (T : ∀ ℓ, MarkovTrace x N ℓ)
    (α : LabelledFramedPoints N K) : Type _ :=
  C.purifiedHom T α ⟨FramedPoints.empty, fun p => absurd p.2 (Finset.notMem_empty _),
    fun p => absurd p.2 (Finset.notMem_empty _)⟩

section Inductive

variable {Λ : Type*} [DecidableEq Λ] (H : ℕ → Λ → Type*) [∀ n l, AddCommGroup (H n l)]
  [∀ n l, Module ℂ (H n l)] (E : Λ → Λ → Type*) [∀ a b, AddCommGroup (E a b)]
  [∀ a b, Module ℂ (E a b)]

/-- The inductively defined preferred vector of a path `µ = ν_0, ν_1, …, ν_n = λ`: given spaces
`H n λ = H(µ ⊗ n, λ)`, vectors `w ν λ = w̃_{ν,λ} ∈ E ν λ = H(ν ⊗ 1, λ)`, splittings
`H(µ ⊗ (n+1), λ) ≅ ⊕_ν H(µ ⊗ n, ν) ⊗ H(ν ⊗ 1, λ)` and `base λ ∈ H(µ ⊗ 0, λ)`, the vector of the
path is the preimage of `v_{path'} ⊗ w̃_{ν_n, λ}` in the `ν_n`-summand.
See more: andersen-ueno-rt-from-cft, p. 21, prose (just after Proposition 5.1).
Catalogue: qt-con-inductive-construction-of-preferred-bases-of-h-k-su-n-n. -/
def preferredVector (base : ∀ l, H 0 l) (w : ∀ ν l, E ν l)
    (split : ∀ n l, H (n + 1) l ≃ₗ[ℂ] ⨁ ν, H n ν ⊗[ℂ] E ν l) :
    ∀ n (p : Fin (n + 1) → Λ), H n (p (Fin.last n))
  | 0, p => base (p (Fin.last 0))
  | n + 1, p => (split n (p (Fin.last (n + 1)))).symm
      (DirectSum.of (fun ν => H n ν ⊗[ℂ] E ν (p (Fin.last (n + 1)))) (p (Fin.last n).castSucc)
        (preferredVector base w split n (Fin.init p) ⊗ₜ w _ _))

end Inductive

/-- The preferred basis `w̃_t = Ψ⁻¹(w_t)`, `t ∈ T_n(λ)`, of `H_K^{SU(N)}(n, λ)`, for an
`H_n`-isomorphism `Ψ = Ψ^{lN,K}_{n,λ} : H_K^{SU(N)}(n, λ) → V_{(λ)_n}^{N,K+N}`,
`Ψ[e_i f] = π(e_i)Ψ[f]` (hypothesis `_hΨ`, the clause `WenzlIsomorphism.map_idempotent`).
Such `Ψ` is unique up to scale, so `w̃` is determined up to one common scalar. Stated at the
source's parameter for `(N, K)`, `andersenUenoParameter N K`, with no other parameter in the
header: the source fixes this parameter once, and defines Wenzl's operator only at it. The
completed Hecke category `C`, the traces `T` and the idempotents `e_i` of the hypothesis `_hΨ` are
taken at that parameter; the Hecke algebra, its idempotents, the Markov traces and the completed
Hecke category themselves are defined for every unit `x` of every field.
See more: Andersen–Ueno, p. 21, prose.
Catalogue: qt-def-preferred-basis-vectors-w-t. -/
def CompletedHeckeCategory.preferredBasis
    (C : CompletedHeckeCategory (andersenUenoParameter N K) N K)
    (T : ∀ ℓ, MarkovTrace (andersenUenoParameter N K) N ℓ) {μ : YoungDiagram}
    (hμ : μ ∈ admissible N K)
    (h : box ∈ admissible N K) {n : ℕ} (Ψ : C.purifiedHom T (boxes n h) (single μ hμ) ≃ₗ[ℂ]
      wenzlSpace N K (attachedDiagram N n μ hμ.2.le) n)
    (_hΨ : ∀ i (f g : C.hom (boxes n h) (single μ hμ)),
      g.1 = C.comp _ _ _ (C.heckeRep n h (idempotent (andersenUenoParameter N K) N n i)) f.1 →
        Ψ (Submodule.Quotient.mk g) =
          wenzlGenerator N K _ n i (Ψ (Submodule.Quotient.mk f))) :
    Module.Basis (WenzlTableau N K (attachedDiagram N n μ hμ.2.le) n) ℂ
      (C.purifiedHom T (boxes n h) (single μ hμ)) :=
  (wenzlBasis N K _ n).map Ψ.symm

end Homfly
