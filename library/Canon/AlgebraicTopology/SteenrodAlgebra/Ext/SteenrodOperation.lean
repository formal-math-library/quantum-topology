import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Module.Submodule.Bilinear
import Mathlib.Data.Finset.NatAntidiagonal
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps

universe u v w

open TensorProduct

local notation "𝔽₂" => ZMod 2

namespace Bialgebra

variable {Γ : Type u} [Ring Γ] [Bialgebra 𝔽₂ Γ]

/-- The diagonal action of a bialgebra `Γ` on `M ⊗ N`, `γ · (m ⊗ n) = Σ γ' m ⊗ γ'' n`, for
`Δγ = Σ γ' ⊗ γ''`: the action on `C_* ⊗ C_*` in the construction of `Sq^i`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §1.3, unnumbered construction (prose).
Catalogue: ht-con-steenrod-operations-on-ext-over-a-hopf-algebra. -/
noncomputable def diagonalAction {M N : Type*} [AddCommGroup M] [Module 𝔽₂ M] [AddCommGroup N]
    [Module 𝔽₂ N] (ρM : Γ →ₐ[𝔽₂] Module.End 𝔽₂ M) (ρN : Γ →ₐ[𝔽₂] Module.End 𝔽₂ N) :
    Γ →ₐ[𝔽₂] Module.End 𝔽₂ (M ⊗[𝔽₂] N) :=
  (Module.endTensorEndAlgHom (R := 𝔽₂) (S := 𝔽₂) (A := 𝔽₂)).comp
    ((Algebra.TensorProduct.map ρM ρN).comp (comulAlgHom 𝔽₂ Γ))

variable (Γ) in
/-- The `Γ`-linear cochains `Hom_Γ(K, 𝔽₂)` on a `Γ`-module `K`, `𝔽₂` the trivial module (`Γ` acting
through the counit `ε`): the `𝔽₂`-linear `x : K → 𝔽₂` with `x (γ • a) = ε(γ) x(a)`. For `K = C_s`
these are the cochains whose cohomology is `Ext^s_Γ(L, 𝔽₂)`; the cocycles `x : C_s → Σ^t 𝔽₂` of
the source, and the coboundaries, are taken here.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §1.3, unnumbered construction (prose).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 79, unnumbered (prose).
Catalogue: ht-con-steenrod-operations-on-ext-over-a-hopf-algebra. -/
def equivariantCochains (K : Type*) [AddCommGroup K] [Module Γ K] [Module 𝔽₂ K]
    [IsScalarTower 𝔽₂ Γ K] : Submodule 𝔽₂ (K →ₗ[𝔽₂] 𝔽₂) where
  carrier := {x | ∀ (γ : Γ) (a : K), x (γ • a) = Coalgebra.counit (R := 𝔽₂) γ * x a}
  add_mem' {x y} hx hy γ a := by simp only [LinearMap.add_apply, hx γ a, hy γ a, mul_add]
  zero_mem' γ a := by simp only [LinearMap.zero_apply, mul_zero]
  smul_mem' c x hx γ a := by
    simp only [LinearMap.smul_apply, hx γ a, smul_eq_mul]; ring

/-- An augmented resolution `⋯ → C_1 → C_0 → L → 0` of a `Γ`-module `L` (action `ρ`) by
`Γ`-modules: `Γ`-linear boundaries, a `Γ`-linear augmentation onto `L`, exact everywhere. For `Γ`
graded by `𝒜` and `L` by `ℒ`, each `C_n` is graded (`gr n`, a direct sum decomposition, with
`𝒜 i · gr n t ⊆ gr n (i + t)`), and `∂` and the augmentation have internal degree `0`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §1.3, unnumbered construction (prose).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 79, unnumbered (prose).
Catalogue: ht-con-steenrod-operations-on-ext-over-a-hopf-algebra. -/
structure Resolution (𝒜 : ℕ → Submodule 𝔽₂ Γ) (C : ℕ → Type v) [∀ n, AddCommGroup (C n)]
    [∀ n, Module Γ (C n)] [∀ n, Module 𝔽₂ (C n)] [∀ n, IsScalarTower 𝔽₂ Γ (C n)] (L : Type w)
    [AddCommGroup L] [Module 𝔽₂ L] (ℒ : ℕ → Submodule 𝔽₂ L) (ρ : Γ →ₐ[𝔽₂] Module.End 𝔽₂ L) where
  /-- The boundary `∂ : C_{n+1} → C_n`. -/
  d : (n : ℕ) → C (n + 1) →ₗ[Γ] C n
  /-- The augmentation `C_0 → L`. -/
  aug : C 0 →ₗ[𝔽₂] L
  aug_smul (γ : Γ) (a : C 0) : aug (γ • a) = ρ γ (aug a)
  aug_surjective : Function.Surjective aug
  ker_aug : LinearMap.ker aug = (LinearMap.range (d 0)).restrictScalars 𝔽₂
  exact (n : ℕ) : LinearMap.ker (d n) = LinearMap.range (d (n + 1))
  /-- The internal grading: `gr n t` is the summand of `C_n` of internal degree `t`. -/
  gr : (n t : ℕ) → Submodule 𝔽₂ (C n)
  isInternal_gr (n : ℕ) : DirectSum.IsInternal (gr n)
  smul_mem_gr (n i t : ℕ) (γ : Γ) (a : C n) : γ ∈ 𝒜 i → a ∈ gr n t → γ • a ∈ gr n (i + t)
  d_mem_gr (n t : ℕ) (a : C (n + 1)) : a ∈ gr (n + 1) t → d n a ∈ gr n t
  aug_mem (t : ℕ) (a : C 0) : a ∈ gr 0 t → aug a ∈ ℒ t

section Diagonal

variable {C K : ℕ → Type v} [∀ n, AddCommGroup (C n)] [∀ n, Module Γ (C n)]
  [∀ n, Module 𝔽₂ (C n)] [∀ n, IsScalarTower 𝔽₂ Γ (C n)] [∀ n, AddCommGroup (K n)]
  [∀ n, Module Γ (K n)] [∀ n, Module 𝔽₂ (K n)] [∀ n, IsScalarTower 𝔽₂ Γ (K n)]
  {𝒜 : ℕ → Submodule 𝔽₂ Γ}
  {L M : Type w} [AddCommGroup L] [Module 𝔽₂ L] [AddCommGroup M] [Module 𝔽₂ M]
  {ℒ : ℕ → Submodule 𝔽₂ L} {ℳ : ℕ → Submodule 𝔽₂ M}
  {ρL : Γ →ₐ[𝔽₂] Module.End 𝔽₂ L} {ρM : Γ →ₐ[𝔽₂] Module.End 𝔽₂ M}

/-- A `Σ₂`-equivariant chain map `Δ : W_* ⊗ C_* → K_* ⊗ K_*` of `Γ`-complexes covering
`ψ : L → M ⊗ M`, by its components `D i n p q = Δ(e_i ⊗ -) : C_n → K_p ⊗ K_q`: `Γ`-linear
for the diagonal action, `D_0` a chain map covering `ψ`, and `∂D_i + D_i∂ = D_{i-1} + τD_{i-1}`;
of internal degree `0`: `D i n p q` sends `gr n t` into `∑_{t₁ + t₂ = t} gr p t₁ ⊗ gr q t₂`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 77-78, unnumbered (prose).
Catalogue: ht-con-nassau-s-method-for-computing-steenrod-operations-via-a-fini. -/
structure SquaringDiagonal (P : Resolution 𝒜 C L ℒ ρL) (Q : Resolution 𝒜 K M ℳ ρM)
    (ψ : L →ₗ[𝔽₂] M ⊗[𝔽₂] M) where
  /-- The component `C_n → K_p ⊗ K_q` of `Δ(e_i ⊗ -)`. -/
  D : (i n p q : ℕ) → C n →ₗ[𝔽₂] K p ⊗[𝔽₂] K q
  support (i n p q : ℕ) : p + q ≠ n + i → D i n p q = 0
  equivariant (i n p q : ℕ) (γ : Γ) (a : C n) : D i n p q (γ • a) =
    diagonalAction (Γ := Γ) (Algebra.lsmul 𝔽₂ 𝔽₂ (K p)) (Algebra.lsmul 𝔽₂ 𝔽₂ (K q)) γ
      (D i n p q a)
  covers : TensorProduct.map Q.aug Q.aug ∘ₗ D 0 0 0 0 = ψ ∘ₗ P.aug
  chain (n p q : ℕ) :
    ((Q.d p).restrictScalars 𝔽₂).rTensor (K q) ∘ₗ D 0 (n + 1) (p + 1) q +
      ((Q.d q).restrictScalars 𝔽₂).lTensor (K p) ∘ₗ D 0 (n + 1) p (q + 1) =
    D 0 n p q ∘ₗ (P.d n).restrictScalars 𝔽₂
  homotopy_zero (i p q : ℕ) :
    ((Q.d p).restrictScalars 𝔽₂).rTensor (K q) ∘ₗ D (i + 1) 0 (p + 1) q +
      ((Q.d q).restrictScalars 𝔽₂).lTensor (K p) ∘ₗ D (i + 1) 0 p (q + 1) =
    D i 0 p q + (TensorProduct.comm 𝔽₂ (K q) (K p)).toLinearMap ∘ₗ D i 0 q p
  homotopy_succ (i n p q : ℕ) :
    ((Q.d p).restrictScalars 𝔽₂).rTensor (K q) ∘ₗ D (i + 1) (n + 1) (p + 1) q +
      ((Q.d q).restrictScalars 𝔽₂).lTensor (K p) ∘ₗ D (i + 1) (n + 1) p (q + 1) +
      D (i + 1) n p q ∘ₗ (P.d n).restrictScalars 𝔽₂ =
    D i (n + 1) p q + (TensorProduct.comm 𝔽₂ (K q) (K p)).toLinearMap ∘ₗ D i (n + 1) q p
  D_mem_gr (i n p q t : ℕ) (a : C n) : a ∈ P.gr n t →
    D i n p q a ∈ ⨆ u ∈ Finset.antidiagonal t,
      Submodule.map₂ (TensorProduct.mk 𝔽₂ (K p) (K q)) (Q.gr p u.1) (Q.gr q u.2)

/-- The squaring operation on a `Γ`-linear cocycle `x : K_s → 𝔽₂`: the cochain
`Sq^j(x) = (x ⊗ x) ∘ D_{s-j} : C_{s+j} → 𝔽₂`, `a ↦ ⟨x ⊗ x, Δ(e_{s-j} ⊗ a)⟩`. It is defined on
every `𝔽₂`-linear `x`; the Steenrod operation is its restriction to the `Γ`-linear cochains
`equivariantCochains Γ (K s)`, which it sends into `equivariantCochains Γ (C (s + j))`. With
`K = C` it is the Steenrod operation `Sq^j`; with `x = y ∘ f` through `K` it is Nassau's
`(y ⊗ y) D_{s-j}`. If `x` has internal degree `t` (it vanishes on `gr s t'`, `t' ≠ t`), `Sq^j x`
has internal degree `2t`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §1.3, unnumbered construction (prose).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 79, unnumbered (prose).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 77-78, unnumbered (prose).
Catalogue: ht-con-steenrod-operations-on-ext-over-a-hopf-algebra. -/
noncomputable def SquaringDiagonal.sq {P : Resolution 𝒜 C L ℒ ρL} {Q : Resolution 𝒜 K M ℳ ρM}
    {ψ : L →ₗ[𝔽₂] M ⊗[𝔽₂] M} (S : SquaringDiagonal P Q ψ) (j : ℕ) {s : ℕ}
    (x : K s →ₗ[𝔽₂] 𝔽₂) : C (s + j) →ₗ[𝔽₂] 𝔽₂ :=
  LinearMap.mul' 𝔽₂ 𝔽₂ ∘ₗ TensorProduct.map x x ∘ₗ S.D (s - j) (s + j) s s

end Diagonal

/-- The data defining `Sq^i : Ext^{s,t}_Γ(L, 𝔽₂) → Ext^{s+i,2t}_Γ(L, 𝔽₂)` for a cocommutative
`Γ`-module coalgebra `L` over a cocommutative `Γ`: a free resolution `C_* → L` and a
`Σ₂`-equivariant diagonal `W_* ⊗ C_* → C_* ⊗ C_*` covering the coproduct of `L`. `L` is graded
by `ℒ` (a direct sum decomposition), with coproduct and counit of internal degree `0`. The
operation is `diagonal.sq` restricted to the `Γ`-linear cocycles (`equivariantCochains`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 79, unnumbered (prose).
Catalogue: ht-con-steenrod-operations-on-ext-over-a-hopf-algebra-2. -/
structure SquaringResolution [Coalgebra.IsCocomm 𝔽₂ Γ] (𝒜 : ℕ → Submodule 𝔽₂ Γ)
    (C : ℕ → Type v) [∀ n, AddCommGroup (C n)] [∀ n, Module Γ (C n)] [∀ n, Module 𝔽₂ (C n)]
    [∀ n, IsScalarTower 𝔽₂ Γ (C n)] (L : Type w) [AddCommGroup L] [Module 𝔽₂ L]
    [Coalgebra 𝔽₂ L] [Coalgebra.IsCocomm 𝔽₂ L] (ℒ : ℕ → Submodule 𝔽₂ L)
    (ρ : Γ →ₐ[𝔽₂] Module.End 𝔽₂ L) extends Resolution 𝒜 C L ℒ ρ where
  free (n : ℕ) : Module.Free Γ (C n)
  comul_smul (γ : Γ) : Coalgebra.comul ∘ₗ ρ γ = diagonalAction ρ ρ γ ∘ₗ Coalgebra.comul
  counit_smul (γ : Γ) : Coalgebra.counit ∘ₗ ρ γ = Coalgebra.counit (R := 𝔽₂) γ • Coalgebra.counit
  isInternal_grading : DirectSum.IsInternal ℒ
  comul_mem (t : ℕ) (l : L) : l ∈ ℒ t →
    Coalgebra.comul (R := 𝔽₂) l ∈ ⨆ u ∈ Finset.antidiagonal t,
      Submodule.map₂ (TensorProduct.mk 𝔽₂ L L) (ℒ u.1) (ℒ u.2)
  counit_mem (t : ℕ) (l : L) : l ∈ ℒ t → t ≠ 0 → Coalgebra.counit (R := 𝔽₂) l = 0
  /-- The `Σ₂`-equivariant diagonal covering `ψ : L → L ⊗ L`. -/
  diagonal : SquaringDiagonal toResolution toResolution Coalgebra.comul

/-- The data defining `Sq^i : Ext^{s,t}_Γ(𝔽₂, 𝔽₂) → Ext^{s+i,2t}_Γ(𝔽₂, 𝔽₂)`: the case `L = 𝔽₂`,
`Γ` acting through the counit and `𝔽₂` in internal degree `0`, of a free resolution of `𝔽₂` with
a `Σ₂`-equivariant diagonal. The operation is `diagonal.sq` restricted to the `Γ`-linear cocycles
(`equivariantCochains`).
See more: Bruner–Rognes, The Adams spectral sequence for tmf, §1.3, unnumbered construction (prose).
Catalogue: ht-con-steenrod-operations-on-ext-over-a-hopf-algebra. -/
abbrev ExtSquaring [Coalgebra.IsCocomm 𝔽₂ Γ] (𝒜 : ℕ → Submodule 𝔽₂ Γ) (C : ℕ → Type v)
    [∀ n, AddCommGroup (C n)] [∀ n, Module Γ (C n)] [∀ n, Module 𝔽₂ (C n)]
    [∀ n, IsScalarTower 𝔽₂ Γ (C n)] :=
  SquaringResolution 𝒜 C 𝔽₂ (fun t => if t = 0 then ⊤ else ⊥)
    ((Algebra.ofId 𝔽₂ (Module.End 𝔽₂ 𝔽₂)).comp (counitAlgHom 𝔽₂ Γ))

/-- The total squaring operation `Sq*(x) = (Sq^s x, Sq^{s-1} x, …, Sq^0 x)` of a `Γ`-linear
cocycle `x : C_s → 𝔽₂`: entry `k` is `Sq^{s-k}(x)`, in degree `s + (s - k)`; entry `0` is
`x² = Sq^s x`. For `x` of internal degree `t` every entry has internal degree `2t`. It is defined
on every `𝔽₂`-linear `x`; the total Steenrod operation is its restriction to the `Γ`-linear
cochains `equivariantCochains Γ (C s)`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Definition 1.19.
Catalogue: ht-def-total-squaring-operation-sq-x. -/
noncomputable def ExtSquaring.totalSq [Coalgebra.IsCocomm 𝔽₂ Γ] {𝒜 : ℕ → Submodule 𝔽₂ Γ}
    {C : ℕ → Type v} [∀ n, AddCommGroup (C n)] [∀ n, Module Γ (C n)] [∀ n, Module 𝔽₂ (C n)]
    [∀ n, IsScalarTower 𝔽₂ Γ (C n)] (S : ExtSquaring 𝒜 C) {s : ℕ} (x : C s →ₗ[𝔽₂] 𝔽₂) :
    Fin (s + 1) → Σ n, C n →ₗ[𝔽₂] 𝔽₂ :=
  fun k => ⟨s + (s - k), S.diagonal.sq (s - k) x⟩

end Bialgebra
