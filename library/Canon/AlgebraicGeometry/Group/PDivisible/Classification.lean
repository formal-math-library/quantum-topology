import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.RingTheory.FiniteLength
import Mathlib.RingTheory.WittVector.Isocrystal

open scoped Isocrystal TensorProduct

noncomputable section

namespace WittVector

variable (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [CharP k p] [PerfectRing k p]

/-- A Dieudonné module over a perfect field `k` of characteristic `p`: a finite free
`W(k)`-module `M` with a `φ`-linear isomorphism `φ_M : M[1/p] ≅ M[1/p]`, where
`M[1/p] = K(p, k) ⊗_{W(k)} M` and `φ` is induced by the `p`-th power Frobenius of `k`. The map
`φ_M` need not preserve the lattice `M`: the `p`-divisible groups give the Dieudonné modules with
`M ⊆ φ_M(M) ⊆ p⁻¹M`, such as `(W(k), p⁻¹φ)` for `μ_{p^∞}`.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §12.1, unnumbered, p. 99.
Catalogue: nt-def-dieudonn-module-2. -/
structure DieudonneModule (M : Type*) [AddCommGroup M] [Module (WittVector p k) M] where
  /-- `M` is free over `W(k)`. -/
  free : Module.Free (WittVector p k) M
  /-- `M` is finitely generated over `W(k)`. -/
  finite : Module.Finite (WittVector p k) M
  /-- The `φ`-linear isomorphism `φ_M : M[1/p] ≅ M[1/p]`. -/
  frobenius : K(p, k) ⊗[WittVector p k] M ≃ᶠˡ[p, k] K(p, k) ⊗[WittVector p k] M

/-- A Honda system over `W(k)`: a finite free `W(k)`-module `M`, a submodule `L` and a
`σ`-semilinear `F : M → M` with `pM ⊆ F(M)` such that the induced map `L/pL → M/F(M)` is an
isomorphism, i.e. `L + F(M) = M` and `L ∩ F(M) ⊆ pL`.
See more: Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, Definition 7.2.9, p. 94.
Catalogue: nt-def-honda-system. -/
structure HondaSystem (M : Type*) [AddCommGroup M] [Module (WittVector p k) M] where
  /-- `M` is free over `W(k)`. -/
  free : Module.Free (WittVector p k) M
  /-- `M` is finitely generated over `W(k)`. -/
  finite : Module.Finite (WittVector p k) M
  /-- The submodule `L`. -/
  hodge : Submodule (WittVector p k) M
  /-- The `σ`-semilinear endomorphism `F`. -/
  frobenius : M →ₛₗ[(WittVector.frobenius : WittVector p k →+* WittVector p k)] M
  /-- `pM ⊆ F(M)`. -/
  exists_frobenius_eq_p_smul : ∀ m : M, ∃ x : M, frobenius x = (p : WittVector p k) • m
  /-- `L → M/F(M)` is surjective: `L + F(M) = M`. -/
  exists_frobenius_eq_sub : ∀ m : M, ∃ l ∈ hodge, ∃ x : M, frobenius x = m - l
  /-- `L/pL → M/F(M)` is injective: `L ∩ F(M) ⊆ pL`. -/
  mem_p_smul_of_mem_range : ∀ l ∈ hodge, (∃ x : M, frobenius x = l) →
    ∃ l' ∈ hodge, l = (p : WittVector p k) • l'

variable {p k} in
/-- A Honda system is connected if `F` is topologically nilpotent on `M`: for every `n` some power
`Fᴺ` maps `M` into `pⁿM`.
See more: Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, Definition 7.2.9, p. 94.
Catalogue: nt-def-honda-system. -/
def HondaSystem.IsConnected {M : Type*} [AddCommGroup M] [Module (WittVector p k) M]
    (H : HondaSystem p k M) : Prop :=
  ∀ n : ℕ, ∃ N : ℕ, ∀ m : M, ∃ m' : M, (⇑H.frobenius)^[N] m = (p : WittVector p k) ^ n • m'

variable {p k} in
/-- A morphism of Honda systems `(M, L, F) → (M', L', F')`: a `W(k)`-linear map `f : M → M'` with
`f ∘ F = F' ∘ f` and `f(L) ⊆ L'`.
See more: Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, Definition 7.2.9, p. 94.
Catalogue: nt-def-honda-system. -/
structure HondaSystem.Hom {M M' : Type*} [AddCommGroup M] [Module (WittVector p k) M]
    [AddCommGroup M'] [Module (WittVector p k) M'] (H : HondaSystem p k M)
    (H' : HondaSystem p k M') where
  /-- The underlying `W(k)`-linear map `f`. -/
  toLinearMap : M →ₗ[WittVector p k] M'
  /-- `f ∘ F = F' ∘ f`. -/
  map_frobenius : ∀ m : M, toLinearMap (H.frobenius m) = H'.frobenius (toLinearMap m)
  /-- `f(L) ⊆ L'`. -/
  map_mem_hodge : ∀ l ∈ H.hodge, toLinearMap l ∈ H'.hodge

/-- A finite Honda system over `W(k)`: a left `D_k`-module `M` of finite `W(k)`-length (a
`σ`-semilinear `F` and a `σ⁻¹`-semilinear `V` with `FV = VF = p`) and a submodule `L` such that
`V` has no kernel on `L` and `L/pL ≅ M/F(M)`, i.e. `L + F(M) = M` and `L ∩ F(M) ⊆ pL`. The module
`L` itself need not be killed by `p`: that of `μ_{pⁿ}` is `L = M = W(k)/pⁿ` with `F = pσ`.
See more: Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, Definition 7.2.9, p. 94.
Catalogue: nt-def-honda-system. -/
structure FiniteHondaSystem (M : Type*) [AddCommGroup M] [Module (WittVector p k) M] where
  /-- `M` has finite `W(k)`-length. -/
  isFiniteLength : IsFiniteLength (WittVector p k) M
  /-- The `σ`-semilinear Frobenius `F`. -/
  frobenius : M →ₛₗ[(WittVector.frobenius : WittVector p k →+* WittVector p k)] M
  /-- The `σ⁻¹`-semilinear Verschiebung `V`. -/
  verschiebung : M →ₛₗ[(frobeniusEquiv p k).symm.toRingHom] M
  /-- `FV = p`. -/
  frobenius_verschiebung : ∀ m : M, frobenius (verschiebung m) = (p : WittVector p k) • m
  /-- `VF = p`. -/
  verschiebung_frobenius : ∀ m : M, verschiebung (frobenius m) = (p : WittVector p k) • m
  /-- The submodule `L`. -/
  hodge : Submodule (WittVector p k) M
  /-- `V|_L : L → M` is injective. -/
  eq_zero_of_verschiebung_eq_zero : ∀ l ∈ hodge, verschiebung l = 0 → l = 0
  /-- `L → M/F(M)` is surjective: `L + F(M) = M`. -/
  exists_frobenius_eq_sub : ∀ m : M, ∃ l ∈ hodge, ∃ x : M, frobenius x = m - l
  /-- `L/pL → M/F(M)` is injective: `L ∩ F(M) ⊆ pL`. -/
  mem_p_smul_of_mem_range : ∀ l ∈ hodge, (∃ x : M, frobenius x = l) →
    ∃ l' ∈ hodge, l = (p : WittVector p k) • l'

variable {p k} in
/-- A finite Honda system is connected if `F` is nilpotent on `M`.
See more: Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, Definition 7.2.9, p. 94.
Catalogue: nt-def-honda-system. -/
def FiniteHondaSystem.IsConnected {M : Type*} [AddCommGroup M] [Module (WittVector p k) M]
    (H : FiniteHondaSystem p k M) : Prop :=
  ∃ N : ℕ, ∀ m : M, (⇑H.frobenius)^[N] m = 0

variable {p k} in
/-- A morphism of finite Honda systems `(M, L) → (M', L')`: a `W(k)`-linear map `f : M → M'` with
`f ∘ F = F' ∘ f`, `f ∘ V = V' ∘ f` and `f(L) ⊆ L'`.
See more: Brinon–Conrad, *CMI summer school notes on p-adic Hodge theory*, Definition 7.2.9, p. 94.
Catalogue: nt-def-honda-system. -/
structure FiniteHondaSystem.Hom {M M' : Type*} [AddCommGroup M] [Module (WittVector p k) M]
    [AddCommGroup M'] [Module (WittVector p k) M'] (H : FiniteHondaSystem p k M)
    (H' : FiniteHondaSystem p k M') where
  /-- The underlying `W(k)`-linear map `f`. -/
  toLinearMap : M →ₗ[WittVector p k] M'
  /-- `f ∘ F = F' ∘ f`. -/
  map_frobenius : ∀ m : M, toLinearMap (H.frobenius m) = H'.frobenius (toLinearMap m)
  /-- `f ∘ V = V' ∘ f`. -/
  map_verschiebung : ∀ m : M, toLinearMap (H.verschiebung m) = H'.verschiebung (toLinearMap m)
  /-- `f(L) ⊆ L'`. -/
  map_mem_hodge : ∀ l ∈ H.hodge, toLinearMap l ∈ H'.hodge

end WittVector

namespace Module.End

variable {O A M : Type*} [CommRing O] [CommRing A] [AddCommGroup M] [Module A M]

/-- The `τ`-isotypic component `M_τ` of an `A`-module `M` with an `O`-action `ρ`, for a ring map
`τ : O → A`: the `m` with `a · m = τ(a) m` for all `a ∈ O`. For `F/ℚ_p` unramified, `O = O_F`,
`A = W(F̄_p)[1/p]` and `M = D(G)`, the choice of `τ₀ : O_F ↪ W(F̄_p)` gives `D_F(G) = D(G)_{τ₀}`.
See more: Caraiani–Scholze, *On the generic part of the cohomology of compact unitary Shimura
varieties*, §4.2, unnumbered, p. 49.
Catalogue: nt-con-isotypic-component-d-f-g-of-the-dieudonn-module-of-a-p-divis. -/
def isotypicComponent (ρ : O →+* Module.End A M) (τ : O →+* A) : Submodule A M :=
  ⨅ a : O, eigenspace (ρ a) (τ a)

end Module.End

/-- A Newton polygon from `(0,0)` to `(h,d)` with slopes in `[0,1]` (an element of `NP_{h,d}`),
recorded by its slopes on the unit steps `[i, i+1]`: non-decreasing, in `[0,1]`, summing to `d`, and
with integral break points (where the slope jumps after step `i`, the height `∑_{l ≤ i} s_l` is an
integer).
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §12.1, unnumbered, p. 100.
Catalogue: nt-def-admissible-locus. -/
@[ext]
structure NewtonPolygon (h d : ℕ) where
  /-- The slope on the unit step `[i, i+1]`. -/
  slope : Fin h → ℚ
  /-- The polygon is convex: slopes are non-decreasing. -/
  monotone_slope : Monotone slope
  /-- Slopes lie in `[0, 1]`. -/
  slope_mem_Icc : ∀ i, slope i ∈ Set.Icc (0 : ℚ) 1
  /-- The polygon ends at `(h, d)`. -/
  sum_slope : ∑ i, slope i = d
  /-- Break points are integral. -/
  exists_int_of_break : ∀ i j : Fin h, (i : ℕ) + 1 = j → slope i < slope j →
    ∃ n : ℤ, ∑ l ∈ Finset.univ.filter (· ≤ i), slope l = n

/-- The straight-line Newton polygon from `(0,0)` to `(h,d)`, of constant slope `d/h`. It is the
polygon of an isoclinic `p`-divisible group.
See more: Scholze–Weinstein, *Berkeley lectures on p-adic geometry*, §12.1, unnumbered, p. 100.
Catalogue: nt-def-admissible-locus. -/
def NewtonPolygon.straight (h d : ℕ) (hdh : d ≤ h) : NewtonPolygon h d where
  slope _ := (d : ℚ) / h
  monotone_slope := monotone_const
  slope_mem_Icc _ := ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hdh) (by positivity)⟩
  sum_slope := by
    rcases Nat.eq_zero_or_pos h with rfl | hh
    · simp only [Finset.univ_eq_empty, Nat.le_zero.mp hdh, CharP.cast_eq_zero, div_zero,
        Finset.sum_const_zero]
    · have : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      simp only [mul_div_cancel₀ _ this]
  exists_int_of_break _ _ _ hlt := (lt_irrefl _ hlt).elim
