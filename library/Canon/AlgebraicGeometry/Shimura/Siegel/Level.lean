import Canon.Algebra.Central.PositiveInvolution
import Canon.AlgebraicGeometry.Shimura.Datum.Adelic
import Canon.AlgebraicGeometry.Shimura.SiegelModular
import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

noncomputable section

open CategoryTheory TensorProduct
open LinearMap (BilinForm GeneralLinearGroup)

local notation "𝔸f" => IsDedekindDomain.FiniteAdeleRing ℤ ℚ

namespace LinearMap.GeneralLinearGroup

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The congruence subgroup of level `N` of a lattice `L ⊆ M`: the `g ∈ GL(M)` with `gL = L` acting
as the identity on `L/NL`, i.e. `g x ∈ L ↔ x ∈ L` and `g x - x ∈ NL` for `x ∈ L`. Level `1` is the
stabiliser of `L`, level `0` its pointwise stabiliser.
See more: Milne, Introduction to Shimura varieties, p. 75, Aside.
Catalogue: nt-def-principal-congruence-subgroup-k-n-of-gsp-a-f. -/
def latticeCongruenceSubgroup (L : Submodule ℤ M) (N : ℕ) : Subgroup (GeneralLinearGroup R M) where
  carrier := {g | (∀ x, (g : Module.End R M) x ∈ L ↔ x ∈ L) ∧
    ∀ x ∈ L, ∃ y ∈ L, (g : Module.End R M) x - x = N • y}
  one_mem' := ⟨fun _ => Iff.rfl, fun _ _ => ⟨0, L.zero_mem, by simp⟩⟩
  mul_mem' {g h} hg hh := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, Module.End.mul_apply] at hg hh ⊢
    refine ⟨fun x => (hg.1 _).trans (hh.1 x), fun x hx => ?_⟩
    obtain ⟨y, hy, e⟩ := hh.2 x hx
    obtain ⟨z, hz, e'⟩ := hg.2 _ ((hh.1 x).2 hx)
    exact ⟨z + y, L.add_mem hz hy, by rw [smul_add, ← e, ← e']; abel⟩
  inv_mem' {g} hg := by
    simp only [Set.mem_ofPred_eq] at hg ⊢
    have hu : ∀ w, (g : Module.End R M) (((g⁻¹ : GeneralLinearGroup R M) : Module.End R M) w) = w :=
      fun w => by rw [← Module.End.mul_apply, Units.mul_inv, Module.End.one_apply]
    have hL : ∀ x, ((g⁻¹ : GeneralLinearGroup R M) : Module.End R M) x ∈ L ↔ x ∈ L :=
      fun x => by rw [← hg.1, hu]
    refine ⟨hL, fun x hx => ?_⟩
    obtain ⟨y, hy, e⟩ := hg.2 _ ((hL x).2 hx)
    exact ⟨-y, L.neg_mem hy, by rw [smul_neg, ← e, hu]; abel⟩

/-- Membership in `latticeCongruenceSubgroup L N`, unfolded. -/
@[simp] lemma mem_latticeCongruenceSubgroup {L : Submodule ℤ M} {N : ℕ}
    {g : GeneralLinearGroup R M} : g ∈ latticeCongruenceSubgroup L N ↔
      (∀ x, (g : Module.End R M) x ∈ L ↔ x ∈ L) ∧
        ∀ x ∈ L, ∃ y ∈ L, (g : Module.End R M) x - x = N • y :=
  Iff.rfl

end LinearMap.GeneralLinearGroup

namespace LinearMap.BilinForm

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- The integral points `S(ℤ) = {g ∈ Sp(ψ)(ℚ) | g V(ℤ) = V(ℤ)}` of `S = Sp(ψ)` for `V(ℤ) = L`; with
`L` a lattice on which `ψ` is perfect this is Milne's full Siegel modular group
`Γ(1) = {g ∈ G^der(ℚ) | g V(ℤ) = V(ℤ)}` (`G^der = Sp(ψ)`), `Sp_{2n}(ℤ)` for the standard
`(ℚ^{2n}, ℤ^{2n})`.
See more: Milne, Introduction to Shimura varieties, p. 75, Aside.
Catalogue: nt-def-integral-points-s-z-of-sp.
Catalogue: nt-def-full-siegel-modular-group-1. -/
def integralSymplecticGroup (ψ : BilinForm ℚ V) (L : Submodule ℤ V) :
    Subgroup (GeneralLinearGroup ℚ V) :=
  ψ.symplecticGroup ⊓ GeneralLinearGroup.latticeCongruenceSubgroup L 1

/-- The principal congruence subgroup `K(N) ⊆ G(𝔸_f) = GSp(ψ)(𝔸_f)` of level `N`: the `(g, ν)` such
that `g` preserves `V(Ẑ) = Ẑ ⊗ V(ℤ) ⊆ 𝔸_f ⊗ V` and acts as `1` on `V(Ẑ)/N V(Ẑ)`, and `ν ∈ Ẑˣ` with
`ν ≡ 1 mod N` (automatic when `ψ` is perfect on `V(ℤ) ≠ 0`); Milne takes `N ≥ 3`.
See more: Milne, Introduction to Shimura varieties, p. 75, Aside.
Catalogue: nt-def-principal-congruence-subgroup-k-n-of-gsp-a-f. -/
def principalCongruenceSubgroup (ψ : BilinForm ℚ V) (L : Submodule ℤ V) (N : ℕ) :
    Subgroup (similitudeGroup (ψ.baseChange 𝔸f)) :=
  (GeneralLinearGroup.latticeCongruenceSubgroup (Submodule.span ℤ {x | ∃ a : 𝔸f,
      (∀ v : IsDedekindDomain.HeightOneSpectrum ℤ, a v ∈ v.adicCompletionIntegers ℚ) ∧
        ∃ y ∈ L, x = a ⊗ₜ[ℚ] y}) N).comap
      ((MonoidHom.fst _ _).comp (similitudeGroup (ψ.baseChange 𝔸f)).subtype) ⊓
    (GeneralLinearGroup.latticeCongruenceSubgroup (Submodule.span ℤ {a : 𝔸f |
      ∀ v : IsDedekindDomain.HeightOneSpectrum ℤ, a v ∈ v.adicCompletionIntegers ℚ}) N).comap
      ((Units.map (Algebra.lmul 𝔸f 𝔸f : 𝔸f →* Module.End 𝔸f 𝔸f)).comp (multiplier _))

end LinearMap.BilinForm

namespace Matrix.GeneralLinearGroup

/-- The principal congruence subgroup `{g ∈ GL_ι(R) | g ≡ 1 mod I}`, the kernel of reduction
`GL_ι(R) → GL_ι(R/I)`; Fontaine–Ouyang's `N_n ⊆ GL_h(ℤ_ℓ)` is `I = (ℓ^n)`, `ι = Fin h`.
See more: Fontaine–Ouyang, Theory of p-adic Galois representations, p. 10, unnumbered.
Catalogue: nt-con-principal-congruence-subgroup-2. -/
def principalCongruenceSubgroupMod (ι : Type*) [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
    (I : Ideal R) : Subgroup (GL ι R) :=
  (map (Ideal.Quotient.mk I)).ker

end Matrix.GeneralLinearGroup

namespace RiemannForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  {Λ : Submodule ℤ V} [DiscreteTopology Λ] [IsZLattice ℝ Λ] {L : Type*} [AddCommGroup L]

/-- A level-`N` structure on the polarised complex abelian variety `A(ℂ) = V/Λ` with Riemann form
`E`, relative to `(V(ℤ), ψ) = (L, ψ)`: an isomorphism `η_N : V(ℤ/Nℤ) = ℤ/N ⊗ L → A(ℂ)_N` under which
`ψ_N` corresponds to a `(ℤ/Nℤ)ˣ`-multiple of the Weil pairing `e_N`. That `E` is principal and
`dim V = rank L / 2` are hypotheses of statements.
See more: Milne, Introduction to Shimura varieties, p. 75, Aside.
Catalogue: nt-def-level-structure-2. -/
structure LevelStructure (ψ : BilinForm ℤ L) (E : RiemannForm Λ) (N : ℕ) where
  /-- The isomorphism `η_N : V(ℤ/Nℤ) → A(ℂ)_N`. -/
  toAddEquiv : ZMod N ⊗[ℤ] L ≃+
    (nsmulAddMonoidHom N : V ⧸ Λ.toAddSubgroup →+ V ⧸ Λ.toAddSubgroup).ker
  /-- `e_N(η x, η y) = u · ψ_N(x, y)` for a unit `u ∈ (ℤ/Nℤ)ˣ`. -/
  exists_unit : ∃ u : (ZMod N)ˣ, ∀ x y,
    E.weilPairing N (toAddEquiv x) (toAddEquiv y) = u * ψ.baseChange (ZMod N) x y

end RiemannForm

/-- A Hermitian `B`-module: a `B`-module `V` (the type, with its module structures) together with a
hermitian form on `V`, a symmetric `B`-balanced `k`-bilinear form (`IsBalancedHermitian`). Kottwitz
has `k = ℝ` and `B` finite-dimensional semisimple with involution; those and `IsScalarTower k B V`
are hypotheses of statements. `V` need not be finitely generated over `B`: `Module.Finite B V` is
not imposed and is likewise a hypothesis of statements. No positivity is imposed.
See more: Kottwitz, Points on some Shimura varieties over finite fields (JAMS 1992), §2, unnumbered.
Catalogue: nt-def-hermitian-module. -/
structure HermitianModule (k B V : Type*) [CommRing k] [Ring B] [StarRing B] [AddCommGroup V]
    [Module k V] [Module B V] where
  /-- The hermitian form `(·,·)`. -/
  form : BilinForm k V
  /-- `(·,·)` is symmetric and `B`-balanced. -/
  isBalancedHermitian : form.IsBalancedHermitian B
