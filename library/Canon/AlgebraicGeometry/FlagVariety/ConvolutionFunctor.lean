import Canon.RingTheory.Coalgebra.Semisimple
import Canon.AlgebraicGeometry.FlagVariety.Convolution
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.ToLin

universe w

noncomputable section
open CategoryTheory TopCat.Sheaf Module

set_option quotPrecheck false in
local notation "Vect" => ModuleCat.{0} ℂ

namespace PartialFlagVariety

variable {k : ℕ}

/-- The partial flags of type `n` in `ℂ^N`: chains `0 = L₀ ⊆ L₁ ⊆ ⋯ ⊆ L_k = ℂ^N` of subspaces with
`dim L_j = n₁ + ⋯ + n_j`.
See more: Khovanov, A functor-valued invariant of tangles, §6.5, Example I (generalization), p. 732.
Catalogue: qt-con-convolution-functors-on-derived-categories-of-partial-flag-v. -/
def flags (N : ℕ) (n : Fin k → ℕ) : Set (Fin (k + 1) → Submodule ℂ (Fin N → ℂ)) :=
  {L | Monotone L ∧ (∀ j, finrank ℂ (L j) = Fin.partialSum n j) ∧ L (Fin.last k) = ⊤}

/-- The standard flag `F_std`: `L_j` is spanned by the first `n₁ + ⋯ + n_j` coordinate vectors.
See more: Khovanov, A functor-valued invariant of tangles, §6.5, Example I (generalization), p. 732.
Catalogue: qt-con-convolution-functors-on-derived-categories-of-partial-flag-v. -/
def standardFlag (N : ℕ) (n : Fin k → ℕ) (j : Fin (k + 1)) : Submodule ℂ (Fin N → ℂ) :=
  Submodule.span ℂ ((fun l => Pi.single l 1) '' {l : Fin N | l.val < Fin.partialSum n j})

/-- The orbit map `g ↦ g · F_std` of `GL_N(ℂ)` on chains of subspaces of `ℂ^N`.
See more: Khovanov, A functor-valued invariant of tangles, §6.5, Example I (generalization), p. 732.
Catalogue: qt-con-convolution-functors-on-derived-categories-of-partial-flag-v. -/
def orbitMap (N : ℕ) (n : Fin k → ℕ) (g : Matrix.GeneralLinearGroup (Fin N) ℂ) :
    Fin (k + 1) → Submodule ℂ (Fin N → ℂ) :=
  fun j => (standardFlag N n j).map (g : Matrix (Fin N) (Fin N) ℂ).mulVecLin

end PartialFlagVariety

/-- The partial flag variety `X(n)` of type `n` in `ℂ^N` (`N = n₁ + ⋯ + n_k` for it to be nonempty).
See more: Khovanov, A functor-valued invariant of tangles, §6.5, Example I (generalization), p. 732.
Catalogue: qt-con-convolution-functors-on-derived-categories-of-partial-flag-v. -/
def PartialFlagVariety (N : ℕ) {k : ℕ} (n : Fin k → ℕ) : Type :=
  {L // L ∈ PartialFlagVariety.flags N n}

namespace PartialFlagVariety

variable {k : ℕ}

/-- The topology of `X(n)`: the quotient topology from `GL_N(ℂ)`, `g ↦ g · F_std`.
See more: Khovanov, A functor-valued invariant of tangles, §6.5, Example I (generalization), p. 732.
Catalogue: qt-con-convolution-functors-on-derived-categories-of-partial-flag-v. -/
instance (N : ℕ) (n : Fin k → ℕ) : TopologicalSpace (PartialFlagVariety N n) :=
  .induced Subtype.val (.coinduced (orbitMap N n) inferInstance)

/-- The distinct rearrangements `m = n ∘ σ` of the composition `n`.
See more: Khovanov, A functor-valued invariant of tangles, §6.5, Example I (generalization), p. 732.
Catalogue: qt-con-convolution-functors-on-derived-categories-of-partial-flag-v. -/
abbrev Rearrangement (n : Fin k → ℕ) : Type :=
  {m : Fin k → ℕ // ∃ σ : Equiv.Perm (Fin k), m = n ∘ σ}

/-- `X̃ = ⊔_m X(m)`, over the distinct rearrangements `m` of `n`, flags in `ℂ^{n₁ + ⋯ + n_k}`.
See more: Khovanov, A functor-valued invariant of tangles, §6.5, Example I (generalization), p. 732.
Catalogue: qt-con-convolution-functors-on-derived-categories-of-partial-flag-v. -/
abbrev Total (n : Fin k → ℕ) : Type :=
  Σ m : Rearrangement n, PartialFlagVariety (∑ j, n j) m.1

/-- `Y_i ⊆ X̃ × X̃`: pairs `(L, L')` with `L' ∈ X(s_i m)` for `L ∈ X(m)`, agreeing except at the
term `L_{i+1}`, where `L_{i+1} ∩ L'_{i+1} = L_i` (general position).
See more: Khovanov, A functor-valued invariant of tangles, §6.5, Example I (generalization), p. 732.
Catalogue: qt-con-convolution-functors-on-derived-categories-of-partial-flag-v. -/
def convolutionLocus (n : Fin k → ℕ) (i : Fin k) (hi : i.val + 1 < k) : Set (Total n × Total n) :=
  {p | p.2.1.1 = p.1.1.1 ∘ Equiv.swap i ⟨i.val + 1, hi⟩ ∧
    (∀ j, j ≠ i.succ → p.1.2.1 j = p.2.2.1 j) ∧
    p.1.2.1 i.succ ⊓ p.2.2.1 i.succ = p.1.2.1 i.castSucc}

/-- The projections `q₁, q₂ : Y_i → X̃`, `(L, L') ↦ L`, resp. `L'`.
See more: Khovanov, A functor-valued invariant of tangles, §6.5, Example I (generalization), p. 732.
Catalogue: qt-con-convolution-functors-on-derived-categories-of-partial-flag-v. -/
def convolutionProj (n : Fin k → ℕ) (i : Fin k) (hi : i.val + 1 < k) (e : Fin 2) :
    TopCat.of (convolutionLocus n i hi) ⟶ TopCat.of (Total n) :=
  TopCat.ofHom ⟨fun p => if e = 0 then p.1.1 else p.1.2,
    continuous_if_const _ (fun _ => by fun_prop) (fun _ => by fun_prop)⟩

/-- The kernel `Rj_*ℂ_{Y_i} ∈ D(X̃ × X̃)`, the derived direct image of the constant sheaf on `Y_i`.
See more: Khovanov, A functor-valued invariant of tangles, §6.5, Example I (generalization), p. 732.
Catalogue: qt-con-convolution-functors-on-derived-categories-of-partial-flag-v. -/
def convolutionKernel (n : Fin k → ℕ) (i : Fin k) (hi : i.val + 1 < k)
    [HasDerivedCategory.{w} ((TopCat.of (convolutionLocus n i hi)).Sheaf Vect)]
    [HasDerivedCategory.{w} ((TopCat.of (Total n × Total n)).Sheaf Vect)]
    [HasDerived.{w} (pushforward Vect (TopCat.ofHom ⟨_, continuous_subtype_val⟩ :
      TopCat.of (convolutionLocus n i hi) ⟶ TopCat.of _))] :
    DerivedCategory ((TopCat.of (Total n × Total n)).Sheaf Vect) :=
  (derivedFunctor.{w} (pushforward Vect (TopCat.ofHom ⟨_, continuous_subtype_val⟩ :
    TopCat.of (convolutionLocus n i hi) ⟶ TopCat.of _))).obj
    ((DerivedCategory.singleFunctor _ 0).obj ((constantSheaf _ _).obj (ModuleCat.of ℂ ℂ)))

/-- The convolution functor `R_i = Rq₂_* ∘ q₁^* : D(X̃) ⥤ D(X̃)`, isomorphic to
`K ↦ Rp₂_*(p₁^*K ⊗ Rj_*ℂ_{Y_i})`; it carries `D(X(m))` to `D(X(s_i m))`.
See more: Khovanov, A functor-valued invariant of tangles, §6.5, Example I (generalization), p. 732.
Catalogue: qt-con-convolution-functors-on-derived-categories-of-partial-flag-v. -/
def convolutionFunctor (n : Fin k → ℕ) (i : Fin k) (hi : i.val + 1 < k)
    [HasDerivedCategory.{w} ((TopCat.of (Total n)).Sheaf Vect)]
    [HasDerivedCategory.{w} ((TopCat.of (convolutionLocus n i hi)).Sheaf Vect)]
    [HasDerived.{w} (pullback Vect (convolutionProj n i hi 0))]
    [HasDerived.{w} (pushforward Vect (convolutionProj n i hi 1))] :
    DerivedCategory ((TopCat.of (Total n)).Sheaf Vect) ⥤
      DerivedCategory ((TopCat.of (Total n)).Sheaf Vect) :=
  derivedFunctor.{w} (pullback Vect (convolutionProj n i hi 0)) ⋙
    derivedFunctor.{w} (pushforward Vect (convolutionProj n i hi 1))

end PartialFlagVariety
