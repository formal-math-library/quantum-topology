import Canon.AlgebraicTopology.SteenrodAlgebra.Ext.MinimalResolution

universe u v w

open Finsupp

/-- `C[R, r]`: the free left `R`-module on generators indexed by `g < r`, as in
`Canon.AlgebraicTopology.SteenrodAlgebra.Ext.MinimalResolution`. -/
local notation "C[" R ", " r "]" => {g : ℕ // (g : ℕ∞) < r} →₀ R

namespace Subalgebra

variable {k : Type u} {R : Type v} [CommRing k] [Ring R] [Algebra k R]

/-- The counit `A//B → k`, `[a] ↦ ε a`, of the quotient of an augmented algebra `ε : A → k` by a
subalgebra `B`. It is semilinear along `ε`. For `B = ⊤` it identifies the trivial module
`𝔽 = A//A` with `k`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Remark 1.11.
Catalogue: ht-con-restriction-homomorphism-induced-by-the-unit-map. -/
noncomputable def hopfQuotientCounit (B : Subalgebra k R) (ε : R →ₐ[k] k) :
    B.HopfQuotient ε →ₛₗ[(ε : R →+* k)] k :=
  Submodule.liftQ _ { toFun := ε, map_add' := map_add ε, map_smul' := map_mul ε }
    (Submodule.span_le.mpr fun _ hb => hb.2)

end Subalgebra

namespace MinimalFreeResolution

variable {k : Type u} [CommRing k] {R : Type v} [Ring R] [Algebra k R] {ε : R →ₐ[k] k}
  {𝒜 : ℕ → Submodule k R} (P : MinimalFreeResolution k R ε 𝒜)
  {R' : Type w} [Ring R'] [Algebra k R'] {ε' : R' →ₐ[k] k} {𝒜' : ℕ → Submodule k R'}

/-- A comparison chain map `φ : D_* → C_*`, semilinear over an augmented algebra map
`f : R' → R` (`ε ∘ f = ε'`), from a minimal resolution `D_*` over `R'` to one `C_*` over `R`. It
covers the identity of `𝔽 = k`. For `f` the inclusion `A(2) ⊂ A`, it is the map of resolutions
that induces `ι`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Remark 1.11.
Catalogue: ht-con-restriction-homomorphism-induced-by-the-unit-map. -/
structure Comparison (Q : MinimalFreeResolution k R' ε' 𝒜') (f : R' →ₐ[k] R) where
  comp_aug : ε.comp f = ε'
  /-- The component `φ_n : D_n → C_n`. -/
  φ : (n : ℕ) → C[R', Q.rank n] →ₛₗ[(f : R' →+* R)] C[R, P.rank n]
  aug_comp : ∀ c, (⊤ : Subalgebra k R).hopfQuotientCounit ε (P.aug (φ 0 c)) =
    (⊤ : Subalgebra k R').hopfQuotientCounit ε' (Q.aug c)
  comm : ∀ n c, P.d n (φ (n + 1) c) = φ n (Q.d n c)

variable {P} {Q : MinimalFreeResolution k R' ε' 𝒜'} {f : R' →ₐ[k] R}

/-- The restriction homomorphism `Ext^s_R(k, k) → Ext^s_{R'}(k, k)` along an augmented algebra
map `f : R' → R`, on the cocycles of minimal resolutions: `x ↦ x ∘ φ_s`, read in `k`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Remark 1.11.
Catalogue: ht-con-restriction-homomorphism-induced-by-the-unit-map. -/
noncomputable def Comparison.restriction (c : P.Comparison Q f) (s : ℕ)
    (x : C[R, P.rank s] →ₗ[R] (⊤ : Subalgebra k R).HopfQuotient ε) :
    C[R', Q.rank s] →ₗ[R'] (⊤ : Subalgebra k R').HopfQuotient ε' where
  toFun y := Submodule.Quotient.mk
    (algebraMap k R' ((⊤ : Subalgebra k R).hopfQuotientCounit ε (x (c.φ s y))))
  map_add' y z := by
    simp only [map_add, Submodule.Quotient.mk_add]
  map_smul' r y := by
    have hr : (ε : R →+* k) ((f : R' →+* R) r) = ε' r := by rw [← c.comp_aug]; rfl
    rw [RingHom.id_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, map_smulₛₗ,
      map_smul, map_smulₛₗ, hr]
    set t := (⊤ : Subalgebra k R).hopfQuotientCounit ε (x (c.φ s y))
    have he : algebraMap k R' (ε' r • t) - r • algebraMap k R' t =
        algebraMap k R' t • (algebraMap k R' (ε' r) - r) := by
      rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, map_mul, mul_sub]
      exact congrArg₂ (· - ·) (Algebra.commutes _ _) (Algebra.commutes t r).symm
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨Algebra.mem_top, by simp⟩)

end MinimalFreeResolution

namespace SteenrodAlgebra

/-- The restriction homomorphism `ι : Ext_A(𝔽₂, 𝔽₂) → Ext_{A(2)}(𝔽₂, 𝔽₂)` along `A(2) ⊂ A`, on
cocycles of minimal resolutions and computed from a comparison `c`. It is the map of
`E₂`-terms induced by the unit `S → tmf`. It preserves `s` but not the generator index `g`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, Remark 1.11.
Catalogue: ht-con-restriction-homomorphism-induced-by-the-unit-map. -/
noncomputable def extRestriction {P : MinimalResolution}
    {Q : SubalgebraMinimalResolution (finiteSubalgebra 2 2)}
    (c : P.Comparison Q (finiteSubalgebra 2 2).val) (s : ℕ) :=
  c.restriction s

/-- The restriction homomorphism `ι' : Ext_{A(2)}(𝔽₂, 𝔽₂) → Ext_{E(2)}(𝔽₂, 𝔽₂)` along
`E(2) = E(Q₀, Q₁, Q₂) ⊂ A(2)` (`h`), on cocycles of minimal resolutions. It is the `E₂`-term of
the map induced by `tmf → tmf₁(3)`, and `vᵢ` is dual to `Qᵢ`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 72, prose (Remark 1.16).
Catalogue: ht-con-restriction-homomorphism-from-ext-a-2-to-ext-e-2. -/
noncomputable def extRestrictionExterior (h : exteriorSubalgebra 2 2 ≤ finiteSubalgebra 2 2)
    {P : SubalgebraMinimalResolution (finiteSubalgebra 2 2)}
    {Q : SubalgebraMinimalResolution (exteriorSubalgebra 2 2)}
    (c : P.Comparison Q (Subalgebra.inclusion h)) (s : ℕ) :=
  c.restriction s

namespace ExtA2

variable (Q : SubalgebraMinimalResolution (finiteSubalgebra 2 2))

/-- The class `δ ∈ Ext^{7,39}_{A(2)}(𝔽₂, 𝔽₂)` (stem `32`): the cocycle `7_11` of the chosen
basis of the minimal `A(2)`-resolution `Q`. The hypothesis `_hQ` normalises that basis: `7*_11`
has internal degree `39`, and `h₀·7_11 ≠ 0`, `h₁·7_11 ≠ 0` for every lift of `7_11`
(`h₀ = 1_0`, `h₁ = 1_1`). Of the nonzero classes `δ`, `αg`, `δ'` of `Ext^{7,39}`, only the
source's indecomposable `δ` has both products nonzero, since `h₀δ' = 0` and `h₁(αg) = 0`.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 70, prose (sketch proof of
Proposition 1.12).
Catalogue: ht-def-the-classes-g-and-in-bidegree-32-7. -/
noncomputable def delta
    (_hQ : (∃ h : ((11 : ℕ) : ℕ∞) < Q.rank 7, Q.deg 7 ⟨11, h⟩ = 39) ∧
      ∀ xl : Q.CocycleLift 7 (Q.dualCocycle 7 11),
        Q.yonedaProduct (Q.dualCocycle 1 0) xl ≠ 0 ∧ Q.yonedaProduct (Q.dualCocycle 1 1) xl ≠ 0) :
    type_of% (Q.dualCocycle 7 0) :=
  Q.dualCocycle 7 11

/-- The class `δ' = δ + αg` in bidegree `(t - s, s) = (32, 7)`. The product `αg` is the Yoneda
product of `α = 3_i` with `g = 4_j`, computed from a lift `gl` of `g`. Here `i` and `j` index
generators of internal degrees `15` and `24` (`_hi`, `_hj`), so `α` and `g` are the source's
classes in bidegrees `(12, 3)` and `(20, 4)`, and `δ` is normalised by `_hQ`. Then
`h₀δ' = 0`, `h₁δ' = h₁δ`, and `δ'` is the third nonzero class of `Ext^{7,39}`, indecomposable.
See more: Bruner–Rognes, The Adams spectral sequence for tmf, p. 70, prose (sketch proof of
Proposition 1.12).
Catalogue: ht-def-the-classes-g-and-in-bidegree-32-7. -/
noncomputable def deltaPrime
    (_hQ : (∃ h : ((11 : ℕ) : ℕ∞) < Q.rank 7, Q.deg 7 ⟨11, h⟩ = 39) ∧
      ∀ xl : Q.CocycleLift 7 (Q.dualCocycle 7 11),
        Q.yonedaProduct (Q.dualCocycle 1 0) xl ≠ 0 ∧ Q.yonedaProduct (Q.dualCocycle 1 1) xl ≠ 0)
    {i j : ℕ} (_hi : ∃ h : (i : ℕ∞) < Q.rank 3, Q.deg 3 ⟨i, h⟩ = 15)
    (_hj : ∃ h : (j : ℕ∞) < Q.rank 4, Q.deg 4 ⟨j, h⟩ = 24)
    (gl : Q.CocycleLift 4 (Q.dualCocycle 4 j)) : type_of% (Q.dualCocycle 7 0) :=
  delta Q _hQ + Q.yonedaProduct (Q.dualCocycle 3 i) gl

end ExtA2

end SteenrodAlgebra
