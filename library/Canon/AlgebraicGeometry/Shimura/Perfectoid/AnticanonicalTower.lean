import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.FieldTheory.PerfectClosure
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.RingTheory.TensorProduct.Basic

noncomputable section
open TensorProduct

namespace SiegelModularVariety

section Charts
variable (A R O : Type*) [CommRing A] [CommRing R] [CommRing O] [Algebra A R] [Algebra A O]

/-- The formal incarnation `𝔛 = (X ⊗_{ℤ_(p)} ℤ_p^cycl)^∧_p` on an affine chart `Spec R` of `X`
over `A = ℤ_(p)`, with `O = ℤ_p^cycl`: the `p`-adic completion of `R ⊗_A O`.
See more: scholze-torsion-locally-symmetric, p. 37, prose.
Catalogue: nt-con-formal-and-adic-incarnations-of-the-tower-of-siegel-moduli-s. -/
abbrev FormalChart (p : ℕ) : Type _ :=
  AdicCompletion (Ideal.span {(p : R ⊗[A] O)}) (R ⊗[A] O)

/-- `𝔛(ε) = 𝔛*(ε) ×_{𝔛*} 𝔛` and `𝔄(ε) = 𝔛*(ε) ×_{𝔛*} 𝔄` on charts: for `Spf Rε → Spf R` a chart
of `𝔛*(ε) → 𝔛*` and `R → B` a chart of `𝔛 ⊂ 𝔛*` (resp. of `𝔄 → 𝔛 → 𝔛*`), the formal fibre
product `Spf (B ⊗̂_R Rε)`, the `p`-adically completed tensor product.
See more: scholze-torsion-locally-symmetric, p. 38, prose.
Catalogue: nt-con-pullback-formal-schemes-x-and-a-of-the-good-reduction-locus. -/
abbrev PullbackChart (p : ℕ) (Rε B : Type*) [CommRing Rε] [CommRing B] [Algebra R Rε]
    [Algebra R B] : Type _ :=
  FormalChart R B Rε p

/-- A formal model of `X_{K_p}(ε)`, the preimage of `X(ε) ⊂ X` in the adic space `X_{K_p}`, on
charts: the source has no formal scheme `𝔛_{K_p}`; here `R → R_{K_p}` is a chart of a formal
model of the adic `X_{K_p}` over `𝔛` (e.g. the normalisation of `𝔛` in `X_{K_p}`), `R → Rε` a
chart of `𝔛(ε) ⊂ 𝔛`, and `Spf (R_{K_p} ⊗̂_R Rε)` (the `p`-adically completed tensor product) is
a formal model of `X_{K_p}(ε)`, which is its generic fibre (generic fibres commute with fibre
products); the generic fibre is not constructed. Likewise for `X*_{K_p}(ε)`.
See more: scholze-torsion-locally-symmetric, p. 41, prose.
Catalogue: nt-def-strict-neighborhoods-x-k-p-and-x-k-p-at-a-general-p-level-k. -/
abbrev LevelStrictNbhdChart (p : ℕ) (RK Rε : Type*) [CommRing RK] [CommRing Rε] [Algebra R RK]
    [Algebra R Rε] : Type _ :=
  AdicCompletion (Ideal.span {(p : RK ⊗[R] Rε)}) (RK ⊗[R] Rε)

/-- The tilted model `𝔛' = (X ⊗ 𝔽_p⟦t^{1/(p-1)p^∞}⟧)^∧_t` on an affine chart `Spec R` of `X` over
`A`, with `B = 𝔽_p⟦t^{1/(p-1)p^∞}⟧ ≅ (ℤ_p^cycl)^♭`: the `t`-adic completion of `R ⊗_A B`.
See more: scholze-torsion-locally-symmetric, p. 42, prose (§III.2.3).
Catalogue: nt-con-the-characteristic-p-tilted-model-x-of-the-siegel-moduli-tow. -/
abbrev TiltedChart (B : Type*) [CommRing B] [Algebra A B] (t : B) : Type _ :=
  AdicCompletion (Ideal.span {(1 : R) ⊗ₜ[A] t}) (R ⊗[A] B)

/-- The perfection `(Spf R)^perf = Spf R^perf` of a flat `t`-adic formal scheme over the perfect
ring `𝔽_p⟦t^{1/(p-1)p^∞}⟧`: `R^perf` is the `t`-adic completion of `lim_Φ R`, the colimit of `R`
along Frobenius (Mathlib's `PerfectClosure`; relative and absolute Frobenius have the same
colimit over a perfect base). Not encoded: `R` is any ring of characteristic `p` and `t ∈ R`
any element; the base `𝔽_p⟦t^{1/(p-1)p^∞}⟧`, flatness and the relative Frobenius are not
imposed (the absolute Frobenius is used).
See more: scholze-torsion-locally-symmetric, Definition III.2.18.
Catalogue: nt-def-perfection. -/
abbrev PerfectionChart (p : ℕ) [Fact p.Prime] [CharP R p] (t : R) : Type _ :=
  AdicCompletion (Ideal.span {PerfectClosure.of R p t}) (PerfectClosure R p)

end Charts

section StrictNbhd

/-- The parameters `p^ε`, `p^{1-ε}` of `𝔛*(ε)` for `0 ≤ ε < 1`, as elements `ϖ`, `ϖ'` of `S`:
`ϖ ϖ' = p`, `ϖ' = p^{1-ε}` is a non-unit lying in the radical of `(p)` (it is topologically
nilpotent: `(p^{1-ε})^n ∈ (p)` once `n (1 - ε) ≥ 1`), and `p` is a non-zero-divisor of `S` (as for
`S` flat over `ℤ_p^cycl`). The radical clause encodes `ε < 1` at every point of `Spec S`: it puts
`ϖ'` in every prime containing `p`, so `ϖ'` is not `1` on any component of `S` (on `ℤ × ℤ` the
non-unit `(1, 2)` would be `ε = 1` on the first factor and admit a section at `Ha = (2, 3)`). The
non-zero-divisor clause excludes `ϖ = ϖ' = 0` when `p = 0` in `S`, where `u = 0` would be a
section over every point. The valuation `ε` itself is not recorded.
See more: scholze-torsion-locally-symmetric, Definition III.2.12.
Catalogue: nt-def-the-strict-neighborhood-functor-x-an-admissible-blow-up-cont. -/
structure StrictNbhdParam (p : ℕ) (S : Type*) [CommRing S] where
  /-- `p^ε`. -/
  ϖ : S
  /-- `p^{1-ε}`. -/
  ϖ' : S
  /-- `p^ε p^{1-ε} = p`. -/
  mul_eq : ϖ * ϖ' = p
  /-- `ε < 1`: `p^{1-ε}` is not a unit. -/
  nonunit : ϖ' ∈ nonunits S
  /-- `ε < 1` at every point: `p^{1-ε}` is topologically nilpotent, `ϖ' ∈ √(p)`. -/
  mem_radical : ϖ' ∈ (Ideal.span {(p : S)}).radical
  /-- `p` is a non-zero-divisor of `S` (this excludes `ϖ = ϖ' = 0` when `p = 0` in `S`). -/
  p_mem_nonZeroDivisors : (p : S) ∈ nonZeroDivisors S

variable {S : Type*} [CommRing S]

/-- An `S`-point of `𝔛*(ε)` over `f : Spf S → 𝔛*`, before the identification: a section `u` of
`f^*ω^{⊗(1-p)}` (trivialised, so `u ∈ S`) with `u · Ha(f̄) = p^ε` in `S/p`, where `ha` lifts
`Ha(f̄)` and `ε.ϖ = p^ε`.
See more: scholze-torsion-locally-symmetric, Definition III.2.12.
Catalogue: nt-def-the-strict-neighborhood-functor-x-an-admissible-blow-up-cont. -/
structure StrictNbhdSection (p : ℕ) (ha : S) (ε : StrictNbhdParam p S) where
  /-- The section `u` of `ω^{⊗(1-p)}`. -/
  u : S
  /-- `u · Ha = p^ε` modulo `p`. -/
  mul_sub_mem : u * ha - ε.ϖ ∈ Ideal.span {(p : S)}

/-- The fibre of `𝔛*(ε)(S)` over `f : Spf S → 𝔛*`: sections `u` with `u · Ha = p^ε` in `S/p`,
modulo `u ~ u (1 + p^{1-ε} h)`, `h ∈ S` (`ε.ϖ' = p^{1-ε}`).
See more: scholze-torsion-locally-symmetric, Definition III.2.12.
Catalogue: nt-def-the-strict-neighborhood-functor-x-an-admissible-blow-up-cont. -/
def StrictNbhdPoints (p : ℕ) (ha : S) (ε : StrictNbhdParam p S) : Type _ :=
  Quot fun a b : StrictNbhdSection p ha ε => ∃ h : S, b.u = a.u * (1 + ε.ϖ' * h)

/-- The parameters `t^ε`, `t^{1-ε}` of `𝔛'*(ε)` for `0 ≤ ε < 1`, as elements `τ`, `τ'` of `S`
(the image of `t`, a parameter of the caller): `τ τ' = t`, `τ' = t^{1-ε}` is a non-unit lying in
the radical of `(t)` (`(t^{1-ε})^n ∈ (t)` once `n (1 - ε) ≥ 1`), and `t` is a non-zero-divisor of
`S` (as for `S` flat over `𝔽_p⟦t^{1/(p-1)p^∞}⟧`). The radical clause encodes `ε < 1` at every
point of `Spec S`: `τ'` lies in every prime containing `t`, so it is not `1` on any component
(over `𝔽₅[X] × 𝔽₅[X]` with `t = (X, X)` the non-unit `(1, X)` would be `ε = 1` on the first
factor and put `u = 1` over `Ha = (X, 1)`). The non-zero-divisor clause excludes `τ = τ' = 0`
when `t = 0` in `S`, where `u = 0` would lie over every point. The valuation `ε` is not recorded.
See more: scholze-torsion-locally-symmetric, p. 43, prose (inside the proof of Corollary III.2.19).
Catalogue: nt-def-the-characteristic-p-analogue-x-of-the-strict-neighborhood-x. -/
structure TiltedStrictNbhdParam (t : S) where
  /-- `t^ε`. -/
  τ : S
  /-- `t^{1-ε}`. -/
  τ' : S
  /-- `t^ε t^{1-ε} = t`. -/
  mul_eq : τ * τ' = t
  /-- `ε < 1`: `t^{1-ε}` is not a unit. -/
  nonunit : τ' ∈ nonunits S
  /-- `ε < 1` at every point: `t^{1-ε}` is topologically nilpotent, `τ' ∈ √(t)`. -/
  mem_radical : τ' ∈ (Ideal.span {t}).radical
  /-- `t` is a non-zero-divisor of `S` (this excludes `τ = τ' = 0` when `t = 0` in `S`). -/
  t_mem_nonZeroDivisors : t ∈ nonZeroDivisors S

/-- The fibre of the characteristic-`p` analogue `𝔛'*(ε)(S)` over `f : Spf S → 𝔛'*`: the
sections `u ∈ S` of `ω^{⊗(1-p)}` (trivialised) with `u · Ha = t^ε` (`ε.τ = t^ε`).
See more: scholze-torsion-locally-symmetric, p. 43, prose (inside the proof of Corollary III.2.19).
Catalogue: nt-def-the-characteristic-p-analogue-x-of-the-strict-neighborhood-x. -/
def tiltedStrictNbhdPoints {t : S} (ha : S) (ε : TiltedStrictNbhdParam t) : Set S :=
  {u | u * ha = ε.τ}

/-- The ordinary locus `X^ord* ⊂ X* ⊗ 𝔽_p` on an affine chart `Spec S` (`S` of characteristic
`p`, `ω` trivialised, `ha` the Hasse invariant): the open locus where `Ha` is invertible.
See more: scholze-torsion-locally-symmetric, p. 50, prose.
Catalogue: nt-def-ordinary-locus-2. -/
def ordinaryLocus (p : ℕ) [CharP S p] (ha : S) : TopologicalSpace.Opens (PrimeSpectrum S) :=
  PrimeSpectrum.basicOpen ha

end StrictNbhd

section Level
variable {G : Type*} [AddCommGroup G]

/-- The fibre of `X^ord_{Γ₁(p^m)} → X^ord` at a point with `D = D_m^ord`: the isomorphisms
`D ≅ (ℤ/p^m)^g`.
See more: scholze-torsion-locally-symmetric, p. 50, prose.
Catalogue: nt-def-the-1-p-m-level-moduli-scheme-x-ord-1-p-m-on-the-ordinary-lo. -/
def GammaOneLevel (p g m : ℕ) (D : Type*) [AddCommGroup D] : Type _ :=
  D ≃+ (Fin g → ZMod (p ^ m))

/-- The pullback of a tower `⋯ → T_{m+1} → T_m → ⋯ → T_0` (`T_m = X*_{Γ₀(p^{m+1})}`) along an
open `U ⊆ T_0` (`U = X*_{Γ₀(p)}(ε)^a`): level `m` is the preimage of `U` in `T_m`.
See more: scholze-torsion-locally-symmetric, p. 41, prose.
Catalogue: nt-con-the-tower-of-x-0-p-m-a-as-a-pullback-of-the-0-p-tower-with-i. -/
def towerRestrict {T : ℕ → Type*} (π : ∀ m, T (m + 1) → T m) (U : Set (T 0)) : ∀ m, Set (T m)
  | 0 => U
  | m + 1 => π m ⁻¹' towerRestrict π U m

/-- The fibre of `X_{Γ₀(p^m)}(ε)^a` over a point with `A[p^m] ⊆ G`, Weil pairing `e` and weak
canonical subgroup `C ⊆ A[p]`: the `Γ₀(p^m)`-structures `D ⊆ A[p^m]` (`D ≅ (ℤ/p^m)^g`, totally
isotropic) with `D[p] ∩ C = 0`.
See more: scholze-torsion-locally-symmetric, p. 41, prose.
Catalogue: nt-def-the-open-and-closed-anticanonical-type-locus-x-0-p-m-a-at-0. -/
def anticanonicalLocus (p g m : ℕ) (e : G →+ G →+ ZMod (p ^ m)) (C : AddSubgroup G) :
    Set (AddSubgroup G) :=
  {D | D ≤ AddSubgroup.torsionBy G ((p : ℤ) ^ m) ∧ Nonempty (D ≃+ (Fin g → ZMod (p ^ m))) ∧
    (∀ x ∈ D, ∀ y ∈ D, e x y = 0) ∧ ∀ x ∈ D, x ∈ C → (p : ℤ) • x = 0 → x = 0}

/-- The isogeny `A_{Γ₀(p^m)}(ε)^a → A^t_{Γ₀(p^m)}(ε)^a` with kernel the canonical subgroup `C_m`,
on points: `G → G / C_m`.
See more: scholze-torsion-locally-symmetric, p. 49, prose.
Catalogue: nt-con-the-isogeny-a-0-p-m-a-a-t-0-p-m-a-and-the-0-p-m-level-struct. -/
def anticanonicalIsogeny (C : AddSubgroup G) : G →+ G ⧸ C :=
  QuotientAddGroup.mk' C

/-- The `Γ₀(p^m)`-level subgroup `D_m = A[p^m]/C_m ⊆ A^t` (also `D_m^ord` on the ordinary locus):
the image of `A[p^m]` under the isogeny with kernel `C_m`.
See more: scholze-torsion-locally-symmetric, p. 49, prose.
Catalogue: nt-con-the-isogeny-a-0-p-m-a-a-t-0-p-m-a-and-the-0-p-m-level-struct. -/
def levelSubgroup (p m : ℕ) (C : AddSubgroup G) : AddSubgroup (G ⧸ C) :=
  AddSubgroup.map (anticanonicalIsogeny C) (AddSubgroup.torsionBy G ((p : ℤ) ^ m))

end Level

end SiegelModularVariety
