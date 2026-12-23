import Canon.GroupTheory.Coxeter.AffineBraid
import Canon.GroupTheory.Coxeter.Basic
import Canon.GroupTheory.Coxeter.Graph
import Canon.GroupTheory.Coxeter.Parabolic
import Canon.LinearAlgebra.RootSystem.AffineWeylGroup
import Canon.LinearAlgebra.RootSystem.Chamber
import Canon.RepresentationTheory.Lie.IntegralWeight
import Canon.RepresentationTheory.Soergel.Bimodule

noncomputable section

namespace RootPairing.Base

variable {ι R M N : Type*} [CommRing R] [CharZero R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {P : RootPairing ι R M N} (b : P.Base)

/-- The positive integral roots `Σ⁺_λ = Σ⁺ ∩ Σ_λ` of `λ ∈ h*`, with `Σ⁺` the positive roots of `b`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).
Catalogue: rt-def-positive-integral-roots-simple-roots-simple-reflections-s-le. -/
def integralPosRoots (l : M) : Set ι := {i | b.IsPos i} ∩ P.integralRoots l

/-- The simple roots `Π_λ` of `Σ_λ` for the order `Σ⁺_λ`: the positive integral roots that are not
a sum of two positive integral roots. The simple reflections are `S_λ = {s_α | α ∈ Π_λ}`.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).
Catalogue: rt-def-positive-integral-roots-simple-roots-simple-reflections-s-le. -/
def integralSimpleRoots (l : M) : Set ι :=
  {i ∈ b.integralPosRoots l | ∀ j ∈ b.integralPosRoots l, ∀ k ∈ b.integralPosRoots l,
    P.root i ≠ P.root j + P.root k}

/-- The length `ℓ_λ(w)` of the Coxeter system `(W_λ, S_λ)`: the least `n` with
`w = s_{α₁} ⋯ s_{αₙ}`, `αᵢ ∈ Π_λ`; on the whole Weyl group, `⊤` if there is no such word.
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).
Catalogue: rt-def-positive-integral-roots-simple-roots-simple-reflections-s-le. -/
def integralLength (l : M) (w : P.weylGroup) : ℕ∞ :=
  sInf {n | ∃ L : List ι, (∀ i ∈ L, i ∈ b.integralSimpleRoots l) ∧
    (L.map (weylGroup.ofIdx P)).prod = w ∧ (L.length : ℕ∞) = n}

/-- `n(λ) = min{ℓ_λ(w) | w ∈ W_λ, wλ antidominant}` (`⊤` if no `wλ` is antidominant).
See more: milicic-localization-book, §2, unnumbered (p. 21, prose).
Catalogue: rt-def-n-minimal-length-antidominant-w-translate. -/
def minAntidominantLength (l : M) : ℕ∞ :=
  sInf {n | ∃ w ∈ P.integralWeylGroup l, b.IsAntidominant ((w : P.Aut) • l) ∧
    b.integralLength l w = n}

end RootPairing.Base

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*} [Group W]
  (cs : CoxeterSystem M W)

/-- The right action of `y ∈ W` on `R = Sym(𝔥^*)` in exponential notation, `r^y(λ) = r(yλ)`: the
left action of `y⁻¹`, so that `(r^y)^z = r^{yz}`.
See more: Soergel, *Kazhdan–Lusztig-Polynome und unzerlegbare Bimoduln über Polynomringen*,
Notation 3.3.
Catalogue: rt-not-exponential-notation-right-w-action-r-element-1-y. -/
def rightPolyAction (y : W) :
    SymmetricAlgebra k (Module.Dual k h) →ₐ[k] SymmetricAlgebra k (Module.Dual k h) :=
  P.polyAction cs y⁻¹

/-- The element `1_y ∈ R_y`: the constant function `1` on `Gr(y) = {(yλ, λ)}`, the image of `1 ⊗ 1`;
it satisfies `r · 1_y = 1_y · r^y`.
See more: Soergel, *Kazhdan–Lusztig-Polynome und unzerlegbare Bimoduln über Polynomringen*,
Notation 3.3.
Catalogue: rt-not-exponential-notation-right-w-action-r-element-1-y. -/
def standardBimoduleOne (y : W) : P.StandardBimodule cs y :=
  (1 : SymmetricAlgebra k (Module.Dual k h))

end CoxeterMatrix.Realization

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

open scoped Classical in
/-- The representative `w_C ∈ ^ΘW` of a right coset `C = W_Θ w`: an element of `C` of maximal
length.
See more: milicic-localization-book, §1, unnumbered (p. 115, prose before Proposition 1.6).
Catalogue: rt-def-notation-wc-order-relation-w-w. -/
def longestCosetRep (Θ : Set B) (C : Quotient (QuotientGroup.rightRel (cs.parabolicSubgroup Θ))) :
    W :=
  if h : ∃ w, Quotient.mk _ w = C ∧ ∀ v, Quotient.mk _ v = C → cs.length v ≤ cs.length w then
    h.choose else C.out

/-- The order on `W_Θ\W` transported from the Bruhat order on `^ΘW`: `C ≤ D` iff `w_C ≤ w_D`.
See more: milicic-localization-book, §1, unnumbered (p. 115, prose before Proposition 1.6).
Catalogue: rt-def-notation-wc-order-relation-w-w. -/
def CosetBruhatLE (Θ : Set B) (C D : Quotient (QuotientGroup.rightRel (cs.parabolicSubgroup Θ))) :
    Prop :=
  cs.BruhatLE (cs.longestCosetRep Θ C) (cs.longestCosetRep Θ D)

/-- Lusztig's `Ω ⊆ A_W` for the (normal) translation subgroup `T`: the `a ∈ A_W` such that
`a(t) = w t w⁻¹` for all `t ∈ T`, for some `w ∈ W`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.18.
Catalogue: rt-con-fundamental-group-affine-weyl-group. -/
def affineFundamentalGroup (T : Subgroup W) [hT : T.Normal] : Subgroup (MulAut W) :=
  cs.diagramAutGroup ⊓
    { carrier := {a | ∃ w : W, ∀ t ∈ T, a t = w * t * w⁻¹}
      one_mem' := ⟨1, fun t _ ↦ by simp⟩
      mul_mem' := by
        rintro a a' ⟨w, hw⟩ ⟨w', hw'⟩
        refine ⟨w * w', fun t ht ↦ ?_⟩
        rw [MulAut.mul_apply, hw' t ht, hw _ (hT.conj_mem t ht w')]
        group
      inv_mem' := by
        rintro a ⟨w, hw⟩
        refine ⟨w⁻¹, fun t ht ↦ ?_⟩
        have h := hw (w⁻¹ * t * w) (by simpa using hT.conj_mem t ht w⁻¹)
        rw [show w * (w⁻¹ * t * w) * w⁻¹ = t by group] at h
        conv_lhs => rw [← h]
        rw [MulAut.inv_apply_self, inv_inv] }

end CoxeterSystem

namespace Equiv.Perm

/-- The inversion set `Y_σ = {(i, j) ∈ ℤ × ℤ | i < j, σ(i) > σ(j)}` of a permutation of `ℤ`.
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.12.
Catalogue: rt-con-length-function-affine-symmetric-group. -/
def affineInversions (σ : Equiv.Perm ℤ) : Set (ℤ × ℤ) := {p | p.1 < p.2 ∧ σ p.2 < σ p.1}

/-- The length `l(σ) = #(Y_σ/τ_n)` on the affine symmetric group of type `Ã_{n-1}`: the number of
orbits of the shift `τ_n(i, j) = (i + n, j + n)` on `Y_σ`. Defined for every permutation of `ℤ`
(`0` if there are infinitely many orbits).
See more: Lusztig, *Hecke algebras with unequal parameters*, §1.12.
Catalogue: rt-con-length-function-affine-symmetric-group. -/
def affineLength (n : ℕ) (σ : Equiv.Perm ℤ) : ℕ :=
  Nat.card (Quot fun p q : σ.affineInversions ↦ (q : ℤ × ℤ) = p + ((n : ℤ), (n : ℤ)))

end Equiv.Perm

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N) {B : Type*} {C : CoxeterMatrix B} (L : AddSubgroup M)
  (cs : CoxeterSystem C P.affineWeylGroup)

/-- The lift `λ̃ = T_{p_λ}` to the affine braid group of the translation `p_λ` by `λ ∈ L`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution*, §0.1, unnumbered, p. 8.
Catalogue: rt-con-bernstein-type-lifts-theta-lambda-positive-braid-semigroup-b. -/
def translationLift (l : L) : P.affineBraidGroup L cs :=
  LengthBraidGroup.of ⟨AffineEquiv.constVAdd R M l,
    Subgroup.mem_sup_right (Subgroup.subset_closure ⟨l, l.2, rfl⟩)⟩

open scoped Classical in
/-- Auxiliary: the element `μ̃ ν̃⁻¹` for `λ = μ - ν` with `μ, ν ∈ L` dominant for `b`
(`⟨μ, α^∨⟩ ≥ 0` for `α > 0`), for a chosen such splitting; `1` if there is none. Here `cs` and `b`
are free: for a base `b` not tied to `cs` this need not be the source's `θ_λ`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution*, §0.1, unnumbered, p. 8 (auxiliary; the
printed notion is `RootPairing.bernsteinElement`).
Catalogue: rt-con-bernstein-type-lifts-theta-lambda-positive-braid-semigroup-b. -/
def bernsteinLift [CharZero R] [LE R] (b : P.Base) (l : L) : P.affineBraidGroup L cs :=
  if h : ∃ m : L × L, (m.1 : M) ∈ P.flip.dominantChamber {i | b.IsPos i} ∧
      (m.2 : M) ∈ P.flip.dominantChamber {i | b.IsPos i} ∧ l = m.1 - m.2 then
    P.translationLift L cs h.choose.1 * (P.translationLift L cs h.choose.2)⁻¹
  else 1

/-- The positive braid monoid `B_aff^{Cox,+}`: generated by the lifts `s̃ = T_s` of the simple
reflections `s` of the Coxeter system `(W_a, S_a)`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution*, §0.1, unnumbered, p. 8.
Catalogue: rt-con-bernstein-type-lifts-theta-lambda-positive-braid-semigroup-b. -/
def positiveBraidMonoid : Submonoid (P.affineBraidGroup L cs) :=
  Submonoid.closure (Set.range fun s : B ↦ (LengthBraidGroup.of
    ⟨((cs.simple s : P.affineWeylGroup) : M ≃ᵃ[R] M), Subgroup.mem_sup_left (cs.simple s).2⟩ :
      P.affineBraidGroup L cs))

end RootPairing

namespace RootPairing

variable {ι R M N : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [AddCommGroup M]
  [Module R M] [AddCommGroup N] [Module R N] (P : RootPairing ι R M N) {B : Type*}
  {C : CoxeterMatrix B} (L : AddSubgroup M) (cs : CoxeterSystem C P.affineWeylGroup)

/-- The tie of the Coxeter system `cs` on `W_a` to the base `b`: the simple reflections of `cs` are
the reflections in the walls of the alcove `A₀ = {x | 0 < ⟨x, α^∨⟩ < 1 for α > 0}`, which lies in
the `b`-dominant chamber and has `0` in its closure. An affine map is a simple reflection iff it is
`s_{α,m}` for a point `y` of the closed alcove `0 ≤ ⟨y, α^∨⟩ ≤ 1` (`α > 0`) with `⟨y, α^∨⟩ = m`
that lies on no other hyperplane `⟨x, β^∨⟩ = n` (every such `s_{β,n}` is `s_{α,m}`).
Not claimed: that such a `cs` exists for every root pairing (for a finite crystallographic root
system it is the standard Coxeter structure of `W_a`, a result).
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution*, §0.1, unnumbered, p. 8.
Catalogue: rt-con-bernstein-type-lifts-theta-lambda-positive-braid-semigroup-b. -/
def IsAlcoveWallSystem (b : P.Base) : Prop :=
  ∀ r : M ≃ᵃ[R] M, (∃ s, ((cs.simple s : P.affineWeylGroup) : M ≃ᵃ[R] M) = r) ↔
    ∃ (i : ι) (m : ℤ) (y : M), r = P.affineReflection i m ∧ P.coroot' i y = m ∧
      (∀ j, b.IsPos j → 0 ≤ P.coroot' j y ∧ P.coroot' j y ≤ 1) ∧
      ∀ (j : ι) (n : ℤ), P.coroot' j y = n → P.affineReflection j n = r

/-- The Bernstein element `θ_λ = μ̃ ν̃⁻¹` for `λ = μ - ν` with `μ, ν ∈ L` dominant for `b`
(`⟨μ, α^∨⟩ ≥ 0` for `α > 0`), for a chosen such splitting; `1` if there is none. The Coxeter
system `cs` is tied to `b` (`IsAlcoveWallSystem`), over an ordered field. The source's `L` is
the weight lattice `Λ`, a `W`-stable lattice containing the root lattice; here `L` is any additive
subgroup of `M` (lengths of non-integral translations are junk, see `extendedLength`).
Not claimed (results): that `θ_λ` does not depend on the splitting, that `θ_λ = λ̃` for dominant
`λ`, and that `λ ↦ θ_λ` is an injective homomorphism `L → B_aff`.
See more: Bezrukavnikov–Mirković, *Representations of semisimple Lie algebras in prime
characteristic and noncommutative Springer resolution*, §0.1, unnumbered, p. 8.
Catalogue: rt-con-bernstein-type-lifts-theta-lambda-positive-braid-semigroup-b. -/
def bernsteinElement (b : P.Base) (_hb : P.IsAlcoveWallSystem cs b) (l : L) :
    P.affineBraidGroup L cs :=
  P.bernsteinLift L cs b l

end RootPairing
