import Canon.LinearAlgebra.RootSystem.AffineWeylGroup
import Canon.RepresentationTheory.Soergel.Bimodule
import Mathlib.LinearAlgebra.RootSystem.Base

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- A subset `X ⊆ W` of a Coxeter group is an ideal in the Bruhat order if it is downward closed:
`z ≤ x ∈ X` implies `z ∈ X`.
See more: Elias–Williamson, *The Hodge theory of Soergel bimodules*, §1.2.5, unnumbered (p. 10).
Catalogue: rt-def-order-ideal-poset. -/
def IsBruhatIdeal (X : Set W) : Prop :=
  ∀ ⦃z x : W⦄, cs.BruhatLE z x → x ∈ X → z ∈ X

/-- The Bruhat stroll of a 01-sequence `e` of an expression `ω = s_1 ⋯ s_m`: the sequence
`x_i = s_1^{e_1} s_2^{e_2} ⋯ s_i^{e_i}`, `0 ≤ i ≤ m`, with `x_0 = 1`.
See more: Elias–Williamson, *Soergel calculus*, §2.4, unnumbered (p. 16).
Catalogue: rt-def-bruhat-stroll. -/
def bruhatStroll (ω : List B) (e : Fin ω.length → Bool) (i : Fin (ω.length + 1)) : W :=
  ((List.ofFn fun k : Fin ω.length ↦ if e k then cs.simple (ω.get k) else 1).take i).prod

/-- The end-point `w_e = x_m` of the Bruhat stroll of a 01-sequence `e` of `ω = s_1 ⋯ s_m`; the
subsequence `e` of `ω` expresses `w_e`.
See more: Elias–Williamson, *Soergel calculus*, §2.4, unnumbered (p. 16).
Catalogue: rt-def-bruhat-stroll. -/
def subexpressionEndpoint (ω : List B) (e : Fin ω.length → Bool) : W :=
  cs.bruhatStroll ω e (Fin.last _)

/-- The path dominance order on the 01-sequences of an expression `ω`: `f ≤ e` if the Bruhat
strolls `y_i` of `f` and `x_i` of `e` satisfy `y_i ≤ x_i` in the Bruhat order for all `0 ≤ i ≤ m`.
See more: Elias–Williamson, *Soergel calculus*, §2.4, unnumbered (p. 17).
Catalogue: rt-def-path-dominance-order. -/
def PathDominanceLE (ω : List B) (f e : Fin ω.length → Bool) : Prop :=
  ∀ i, cs.BruhatLE (cs.bruhatStroll ω f i) (cs.bruhatStroll ω e i)

end CoxeterSystem

namespace RootPairing

section Field

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] (P : RootPairing ι R M N)

/-- The root `γ` is a highest root for the base `b`: for every root `α`, `γ - α` is a
non-negative integral combination of the simple roots.
Fiebig describes `γ` only briefly, as the largest root (p. 4); 'largest' is read here as
greatest for α ≤ β iff β − α ∈ ℕΠ, which p. 4 does not spell out. The source's hypotheses on the
root system (not stated on p. 4) are not imposed here (any root
pairing over a commutative ring), so existence and uniqueness of `γ` are not asserted.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §2.4, unnumbered (p. 4).
Catalogue: rt-def-coxeter-system-3. -/
def Base.IsHighestRoot {P : RootPairing ι R M N} (b : P.Base) (γ : ι) : Prop :=
  ∀ j, P.root γ - P.root j ∈ AddSubmonoid.closure (P.root '' b.support)

/-- Fiebig's set `Ŝ = {s_{α,0} | α ∈ Π} ∪ {s_{γ,1}}` of affine reflections of `N` (Fiebig's `V*`),
`s_{α,n}(v) = v - (⟨α, v⟩ - n) α^∨`, for a base `b` (`Π`) and a root `γ` (the highest root).

The source's hypotheses on the root system are not stated here.
Here `γ` is a free index, not tied to `b`, so the definition is wider than the source: its value
is Fiebig's `Ŝ` only under `b.IsHighestRoot γ`; for any other `γ` it is a set of affine
reflections. Every user must carry `b.IsHighestRoot γ`; `IsAlcoveCoxeterSystem` does, as its
first conjunct. The affine reflections are `P.flip.affineReflection i n`, which agree with
Fiebig's formula `s_{α,n}(v) = v - (⟨α, v⟩ - n) α^∨` (the agreement lemma
`RootPairing.flip_affineReflection_apply_eq_sub_smul`).
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §2.4, unnumbered (p. 4).
Catalogue: rt-def-coxeter-system-3. -/
def affineSimpleReflections (b : P.Base) (γ : ι) : Set (N ≃ᵃ[R] N) :=
  (fun i ↦ P.flip.affineReflection i 0) '' b.support ∪ {P.flip.affineReflection γ 1}

/-- A Coxeter system `cs` on the affine Weyl group `Ŵ` is Fiebig's `(Ŵ, Ŝ)` for the base `b` if
`γ` is the highest root and the simple reflections of `cs` are exactly `Ŝ`; its length function
and Bruhat order are `cs.length` and `cs.BruhatLE`.
See more: Fiebig, *An upper bound on the exceptional characteristics for Lusztig's character
formula*, §2.4, unnumbered (p. 4).
Catalogue: rt-def-coxeter-system-3. -/
def IsAlcoveCoxeterSystem (b : P.Base) (γ : ι) {B : Type*} {C : CoxeterMatrix B}
    (cs : CoxeterSystem C P.flip.affineWeylGroup) : Prop :=
  b.IsHighestRoot γ ∧
    Set.range (fun s ↦ (cs.simple s : N ≃ᵃ[R] N)) = P.affineSimpleReflections b γ

/-- The partial order on coweights: `x ≤ y` if `y - x` is a non-negative integral combination of
the simple coroots of the base `b`; on dominant coweights it is the Bruhat order.
See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
§0.3.5, prose (p. 8).
Catalogue: rt-def-bruhat-order-coweights. -/
def Base.CoweightLE {P : RootPairing ι R M N} (b : P.Base) (x y : N) : Prop :=
  y - x ∈ AddSubmonoid.closure (P.coroot '' b.support)

end Field

section Datum

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N)

/-- The Iwahori–Weyl group `W̃ ≅ X_•(T) ⋊ W` of a root datum, acting on the coweight lattice
`N = X_•(T)` by affine automorphisms: generated by the translations `t_λ`, `λ ∈ X_•(T)`, and the
reflections `s_α` of `N`.
See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Remark 2.1.22 (p. 29).
Catalogue: rt-def-iwahori-weyl-group. -/
def iwahoriWeylGroup : Subgroup (N ≃ᵃ[ℤ] N) :=
  Subgroup.closure (Set.range (AffineEquiv.constVAdd ℤ N) ∪
    Set.range fun i ↦ (P.coreflection i).toAffineEquiv)

variable [Fintype ι]

/-- The length `ℓ : W̃ → ℕ` for the base `b`: the number of affine root hyperplanes
`H_{α,n} = {v | ⟨α, v⟩ = n}` (`α > 0`, `n ∈ ℤ`) separating the base alcove
`{v | 0 < ⟨α, v⟩ < 1 for all α > 0}` of `b` from its image under `x`. For `x = t_λ w` (`λ = x 0`,
`w` the linear part) it is the Iwahori–Matsumoto sum
`Σ_{α > 0, w⁻¹α > 0} |⟨α, λ⟩| + Σ_{α > 0, w⁻¹α < 0} |⟨α, λ⟩ - 1|`, where `w⁻¹α > 0` means
`⟨α, w v⟩ = ⟨β, v⟩` for all `v` and some positive root `β`.
See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Remark 2.1.22 (p. 29).
Catalogue: rt-def-iwahori-weyl-group. -/
noncomputable def iwahoriLength (b : P.Base) (x : N ≃ᵃ[ℤ] N) : ℕ :=
  open Classical in
  ∑ i ∈ Finset.univ.filter b.IsPos,
    if ∃ j, b.IsPos j ∧ ∀ v, P.root' i (x.linear v) = P.root' j v then (P.root' i (x 0)).natAbs
    else (P.root' i (x 0) - 1).natAbs

/-- The Bruhat order on `W̃` for the base `b`: the reflexive-transitive closure of `x < x s`, for
`s = s_{α,m}` an affine reflection of `N` with `ℓ(x) < ℓ(x s)` (`ℓ = P.iwahoriLength b`). On
`W̃ = W_aff ⋊ Ω` it is `x' τ ≤ y' τ` iff `x' ≤ y'` in the Bruhat order of the alcove Coxeter system.
See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Remark 2.1.22 (p. 29).
Catalogue: rt-def-iwahori-weyl-group. -/
def IwahoriBruhatLE (b : P.Base) (x y : N ≃ᵃ[ℤ] N) : Prop :=
  Relation.ReflTransGen (fun u v ↦ ∃ i m, v = u * P.flip.affineReflection i m ∧
    P.iwahoriLength b u < P.iwahoriLength b v) x y

end Datum

end RootPairing
