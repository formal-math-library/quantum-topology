import Canon.AlgebraicTopology.HomotopyLimit.Pullback
import Canon.AlgebraicTopology.SingularCohomology.Basic
import Canon.AlgebraicTopology.TQFT.FiniteGauge.Extended
import Canon.AlgebraicTopology.TQFT.FiniteGauge.GroupoidRing
import Canon.CategoryTheory.Monoidal.Braided.TwistedSkyscraper
import Mathlib.Analysis.Complex.Circle

noncomputable section

open CategoryTheory
open scoped Topology

universe u v

namespace HomotopyGaugeTheory

variable (K : Type*) [CommRing K]

/-- `Sum_{m+2}(X) = R_{m+1}(X)`, the value of the quantization functor on an object `X` of `F H`,
as its underlying 1-algebra (`Sum_1(X) = R_0(X)` is `GroupoidRing.ComponentFunctions`).
Only the object value of (8.5), as an underlying 1-algebra (a carrier): `X` is any space here,
where the page takes `X` in `F H`; neither finite homotopy type nor connectivity is asked. The
higher multiplications, `F H_n`, `Alg[n-1]` and the functor `Sum_n` are not constructed. That
`GroupoidRing.TowerAlgebra K m X` is `R_{m+1}(X)` rests on that module.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, (8.5), p. 32.
Catalogue: qt-con-the-quantization-functor-sum-n. -/
abbrev sumObj (m : ℕ) (X : Type*) [TopologicalSpace X] : Type _ :=
  GroupoidRing.TowerAlgebra K m X

/-- `R_{m+1}` of the mapping space `Map(N, X)` (compact-open topology), that is
`sumObj K m C(N, X)`, as an algebra only.

This is much less than the source's `Sum_n`, a functor of symmetric monoidal `n`-categories that
takes a local system on a finite groupoid to its colimit and a correspondence to the composite of
pull and push.  Here there is no functor, no value on a bordism, no target category and no local
system.  What is left is one value: that of the theory with target `X`, `n = m + 2`, on a closed
`0`-manifold `N`.  `N` and `X` may be any spaces and `m` is not tied to the dimension of `N`; for a
closed `k`-dimensional `N` the theory has the value `R_{n-1-k}(Map(N, X))`, which this is not when
`k > 0`.  The values on closed manifolds and on bordisms, with a local system and in a general
target category, are `HomotopyGaugeTheory.quantumTheory` and `HomotopyGaugeTheory.quantumTheoryHom`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, (8.5), p. 32.
Catalogue: qt-con-the-quantization-functor-sum-n. -/
abbrev targetTheory (m : ℕ) (N X : Type*) [TopologicalSpace N] [TopologicalSpace X] : Type _ :=
  sumObj K m C(N, X)

variable {C C' D X Y : Type*} [TopologicalSpace C] [TopologicalSpace C'] [TopologicalSpace D]
  [TopologicalSpace X] [TopologicalSpace Y]

/-- The homotopy fibre `F` of a correspondence `c : C → X × Y` over `p`: triples `(γ, x, *)` with
`γ` a path in `X × Y` from `c x` to `p`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered (1-morphisms),
p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
abbrev hofib (c : C(C, X × Y)) (p : X × Y) : Type _ :=
  ContinuousMap.HomotopyPullback c (ContinuousMap.const Unit p)

/-- `R_{m+1}(F)` for a 1-morphism `c : C → X × Y`, with `F` the homotopy fibre over the point `p`,
as an algebra only.

This is less than the source's `Sum_n(C)`, `n = m + 3`: that is the tensor product of `R_{n-1}(X)`
and `R_{n-1}(Y)` over `R_{n-1}(C)` with its structure of a bimodule, which the source then
identifies with `R_{n-2}(F)`.  Neither the tensor product nor the identification nor the actions of
`R_{n-1}(X)` and `R_{n-1}(Y)` are constructed here.  `X`, `Y` and `C` need be neither connected nor
in `F H`, and the value depends on the path component of `p`.  For `n = 2` the bimodule and its
description as a tensor product are `HomotopyGaugeTheory.sumTwoLeft`,
`HomotopyGaugeTheory.sumTwoRight` and `HomotopyGaugeTheory.sumTwoBalancedEquiv`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.4, unnumbered (1-morphisms),
p. 33.
Catalogue: qt-con-sum-n-on-a-1-morphism-the-bimodule-rn-2-f. -/
abbrev sumBimodule (m : ℕ) (c : C(C, X × Y)) (p : X × Y) : Type _ :=
  GroupoidRing.TowerAlgebra K m (hofib c p)

/-- The space `G` of (8.7) for a 2-morphism `D → C ×_{X × Y} C'` (legs `α`, `β`, with
`c ∘ α = c' ∘ β`): the homotopy fibre over `(f, f')` of the map `h : H → F × F'`, `(γ, d) ↦
((γ, α d), (γ, β d))`, where `H`, `F`, `F'` are the homotopy fibres of `D`, `C`, `C'` over `p`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, (8.7), p. 33.
Catalogue: qt-con-sum-n-on-a-2-morphism-the-multi-module-from-g. -/
abbrev multiModuleFibre {c : C(C, X × Y)} {c' : C(C', X × Y)} (α : C(D, C)) (β : C(D, C'))
    (hD : c.comp α = c'.comp β) (p : X × Y) (f : hofib c p) (f' : hofib c' p) : Type _ :=
  ContinuousMap.HomotopyPullback
    (⟨fun x => (⟨(x.1.1, α x.1.2.1, x.1.2.2), x.2.1, x.2.2⟩,
        ⟨(x.1.1, β x.1.2.1, x.1.2.2), x.2.1.trans (DFunLike.congr_fun hD _), x.2.2⟩), by
      refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _) <;>
        fun_prop⟩ : C(hofib (c.comp α) p, hofib c p × hofib c' p))
    (ContinuousMap.const Unit (f, f'))

/-- `Sum_{m+4}(D) = R_{m+1}(G)` on a 2-morphism, `G` the space `multiModuleFibre` of (8.7).
The underlying 1-algebra of `R_{n-3}(G)` (`n = m + 4`) only; the `ΩF × ΩF'` and `ΩX × ΩY`
actions, the quotient presentation (8.7) and the tensor presentations are not constructed;
connectivity is not asked, so `G` depends on the chosen `p`, `f`, `f'`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, (8.7), p. 33.
Catalogue: qt-con-sum-n-on-a-2-morphism-the-multi-module-from-g. -/
abbrev sumMultiModule (m : ℕ) {c : C(C, X × Y)} {c' : C(C', X × Y)} (α : C(D, C)) (β : C(D, C'))
    (hD : c.comp α = c'.comp β) (p : X × Y) (f : hofib c p) (f' : hofib c' p) : Type _ :=
  GroupoidRing.TowerAlgebra K m (multiModuleFibre α β hD p f f')

/-- An object of `F H^τ_n`: a space of finite homotopy type with a singular `n`-cocycle `τ`
valued in `T = ℝ/ℤ`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, Remark 8.6, p. 32.
Catalogue: qt-con-the-twisted-category-f-h-n-and-twisted-functor-f. -/
structure TwistedSpace (n : ℕ) where
  /-- The space. -/
  X : TopCat.{u}
  /-- `X` has finitely many path components and finitely many finite homotopy groups. -/
  finite : ∃ d, IsFiniteHomotopyType X d
  /-- The `T`-valued `n`-cocycle. -/
  τ : X.singularCocycles (AddCircle (1 : ℝ)) n

/-- A 1-morphism of `F H^τ_{k+1}`: a correspondence `S ← C → S'` in `F H` with a homotopy between
the pulled-back cocycles, a `k`-cochain `η` on `C` with `δη = snd^*τ' - fst^*τ`.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, Remark 8.6, p. 32.
Catalogue: qt-con-the-twisted-category-f-h-n-and-twisted-functor-f. -/
structure TwistedCorrespondence {k : ℕ} (S S' : TwistedSpace.{u} (k + 1)) where
  /-- The apex. -/
  C : TopCat.{u}
  /-- The apex lies in `F H`. -/
  finite : ∃ d, IsFiniteHomotopyType C d
  /-- The leg to the source. -/
  fst : C ⟶ S.X
  /-- The leg to the target. -/
  snd : C ⟶ S'.X
  /-- The homotopy between the pulled-back cocycles. -/
  η : C.SimplexCochain (AddCircle (1 : ℝ)) k
  /-- `δη = snd^*τ' - fst^*τ`. -/
  coboundary_eq : C.singularCoboundary (AddCircle (1 : ℝ)) k η =
    TopCat.pullCochain (AddCircle (1 : ℝ)) snd (k + 1) S'.τ -
      TopCat.pullCochain (AddCircle (1 : ℝ)) fst (k + 1) S.τ

/-- Auxiliary: the twisted count with the product of (8.2) cut at a given degree `D`,
`Σ_{c ∈ π₀ X} τ(c) Π_{1 ≤ i ≤ D} |π_i(X, x_c)|^{(-1)^i}`. The bound `D` is a datum, not tied to
`X`; it agrees with `twistedCardinality X τ` when `π_i = 0` above `D` (the bound of
`IsFiniteHomotopyType X D` and `partitionFunction D`). It is zero if `π₀ X` is infinite, and an
infinite `π_i(X, x_c)` makes its component contribute zero.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, (8.2), p. 30, and §8.3,
unnumbered, p. 32 (auxiliary; the printed notion is `twistedCardinality`).
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
def twistedCount (D : ℕ) (X : Type*) [TopologicalSpace X] (τ : ZerothHomotopy X → Circle) : ℂ :=
  ∑ᶠ c, (τ c : ℂ) * ∏ i ∈ Finset.Icc 1 D,
    (Nat.card (π_ i X (GroupoidRing.basepoint c)) : ℂ) ^ ((-1 : ℤ) ^ i)

/-- The twisted `(-1)`-algebra: for `τ ∈ H⁰(X; T)`, a phase on each path component, the points
of `X` weighted by their phase before counting, the homotopy cardinality (8.2) with phases,
`Σ_{c ∈ π₀ X} τ(c) Π_{i ≥ 1} |π_i(X, x_c)|^{(-1)^i}`, the product over all `i ≥ 1`, at the base
point `x_c = GroupoidRing.basepoint c` of each component. On `F H` only finitely many factors
differ from `1`. With `τ ≡ 1` it is the untwisted `R_{-1}(X)`.
Not claimed: a meaning off `F H`. There the value is a convention of `finsum`, `Nat.card` and
`finprod`: a component with infinitely many factors different from `1` is weighted by `1`;
otherwise a component with an infinite `π_i(X, x_c)` contributes zero; the sum is zero if
infinitely many components contribute a non-zero term.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, (8.2), p. 30, and §8.3,
unnumbered, p. 32.
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
def twistedCardinality (X : Type*) [TopologicalSpace X] (τ : ZerothHomotopy X → Circle) : ℂ :=
  ∑ᶠ c, (τ c : ℂ) * ∏ᶠ (i : ℕ) (_ : 1 ≤ i),
    (Nat.card (π_ i X (GroupoidRing.basepoint c)) : ℂ) ^ ((-1 : ℤ) ^ i)

/-- Auxiliary: for holonomy characters `χ_c : π₁(X, x_c) → T`, ALL functions on `π₀ X` whose
value at `c` lies in the `χ_c`-invariant line of `ℂ` (a product over the components, not a
sum). It agrees with `twistedInvariantLines X χ` when `π₀ X` is finite.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.3, unnumbered, p. 32
(auxiliary; the printed notion is `twistedInvariantLines`).
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
def twistedComponentFunctions (X : Type*) [TopologicalSpace X]
    (χ : ∀ c : ZerothHomotopy X, FundamentalGroup X (GroupoidRing.basepoint c) →* Circle) :
    Submodule ℂ (GroupoidRing.ComponentFunctions ℂ X) where
  carrier := {f | ∀ c g, (χ c g : ℂ) * f c = f c}
  add_mem' := by
    intro f f' hf hf'
    simp only [Set.mem_ofPred_eq] at hf hf' ⊢
    intro c g
    rw [Pi.add_apply, mul_add, hf c g, hf' c g]
  zero_mem' := by simp only [Set.mem_ofPred_eq, Pi.zero_apply, mul_zero, implies_true]
  smul_mem' := by
    intro a f hf
    simp only [Set.mem_ofPred_eq] at hf ⊢
    intro c g
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, hf c g]

/-- The twisted `0`-algebra `R_0^τ(X)`: for `τ ∈ H¹(X; T)`, given by its holonomy characters
`χ_c : π₁(X, x_c) → T` at the base point `x_c = GroupoidRing.basepoint c` of each component,
the sum of the `χ_c`-invariant lines of `ℂ`: the finitely supported functions on `π₀ X` whose
value at `c` is `χ_c`-invariant (only the components with trivial `χ_c` contribute).
Not claimed: the passage from a class `τ ∈ H¹(X; T)` to the characters `χ` (holonomy,
`H¹(X; T) ≅ Π_c Hom(π₁(X, x_c), T)`); `χ` is the input.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.3, unnumbered, p. 32,
and §8.2, unnumbered, p. 31 (⸤(finitely supported) functions⸥).
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
def twistedInvariantLines (X : Type*) [TopologicalSpace X]
    (χ : ∀ c : ZerothHomotopy X, FundamentalGroup X (GroupoidRing.basepoint c) →* Circle) :
    Submodule ℂ (GroupoidRing.ComponentFunctions ℂ X) where
  carrier := {f | (Function.support f).Finite ∧ ∀ c g, (χ c g : ℂ) * f c = f c}
  add_mem' := by
    intro f f' hf hf'
    refine ⟨(hf.1.union hf'.1).subset (Function.support_add f f'), fun c g => ?_⟩
    rw [Pi.add_apply, mul_add, hf.2 c g, hf'.2 c g]
  zero_mem' := ⟨by rw [Function.support_zero]; exact Set.finite_empty, fun _ _ => mul_zero _⟩
  smul_mem' := by
    intro a f hf
    refine ⟨hf.1.subset (Function.support_const_smul_subset a f), fun c g => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, hf.2 c g]

/-- The twisted `1`-algebra `R_1^τ(X)`: for `τ` given on each component by a normalized
`T`-valued 2-cocycle `θ_c` of `π₁(X, x_c)` (`groupCohomology.IsNormalizedMulCocycle₂`, the central
extension of `π₁`), the product of the twisted group algebras `ℂ^{θ_c}[π₁(X, x_c)]` (the library's
`L^θ`, spanned by `l_g` with `l_g l_h = θ_c(g, h) l_{gh}`, which holds by the cocycle condition).
The normalization `θ_c(1, 1) = 1` loses nothing: every 2-cocycle is cohomologous to a normalized
one, and cohomologous cocycles give isomorphic algebras.
A product over the components: it is the printed sum when `π₀ X` is finite, as on `F H`, the
page's domain; for infinite `π₀ X` nothing is claimed. Not claimed: the passage from a class
`τ ∈ H²(X; T)` to the cocycles `θ_c`; `θ` is the input.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.3, unnumbered, p. 32.
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
abbrev twistedGroupoidAlgebra (X : Type*) [TopologicalSpace X]
    (θ : ∀ c : ZerothHomotopy X, {θ : FundamentalGroup X (GroupoidRing.basepoint c) ×
      FundamentalGroup X (GroupoidRing.basepoint c) → Circle //
        groupCohomology.IsNormalizedMulCocycle₂ θ}) : Type _ :=
  ∀ c, GroupGrading.carrier
    (CrossedGroupAlgebra.twistedPiece ℂ fun q => Circle.toUnits ((θ c).1 q))

/-- The twisted `3`-algebra of a pure gerbe `X = K(π, 2)`, `π` abelian, taken here as
`TwistedSkyscraper.BraidedSkyscraperCategory` on `π` with the function `x ↦ (q x : ℂ)`.
This is more general than the source (§8.3, p. 32), where `q` is quadratic: here `q` is any
function `π → Circle`. Being quadratic is not part of the type, unlike `θ` for `m = 1`, which is
a subtype carrying the cocycle condition. The claim that `twistedGerbeAlgebra π q` is empty
unless `q` is quadratic is argued informally and is not checked.
Not claimed: the passage from a class `τ ∈ H⁴(K(π, 2); T)` to `q`; `q` is the input.
See more: Freed–Hopkins–Lurie–Teleman, TQFTs from compact Lie groups, §8.3, unnumbered, p. 32.
Catalogue: qt-def-twisted-m-algebra-twisted-tqft-by-a-class-h-n-x-t. -/
abbrev twistedGerbeAlgebra (π : Type*) [AddCommGroup π] (q : π → Circle) :=
  TwistedSkyscraper.BraidedSkyscraperCategory.{u, v} π fun x => (q x : ℂ)

end HomotopyGaugeTheory
