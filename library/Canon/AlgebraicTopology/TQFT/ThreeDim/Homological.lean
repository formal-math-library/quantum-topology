import Canon.AlgebraicTopology.TQFT.ThreeDim.Basic
import Canon.Topology.MappingClassGroup.Torelli
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.Grp.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Instances.AddCircle.Real

open CategoryTheory MonoidalCategory Polynomial Set Function AlgebraicTopology Module
open scoped Manifold ContDiff TensorProduct

noncomputable section

universe u v w

local notation "𝓑" n:max => ModelWithCorners.prod (𝓡 n) (𝓡∂ 1)
set_option quotPrecheck false in
set_option hygiene false in
local notation "𝓗₁" => (singularHomologyFunctor AddCommGrpCat.{u} 1).obj
  (AddCommGrpCat.of (ULift.{u} ℤ))

namespace ClosedOrientedManifold

variable {n : ℕ} {Y : ClosedOrientedManifold.{u} n}

/-- `f` is in the Torelli group: it preserves the orientation, and `f_* = 1` on `H₁(Σ; ℤ)` and
on `H₂(Σ; ℤ)`.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §8.5, unnumbered.
Catalogue: qt-def-homological-and-strictly-homological-tqft. -/
def IsTorelli (f : Diffeomorph (𝓡 n) (𝓡 n) Y Y ∞) : Prop :=
  Y.orientation.IsPreservedBy Y.orientation f ∧
    Homeomorph.homologyAction 1 f.toHomeomorph = 1 ∧ Homeomorph.homologyAction 2 f.toHomeomorph = 1

/-- `W : Σ → Σ` is `M` cut open along a surface `Σ = g⁻¹(0)` dual to `φ = f_*`, `g ≃ f`:
`q : W → M` an orientation-preserving immersion, injective off each end, gluing `inclIn y` to
`inclOut y`; `h : W → [0, 1]` lifts `g ∘ q`, `0` on the incoming end, `1` on the outgoing, in
`(0, 1)` inside.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §8.5, unnumbered.
Catalogue: qt-con-the-invariant-v-m-trace-v-c-of-a-cyclic-cover. -/
def Cobordism.IsCutOf {Y : ClosedOrientedManifold.{u} 2} (M : ClosedOrientedManifold.{u} 3)
    (f : C(M, UnitAddCircle)) (W : Cobordism Y Y) : Prop :=
  ∃ (g : C(M, UnitAddCircle)) (q : W.W → M) (h : C(W.W, ℝ)), g.Homotopic f ∧
    ContMDiff (𝓑 2) (𝓡 3) ∞ q ∧ Surjective q ∧ q ∘ W.inclIn = q ∘ W.inclOut ∧
    InjOn q (range W.inclIn)ᶜ ∧ InjOn q (range W.inclOut)ᶜ ∧
    (∀ x, Injective (mfderiv (𝓑 2) (𝓡 3) q x)) ∧
    (∀ x (b : Basis (Fin (2 + 1)) ℝ (TangentSpace (𝓑 2) x))
      (b' : Basis (Fin 3) ℝ (TangentSpace (𝓡 3) (q x))),
      (∀ i, b' i = mfderiv (𝓑 2) (𝓡 3) q x (b i)) →
        (b.orientation = W.orientation.toFun x ↔ b'.orientation = M.orientation.toFun (q x))) ∧
    (∀ x, (h x : UnitAddCircle) = g (q x)) ∧ h ∘ W.inclIn = 0 ∧ h ∘ W.inclOut = 1 ∧
    ∀ x ∉ range W.inclIn ∪ range W.inclOut, h x ∈ Ioo 0 1

end ClosedOrientedManifold

open ClosedOrientedManifold

namespace ComplementaryLemmas

/-- The pairs of a class in `H₁(Y₀; ℤ)` and a class in `H₁(Y₁; ℤ)`, of the two ends of a cobordism
`W`, that have the same image in `H₁(W; ℤ)`. -/
def homologyRelation {n : ℕ} {Y₀ Y₁ : ClosedOrientedManifold.{u} n} (W : Cobordism Y₀ Y₁) :
    Set ((𝓗₁).obj (TopCat.of Y₀) × (𝓗₁).obj (TopCat.of Y₁)) :=
  {p | (𝓗₁).map (TopCat.ofHom ⟨W.inclIn, W.isSmoothEmbedding_inclIn.isEmbedding.continuous⟩) p.1 =
    (𝓗₁).map (TopCat.ofHom ⟨W.inclOut, W.isSmoothEmbedding_inclOut.isEmbedding.continuous⟩) p.2}

/-- `V` is a half-projective theory with parameter `x`: it sends identities to identities, and a
composite `W` of `W₁` and `W₂` to `x ^ μ(W₁, W₂)` times the composite of their values, up to a unit
of `R` that depends only on the homology relations of `W₁` and `W₂`.

The source writes this rule without a unit. Its examples need one: the values of the Frohman–Nicas
theory are determined up to sign only, and the Reshetikhin–Turaev theories have a framing anomaly,
a power of a root of unity whose exponent is a Maslov index of the homology relations.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §8.5, p. 498. -/
def IsHalfProjective {C : OrientedBordismCategory.{u} 2} {S : DisjointUnionBraiding C}
    {R : Type w} [CommRing R] (x : R) (V : S.Cob ⥤q ModuleCat.{v} R) : Prop :=
  (∀ Y : S.Cob, V.map (𝟙 Y) = 𝟙 (V.obj Y)) ∧
    ∃ unit : ∀ Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} 2,
      Set ((𝓗₁).obj (TopCat.of Y₀) × (𝓗₁).obj (TopCat.of Y₁)) →
        Set ((𝓗₁).obj (TopCat.of Y₁) × (𝓗₁).obj (TopCat.of Y₂)) → Rˣ,
      ∀ {Y₀ Y₁ Y₂ : ClosedOrientedManifold.{u} 2} (W₁ : Cobordism Y₀ Y₁) (W₂ : Cobordism Y₁ Y₂)
        (W : Cobordism Y₀ Y₂),
        C.comp W₁.toClass W₂.toClass = W.toClass → V.map (X := Y₀) (Y := Y₂) W.toClass =
          (unit Y₀ Y₁ Y₂ (homologyRelation W₁) (homologyRelation W₂) *
            x ^ W₁.gluingDefect W₂ W : R) •
            (V.map (X := Y₀) (Y := Y₁) W₁.toClass ≫ V.map (X := Y₁) (Y := Y₂) W₂.toClass)

end ComplementaryLemmas

namespace TQFT

variable {C : OrientedBordismCategory.{u} 2} {S : DisjointUnionBraiding C}
  {R : Type w} [CommRing R] {k : Type w} [CommRing k]

/-- `V` is homological: every Torelli mapping class of a connected `Σ_g` acts as `1` (on every
mapping cylinder `W.IsMappingCylinderFun f`), i.e. `V_[g] : Γ_g → GL(V(Σ_g))` factors through
`Γ_g ↠ Sp(2g, ℤ)`.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §8.5, unnumbered (before
Problem 8.13).
Catalogue: qt-def-homological-and-strictly-homological-tqft. -/
def IsHomological (V : S.Cob ⥤q ModuleCat.{v} R) : Prop :=
  ∀ (Y : ClosedOrientedManifold.{u} 2) [ConnectedSpace Y]
    (f : Diffeomorph (𝓡 2) (𝓡 2) Y Y ∞) (W : Cobordism Y Y), IsTorelli f →
      W.IsMappingCylinderFun f → V.map (X := Y) (Y := Y) W.toClass = 𝟙 _

/-- `V` is strictly homological: homological, and each `V_[g]` is algebraic (the restriction of
a rational representation of `Sp(2g)`): for every basis `c` of `H₁(Σ_g; ℤ)` there are a basis `b`
of `V(Σ_g)` and a matrix `P` of polynomials in the entries of a matrix on `H₁` with
`[V(C_f)]_b = P([f_*]_c)` for every orientation-preserving `f` (polynomials suffice: `det = 1` on
`Sp(2g)`). The condition is basis-independent, and `V(Σ_g)` is free of finite rank.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §8.5, unnumbered (before
Problem 8.13).
Catalogue: qt-def-homological-and-strictly-homological-tqft. -/
def IsStrictlyHomological (V : S.Cob ⥤q ModuleCat.{v} R) : Prop :=
  IsHomological V ∧ ∀ (Y : ClosedOrientedManifold.{u} 2) [ConnectedSpace Y] (n : ℕ)
    (c : Basis (Fin n) ℤ ((𝓗₁).obj (TopCat.of Y))), ∃ (m : ℕ) (b : Basis (Fin m) R (V.obj Y))
      (P : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n × Fin n) R)),
      ∀ (f : Diffeomorph (𝓡 2) (𝓡 2) Y Y ∞) (W : Cobordism Y Y),
        Y.orientation.IsPreservedBy Y.orientation f → W.IsMappingCylinderFun f →
          LinearMap.toMatrix b b (V.map (X := Y) (Y := Y) W.toClass).hom =
            P.map (MvPolynomial.eval fun ij => ((LinearMap.toMatrix c c
              ((𝓗₁).map (TopCat.ofHom ⟨f, f.continuous⟩)).hom.toIntLinearMap) ij.1 ij.2 : R))

/-- `V` has length `≤ L`: `V_[g]((II_g)^{L+1}) = 0`, i.e. `∏ᵢ (V(tᵢ) - 1) = 0` for all
Torelli `t₀, …, t_L` of every connected `Σ_g` (`II_g` is generated by the `t - 1`, `t` Torelli).
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §8.5, unnumbered.
Catalogue: qt-def-length-of-a-tqft. -/
def HasLengthLE (V : S.Cob ⥤q ModuleCat.{v} R) (L : ℕ) : Prop :=
  ∀ (Y : ClosedOrientedManifold.{u} 2) [ConnectedSpace Y]
    (f : Fin (L + 1) → Diffeomorph (𝓡 2) (𝓡 2) Y Y ∞) (W : Fin (L + 1) → Cobordism Y Y),
    (∀ i, IsTorelli (f i) ∧ (W i).IsMappingCylinderFun (f i)) →
      (List.ofFn fun i => (V.map (X := Y) (Y := Y) (W i).toClass).hom - 1).prod = 0

/-- The length of `V`: the least `L` with `V_[g]((II_g)^{L+1}) = 0` (`⊤` if there is none); the
theories of length `0` are the homological ones.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §8.5, unnumbered.
Catalogue: qt-def-length-of-a-tqft. -/
def length (V : S.Cob ⥤q ModuleCat.{v} R) : ℕ∞ :=
  ⨅ (L : ℕ) (_ : HasLengthLE V L), (L : ℕ∞)

/-- `V` over `k[y]/y^{l+1}` is `q/l`-solvable: its constant-order theory `k ⊗ V` (`y ↦ 0`) has
length `q`.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §8.5, unnumbered.
Catalogue: qt-def-q-l-solvable-tqft. -/
def IsSolvable (q l : ℕ) (V : S.Cob ⥤q ModuleCat.{v} (AdjoinRoot (X ^ (l + 1) : k[X]))) :
    Prop :=
  length (V ⋙q (ModuleCat.extendScalars (AdjoinRoot.lift (RingHom.id k) 0
    (by simp only [eval₂_X_pow, ne_eq, Nat.add_one_ne_zero, not_false_eq_true,
      zero_pow]))).toPrefunctor) = q

/-- `V(M, φ) = trace V(C_Σ)`, `C_Σ` the cut of `M` along a surface dual to `φ = f_*` (chosen;
`0` if there is none).
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §8.5, unnumbered.
Catalogue: qt-con-the-invariant-v-m-trace-v-c-of-a-cyclic-cover. -/
def cyclicCoverTrace (V : S.Cob ⥤q ModuleCat.{v} R) (M : ClosedOrientedManifold.{u} 3)
    (f : C(M, UnitAddCircle)) : R := by
  classical exact
    if h : ∃ (Y : ClosedOrientedManifold.{u} 2) (W : Cobordism Y Y), W.IsCutOf M f then
      LinearMap.trace R _ (V.map (X := h.choose) (Y := h.choose)
        h.choose_spec.choose.toClass).hom
    else 0

/-- `λ^V_φ(M)`: the constant term of `V(M, φ) = λ^V_φ(M) + y Ξ^V_φ(M) ∈ k[y]/y²`.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §8.5, unnumbered.
Catalogue: qt-def-the-invariants-v-m-and-v-m-of-a-1-1-solvable-tqft. -/
def solvableLambda (V : S.Cob ⥤q ModuleCat.{v} (AdjoinRoot (X ^ 2 : k[X])))
    (M : ClosedOrientedManifold.{u} 3) (f : C(M, UnitAddCircle)) : k :=
  (AdjoinRoot.modByMonicHom (monic_X_pow 2) (cyclicCoverTrace V M f)).coeff 0

/-- `Ξ^V_φ(M)`: the `y`-coefficient of `V(M, φ) = λ^V_φ(M) + y Ξ^V_φ(M) ∈ k[y]/y²`.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §8.5, unnumbered.
Catalogue: qt-def-the-invariants-v-m-and-v-m-of-a-1-1-solvable-tqft. -/
def solvableXi (V : S.Cob ⥤q ModuleCat.{v} (AdjoinRoot (X ^ 2 : k[X])))
    (M : ClosedOrientedManifold.{u} 3) (f : C(M, UnitAddCircle)) : k :=
  (AdjoinRoot.modByMonicHom (monic_X_pow 2) (cyclicCoverTrace V M f)).coeff 1

/-- `V(M) = trace V(M : ∅ → ∅)` for a closed `M` (the cut along the empty surface; `0` if
none).
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §8.5, unnumbered.
Catalogue: qt-def-tqft-of-casson-type. -/
def closedValue (V : S.Cob ⥤q ModuleCat.{v} R) (M : ClosedOrientedManifold.{u} 3) : R := by
  classical exact
    if h : ∃ W : Cobordism (show ClosedOrientedManifold.{u} 2 from 𝟙_ S.Cob) (𝟙_ S.Cob),
      W.IsCutOf M (.const _ 0) then LinearMap.trace R _ (V.map h.choose.toClass).hom else 0

/-- `V` is of Casson type for `λ` (the Casson invariant, outside this module's imports): a
`1/1`-solvable half-projective theory, for some parameter, with `V(M) = 1 + (1/6) y λ(M)` on every
homology sphere `M` (formula (47)).
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §8.5, unnumbered.
Catalogue: qt-def-tqft-of-casson-type. -/
def IsCassonType [Invertible (6 : k)] (casson : ClosedOrientedManifold.{u} 3 → ℤ)
    (V : S.Cob ⥤q ModuleCat.{v} (AdjoinRoot (X ^ (1 + 1) : k[X]))) : Prop :=
  (∃ x, ComplementaryLemmas.IsHalfProjective x V) ∧ IsSolvable 1 1 V ∧
    ∀ M : ClosedOrientedManifold.{u} 3, ConnectedSpace M →
      Subsingleton ((𝓗₁).obj (TopCat.of M)) →
        closedValue V M = 1 + AdjoinRoot.root _ * AdjoinRoot.of _ (⅟6 * (casson M : k))

/-- The direct sum `⊕ᵢ Vᵢ` of finitely many theories.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §8.5, unnumbered.
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
def directSum {m : ℕ} (V : Fin m → S.Cob ⥤q ModuleCat.{v} R) :
    S.Cob ⥤q ModuleCat.{v} R where
  obj Y := ModuleCat.of R (∀ i, (V i).obj Y)
  map w := ModuleCat.ofHom (LinearMap.pi fun i => ((V i).map w).hom ∘ₗ LinearMap.proj i)

/-- The tensor product `V ⊗ V'` of theories.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §8.5, unnumbered.
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
def tensorTheory (V V' : S.Cob ⥤q ModuleCat.{v} R) : S.Cob ⥤q ModuleCat.{v} R where
  obj Y := ModuleCat.of R (V.obj Y ⊗[R] V'.obj Y)
  map w := ModuleCat.ofHom (TensorProduct.map (V.map w).hom (V'.map w).hom)

/-- `V ≅ V'`: isomorphisms `V(Σ) ≅ V'(Σ)` natural in cobordisms.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §8.5, unnumbered.
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
def Isomorphic (V V' : S.Cob ⥤q ModuleCat.{v} R) : Prop :=
  ∃ e : ∀ Y, V.obj Y ≅ V'.obj Y,
    ∀ {Y Y' : S.Cob} (w : Y ⟶ Y'), V.map w ≫ (e Y').hom = (e Y).hom ≫ V'.map w

/-- `V` is irreducible: nonzero, and in any splitting `V ≅ V₁ ⊕ V₂` one summand is zero.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §8.5, unnumbered.
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
def IsIrreducible (V : S.Cob ⥤q ModuleCat.{v} R) : Prop :=
  (∃ Y, Nontrivial (V.obj Y)) ∧ ∀ V₁ V₂, Isomorphic V (directSum ![V₁, V₂]) →
    (∀ Y, Subsingleton (V₁.obj Y)) ∨ ∀ Y, Subsingleton (V₂.obj Y)

/-- The theories isomorphic to a finite direct sum `⊕ᵢ G(jᵢ)` of members of the family `G`
(repetitions allowed; the empty sum, the zero theory, included).
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §8.5, unnumbered.
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
def sumFamily {ι : Type*} (G : ι → S.Cob ⥤q ModuleCat.{v} R) :
    Set (S.Cob ⥤q ModuleCat.{v} R) :=
  {V | ∃ (m : ℕ) (j : Fin m → ι), Isomorphic V (directSum fun i => G (j i))}

/-- The least family containing `Q₀`, closed under `⊕` of two members, under `⊗`, under
irreducible summands and under isomorphism. The `⊕` clause is implicit, not printed in the
definition of `Q*`: it is read from ⸢taking also⸣ (on top of `Q₀`, itself built by `⊕`) and from
Problem 8.13(1), which asks for the ring structure of `Q*` with respect to `⊕` and `⊗`.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §8.5, unnumbered, and
Problem 8.13(1).
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
def starClosure (Q₀ : Set (S.Cob ⥤q ModuleCat.{v} R)) : Set (S.Cob ⥤q ModuleCat.{v} R) :=
  {V | ∀ Q : Set (S.Cob ⥤q ModuleCat.{v} R), Q₀ ⊆ Q →
    (∀ V₁ ∈ Q, ∀ V₂ ∈ Q, directSum ![V₁, V₂] ∈ Q) →
    (∀ V₁ ∈ Q, ∀ V₂ ∈ Q, tensorTheory V₁ V₂ ∈ Q) →
    (∀ V' ∈ Q, ∀ V₁ V₂, Isomorphic V' (directSum ![V₁, V₂]) → IsIrreducible V₁ → V₁ ∈ Q) →
    (∀ V₁ ∈ Q, ∀ V₂, Isomorphic V₂ V₁ → V₂ ∈ Q) →
      V ∈ Q}

end TQFT

open TQFT

variable {C : OrientedBordismCategory.{u} 2} (S : DisjointUnionBraiding C)

/-- A Frohman–Nicas TQFT over `ℤ`: a half-projective theory with parameter `0` and with
`V(Σ) ≅ Λ^* H₁(Σ; ℤ)` and `V(C_f) = Λ^*(f_*)`, split as `⊕_j V^(j)` naturally in cobordisms into the
Lefschetz components (`V^(j)(Σ_g) ≅ Λ^{g+j} H₁`, the `sl₂` weight-`j` space), each `V^(j)` strictly
homological. The value of a composite is thus the composite of the values up to sign, or `0`
(`ComplementaryLemmas.IsHalfProjective`; the units of `ℤ` are `±1`). Without the sign there would be no
such theory: `-1` acts on the torus and extends to the solid torus, whose value lies in `Λ^1 H₁`.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §8.5, unnumbered.
Catalogue: qt-con-frohman-nicas-tqft. -/
structure FrohmanNicasTQFT where
  /-- The theory `V_FN`. -/ toTQFT : S.Cob ⥤q ModuleCat.{u} ℤ
  isHalfProjective : ComplementaryLemmas.IsHalfProjective 0 toTQFT
  /-- The Lefschetz component `V^(j)`. -/ component : ℤ → S.Cob ⥤q ModuleCat.{u} ℤ
  /-- `V_FN(Σ) ≅ ⊕_j V^(j)(Σ)`. -/
  decomp : ∀ Y, toTQFT.obj Y ≅ ModuleCat.of ℤ (Π₀ j, (component j).obj Y)
  decomp_map : ∀ {Y Y' : S.Cob} (w : Y ⟶ Y'), toTQFT.map w ≫ (decomp Y').hom =
    (decomp Y).hom ≫
      ModuleCat.ofHom (DFinsupp.mapRange.linearMap fun j => ((component j).map w).hom)
  /-- `V_FN(Σ) ≅ Λ^* H₁(Σ; ℤ)`. -/
  exteriorIso : ∀ Y : ClosedOrientedManifold.{u} 2,
    toTQFT.obj Y ≅ ModuleCat.of ℤ (ExteriorAlgebra ℤ ((𝓗₁).obj (TopCat.of Y)))
  map_mappingCylinder : ∀ (Y : ClosedOrientedManifold.{u} 2)
    (f : Diffeomorph (𝓡 2) (𝓡 2) Y Y ∞) (W : Cobordism Y Y),
    Y.orientation.IsPreservedBy Y.orientation f → W.IsMappingCylinderFun f →
      toTQFT.map (X := Y) (Y := Y) W.toClass = (exteriorIso Y).hom ≫ ModuleCat.ofHom
        (ExteriorAlgebra.map
          ((𝓗₁).map (TopCat.ofHom ⟨f, f.continuous⟩)).hom.toIntLinearMap).toLinearMap ≫
          (exteriorIso Y).inv
  /-- The Lefschetz grading: if `rank H₁(Σ; ℤ) = 2g`, then
  `x ↦ exteriorIso (decomp⁻¹ (single j x))` maps `V^(j)(Σ)` isomorphically onto
  `⋀^(g+j) H₁(Σ; ℤ)` (onto `0` if `g + j < 0`). -/
  component_grading : ∀ (Y : ClosedOrientedManifold.{u} 2) (g : ℕ) (j : ℤ),
    Module.finrank ℤ ((𝓗₁).obj (TopCat.of Y)) = 2 * g →
      Injective (fun x : (component j).obj Y =>
        (exteriorIso Y).hom ((decomp Y).inv (DFinsupp.single j x))) ∧
      range (fun x : (component j).obj Y =>
        (exteriorIso Y).hom ((decomp Y).inv (DFinsupp.single j x))) =
          ((if 0 ≤ (g : ℤ) + j then ⋀[ℤ]^((g : ℤ) + j).toNat ((𝓗₁).obj (TopCat.of Y)) else ⊥ :
            Submodule ℤ (ExteriorAlgebra ℤ ((𝓗₁).obj (TopCat.of Y)))) : Set _)
  isStrictlyHomological : ∀ j, IsStrictlyHomological (component j)

namespace FrohmanNicasTQFT

variable {S}

/-- `Q₀`: the theories isomorphic to a direct sum `⊕ᵢ V^(jᵢ)` of Lefschetz components
(`sumFamily` of the components).
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §8.5, unnumbered.
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
def familyQ₀ (F : FrohmanNicasTQFT S) : Set (S.Cob ⥤q ModuleCat.{u} ℤ) :=
  sumFamily F.component

/-- `Q*`: the least family containing `Q₀`, closed under `⊕`, under `⊗`, under irreducible
summands and under isomorphism (`starClosure` of `Q₀`; a family of theories up to isomorphism,
like `Q₀`). It depends on `F`; it equals Ohtsuki's `Q*` only for `F = V_FN`.
Closure under `⊕` is implicit, not printed: it is read from ⸢taking also⸣ (on top of
the `⊕`-built `Q₀`) and from Problem 8.13(1), the ring structure of `Q*` with respect to `⊕` and
`⊗`.
See more: Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §8.5, unnumbered, and
Problem 8.13(1).
Catalogue: qt-con-the-families-q-0-and-q-of-homological-tqfts. -/
def familyQStar (F : FrohmanNicasTQFT S) : Set (S.Cob ⥤q ModuleCat.{u} ℤ) :=
  starClosure F.familyQ₀

end FrohmanNicasTQFT
