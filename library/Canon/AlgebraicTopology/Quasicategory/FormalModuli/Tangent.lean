import Canon.AlgebraicTopology.Quasicategory.FormalModuli.DeformationContext
import Canon.AlgebraicTopology.Quasicategory.FormalModuli.Basic
import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.CommutativeModules
import Canon.InfinityCat.EdgeSubcomplex
import Canon.InfinityFoundations.Yoneda
import Canon.Lemmas.InfinityCat.Stable.Additive.Preadditive
import Canon.Lemmas.InfinityCat.Stable.ShiftOfSuspension
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

universe v u

open CategoryTheory MonoidalClosed Limits Simplicial

namespace SSet

/-- The diagonal strip `P = {(i, j) ∈ ℕ × ℕ : |i - j| ≤ 1}` of the grid, ordered as a
subset of `ℕ × ℕ`.
See more: Lurie, DAG X: Formal moduli problems, Definition 1.2.5.
Catalogue: ht-def-tangent-complex-of-a-formal-moduli-problem. -/
abbrev DiagonalStrip : Type (u + 1) :=
  {p : ULift.{u + 1} (ℕ × ℕ) // p.down.1 ≤ p.down.2 + 1 ∧ p.down.2 ≤ p.down.1 + 1}

/-- The `n`-th square `(n, n) ⟶ (n + 1, n), (n, n + 1) ⟶ (n + 1, n + 1)` of the strip.
See more: Lurie, DAG X: Formal moduli problems, Definition 1.2.5.
Catalogue: ht-def-tangent-complex-of-a-formal-moduli-problem. -/
def stripSquare (n : ℕ) : ULift.{u + 1} (Finset (Fin 2)) →o DiagonalStrip.{u} where
  toFun U := ⟨⟨(n + if 0 ∈ U.down then 1 else 0, n + if 1 ∈ U.down then 1 else 0)⟩, by
    dsimp only
    constructor <;> split_ifs <;> omega⟩
  monotone' U V h := by
    have h' : U.down ⊆ V.down := h
    change (_ : ℕ × ℕ) ≤ _
    refine Prod.mk_le_mk.2 ⟨?_, ?_⟩ <;> split_ifs with h₁ h₂ h₂ <;> (try omega) <;>
      exact absurd (h' h₁) h₂

/-- The inclusion of the strip into the grid `ℤ × ℤ`.
See more: Lurie, DAG X: Formal moduli problems, Definition 1.2.5.
Catalogue: ht-def-tangent-complex-of-a-formal-moduli-problem. -/
def stripIncl : DiagonalStrip.{u} →o ULift.{u + 1} (ℤ × ℤ) where
  toFun p := ⟨((p.1.down.1 : ℤ), (p.1.down.2 : ℤ))⟩
  monotone' p q h := ULift.up_le.2 (Prod.mk_le_mk.2
    ⟨Int.ofNat_le.2 (show p.1.down ≤ q.1.down from h).1,
      Int.ofNat_le.2 (show p.1.down ≤ q.1.down from h).2⟩)

namespace DeformationContext

variable (D : DeformationContext.{u})

/-- The *tangent space* `Y(Ω^∞ E_α)` of a formal moduli problem `Y : Υ^sm → C` (the source:
`C = S`) at `α ∈ T`: the value of `Y` at `Ω^∞ E_α = E_α(0, 0)`, small by `h`.
See more: Lurie, DAG X: Formal moduli problems, Definition 1.2.1.
Catalogue: ht-def-tangent-space-of-a-formal-moduli-problem. -/
noncomputable def tangentSpace {D : DeformationContext.{u}} {C : SSet.{u + 1}}
    (Y : D.FormalModuliProblem C) (α : D.T)
    (h : D.IsSmall ((stabilizationOmegaInfty D.cat).app _ (D.E α))) : C _⦋0⦌ :=
  Y.toFun.app _ ⟨_, fun f => by
    rw [Subsingleton.elim f (𝟙 _)]
    simpa only [op_id, CategoryTheory.Functor.map_id, id_apply] using h⟩

/-- The spectrum object `E_α` read as a reduced excisive functor `S^fin_* → Υ^sm`, `K ↦ E_α(K)`:
a vertex of `Exc_*(S^fin_*, Υ)` valued in small objects, with `E_α(S^n) ≃ Ω^{∞-n}E_α`.
See more: Lurie, DAG X: Formal moduli problems, Definition 1.2.5.
Catalogue: ht-def-tangent-complex-of-a-formal-moduli-problem. -/
structure ExcisiveSpectrum (α : D.T) where
  /-- The functor `K ↦ E_α(K)`. -/
  toFun : (pointedFiniteSpaces.{u} : SSet.{u + 1}) ⟶ (D.smallObjects : SSet.{u + 1})
  /-- It is reduced and excisive. -/
  mem : diagramVertex (toFun ≫ D.smallObjects.ι) ∈ (excSpectrumObjects D.cat).obj (Opposite.op ⦋0⦌)
  /-- `E_α(S^n) ≃ Ω^{∞-n} E_α = E_α(n, n)`. -/
  sphere (n : ℕ) (K : (pointedFiniteSpaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (hK : K.1 ∈ (pointedSpaces.{u}).obj (Opposite.op ⦋0⦌)) : IsPointedSphere n ⟨K.1, hK⟩ →
      VertexIso D.cat (toFun.app _ K).1 ((stabilizationEval D.cat n).app _ (D.E α))
  /-- On the `n`-th suspension square `S^n → ∗, ∗ → S^{n+1}` (cocartesian, corner `∅` a pointed
  `n`-sphere, corners `{0}`, `{1}` initial), `E` is the `n`-th loop square of `E_α` in `Fun(□², Υ)`:
  the structure equivalence `E(S^n) ≃ ΩE(S^{n+1})` is that of `E_α`. -/
  loopSquare (n : ℕ) (q : cube.{u + 1} 2 ⟶ (pointedFiniteSpaces.{u} : SSet.{u + 1}))
    (hq : IsStronglyCocartesianCube q)
    (hinit : ∀ i : Fin 2,
      IsHomInitial _ (q.app (Opposite.op ⦋0⦌) (nerveEquiv.symm ⟨{i}⟩)))
    (hK : (q.app (Opposite.op ⦋0⦌) (nerveEquiv.symm ⟨∅⟩)).1 ∈
      (pointedSpaces.{u}).obj (Opposite.op ⦋0⦌)) :
    IsPointedSphere n ⟨_, hK⟩ →
      VertexIso ((ihom (cube.{u + 1} 2)).obj D.cat) (diagramVertex (q ≫ toFun ≫ D.smallObjects.ι))
        (diagramVertex (nerveMap (diagSquare.{u + 1} n).monotone.functor ≫ homOfVertex (D.E α).1))
  /-- Coherence along the diagonal strip `P = {(i, j) ∈ ℕ × ℕ : |i - j| ≤ 1}`: on every diagram
  `s : N(P) → S^fin_*` of suspension squares (`s(n, n)` a pointed `n`-sphere, `s(i, j)` initial for
  `i ≠ j`, each square `S^n → ∗, ∗ → S^{n+1}` strongly cocartesian), `E ∘ s` is equivalent to `E_α`
  restricted to `P` by ONE equivalence in `Fun(N(P), Υ)`, so the structure equivalences
  `E(S^n) ≃ ΩE(S^{n+1})` are those of `E_α` compatibly along the whole strip. -/
  strip (s : nerve DiagonalStrip.{u} ⟶ (pointedFiniteSpaces.{u} : SSet.{u + 1}))
    (hsq : ∀ n, IsStronglyCocartesianCube (nerveMap (stripSquare n).monotone.functor ≫ s))
    (hinit : ∀ p : DiagonalStrip.{u}, p.1.down.1 ≠ p.1.down.2 →
      IsHomInitial _ (s.app (Opposite.op ⦋0⦌) (nerveEquiv.symm p)))
    (hK : ∀ n, (s.app (Opposite.op ⦋0⦌) (nerveEquiv.symm (stripSquare n ⟨∅⟩))).1 ∈
      (pointedSpaces.{u}).obj (Opposite.op ⦋0⦌)) :
    (∀ n, IsPointedSphere n ⟨_, hK n⟩) →
      VertexIso ((ihom (nerve DiagonalStrip.{u})).obj D.cat)
        (diagramVertex (s ≫ toFun ≫ D.smallObjects.ι))
        (diagramVertex (nerveMap stripIncl.monotone.functor ≫ homOfVertex (D.E α).1))

/-- The *tangent complex* `Y(E_α)` of `Y : Υ^sm → C` at `α`: the composite
`S^fin_* → Υ^sm → C`, `K ↦ Y(E_α(K))`, in `Sp(C) = Exc_*(S^fin_*, C)` by Proposition 1.2.4.
See more: Lurie, DAG X: Formal moduli problems, Definition 1.2.5.
Catalogue: ht-def-tangent-complex-of-a-formal-moduli-problem. -/
noncomputable def tangentComplex {D : DeformationContext.{u}} {C : SSet.{u + 1}}
    (Y : D.FormalModuliProblem C) {α : D.T} (E : D.ExcisiveSpectrum α) :
    ((ihom (pointedFiniteSpaces.{u} : SSet.{u + 1})).obj C) _⦋0⦌ :=
  diagramVertex (E.toFun ≫ Y.toFun)

end DeformationContext

end SSet

/-- A module `M` over a commutative ring `R` is *projective of rank `n`*: finitely generated
projective with `M_p` of rank `n` over `R_p` at every prime `p`.
See more: Lurie, DAG X: Formal moduli problems, Example 1.5.1, unnumbered.
Catalogue: ht-def-projective-module-of-constant-rank-n. -/
def Module.IsProjectiveOfRank (n : ℕ) (R : Type u) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : Prop :=
  Module.Projective R M ∧ Module.Finite R M ∧ ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = n

namespace ComplementaryLemmas

section Additive

variable {T : Type u} [Category.{v} T] [Preadditive T] {e : T} {R : Type v} [CommRing R]

/-- A commutative ring of endomorphisms of `e` acts on the morphisms out of `e`, by
composition.
See more: Lurie, DAG X: Formal moduli problems, Example 1.5.1, unnumbered.
Catalogue: ht-def-projective-module-of-constant-rank-n. -/
abbrev moduleFrom (r : R ≃+* End e) (X : T) : Module R (e ⟶ X) :=
  Module.compHom _ ((RingEquiv.op r).toRingHom.comp (RingEquiv.toOpposite R).toRingHom)

/-- A commutative ring of endomorphisms of `e` acts on the morphisms into `e`, by
composition.
See more: Lurie, DAG X: Formal moduli problems, Example 1.5.1, unnumbered.
Catalogue: ht-def-projective-module-of-constant-rank-n. -/
abbrev moduleInto (r : R ≃+* End e) (Y : T) : Module R (Y ⟶ e) :=
  Module.compHom _ r.toRingHom

/-- Composition of morphisms through `e`, as a map `Hom(Y, e) ⊗_R Hom(e, X) → Hom(Y, X)`.
See more: Lurie, DAG X: Formal moduli problems, Example 1.5.1, unnumbered.
Catalogue: ht-def-projective-module-of-constant-rank-n. -/
noncomputable def composeThrough (r : R ≃+* End e) (Y X : T) :
    letI := moduleInto r Y
    letI := moduleFrom r X
    TensorProduct R (Y ⟶ e) (e ⟶ X) →+ (Y ⟶ X) :=
  letI := moduleInto r Y
  letI := moduleFrom r X
  TensorProduct.liftAddHom Preadditive.compHom fun a f m => Category.assoc f (r a) m

/-- In the homotopy category `T` of the modules over an E∞-ring `e`, with suspension as its shift,
the homotopy groups of a module are `π_i X = Hom(e⟦i⟧, X)`.  The module `X` is *projective of rank
`n`* when `π₀X` is a projective module of rank `n` over the ring `R = π₀e` of endomorphisms of `e`,
and `X` is flat: the action `π_i e ⊗_R π₀X → π_i X` is bijective for every integer `i` (and `π₀X` is
flat over `R`, being projective).
See more: Lurie, DAG X: Formal moduli problems, Example 1.5.1, unnumbered.
Catalogue: ht-def-projective-module-of-constant-rank-n. -/
def IsProjectiveOfRankOver [HasShift T ℤ] (e : T) (n : ℕ) (X : T) : Prop :=
  ∃ (R : Type v) (_ : CommRing R) (r : R ≃+* End e),
    (letI := moduleFrom r X; Module.IsProjectiveOfRank n R (e ⟶ X)) ∧
      ∀ i : ℤ, Function.Bijective (composeThrough r (e⟦i⟧) X)

end Additive

section Modules

open SSet InfinityCat

variable {V : SSet.{u}} (q : V ⟶ NFin.{u})

/-- A module `M` over a commutative algebra `A` of a stable symmetric monoidal ∞-category `q`, the
source's being that of spectra, is *projective of rank `n`* when it is so in the homotopy category
of the stable ∞-category `Mod_A`.
See more: Lurie, DAG X: Formal moduli problems, Example 1.5.1, unnumbered.
Catalogue: ht-def-projective-module-of-constant-rank-n. -/
def IsProjectiveModuleOfRank (A : (commutativeAlgebras q) _⦋0⦌) (n : ℕ)
    (M : (underlying (commutativeModulesOver.proj q A) : SSet.{u}) _⦋0⦌) : Prop :=
  ∃ h : IsStableCategory (underlying (commutativeModulesOver.proj q A) : SSet.{u}),
    letI := hoPreadditive h
    letI := suspensionHasShift h
    IsProjectiveOfRankOver (hoObj (regularModule q A)) n (hoObj M)

/-- The connective E∞-rings: the full subcategory of the commutative algebras `A` of `q` with
`π_i A = 0` for every `i < 0`.
See more: Lurie, DAG X: Formal moduli problems, Example 1.5.1, unnumbered.
Catalogue: ht-con-classifying-space-of-gl-n-moduli-functor-of-rank-n-vector-bu. -/
noncomputable def connectiveEInfinityRings : (commutativeAlgebras q).Subcomplex :=
  InfinityCat.fullSubcomplex _ {A |
    ∃ h : IsStableCategory (underlying (commutativeModulesOver.proj q A) : SSet.{u}),
      letI := suspensionHasShift h
      letI := hoPreadditive h
      ∀ i : ℤ, i < 0 → ∀ x : (hoObj (regularModule q A))⟦i⟧ ⟶ hoObj (regularModule q A), x = 0}

/-- The ∞-category of pairs `(A, M)` of a commutative algebra and a module over it.
See more: Lurie, DAG X: Formal moduli problems, Example 1.5.1, unnumbered.
Catalogue: ht-con-classifying-space-of-gl-n-moduli-functor-of-rank-n-vector-bu. -/
noncomputable abbrev algebrasWithModule : SSet.{u} :=
  (fibre (commutativeModules.toFinPointed q) (NFin.pt 1) : SSet.{u})

/-- The projection `(A, M) ↦ A`.
See more: Lurie, DAG X: Formal moduli problems, Example 1.5.1, unnumbered.
Catalogue: ht-con-classifying-space-of-gl-n-moduli-functor-of-rank-n-vector-bu. -/
noncomputable abbrev algebrasWithModule.toAlgebras : algebrasWithModule q ⟶ commutativeAlgebras q :=
  Subcomplex.ι _ ≫ commutativeModules.toAlgebras q

/-- The pairs `(A, M)` with `M` projective of rank `n` over `A`, and the morphisms
`(A, M) → (B, N)` that exhibit `N` as the base change `B ⊗_A M`, those coCartesian over `A → B`.
See more: Lurie, DAG X: Formal moduli problems, Example 1.5.1, unnumbered.
Catalogue: ht-con-classifying-space-of-gl-n-moduli-functor-of-rank-n-vector-bu. -/
noncomputable def projectiveBaseChanges (n : ℕ) : (algebrasWithModule q).Subcomplex :=
  edgeSubcomplex _ {f | IsCoCartesianEdge (algebrasWithModule.toAlgebras q) f ∧ ∀ i : Fin 2,
    ∃ A M, IsProjectiveModuleOfRank q A n M ∧ M.1.1 = ((algebrasWithModule q).δ i f).1}

end Modules

end ComplementaryLemmas

namespace AlgebraicGeometry

open SSet ComplementaryLemmas

/-- `BGL_n`: the functor `X : CAlg^cn → S` on the connective E∞-rings that takes `A` to the space of
projective modules of rank `n` over `A` and their equivalences, and `A → B` to base change
`M ↦ B ⊗_A M`.  It is the functor that classifies the left fibration of the pairs `(A, M)`.  Here
`q` is the symmetric monoidal ∞-category of spectra, or another stable one, such as that of the
modules over a field `k`, whose commutative algebras are the E∞-algebras over `k`.
See more: Lurie, DAG X: Formal moduli problems, Example 1.5.1, unnumbered.
Catalogue: ht-con-classifying-space-of-gl-n-moduli-functor-of-rank-n-vector-bu. -/
structure ClassifyingStackGL {V : SSet.{u + 1}} (q : V ⟶ InfinityCat.NFin.{u + 1}) (n : ℕ) where
  /-- The functor `X = BGL_n : CAlg^cn → S`. -/
  toFun : (connectiveEInfinityRings q : SSet.{u + 1}) ⟶ infinityCategoryOfSpaces.{u}
  /-- It classifies the projective modules of rank `n`. -/
  isClassified : InfinityFoundations.IsClassifiedBySpaces (pullback.fst
    (connectiveEInfinityRings q).ι
    ((projectiveBaseChanges q n).ι ≫ algebrasWithModule.toAlgebras q)) toFun

variable {k : Type u} [Field k]

/-- The *formal completion* `X^∧ : CAlg_k^sm → S` of `X = BGL_n` at a point `η : ∗ → X(c)`, `c ≃ k`:
`X^∧(R) = X(R) ×_{X(k)} {η}`.  Here `q` is the symmetric monoidal ∞-category of modules over `k`: by
`_hU` its commutative algebras are those of `K`, the E∞-algebras over `k`, and `U` regards the small
ones as connective algebras.
See more: Lurie, DAG X: Formal moduli problems, Example 1.5.1, unnumbered.
Catalogue: ht-con-formal-completion-of-a-scheme-stack-at-a-point. -/
abbrev ClassifyingStackGL.FormalCompletion {V : SSet.{u + 1}} {q : V ⟶ InfinityCat.NFin.{u + 1}}
    {n : ℕ} (X : ClassifyingStackGL q n) {K : EInfinityAlgebraContext k}
    (U : (K.smallAlgebras : SSet.{u + 1}) ⟶ connectiveEInfinityRings q)
    (_hU : ∃ E : K.calg ⟶ InfinityCat.commutativeAlgebras q, InfinityCat.IsEquivalence E ∧
      U ≫ (connectiveEInfinityRings q).ι = K.smallAlgebras.ι ≫ E)
    (c : (K.smallAlgebras : SSet.{u + 1}) _⦋0⦌) {pt : infinityCategoryOfSpaces.{u} _⦋0⦌}
    (η : Edge pt ((U ≫ X.toFun).app _ c)) : Type (u + 1) :=
  K.FormalCompletion (U ≫ X.toFun) c η

namespace EInfinityAlgebraContext

variable (K : EInfinityAlgebraContext k)

/-- The vertex `[m]` of `N(Δ^op)`.
See more: Lurie, DAG X: Formal moduli problems, Remark 1.5.2.
Catalogue: ht-con-formal-completion-of-an-algebraic-artin-stack-at-a-point-via. -/
noncomputable abbrev deltaOpVertex (m : ℕ) : (nerve (AsSmall.{u + 1} SimplexCategoryᵒᵖ)) _⦋0⦌ :=
  nerveEquiv.symm (AsSmall.up.obj (Opposite.op ⦋m⦌))

/-- The formal completion of an Artin stack at a point through an atlas `⋯ ⇉ U₁ ⇉ U₀`: the
functors of points `U_m : CAlg_k^sm → C` as a groupoid object (`U_m ≃ U₁ ×_{U₀} ⋯ ×_{U₀} U₁`, and
the level-2 squares for the partitions of `[2]` meeting in `0` and in `2`), points
`η_m : ∗ → U_m(k)` induced from `η₀` by the degeneracy `U₀ → U_m`, the formal completions `U_m^∧`
at `η_m` forming a simplicial object `U_•^∧` of `Fun(CAlg_k^sm, C)` over `U_•` by `ε_•`, and a
colimit cocone `|U_•^∧|` (source: `k = ℂ`, `C = S`).
See more: Lurie, DAG X: Formal moduli problems, Remark 1.5.2.
Catalogue: ht-con-formal-completion-of-an-algebraic-artin-stack-at-a-point-via. -/
structure AtlasFormalCompletion (C : SSet.{u + 1} := infinityCategoryOfSpaces.{u}) where
  /-- The atlas `U_•`, levelwise functors of points. -/
  atlas : nerve (AsSmall.{u + 1} SimplexCategoryᵒᵖ) ⟶ (ihom (K.smallAlgebras : SSet.{u + 1})).obj C
  /-- The level-2 Segal condition: for every `R`, the square of `U_•(R)` with corner `U₂(R)`, legs
  the faces `{0, 1}`, `{1, 2}` to `U₁(R)` and the vertices `1`, `0` to `U₀(R)`, is a pullback:
  `U₂(R) ≃ U₁(R) ×_{U₀(R)} U₁(R)`. -/
  segal (R : (K.smallAlgebras : SSet.{u + 1}) _⦋0⦌) :
    ∃ (τ₁ : Edge.CompStruct (nerve.edgeMk (AsSmall.up.map (SimplexCategory.δ (2 : Fin 3)).op))
        (nerve.edgeMk (AsSmall.up.map (SimplexCategory.δ (0 : Fin 2)).op))
        (nerve.edgeMk (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)))
      (τ₂ : Edge.CompStruct (nerve.edgeMk (AsSmall.up.map (SimplexCategory.δ (0 : Fin 3)).op))
        (nerve.edgeMk (AsSmall.up.map (SimplexCategory.δ (1 : Fin 2)).op))
        (nerve.edgeMk (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op))),
      IsPullbackSquare (τ₁.map (atlas ≫ evalAt C R)) (τ₂.map (atlas ≫ evalAt C R))
  /-- The level-2 square for the faces `{0, 1}`, `{0, 2}` meeting in the vertex `0` (HTT 6.1.2.6;
  with `segal_two` it makes `U₁ ⇉ U₀` invertible): `U₂(R) ≃ U₁(R) ×_{U₀(R)} U₁(R)`. -/
  segal_zero (R : (K.smallAlgebras : SSet.{u + 1}) _⦋0⦌) :
    ∃ (τ₁ : Edge.CompStruct (nerve.edgeMk (AsSmall.up.map (SimplexCategory.δ (2 : Fin 3)).op))
        (nerve.edgeMk (AsSmall.up.map (SimplexCategory.δ (1 : Fin 2)).op))
        (nerve.edgeMk (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)))
      (τ₂ : Edge.CompStruct (nerve.edgeMk (AsSmall.up.map (SimplexCategory.δ (1 : Fin 3)).op))
        (nerve.edgeMk (AsSmall.up.map (SimplexCategory.δ (1 : Fin 2)).op))
        (nerve.edgeMk (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op))),
      IsPullbackSquare (τ₁.map (atlas ≫ evalAt C R)) (τ₂.map (atlas ≫ evalAt C R))
  /-- The level-2 square for the faces `{0, 2}`, `{1, 2}` meeting in the vertex `2` (HTT 6.1.2.6):
  `U₂(R) ≃ U₁(R) ×_{U₀(R)} U₁(R)`. -/
  segal_two (R : (K.smallAlgebras : SSet.{u + 1}) _⦋0⦌) :
    ∃ (τ₁ : Edge.CompStruct (nerve.edgeMk (AsSmall.up.map (SimplexCategory.δ (1 : Fin 3)).op))
        (nerve.edgeMk (AsSmall.up.map (SimplexCategory.δ (0 : Fin 2)).op))
        (nerve.edgeMk (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)))
      (τ₂ : Edge.CompStruct (nerve.edgeMk (AsSmall.up.map (SimplexCategory.δ (0 : Fin 3)).op))
        (nerve.edgeMk (AsSmall.up.map (SimplexCategory.δ (0 : Fin 2)).op))
        (nerve.edgeMk (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))),
      IsPullbackSquare (τ₁.map (atlas ≫ evalAt C R)) (τ₂.map (atlas ≫ evalAt C R))
  /-- The Segal condition at every level `m + 1 ≥ 3` (HTT 6.1.2.6): for every `R`, the square with
  corner `U_{m+1}(R)`, legs the face `{0, …, m}` to `U_m(R)` and the edge `{m, m + 1}` to `U₁(R)`,
  and the vertices `m`, `0` to `U₀(R)`, is a pullback: `U_{m+1}(R) ≃ U_m(R) ×_{U₀(R)} U₁(R)`, so
  with `segal`, `U_m ≃ U₁ ×_{U₀} ⋯ ×_{U₀} U₁` for every `m ≥ 2`. -/
  segal_succ (m : ℕ) (hm : 2 ≤ m) (R : (K.smallAlgebras : SSet.{u + 1}) _⦋0⦌) :
    ∃ (τ₁ : Edge.CompStruct
        (nerve.edgeMk (AsSmall.up.map (SimplexCategory.δ (Fin.last (m + 1))).op))
        (nerve.edgeMk (AsSmall.up.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ (Fin.last m)).op))
        (nerve.edgeMk (AsSmall.up.map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last m).castSucc).op)))
      (τ₂ : Edge.CompStruct
        (nerve.edgeMk (AsSmall.up.map (SimplexCategory.mkOfSucc (Fin.last m)).op))
        (nerve.edgeMk (AsSmall.up.map (SimplexCategory.δ (1 : Fin 2)).op))
        (nerve.edgeMk (AsSmall.up.map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last m).castSucc).op))),
      IsPullbackSquare (τ₁.map (atlas ≫ evalAt C R)) (τ₂.map (atlas ≫ evalAt C R))
  /-- The unit `c ≃ k`. -/
  c : (K.smallAlgebras : SSet.{u + 1}) _⦋0⦌
  pt : C _⦋0⦌
  /-- The points `η_m : ∗ → U_m(k)`. -/
  point (m : ℕ) : Edge pt ((homOfVertex (atlas.app _ (deltaOpVertex m))).app _ c)
  /-- `η_m = s(η₀)` for the degeneracy `s : U₀(k) → U_m(k)` (image of `[m] → [0]`). -/
  point_degeneracy (m : ℕ) : ∃ s : Edge ((homOfVertex (atlas.app _ (deltaOpVertex 0))).app _ c)
      ((homOfVertex (atlas.app _ (deltaOpVertex m))).app _ c),
    s.edge = (atlas ≫ evalAt C c).app (Opposite.op ⦋1⦌) (ComposableArrows.mk₁
      (AsSmall.up.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op)) ∧
      Nonempty (Edge.CompStruct (point 0) s (point m))
  /-- The simplicial object `U_•^∧`. -/
  completion : nerve (AsSmall.{u + 1} SimplexCategoryᵒᵖ) ⟶
    (ihom (K.smallAlgebras : SSet.{u + 1})).obj C
  /-- `U_m^∧` is the formal completion of `U_m` at `η_m`. -/
  level (m : ℕ) : K.FormalCompletion (homOfVertex (atlas.app _ (deltaOpVertex m))) c (point m)
  level_toFun (m : ℕ) : (level m).toFun = homOfVertex (completion.app _ (deltaOpVertex m))
  /-- `ε_• : U_•^∧ → U_•`, an edge of `Fun(N(Δ^op), Fun(CAlg_k^sm, C))`. -/
  ε : Edge (diagramVertex completion) (diagramVertex atlas)
  /-- The `[m]`-component of `ε_•` is the completion map `ε : U_m^∧ → U_m`. -/
  ε_app (m : ℕ) : (evalAt _ (deltaOpVertex m)).app _ ε.edge = (level m).ε.edge
  /-- The geometric realization `|U_•^∧|`, a colimit cocone. -/
  realization : (coconeSpace completion) _⦋0⦌
  isColimit : IsColimitCocone realization

/-- `X^∧ = |U_•^∧|`, the apex of the realization, a vertex of `Fun(CAlg_k^sm, C)`.
See more: Lurie, DAG X: Formal moduli problems, Remark 1.5.2.
Catalogue: ht-con-formal-completion-of-an-algebraic-artin-stack-at-a-point-via. -/
noncomputable def AtlasFormalCompletion.toFun {K : EInfinityAlgebraContext k} {C : SSet.{u + 1}}
    (U : K.AtlasFormalCompletion C) : ((ihom (K.smallAlgebras : SSet.{u + 1})).obj C) _⦋0⦌ :=
  coconeApex U.realization

end EInfinityAlgebraContext

end AlgebraicGeometry
