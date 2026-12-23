import Canon.AlgebraicGeometry.FormalModuli.Classical
import Canon.AlgebraicTopology.Quasicategory.FormalModuli.EnAlgebra
import Canon.AlgebraicTopology.Quasicategory.Stable.Spectrum
import Canon.CategoryTheory.InfinityOne.Cat
import Mathlib.Algebra.DualNumber

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial

namespace SSet

/-- A *deformation context* `(Υ, {E_α}_{α ∈ T})`: a presentable ∞-category `Υ` with a set of
objects `E_α` of its stabilization `Stab(Υ)`.
See more: Lurie, DAG X: Formal moduli problems, Definition 1.1.3.
Catalogue: ht-def-deformation-context. -/
structure DeformationContext where
  /-- The presentable ∞-category `Υ`. -/
  cat : SSet.{u + 1}
  isPresentable : IsPresentable.{u} cat
  /-- The index set. -/
  T : Type u
  /-- The spectrum objects `E_α ∈ Stab(Υ)`. -/
  E : T → (stabilization cat : SSet.{u + 1}) _⦋0⦌

namespace DeformationContext

variable (D : DeformationContext.{u})

/-- The point `φ₀ : ∗ → Ω^{∞-(n+1)} E_α` (the image of `Ω^{∞-(n+1)}_* E_α` in `Υ_*`): the edge
`E_α(n, n+1) ⟶ E_α(n+1, n+1)`, out of the final vertex `E_α(n, n+1)`.
See more: Lurie, DAG X: Formal moduli problems, Definition 1.1.5.
Catalogue: ht-def-elementary-morphism-deformation-context. -/
noncomputable def basepoint (α : D.T) (n : ℕ) : D.cat _⦋1⦌ :=
  (homOfVertex (D.E α).1).app _ (ComposableArrows.mk₁ (homOfLE (ULift.up_le.2
    (Prod.mk_le_mk.2 ⟨(Int.le_add_one le_rfl : (n : ℤ) ≤ n + 1), le_refl ((n : ℤ) + 1)⟩))))

/-- A morphism `φ : A' → A` of `Υ` is *elementary* if for some `α ∈ T` and `n > 0` it is the
pullback of `φ₀ : ∗ → Ω^{∞-n} E_α` along some `A → Ω^{∞-n} E_α`: `A' ≃ A ×_{Ω^{∞-n} E_α} ∗`.
See more: Lurie, DAG X: Formal moduli problems, Definition 1.1.5.
Catalogue: ht-def-elementary-morphism-deformation-context. -/
def IsElementary {A' A : D.cat _⦋0⦌} (φ : Edge A' A) : Prop :=
  ∃ (α : D.T) (n : ℕ) (f'' : Edge A' (D.cat.δ 1 (D.basepoint α n)))
    (f : Edge A (D.cat.δ 0 (D.basepoint α n))) (h : Edge A' (D.cat.δ 0 (D.basepoint α n)))
    (τ₁ : Edge.CompStruct f'' (Edge.mk' (D.basepoint α n)) h) (τ₂ : Edge.CompStruct φ f h),
    IsPullbackSquare τ₁ τ₂

/-- A morphism `φ : A' → A` is *small* if it is a finite composite of elementary morphisms
`A' ≃ A₀ → A₁ → ⋯ → Aₘ ≃ A`: an `m`-simplex of `Υ` with elementary spine whose long edge
`A₀ → Aₘ` is equivalent to `φ` in `Fun(Δ¹, Υ)` (for `m = 0`: `φ` is an equivalence).
See more: Lurie, DAG X: Formal moduli problems, Definition 1.1.8.
Catalogue: ht-def-small-artinian-object-of-a-deformation-context. -/
def IsSmallHom {A' A : D.cat _⦋0⦌} (φ : Edge A' A) : Prop :=
  ∃ (m : ℕ) (s : D.cat _⦋m⦌),
    (∀ i : Fin m, D.IsElementary (Edge.mk' (D.cat.map (SimplexCategory.mkOfSucc i).op s))) ∧
      VertexIso _ (diagramVertex (yonedaEquiv.symm
          (D.cat.map (SimplexCategory.mkOfLe 0 (Fin.last m) (Fin.zero_le _)).op s)))
        (diagramVertex (yonedaEquiv.symm φ.edge))

/-- An object `A` of `Υ` is *small* (Artinian) if its map `A → ∗` to a final object is small.
See more: Lurie, DAG X: Formal moduli problems, Definition 1.1.8.
Catalogue: ht-def-small-artinian-object-of-a-deformation-context. -/
def IsSmall (A : D.cat _⦋0⦌) : Prop :=
  ∃ (t : D.cat _⦋0⦌) (e : Edge A t), IsHomTerminal D.cat t ∧ D.IsSmallHom e

/-- `Υ^sm`, the full subcategory of `Υ` spanned by the small objects.
See more: Lurie, DAG X: Formal moduli problems, Definition 1.1.8.
Catalogue: ht-def-small-artinian-object-of-a-deformation-context. -/
def smallObjects : D.cat.Subcomplex :=
  fullSubcomplex D.cat D.IsSmall

/-- A *formal moduli problem* on `(Υ, {E_α})`, with values in `C` (the source: spaces `S`): a
functor `X : Υ^sm → C` with (a) `X(∗)` final, i.e. contractible, and (b) `X` carrying every square
of `Υ^sm` which is a pullback in `Υ`, with small leg `φ : B' → B`, to a pullback square.
See more: Lurie, DAG X: Formal moduli problems, Definition 1.1.14.
Catalogue: ht-def-formal-moduli-problem-2. -/
structure FormalModuliProblem (C : SSet.{u + 1} := infinityCategoryOfSpaces.{u}) where
  /-- The functor `X : Υ^sm → C`. -/
  toFun : (D.smallObjects : SSet.{u + 1}) ⟶ C
  map_final (t : (D.smallObjects : SSet.{u + 1}) _⦋0⦌) :
    IsHomTerminal D.cat t.1 → IsHomTerminal C (toFun.app _ t)
  map_isPullback {x'' x y'' y : (D.smallObjects : SSet.{u + 1}) _⦋0⦌} {f'' : Edge x'' y''}
    {g : Edge y'' y} {g'' : Edge x'' x} {f : Edge x y} {h : Edge x'' y}
    (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h) :
    D.IsSmallHom (g.map D.smallObjects.ι) →
      IsPullbackSquare (τ₁.map D.smallObjects.ι) (τ₂.map D.smallObjects.ι) →
      IsPullbackSquare (τ₁.map toFun) (τ₂.map toFun)

end DeformationContext

end SSet

namespace AlgebraicGeometry

open SSet

variable {k : Type u} [Field k]

variable (k) in
/-- E∞-algebras over a field `k` as formal moduli problems use them: an ∞-category `CAlg_k`
equivalent to that of the commutative algebras in `Mod_k`, the deformation context
`(CAlg_k^aug, {E})` with `CAlg_k^aug ≃ CAlg_k/k` and `E ≃ k`, the forgetful functor, `π₀` and the
discrete algebras.  These laws determine the data up to equivalence; `E ≃ k` is read off the
algebras `Ω^{∞-n} E`: the one for `n = 0` is the discrete algebra `k[ε]/(ε²)`, and `π₀` of the
others is `k`.  Further laws state what follows for small objects (Proposition 1.1.11).
See more: Lurie, DAG X: Formal moduli problems, Remark 1.1.12.
Catalogue: ht-not-calg-k-sm-the-category-of-small-e-algebras-over-k. -/
structure EInfinityAlgebraContext where
  /-- The ∞-category `CAlg_k` of E∞-algebras over `k`. -/
  calg : SSet.{u + 1}
  quasicategory : calg.Quasicategory
  /-- An algebra as a commutative algebra in the symmetric monoidal ∞-category of modules. -/
  toCommutative : calg ⟶
    InfinityCat.commutativeAlgebras (ComplementaryLemmas.EnAlgebra.modules k).proj
  isEquivalence_toCommutative : InfinityCat.IsEquivalence toCommutative
  /-- The deformation context `(CAlg_k^aug, {E})`. -/
  aug : DeformationContext.{u}
  /-- It has a single spectrum object `E`. -/
  uniqueIndex : Unique aug.T
  /-- The forgetful functor `CAlg_k^aug → CAlg_k`, `(A → k) ↦ A`. -/
  forget : aug.cat ⟶ calg
  /-- `π₀ : CAlg_k → Ring_k`. -/
  pi0 : calg ⟶ nerve (CommAlgCat.{u} k)
  /-- The discrete E∞-algebras `Ring_k → CAlg_k`. -/
  discrete : nerve (CommAlgCat.{u} k) ⟶ calg
  pi0_discrete (R : nerve (CommAlgCat.{u} k) _⦋0⦌) : VertexIso _ (pi0.app _ (discrete.app _ R)) R
  /-- The vector space `π₀ A` is the homology in degree `0` of the complex that underlies `A`, and
  the complex of a discrete algebra has no other homology. -/
  pi0_complex : ∃ T, ComplementaryLemmas.EnAlgebra.IsComplexFunctor k T ∧
    InfinityCat.AreNaturallyEquivalent
      (pi0 ≫ nerveMap (forget₂ (CommAlgCat.{u} k) (AlgCat.{u} k) ⋙
        forget₂ (AlgCat.{u} k) (ModuleCat.{u} k)))
      (toCommutative ≫ InfinityCat.commutativeAlgebraForget _ ≫ T ≫
        InfinityCat.derivedHomologyZero _) ∧
    ∀ R, T.app _ ((InfinityCat.commutativeAlgebraForget _).app _
      (toCommutative.app _ (discrete.app _ R))) ∈
        InfinityCat.derivedGE (ModuleCat.{u} k) 0 ∩ InfinityCat.derivedLE (ModuleCat.{u} k) 0
  forget_final (t : aug.cat _⦋0⦌) : IsHomTerminal aug.cat t →
    VertexIso calg (forget.app _ t) (discrete.app _ (nerveEquiv.symm (CommAlgCat.of k k)))
  /-- `CAlg_k^aug → CAlg_k` is fully faithful on small objects: `Map(B, B') ≃ Map(A, A')`. -/
  forget_homSpace (B B' : aug.cat _⦋0⦌) : aug.IsSmall B → aug.IsSmall B' →
    IsWeakEquivalence (homSpace.map forget B B')
  /-- Discrete local Artinian algebras are small: each is `forget B` for a small `B` (Proposition
  1.1.11). -/
  isSmallAlgebra_discreteArtinian (R : nerve (LocalArtinianAlgCat.{u} k) _⦋0⦌) :
    ∃ B, aug.IsSmall B ∧ VertexIso calg (forget.app _ B) (discrete.app _
      ((nerveMap (ObjectProperty.ι fun R : CommAlgCat.{u} k => Algebra.IsLocalArtinian k R)).app
        _ R))
  /-- The augmentation `CAlg_k^aug → CAlg_k/k`, `(A → k) ↦ (A, A → k)`. -/
  augmentation : aug.cat ⟶
    overCategory (const (discrete.app _ (nerveEquiv.symm (CommAlgCat.of k k))) : Δ[0] ⟶ calg)
  augmentation_π : augmentation ≫ overCategory.π _ = forget
  isEquivalence_augmentation : InfinityCat.IsEquivalence augmentation
  /-- `Ω^∞ E = k ⊕ k` is the discrete algebra `k[ε]/(ε²)`. -/
  forget_E_zero : VertexIso calg (forget.app _
    ((homOfVertex (aug.E uniqueIndex.default).1).app (Opposite.op ⦋0⦌)
      (nerveEquiv.symm ⟨(0, 0)⟩)))
    (discrete.app _ (nerveEquiv.symm (CommAlgCat.of k (DualNumber k))))
  /-- `π₀(Ω^{∞-(n+1)} E) = π₀(k ⊕ k[n+1]) ≅ k`. -/
  pi0_forget_E_succ (n : ℕ) : Nonempty (nerveEquiv (pi0.app _ (forget.app _
    ((homOfVertex (aug.E uniqueIndex.default).1).app (Opposite.op ⦋0⦌)
      (nerveEquiv.symm ⟨((n : ℤ) + 1, (n : ℤ) + 1)⟩)))) ≅ CommAlgCat.of k k)

namespace EInfinityAlgebraContext

variable (K : EInfinityAlgebraContext k)

/-- The unit `k ∈ CAlg_k`, the discrete algebra `k`.
See more: Lurie, DAG X: Formal moduli problems, Remark 1.1.12.
Catalogue: ht-not-calg-k-sm-the-category-of-small-e-algebras-over-k. -/
noncomputable abbrev unit : K.calg _⦋0⦌ := K.discrete.app _ (nerveEquiv.symm (CommAlgCat.of k k))

/-- `A ∈ CAlg_k` is a *small* E∞-algebra: equivalent to the underlying algebra of a small object
of `CAlg_k^aug` (the essential image of `(CAlg_k^aug)^sm → CAlg_k`).
See more: Lurie, DAG X: Formal moduli problems, Remark 1.1.12.
Catalogue: ht-not-calg-k-sm-the-category-of-small-e-algebras-over-k. -/
def IsSmallAlgebra (A : K.calg _⦋0⦌) : Prop :=
  ∃ B, K.aug.IsSmall B ∧ VertexIso K.calg (K.forget.app _ B) A

/-- `CAlg_k^sm`, the subcategory of small algebras over `k`, full in `CAlg_k`.
See more: Lurie, DAG X: Formal moduli problems, Remark 1.1.12.
Catalogue: ht-not-calg-k-sm-the-category-of-small-e-algebras-over-k. -/
def smallAlgebras : K.calg.Subcomplex := fullSubcomplex K.calg K.IsSmallAlgebra

/-- `k ⊕ k[n]`, the trivial square-zero extension of `k` by `k[n]`: the underlying algebra of
`Ω^{∞-n} E = E(n, n) ∈ CAlg_k^aug`.
See more: Lurie, DAG X: Formal moduli problems, p. 4, prose.
Catalogue: ht-con-square-zero-extension-by-a-shifted-module. -/
noncomputable def sqZeroExtShift (n : ℤ) : K.calg _⦋0⦌ :=
  K.forget.app _ ((homOfVertex (K.aug.E K.uniqueIndex.default).1).app _ (nerveEquiv.symm ⟨(n, n)⟩))

/-- The nonclassical `k[δ] = k ⊕ k[1]` (the source: `C[δ]`), not discrete.
See more: Lurie, DAG X: Formal moduli problems, p. 4, prose.
Catalogue: ht-con-square-zero-extension-by-a-shifted-module. -/
noncomputable abbrev deltaAlgebra : K.calg _⦋0⦌ := K.sqZeroExtShift 1

/-- A *formal moduli problem* over `k` with values in `C` (the source: `S`, `k = ℂ`): a functor
`X : CAlg_k^sm → C` with (1) `X(k)` final (contractible) and (2) `X` carrying each pullback square
`R = R₁ ×_{R₀₁} R'` of small algebras with `π₀R' → π₀R₀₁ ← π₀R₁` surjective to a pullback.
See more: Lurie, DAG X: Formal moduli problems, Definition 0.0.8.
Catalogue: ht-def-formal-moduli-problem-3. -/
structure FormalModuliProblemOver (C : SSet.{u + 1} := infinityCategoryOfSpaces.{u}) where
  /-- The functor `X : CAlg_k^sm → C`. -/
  toFun : (K.smallAlgebras : SSet.{u + 1}) ⟶ C
  map_final (A : (K.smallAlgebras : SSet.{u + 1}) _⦋0⦌) :
    VertexIso K.calg A.1 K.unit → IsHomTerminal C (toFun.app _ A)
  map_isPullback {R R' R₁ R₀₁ : (K.smallAlgebras : SSet.{u + 1}) _⦋0⦌} {f'' : Edge R R'}
    {g : Edge R' R₀₁} {g'' : Edge R R₁} {f : Edge R₁ R₀₁} {h : Edge R R₀₁}
    (τ₁ : Edge.CompStruct f'' g h) (τ₂ : Edge.CompStruct g'' f h) :
    Function.Surjective (K.pi0.app _ (g.map K.smallAlgebras.ι).edge).hom.hom →
      Function.Surjective (K.pi0.app _ (f.map K.smallAlgebras.ι).edge).hom.hom →
      IsPullbackSquare (τ₁.map K.smallAlgebras.ι) (τ₂.map K.smallAlgebras.ι) →
      IsPullbackSquare (τ₁.map toFun) (τ₂.map toFun)

/-- The *formal completion* `X^∧` of `X : CAlg_k^sm → C` (the source: `X : CAlg_k^cn → S`) at a
point `x : ∗ → X(c)`, `c ≃ k`: a functor `X^∧ : CAlg_k^sm → C` with a natural transformation
`ε : X^∧ → X` exhibiting `X^∧(R) = X(R) ×_{X(k)} {x}`: its component `X^∧(R) → X(R)` at `R` is a
side of a pullback square of `x` along `X(R → k)` for an augmentation `R → k`.
See more: Lurie, DAG X: Formal moduli problems, Remark 0.0.9.
Catalogue: ht-con-formal-completion-at-a-point-2. -/
structure FormalCompletion {C : SSet.{u + 1}} (X : (K.smallAlgebras : SSet.{u + 1}) ⟶ C)
    (c : (K.smallAlgebras : SSet.{u + 1}) _⦋0⦌) {pt : C _⦋0⦌} (x : Edge pt (X.app _ c)) where
  /-- The functor `X^∧ : CAlg_k^sm → C`. -/
  toFun : (K.smallAlgebras : SSet.{u + 1}) ⟶ C
  base_unit : VertexIso K.calg c.1 K.unit
  point_final : IsHomTerminal C pt
  /-- The natural transformation `ε : X^∧ → X`, an edge of `Fun(CAlg_k^sm, C)`. -/
  ε : Edge (diagramVertex toFun) (diagramVertex X)
  isFibre (R : (K.smallAlgebras : SSet.{u + 1}) _⦋0⦌) :
    ∃ (a : Edge R c) (f'' : Edge (toFun.app _ R) pt) (g'' : Edge (toFun.app _ R) (X.app _ R))
      (h : Edge (toFun.app _ R) (X.app _ c)) (τ₁ : Edge.CompStruct f'' x h)
      (τ₂ : Edge.CompStruct g'' (a.map X) h),
      g''.edge = (evalAt C R).app _ ε.edge ∧ IsPullbackSquare τ₁ τ₂

/-- The discrete local Artinian algebras `N(Ring^art_k) → CAlg_k`.
See more: Lurie, DAG X: Formal moduli problems, Warning 0.0.12.
Catalogue: ht-con-underlying-classical-formal-moduli-problem-of-a-formal-modul. -/
noncomputable abbrev discreteArtinian : nerve (LocalArtinianAlgCat.{u} k) ⟶ K.calg :=
  nerveMap (ObjectProperty.ι fun R : CommAlgCat.{u} k => Algebra.IsLocalArtinian k R) ≫ K.discrete

/-- The *underlying classical formal moduli problem* `X₀ = X|_{N(Ring^art_k)}` of `X`, its
restriction to the discrete local Artinian algebras, which are small (Proposition 1.1.11; the law
`isSmallAlgebra_discreteArtinian`). Whenever `C` is a quasi-category this is (definitionally) a
`ClassicalFormalModuliProblemIn k C`; no `Quasicategory` binder is taken, so `X₀` exists at the
source's default target `S`, which the library does not yet know to be a quasi-category.
See more: Lurie, DAG X: Formal moduli problems, Warning 0.0.12.
Catalogue: ht-con-underlying-classical-formal-moduli-problem-of-a-formal-modul. -/
noncomputable def FormalModuliProblemOver.underlyingClassical {K : EInfinityAlgebraContext k}
    {C : SSet.{u + 1}} (X : K.FormalModuliProblemOver C) :
    nerve (LocalArtinianAlgCat.{u} k) ⟶ C :=
  Subcomplex.lift (B := K.smallAlgebras) K.discreteArtinian (by
    rintro _ _ ⟨σ, rfl⟩ g
    rw [← NatTrans.naturality_apply]
    exact K.isSmallAlgebra_discreteArtinian _) ≫ X.toFun

end EInfinityAlgebraContext

end AlgebraicGeometry
