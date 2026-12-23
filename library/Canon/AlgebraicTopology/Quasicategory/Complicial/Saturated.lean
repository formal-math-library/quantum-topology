import Canon.AlgebraicTopology.Quasicategory.Complicial.Marked
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

universe u

open CategoryTheory Simplicial MorphismProperty MonoidalCategory CartesianMonoidalCategory

namespace SSet.Stratified

/-- A marked simplicial set `X` is *`n`-trivial* if every simplex of dimension `r > n` is thin:
`X.thin m = Set.univ` for every `m ≥ n`, where `X.thin m` is the set of thin `(m + 1)`-simplices.

Regime: every `n : ℕ` and every `X : Stratified.{u}`, in any universe `u`; `X` need not be
complicial. At `n = 0` the condition is that every simplex of positive dimension is thin: `X` is
maximally marked (vertices carry no marking).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.16.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 1.5.1; Ozornova–Rovelli,
Model structures for (∞,n)-categories on (pre)stratified simplicial sets and prestratified
simplicial spaces, arXiv:1809.10621; Verity, Weak complicial sets, a simplicial weak ω-category
theory. Part I: basic homotopy theory, arXiv:math/0604414.
Catalogue: ht-def-n-trivial-marked-simplicial-set. -/
def IsNTrivial (n : ℕ) (X : Stratified.{u}) : Prop :=
  ∀ m : ℕ, n ≤ m → X.thin m = Set.univ

/-- The subcomplex of `X.toSSet` underlying the `n`-core: a simplex `x` belongs to it when
`X.toSSet.map f.op x` is thin for every `k ≥ n` and every simplicial operator `f` from `⦋k + 1⦌`,
that is, when every face of `x` of dimension `> n`, `x` itself included, is thin in `X`.

Regime: every `n : ℕ` and every `X : Stratified.{u}`, in any universe `u`. The operators `f` are
all the morphisms of `SimplexCategory` into the dimension of `x`, not only the injective ones
(the usual faces); the module docstring says why the condition is the same.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §D.1.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, §1.5, after Definition 1.5.1.
Catalogue: ht-con-n-core-of-a-marked-simplicial-set. -/
def coreSubcomplex (n : ℕ) (X : Stratified.{u}) : X.toSSet.Subcomplex where
  obj U := {x | ∀ (k : ℕ) (f : ⦋k + 1⦌ ⟶ U.unop), n ≤ k → X.toSSet.map f.op x ∈ X.thin k}
  map {U V} i x hx k f hk := by
    have h := hx k (f ≫ i.unop) hk
    rwa [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] at h

/-- The `n`-core functor `core_n` on marked simplicial sets: `core_n X` is the regular marked
simplicial subset `X.restrict (coreSubcomplex n X)` of `X`, on the simplices whose faces of
dimension `> n` are all thin, and a map `f` acts by restriction of `f.hom`.

Regime: every `n : ℕ`; an endofunctor of `Stratified.{u}`, in any universe `u`. The counit is `coreι`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §D.1.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, §1.5, after Definition 1.5.1.
Catalogue: ht-con-n-core-of-a-marked-simplicial-set. -/
def core (n : ℕ) : Stratified.{u} ⥤ Stratified.{u} where
  obj X := X.restrict (coreSubcomplex n X)
  map {X Y} f := ⟨Subfunctor.lift ((coreSubcomplex n X).ι ≫ f.hom) (by
      rintro U _ ⟨x, rfl⟩ k g hk
      have h := f.map_thin k _ (x.2 k g hk)
      rw [NatTrans.naturality_apply] at h
      exact h), fun m x h ↦ f.map_thin m _ h⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The natural transformation `core_n ⟶ 𝟭` whose component at `X` is the inclusion
`X.restrictι (coreSubcomplex n X) : core_n X ⟶ X`: the counit `core_n X ↪_r X` of the usual
`n`-core comonad.

Regime: every `n : ℕ`; a natural transformation of endofunctors of `Stratified.{u}`, in any
universe `u`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §D.1.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, §1.5, after Definition 1.5.1.
Catalogue: ht-con-n-core-of-a-marked-simplicial-set. -/
def coreι (n : ℕ) : core.{u} n ⟶ 𝟭 Stratified.{u} where
  app X := X.restrictι (coreSubcomplex n X)
  naturality _ _ _ := rfl

/-- The `n`-trivialization functor `trv_n` on marked simplicial sets: `trv_n X` has the simplicial
set of `X`, the thin simplices of `X` in dimensions `1, …, n`, and every simplex of dimension
`> n` thin (an `(m + 1)`-simplex `x` is thin in `trv_n X` when `m < n → x ∈ X.thin m`); a map `f`
acts by `f.hom`.

Regime: every `n : ℕ`; an endofunctor of `Stratified.{u}`, in any universe `u`. Nothing is said about complicial
sets. The unit is `trivializationι`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §D.1.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, §1.5, after Definition 1.5.1.
Catalogue: ht-con-n-trivialization-of-a-marked-simplicial-set. -/
def trivialization (n : ℕ) : Stratified.{u} ⥤ Stratified.{u} where
  obj X :=
    { toSSet := X.toSSet
      thin m := {x | m < n → x ∈ X.thin m}
      degenerate_subset m _ hx _ := X.degenerate_subset m hx }
  map f := ⟨f.hom, fun m x h hm ↦ f.map_thin m x (h hm)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The natural transformation `𝟭 ⟶ trv_n` whose component at `X` is the identity of `X.toSSet`,
as a marked map `X ⟶ trv_n X`: the unit `X ↪_e trv_n X` of the usual `n`-trivialization monad.

Regime: every `n : ℕ`; a natural transformation of endofunctors of `Stratified.{u}`, in any
universe `u`.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, §D.1.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, §1.5, after Definition 1.5.1.
Catalogue: ht-con-n-trivialization-of-a-marked-simplicial-set. -/
def trivializationι (n : ℕ) : 𝟭 Stratified.{u} ⟶ trivialization.{u} n where
  app X := ⟨𝟙 X.toSSet, fun _ _ h _ ↦ h⟩
  naturality _ _ _ := rfl

/-- The odd dual `X^op` of a marked simplicial set, as a functor: its simplicial set is Mathlib's
opposite `X.toSSet.op` (reindexing along the order reversal `SimplexCategory.rev`), and a simplex
`x` of `X^op` is thin exactly when the corresponding simplex `opObjEquiv x` of `X` is thin; a map
`f` acts by `opFunctor.map f.hom`.

Regime: an endofunctor of `Stratified.{u}`, in any universe `u`; no complicial hypothesis.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Remark D.1.17.
See more: Verity, Weak complicial sets, a simplicial weak ω-category theory. Part I: basic homotopy
theory, arXiv:math/0604414, Observation 24.
Catalogue: ht-con-odd-dual-of-a-marked-simplicial-set. -/
def oddDual : Stratified.{u} ⥤ Stratified.{u} where
  obj X :=
    { toSSet := X.toSSet.op
      thin m := {x | opObjEquiv x ∈ X.thin m}
      degenerate_subset m x hx :=
        X.degenerate_subset m ((X.toSSet.opObjEquiv_mem_degenerate_iff x).2 hx) }
  map f := ⟨opFunctor.map f.hom, fun m _ h ↦ f.map_thin m _ h⟩
  map_id X := Hom.ext (opFunctor.map_id X.toSSet)
  map_comp f g := Hom.ext (opFunctor.map_comp f.hom g.hom)

/-- A *strict complicial set*: a marked simplicial set `X` such that, for every elementary marked
anodyne extension `j : A ⟶ B` (a complicial horn extension or a complicial thinness extension,
`elementaryMarkedAnodyneExtensions`), every map `f : A ⟶ X` extends along `j` to exactly one
`g : B ⟶ X`.

Regime: every `X : Stratified.{u}`, in any universe `u`; the extensions `j` are those of
`Stratified.{u}`, the universe of `X`. Existence is part of `∃!`, so being complicial is not a
separate conjunct.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.15.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 1.4.5.
Catalogue: ht-def-strict-complicial-set. -/
def IsStrictComplicial (X : Stratified.{u}) : Prop :=
  ∀ ⦃A B : Stratified.{u}⦄ (j : A ⟶ B), elementaryMarkedAnodyneExtensions j →
    ∀ f : A ⟶ X, ∃! g : B ⟶ X, j ≫ g = f

/-- A 1-simplex `f : x → y` of a marked simplicial set `X` is an *equivalence* if there are thin
2-simplices `σ` with `σ|{0,1} = f` and `σ|{0,2} = id_x`, and `τ` with `τ|{1,2} = f` and
`τ|{0,2} = id_y`. Here `x`, `y` denote `X.toSSet.δ 1 f`, `X.toSSet.δ 0 f`, and `id_x`, `id_y`
denote `X.toSSet.σ 0 x`, `X.toSSet.σ 0 y`. The remaining faces are the one-sided
inverses of the two triangles and are not bound separately: `σ|{1,2} : y → x` is the left
inverse `g'` (`g' ∘ f ≃ id_x`) and `τ|{0,1} : y → x` is the right inverse `g` (`f ∘ g ≃ id_y`).

Regime: every `X : Stratified.{u}`, in any universe `u`, and every edge `f` of `X`; `X` need not
be a complicial set or a quasi-category. Only the marking of the 2-simplices, `X.thin 1`, is read.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.4.1.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 3.1.2 (cf. (3.1.1)).
Catalogue: ht-def-equivalence-1-simplex-in-a-marked-simplicial-set. -/
def IsEquivalenceEdge (X : Stratified.{u}) (f : X.toSSet _⦋1⦌) : Prop :=
  (∃ σ ∈ X.thin 1, X.toSSet.δ 2 σ = f ∧ X.toSSet.δ 1 σ = X.toSSet.σ 0 (X.toSSet.δ 1 f)) ∧
    ∃ τ ∈ X.thin 1, X.toSSet.δ 0 τ = f ∧ X.toSSet.δ 1 τ = X.toSSet.σ 0 (X.toSSet.δ 0 f)

/-- A *1-saturated complicial set*: a complicial set `X` in which every equivalence edge
(`IsEquivalenceEdge`) is thin.

Regime: every `X : Stratified.{u}`, in any universe `u`. Being complicial is the first conjunct,
as in the standard definition, so a marked simplicial set that is not complicial is not 1-saturated.

Not claimed: that `X` is 1-trivial. The stronger notion *saturated* is
1-saturated and 1-trivial, that is `X.IsOneSaturated ∧ IsNTrivial 1 X`, and has no declaration of
its own.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.4.4.
See more: Riehl, Complicial sets, an overture, arXiv:1610.06801, Definition 3.1.7; Riehl–Verity,
Cartesian exponentiation and monadicity, arXiv:2101.09853, 6.1.6.
Catalogue: ht-def-1-saturated-complicial-set. -/
def IsOneSaturated (X : Stratified.{u}) : Prop :=
  X.IsComplicial ∧ ∀ f : X.toSSet _⦋1⦌, X.IsEquivalenceEdge f → f ∈ X.thin 0

/-- The marked cylinder `A × Δ[1]♯` on a marked simplicial set `A`, the domain of the usual
marked homotopies: its simplicial set is `A.toSSet ⊗ Δ[1]`, and a simplex `x` is thin exactly when
its first component `(fst A.toSSet Δ[1]).app _ x` is thin in `A` (its second component lies in the
maximally marked interval `Δ[1]♯`, where every simplex of positive dimension is thin).

Regime: every `A : Stratified.{u}`, in any universe `u`; `A` need not be complicial. The endpoint
inclusions `A ⟶ A × Δ[1]♯` are not declared as marked maps: `complicialEquivalences` uses
Mathlib's `ι₀` and `ι₁` on the underlying simplicial sets.
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.18.
See more: Verity, Weak complicial sets, a simplicial weak ω-category theory. Part I: basic homotopy
theory, arXiv:math/0604414, Definitions 80 and 57 (in the transposed form; the marking is that of
the product).
Catalogue: ht-def-equivalence-of-complicial-sets. -/
def cylinder (A : Stratified.{u}) : Stratified.{u} where
  toSSet := A.toSSet ⊗ Δ[1]
  thin m := {x | (fst A.toSSet Δ[1]).app _ x ∈ A.thin m}
  degenerate_subset m _ hx := A.degenerate_subset m (degenerate_app_apply hx _)

/-- *Equivalences of complicial sets*: the maps `f : A ⟶ B` between complicial sets for which
there are a map `g : B ⟶ A` and marked homotopies `α : cylinder A ⟶ A` from `𝟙 A` to `f ≫ g` (the
composite `g f`) and `β : cylinder B ⟶ B` from `g ≫ f` (the composite `f g`) to `𝟙 B`. A homotopy
runs from its restriction along `ι₀` to its restriction along `ι₁`, the endpoints `0` and `1` of
`Δ[1]`; the four equations are between underlying simplicial maps.

Regime: a `MorphismProperty` of `Stratified.{u}`, in any universe `u`. That `A` and `B` are
complicial is the first two conjuncts, as is standard: the property is false of a map whose
domain or codomain is not complicial. `g`, `α` and `β` are existentially quantified, so the
property says that the data exist and does not carry them.

Not claimed: the usual form, with `α : A ⟶ A^(Δ[1]♯)`, `β : B ⟶ B^(Δ[1]♯)` and the
evaluations `ev₀`, `ev₁` (the internal hom of marked simplicial sets is not declared; the maps
here are the transposes, as in Definition D.1.19), and the agreement of the two forms; that the
homotopies can be reversed; closure under composition and two-out-of-three; the agreement with
the weak equivalences between fibrant objects of the Verity model structure (Digression D.1.20).
Original citation: Riehl, Verity, Elements of ∞-Category Theory, Definition D.1.18.
See more: Verity, Weak complicial sets, a simplicial weak ω-category theory. Part I: basic homotopy
theory, arXiv:math/0604414, Definition 82 with Definition 80, Observation 81.
Catalogue: ht-def-equivalence-of-complicial-sets. -/
def complicialEquivalences : MorphismProperty Stratified.{u} := fun A B f ↦
  A.IsComplicial ∧ B.IsComplicial ∧
    ∃ (g : B ⟶ A) (α : cylinder A ⟶ A) (β : cylinder B ⟶ B),
      ι₀ (X := A.toSSet) ≫ α.hom = 𝟙 A.toSSet ∧ ι₁ (X := A.toSSet) ≫ α.hom = (f ≫ g).hom ∧
        ι₀ (X := B.toSSet) ≫ β.hom = (g ≫ f).hom ∧ ι₁ (X := B.toSSet) ≫ β.hom = 𝟙 B.toSSet

end SSet.Stratified
