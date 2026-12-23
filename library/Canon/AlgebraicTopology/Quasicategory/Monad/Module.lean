import Canon.AlgebraicTopology.Quasicategory.Stable.Stabilization
import Canon.AlgebraicTopology.Quasicategory.Operad.Module

/-!
# Monads by left actions, free algebras and augmentation ideals

## Main definitions

* `SSet.LeftTensoredMonad C`: a monad on `C`, given by a left action and an algebra in it.
* `SSet.FreeAlgebraFunctor f`: a left adjoint of restriction of algebras along `f`.
* `SSet.IsSpaceTensor q X A s`: `s` is a colimit of the constant diagram at `A` on the space `X`.
* `SSet.AugmentationIdealFiberSquare uP a ε`: the fibre of an augmentation, as a functor.
* `SSet.relativeAlgebraOperad`: the relative algebra objects, fibred over the operad.
* `SSet.LeftTensorAction q`: the action functor of a left-tensoring.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

noncomputable section

namespace SSet

/-- A *monad* on an ∞-category `C`, presented by a left action: a left-tensoring
`q : M^⊗ ⟶ LM^⊗` of `M_m ≃ C` over the monoidal ∞-category `M_a^⊗` and an algebra `T` of
`M_a^⊗`. Lurie's monads are the algebras of `End(C)` acting by evaluation (here `M_a^⊗ = End(C)`).
See more: Lurie, Higher Algebra, Definition 4.7.0.1.
Catalogue: qt-not-category-of-modules-over-a-monad-lmod-t-c. -/
structure LeftTensoredMonad (C : SSet.{u}) where
  /-- The total ∞-operad `M^⊗` of the action. -/
  total : SSet.{u}
  /-- The structure map `q : M^⊗ ⟶ LM^⊗`. -/
  q : total ⟶ lmNerve.{u}
  isLeftTensored : IsLeftTensored q
  /-- The identification `M_m ≃ C` of the acted-on ∞-category. -/
  toModule : lmModuleFiber q ⟶ C
  isEquivalence_toModule : IsCategoricalEquivalence toModule
  /-- The monad `T`, an associative algebra of `M_a^⊗`. -/
  monad : (assocAlgebras (lmAlgebraProj q) : SSet.{u}) _⦋0⦌

/-- `LMod_T(C)`: the ∞-category of left `T`-modules in `C`, the fibre of `LMod(C) → Alg(M_a)`
over `T`.
See more: Lurie, Higher Algebra, Definition 4.7.0.1.
Catalogue: qt-not-category-of-modules-over-a-monad-lmod-t-c. -/
abbrev LeftTensoredMonad.modules {C : SSet.{u}} (T : LeftTensoredMonad C) : SSet.{u} :=
  leftModuleObjectsOver T.q T.monad

/-- The *free algebra functor* along a map of ∞-operads `f : O^⊗ ⟶ O'^⊗`: a left adjoint, in the
homotopy 2-category of quasi-categories, of restriction `Alg_{O'}(V) ⟶ Alg_O(V)` (`A ↦ A ∘ f`).
Free_n^B is the case `f : B ⟶ Disk_n^B` (`Alg_B(V) = Fun(B, V)`).
See more: Ayala–Francis, A factorization homology primer, §5.4, unnumbered (prose).
Catalogue: qt-con-free-algebra-functor. -/
structure FreeAlgebraFunctor {O O' V : SSet.{u}} (f : O ⟶ O') (pO' : O' ⟶ finPointedNerve.{u})
    (q : V ⟶ finPointedNerve.{u}) [(operadAlgebras (f ≫ pO') q : SSet.{u}).Quasicategory]
    [(operadAlgebras pO' q : SSet.{u}).Quasicategory] where
  /-- Restriction `A ↦ A ∘ f`. -/
  restrict : (operadAlgebras pO' q : SSet.{u}) ⟶ (operadAlgebras (f ≫ pO') q : SSet.{u})
  restrict_ι : restrict ≫ (operadAlgebras (f ≫ pO') q).ι =
    (operadAlgebras pO' q).ι ≫ relativeFunctorSpace.precomp f rfl q
  /-- The free algebra functor. -/
  free : (⟨_, ‹(operadAlgebras (f ≫ pO') q : SSet.{u}).Quasicategory›⟩ : QCat.{u}) ⟶
    ⟨_, ‹(operadAlgebras pO' q : SSet.{u}).Quasicategory›⟩
  /-- `free ⊣ restrict`. -/
  adj : Bicategory.Adjunction free (ObjectProperty.homMk restrict)

/-- `CAlg(V) = Alg_{Comm}(V)`, `Comm^⊗ = N(Fin∗)`.
See more: Ayala–Francis, A factorization homology primer, §5.2, unnumbered (prose).
See more: Ayala–Francis, Factorization homology of topological manifolds, p. 28, prose (end of §5.1
lead-in).
Catalogue: qt-con-tensoring-of-commutative-algebras-over-spaces. -/
abbrev commAlgebraObjects {V : SSet.{u}} (q : V ⟶ finPointedNerve.{u}) : SSet.{u} :=
  (operadAlgebras (𝟙 finPointedNerve.{u}) q : SSet.{u})

/-- `s ≃ X ⊗ A` for a space (Kan complex) `X` and `A ∈ CAlg(V)`: `s` is the apex of a colimit
cocone on the constant diagram `X ⟶ CAlg(V)` at `A`.
See more: Ayala–Francis, A factorization homology primer, §5.2, unnumbered (prose).
See more: Ayala–Francis, Factorization homology of topological manifolds, p. 28, prose (end of §5.1
lead-in).
Catalogue: qt-con-tensoring-of-commutative-algebras-over-spaces. -/
def IsSpaceTensor {V : SSet.{u}} (q : V ⟶ finPointedNerve.{u}) (X : SSet.{u}) [X.KanComplex]
    (A s : (commAlgebraObjects q) _⦋0⦌) : Prop :=
  ∃ c : (coconeSpace (const (X := X) A)) _⦋0⦌, coconeApex c = s ∧ IsColimitCocone c

/-- An *augmentation* `ε : uP ⟹ const a` of a functor `uP : P ⟶ S` over a vertex `a`: a
natural transformation `P × Δ¹ ⟶ S` from `uP` (at `0`) to the constant functor at `a` (at `1`).
For the augmented `A`-algebras `P = CAlg_{A//A} ≃ (CAlg_{/A})_*` it is the augmentation `B → A`
of each `B`, as a map of underlying `A`-modules (`S = Mod_A`, `a = A`).
See more: Lurie, Higher Algebra, §7.3.4, unnumbered, prose.
Catalogue: qt-con-the-fiber-functor-f-sp-calg-a-mod-a. -/
structure Augmentation {P S : SSet.{u}} (uP : P ⟶ S) (a : S _⦋0⦌) where
  /-- The transformation `P × Δ¹ ⟶ S`. -/
  hom : P ⊗ Δ[1] ⟶ S
  hom_zero : lift (𝟙 P) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ hom = uP
  hom_one : lift (𝟙 P) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ hom = const a

/-- The vertex `(i, j)` of the square `Δ¹ × Δ¹`.
See more: Lurie, Higher Algebra, §7.3.4, unnumbered, prose.
Catalogue: qt-con-the-fiber-functor-f-sp-calg-a-mod-a. -/
abbrev fiberSquareVertex (i j : Fin 2) : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋0⦌ :=
  (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm j)

/-- The *augmentation ideal* `B ↦ fib(B → A)` on the augmented `A`-algebras
`P = CAlg_{A//A} ≃ (CAlg_{/A})_*`, valued in `M = Mod_A`, over the underlying-module functor
`uP : P ⟶ M`, `a = A ∈ M` and the given augmentation `ε : uP ⟹ const a`: a square of functors
`P ⟶ M` (a map `P × Δ¹ × Δ¹ ⟶ M`) with corners `ideal` at `(0, 0)`, a pointwise zero functor at
`(1, 0)`, `uP` at `(0, 1)` and `const a` at `(1, 1)`, whose edge `(0, 1) ⟶ (1, 1)` is `ε`, and
which is pointwise a pullback square in `M`, so `ideal B = fib(ε_B)` in `Mod_A` naturally in `B`.
Limits in `Mod_A` are created in `Sp`, so this is the fibre with its inherited `A`-module structure.
See more: Lurie, Higher Algebra, §7.3.4, unnumbered, prose.
Catalogue: qt-con-the-fiber-functor-f-sp-calg-a-mod-a. -/
structure AugmentationIdealFiberSquare {P M : SSet.{u}} (uP : P ⟶ M) (a : M _⦋0⦌)
    (ε : Augmentation uP a) where
  /-- The functor `B ↦ fib(B → A)`. -/
  ideal : P ⟶ M
  /-- The fibre square of functors `P ⟶ M`: first factor toward the zero corner, second toward
  `uP`. -/
  square : P ⊗ (Δ[1] ⊗ Δ[1]) ⟶ M
  square_fiber : lift (𝟙 P) (const (fiberSquareVertex 0 0)) ≫ square = ideal
  square_augmentation :
    P ◁ lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ square = ε.hom
  isZero_corner (B : P _⦋0⦌) : IsZeroVertex M (square.app _ (B, fiberSquareVertex 1 0))
  isPullback (B : P _⦋0⦌) : IsPullbackSquareOf M
    (squareTriangle (lift (const B) (𝟙 _) ≫ square) 0)
    (squareTriangle (lift (const B) (𝟙 _) ≫ square) 1)

/-- `F' : Sp(CAlg_{/A}) ⟶ Mod_A`, `X ↦ fib(Ω^∞X → A)`, on the stabilization of the augmented
`A`-algebras `P = CAlg_{A//A}` (`Stab(CAlg_{A//A}) ≃ Sp(CAlg_{/A})`, where `Ω^∞X` is pointed).
See more: Lurie, Higher Algebra, §7.3.4, unnumbered, prose.
Catalogue: qt-con-the-fiber-functor-f-sp-calg-a-mod-a. -/
def AugmentationIdealFiberSquare.fiberFunctor {P M : SSet.{u}} {uP : P ⟶ M} {a : M _⦋0⦌}
    {ε : Augmentation uP a} (I : AugmentationIdealFiberSquare uP a ε) :
    (stabilization P : SSet.{u}) ⟶ M :=
  stabilizationOmegaInfty P ≫ I.ideal

/-- Maps `K ⟶ Alg_{O'/O''}(C)^⊗` over `O^⊗` are maps `O'^⊗ × K ⟶ C^⊗` over `O''^⊗`
(through the bifunctor `B : O'^⊗ × O^⊗ ⟶ O''^⊗`).
See more: Lurie, Higher Algebra, §5.1.2, prose before Proposition 5.1.2.9.
Catalogue: qt-con-ek-monoidal-structure-on-relative-algebra-objects-algek-ek-k. -/
abbrev relativeAlgebraFamily {O O' O'' C : SSet.{u}} (B : O' ⊗ O ⟶ O'') (q : C ⟶ O'') :
    SSet.{u} :=
  pullback ((ihom O').map q) (curry B)

/-- `Alg_{O'/O''}(C)^⊗`, the `O`-monoidal ∞-category of relative algebras (`O = E_k`,
`O' = E_{k'}`, `O'' = E_{k+k'}`): the `(X, F)`, `F : O'^⊗ ⟶ C^⊗` over `B(-, X)`, with `F`
carrying inert edges to inert edges.
See more: Lurie, Higher Algebra, §5.1.2, prose before Proposition 5.1.2.9.
Catalogue: qt-con-ek-monoidal-structure-on-relative-algebra-objects-algek-ek-k. -/
def relativeAlgebraOperad {O O' O'' C : SSet.{u}} (B : O' ⊗ O ⟶ O'') (q : C ⟶ O'')
    (pO' : O' ⟶ finPointedNerve.{u}) (pO'' : O'' ⟶ finPointedNerve.{u}) :
    (relativeAlgebraFamily B q).Subcomplex :=
  Subcomplex.largestWith _ 0 fun v => ∀ e : O' _⦋1⦌, IsInertOver pO' e →
    IsInertOver (q ≫ pO'')
      ((mapOfVertex ((pullback.fst _ _ : relativeAlgebraFamily B q ⟶ _).app _ v)).app _ e)

/-- The structure map `Alg_{O'/O''}(C)^⊗ ⟶ O^⊗`.
See more: Lurie, Higher Algebra, §5.1.2, prose before Proposition 5.1.2.9.
Catalogue: qt-con-ek-monoidal-structure-on-relative-algebra-objects-algek-ek-k. -/
def relativeAlgebraOperad.proj {O O' O'' C : SSet.{u}} (B : O' ⊗ O ⟶ O'') (q : C ⟶ O'')
    (pO' : O' ⟶ finPointedNerve.{u}) (pO'' : O'' ⟶ finPointedNerve.{u}) :
    (relativeAlgebraOperad B q pO' pO'' : SSet.{u}) ⟶ O :=
  (relativeAlgebraOperad B q pO' pO'').ι ≫ pullback.snd _ _

/-- The action `⊗ : C_a × C_m ⟶ C_m` of a left-tensoring `q`: `(c, M) ↦ (c, M) ∈ C^⊗_{(a,m)}`
has coCartesian transports to `c`, `M` over the inert maps and to `c ⊗ M` over `(a, m) → m`.
See more: Lurie, Higher Algebra, Remark 4.2.2.21.
Catalogue: qt-con-explicit-formula-for-the-pushforward-functor-along-a-morphis. -/
structure LeftTensorAction {C : SSet.{u}} (q : C ⟶ lmNerve.{u}) where
  /-- `(c, M) ↦ (c, M)`. -/
  pair : lmAlgebraFiber q ⊗ lmModuleFiber q ⟶ C
  /-- `(c, M) ↦ c ⊗ M`. -/
  act : lmAlgebraFiber q ⊗ lmModuleFiber q ⟶ lmModuleFiber q
  transport_fst : ∃ H, IsCocartesianTransportOver q (lmEdge (LM.inertA 0)) pair
    (fst _ _ ≫ pullback.fst _ _) H
  transport_snd : ∃ H, IsCocartesianTransportOver q (lmEdge LM.inertM) pair
    (snd _ _ ≫ pullback.fst _ _) H
  transport_act : ∃ H, IsCocartesianTransportOver q (lmEdge (LM.act 1)) pair
    (act ≫ pullback.fst _ _) H

/-- `c ⊗ - : C_m ⟶ C_m`.
See more: Lurie, Higher Algebra, Remark 4.2.2.21.
Catalogue: qt-con-explicit-formula-for-the-pushforward-functor-along-a-morphis. -/
def LeftTensorAction.tensorLeft {C : SSet.{u}} {q : C ⟶ lmNerve.{u}} (A : LeftTensorAction q)
    (c : (lmAlgebraFiber q) _⦋0⦌) : lmModuleFiber q ⟶ lmModuleFiber q :=
  lift (const c) (𝟙 _) ≫ A.act

/-- `α_! : M ↦ C_{α(m)+1} ⊗ ⋯ ⊗ C_n ⊗ M` for `α : [m] → [n]` and `(C_1, …, C_n)` (here
`c : Fin n → C_a`, `C_i = c (i - 1)`), applied innermost-first: `C_n` acts first.
See more: Lurie, Higher Algebra, Remark 4.2.2.21.
Catalogue: qt-con-explicit-formula-for-the-pushforward-functor-along-a-morphis. -/
def LeftTensorAction.pushforward {C : SSet.{u}} {q : C ⟶ lmNerve.{u}} (A : LeftTensorAction q)
    {m n : ℕ} (α : Fin (m + 1) →o Fin (n + 1)) (c : Fin n → (lmAlgebraFiber q) _⦋0⦌) :
    lmModuleFiber q ⟶ lmModuleFiber q :=
  ((List.finRange n).filter fun j => α (Fin.last m) ≤ j.castSucc).foldl
    (fun F j => A.tensorLeft (c j) ≫ F) (𝟙 _)

end SSet

/-- Condition (∗) on a ring map `φ : A → B`: the centralizer of `φ(A)` is exactly the centre,
i.e. `b` is central iff it commutes with every `φ(a)` (the inclusion `Z(B) ⊆ Z(φ)` is onto).
See more: Lurie, Higher Algebra, §7.5.3, unnumbered condition (∗), p. 1388.
Catalogue: qt-def-condition-on-a-ring-homomorphism-centrality-preserving. -/
def RingHom.IsCentralityPreserving {A B : Type*} [Semiring A] [Semiring B] (φ : A →+* B) : Prop :=
  Set.centralizer (Set.range φ) = Set.center B
