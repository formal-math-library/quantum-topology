import Canon.AlgebraicTopology.Quasicategory.Deformation.SmallExtension
import Canon.AlgebraicTopology.Quasicategory.CotangentComplex.Relative

universe w u u' v'

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Pretriangulated

noncomputable section

namespace SSet

section Generic

variable {X T : SSet.{u}} {G : T ⟶ (ihom Δ[1]).obj X}

/-- The *square-zero extension* `A^η = fib(η)` of a derivation `η : A ⟶ M[1]`: the source of the
edge `Φ(η) : A^η ⟶ A`. For `X = CAlg` with tangent bundle `G`, `Der = Der(CAlg)` is
`derivations hG`.
See more: Lurie, Higher Algebra, Notation 7.4.2.4.
Catalogue: ht-con-der-calg-and-the-square-zero-extension-a. -/
def DerivationExtension.squareZero {hG : IsTangentBundle.{w} X G} (Φ : DerivationExtension hG)
    (η : (derivations hG) _⦋0⦌) : X _⦋0⦌ :=
  X.δ 1 (edgeOfArrowVertex (Φ.functor.app _ η))

/-- The *module edge* `M[1] ⟶ N[1]` of an edge `d : (A, η) ⟶ (B, η')` of `Der` (the
restriction of `d` to `{1} × Δ¹`, a simplex of `MT` over `1 ∈ Δ¹`, read in `T`) satisfies `P`.
See more: Lurie, Higher Algebra, Notation 7.4.2.4.
Catalogue: ht-def-the-subcategory-der-of-connective-derivations. -/
def IsDerivationModuleEdge (hG : IsTangentBundle.{w} X G) (d : (derivations hG) _⦋1⦌)
    (P : T _⦋1⦌ → Prop) : Prop :=
  let m : Σ σ : Δ[1] ⟶ Δ[1], (tangentCorrespondencePresheaf X G).toFunctor.obj (.op (Over.mk σ)) :=
    yonedaEquiv (lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫
      uncurry (yonedaEquiv.symm ((pullback.fst ((ihom Δ[1]).map (tangentCorrespondence.proj X G hG))
        (curry (𝟙 (Δ[1] ⊗ X)))).app _ d)))
  ∃ x : (fiberOverOne m.1 : SSet.{u}) _⦋1⦌, (fiberOverOne m.1).ι.app _ x = yonedaEquiv (𝟙 Δ[1]) ∧
    P ((show (fiberOverOne m.1 : SSet.{u}) ⟶ T from m.2.1.2).app _ x)

/-- A *deformation* of `B ∈ CAlg_A` (an edge `b : A ⟶ B`) to `f : Ã ⟶ A`: a square with corners
`(0,0) = Ã`, `(1,0) = B̃`, `(0,1) = A`, `(1,1) = B`, left edge `f` and bottom edge `b`, which is a
pushout, i.e. `B̃ ∈ CAlg_Ã` with an equivalence `α : B̃ ⊗_Ã A ≃ B` in `CAlg_A`.
Here `f` is an arbitrary edge of an arbitrary `X`: no square-zero hypothesis on `f` is carried,
so this is wider than the cited definition and agrees with it when `f` is a square-zero extension.
See more: Lurie, Higher Algebra, Definition 7.4.2.1.
Catalogue: ht-def-deformation-deformation-theory. -/
structure Deformation {A' A B : X _⦋0⦌} (f : Edge A' A) (b : Edge A B) where
  /-- The square `Ã ⟶ B̃` over `A ⟶ B`, first factor horizontal. -/
  square : Δ[1] ⊗ Δ[1] ⟶ X
  left_eq : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ square = yonedaEquiv.symm f.edge
  bottom_eq : lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ square =
    yonedaEquiv.symm b.edge
  isPushout : IsPushoutSquareMap square

end Generic

variable {C : SSet.{u}} {H : Type u'} [Category.{v'} H] [Preadditive H] [HasZeroObject H]
  [HasShift H ℤ] [∀ n : ℤ, (shiftFunctor H n).Additive] [Pretriangulated H]
  {Tc : LittleCubesTower.{u}} {qk : C ⟶ Tc.ekOperad ⊤}
  (E : StableMonoidalTStructure.{w} (ekAssocRestriction Tc qk le_top) H)

namespace StableMonoidalTStructure

/-- `θ(A) ∈ C≥n` for `A ∈ CAlg(C)` (`n = 0`: `A` is connective).
See more: Lurie, Higher Algebra, Notation 7.4.2.4.
See more: Lurie, Higher Algebra, Notation 7.4.2.6.
Catalogue: ht-def-the-subcategory-der-of-connective-derivations. -/
def IsCommAlgGE (n : ℤ) (A : (ekAlgebraObjects Tc qk : SSet.{u}) _⦋0⦌) : Prop :=
  ∃ a, IsEkForget Tc qk le_top A a ∧ E.homologicalGE n ((assocAlgebraForget _).app _ a)

/-- `fib(θ(f)) ∈ C≥n` for an edge `f` of `CAlg(C)`.
See more: Lurie, Higher Algebra, Notation 7.4.2.4.
See more: Lurie, Higher Algebra, Notation 7.4.2.6.
Catalogue: ht-def-the-subcategory-fun-delta-1-calg-of-surjective-on-pi0-connec. -/
def IsCommAlgFiberGE (n : ℤ) (f : (ekAlgebraObjects Tc qk : SSet.{u}) _⦋1⦌) : Prop :=
  ∃ f', IsEkForget Tc qk le_top f f' ∧ ∃ j, IsFiberOf j ((assocAlgebraForget _).app _ f') ∧
    E.homologicalGE n ((monoidalUnderlying _).δ 1 j)

/-- `Der⁺ ⊆ Der(CAlg)`: the derivations `η : A ⟶ M[1]` with `A` and `M` connective
(`M[1] = fib(G(η)) ∈ C≥1`), and the edges between them whose module edge `M[1] ⟶ N[1]` is
coCartesian over `CAlg`, i.e. with `B ⊗_A M ⟶ N` an equivalence.
See more: Lurie, Higher Algebra, Notation 7.4.2.4.
Catalogue: ht-def-the-subcategory-der-of-connective-derivations. -/
def derivationsPlus {T : SSet.{u}} {G : T ⟶ (ihom Δ[1]).obj (ekAlgebraObjects Tc qk : SSet.{u})}
    (hG : IsTangentBundle.{w} _ G) : (derivations hG).Subcomplex :=
  fullSubcomplex _ (fun d => E.IsCommAlgGE 0 ((pullback.snd ((ihom Δ[1]).map
      (tangentCorrespondence.proj _ G hG)) (curry (𝟙 (Δ[1] ⊗ _)))).app _ d) ∧
      IsDerivationModule hG d (E.IsCommAlgFiberGE 1)) ⊓
    Subcomplex.largestWith _ 1 fun d =>
      IsDerivationModuleEdge hG d (IsCocartesianEdge (G ≫ evalAt _ (stdSimplex.obj₀Equiv.symm 1)))

/-- `Fun⁺(Δ¹, CAlg) ⊆ Fun(Δ¹, CAlg)`: the maps `f : Ã ⟶ A` with `Ã`, `A` connective and
`π₀Ã ⟶ π₀A` surjective (`fib(f) ∈ C≥0`), and the edges classifying pushout squares.
See more: Lurie, Higher Algebra, Notation 7.4.2.6.
Catalogue: ht-def-the-subcategory-fun-delta-1-calg-of-surjective-on-pi0-connec. -/
def connectiveSurjectiveArrows :
    ((ihom Δ[1]).obj (ekAlgebraObjects Tc qk : SSet.{u})).Subcomplex :=
  fullSubcomplex _ (fun v =>
      E.IsCommAlgGE 0 ((ekAlgebraObjects Tc qk : SSet.{u}).δ 1 (edgeOfArrowVertex v)) ∧
      E.IsCommAlgGE 0 ((ekAlgebraObjects Tc qk : SSet.{u}).δ 0 (edgeOfArrowVertex v)) ∧
      E.IsCommAlgFiberGE 0 (edgeOfArrowVertex v)) ⊓
    Subcomplex.largestWith _ 1 fun e => IsPushoutSquareMap (uncurry (yonedaEquiv.symm e))

end StableMonoidalTStructure

end SSet
