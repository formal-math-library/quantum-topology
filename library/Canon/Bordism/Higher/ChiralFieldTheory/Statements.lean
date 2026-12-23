import Canon.Bordism.Higher.BordFrGamma
import Canon.Bordism.Higher.ChiralValue
import Canon.Bordism.Higher.FramedPoint
import Canon.FactorizationHomology.IteratedAlgebra
import Canon.HigherCat.MoritaGammaCell
import Canon.HigherCat.Truncation
import Canon.InfinityCat.Good

/-!
# Topological chiral homology as a framed field theory

An algebra over the little `n`-cubes in a good symmetric monoidal infinity-category `S` has a
topological chiral homology: a symmetric monoidal functor on framed `n`-manifolds whose value at
a manifold is the colimit of the algebra over the cubes in it.  The rule sending a framed
manifold to its chiral homology extends to a symmetric monoidal functor from the
`(∞, n)`-category of `n`-framed bordisms to the Morita category of `S`: the functor sends the
point to the algebra, and every bordism to the bimodule formed by the chiral homology of the
pieces into which the bordism is cut, with the actions induced by the inclusions of the pieces.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat InfinityCat FactorizationHomology

namespace HigherBord

/-- Let `n ≥ 0`, let `q` be a good symmetric monoidal infinity-category, and let `p`, a map to
the nerve of the opposite of the `n`-fold product `Δⁿ` of the simplex category, be the
infinity-category with `n` compatible tensor products that comes from `q`: the map `t` to the
source of `q` exhibits `p` as the pullback of `q` along the cut functor.  An `Eₙ`-algebra in
`q` is an algebra over the little `n`-cubes, given by its symmetric monoidal functor `𝔸` on
disjoint unions of cubes, or, for `n ≥ 1`, an algebra `A` with `n` compatible multiplications in
`p`: each of the latter is the iterated algebra of one of the former.  Write `P` for the
`Γ`-object of `n`-framed bordisms, lifted to the universe of `q`, write `τ` for the truncation that
discards the `(n + 1)`-morphisms that are not invertible, `D I` for the nerve of the opposite of the
category of objects of `Δⁿ` over `I`, and `pr I` for the map from `D I` to the nerve of the opposite
of `Δⁿ` that forgets the morphism to `I`.  Higher categories are complete fold Segal spaces, and
symmetric monoidal ones are functors on Segal's category `Γ`.

There are a symmetric monoidal `(∞, n + 1)`-category `Alg` and one presentation `M` of it as the
Morita category of `q`, chosen before all algebras: a completion of the fold Segal spaces
underlying the composite algebras.  The symmetric monoidal `(∞, n)`-category `Bord^fr_n` exists:
some map from `P` to a `Γ`-object exhibits it as this category.  For every algebra `𝔸` over the
little `n`-cubes in `q` the topological chiral homology with coefficients in `𝔸` exists as a
functor and carries disjoint unions to tensor products: there is a symmetric monoidal map `F` to
the source of `q` from families of framed `n`-manifolds and little cubes that is equivalent to `𝔸`
on the unions of cubes and restricts on manifolds with their embeddings to topological chiral
homology as a functor.  Moreover, for every such `F` the chiral homology of bordisms is a map of
`Γ`-objects `ψ`, before any completion, from a replacement `R` of the framed bordisms to the
composite algebras: `R` has a map `π` to `P` that is a weak homotopy equivalence and onto on
points at every level, and

* for every point `r` of a level of `R`, over a framed bordism `x`, a framed `n`-manifold cut by
  intervals in each of the `n` directions, which for a manifold `M` of dimension `m ≤ n` is
  `M × D` with `D` the disk of dimension `n - m`, the value of `ψ` at `r` is the chiral homology of
  `x`: it is given by a composite algebra `𝒜` that, on every grid subordinate to the intervals of
  `x`, is the chiral homology `F` of the parts of `x` over the boxes of the grid, with the maps
  induced by the inclusions of these parts;
* for `r` over the point this `𝒜` is the algebra: there is an algebra `A` with `n` compatible
  multiplications, for `n ≥ 1` the iterated algebra of `𝔸`, such that `𝒜` is equivalent to `A` as an
  algebra, that is, naturally equivalent over the base of `p` to `A` composed with
  `pr ([0], …, [0])`, and `𝒜` is the chiral homology of the point, a manifold of dimension `0`;
* for every map `k` from `P` to a `Γ`-object `B` that exhibits `B` as `Bord^fr_n` there is a
  symmetric monoidal functor `Z` from `B` to the truncation of `Alg` that is the chiral homology
  of bordisms: a homotopy `H` of maps of `Γ`-objects joins `Z` on the bordisms, the composite of
  `π`, `k` and `Z`, to `ψ` followed by the map of `M` to `Alg`.

The homotopy is one for all bordisms at once.  So it respects their sources and targets, their
compositions and their disjoint unions, and the empty manifold, and the value of `Z` at a closed
manifold is its chiral homology as an endomorphism of the unit.

Catalogue: qt-thm-topological-chiral-homology-extends-to-a-framed-extended-tft

First proved or stated (we believe): Lurie (2009), On the Classification of Topological Field Theories [statement and sketch]; Scheimbauer (2014), Factorization homology as a fully extended topological field theory [detailed construction, pointed target].
See more: lurie-classification-tft-cobordism-hypothesis p.91

Convention: for n = 0 the source's algebras have a unit, so they are algebras over the little cubes and not objects of p; symmetric monoidal functors are maps of functors on Segal's category Γ, to the truncation of Haugseng's Morita category; bordisms are replaced up to weak equivalence and completed. -/
theorem exists_chiralFieldTheory_of_isDeltaAlg (n : ℕ) {V C : SSet.{u + 1}}
    (q : V ⟶ NFin.{u + 1}) (hq : IsGood q) (p : C ⟶ nerve (DeltaCat.{u + 1} n)ᵒᵖ)
    (t : C ⟶ V) (ht : IsCutPullback q p t) :
    let P : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} n :=
      PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u + 1, 0}
    let τ := NUpleSimplicialSpace.truncation.{u + 1} n 1
    let D : (Fin n → SimplexCategory) → SSet.{u + 1} := fun I =>
      nerve (Over (show DeltaCat.{u + 1} n from ULift.up I))ᵒᵖ
    let pr : ∀ I, D I ⟶ nerve (DeltaCat.{u + 1} n)ᵒᵖ := fun I =>
      nerveMap (Over.forget (show DeltaCat.{u + 1} n from ULift.up I)).op
    let Chiral : (FrOp.{u + 1} n ⟶ V) → Prop := fun F =>
      IsSymMonFunctor (FrOp.proj n) q F ∧
        ∃ F₁ : (underlying (FrOp.proj.{u + 1} n) : SSet.{u + 1}) ⟶
            (underlying q : SSet.{u + 1}),
          F₁ ≫ (underlying q).ι = (underlying (FrOp.proj n)).ι ≫ F ∧
            IsChiralHomologyFunctor q ((cubeFamilies n).ι ≫ F) F₁
    ∃ (Alg : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1)),
      HigherCat.IsSymmetricMonoidal Alg ∧
      ∃ M : MoritaGammaPresentation q n Alg,
      (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} n) (k : P ⟶ B),
        IsFramedBordismCategory k) ∧
      (1 ≤ n → ∀ A : nerve (DeltaCat.{u + 1} n)ᵒᵖ ⟶ C,
        IsDeltaAlg (𝟙 (nerve (DeltaCat.{u + 1} n)ᵒᵖ)) p A →
          ∃ 𝔸 : (cubeFamilies.{u + 1} n : SSet.{u + 1}) ⟶ V, IsIteratedAlgebraOf q p t 𝔸 A) ∧
      ∀ 𝔸 : (cubeFamilies.{u + 1} n : SSet.{u + 1}) ⟶ V,
        IsSymMonFunctor (cubeFamilies.proj n) q 𝔸 →
      (∃ F : FrOp.{u + 1} n ⟶ V, Chiral F ∧
        AreNaturallyEquivalentOver q ((cubeFamilies n).ι ≫ F) 𝔸) ∧
      ∀ F : FrOp.{u + 1} n ⟶ V, Chiral F →
        AreNaturallyEquivalentOver q ((cubeFamilies n).ι ≫ F) 𝔸 →
      ∃ (R : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} n) (π : R ⟶ P)
        (ψ : R ⟶ (M.algebras ⋙ underlyingSegal (n + 1)) ⋙ τ),
        (∀ m K, HigherCat.IsWeakEquivalence ((π.app m).app K) ∧
          Function.Surjective (((π.app m).app K).app (op ⦋0⦌))) ∧
        (∀ (K : Fin (n + 1) → SimplexCategory)
          (r : ((R.obj (1 : ℕ)).obj (op fun d : Fin n => K d.castSucc)) _⦋0⦌),
          ∃ 𝒜 : D (fun d => K d.castSucc) ⟶ C,
            DeltaAlg.IsComposite p (fun d => K d.castSucc) 𝒜 ∧
            PBordFrGamma.IsChiralHomologyBimodule (K := fun d => K d.castSucc) q p t 𝔸 F n
              (((π.app (1 : ℕ)).app (op fun d : Fin n => K d.castSucc)).app (op ⦋0⦌) r).down 𝒜 ∧
            M.IsGivenBy (K := K)
              (((ψ.app (1 : ℕ)).app (op fun d : Fin n => K d.castSucc)).app (op ⦋0⦌) r)
              (𝒜 ≫ t)) ∧
        (∀ r : ((R.obj (1 : ℕ)).obj (op fun _ => ⦋0⦌)) _⦋0⦌,
          ((π.app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) r =
              ULift.up (PBordFrGamma.point n) →
          ∃ (A : nerve (DeltaCat.{u + 1} n)ᵒᵖ ⟶ C) (𝒜 : D (fun _ => ⦋0⦌) ⟶ C),
            (1 ≤ n → IsIteratedAlgebraOf q p t 𝔸 A) ∧
            AreNaturallyEquivalentOver p (pr (fun _ => ⦋0⦌) ≫ A) 𝒜 ∧
            DeltaAlg.IsComposite p (fun _ => ⦋0⦌) 𝒜 ∧
            PBordFrGamma.IsChiralHomologyBimodule (K := fun _ => ⦋0⦌) q p t 𝔸 F 0
              (PBordFrGamma.point n) 𝒜 ∧
            M.IsGivenBy (K := fun _ => ⦋0⦌)
              (((ψ.app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) r) (𝒜 ≫ t)) ∧
        ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} n) (k : P ⟶ B),
          IsFramedBordismCategory k →
          ∃ (Z : B ⟶ Alg ⋙ τ)
            (H : R ⋙ (Functor.whiskeringRight _ _ _).obj
              (MonoidalCategory.tensorRight (Δ[1] : SSet.{u + 1})) ⟶ Alg ⋙ τ),
            ∀ m K, SSet.ι₀ ≫ (H.app m).app K = ((π ≫ k ≫ Z).app m).app K ∧
              SSet.ι₁ ≫ (H.app m).app K =
                ((ψ ≫ Functor.whiskerRight M.toCategory τ).app m).app K :=
  sorry

end HigherBord
