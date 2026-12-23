import Canon.Bordism.Higher.BordFrGamma
import Canon.Bordism.Higher.ClosedFramedManifold
import Canon.Bordism.Higher.FramedPoint
import Canon.HigherCat.DwyerKan
import Canon.HigherCat.NFoldLooping
import Canon.HigherCat.MoritaGammaPresentation
import Canon.HigherCat.MoritaObject
import Canon.HigherCat.Truncation
import Canon.InfinityCat.ClassifyingDiagram
import Canon.InfinityCat.Good
import Canon.Manifold.ClosedTangentFramed

/-!
# The framed field theory of an algebra with `n` compatible multiplications

An algebra `A` with `n` compatible multiplications in a good symmetric monoidal
infinity-category `S` is an object of the Morita `(∞, n + 1)`-category of `S`, and it determines
a symmetric monoidal functor from the `(∞, n)`-category of `n`-framed bordisms to the
`(∞, n)`-category that remains of the Morita category when its noninvertible
`(n + 1)`-morphisms are discarded.  The functor sends the point to `A`; on
`n`-fold loopings at the units, where the Morita category becomes `S`, it assigns to every
closed framed `n`-manifold an object of `S`.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat InfinityCat
namespace HigherBord

/-- Let `n ≥ 1`, let `q` be a good symmetric monoidal infinity-category with underlying
infinity-category `S`, and let `p`, a map to the nerve of the opposite of the `n`-fold product `Δⁿ`
of the simplex category, be the infinity-category with `n` compatible tensor products that comes
from `q`.  Write `N` for the classifying diagram of `S`, a complete Segal space whose objects are
the objects of `S`, and `P` for the `Γ`-object of `n`-framed bordisms, lifted to the universe of
`q`.

There is a symmetric monoidal `Γ`-object `Alg`, the Morita category of `q`, with a presentation `M`
by the composite algebras of `q`.  There are a unit `e₀` of these, whose image in `Alg` is the unit
`d`, and an equivalence `w` to `N` from the `n`-fold endomorphisms of `d` in `Alg`: it sends the
image of every `n`-fold endomorphism `γ` of `e₀` to the object of `S` that underlies `γ`.  All of
this is chosen before any algebra.  Moreover `Bord^fr_n` exists: there is a map from `P` to a
`Γ`-object that exhibits it as the symmetric monoidal `(∞, n)`-category of framed bordisms.

Let `A` be an algebra with `n` compatible multiplications in `p`.  Then `A` is an object of
`Alg⟨1⟩`: there are an equivalence `c` from `Alg⟨1⟩` to a Morita category `X` of `p` and an object
`a` of `X` that is the object given by `A`.  For every such `X`, `c` and `a`, for every map `k` from
`P` to such a `Bord^fr_n`, called `B`, and for every empty tuple `e` of bordisms, whose image `b` in
`B⟨0⟩` is a unit of `B`, there is a symmetric monoidal functor `Z₀` from `B` to the truncation of
`Alg`.  Let `Z` be the functor to `Alg` that it gives, from the extension of `B` by a constant last
direction.

* The functor `Z` sends the unit `b` to the unit `d`.
* It sends the point to `A`: the image under `c` of its value at the point is equivalent to `a`.
* Every closed framed `n`-manifold `M` has an invariant, an object `s` of `S`.  Some `n`-fold
  endomorphism of `b` is `M`, and every one that is `M` is sent to an object equivalent to `s` by
  `Z` followed by `w`.

Catalogue: qt-cor-an-e-n-algebra-determines-a-framed-extended-tqft-z-a-with-z

First proved or stated (we believe): Lurie (2009), On the Classification of Topological Field Theories [statement and sketch]; Scheimbauer (2014), Factorization homology as a fully extended topological field theory [construction, pointed target].
See more: lurie-classification-tft-cobordism-hypothesis p.89

Convention: symmetric monoidal higher categories are functors on Segal's Γ, whose units are the objects of the value at ⟨0⟩; loops are based at every unit coming from the framed bordisms; `A` is an object of Haugseng's Morita category through any equivalence; the bordisms are replaced and completed in any way. -/
theorem exists_fieldTheory_of_isDeltaAlg (n : ℕ) [NeZero n] {V C : SSet.{u + 1}}
    (q : V ⟶ NFin.{u + 1}) (hq : IsGood q) (p : C ⟶ nerve (DeltaCat.{u + 1} n)ᵒᵖ)
    (hp : IsDeltaOfSymmetric q p) :
    let N : NUpleSimplicialSpace.{u + 1} 1 :=
      (Pi.eval (fun _ : Fin 1 => SimplexCategory) 0).op ⋙
        classifyingDiagram (underlying q : SSet.{u + 1})
    let P : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} n :=
      PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u + 1, 0}
    ∃ (Alg : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1))
      (M : MoritaGammaPresentation q n Alg)
      (e₀ : ((M.algebras ⋙ underlyingSegal (n + 1)).obj (0 : ℕ)).Obj) (d : (Alg.obj (0 : ℕ)).Obj)
      (hd : ((M.toCategory.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) e₀ = d)
      (w : (nFoldLoopGamma n Alg d).obj (1 : ℕ) ⟶ N),
      HigherCat.IsSymmetricMonoidal Alg ∧ IsDwyerKanEquivalence w ∧
      (∀ γ : ((nFoldLoopGamma n (M.algebras ⋙ underlyingSegal (n + 1)) e₀).obj (1 : ℕ)).Obj,
        ∃ s : N.Obj, M.IsUnderlyingObject γ s ∧
          IsEquivalentObj N ((((nFoldLoopGammaMap n M.toCategory hd).app (1 : ℕ) ≫ w).app
            (op fun _ => ⦋0⦌)).app (op ⦋0⦌) γ) s) ∧
      (∃ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} n) (k : P ⟶ B),
        IsFramedBordismCategory k) ∧
      ∀ A : nerve (DeltaCat.{u + 1} n)ᵒᵖ ⟶ C,
        IsDeltaAlg (𝟙 (nerve (DeltaCat.{u + 1} n)ᵒᵖ)) p A →
      (∃ (X : NUpleSimplicialSpace.{u + 1} (n + 1)) (c : Alg.obj (1 : ℕ) ⟶ X) (a : X.Obj),
        IsDwyerKanEquivalence c ∧ IsAlgebraObject p X A a) ∧
      ∀ (X : NUpleSimplicialSpace.{u + 1} (n + 1)) (c : Alg.obj (1 : ℕ) ⟶ X) (a : X.Obj),
        IsDwyerKanEquivalence c → IsAlgebraObject p X A a →
      ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} n) (k : P ⟶ B),
        IsFramedBordismCategory k →
      ∀ e : (P.obj (0 : ℕ)).Obj,
        let b : (B.obj (0 : ℕ)).Obj := ((k.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) e
        ∃ (Z₀ : B ⟶ Alg ⋙ NUpleSimplicialSpace.truncation n 1)
          (Z : B ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶ Alg)
          (hb : ((Z.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) b = d),
          Z = Functor.whiskerRight Z₀ (NUpleSimplicialSpace.extensionFunctor n) ≫
            Functor.whiskerLeft Alg (NUpleSimplicialSpace.truncation.ι n) ∧
          IsEquivalentObj X
            ((c.app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
              (((Z.app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
                (((k.app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
                  (ULift.up (PBordFrGamma.point n))))) a ∧
          ∀ M : Manifold.ClosedTangentFramed (modelWithCornersEuclideanHalfSpace n),
            ∃ s : N.Obj,
              (∃ γ, PBordFrGamma.IsClosedFramedLoop k (b := b) γ M.carrier M.framing) ∧
              ∀ γ, PBordFrGamma.IsClosedFramedLoop k (b := b) γ M.carrier M.framing →
                IsEquivalentObj N ((((nFoldLoopGammaMap n Z hb).app (1 : ℕ) ≫ w).app
                  (op fun _ => ⦋0⦌)).app (op ⦋0⦌) γ) s :=
  sorry

end HigherBord
