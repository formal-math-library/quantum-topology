import Canon.Bordism.Higher.ClosedFramedManifold
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.Point
import Canon.Bordism.Higher.BordFrGamma
import Canon.HigherCat.MoritaObject
import Canon.Manifold.ClosedTangentFramed

/-!
# The field theories valued in a fibrant model of the Morita category

When a functor on Segal's category is a fibrant model of the Morita category, with maps from its
iterated loopings to a space `N`, and the closed framed manifolds are loops of every completion of
the framed bordisms, unique up to paths, every object given by an algebra is the value at the point
of a field theory that assigns an object of `N` to every closed framed manifold.

## Main results

* `HigherBord.exists_fieldTheory_of_model`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge InfinityCat

namespace HigherBord

/-- The field theories valued in a fibrant model of the Morita category. -/
theorem exists_fieldTheory_of_model {n : ℕ} [NeZero n]
    {S : Canon.SymmetricMonoidalQuasicategory.{u + 1}} (hS : S.IsGood)
    {Alg : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1)}
    (hA : Canon.IsInjectivelyFibrant (toGammaSpace Alg))
    (hA' : ∀ m, Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace (Alg.obj m))
    (M : Canon.MoritaCategory S n) (ψ : M.category ⟶ toGammaSpace Alg)
    (hψ : Canon.IsLevelwiseWeakEquivalence ψ) {C : SSet.{u + 1}}
    (p : C ⟶ nerve (DeltaCat.{u + 1} n)ᵒᵖ) (A : nerve (DeltaCat.{u + 1} n)ᵒᵖ ⟶ C)
    {N : NUpleSimplicialSpace.{u + 1} 1} [SSet.KanComplex (N.obj (op fun _ => ⦋0⦌))]
    (w : ∀ d : (Alg.obj (0 : ℕ)).Obj, (nFoldLoopGamma n Alg d).obj (1 : ℕ) ⟶ N)
    (hloop : ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} n)
      (k : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u + 1, 0} ⟶ B),
      IsFramedBordismCategory k →
      ∀ (e : NUpleSimplicialSpace.Obj.{u + 1} ((PBordFrGamma n n ⋙
          (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u + 1, 0}).obj (0 : ℕ)))
        (M : Manifold.ClosedTangentFramed (modelWithCornersEuclideanHalfSpace n)),
        let b : (B.obj (0 : ℕ)).Obj :=
          ((k.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) e
        (∃ γ, PBordFrGamma.IsClosedFramedLoop k (b := b) γ M.carrier M.framing) ∧
          ∀ γ γ', PBordFrGamma.IsClosedFramedLoop k (b := b) γ M.carrier M.framing →
            PBordFrGamma.IsClosedFramedLoop k (b := b) γ' M.carrier M.framing →
              SSet.π₀.mk γ = SSet.π₀.mk γ') :
    let P : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} n :=
      PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u + 1, 0}
    ∀ (X : NUpleSimplicialSpace.{u + 1} (n + 1)) (c : Alg.obj (1 : ℕ) ⟶ X) (a : X.Obj),
      IsDwyerKanEquivalence c → IsAlgebraObject p X A a →
    ∀ (B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} n) (k : P ⟶ B),
      IsFramedBordismCategory k →
      ∃ (Z₀ : B ⟶ Alg ⋙ NUpleSimplicialSpace.truncation n 1)
        (Z : B ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶ Alg),
        Z = Functor.whiskerRight Z₀ (NUpleSimplicialSpace.extensionFunctor n) ≫
          Functor.whiskerLeft Alg (NUpleSimplicialSpace.truncation.ι n) ∧
        IsEquivalentObj X
          ((c.app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
            (((Z.app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
              (((k.app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
                (ULift.up (PBordFrGamma.point n))))) a ∧
        ∀ e : (P.obj (0 : ℕ)).Obj,
          let b : (B.obj (0 : ℕ)).Obj :=
            ((k.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) e
          ∃ Φ : (nFoldLoopGamma n (B ⋙ NUpleSimplicialSpace.extensionFunctor n) b).obj
              (1 : ℕ) ⟶ N,
            Φ = (nFoldLoopGammaMap n Z rfl).app (1 : ℕ) ≫ w _ ∧
            ∀ M : Manifold.ClosedTangentFramed (modelWithCornersEuclideanHalfSpace n),
              ∃ s : N.Obj,
                (∃ γ, PBordFrGamma.IsClosedFramedLoop k (b := b) γ M.carrier M.framing) ∧
                ∀ γ, PBordFrGamma.IsClosedFramedLoop k (b := b) γ M.carrier M.framing →
                  IsEquivalentObj N ((Φ.app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) γ) s := by
  intro P X c a hc ha B k hk
  obtain ⟨P', j, i, rfl, hj, hi⟩ := hk
  have hX : IsNFoldSegal X := by
    obtain ⟨-, -, Y, i, ι, y, -, -, hi', -⟩ := ha
    exact hi'.2.1.1
  obtain ⟨Z₀, Z, hZ, hpt⟩ := exists_map_point (NeZero.pos n) hS hA hA' M ψ hψ hX c hc a j i hj hi
  refine ⟨Z₀, Z, hZ, hpt, fun e => ⟨_, rfl, fun M => ?_⟩⟩
  obtain ⟨⟨γ₁, h₁⟩, huniq⟩ := hloop B (j ≫ i) ⟨P', j, i, rfl, hj, hi⟩ e M
  refine ⟨((((nFoldLoopGammaMap n Z rfl).app (1 : ℕ) ≫ w _).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) γ₁),
    ⟨γ₁, h₁⟩, fun γ hγ => ?_⟩
  obtain ⟨e'⟩ := nonempty_edge_of_π₀_mk_eq (N.obj (op fun _ => ⦋0⦌))
    (π₀_mk_app_eq _ (huniq γ γ₁ hγ h₁))
  exact isEquivalentObj_of_edge N e'

end HigherBord
