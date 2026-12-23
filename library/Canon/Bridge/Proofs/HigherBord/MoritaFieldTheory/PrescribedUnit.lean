import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.Assembly
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.UnitValue
import Canon.Lemmas.HigherCat.LoopingPath

/-!
# Field theories with a prescribed unit

The field theories valued in a fibrant symmetric monoidal model of the Morita category can be
chosen so that the unit of the framed bordisms goes to a prescribed object over `⟨0⟩`. The loopings
of all of them then land in the looping of the model at this one object, so a single map out of it
assigns the values to the closed framed manifolds.

## Main results

* `HigherBord.exists_truncation_obj_eq`
* `HigherBord.exists_fieldTheory_of_unit`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge InfinityCat

namespace HigherBord

/-- Every object of a multi-simplicial space comes from an object of its truncation, whose
component contains all objects sent to the component of the given one. -/
theorem exists_truncation_obj_eq {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + 1)) (d : X.Obj) :
    ∃ d₀ : ((NUpleSimplicialSpace.truncation n 1).obj X).Obj,
      (((NUpleSimplicialSpace.truncation.ι n).app X).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) d₀ = d ∧
      ∀ x : ((NUpleSimplicialSpace.truncation n 1).obj X).Obj,
        SSet.π₀.mk ((((NUpleSimplicialSpace.truncation.ι n).app X).app
          (op fun _ => ⦋0⦌)).app (op ⦋0⦌) x) = SSet.π₀.mk d → SSet.π₀.mk x = SSet.π₀.mk d₀ := by
  let z : Fin (n + 1) → SimplexCategory := fun _ => ⦋0⦌
  let y : Fin (n + 1) → SimplexCategory := (appendZeroFunctor n 1).obj fun _ => ⦋0⦌
  have hy : y = z := funext fun j => by
    induction j using Fin.lastCases with
    | last => exact appendZeroFunctor_obj_last n _
    | cast i => exact appendZeroFunctor_obj_castSucc n _ i
  have hz : ∀ {K : Fin (n + 1) → SimplexCategory} (f g : K ⟶ z), f = g := fun f g =>
    funext fun _ => SimplexCategory.isTerminalZero.hom_ext _ _
  have hy' : ∀ {K : Fin (n + 1) → SimplexCategory} (f g : K ⟶ y), f = g := hy ▸ hz
  let c : z ⟶ y := (collapseLast n).app z
  let g : y ⟶ z := eqToHom hy
  have hι : ((NUpleSimplicialSpace.truncation.ι n).app X).app (op z) = X.map c.op := rfl
  have h₁ : X.map g.op ≫ X.map c.op = 𝟙 _ := by
    rw [← X.map_comp, ← op_comp, hz (c ≫ g) (𝟙 z), op_id, X.map_id]
  have h₂ : X.map c.op ≫ X.map g.op = 𝟙 _ := by
    rw [← X.map_comp, ← op_comp, hy' (g ≫ c) (𝟙 y), op_id, X.map_id]
  refine ⟨(X.map g.op).app (op ⦋0⦌) d,
    ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) d, fun x hx => ?_⟩
  have e : (X.map g.op).app (op ⦋0⦌) ((X.map c.op).app (op ⦋0⦌) x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⦋0⦌)) x
  exact (congrArg SSet.π₀.mk e.symm).trans (π₀_mk_app_eq (X.map g.op) hx)

/-- The field theories valued in a fibrant symmetric monoidal model of the Morita category, with
a prescribed value at the unit. -/
theorem exists_fieldTheory_of_unit {n : ℕ} [NeZero n]
    {S : Canon.SymmetricMonoidalQuasicategory.{u + 1}} (hS : S.IsGood)
    {Alg : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1)}
    (hA : Canon.IsInjectivelyFibrant (toGammaSpace Alg))
    (hA' : ∀ m, Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace (Alg.obj m))
    (hsm : HigherCat.IsSymmetricMonoidal Alg)
    (M : Canon.MoritaCategory S n) (ψ : M.category ⟶ toGammaSpace Alg)
    (hψ : Canon.IsLevelwiseWeakEquivalence ψ) {C : SSet.{u + 1}}
    (p : C ⟶ nerve (DeltaCat.{u + 1} n)ᵒᵖ) (A : nerve (DeltaCat.{u + 1} n)ᵒᵖ ⟶ C)
    {N : NUpleSimplicialSpace.{u + 1} 1} [SSet.KanComplex (N.obj (op fun _ => ⦋0⦌))]
    (d : (Alg.obj (0 : ℕ)).Obj) (w : (nFoldLoopGamma n Alg d).obj (1 : ℕ) ⟶ N)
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
    ∀ e : (P.obj (0 : ℕ)).Obj,
      let b : (B.obj (0 : ℕ)).Obj :=
        ((k.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) e
      ∃ (Z₀ : B ⟶ Alg ⋙ NUpleSimplicialSpace.truncation n 1)
        (Z : B ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶ Alg)
        (h : ((Z.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) b = d),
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
              IsEquivalentObj N
                ((((nFoldLoopGammaMap n Z h).app (1 : ℕ) ≫ w).app (op fun _ => ⦋0⦌)).app
                  (op ⦋0⦌) γ) s := by
  intro P X c a hc ha B k hk e b
  obtain ⟨P', j, i, rfl, hj, hi⟩ := hk
  have hX : IsNFoldSegal X := by
    obtain ⟨-, -, Y, i, ι, y, -, -, hi', -⟩ := ha
    exact hi'.2.1.1
  obtain ⟨Z₁, _, rfl, hpt⟩ := exists_map_point (NeZero.pos n) hS hA hA' M ψ hψ hX c hc a j i hj hi
  obtain ⟨d₀, hd₀, hd⟩ := exists_truncation_obj_eq (Alg.obj (0 : ℕ)) d
  obtain ⟨Z₀, hZ₀, hZ⟩ := exists_map_with_unit (isInjectivelyFibrant_toGammaSpace_truncation hA) Z₁
    b d₀ (hd _ (hsm.π₀_mk_obj_zero_eq _ d))
  let Z := Functor.whiskerRight Z₀ (NUpleSimplicialSpace.extensionFunctor n) ≫
    Functor.whiskerLeft Alg (NUpleSimplicialSpace.truncation.ι n)
  have h : ((Z.app (0 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) b = d :=
    (congrArg _ hZ₀).trans hd₀
  refine ⟨Z₀, Z, h, rfl, ?_, fun M => ?_⟩
  · have : SSet.KanComplex (X.obj (op fun _ => ⦋0⦌)) := hX.1.kanComplex_obj 0 fun _ => ⦋0⦌
    obtain ⟨ε⟩ := nonempty_edge_of_π₀_mk_eq (X.obj (op fun _ => ⦋0⦌))
      (π₀_mk_app_eq (c.app (op fun _ => ⦋0⦌))
        (π₀_mk_app_eq (((NUpleSimplicialSpace.truncation.ι n).app (Alg.obj (1 : ℕ))).app
          (op fun _ => ⦋0⦌)) (hZ (1 : ℕ) (op fun _ => ⦋0⦌) _)))
    exact (isEquivalentObj_of_edge X ε).trans_of_isNFoldSegal hX hpt
  · obtain ⟨⟨γ₁, h₁⟩, huniq⟩ := hloop B (j ≫ i) ⟨P', j, i, rfl, hj, hi⟩ e M
    refine ⟨(((nFoldLoopGammaMap n Z h).app (1 : ℕ) ≫ w).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌) γ₁,
      ⟨γ₁, h₁⟩, fun γ hγ => ?_⟩
    obtain ⟨e'⟩ := nonempty_edge_of_π₀_mk_eq (N.obj (op fun _ => ⦋0⦌))
      (π₀_mk_app_eq _ (huniq γ γ₁ hγ h₁))
    exact isEquivalentObj_of_edge N e'

end HigherBord
