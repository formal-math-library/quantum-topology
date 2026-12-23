import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.FramedBridge
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.Objects
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.Truncation
import Canon.Bridge.Proofs.HigherCat.Completion.Extension
import Canon.HigherCat.DwyerKan.Witnesses.SegalEquivalentObj
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FieldTheory
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Existence

/-!
# The field theory with a given value at the point

When a functor on Segal's category is a fibrant model of the Morita category, every object of a
space it is equivalent to is the value at the point of a map out of any completion of a
replacement of the framed bordisms: the object is given by some algebra, whose topological chiral
homology is such a map, and maps extend along completions of replacements.

## Main results

* `HigherBord.exists_map_point`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge

namespace HigherBord

/-- Every object of a space equivalent to a fibrant model of the Morita category is the value at
the point of a map out of a completion of a replacement of the framed bordisms. -/
theorem exists_map_point {n : ℕ} (hn : 1 ≤ n) {S : Canon.SymmetricMonoidalQuasicategory.{u + 1}}
    (hS : S.IsGood) {Alg : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1)}
    (hA : Canon.IsInjectivelyFibrant (toGammaSpace Alg))
    (hA' : ∀ m, Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace (Alg.obj m))
    (M : Canon.MoritaCategory S n) (ψ : M.category ⟶ toGammaSpace Alg)
    (hψ : Canon.IsLevelwiseWeakEquivalence ψ) {X : NUpleSimplicialSpace.{u + 1} (n + 1)}
    (hX : IsNFoldSegal X) (c : Alg.obj (1 : ℕ) ⟶ X) (hc : IsDwyerKanEquivalence c) (a : X.Obj)
    {P' B : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} n}
    (j : PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u + 1, 0} ⟶ P')
    (i : P' ⟶ B) (hj : ∀ m K, HigherCat.IsWeakEquivalence ((j.app m).app K))
    (hi : ∀ m, IsCompletion (i.app m)) :
    ∃ (Z₀ : B ⟶ Alg ⋙ NUpleSimplicialSpace.truncation n 1)
      (Z : B ⋙ NUpleSimplicialSpace.extensionFunctor n ⟶ Alg),
      Z = Functor.whiskerRight Z₀ (NUpleSimplicialSpace.extensionFunctor n) ≫
        Functor.whiskerLeft Alg (NUpleSimplicialSpace.truncation.ι n) ∧
      IsEquivalentObj X
        ((c.app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
          (((Z.app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
            (((i.app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
              (((j.app (1 : ℕ)).app (op fun _ => ⦋0⦌)).app (op ⦋0⦌)
                (ULift.up (PBordFrGamma.point n)))))) a := by
  obtain ⟨d, hd⟩ := hc.1 a
  let z : (Canon.MultiSimplex (n + 1))ᵒᵖ := op fun _ => ⦋0⦌
  let z' : (Canon.MultiSimplex n)ᵒᵖ := op fun _ => ⦋0⦌
  let o : Canon.SegalGamma := Canon.SegalGamma.mk 1
  obtain ⟨a₀, ha₀⟩ := (hψ (o, z)).bijective_mapπ₀.2 (SSet.π₀.mk d)
  obtain ⟨a₁, rfl⟩ := a₀.mk_surjective
  rw [SSet.mapπ₀_mk] at ha₀
  obtain ⟨A, hA₁⟩ := M.exists_isObjectOf a₁
  obtain ⟨D, hD⟩ := Canon.EnAlgebra.exists_restrictsTo hn A
  obtain ⟨B₁, η, hη⟩ := Canon.GammaSpace.exists_isCompletion
    (Canon.isSymmetricMonoidalNFoldSegalSpace_pBordFr n).isNFold
  obtain ⟨F, hF, -⟩ := D.exists_framedFieldTheory hS A hD M B₁ η hη
  obtain ⟨g, hg⟩ := exists_toGammaSpaceMap_eq
    ((toGammaSpaceOfGammaSpace _).hom ≫ F ≫ Functor.whiskerLeft _ ψ ≫ (truncateIso Alg).inv :
      toGammaSpace (ofGammaSpace (B₁ ⋙ SSet.uliftFunctor.{u + 1, 0})) ⟶
        toGammaSpace (Alg ⋙ NUpleSimplicialSpace.truncation n 1))
  obtain ⟨Z₀, -, hZ, -⟩ := exists_extension_of_isCompletion j i hj hi
    (isCompleteNFoldSegalSpace_truncation_obj hA')
    (isInjectivelyFibrant_toGammaSpace_truncation hA) (framedComparisonUliftThrough η ≫ g)
  refine ⟨Z₀, _, rfl, ?_⟩
  have : SSet.KanComplex (X.obj (op fun _ => ⦋0⦌)) := hX.1.kanComplex_obj 0 fun _ => ⦋0⦌
  let x := ULift.up.{u + 1} (α := B₁.Object) (Canon.GammaSpace.mapObject η (Canon.PBordFr.point n))
  let y := Canon.GammaSpace.mapObject (Canon.GammaSpace.intoAmbient F) x
  -- the value of the theory at the point, in the target
  have key : SSet.π₀.mk (((((NUpleSimplicialSpace.truncation.ι n).app (Alg.obj (1 : ℕ))).app
      z)).app (op ⦋0⦌) (((Z₀.app (1 : ℕ)).app z').app (op ⦋0⦌)
        (((i.app (1 : ℕ)).app z').app (op ⦋0⦌) (((j.app (1 : ℕ)).app z').app (op ⦋0⦌)
          (ULift.up (PBordFrGamma.point n)))))) =
      SSet.π₀.mk ((ψ.app (o, z)).app (op ⦋0⦌) y) := by
    refine (π₀_mk_app_eq _ ((hZ (1 : ℕ) z').π₀_mk_eq (ULift.up (PBordFrGamma.point n)))).trans ?_
    refine congrArg SSet.π₀.mk ?_
    have e₁ : (((framedComparisonUliftThrough η ≫ g).app (1 : ℕ)).app z').app (op ⦋0⦌)
        (ULift.up (PBordFrGamma.point n)) = ((g.app (1 : ℕ)).app z').app (op ⦋0⦌) x :=
      congrArg _ (framedComparisonUliftThrough_point η)
    refine (congrArg _ e₁).trans ?_
    have e₂ : (g.app (1 : ℕ)).app z' = (toGammaSpaceOfGammaSpace _).hom.app (o, z') ≫
        F.app (o, z') ≫ ψ.app (o, _) ≫ (truncateIso Alg).inv.app (o, z') :=
      congrArg (fun t => t.app (o, z')) hg
    rw [e₂]
    have e₃ : (truncateIso Alg).inv.app (o, z') ≫
        ((NUpleSimplicialSpace.truncation.ι n).app (Alg.obj (1 : ℕ))).app z =
        (toGammaSpace Alg).fromTruncate.app (o, z) := by
      rw [← truncateIso_hom_fromTruncate]
      exact (truncateIso Alg).inv_hom_id_app_assoc _ _
    have e₅ : ψ.app (o, _) ≫ (toGammaSpace Alg).fromTruncate.app (o, z) =
        M.category.fromTruncate.app (o, z) ≫ ψ.app (o, z) :=
      (ψ.naturality (X := (o, _)) (Y := (o, z))
        (Prod.mkHom (𝟙 o) (Canon.MultiSimplex.toSnocZero z.unop).op)).symm
    refine (congrArg (fun t => (ConcreteCategory.hom (t.app (op ⦋0⦌)))
      ((F.app (o, z')).app (op ⦋0⦌) x)) ((congrArg (ψ.app (o, _) ≫ ·) e₃).trans e₅) :)
  have hy : SSet.π₀.mk y = SSet.π₀.mk a₁ := hF.π₀_mk_eq hA₁
  have hd' := key.trans ((π₀_mk_app_eq _ hy).trans ha₀)
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (X.obj (op fun _ => ⦋0⦌))
    (π₀_mk_app_eq (c.app (op fun _ => ⦋0⦌)) hd')
  exact (isEquivalentObj_of_edge X e).trans_of_isNFoldSegal hX hd

end HigherBord
