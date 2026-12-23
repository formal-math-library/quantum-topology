import Canon.Bordism.Higher.ChiralFieldTheory.Statements
import Canon.Bridge.Proofs.FactorizationHomology.IteratedExistence.DeltaExistence
import Canon.Bridge.Proofs.FactorizationHomology.Properties.Assembly
import Canon.Bridge.Proofs.HigherBord.ChiralFieldTheory.ChiralFamily
import Canon.Bridge.Proofs.HigherBord.ChiralFieldTheory.Homotopy
import Canon.Bridge.Proofs.HigherBord.ChiralFieldTheory.PointClause
import Canon.Bridge.Proofs.HigherBord.ChiralFieldTheory.Value
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.FramedBridge

/-!
# The framed field theory of topological chiral homology: proof

Topological chiral homology is a functor on families of framed manifolds. Its algebra over little
discs gives a map from the framed bordisms to composite algebras, formed by the chiral homology of
the pieces of the bordisms; followed by the map to the Morita category it extends to a symmetric
monoidal functor on the completion of the bordisms.

## Main results

* `HigherBord.exists_chiralFieldTheory_of_isDeltaAlg_proved`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat InfinityCat FactorizationHomology

namespace HigherBord

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver in
/-- Topological chiral homology extends to a field theory on framed bordisms.

Route: the source sketches the proof. Functoriality in open inclusions and tensor products for
disjoint unions: `FactorizationHomology.CubeCollage.exists_isChiralHomologyFunctor`. The actions
of disks and collars on the homology of a manifold and the gluing of the bimodules:
`Canon.DiscAlgebra.exists_chiralHomologyFibration`. The bimodules as composite algebras formed by
the pieces: `HigherBord.exists_moritaTarget_chiralFamily` and
`HigherBord.exists_discAlgebra_isChiralValue`. The point: the source's `∫_M A ≃ A` is
`HigherBord.exists_algebra_of_isChiralValue_point`. Algebras with compatible multiplications come
from algebras over little cubes:
`FactorizationHomology.Iterated.exists_isIteratedAlgebraOf_of_isDeltaAlg`. Departure: the map out
of the bordisms is built on a replacement by cuts with collars, over algebras on little discs and
the rectification of `q`, and its composite with the map to the Morita category is then extended
along completion. -/
theorem exists_chiralFieldTheory_of_isDeltaAlg_proved (n : ℕ) {V C : SSet.{u + 1}}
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
                ((ψ ≫ Functor.whiskerRight M.toCategory τ).app m).app K := by
  have hm := hq.isSymmetricMonoidal
  obtain ⟨Alg, hsm, hfib, hcpl, M, hM⟩ := exists_moritaTarget_chiralFamily hq ht
  obtain ⟨P', B, j, i, hj, hi⟩ := exists_isCompletion_pBordFrGamma_ulift.{u + 1} n
  refine ⟨Alg, hsm, M, ⟨B, j ≫ i, P', j, i, rfl, hj, hi⟩,
    fun hn A hA => Iterated.exists_isIteratedAlgebraOf_of_isDeltaAlg hq ht hn hA,
    fun 𝔸 h𝔸 => ⟨CubeCollage.exists_isChiralHomologyFunctor hq h𝔸, fun F hF hFA => ?_⟩⟩
  obtain ⟨D, hD⟩ := exists_discAlgebra_isChiralValue hq ht hF hFA
  obtain ⟨R, π, ψ, hπ, hv⟩ := hM D
  have hw : ∀ m K, HigherCat.IsWeakEquivalence ((π.app m).app K) := fun m K =>
    (HigherCat.Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.of_rlp (hπ m K))
  have hval := fun (K : Fin (n + 1) → SimplexCategory)
      (r : ((R.obj (1 : ℕ)).obj (op fun d : Fin n => K d.castSucc)) _⦋0⦌) =>
    have ⟨c, 𝒜, L, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hv K r
    (⟨𝒜, h₂, hD K _ c 𝒜 L h₁ h₂ h₃ h₄ h₅, h₆⟩ :
      ∃ 𝒜 : NDelta.over.{u + 1} (fun d => K d.castSucc) ⟶ C,
        DeltaAlg.IsComposite p (fun d => K d.castSucc) 𝒜 ∧
        PBordFrGamma.IsChiralHomologyBimodule (K := fun d => K d.castSucc) q p t 𝔸 F n
          (((π.app (1 : ℕ)).app (op fun d : Fin n => K d.castSucc)).app (op ⦋0⦌) r).down 𝒜 ∧
        M.IsGivenBy (K := K)
          (((ψ.app (1 : ℕ)).app (op fun d : Fin n => K d.castSucc)).app (op ⦋0⦌) r) (𝒜 ≫ t))
  refine ⟨R, π, ψ, fun m K => ⟨hw m K, Canon.surjective_app_zero_of_rlp (hπ m K)⟩, hval,
    fun r hr => ?_, fun B k hk => ?_⟩
  · obtain ⟨𝒜, hcomp, hA, hcell⟩ := hval (fun _ => ⦋0⦌) r
    have : SSet.InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) :=
      hm.isCoCartesianFibration.1
    have : SSet.Quasicategory V :=
      SSet.quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
    have hp : IsDeltaOfSymmetric q p := ⟨t, ht⟩
    have := hp.innerFibration hm
    have : SSet.Quasicategory C := quasicategory_of_innerFibration_nDelta p
    have h₀ : PBordFrGamma.IsChiralHomologyBimodule (K := fun _ => ⦋0⦌) q p t 𝔸 F 0
        (PBordFrGamma.point n) 𝒜 :=
      ⟨Nat.zero_le n, isProductWithDisk_point_zero, (congrArg ULift.down hr ▸ hA).2.2⟩
    obtain ⟨A, hit, hA₀⟩ := exists_algebra_of_isChiralValue_point h𝔸 h₀
    exact ⟨A, 𝒜, hit, hA₀, hcomp, h₀, hcell⟩
  · obtain ⟨P', j, i, rfl, hj, hi⟩ := hk
    have hT := HigherCat.Bridge.isInjectivelyFibrant_toGammaSpace_truncation hfib
    obtain ⟨Z, hZ, -, -⟩ := HigherCat.Bridge.exists_extension_of_isCompletion (π ≫ j) i
      (fun m K => (hw m K).comp (hj m K)) hi
      (HigherCat.Bridge.isCompleteNFoldSegalSpace_truncation_obj hcpl) hT
      (ψ ≫ Functor.whiskerRight M.toCategory (NUpleSimplicialSpace.truncation n 1))
    exact ⟨Z, HigherCat.Bridge.exists_naturalHomotopy hT
      ((congrArg (fun f => SSet.π₀.mk (Canon.mapSpace.ofHom (HigherCat.Bridge.toGammaSpaceMap f)))
        (by simp only [Category.assoc])).trans hZ)⟩

end HigherBord
