import Canon.Bordism.Higher.MoritaFieldTheory.Statements
import Canon.Bridge.Proofs.HigherBord.FramedLoops.Invariant
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.AlgebraObject
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.GammaLink
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.Model
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.PrescribedUnit
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.Target
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.UnitLoops
import Canon.Bridge.Proofs.HigherCat.Morita.GammaFamily
import Canon.Bridge.Proofs.HigherCat.Morita.RectifiedUple
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.RelativeTensor
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Straightened
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.Underlying
import Canon.Bridge.Proofs.InfinityCat.Rectification.DeltaSpan
import Canon.Bridge.Proofs.InfinityCat.Rectification.ElementsEquivalence
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Good
import Canon.Lemmas.HigherCat.AlgGammaUnique
import Canon.Lemmas.HigherCat.UnderlyingSegalIdempotent
import Canon.Lemmas.InfinityCat.CutAxis

/-!
# The framed field theory of an algebra: proof

The Morita `Γ`-object of a good symmetric monoidal infinity-category is completed and made
fibrant.  It is linked to the Morita category of the rectified symmetric monoidal quasicategory,
so that chiral homology gives a field theory for each of its objects, and its iterated loopings
are the classifying diagram of the infinity-category, by the objects underlying composite algebras.
An algebra is one of these objects, and a closed framed manifold is a loop of the framed bordisms,
unique up to paths.

## Main results

* `HigherBord.exists_fieldTheory_of_isDeltaAlg_proved`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge InfinityCat

namespace HigherBord

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver in
/-- The framed field theory of an algebra with compatible multiplications.

Route: the source deduces the corollary from Claim 4.1.14 (every object of the Morita category
is fully dualizable once the top noninvertible morphisms are discarded) and the cobordism
hypothesis.  Departure: neither is used; as Scheimbauer does, the field theory is built directly
as topological chiral homology, with the given value at the point
(`HigherBord.exists_map_point`), and moved to the given value at the unit
(`HigherBord.exists_fieldTheory_of_unit`).  The Morita `Γ`-object with its presentation, and the
equivalence from the endomorphisms of its unit to the infinity-category:
`HigherBord.exists_moritaGammaPresentation_loops`.  The algebra as one of its objects:
`InfinityCat.isComposite_overProj_zero_comp` and `HigherBord.exists_isAlgebraObject_of_link`, over
the rectification `InfinityCat.Rectification.symmetricMonoidal`, good by
`InfinityCat.IsGood.isGood_straighten`.  Closed framed manifolds as loops:
`HigherBord.exists_unique_isClosedFramedLoop_of_isFramedBordismCategory`. -/
theorem exists_fieldTheory_of_isDeltaAlg_proved (n : ℕ) [NeZero n] {V C : SSet.{u + 1}}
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
                  (op fun _ => ⦋0⦌)).app (op ⦋0⦌) γ) s := by
  intro N P
  have hS := hq.isGood_straighten
  have hsym := hq.isSymmetricMonoidal
  have hpm : IsDeltaMonoidal n p := hp.isDeltaMonoidal hsym
  have := hp.innerFibration hsym
  have hgoodp := hq.forall_hasGoodRelativeTensorProducts hp
  have hn : 1 ≤ n := NeZero.one_le
  obtain ⟨Alg, M, e₀, d, hd, w, hsm, hfib, hcpl, sY, hw, hobj⟩ :=
    exists_moritaGammaPresentation_loops n hq
  have hY : IsAlgGamma q n M.algebras := ⟨M.toMaps, M.isAlgEmbedding⟩
  obtain ⟨Mc, ψ, hψ⟩ :=
    MoritaFieldTheory.exists_moritaCategory_equivalence hS sY
      (eqvGen_toGammaSpace_moritaGamma hq hY)
      (fun m => isWeakEquivalence_underlyingSegal_map_counit_app (n + 1) (M.algebras.obj m) fun K =>
        (sY m).kanComplex_obj 0 K.unop) M.toCategory M.isCompletion hfib
  refine ⟨Alg, M, e₀, d, hd, w, hsm, hw, hobj, ?_, fun A hA => ⟨?_, ?_⟩⟩
  · obtain ⟨P', B, j, i, hj, hi⟩ := exists_isCompletion_pBordFrGamma_ulift.{u + 1} n
    exact ⟨B, j ≫ i, P', j, i, rfl, hj, hi⟩
  · obtain ⟨Y', hY', sY', -, hlink⟩ := exists_isAlgGamma_of_comparison hsym
      (Rectification.isCategoricalEquivalence_gammaToRelative hsym.isCoCartesianFibration n) hp
      hgoodp hn
    obtain ⟨θ⟩ := hY.exists_natIso hY'
    obtain ⟨E, φ, χ, hbase, tφ, tχ⟩ :=
      Rectification.exists_straighten_span hpm.isCoCartesianFibration
    let j₀ : Fin n := ⟨0, hn⟩
    have hr : IsUnderlyingMonoidal p j₀ (Limits.pullback.snd p (NDelta.incl.{u + 1} j₀)) :=
      ⟨hpm, _, IsPullback.of_hasPullback p _⟩
    obtain ⟨huple, -, Y₀, hY₀, -⟩ :=
      exists_isAlgUple_isNUpleSegal_of_straighten_span hpm hn hbase tφ tχ
        (fun j _ _ h => hasGoodRelativeTensorProducts_iff_hasBarColimits _ j h) _ _ hr
        (hgoodp _ _ _ hr)
    have hbase' := hbase.trans (comp_reindexIso_inv_diagramBase _ χ).symm
    have tχ' := rlp_comp_reindexIso_inv _ tχ
    have : ∀ c,
        SSet.Quasicategory (((DeltaN.lift.{u + 1} n).op ⋙ Rectification.straighten p).obj c) :=
      (Rectification.enMonoidal hpm).isQuasicategory
    have : IsDeltaMonoidal n
        (diagramBase ((DeltaN.lift.{u + 1} n).op ⋙ Rectification.straighten p)) :=
      isDeltaMonoidal_diagramBase (Rectification.enMonoidal hpm)
    have hA₀ := isComposite_overProj_zero_comp hbase' tφ tχ'
      (hq.forall_hasGoodRelativeTensorProducts_of_span hp hbase' tφ tχ') hA
    exact exists_isAlgebraObject_of_link p hgoodp hY₀ (huple _ hY₀) (M.toCategory.app (1 : ℕ))
      (M.isCompletion _) (.trans _ _ _ (.rel _ _ ⟨fun K => (sY _).kanComplex_obj 0 K.unop,
        fun K => (sY' _).kanComplex_obj 0 K.unop, θ.hom.app (1 : ℕ),
        fun K => isWeakEquivalence_of_isIso _⟩) (hlink _ hY₀)) hA₀
  · have : SSet.KanComplex (N.obj (op fun _ => ⦋0⦌)) :=
      Rectification.kanComplex_underlying_classifyingDiagram hsym _
    exact exists_fieldTheory_of_unit hS hfib hcpl hsm Mc ψ hψ p A d w
      fun B k hk e M => exists_unique_isClosedFramedLoop_of_isFramedBordismCategory k hk e M

end HigherBord
