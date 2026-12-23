import Canon.Bridge.Proofs.HigherBord.ChiralFieldTheory.CellLink
import Canon.Bridge.Proofs.HigherBord.ChiralFieldTheory.ChainSection
import Canon.Bridge.Proofs.HigherBord.ChiralFieldTheory.Evaluation
import Canon.Bridge.Proofs.HigherBord.ChiralFieldTheory.FibredFamily
import Canon.Bridge.Proofs.HigherBord.ChiralFieldTheory.FoldLift
import Canon.Bridge.Proofs.HigherBord.ChiralFieldTheory.GammaSpan
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.FramedBridge
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.GammaTarget
import Canon.Bridge.Proofs.HigherBord.MoritaFieldTheory.Truncation
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.RelativeTensor
import Canon.HigherCat.MoritaGammaCell
import Canon.Lemmas.CobordismProgram.SequentialWeakEquivalence
import Canon.Lemmas.InfinityCat.EquivalentOver
import Canon.Lemmas.InfinityCat.NerveInnerFibration

/-!
# The map from framed bordisms to composite algebras given by chiral homology

For a good symmetric monoidal infinity-category there is a fibrant symmetric monoidal Morita
category with a presentation, such that chiral homology with coefficients in an algebra over little
discs is a map, from a functor with a trivial fibration onto the framed bordisms, to the fold Segal
spaces underlying the composite algebras.

## Main results

* `HigherBord.exists_chiralFamily`
* `HigherBord.exists_moritaTarget_chiralFamily`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.Bridge InfinityCat
open HigherCat.NUpleSimplicialSpace (truncation)
open InfinityCat.Rectification (symmetricMonoidal gammaToPower gammaToRelative gammaSections
  gammaIndex alongToTotal gammaToPower_proj gammaToRelative_diagramBase)

namespace InfinityCat

/-- Maps equivalent over a base are equivalent over a further image of it when the composite map
to that image is an inner fibration. -/
theorem AreNaturallyEquivalentOver.comp_base {K X S T : SSet.{u}} {q : X ⟶ S} {f g : K ⟶ X}
    (h : AreNaturallyEquivalentOver q f g) (r : S ⟶ T) [SSet.InnerFibration (q ≫ r)] :
    AreNaturallyEquivalentOver (q ≫ r) f g := by
  obtain ⟨H, h₀, h₁, hq, hH⟩ := h.exists_invertibleTransformation
  exact areNaturallyEquivalentOver_of_transformation H h₀ h₁
    (by rw [← Category.assoc, hq, Category.assoc, Category.assoc]) hH

end InfinityCat

namespace HigherCat.Bridge

open scoped SSet.modelCategoryQuillen in
/-- The source of a trivial fibration onto a Kan complex is a Kan complex. -/
theorem kanComplex_of_rlp {X Y : SSet.{u}} [SSet.KanComplex Y] {p : X ⟶ Y}
    (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) : SSet.KanComplex X := by
  have : HomotopicalAlgebra.Fibration p := (SSet.modelCategoryQuillen.fibration_iff _).2
    (MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ hp)
  exact CobordismProgram.kanComplex_of_fibration p

end HigherCat.Bridge

namespace HigherBord

variable {n : ℕ} {V C : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}}
  {p : C ⟶ NDelta.{u + 1} n} {t : C ⟶ V}

/-- Chiral homology as a map to the fold Segal spaces underlying composite algebras, for a span of
levelwise weak equivalences between these and the composite algebras of the model. -/
theorem exists_chiralFamily {S : Canon.SymmetricMonoidalQuasicategory.{u + 1}} (hS : S.IsGood)
    {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1)} {Z : Canon.GammaSpace.{u + 1} (n + 1)}
    (χ₁ : Z ⟶ toGammaSpace Y) (χ₂ : Z ⟶ S.moritaGamma n) (kZ : ∀ j, SSet.KanComplex (Z.obj j))
    (kM : ∀ j, SSet.KanComplex ((S.moritaGamma n).obj j))
    (w₂ : Canon.IsLevelwiseWeakEquivalence χ₂) (D : Canon.DiscAlgebra n S) :
    ∃ (R : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} n)
      (π : R ⟶ PBordFrGamma n n ⋙ (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u + 1, 0})
      (ψ : R ⟶ (Y ⋙ underlyingSegal (n + 1)) ⋙ truncation n 1),
      (∀ m K, (MorphismProperty.monomorphisms SSet.{u + 1}).rlp ((π.app m).app K)) ∧
      ∀ (K : Fin (n + 1) → SimplexCategory)
        (r : ((R.obj (1 : ℕ)).obj (op ((initFunctor n).obj K))) _⦋0⦌),
        ∃ (c : ((S.moritaGamma n).obj (Canon.SegalGamma.mk 1, op K)) _⦋0⦌)
          (w : (Z.obj (Canon.SegalGamma.mk 1, op K)) _⦋0⦌),
          D.IsChiralHomologyOfBordism K
            ((((framedComparison n).app (1 : ℕ)).app (op ((initFunctor n).obj K))).app (op ⦋0⦌)
              (((π.app (1 : ℕ)).app (op ((initFunctor n).obj K))).app (op ⦋0⦌) r).down) c ∧
          SSet.π₀.mk ((χ₂.app (Canon.SegalGamma.mk 1, op K)).app (op ⦋0⦌) w) = SSet.π₀.mk c ∧
          SSet.π₀.mk ((((underlyingSegalCounit (n + 1)).app (Y.obj (1 : ℕ))).app (op K)).app _
            ((((NUpleSimplicialSpace.truncation.ι n).app
              ((Y ⋙ underlyingSegal (n + 1)).obj (1 : ℕ))).app (op K)).app (op ⦋0⦌)
                (((ψ.app (1 : ℕ)).app (op ((initFunctor n).obj K))).app (op ⦋0⦌) r))) =
            SSet.π₀.mk ((χ₁.app (Canon.SegalGamma.mk 1, op K)).app (op ⦋0⦌) w) := by
  let G := S.moritaGamma n
  let o : Canon.SegalGamma := Canon.SegalGamma.mk 1
  obtain ⟨P₀, β, T, hβ, hD⟩ := D.exists_chiralHomologyFibration hS
  have hQ : ∀ m, (Canon.GammaSpace.level (Canon.PBordFr n ⋙ SSet.uliftFunctor.{u + 1, 0})
      m).IsNFoldSegalSpace :=
    fun m => ((Canon.isSymmetricMonoidalNFoldSegalSpace_pBordFr n).isNFold m).uliftFunctor
  have kP₀ : ∀ j, SSet.KanComplex (P₀.obj j) := fun j =>
    have : SSet.KanComplex ((Canon.PBordFr n ⋙ SSet.uliftFunctor.{u + 1, 0}).obj j) :=
      (hQ j.1.card).isKan j.2
    kanComplex_of_rlp (hβ j)
  obtain ⟨P₁, ρ₁, g₁, kP₁, hρ₁, hg₁⟩ := exists_pathLift (X := Z.truncate) (X' := G.truncate) T
    (Functor.whiskerLeft _ χ₂) kP₀ (fun _ => kZ _) (fun _ => kM _)
    fun _ => (isWeakEquivalence_iff _).1 (w₂ _)
  obtain ⟨k, hk⟩ := exists_toGammaSpaceMap_eq ((toGammaSpaceOfGammaSpace P₁).hom ≫ g₁ ≫
    (Functor.whiskerLeft _ χ₁ : Z.truncate ⟶ (toGammaSpace Y).truncate) ≫ (truncateIso Y).inv :
      toGammaSpace (ofGammaSpace P₁) ⟶ toGammaSpace (Y ⋙ truncation n 1))
  let ν : ofGammaSpace P₁ ⟶ ofGammaSpace (Canon.PBordFr n ⋙ SSet.uliftFunctor.{u + 1, 0}) :=
    Functor.whiskerLeft toCanonGamma (Functor.curry.map (ρ₁ ≫ β))
  have hν : ∀ m K, (MorphismProperty.monomorphisms SSet.{u + 1}).rlp ((ν.app m).app K) :=
    fun m K => MorphismProperty.comp_mem _ _ _ (hρ₁ (Canon.SegalGamma.mk m, K))
      (hβ (Canon.SegalGamma.mk m, K))
  obtain ⟨R₂, ρ₂, ψ₂, hρ₂, hψ₂⟩ := exists_foldLift (R := ofGammaSpace P₁)
    (fun m => (isNFoldSegal_iff_of_levelwise (ν.app m) (fun K => kP₁ _) (fun K => (hQ m).isKan K)
      fun K => (isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.of_rlp (hν m K))).2
        (isNFoldSegal_of_canon (hQ m))) (fun _ _ => kP₁ _) k
  obtain ⟨R, π, g, hg, hπ⟩ := exists_baseChange_gamma (ρ₂ ≫ ν) (framedComparisonUlift.{u + 1} n)
    fun m K => MorphismProperty.comp_mem _ _ _ (hρ₂ m K) (hν m K)
  refine ⟨R, π, g ≫ ψ₂, hπ, fun K r => ?_⟩
  let I := (initFunctor n).obj K
  let r₂ := ((g.app (1 : ℕ)).app (op I)).app (op ⦋0⦌) r
  let p₁ : (P₁.obj (o, op I)) _⦋0⦌ := ((ρ₂.app (1 : ℕ)).app (op I)).app (op ⦋0⦌) r₂
  let p₀ : (P₀.obj (o, op I)) _⦋0⦌ := (ρ₁.app (o, op I)).app (op ⦋0⦌) p₁
  let c : (G.obj (o, op K)) _⦋0⦌ :=
    ((Canon.GammaSpace.intoAmbient T).app (o, op K)).app (op ⦋0⦌) p₀
  let wZ : (Z.obj (o, op K)) _⦋0⦌ :=
    ((Canon.GammaSpace.intoAmbient g₁).app (o, op K)).app (op ⦋0⦌) p₁
  have hr : (β.app (o, op I)).app (op ⦋0⦌) p₀ =
      ((((framedComparisonUlift.{u + 1} n).app (1 : ℕ)).app (op I)).app (op ⦋0⦌)
        (((π.app (1 : ℕ)).app (op I)).app (op ⦋0⦌) r)) :=
    congrArg (fun f => ((f.app (1 : ℕ)).app (op I)).app (op ⦋0⦌) r) hg
  have hwZ : SSet.π₀.mk ((χ₂.app (o, op K)).app (op ⦋0⦌) wZ) = SSet.π₀.mk c := by
    refine Eq.trans ?_ (π₀_mk_app_eq (G.fromTruncate.app (o, op K)) (hg₁ (o, op I) p₁))
    exact congrArg (fun f => SSet.π₀.mk (f.app (op ⦋0⦌) ((g₁.app (o, op I)).app (op ⦋0⦌) p₁)))
      (χ₂.naturality (X := (o, _)) (Y := (o, op K))
        (Prod.mkHom (𝟙 o) (Canon.MultiSimplex.toSnocZero K).op))
  refine ⟨c, wZ, (congrArg (fun b => D.IsChiralHomologyOfBordism K b c)
    (congrArg ULift.down hr)).mp (hD K p₀), hwZ, (hψ₂ (1 : ℕ) K r₂).trans (congrArg SSet.π₀.mk ?_)⟩
  have e₂ : (k.app (1 : ℕ)).app (op I) = g₁.app (o, op I) ≫ χ₁.app (o, _) ≫
      (truncateIso Y).inv.app (o, op I) :=
    (congrArg (fun f => f.app (o, op I)) hk).trans (Category.id_comp _)
  have e₃ : (truncateIso Y).inv.app (o, op I) ≫
      ((NUpleSimplicialSpace.truncation.ι n).app (Y.obj (1 : ℕ))).app (op K) =
      (toGammaSpace Y).fromTruncate.app (o, op K) := by
    rw [← truncateIso_hom_fromTruncate]
    exact (truncateIso Y).inv_hom_id_app_assoc _ _
  have e₄ : χ₁.app (o, _) ≫ (toGammaSpace Y).fromTruncate.app (o, op K) =
      Z.fromTruncate.app (o, op K) ≫ χ₁.app (o, op K) :=
    (χ₁.naturality (X := (o, _)) (Y := (o, op K))
      (Prod.mkHom (𝟙 o) (Canon.MultiSimplex.toSnocZero K).op)).symm
  refine (congrArg (fun f => (((NUpleSimplicialSpace.truncation.ι n).app
    (Y.obj (1 : ℕ))).app (op K)).app (op ⦋0⦌) (f.app (op ⦋0⦌) p₁)) e₂).trans ?_
  exact congrArg (fun f => f.app (op ⦋0⦌) ((g₁.app (o, op I)).app (op ⦋0⦌) p₁))
    ((congrArg (χ₁.app (o, _) ≫ ·) e₃).trans e₄)

/-- The Morita target and the map to it from the framed bordisms given by chiral homology. -/
theorem exists_moritaTarget_chiralFamily (hq : IsGood q) (ht : IsCutPullback q p t) :
    ∃ Alg : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} (n + 1),
      HigherCat.IsSymmetricMonoidal Alg ∧ Canon.IsInjectivelyFibrant (toGammaSpace Alg) ∧
      (∀ m, Canon.MultiSimplicialSpace.IsCompleteNFoldSegalSpace (Alg.obj m)) ∧
      ∃ M : MoritaGammaPresentation q n Alg,
        ∀ D : Canon.DiscAlgebra n (symmetricMonoidal hq.isSymmetricMonoidal),
          ∃ (R : SegalGamma ⥤ NUpleSimplicialSpace.{u + 1} n)
            (π : R ⟶ PBordFrGamma n n ⋙
              (Functor.whiskeringRight _ _ _).obj SSet.uliftFunctor.{u + 1, 0})
            (ψ : R ⟶ (M.algebras ⋙ underlyingSegal (n + 1)) ⋙ truncation n 1),
            (∀ m K, (MorphismProperty.monomorphisms SSet.{u + 1}).rlp ((π.app m).app K)) ∧
            ∀ (K : Fin (n + 1) → SimplexCategory)
              (r : ((R.obj (1 : ℕ)).obj (op fun d : Fin n => K d.castSucc)) _⦋0⦌),
              ∃ (c : (((symmetricMonoidal hq.isSymmetricMonoidal).moritaGamma n).obj
                  (Canon.SegalGamma.mk 1, op K)) _⦋0⦌)
                (𝒜 : NDelta.over.{u + 1} ((initFunctor n).obj K) ⟶ C)
                (L : NDelta.over.{u + 1} ((initFunctor n).obj K) ⟶
                  (gammaSections q n).obj (1 : ℕ)),
                D.IsChiralHomologyOfBordism K
                  ((((framedComparison n).app (1 : ℕ)).app (op fun d : Fin n => K d.castSucc)).app
                    (op ⦋0⦌) (((π.app (1 : ℕ)).app (op fun d : Fin n => K d.castSucc)).app
                      (op ⦋0⦌) r).down) c ∧
                DeltaAlg.IsComposite p ((initFunctor n).obj K) 𝒜 ∧
                L ≫ gammaSections.proj q n (1 : ℕ) =
                  NDelta.overProj.{u + 1} ((initFunctor n).obj K) ∧
                AreNaturallyEquivalentOver q (𝒜 ≫ t)
                  (L ≫ alongToTotal q ((gammaIndex.{u + 1} n).obj (1 : ℕ))) ∧
                AreNaturallyEquivalentOver
                  (diagramBase (((symmetricMonoidal hq.isSymmetricMonoidal).gridDiagram n).obj
                    (Canon.SegalGamma.mk 1)))
                  (L ≫ (gammaToRelative q n).app (1 : ℕ) ≫ Canon.RelativeNerve.mapNat
                    ((gridDiagramIso hq.isSymmetricMonoidal n).hom.app (Canon.SegalGamma.mk 1)))
                  ((overChainIso ((initFunctor n).obj K)).hom ≫
                    (Canon.RelativeNerve.sectionEquiv (c.1.atVertex 0 0)).1) ∧
                M.IsGivenBy (K := K)
                  (((ψ.app (1 : ℕ)).app (op fun d : Fin n => K d.castSucc)).app (op ⦋0⦌) r)
                  (𝒜 ≫ t) := by
  have hm := hq.isSymmetricMonoidal
  have hS := hq.isGood_straighten
  let S := symmetricMonoidal hm
  let o : Canon.SegalGamma := Canon.SegalGamma.mk 1
  obtain ⟨h, hmap, sY, hprod, Z, χ₁, χ₂, kZ, -, kM, w₁, w₂, hchain⟩ := exists_gammaSpan hq n
  let Y := predFamily (X := deltaPowerFunctor q n) (π := fun m => deltaPower.proj q n m)
    (fun f => deltaPowerMap_proj q n f) h hmap
  obtain ⟨Alg, i, hi, hsm, -, hfib, hcpl⟩ := exists_fibrant_isMoritaGamma hm
    (fun D r => hq.hasGoodRelativeTensorProducts)
    (isAlgGamma_predFamily q h hmap) sY hprod
  let M : MoritaGammaPresentation q n Alg :=
    { algebras := Y
      toMaps := predFamilyIncl _ _ _ ≫ imageTrans (F₂ := MonoidalClosed.internalHom.flip.obj V)
        (algAmbient n) (fun j => (deltaPower q n j).ι) fun f => deltaPowerMap_ι q n f
      toCategory := i
      isSymmetricMonoidal := hm
      hasGoodRelativeTensorProducts := fun D r => hq.hasGoodRelativeTensorProducts
      isAlgEmbedding := fun m K => mono_and_range_predUpleIncl_comp (deltaPower q n m).ι (h m) K
      isCompletion := hi }
  obtain ⟨e, hep, hrlp, het, hev⟩ :=
    InfinityCat.Rectification.exists_evaluation_deltaPower_one hm.isCoCartesianFibration ht
  refine ⟨Alg, hsm, hfib, hcpl, M, fun D => ?_⟩
  obtain ⟨R, π, ψ, hπ, hψ⟩ := exists_chiralFamily hS χ₁ χ₂ kZ kM w₂ D
  refine ⟨R, π, ψ, hπ, fun K r => ?_⟩
  obtain ⟨c, wZ, hDc, hwZ, hy'⟩ := hψ K r
  let I := (initFunctor n).obj K
  let y := (((NUpleSimplicialSpace.truncation.ι n).app
    ((Y ⋙ underlyingSegal (n + 1)).obj (1 : ℕ))).app (op K)).app (op ⦋0⦌)
      (((ψ.app (1 : ℕ)).app (op I)).app (op ⦋0⦌) r)
  let y' := (((underlyingSegalCounit (n + 1)).app (predUple (h (1 : ℕ)))).app (op K)).app (op ⦋0⦌) y
  have hp : IsDeltaOfSymmetric q p := ⟨t, ht⟩
  have := hp.innerFibration hm
  have : SSet.InnerFibration (deltaPower.proj q n (1 : ℕ)) :=
    innerFibration_deltaPower_proj hm _
  obtain ⟨l, hl₁, hl₂⟩ := hchain K wZ
  let z := ((predUpleIncl (h (1 : ℕ))).app (op K)).app (op ⦋0⦌) y'
  let M₀ : NDelta.over.{u + 1} I ⟶ (deltaPower q n (1 : ℕ) : SSet.{u + 1}) := chainVertex z 0
  let L : NDelta.over.{u + 1} I ⟶ (gammaSections q n).obj (1 : ℕ) := chainVertex l 0
  obtain ⟨-, hMc⟩ := chainVertex_predIncl_mem (p := deltaPower.proj q n (1 : ℕ))
    (P := DeltaAlg.IsComposite (deltaPower.proj q n (1 : ℕ))) y' 0
  have hL : L ≫ (gammaToPower q n).app (1 : ℕ) =
      chainVertex (((predUpleIncl (h (1 : ℕ))).app (op K)).app _ ((χ₁.app (o, op K)).app _ wZ)) 0 :=
    (chainVertex_map _ l 0).symm.trans (congrArg (chainVertex · 0) hl₁)
  have qE : SSet.Quasicategory (deltaPower q n (1 : ℕ) : SSet.{u + 1}) :=
    quasicategory_of_innerFibration_nDelta (deltaPower.proj q n (1 : ℕ))
  have : SSet.InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) := hm.isCoCartesianFibration.1
  have : SSet.Quasicategory V :=
    SSet.quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  refine ⟨c, M₀ ≫ e, L, hDc, ?_, ?_, ?_, ?_, ?_⟩
  · exact (DeltaAlg.isComposite_comp_iff_of_rlp hrlp p I M₀).1
      ((congrArg (fun g => DeltaAlg.IsComposite g I M₀) hep).mpr hMc)
  · exact (congrArg (L ≫ ·) (gammaToPower_proj q n (1 : ℕ)).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hL).trans
        (chainVertex_predIncl_mem (p := deltaPower.proj q n (1 : ℕ))
          (P := DeltaAlg.IsComposite (deltaPower.proj q n (1 : ℕ)))
          ((χ₁.app (o, op K)).app _ wZ) 0).1))
  · have hbase : (e ≫ t) ≫ q = deltaPower.proj q n (1 : ℕ) ≫ NDelta.cut.{u + 1} n := by
      rw [Category.assoc, ht.w, ← Category.assoc, hep]
    have : SSet.InnerFibration (deltaPower.proj q n (1 : ℕ) ≫ NDelta.cut.{u + 1} n) :=
      innerFibration_of_quasicategory_nerve _
    have hE := (areNaturallyEquivalentOver_chainVertex (h (1 : ℕ)) hy' 0).comp_base
      (NDelta.cut.{u + 1} n)
    rw [← hL] at hE
    have hV := AreNaturallyEquivalentOver.postcomp_of_quasicategory (q' := q) (e ≫ t) hbase hE
    exact (congrArg₂ (AreNaturallyEquivalentOver q) (Category.assoc M₀ e t).symm
      ((Category.assoc L _ (e ≫ t)).trans (congrArg (L ≫ ·) het))).mp hV
  · exact (congrArg₂ (AreNaturallyEquivalentOver _)
      ((congrArg (chainVertex · 0) hl₂).symm.trans (chainVertex_map _ l 0))
      (chainVertex_moritaSpaceIncl (S.gridDiagram n) o K c)).mp
      (areNaturallyEquivalentOver_chainVertex_moritaSpaceIncl (S.gridDiagram n)
        (fun _ _ => S.isQuasicategory _) (hS.hasStableFamilies_gridDiagram n) o K hwZ)
  · -- the chain is constant, as it comes from the truncation
    have hz : z = algCell K (CartesianMonoidalCategory.fst _ _ ≫ M₀) := by
      refine Eq.trans ?_ (algAmbient_map_collapseVertex K z)
      have hn := congrArg (fun f => f.app (op ⦋0⦌) y)
        (((underlyingSegalCounit (n + 1)).app (predUple (h (1 : ℕ))) ≫
          predUpleIncl (h (1 : ℕ))).naturality (collapseVertex K).op)
      refine Eq.trans ?_ hn
      exact congrArg (fun x => ((((underlyingSegalCounit (n + 1)).app (predUple (h (1 : ℕ))) ≫
        predUpleIncl (h (1 : ℕ)))).app (op K)).app (op ⦋0⦌) x)
          (map_collapseVertex_truncation _ K _).symm
    refine (congrArg (fun x => (((algAmbient n).map _).app (op K)).app (op ⦋0⦌)
      ((((algAmbient n).map (deltaPower q n (1 : ℕ)).ι).app (op K)).app (op ⦋0⦌) x)) hz).trans ?_
    rw [algAmbient_map_algCell]
    refine (algAmbient_map_algCell _ K _).trans (congrArg (algCell K) ?_)
    refine Eq.trans ?_ (congrArg (CartesianMonoidalCategory.fst _ _ ≫ ·)
      ((Category.assoc M₀ e t).trans (congrArg (M₀ ≫ ·) hev))).symm
    exact (Category.assoc _ _ _).trans (Category.assoc _ _ _)

end HigherBord
