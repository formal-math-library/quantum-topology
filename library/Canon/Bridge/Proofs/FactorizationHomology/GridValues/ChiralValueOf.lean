/-
Composite algebras that are the chiral homology of the pieces of a bordism.
-/
import Canon.Bridge.Proofs.FactorizationHomology.GridValues.BoxValues
import Canon.HigherCat.NUple
import Canon.Lemmas.Bordism.Higher.DiskProduct

/-!
# The values of a composite algebra on grids

A composite algebra read by slice sections that give a cell which is the chiral homology of a
framed bordism is, on every grid, the value of the functor of chiral homology at the pieces of the
bordism over the boxes of the grid.

## Main results

* `HigherBord.isChiralValue_of_isChiralHomologyOfBordism`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Opposite InfinityCat InfinityCat.Rectification
open FactorizationHomology (FrFam FrOp cubeFamilies IsChiralHomologyFunctor)
open HigherCat (initFunctor)

noncomputable section

namespace InfinityCat

variable {n : ℕ}

/-- The unnumbering of one copy of the cells renumbers the cells. -/
theorem cellIndexIso_inv_app_apply (a : (DeltaN.{u} n)ᵒᵖ) (i : Fin (∏ d, (a.unop.shape d).len)) :
    (Rectification.cellIndexIso.{u} n).inv.app a i =
      some (Fin.cast (Nat.one_mul _).symm (tupleRenumber n a.unop.shape i)) := by
  let b : (Canon.MultiSimplex n)ᵒᵖ := op a.unop.shape
  let j : Fin (1 * ∏ d, (a.unop.shape d).len) := Fin.cast (Nat.one_mul _).symm i
  have hj : (finProdFinEquiv.symm j).2 = i := Fin.ext (Nat.mod_eq_of_lt i.2)
  have h₁ : ((eqToIso toCanonGamma_comp_ofSegal.{u}).hom.app ((1 : ℕ) : HigherCat.SegalGamma))
      (finProdFinEquiv.symm j).1 = some (finProdFinEquiv.symm j).1 := by
    rw [eqToIso.hom, eqToHom_app]
    rfl
  show ((gridIndexIso.{u} n).hom.app ((1 : ℕ), b)) j = _
  show (((eqToIso toCanonGamma_comp_ofSegal.{u}).hom.app ((1 : ℕ) : HigherCat.SegalGamma))
      (finProdFinEquiv.symm j).1).bind (fun x =>
    (some (tupleRenumber n a.unop.shape (finProdFinEquiv.symm j).2)).map
      fun y => finProdFinEquiv (x, y)) = _
  refine (congrArg (fun w => Option.bind w _) h₁).trans ?_
  refine congrArg some (Fin.ext ?_)
  rw [hj]
  show (tupleRenumber n a.unop.shape i : ℕ) + _ * ((finProdFinEquiv.symm j).1 : Fin 1) = _
  simp

/-- Renamings of the index sets move the values by casts. -/
theorem mk₁_eq_mk₁_of_card {a b b' : ℕ} (h : b = b') (f : FinPtd.of.{u} a ⟶ FinPtd.of b)
    (g : FinPtd.of.{u} a ⟶ FinPtd.of b') (hfg : ∀ i, (f i).map (Fin.cast h) = g i) :
    (ComposableArrows.mk₁ f : ComposableArrows FinPtd.{u} 1) = ComposableArrows.mk₁ g := by
  subst h
  obtain rfl : f = g := funext fun i => Eq.trans (by
    cases f i <;> rfl) (hfg i)
  rfl

/-- A transformation restricted along a map of the source. -/
theorem isInvertibleTransformation_precomp {A B X : SSet.{u}} [Quasicategory X] (ν : A ⟶ B)
    (H : B ⊗ Δ[1] ⟶ X) (hH : IsInvertibleTransformation H) :
    IsInvertibleTransformation (ν ▷ _ ≫ H) ∧
      ∀ v, track (ν ▷ _ ≫ H) v = track H (ν.app _ v) := by
  have hv : ∀ v : A _⦋0⦌, track (ν ▷ _ ≫ H) v = track H (ν.app _ v) := fun v =>
    congrArg (fun w => H.app (op ⦋1⦌) (w, stdSimplex.objMk₁ (n := 1) 1)) (σ_naturality_apply ν 0 v)
  exact ⟨(isInvertibleTransformation_iff_edges _).2 fun v =>
    isEquivalenceEdge_of_edge_eq (e := Edge.mk' _) (hv v).symm
      ((isInvertibleTransformation_iff_edges H).1 hH (ν.app _ v)), hv⟩

end InfinityCat

namespace HigherBord.PBordFrGamma

open FactorizationHomology (Grid)
open Canon.Bordism (CutBoxes)

variable {n : ℕ} {K : Fin n → SimplexCategory}
  (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌)

/-- The product of a bordism of top dimension with a point. -/
theorem isProductWithDisk_self : IsProductWithDisk n x :=
  isProductWithDisk_of_forall_mem (fun d h => absurd d.2 (not_lt.2 h)) fun z hz y h _ => by
    have hy : y = z.1.1.2.1 := funext fun d => h d d.2
    subst hy
    exact hz

/-- The members of the pieces over a grid are numbered by its cells. -/
theorem pieces_indexFunctor :
    pieces.{u} x ⋙ FrFam.indexFunctor n = (Grid.cells : Grid.{u} K (leftEnd x) (rightEnd x) ⥤ _) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun g g' f => by
    refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
    exact funext fun i => FrFam.Slot.index_ofOption _ _ fun i' h he => by
      obtain ⟨e, he'⟩ := exists_incl?_eq_some x f h
      rw [he'] at he
      exact Option.some_ne_none _ he

/-- Chains of grids as chains of boxes. -/
def gridChainMap : nerve (Grid.{u} K (leftEnd x) (rightEnd x)) ⟶
    SSet.uliftFunctor.{u, 0}.obj
      (nerve (CutBoxes (K : Canon.MultiSimplex n) (restrictedIntervals x))) where
  app _ := ↾fun σ => ⟨σ ⋙ gridToCutBoxes x⟩
  naturality _ _ _ := rfl

/-- The shapes of grids as boxes. -/
theorem gridChainMap_toOver :
    gridChainMap.{u} x ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap (CutBoxes.toOver
        (K : Canon.MultiSimplex n) (restrictedIntervals x))) ≫
      (HigherCat.Bridge.overChainIso K).inv =
      nerveMap (Grid.toOver : Grid.{u} K (leftEnd x) (rightEnd x) ⥤ _) :=
  rfl

/-- The pieces over grids are the pieces over their boxes. -/
theorem gridChainMap_pieces :
    gridChainMap.{u} x ≫ SSet.uliftFunctor.{u, 0}.map (nerveMap (CutBoxes.pieces
        (restrictedManifold x) (K : Canon.MultiSimplex n) (restrictedIntervals x)) ≫
        (Canon.DiscsAndOpens.ofOpens _).ofNerve) ≫
      Canon.DiscsAndOpens.upToFrOp.{u} (restrictedManifold x)
        (ContinuousLinearMap.id ℝ _) Function.injective_id =
      nerveMap (restrictedPieces.{u} x) ≫ FrOp.ofNerve n :=
  SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun σ =>
    Canon.DiscsAndOpens.upToFrOp_ofOpens.{u} (restrictedManifold x) (ContinuousLinearMap.id ℝ _)
      Function.injective_id (d := d)
      ((σ ⋙ gridToCutBoxes x) ⋙ CutBoxes.pieces (restrictedManifold x)
        (K : Canon.MultiSimplex n) (restrictedIntervals x))

end HigherBord.PBordFrGamma

namespace HigherBord

variable {n : ℕ} {V C : SSet.{u + 1}} {q : V ⟶ NFin.{u + 1}} {p : C ⟶ NDelta.{u + 1} n}
  {t : C ⟶ V}

/-- A composite algebra read by slice sections giving a cell that is the chiral homology of a
framed bordism is formed by the values of chiral homology at the pieces of the bordism. -/
theorem isChiralValue_of_isChiralHomologyOfBordism (hq : IsGood q) (ht : IsCutPullback q p t)
    {𝔸 : (cubeFamilies.{u + 1} n : SSet.{u + 1}) ⟶ V} {F : FrOp.{u + 1} n ⟶ V}
    (hF : (IsSymMonFunctor (FrOp.proj n) q F ∧
        ∃ F₁ : (underlying (FrOp.proj.{u + 1} n) : SSet.{u + 1}) ⟶ (underlying q : SSet.{u + 1}),
          F₁ ≫ (underlying q).ι = (underlying (FrOp.proj n)).ι ≫ F ∧
            IsChiralHomologyFunctor q ((cubeFamilies n).ι ≫ F) F₁))
    (hA : AreNaturallyEquivalentOver q ((cubeFamilies n).ι ≫ F) 𝔸)
    {Fl : FrOp.{u + 1} n ⟶ elements q} (hl : Fl ≫ elementsToTotal q = F)
    {D : Canon.DiscAlgebra n (symmetricMonoidal hq.isSymmetricMonoidal)}
    (hext : ∀ {N : ℕ} (M : Canon.FramedSubmanifold n ((Fin N → ℝ) × (Fin n → ℝ))),
      D.IsChiralHomologyExtension M (Canon.DiscsAndOpens.sectionOfFrOpLift M
        (ContinuousLinearMap.id ℝ _) Function.injective_id hF.1 hl))
    (K : Fin (n + 1) → SimplexCategory)
    (x : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op fun d : Fin n => K d.castSucc)) _⦋0⦌)
    (c : (((symmetricMonoidal hq.isSymmetricMonoidal).moritaGamma n).obj
      (Canon.SegalGamma.mk 1, op K)) _⦋0⦌)
    (𝒜 : NDelta.over.{u + 1} ((initFunctor n).obj K) ⟶ C)
    (L : NDelta.over.{u + 1} ((initFunctor n).obj K) ⟶ (gammaSections q n).obj (1 : ℕ))
    (hD : D.IsChiralHomologyOfBordism K
      ((((framedComparison n).app (1 : ℕ)).app (op fun d : Fin n => K d.castSucc)).app
        (op ⦋0⦌) x) c)
    (hcomp : DeltaAlg.IsComposite p ((initFunctor n).obj K) 𝒜)
    (hL : L ≫ gammaSections.proj q n (1 : ℕ) = NDelta.overProj.{u + 1} ((initFunctor n).obj K))
    (hV : AreNaturallyEquivalentOver q (𝒜 ≫ t)
      (L ≫ alongToTotal q ((gammaIndex.{u + 1} n).obj (1 : ℕ))))
    (hS : AreNaturallyEquivalentOver
      (HigherCat.Bridge.diagramBase
        (((symmetricMonoidal hq.isSymmetricMonoidal).gridDiagram n).obj (Canon.SegalGamma.mk 1)))
      (L ≫ (gammaToRelative q n).app (1 : ℕ) ≫ Canon.RelativeNerve.mapNat
        ((gridDiagramIso hq.isSymmetricMonoidal n).hom.app (Canon.SegalGamma.mk 1)))
      ((HigherCat.Bridge.overChainIso ((initFunctor n).obj K)).hom ≫
        (Canon.RelativeNerve.sectionEquiv (c.1.atVertex 0 0)).1)) :
    PBordFrGamma.IsChiralHomologyBimodule (K := fun d => K d.castSucc) q p t 𝔸 F n x 𝒜 := by
  refine ⟨le_rfl, PBordFrGamma.isProductWithDisk_self x, ⟨ht, hF, hA⟩, hcomp.2.2.1, ?_⟩
  have : SSet.InnerFibration (show V ⟶ nerve FinPtd.{u + 1} from q) :=
    hq.isSymmetricMonoidal.isCoCartesianFibration.1
  have : SSet.Quasicategory V :=
    SSet.quasicategory_of_innerFibration (show V ⟶ nerve FinPtd.{u + 1} from q)
  rw [show (gridDiagramIso hq.isSymmetricMonoidal n).hom.app (Canon.SegalGamma.mk 1) =
    (gammaDiagramsIso hq.isSymmetricMonoidal n).inv.app (1 : ℕ) from Category.comp_id _] at hS
  obtain ⟨H, e₀, e₁, hH, hv⟩ := exists_transformation_boxes hq hF.1 hl _ c hD (hext _) L hS
  let ν := PBordFrGamma.gridChainMap.{u + 1} x
  obtain ⟨hH', hv'⟩ := isInvertibleTransformation_precomp ν H hH
  let G : FactorizationHomology.Grid.{u + 1} (fun d : Fin n => K d.castSucc)
      (PBordFrGamma.leftEnd x) (PBordFrGamma.rightEnd x) ⥤ _ := FactorizationHomology.Grid.toOver
  let M := SSet.uliftFunctor.{u + 1, 0}.map (nerveMap (Canon.Bordism.CutBoxes.toOver
      ((Canon.MultiSimplex.firstIndices n).obj K) (PBordFrGamma.restrictedIntervals x))) ≫
    (HigherCat.Bridge.overChainIso ((Canon.MultiSimplex.firstIndices n).obj K)).inv
  have eM : ν ≫ M = nerveMap G := PBordFrGamma.gridChainMap_toOver x
  have e₁' : ι₁ ≫ ν ▷ _ ≫ H = nerveMap G ≫ L ≫ alongToTotal q ((gammaIndex n).obj (1 : ℕ)) := by
    refine (congrArg (ν ≫ ·) e₁ :).trans ?_
    refine Eq.trans ?_ (congrArg (· ≫ L ≫ alongToTotal q ((gammaIndex n).obj (1 : ℕ))) eM)
    rfl
  have h₁ : AreNaturallyEquivalentOver q (nerveMap G ≫ 𝒜 ≫ t) (ι₁ ≫ ν ▷ _ ≫ H) :=
    e₁' ▸ hV.precomp_of_quasicategory (nerveMap G)
  obtain ⟨H₂, f₀, f₁, hH₂, hv₂⟩ :=
    PBordFrGamma.exists_transformation_pieces.{u + 1} x F hF.1.1
  refine h₁.trans_of_nerve (areNaturallyEquivalentOver_of_transformations
    (ν ▷ _ ≫ H) H₂ rfl f₁ ?_ hH' hH₂ ?_ fun v => ?_)
  · refine (congrArg (ν ≫ ·) e₀ :).trans (Eq.trans ?_ f₀.symm)
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ F) (PBordFrGamma.gridChainMap_pieces x)).trans (Category.assoc _ _ _)
  · have eb : (ι₁ ≫ ν ▷ _ ≫ H) ≫ q = (nerveMap G ≫ 𝒜 ≫ t) ≫ q := by
      obtain ⟨-, k, -, k₁, hk, -⟩ := h₁
      rw [← k₁, Category.assoc, hk]
      exact ι₁_fst_assoc _ _
    refine eb.trans ?_
    have e₂ : (nerveMap G ≫ 𝒜 ≫ t) ≫ q = nerveMap (FactorizationHomology.Grid.cells :
        FactorizationHomology.Grid.{u + 1} (fun d : Fin n => K d.castSucc)
          (PBordFrGamma.leftEnd x) (PBordFrGamma.rightEnd x) ⥤ _) := by
      refine (Category.assoc _ _ _).trans ((congrArg (nerveMap G ≫ ·) (?_ : (𝒜 ≫ t) ≫ q =
        NDelta.overProj.{u + 1} ((initFunctor n).obj K) ≫ NDelta.cut.{u + 1} n)).trans rfl)
      refine (Category.assoc _ _ _).trans ((congrArg (𝒜 ≫ ·) ht.w).trans ?_)
      exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ NDelta.cut.{u + 1} n) hcomp.2.2.1.1)
    refine e₂.trans (Eq.symm ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (nerveMap (PBordFrGamma.pieces.{u + 1} x) ≫ ·)
      ((Category.assoc _ _ _).trans ((congrArg (FrOp.ofNerve n ≫ ·) hF.1.1).trans
        (FrOp.ofNerve_comp_proj n)))).trans ?_)
    rw [← PBordFrGamma.pieces_indexFunctor x]
    rfl
  · refine (congrArg (q.app (op ⦋1⦌)) (hv' v)).trans ((hv _).trans (Eq.trans ?_ (hv₂ v).symm))
    let g := (v : ComposableArrows
      (FactorizationHomology.Grid.{u + 1} (fun d : Fin n => K d.castSucc)
      (PBordFrGamma.leftEnd x) (PBordFrGamma.rightEnd x)) 0).obj 0
    have key : ∀ a : (DeltaN.{u + 1} n)ᵒᵖ, a = op (DeltaN.of.{u + 1} g.shape) →
        ComposableArrows.mk₁ ((cellIndexIso.{u + 1} n).inv.app a) = ComposableArrows.mk₁
          (FrFam.Hom.index ((PBordFrGamma.piecesIso.{u + 1} x).hom.app g) :
            (FrFam.indexFunctor n).obj _ ⟶ (FrFam.indexFunctor n).obj _) := by
      rintro _ rfl
      refine mk₁_eq_mk₁_of_card (Nat.one_mul _) _ _ fun i => ?_
      exact (congrArg (Option.map (Fin.cast (Nat.one_mul _)))
        (cellIndexIso_inv_app_apply (op (DeltaN.of.{u + 1} g.shape)) i)).trans rfl
    refine key _ ?_
    exact congrArg (fun k : ComposableArrows (DeltaN.{u + 1} n)ᵒᵖ 0 => k.obj 0)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hL (op ⦋0⦌)) ((ν ≫ M).app (op ⦋0⦌) v) :)

end HigherBord
