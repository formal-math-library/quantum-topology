import Canon.Bridge.Proofs.HigherCat.PointedMorita.Fold.DiscsBindingPaths
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Formal.PairFold
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Instance.BindingChains
import Canon.Bridge.Proofs.HigherCat.PointedMorita.Planar.EmptyVertex

/-!
# Binding data of caps and cups from disc data

For disc data of a point of the one-point shape the binding squares of the point, with the path
from their side to the cap, give binding data of the arrow of the cap between the two sides and
no entries, whose corner arrow is the fold of the pair of signs followed by a path at two
entries. The reversed squares give the same for the cup.

## Main definitions and results

* `HigherCat.Bridge.bindingSquares`, `HigherCat.Bridge.bindingSquaresRev`
* `HigherCat.Bridge.pathFold_eq`
* `HigherCat.Bridge.exists_bindingData_cap`, `HigherCat.Bridge.exists_bindingData_cup`
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat.Bridge

open Canon (bindingShape bindingMap)
open Canon.FoldGrid Canon.Planar
open GammaFibred PointedMorita

variable (S : Canon.SymmetricMonoidalQuasicategory.{u})
  (hgood : Canon.HasGoodEnRelativeTensorProducts (S.underlyingEn 2))

section Squares

variable {S}
  (A : Canon.NerveSection (nerveMap Canon.FoldGrid.count) S.diagram)
  (hA : ∀ e : ComposableArrows Canon.FoldGrid 1,
    Canon.SegalGamma.IsInert (Canon.FoldGrid.count.map e.hom) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (A.app (m := op ⦋1⦌) e)))

/-- The binding squares of a section. -/
theorem bindingSquares : BindingSquares S (binding hgood A hA) (binding' hgood A hA)
    (pastingSnd hgood A hA) (edgeFst hgood A hA) (edgeSnd hgood A hA) (corner hgood A hA)
    (emptyPoint hgood A hA) where
  edge_start := edgeFst_start hgood A hA
  edge_end := edgeFst_end hgood A hA
  side_start := edgeSnd_start hgood A hA
  side_end := edgeSnd_end hgood A hA
  start_snd := binding_start_snd hgood A hA
  end_snd := binding_end_snd hgood A hA
  start_fst := binding_start_fst hgood A hA
  end_fst := binding_end_fst hgood A hA
  start_snd' := binding'_start_snd hgood A hA
  end_snd' := binding'_end_snd hgood A hA
  start_fst' := binding'_start_fst hgood A hA
  end_fst' := binding'_end_fst hgood A hA
  paste_first := pastingSnd_first hgood A hA
  paste_second := pastingSnd_second hgood A hA
  paste_outer := pastingSnd_outer hgood A hA

/-- The reversed binding squares of a section, from no entries to the corner. -/
theorem bindingSquaresRev : BindingSquares S (bindingRev' hgood A hA) (bindingRev hgood A hA)
    (pastingSndRev hgood A hA) (edgeFstRev hgood A hA) (edgeSndRev hgood A hA)
    (emptyPointRev hgood A hA) (cornerRev hgood A hA) where
  edge_start := edgeFstRev_start hgood A hA
  edge_end := edgeFstRev_end hgood A hA
  side_start := edgeSndRev_start hgood A hA
  side_end := edgeSndRev_end hgood A hA
  start_snd := bindingRev'_start_snd hgood A hA
  end_snd := bindingRev'_end_snd hgood A hA
  start_fst := bindingRev'_start_fst hgood A hA
  end_fst := bindingRev'_end_fst hgood A hA
  start_snd' := bindingRev_start_snd hgood A hA
  end_snd' := bindingRev_end_snd hgood A hA
  start_fst' := bindingRev_start_fst hgood A hA
  end_fst' := bindingRev_end_fst hgood A hA
  paste_first := pastingSndRev_first hgood A hA
  paste_second := pastingSndRev_second hgood A hA
  paste_outer := pastingSndRev_outer hgood A hA

end Squares

/-- The fold of two entries. -/
theorem toCanonGamma_map_foldMorphism_two :
    toCanonGamma.map (SegalGamma.foldMorphism 2) = Canon.FoldGrid.signFold :=
  Canon.SegalGamma.Hom.ext (funext fun c => by fin_cases c <;> rfl)

/-- The identity of a pair of indices. -/
theorem bindingMap_id (a b : ℕ) : bindingMap (𝟙 ⦋a⦌) (𝟙 ⦋b⦌) = 𝟙 (bindingShape a b) :=
  funext fun i => match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

variable {k : ℕ}
  {z z₁ : ((S.moritaGamma 2).obj (toCanonGamma.obj (k : SegalGamma), op (bindingShape 0 0))) _⦋0⦌}

/-- The fold of a path at several entries. -/
noncomputable abbrev foldPath
    (ζ : ((S.moritaGamma 2).obj
      (toCanonGamma.obj (k : SegalGamma), op (bindingShape 0 0))) _⦋1⦌) :
    ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape 0 0))) _⦋1⦌ :=
  ((S.moritaGamma 2).map (Prod.mkHom (toCanonGamma.map (SegalGamma.foldMorphism k))
    (bindingMap (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)).op)).app _ ζ

/-- A path folded from several entries is the fold followed by the path at those entries. -/
theorem pathFold_eq {s : CellPoint S 0 0}
    (γ : ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape 0 0))) _⦋1⦌)
    (h₁ : ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape 0 0))).δ 1 γ = s)
    (h₀ : ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((1 : ℕ) : SegalGamma), op (bindingShape 0 0))).δ 0 γ = foldImage S z)
    (ζ : ((S.moritaGamma 2).obj
      (toCanonGamma.obj (k : SegalGamma), op (bindingShape 0 0))) _⦋1⦌)
    (hζ₁ : ((S.moritaGamma 2).obj
      (toCanonGamma.obj (k : SegalGamma), op (bindingShape 0 0))).δ 1 ζ = z₁)
    (hζ₀ : ((S.moritaGamma 2).obj
      (toCanonGamma.obj (k : SegalGamma), op (bindingShape 0 0))).δ 0 ζ = z)
    (hγ : γ = foldPath S ζ) :
    pathFold S hgood γ h₁ h₀ =
      Mor.comp (Mor.foldIso (hasSegalEquivalences_hoFunctor
          (isSegalDiagram_ground (isSegalDiagram_bindingCells S hgood)))
            (groundObj S hgood (k : SegalGamma) 0 z₁))
        (Mor.ofArrow _ (groundPath S hgood ζ hζ₁ hζ₀)) rfl := by
  have hs : s = foldImage S z₁ := by
    rw [← h₁, hγ, ← hζ₁]
    exact δ_app _ 1 ζ
  subst hs hγ
  refine Eq.trans ?_ ((Mor.ofFold_comp _ _ _).trans
    (Mor.comp_congr _ rfl (Mor.ofFold_ofArrow _ (groundPath S hgood ζ hζ₁ hζ₀)) rfl rfl))
  refine ofFold_congr_arrow _ _ _ _ (map_groundObj S hgood _ (𝟙 ⦋0⦌) z₁).symm rfl ?_
  refine (HoPoint.arrow_congr _ _ _).trans ((arrow_groundPath S hgood _ h₁ h₀).trans
    (Eq.trans ?_ (HoPoint.arrow_eqToHom_comp _ _).symm))
  refine Eq.trans ?_ (arrow_hoFunctor_map _ _ _).symm
  refine Eq.trans ?_ (congrArg (HoArrow.map _) (arrow_groundPath S hgood ζ hζ₁ hζ₀)).symm
  refine Eq.trans ?_ (pathArrow_map _ _).symm
  refine congrArg pathArrow ((congrArg (· ≫ toCells S ((1 : ℕ) : SegalGamma) 0 0)
    (SSet.yonedaEquiv_symm_comp ζ _).symm).trans ((Category.assoc _ _ _).trans
    (Eq.trans ?_ (Category.assoc _ _ _).symm)))
  refine congrArg (_ ≫ ·)
    ((toCells_map S (SegalGamma.foldMorphism k) (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)).symm.trans ?_)
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  exact (congrArg (_ ≫ ·) (CategoryTheory.Functor.map_id _ _)).trans (Category.comp_id _)

variable {x : ((S.moritaGamma 2).obj (Canon.SegalGamma.mk 1, op (bindingShape 0 0))) _⦋0⦌}

open Canon.FoldGrid in
/-- **Binding data of the cap.** -/
theorem exists_bindingData_cap (c : DiscData x) :
    ∃ (ζ : ((S.moritaGamma 2).obj
        (toCanonGamma.obj ((2 : ℕ) : SegalGamma), op (bindingShape 0 0))) _⦋1⦌)
      (e₁ : ((S.moritaGamma 2).obj
        (toCanonGamma.obj ((2 : ℕ) : SegalGamma), op (bindingShape 0 0))).δ 1 ζ =
          Canon.FoldGrid.pairPoint hgood c.straight c.straight_inert (bindingShape 0 0)
            (bindingShape_len_le_one zero_le_one zero_le_one) (upTo _ 0) mem_upTo_zero_zero)
      (e₀ : ((S.moritaGamma 2).obj
        (toCanonGamma.obj ((2 : ℕ) : SegalGamma), op (bindingShape 0 0))).δ 0 ζ =
          curveVertex sideCurve (Curve.isValid_pair true _ _) (sndVertex 1 ≫ sndCollapse) 1 (𝟙 ⦋0⦌)
            hgood (bindingShape_len_le_one zero_le_one zero_le_one) x)
      (h₁ : S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ 1))
        (curveVertex (Curve.cap (𝟙 (Canon.SegalGamma.mk 1))) (Curve.isValid_cap _) sndCollapse 1
          (𝟙 ⦋1⦌) hgood (bindingShape_len_le_one zero_le_one le_rfl) x) =
        foldImage S (k := 2) (curveVertex sideCurve (Curve.isValid_pair true _ _)
          (sndVertex 1 ≫ sndCollapse) 1 (𝟙 ⦋0⦌) hgood
          (bindingShape_len_le_one zero_le_one zero_le_one) x))
      (h₀ : S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ 0))
        (curveVertex (Curve.cap (𝟙 (Canon.SegalGamma.mk 1))) (Curve.isValid_cap _) sndCollapse 1
          (𝟙 ⦋1⦌) hgood (bindingShape_len_le_one zero_le_one le_rfl) x) =
        foldImage S (k := 0) (curveVertex (Curve.empty _ (Canon.SegalGamma.mk 0) ⦋0⦌)
          (Curve.isValid_empty _) (sndVertex 0 ≫ sndCollapse) 1 (𝟙 ⦋0⦌) hgood
          (bindingShape_len_le_one zero_le_one zero_le_one) x))
      (L : BindingData (groundHom (isSegalDiagram_bindingCells S hgood)).toHom
        (edgeArrow S hgood _ h₁ h₀)
        (Fam.ofPoint (groundObj S hgood ((2 : ℕ) : SegalGamma) 0 (curveVertex sideCurve
          (Curve.isValid_pair true _ _) (sndVertex 1 ≫ sndCollapse) 1 (𝟙 ⦋0⦌) hgood
          (bindingShape_len_le_one zero_le_one zero_le_one) x)))
        (Fam.ofPoint (groundObj S hgood ((0 : ℕ) : SegalGamma) 0 (curveVertex
          (Curve.empty _ (Canon.SegalGamma.mk 0) ⦋0⦌) (Curve.isValid_empty _)
          (sndVertex 0 ≫ sndCollapse) 1 (𝟙 ⦋0⦌) hgood
          (bindingShape_len_le_one zero_le_one zero_le_one) x)))),
      L.E = Fam.ofPoint (groundObj S hgood ((1 : ℕ) : SegalGamma) 1
        (edgeFst hgood c.straight c.straight_inert)) ∧
      L.p = Mor.comp (Mor.foldIso (hasSegalEquivalences_hoFunctor
          (isSegalDiagram_ground (isSegalDiagram_bindingCells S hgood)))
            (groundObj S hgood ((2 : ℕ) : SegalGamma) 0
              (Canon.FoldGrid.pairPoint hgood c.straight c.straight_inert
              (bindingShape 0 0) (bindingShape_len_le_one zero_le_one zero_le_one) (upTo _ 0)
              mem_upTo_zero_zero)))
        (Mor.ofArrow _ (groundPath S hgood ζ e₁ e₀)) rfl := by
  obtain ⟨γ, ζ, hγ₁, hγ₀, e₁, e₀, hfold⟩ := c.exists_path_edgeSnd hgood
  have hz : endPath S 1 γ = foldPath S (k := 2) ζ := by
    unfold foldPath
    rw [toCanonGamma_map_foldMorphism_two, bindingMap_id]
    exact hfold.symm
  have h₁ := (δ_endPath S 1 0 γ hγ₀).symm.trans
    ((congrArg _ hz).trans ((δ_app _ 0 ζ).trans (congrArg (fun t => imagePoint S
      (SegalGamma.foldMorphism 2) (bindingMap (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)) t) e₀)))
  have h₀ : S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ 0)) _ = foldImage S (k := 0) _ :=
    (Canon.Planar.map_curveVertex_capTarget hgood (𝟙 (Canon.SegalGamma.mk 1)) sndCollapse 1
      (𝟙 ⦋1⦌) (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ 0)) (𝟙 ⦋0⦌)
      (bindingShape_len_le_one zero_le_one le_rfl)
      (bindingShape_len_le_one zero_le_one zero_le_one) x
      (toCanonGamma.map (SegalGamma.foldMorphism 0))
      ((Category.id_comp _).trans (SimplexCategory.δ_zero_eq_const.symm.trans
        (Category.comp_id _).symm))).trans (by rw [← bindingMap_id]; rfl)
  refine ⟨ζ, e₁, e₀, h₁, h₀, bindingChains S hgood (bindingSquares hgood c.straight
    c.straight_inert) _ h₁ h₀ γ hγ₁ hγ₀, rfl, ?_⟩
  exact pathFold_eq S hgood _ _ _ ζ e₁ e₀ hz

/-- The exchange of two entries. -/
def pairSwap : @Quiver.Hom SegalGamma _ (2 : ℕ) (2 : ℕ) :=
  SegalGamma.ofFun ![2, 1]

/-- Exchanging two entries does not change their fold. -/
theorem pairSwap_comp_foldMorphism :
    pairSwap ≫ SegalGamma.foldMorphism 2 = SegalGamma.foldMorphism 2 :=
  SegalGamma.hom_ext (by decide)

/-- The image of a point with the two entries exchanged. -/
noncomputable abbrev swapPoint
    (z : ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((2 : ℕ) : SegalGamma), op (bindingShape 0 0))) _⦋0⦌) :
    ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((2 : ℕ) : SegalGamma), op (bindingShape 0 0))) _⦋0⦌ :=
  imagePoint S pairSwap (bindingMap (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)) z

/-- The fold of an exchanged path is the fold of the path. -/
theorem foldPath_swap
    (ζ : ((S.moritaGamma 2).obj
      (toCanonGamma.obj ((2 : ℕ) : SegalGamma), op (bindingShape 0 0))) _⦋1⦌) :
    foldPath S (k := 2) (((S.moritaGamma 2).map (Prod.mkHom (toCanonGamma.map pairSwap)
      (bindingMap (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)).op)).app _ ζ) = foldPath S (k := 2) ζ := by
  unfold foldPath
  have e : (S.moritaGamma 2).map (Prod.mkHom (toCanonGamma.map pairSwap)
        (bindingMap (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)).op) ≫
      (S.moritaGamma 2).map (Prod.mkHom (toCanonGamma.map (SegalGamma.foldMorphism 2))
        (bindingMap (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)).op) =
      (S.moritaGamma 2).map (Prod.mkHom (toCanonGamma.map (SegalGamma.foldMorphism 2))
        (bindingMap (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)).op) := by
    rw [← Functor.map_comp]
    refine congrArg (S.moritaGamma 2).map (Prod.ext ?_ ?_)
    · exact (toCanonGamma.map_comp _ _).symm.trans (congrArg _ pairSwap_comp_foldMorphism)
    · simp [bindingMap_id]
  exact congrArg (fun φ => φ.app _ ζ) e

open Canon.FoldGrid in
/-- **Binding data of the cup.** -/
theorem exists_bindingData_cup (c : DiscData x) :
    ∃ (ζ : ((S.moritaGamma 2).obj
        (toCanonGamma.obj ((2 : ℕ) : SegalGamma), op (bindingShape 0 0))) _⦋1⦌)
      (e₁ : ((S.moritaGamma 2).obj
        (toCanonGamma.obj ((2 : ℕ) : SegalGamma), op (bindingShape 0 0))).δ 1 ζ =
          swapPoint S (Canon.FoldGrid.reversedPairPoint hgood c.negated c.negated_inert
            (bindingShape 0 0)
            (bindingShape_len_le_one zero_le_one zero_le_one) (upTo _ 0) mem_upTo_zero_zero_rev))
      (e₀ : ((S.moritaGamma 2).obj
        (toCanonGamma.obj ((2 : ℕ) : SegalGamma), op (bindingShape 0 0))).δ 0 ζ =
          swapPoint S (curveVertex cupSideCurve (Curve.isValid_pair false _ _)
            (sndVertex 0 ≫ sndCollapse) 1
            (𝟙 ⦋0⦌) hgood (bindingShape_len_le_one zero_le_one zero_le_one) x))
      (h₁ : S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ 1))
        (curveVertex cupCurve (Curve.isValid_cup _) sndCollapse 1
          (𝟙 ⦋1⦌) hgood (bindingShape_len_le_one zero_le_one le_rfl) x) =
        foldImage S (k := 0) (curveVertex (Curve.empty _ (Canon.SegalGamma.mk 0) ⦋0⦌)
          (Curve.isValid_empty _) (sndVertex 1 ≫ sndCollapse) 1 (𝟙 ⦋0⦌) hgood
          (bindingShape_len_le_one zero_le_one zero_le_one) x))
      (h₀ : S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ 0))
        (curveVertex cupCurve (Curve.isValid_cup _) sndCollapse 1
          (𝟙 ⦋1⦌) hgood (bindingShape_len_le_one zero_le_one le_rfl) x) =
        foldImage S (k := 2) (swapPoint S (curveVertex cupSideCurve (Curve.isValid_pair false _ _)
            (sndVertex 0 ≫ sndCollapse) 1
            (𝟙 ⦋0⦌) hgood (bindingShape_len_le_one zero_le_one zero_le_one) x)))
      (L : BindingData (groundHom (isSegalDiagram_bindingCells S hgood)).toHom
        (edgeArrow S hgood _ h₁ h₀)
        (Fam.ofPoint (groundObj S hgood ((0 : ℕ) : SegalGamma) 0 (curveVertex
          (Curve.empty _ (Canon.SegalGamma.mk 0) ⦋0⦌) (Curve.isValid_empty _)
          (sndVertex 1 ≫ sndCollapse) 1 (𝟙 ⦋0⦌) hgood
          (bindingShape_len_le_one zero_le_one zero_le_one) x)))
        (Fam.ofPoint (groundObj S hgood ((2 : ℕ) : SegalGamma) 0
          (swapPoint S (curveVertex cupSideCurve (Curve.isValid_pair false _ _)
            (sndVertex 0 ≫ sndCollapse) 1
            (𝟙 ⦋0⦌) hgood (bindingShape_len_le_one zero_le_one zero_le_one) x))))),
      L.E = Fam.ofPoint (groundObj S hgood ((1 : ℕ) : SegalGamma) 1
        (edgeFstRev hgood c.negated c.negated_inert)) ∧
      L.o = Mor.comp (Mor.foldIso (hasSegalEquivalences_hoFunctor
          (isSegalDiagram_ground (isSegalDiagram_bindingCells S hgood)))
            (groundObj S hgood ((2 : ℕ) : SegalGamma) 0
              (swapPoint S (Canon.FoldGrid.reversedPairPoint hgood c.negated c.negated_inert
            (bindingShape 0 0)
            (bindingShape_len_le_one zero_le_one zero_le_one) (upTo _ 0) mem_upTo_zero_zero_rev))))
        (Mor.ofArrow _ (groundPath S hgood ζ e₁ e₀)) rfl := by
  obtain ⟨γ, ζ₀, hγ₁, hγ₀, a₁, a₀, hfold⟩ := c.exists_path_edgeSndRev hgood
  let ζ := ((S.moritaGamma 2).map (Prod.mkHom (toCanonGamma.map pairSwap)
    (bindingMap (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)).op)).app _ ζ₀
  have e₁ := (δ_app _ 1 ζ₀).trans (congrArg (fun t => swapPoint S t) a₁)
  have e₀ := (δ_app _ 0 ζ₀).trans (congrArg (fun t => swapPoint S t) a₀)
  have hz : endPath S 0 γ = foldPath S (k := 2) ζ := by
    refine Eq.trans ?_ (foldPath_swap S ζ₀).symm
    unfold foldPath
    rw [toCanonGamma_map_foldMorphism_two, bindingMap_id]
    exact hfold.symm
  have h₀ := (δ_endPath S 0 0 γ hγ₀).symm.trans
    ((congrArg _ hz).trans ((δ_app _ 0 ζ).trans (congrArg (fun t => imagePoint S
      (SegalGamma.foldMorphism 2) (bindingMap (𝟙 ⦋0⦌) (𝟙 ⦋0⦌)) t) e₀)))
  have h₁ : S.restrictPoint (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ 1)) _ = foldImage S (k := 0) _ :=
    (Canon.Planar.map_curveVertex_cupSource hgood (𝟙 (Canon.SegalGamma.mk 1)) sndCollapse 1
      (𝟙 ⦋1⦌) (bindingMap (𝟙 ⦋0⦌) (SimplexCategory.δ 1)) (𝟙 ⦋0⦌)
      (bindingShape_len_le_one zero_le_one le_rfl)
      (bindingShape_len_le_one zero_le_one zero_le_one) x
      (toCanonGamma.map (SegalGamma.foldMorphism 0))
      ((Category.id_comp _).trans (SimplexCategory.δ_one_eq_const.symm.trans
        (Category.comp_id _).symm))).trans (by rw [← bindingMap_id]; rfl)
  refine ⟨ζ, e₁, e₀, h₁, h₀, bindingChains S hgood (bindingSquaresRev hgood c.negated
    c.negated_inert) _ h₁ h₀ γ hγ₁ hγ₀, rfl, ?_⟩
  exact pathFold_eq S hgood _ _ _ ζ e₁ e₀ hz

end HigherCat.Bridge
