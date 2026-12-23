/-
Surfaces of pairs from lines of pairs.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.ClosedSurfaces
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.SurfaceLabels
import Canon.Lemmas.FusionFieldTheory.ClosedCells.StrictModels

/-!
# Surfaces at every label as lines

At every label the surfaces at a unit are the lines with ends at units, up to weak equivalence,
naturally in the label.  So a family of lines at a label, such as those of the colourings of a
pair of circles, comes from one family of surfaces, whose image under each change of label is
every family of surfaces with the image of the lines: for pairs, the fold is the surfaces of the
union and the two projections are those of the circles.

## Main definitions and results

* `FusionFieldTheory.CosliceTwo.lineOfPairAt`: pairs at one unit as lines, at every label.
* `FusionFieldTheory.CosliceTwo.isWeakEquivalence_lineOfPairAt`: they are weakly equivalent.
* `FusionFieldTheory.CosliceTwo.exists_surfaces_label`: **surfaces from lines at a label.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (lift fst snd toUnit)
open CobordismLow.Local (IsTarget)
open FusionFieldTheory.Codiagonal (lineIndex lineFunctor)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

section Family

variable (T : SimplexCategoryᵒᵖ ⥤ (SegalGamma ⥤ NUpleSimplicialSpace.{0} 2))

/-- A change of label on the total spaces of a family. -/
abbrev familyTotalLabel {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ))
    (n : SimplexCategory) :
    Codiagonal.total (T.obj (op n)) m ⟶ Codiagonal.total (T.obj (op n)) m' :=
  Functor.whiskerLeft lineFunctor.op ((Codiagonal.obj (T.obj (op n))).map f)

/-- An end of the total spaces of a family at a label. -/
abbrev familyTotalEndAt (m : ℕ) (e : Fin 2) :
    Codiagonal.total (T.obj (op ⦋1⦌)) m ⟶ Codiagonal.total (T.obj (op ⦋0⦌)) m :=
  Functor.whiskerLeft lineFunctor.op
    ((Codiagonal.map (T.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ e).op)).app (m : SegalGamma))

/-- The units of a family at a label. -/
abbrev familyLineUnit (m : ℕ) :
    (familyObj T).obj ((0 : ℕ) : SegalGamma) ⟶ (familyObj T).obj (m : SegalGamma) :=
  (familyObj T).map (SegalGamma.unitHom (m : ℕ))

variable {m m' : ℕ} (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ))

/-- A change of label commutes with the units of lines. -/
theorem familyLineUnit_comp :
    familyLineUnit T m ≫ (familyObj T).map f = 𝟙 _ ≫ familyLineUnit T m' := by
  rw [Category.id_comp, ← Functor.map_comp,
    SegalGamma.hom_zero_ext (SegalGamma.unitHom (m : ℕ) ≫ f) (SegalGamma.unitHom (m' : ℕ))]

/-- A change of label carries the image at a label of a point at the label zero to its image. -/
theorem familyTotalLabel_unit (n : SimplexCategory)
    (z : ((Codiagonal.total (T.obj (op n)) 0).obj (op ⦋0⦌)) _⦋0⦌) :
    ((familyTotalLabel T f n).app (op ⦋0⦌)).app (op ⦋0⦌)
        (((familyTotalLabel T (SegalGamma.unitHom (m : ℕ)) n).app (op ⦋0⦌)).app (op ⦋0⦌) z) =
      ((familyTotalLabel T (SegalGamma.unitHom (m' : ℕ)) n).app (op ⦋0⦌)).app (op ⦋0⦌) z := by
  unfold familyTotalLabel
  rw [← SegalGamma.hom_zero_ext (SegalGamma.unitHom (m : ℕ) ≫ f) (SegalGamma.unitHom (m' : ℕ)),
    Functor.map_comp]
  rfl

/-- A change of label of the lines at one index. -/
theorem familyObj_map_label (a : SimplexCategory) (K : Fin 1 → SimplexCategory) :
    ((curryMap ((familyObj T).map f)).app (op a)).app (op K) =
      (familyTotalLabel T f a).app (op (K 0)) :=
  (congrArg (fun t ↦ (Codiagonal.diagramMap t).app (lineIndex m (K 0)) ≫ _)
    (T.map_id (op a))).trans ((congrArg (· ≫ _)
      (NatTrans.congr_app (diagramFunctor.map_id (T.obj (op a))) _)).trans (Category.id_comp _))

/-- The pairs of ends of lines at a label are those of the total spaces. -/
theorem ends_totalAt (m : ℕ) (a : SimplexCategory) :
    ((familyObj T).obj (m : SegalGamma)).ends.app (op (lineLevel a)) =
      (lift (familyTotalEndAt T m 0) (familyTotalEndAt T m 1)).app (op a) :=
  (ends_app _ _).trans (CartesianMonoidalCategory.hom_ext _ _
    ((CartesianMonoidalCategory.lift_fst _ _).trans
      ((familyObj_map_family T m _ (lineLevel a)).trans (NatTrans.congr_app
        (CartesianMonoidalCategory.lift_fst (familyTotalEndAt T m 0) (familyTotalEndAt T m 1))
          (op a)).symm))
    ((CartesianMonoidalCategory.lift_snd _ _).trans
      ((familyObj_map_family T m _ (lineLevel a)).trans (NatTrans.congr_app
        (CartesianMonoidalCategory.lift_snd (familyTotalEndAt T m 0) (familyTotalEndAt T m 1))
          (op a)).symm)))

variable {T} {k₀ : 𝟙_ _ ⟶ Codiagonal.total (T.obj (op ⦋0⦌)) 0}
  {k : ∀ m : ℕ, 𝟙_ _ ⟶ Codiagonal.total (T.obj (op ⦋0⦌)) m}
  (hk : ∀ m : ℕ, k₀ ≫ familyTotalLabel T (SegalGamma.unitHom (m : ℕ)) ⦋0⦌ = k m)

/-- The pairs at one unit at a label. -/
abbrev pairsAt (k : ∀ m : ℕ, 𝟙_ _ ⟶ Codiagonal.total (T.obj (op ⦋0⦌)) m) (m : ℕ) :
    SimplexCategoryᵒᵖ ⥤ SSet.{0} :=
  hoPullbackFunctor (lift (familyTotalEndAt T m 0) (familyTotalEndAt T m 1)) (lift (k m) (k m))

/-- **The lines with both ends at one unit at a label as lines with ends at units.** -/
def lineOfPairAt (m : ℕ) (a : SimplexCategory) :
    (pairsAt k m).obj (op a) ⟶ (relHom (familyLineUnit T m)).obj (op (lineLevel a)) :=
  hoPullback.map (𝟙 _) (lift (k₀.app (op a)) (k₀.app (op a))) (𝟙 _)
    ((Category.comp_id _).trans ((ends_totalAt T m a).symm.trans (Category.id_comp _).symm))
    (have h : k₀.app (op a) ≫
        ((curryMap (familyLineUnit T m)).app (op ⦋0⦌)).app (op (lineLevel a)) =
        (k m).app (op a) :=
      (congrArg (_ ≫ ·) (familyObj_map_label T _ ⦋0⦌ (lineLevel a))).trans
        (NatTrans.congr_app (hk m) (op a))
    (Category.comp_id _).trans
      ((CartesianMonoidalCategory.lift_map _ _ _ _).trans (congrArg₂ lift h h)).symm)

/-- **They follow a change of label.** -/
theorem map_lineOfPairAt (a : SimplexCategory)
    (h₁ : (lift (familyTotalEndAt T m 0) (familyTotalEndAt T m 1)).app (op a) ≫
        (familyTotalLabel T f ⦋0⦌ ⊗ₘ familyTotalLabel T f ⦋0⦌).app (op a) =
      (familyTotalLabel T f ⦋1⦌).app (op a) ≫
        (lift (familyTotalEndAt T m' 0) (familyTotalEndAt T m' 1)).app (op a))
    (h₂ : (lift (k m) (k m)).app (op a) ≫
        (familyTotalLabel T f ⦋0⦌ ⊗ₘ familyTotalLabel T f ⦋0⦌).app (op a) =
      𝟙 ((𝟙_ (SimplicialObject SSet.{0})).obj (op a)) ≫ (lift (k m') (k m')).app (op a)) :
    hoPullback.map ((familyTotalLabel T f ⦋1⦌).app (op a)) (𝟙 _)
        ((familyTotalLabel T f ⦋0⦌ ⊗ₘ familyTotalLabel T f ⦋0⦌).app (op a)) h₁ h₂ ≫
        lineOfPairAt hk m' a =
      lineOfPairAt hk m a ≫ (relHomMap (𝟙 _) ((familyObj T).map f)
        (familyLineUnit_comp T f)).app (op (lineLevel a)) := by
  unfold lineOfPairAt relHomMap
  dsimp only [hoPullbackFunctor.map]
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans (Eq.trans ?_
    (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  have h : ∀ b : SimplexCategory, ((curryMap ((familyObj T).map f)).app (op b)).app
      (op (lineLevel a)) = (familyTotalLabel T f b).app (op a) := fun b ↦
    familyObj_map_label T f b (lineLevel a)
  refine hoPullback.map_congr _ _ ?_ ?_ ?_
  · exact (Category.comp_id _).trans ((h ⦋1⦌).symm.trans (Category.id_comp _).symm)
  · exact (Category.id_comp _).trans ((CartesianMonoidalCategory.lift_map _ _ _ _).trans
      ((congrArg₂ lift (by simp [curryMap_id]; exact Category.comp_id _)
        (by simp [curryMap_id]; exact Category.comp_id _)))).symm
  · exact (Category.comp_id _).trans
      ((congrArg₂ (· ⊗ₘ ·) (h ⦋0⦌) (h ⦋0⦌)).symm.trans (Category.id_comp _).symm)

variable (hT : ∀ n, IsTarget (T.obj n))

include hT

/-- The pairs at one unit of a family of targets are Kan complexes at every label. -/
theorem kanComplex_pairsAt (m : ℕ) (a : SimplexCategory) :
    SSet.KanComplex ((pairsAt k m).obj (op a)) :=
  have hM : ∀ (n : SimplexCategory) (r : ℕ),
      SSet.KanComplex ((Codiagonal.total (T.obj (op n)) r).obj (op a)) := fun n _ ↦
    Codiagonal.kanComplex_obj (hT (op n)) _
  have := hM ⦋1⦌ m
  have := hM ⦋0⦌ m
  have : SSet.KanComplex ((Codiagonal.total (T.obj (op ⦋0⦌)) m ⊗
    Codiagonal.total (T.obj (op ⦋0⦌)) m).obj (op a)) := kanComplex_tensor _ _
  have : SSet.KanComplex ((𝟙_ (SimplicialObject SSet.{0})).obj (op a)) :=
    kanComplex_of_isTerminal CartesianMonoidalCategory.isTerminalTensorUnit
  kanComplex_hoPullback _ _

/-- The lines with ends at units of a family of targets are Kan complexes at every label. -/
theorem kanComplex_linesAt (m : ℕ) (a : SimplexCategory) :
    SSet.KanComplex ((relHom (familyLineUnit T m)).obj (op (lineLevel a))) :=
  kanComplex_relHom_obj _ (fun _ ↦ Codiagonal.kanComplex_obj (hT _) _)
    (fun _ ↦ Codiagonal.kanComplex_obj (hT _) _) _

/-- **They are weakly equivalent.** -/
theorem isWeakEquivalence_lineOfPairAt (m : ℕ) (a : SimplexCategory) :
    HigherCat.IsWeakEquivalence (lineOfPairAt hk m a) := by
  have hM : ∀ (n : SimplexCategory) (r : ℕ),
      SSet.KanComplex ((Codiagonal.total (T.obj (op n)) r).obj (op a)) := fun n _ ↦
    Codiagonal.kanComplex_obj (hT (op n)) _
  have := hM ⦋1⦌ m
  have := hM ⦋0⦌ m
  have := hM ⦋0⦌ 0
  have : SSet.KanComplex ((𝟙_ (SimplicialObject SSet.{0})).obj (op a)) :=
    kanComplex_of_isTerminal CartesianMonoidalCategory.isTerminalTensorUnit
  have : SSet.KanComplex ((Codiagonal.total (T.obj (op ⦋0⦌)) m ⊗
      Codiagonal.total (T.obj (op ⦋0⦌)) m).obj (op a)) := kanComplex_tensor _ _
  have : SSet.KanComplex ((Codiagonal.total (T.obj (op ⦋0⦌)) 0).obj (op a) ⊗
      (Codiagonal.total (T.obj (op ⦋0⦌)) 0).obj (op a)) := kanComplex_tensor _ _
  have idW : ∀ X : SSet.{0}, HigherCat.IsWeakEquivalence (𝟙 X) := fun X ↦
    isWeakEquivalence_of_isIso _
  have hU := isWeakEquivalence_toUnit_totalEval_zero (hT (op ⦋0⦌)) a
  have h₂ : HigherCat.IsWeakEquivalence (toUnit ((Codiagonal.total (T.obj (op ⦋0⦌)) 0).obj
      (op a) ⊗ (Codiagonal.total (T.obj (op ⦋0⦌)) 0).obj (op a))) := by
    rw [CartesianMonoidalCategory.toUnit_unique (toUnit _)
      ((toUnit _ ⊗ₘ toUnit _) ≫ (λ_ (𝟙_ SSet.{0})).hom)]
    exact ((Bridge.isWeakEquivalence_iff _).1 (Canon.IsWeakEquivalence.tensorHom
      ((Bridge.isWeakEquivalence_iff _).2 hU) ((Bridge.isWeakEquivalence_iff _).2 hU))).comp
      (isWeakEquivalence_of_isIso _)
  refine isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (idW _)
    (h₂.of_comp_right ?_) (idW _) _ _
  exact (congrArg HigherCat.IsWeakEquivalence
    (CartesianMonoidalCategory.toUnit_unique _ (𝟙 (𝟙_ SSet.{0})))).mpr (idW _)

end Family

variable {Z : Canon.GammaSpace.{0} 3} (z₀ : ((levelsTotal Z 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌)

/-- The unit of a point at a label. -/
abbrev unitPointAt (m : ℕ) : ((levelsTotal Z m ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌ :=
  ((levelsTotalLabel (SegalGamma.unitHom (m : ℕ)) ⦋0⦌).app (op ⦋0⦌)).app (op ⦋0⦌) z₀

/-- The constant simplices on the units of a point at all labels. -/
theorem constantSimplex_unitPointAt (m : ℕ) :
    constantSimplex Z 0 z₀ ≫ familyTotalLabel (levels Z) (SegalGamma.unitHom (m : ℕ)) ⦋0⦌ =
      constantSimplex Z m (unitPointAt z₀ m) :=
  constantSimplex_levelsTotalLabel (SegalGamma.unitHom (m : ℕ)) rfl

/-- **Surfaces at a unit as lines with ends at units, at every label.** -/
abbrev lineOfSurfaceAt (m : ℕ) (a : SimplexCategory) :
    (surfaces Z m (unitPointAt z₀ m)).obj (op a) ⟶
      (relHom (familyLineUnit (levels Z) m)).obj (op (lineLevel a)) :=
  lineOfPairAt (constantSimplex_unitPointAt z₀) m a

/-- **Surfaces from lines at a label.** A family of lines with ends at units at a label comes from
a family of surfaces at the unit, which each change of label carries, up to homotopy, to every
family of surfaces with the image of the lines. -/
theorem exists_surfaces_label (hZ : Z.IsSymmetricMonoidalCompleteNFoldSegalSpace)
    (hZ' : Canon.IsInjectivelyFibrant Z) {m : ℕ} {W : SSet.{0}} (a : SimplexCategory)
    (x : W ⟶ (relHom (familyLineUnit (levels Z) m)).obj (op (lineLevel a))) :
    ∃ ψ : W ⟶ (surfaces Z m (unitPointAt z₀ m)).obj (op a),
      ∀ (m' : ℕ) (f : @Quiver.Hom SegalGamma _ (m : ℕ) (m' : ℕ))
        (φ : W ⟶ (surfaces Z m' (unitPointAt z₀ m')).obj (op a)),
        HomotopyClass.mk (φ ≫ lineOfSurfaceAt z₀ m' a) = HomotopyClass.mk (x ≫
          (relHomMap (𝟙 _) ((familyObj (levels Z)).map f)
            (familyLineUnit_comp (levels Z) f)).app (op (lineLevel a))) →
        HomotopyClass.mk (ψ ≫ (surfacesLabel f
            (familyTotalLabel_unit (levels Z) f ⦋0⦌ z₀)).app (op a)) =
          HomotopyClass.mk φ := by
  have hT : ∀ n, IsTarget ((levels Z).obj n) := fun n ↦ isTarget_levels hZ hZ' n
  have : ∀ r, SSet.KanComplex ((pairsAt (T := levels Z)
      (fun m ↦ constantSimplex Z m (unitPointAt z₀ m)) r).obj (op a)) := fun r ↦
    kanComplex_pairsAt (k := fun m ↦ constantSimplex Z m (unitPointAt z₀ m)) hT r a
  have := fun r ↦ kanComplex_linesAt hT r a
  have hw := fun r ↦ isWeakEquivalence_lineOfPairAt (constantSimplex_unitPointAt z₀) hT r a
  obtain ⟨g, -, hg⟩ := (hw m).exists_homotopyInverse
  refine ⟨x ≫ g, fun m' f φ hφ ↦ eq_of_comp_isWeakEquivalence (hw m') (Eq.trans ?_ hφ.symm)⟩
  unfold surfacesLabel
  dsimp only [hoPullbackFunctor.map]
  refine (congrArg HomotopyClass.mk ((Category.assoc _ _ _).trans
    (congrArg ((x ≫ g) ≫ ·) (map_lineOfPairAt f (constantSimplex_unitPointAt z₀) a _ _)))).trans ?_
  refine (congrArg HomotopyClass.mk (Category.assoc _ _ _).symm).trans
    (HomotopyClass.mk_comp_congr_left ?_ _)
  exact (congrArg HomotopyClass.mk (Category.assoc _ _ _)).trans
    ((HomotopyClass.mk_comp_congr_right x hg).trans (congrArg HomotopyClass.mk (Category.comp_id x)))

end FusionFieldTheory.CosliceTwo
