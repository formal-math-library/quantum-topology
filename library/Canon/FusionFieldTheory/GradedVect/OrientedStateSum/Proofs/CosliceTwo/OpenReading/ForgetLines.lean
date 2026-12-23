/-
Lines of surfaces which forget a structure, read in the base through a part of the target.
-/
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.BaseLineValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.BaseValues
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.LabelFamilies
import Canon.FusionFieldTheory.GradedVect.OrientedStateSum.Proofs.CosliceTwo.OpenReading.NaturalJoins
import Canon.FusionFieldTheory.Proofs.Components.ReplacementInclusion

/-!
# Lines which forget, from the truncation

A theory in the two-level lax coslice lies below, in the fibrant model of the truncation of a
target, over a theory which forgets a structure.  The part of the target is a union of components,
so already its lines in the model of the part forget, and with them the lines of the natural
surfaces in the base.

## Main results

* `FusionFieldTheory.CosliceTwo.sameClass_of_postcomp_componentInclusion`: component inclusions
  cancel.
* `FusionFieldTheory.CosliceTwo.sameClass_forget_of_truncation`: **the lines forget.**
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace
open CartesianMonoidalCategory (lift)
open FusionFieldTheory.Extension (modelUnit modelHom)
open FusionFieldTheory.Stabilise
open CobordismLow.Local (IsTarget model)
open CobordismLow.DualLink (IsComponentInclusion)

noncomputable section

namespace FusionFieldTheory.CosliceTwo

/-- A levelwise inclusion of components of fibrant diagrams cancels on the right. -/
theorem sameClass_of_postcomp_componentInclusion {J : Type} [SmallCategory J]
    {B Y Y' : J ⥤ SSet.{0}} (hY : Canon.IsInjectivelyFibrant Y)
    (hY' : Canon.IsInjectivelyFibrant Y') {k : Y ⟶ Y'}
    (hk : ∀ j, IsComponentInclusion (k.app j)) {f g : B ⟶ Y}
    (h : SameClass (f ≫ k) (g ≫ k)) : SameClass f g := by
  obtain ⟨H, h₀, h₁⟩ := exists_homotopy_of_sameClass hY' h
  have hl : ∀ j, ∃ G : B.obj j ⊗ Δ[1] ⟶ Y.obj j, G ≫ k.app j = H.app j := fun j ↦ by
    refine (hk j).exists_lift _ fun ⟨t, c⟩ ↦ ?_
    obtain ⟨e, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective c
    fin_cases e
    · exact ⟨(f.app j).app _ t, (congrArg (fun φ : B.obj j ⟶ Y'.obj j ↦ φ.app (op ⦋0⦌) t)
        (h₀ j)).symm⟩
    · exact ⟨(g.app j).app _ t, (congrArg (fun φ : B.obj j ⟶ Y'.obj j ↦ φ.app (op ⦋0⦌) t)
        (h₁ j)).symm⟩
  choose G hG using hl
  let G' : B ⋙ tensorRight (Δ[1] : SSet.{0}) ⟶ Y :=
    { app := G
      naturality := fun j j' u ↦ by
        have := (hk j').mono
        rw [← cancel_mono (k.app j'), Category.assoc, Category.assoc, hG, k.naturality,
          ← Category.assoc (G j), hG]
        exact H.naturality u }
  refine sameClass_of_homotopy hY G' (fun j ↦ ?_) fun j ↦ ?_ <;> have := (hk j).mono
  · rw [← cancel_mono (k.app j), Category.assoc, hG, h₀ j, NatTrans.comp_app]
  · rw [← cancel_mono (k.app j), Category.assoc, hG, h₁ j, NatTrans.comp_app]

variable {P P' A B : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}

/-- Maps of resolutions compose. -/
theorem resolutionMap_comp {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} (φ : A ⟶ B)
    (ψ : B ⟶ C) : resolutionMap (φ ≫ ψ) = resolutionMap φ ≫ resolutionMap ψ := by
  rw [resolutionMap, resolutionMap, resolutionMap, Functor.map_comp, cobar.map_comp,
    Functor.whiskerRight_comp, Functor.map_comp]
  rfl

/-- Inclusions of components give inclusions of components of lines. -/
theorem isComponentInclusion_gammaLines (φ : A ⟶ B)
    (hφ : ∀ m K, IsComponentInclusion ((φ.app m).app K)) (n : SimplexCategoryᵒᵖ) :
    IsComponentInclusion ((gammaLines φ).app n) := by
  let K := lineLevelFunctor.op.obj n
  change IsComponentInclusion ((relHomMap (u := gammaUnit A) (u' := gammaUnit B)
    (φ.app ((0 : ℕ) : SegalGamma)) (φ.app ((1 : ℕ) : SegalGamma)) (φ.naturality _)).app K)
  dsimp only [relHomMap, hoPullbackFunctor.map]
  exact IsComponentInclusion.hoPullback_map (hφ _ _) ((hφ _ _).tensorHom (hφ _ _))
    ((hφ _ _).tensorHom (hφ _ _)) _ _

/-- Lines which forget after a map to a target and a resolution forget in the target. -/
theorem sameClass_gammaLines_of_componentInclusion (φ : A ⟶ B)
    (hφ : ∀ m K, IsComponentInclusion ((φ.app m).app K))
    (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K))
    (kB : ∀ (m : SegalGamma) K, SSet.KanComplex ((B.obj m).obj K))
    {C : SimplexCategoryᵒᵖ ⥤ SSet.{0}}
    {f g : C ⟶ lineDiagram (gammaUnit (symmMonoidalFun.resolution A))}
    (h : SameClass
      (f ≫ gammaLines (resolutionMap φ) ≫
        Canon.InjectiveReplacement.unit (lineDiagram (gammaUnit (symmMonoidalFun.resolution B))))
      (g ≫ gammaLines (resolutionMap φ) ≫ Canon.InjectiveReplacement.unit _)) :
    SameClass
      (f ≫ Canon.InjectiveReplacement.unit (lineDiagram (gammaUnit (symmMonoidalFun.resolution A))))
      (g ≫ Canon.InjectiveReplacement.unit _) := by
  have kA' := fun m K ↦ symmMonoidalFun.kanComplex_resolution_obj_obj A m K
  have kB' := fun m K ↦ symmMonoidalFun.kanComplex_resolution_obj_obj B m K
  have kl : ∀ {E : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
      (_ : ∀ (m : SegalGamma) K, SSet.KanComplex ((E.obj m).obj K)) (n : SimplexCategoryᵒᵖ),
      SSet.KanComplex ((lineDiagram (gammaUnit E)).obj n) := fun kE n ↦
    kanComplex_relHom_obj _ (kE _) (kE _) _
  let R : ∀ {E E' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)} (ψ : E ⟶ E'),
      Canon.InjectiveReplacement.obj (lineDiagram (gammaUnit E)) ⟶
        Canon.InjectiveReplacement.obj (lineDiagram (gammaUnit E')) := fun ψ ↦
    Canon.InjectiveReplacement.map (gammaLines ψ)
  let uA := symmMonoidalFun.resolutionUnit (n := 0 + 2) A
  let uB := symmMonoidalFun.resolutionUnit (n := 0 + 2) B
  have hA := Canon.InjectiveReplacement.isInjectivelyFibrant (kl kA)
  have hA' := Canon.InjectiveReplacement.isInjectivelyFibrant (kl kA')
  have hB := Canon.InjectiveReplacement.isInjectivelyFibrant (kl kB)
  have hB' := Canon.InjectiveReplacement.isInjectivelyFibrant (kl kB')
  have w : ∀ {E : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
      (_ : ∀ (m : SegalGamma) K, SSet.KanComplex ((E.obj m).obj K)),
      Canon.IsLevelwiseWeakEquivalence (R (symmMonoidalFun.resolutionUnit (n := 0 + 2) E)) :=
    fun {E} kE n ↦ by
    refine (Canon.IsWeakEquivalence.comp_iff_right
      (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ n)).1 ?_
    refine (congrArg Canon.IsWeakEquivalence
      (NatTrans.congr_app (Canon.InjectiveReplacement.unit_map
        (gammaLines (symmMonoidalFun.resolutionUnit (n := 0 + 2) E))) n)).mpr ?_
    exact (isLevelwiseWeakEquivalence_gammaLines _ kE
      (fun m K ↦ symmMonoidalFun.kanComplex_resolution_obj_obj E m K)
      (fun m K ↦ symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app E m K) n).comp
        (Canon.InjectiveReplacement.isLevelwiseWeakEquivalence_unit _ n)
  have e : R uA ≫ R (resolutionMap φ) = R φ ≫ R uB := by
    simp only [R, ← Canon.InjectiveReplacement.map_comp, ← gammaLines_comp, uA, uB,
      resolutionUnit_comp_resolutionMap]
  let η := Canon.InjectiveReplacement.unit (lineDiagram (gammaUnit (symmMonoidalFun.resolution A)))
  have hη : gammaLines (resolutionMap φ) ≫ Canon.InjectiveReplacement.unit _ =
      η ≫ R (resolutionMap φ) :=
    (Canon.InjectiveReplacement.unit_map (gammaLines (resolutionMap φ))).symm
  rw [hη, ← Category.assoc f, ← Category.assoc g] at h
  obtain ⟨f₁, hf⟩ := exists_sameClass_lift hA hA' (w kA) (f ≫ η)
  obtain ⟨g₁, hg⟩ := exists_sameClass_lift hA hA' (w kA) (g ≫ η)
  have key : SameClass ((f₁ ≫ R φ) ≫ R uB) ((g₁ ≫ R φ) ≫ R uB) := by
    have hf' := Canon.mapSpace.π₀_mk_ofHom_comp_right hf (R (resolutionMap φ))
    have hg' := Canon.mapSpace.π₀_mk_ofHom_comp_right hg (R (resolutionMap φ))
    simp only [Category.assoc, uA, uB] at hf' hg' h e ⊢
    rw [e] at hf' hg'
    exact hf'.trans (h.trans hg'.symm)
  have hcancel := sameClass_of_postcomp_componentInclusion hA hB
    (fun n ↦ isComponentInclusion_replacementMap
      (fun n ↦ isComponentInclusion_gammaLines φ hφ n) n)
    (sameClass_of_postcomp hB hB' (w kB) key)
  exact hf.symm.trans ((Canon.mapSpace.π₀_mk_ofHom_comp_right hcancel (R uA)).trans hg)

variable {GZ : Canon.GammaSpace.{0} 3} {z₀ : ((levelsTotal GZ 0 ⦋0⦌).obj (op ⦋0⦌)) _⦋0⦌}
  (hB : ∀ n, IsTarget ((baseFamily (firstTwo.obj GZ)).obj n))
  {D A : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
  (kD : ∀ (m : SegalGamma) K, SSet.KanComplex (((D ⋙ truncation 2 1).obj m).obj K))
  (kA : ∀ (m : SegalGamma) K, SSet.KanComplex ((A.obj m).obj K))
  {ι : D ⟶ A} (hι : ∀ m K, IsComponentInclusion ((ι.app m).app K))
  (Φ : D ⟶ ofGammaSpace GZ)
  (hΦ : ∀ m K, HigherCat.IsWeakEquivalence ((Φ.app m).app K))
  (hF : IsTarget (firstTwo.obj GZ))
  {r : doubleBase (firstTwo.obj GZ) ⟶ Functor.curry.obj (model (D ⋙ truncation 2 1))}
  (hr : Functor.whiskerRight Φ (truncation 2 1) ≫ doubleUnit (firstTwo.obj GZ) ≫ r =
    modelUnit (D ⋙ truncation 2 1))

include hB kD kA hι hΦ hF hr in
/-- **Lines which forget, from the truncation.**  When the theory below of a theory in the
two-level lax coslice forgets a structure, so do the lines of its natural surfaces in the base. -/
theorem sameClass_forget_of_truncation {P P' : SegalGamma ⥤ NUpleSimplicialSpace.{0} (0 + 2)}
    {P₃ : SegalGamma ⥤ NUpleSimplicialSpace.{0} (1 + 2)}
    {F : P ⟶ P'} {s : P' ⟶ P} (hs : s ≫ F = 𝟙 P') {t : P' ⟶ P₃ ⋙ truncation 2 1}
    {T₃ : P ⟶ P₃ ⋙ truncation 2 1} (ht : F ≫ t = T₃)
    (T : (symmMonoidalFun P (familyObj (levels GZ))).Obj) (Z₃ : (symmMonoidalFun P₃ A).Obj)
    (hT : SSet.π₀.mk (X := (symmMonoidalFun P
          (Functor.curry.obj (model (A ⋙ truncation 2 1)))).core)
        (symmMonoidalFun.postcompObj
          ((forget GZ ≫ r) ≫ modelHom (Functor.whiskerRight ι (truncation 2 1))) T) =
      SSet.π₀.mk (symmMonoidalFun.postcompObj (modelUnit (A ⋙ truncation 2 1))
        ((truncationPrecomp T₃ A).app (op ⦋0⦌) Z₃)))
    {g : lineDiagram (gammaUnit P) ⟶ surfaces GZ 1 (totalUnitPoint z₀)}
    (hg : SameClass (g ≫ surfaceLines z₀ ≫
        gammaLines (symmMonoidalFun.resolutionUnit (n := 0 + 2) (familyObj (levels GZ))) ≫
          Canon.InjectiveReplacement.unit _)
      (gammaLines (symmMonoidalFun.strictify T) ≫ Canon.InjectiveReplacement.unit _)) :
    SameClass (g ≫ baseLines z₀) (gammaLines F ≫ gammaLines s ≫ g ≫ baseLines z₀) := by
  subst ht
  let ν := modelHom (Functor.whiskerRight ι (truncation 2 1))
  let MA := Functor.curry.obj (model (A ⋙ truncation 2 1))
  let MD := Functor.curry.obj (model (D ⋙ truncation 2 1))
  let W : P' ⟶ symmMonoidalFun.resolution (n := 0 + 2) MA :=
    (t ≫ Functor.whiskerRight (symmMonoidalFun.strictify Z₃) (truncation 2 1) ≫
      resolutionTruncation A) ≫ resolutionMap (modelUnit (A ⋙ truncation 2 1))
  have kMA : ∀ (m : SegalGamma) K, SSet.KanComplex ((MA.obj m).obj K) := fun m K ↦
    (Canon.InjectiveReplacement.isInjectivelyFibrant fun d ↦ kA d.1 _).kanComplex_obj (m, K)
  have kMD : ∀ (m : SegalGamma) K, SSet.KanComplex ((MD.obj m).obj K) := fun m K ↦
    (Canon.InjectiveReplacement.isInjectivelyFibrant fun d ↦ kD d.1 d.2).kanComplex_obj (m, K)
  have hν : ∀ m K, IsComponentInclusion ((ν.app m).app K) := fun m K ↦
    isComponentInclusion_replacementMap (fun d ↦ hι d.1 _) (m, K)
  let η := Canon.InjectiveReplacement.unit
    (lineDiagram (gammaUnit (symmMonoidalFun.resolution (n := 0 + 2) MA)))
  have h := sameClass_gammaLines_strictify
    (Canon.InjectiveReplacement.isInjectivelyFibrant fun n ↦ kanComplex_relHom_obj _
      (fun K ↦ symmMonoidalFun.kanComplex_resolution_obj_obj MA _ K)
      (fun K ↦ symmMonoidalFun.kanComplex_resolution_obj_obj MA _ K) _) η hT
  have e₂ : symmMonoidalFun.strictify (symmMonoidalFun.postcompObj (modelUnit (A ⋙ truncation 2 1))
      ((truncationPrecomp (F ≫ t) A).app (op ⦋0⦌) Z₃)) = F ≫ W :=
    (strictify_postcompObj _ _).trans ((congrArg (· ≫ resolutionMap _)
      (strictify_truncationPrecomp (F ≫ t) Z₃)).trans (by simp only [W, Category.assoc]))
  rw [e₂, strictify_postcompObj, resolutionMap_comp (forget GZ ≫ r) ν,
    ← Category.assoc (symmMonoidalFun.strictify T), gammaLines_comp, gammaLines_comp F,
    Category.assoc, Category.assoc] at h
  have hFs : gammaLines (F ≫ s ≫ symmMonoidalFun.strictify T ≫ resolutionMap (forget GZ ≫ r)) =
      gammaLines F ≫ gammaLines s ≫
        gammaLines (symmMonoidalFun.strictify T ≫ resolutionMap (forget GZ ≫ r)) := by
    simp only [gammaLines_comp]
  have key : SameClass
      (gammaLines (symmMonoidalFun.strictify T ≫ resolutionMap (forget GZ ≫ r)) ≫
        gammaLines (resolutionMap ν) ≫ η)
      (gammaLines (F ≫ s ≫ symmMonoidalFun.strictify T ≫ resolutionMap (forget GZ ≫ r)) ≫
        gammaLines (resolutionMap ν) ≫ η) := by
    have h' := Canon.mapSpace.π₀_mk_ofHom_comp_left (gammaLines F ≫ gammaLines s) h
    have e' : (gammaLines F ≫ gammaLines s) ≫ gammaLines F ≫ gammaLines W ≫ η =
        gammaLines F ≫ gammaLines W ≫ η := by
      rw [Category.assoc, ← gammaLines_comp_assoc s F, hs, gammaLines_id, Category.id_comp]
    rw [e'] at h'
    rw [hFs, Category.assoc, Category.assoc]
    simp only [Category.assoc] at h'
    exact h.trans h'.symm
  have wr : ∀ m K, HigherCat.IsWeakEquivalence ((r.app m).app K) := fun m K ↦ by
    have u := (hΦ m _).comp (isWeakEquivalence_doubleUnit hF m K)
    refine HigherCat.IsWeakEquivalence.of_comp_left u ?_
    refine (congrArg HigherCat.IsWeakEquivalence ((Category.assoc _ _ _).trans
      (NatTrans.congr_app (NatTrans.congr_app hr m) K))).mpr ?_
    exact Extension.isWeakEquivalence_modelUnit _ m K
  refine sameClass_forget hB hs (ε := symmMonoidalFun.resolutionUnit (n := 0 + 2) _)
    (α := symmMonoidalFun.strictify T) (resolutionMap (forget GZ ≫ r))
    (r ≫ symmMonoidalFun.resolutionUnit (n := 0 + 2) MD) ?_
    (fun m K ↦ symmMonoidalFun.kanComplex_resolution_obj_obj MD m K)
    (fun m K ↦ (wr m K).comp (symmMonoidalFun.isWeakEquivalence_resolutionUnit_app_app MD m K))
    (α₀ := s ≫ symmMonoidalFun.strictify T ≫ resolutionMap (forget GZ ≫ r))
    (sameClass_gammaLines_of_componentInclusion ν hν kMD kMA key) hg
  rw [resolutionUnit_comp_resolutionMap, Category.assoc]
  rfl

end FusionFieldTheory.CosliceTwo
