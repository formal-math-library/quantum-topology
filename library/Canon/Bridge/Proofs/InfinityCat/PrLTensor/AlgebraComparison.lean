import Canon.Bridge.Proofs.InfinityCat.PrLTensor.ClassifyingAlgebra
import Canon.Bridge.Proofs.InfinityCat.PrLTensor.TransformationLift
import Canon.InfinityCat.PrLModules
import Canon.Lemmas.InfinityCat.CoCartesianHomotopy
import Canon.Lemmas.InfinityCat.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.ModuleCategory.PrescribedEnds
import Canon.Lemmas.InfinityCat.PrLTensor.FunctorOfMap

/-!
# Maps of algebras among presentable infinity-categories from monoidal functors

Let two algebras among presentable infinity-categories classify symmetric monoidal
infinity-categories, and let a symmetric monoidal functor between these preserve small colimits
over `{*, 1}`.  It comes from a transformation of the diagrams of the algebras, which lifts to the
operad of presentable infinity-categories and so is a map of algebras with the given functor
underneath.

See more: Lurie, *Higher algebra*, Remark 4.8.1.9.

## Main results

* `InfinityCat.PrLTensor.exists_isFunctorOfMap`: the map of algebras that is the functor.
* `InfinityCat.PrLTensor.exists_algebraEdge`: the map of algebras with the functor underneath.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet

noncomputable section

namespace InfinityCat

/-- The arrow of an edge between given vertices. -/
theorem arrowOfEdge_eq_mk_cast {x y x' y' : CatInfty.{u} _⦋0⦌} (e : Edge x y) (hx : x = x')
    (hy : y = y') (f : (CatInfty.obj x').obj ⟶ (CatInfty.obj y').obj)
    (hf : f = eqToHom (congrArg (fun v => (CatInfty.obj v).obj) hx.symm) ≫
      (CatInfty.functor e).hom ≫ eqToHom (congrArg (fun v => (CatInfty.obj v).obj) hy)) :
    Straightening.arrowOfEdge (C := CatObj.{u}) e.edge =
      Arrow.mk (show (EnrichedFunctor.obj x' ⟨⟨0⟩⟩ : CatObj.{u}) ⟶ EnrichedFunctor.obj y' ⟨⟨0⟩⟩
        from f) := by
  subst hx hy hf
  refine (CatTransfer.arrowOfEdge_edge e).trans (congrArg Arrow.mk ?_)
  exact ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- Whiskering the initial vertex into an interval is the start of the cylinder. -/
theorem whiskerLeft_δ_one (O : SSet.{u}) :
    O ◁ (SSet.stdSimplex.δ 1 : Δ[0] ⟶ Δ[1]) = fst O Δ[0] ≫ ι₀ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  ext d ⟨x, y⟩
  refine SSet.stdSimplex.ext _ _ fun l => ?_
  show (Fin.succAbove (1 : Fin 2) (SSet.stdSimplex.asOrderHom y l) : Fin 2) = 0
  rw [Subsingleton.elim (α := Fin 1) (SSet.stdSimplex.asOrderHom y l) 0]
  rfl

/-- Whiskering the final vertex into an interval is the end of the cylinder. -/
theorem whiskerLeft_δ_zero (O : SSet.{u}) :
    O ◁ (SSet.stdSimplex.δ 0 : Δ[0] ⟶ Δ[1]) = fst O Δ[0] ≫ ι₁ := by
  refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
  ext d ⟨x, y⟩
  refine SSet.stdSimplex.ext _ _ fun l => ?_
  show (Fin.succAbove (0 : Fin 2) (SSet.stdSimplex.asOrderHom y l) : Fin 2) = 1
  rw [Subsingleton.elim (α := Fin 1) (SSet.stdSimplex.asOrderHom y l) 0]
  rfl

namespace PrLTensor

variable {A A' : (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u} : SSet.{u + 1}) _⦋0⦌}

/-- A transformation in the operad between two algebras over the identity is a map of
algebras. -/
theorem exists_algebraEdge_of_transformation (t : NFin.{u + 1} ⊗ Δ[1] ⟶ PrLTensor.{w, u})
    (htp : t ≫ proj = fst _ _) (h₀ : ι₀ ≫ t = algebraSection proj A)
    (h₁ : ι₁ ≫ t = algebraSection proj A') :
    ∃ h : Edge A A', (h.map (operadAlgebras (𝟙 NFin.{u + 1}) proj.{w, u}).ι).edge =
      yonedaEquiv (MonoidalClosed.curry t) := by
  let O := NFin.{u + 1}
  have hv : ∀ f : O ⟶ PrLTensor.{w, u}, homVertexEquiv O PrLTensor.{w, u} f =
      SSet.yonedaEquiv (MonoidalClosed.curry (fst O Δ[0] ≫ f)) := homVertexEquiv_eq_yonedaEquiv
  have hA : ∀ B : (operadAlgebras (𝟙 O) proj.{w, u} : SSet.{u + 1}) _⦋0⦌,
      homVertexEquiv O PrLTensor.{w, u} (algebraSection proj B) = B.1 :=
    fun B => Equiv.apply_symm_apply _ _
  have e₁ : ((ihom O).obj PrLTensor.{w, u}).δ 1 (SSet.yonedaEquiv (MonoidalClosed.curry t)) =
      A.1 := by
    rw [δ_yonedaEquiv_curry, whiskerLeft_δ_one, Category.assoc, h₀]
    exact (hv _).symm.trans (hA A)
  have e₀ : ((ihom O).obj PrLTensor.{w, u}).δ 0 (SSet.yonedaEquiv (MonoidalClosed.curry t)) =
      A'.1 := by
    rw [δ_yonedaEquiv_curry, whiskerLeft_δ_zero, Category.assoc, h₁]
    exact (hv _).symm.trans (hA A')
  have hfib : MonoidalClosed.curry t ≫ (ihom O).map proj =
      SSet.const (homVertexEquiv O NFin.{u + 1} (𝟙 O)) := by
    rw [← MonoidalClosed.curry_natural_right, htp, ← whiskerLeft_fst (X := O)
        (SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)),
      MonoidalClosed.curry_natural_left, homVertexEquiv_eq_yonedaEquiv, Category.comp_id]
    exact (congrArg (_ ≫ ·) ((SSet.yonedaEquiv.symm_apply_apply _).symm.trans
      (SSet.yonedaEquiv_symm_zero _))).trans (comp_const _ _)
  have hfull : ∀ y : (Δ[1] : SSet.{u + 1}) _⦋0⦌, (MonoidalClosed.curry t).app _ y ∈
      {x | IsOperadMap (𝟙 O) proj.{w, u} ((homVertexEquiv O PrLTensor.{w, u}).symm x)} := by
    intro y
    obtain ⟨i, rfl⟩ : ∃ i : Fin 2, y = (Δ[1] : SSet.{u + 1}).δ i
        (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) := by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
      fin_cases i
      · exact ⟨1, SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl⟩
      · exact ⟨0, SSet.stdSimplex.ext _ _ fun l => by fin_cases l; rfl⟩
    have hn := SSet.δ_naturality_apply (MonoidalClosed.curry t) i
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))
    fin_cases i
    · exact (congrArg (fun m => IsOperadMap (𝟙 O) proj.{w, u}
        ((homVertexEquiv O PrLTensor.{w, u}).symm m)) (hn.trans e₀)).mpr
          (isOperadMap_algebraSection _ A')
    · exact (congrArg (fun m => IsOperadMap (𝟙 O) proj.{w, u}
        ((homVertexEquiv O PrLTensor.{w, u}).symm m)) (hn.trans e₁)).mpr
          (isOperadMap_algebraSection _ A)
  let m : Δ[1] ⟶ (operadAlgebras (𝟙 O) proj.{w, u} : SSet.{u + 1}) :=
    Subcomplex.lift (MonoidalClosed.curry t)
      (le_inf (range_le_fibre _ _ _ hfib) (range_le_fullSubcomplex _ hfull))
  have hm : (operadAlgebras (𝟙 O) proj.{w, u}).ι.app _ (SSet.yonedaEquiv m) =
      SSet.yonedaEquiv (MonoidalClosed.curry t) :=
    (SSet.yonedaEquiv_comp m _).symm.trans (congrArg SSet.yonedaEquiv (Subcomplex.lift_ι _ _))
  refine ⟨Edge.mk (SSet.yonedaEquiv m) (Subtype.ext ?_) (Subtype.ext ?_), hm⟩
  · exact (SSet.δ_naturality_apply (operadAlgebras (𝟙 O) proj.{w, u}).ι 1 _).trans
      ((congrArg _ hm).trans e₁)
  · exact (SSet.δ_naturality_apply (operadAlgebras (𝟙 O) proj.{w, u}).ι 0 _).trans
      ((congrArg _ hm).trans e₀)

/-- **A symmetric monoidal functor that preserves small colimits over `{*, 1}` comes from a map of
the classifying algebras.** -/
theorem exists_isFunctorOfMap {X X' : SSet.{u}} {q : X ⟶ NFin.{u}} {q' : X' ⟶ NFin.{u}}
    {c : catElements (algebraDiagram A) ⟶ X} {c' : catElements (algebraDiagram A') ⟶ X'}
    (g : X ⟶ X') (hg : IsSymMonFunctor q q' g)
    (hA : IsClassifyingEquivalence (algebraDiagram A) q c)
    (hA' : IsClassifyingEquivalence (algebraDiagram A') q' c')
    (hgc : SSet.PreservesSmallColimits.{w} (fibreMap g hg.1 (NFin.pt.{u} 1))) :
    ∃ h : Edge A A', IsFunctorOfMap h c c' q' g := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have := hA.1.1
  have := hA'.1.1
  obtain ⟨hcq, hcc, -⟩ := CatTransfer.exists_inverse_preserving
    (isCoCartesianFibration_catElementsProj (algebraDiagram A)) hA.1 hA.2
  obtain ⟨χ, h₀, h₁, hχ⟩ := exists_connectsMaps hA' (g := c ≫ g)
    (by rw [Category.assoc, hg.1, hcq]) fun e he => hg.2 _ (hcc _ he)
  let r := LeftStraighten.Family.uliftTensorIso NFin.{u} ⦋1⦌
  let k : shape.{u} _⦋0⦌ := ⟨NFin.pt.{u} 1⟩
  have ha := isOperadMap_algebraSection proj.{w, u} A
  have ha' := isOperadMap_algebraSection proj.{w, u} A'
  let e : Edge ((algebraDiagram A).app (op ⦋0⦌) k) ((algebraDiagram A').app (op ⦋0⦌) k) :=
    ((Edge.mk (verticalEdge k) (δ_verticalEdge k).1 (δ_verticalEdge k).2).map (r.hom ≫ χ)).ofEq
      (app_end_vertex (r.hom ≫ χ) 0 h₀.symm k) (app_end_vertex (r.hom ≫ χ) 1 h₁.symm k)
  have hrel := hχ.areNaturallyEquivalentOver hA'.1 (NFin.pt.{u} 1) e (congrArg
    (fun y => χ.app (op ⦋1⦌) ⟨y⟩) (Prod.ext (SSet.yonedaEquiv_const_one (NFin.pt.{u} 1)).symm
      CatTransfer.intervalEdge_zero_one))
  -- the component preserves small colimits
  let α := elements.fibreInclusion CatObj.forget (algebraDiagram A) (NFin.pt.{u} 1) ≫
    fibreMap c hA.2.1 _
  let α' := elements.fibreInclusion CatObj.forget (algebraDiagram A') (NFin.pt.{u} 1) ≫
    fibreMap c' hA'.2.1 _
  have := (isCoCartesianFibration_catElementsProj (algebraDiagram A)).1
  have := (isCoCartesianFibration_catElementsProj (algebraDiagram A')).1
  have hα : IsEquivalence α :=
    (isEquivalence_fibreInclusion _ _).comp (hA.2.isEquivalence_fibreMap _)
  have hα' : IsEquivalence α' :=
    (isEquivalence_fibreInclusion _ _).comp (hA'.2.isEquivalence_fibreMap _)
  have hsq : AreNaturallyEquivalent (α ≫ fibreMap g hg.1 _) ((CatInfty.functor e).hom ≫ α') := by
    obtain ⟨U, u₀, u₁, hU, hUi⟩ := hrel.exists_invertibleTransformation
    refine areNaturallyEquivalent_fibre U (u₀.trans ?_) (u₁.trans ?_) ?_ hUi
    · simp only [α, Category.assoc, Straightening.fibreMap_ι]
      rfl
    · simp only [α']
      rfl
    · refine hU.trans ((congrArg (fst _ _ ≫ ·) ?_).trans (comp_const _ _))
      rw [Category.assoc, Category.assoc, hg.1, hA.2.1]
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (fibre_ι_comp _ _)).trans
        (comp_const _ _))
  have : Quasicategory (CatInfty.obj ((algebraDiagram A').app (op ⦋0⦌) k)).obj :=
    (CatInfty.obj _).property
  have : Quasicategory (CatInfty.obj ((diagram (algebraSection proj.{w, u} A')).app (op ⦋0⦌)
      ⟨NFin.pt.{u} 1⟩)).obj := (CatInfty.obj _).property
  have : Quasicategory (CatInfty.obj ((algebraDiagram A).app (op ⦋0⦌) k)).obj :=
    (CatInfty.obj _).property
  have : Quasicategory (elements.value CatObj.forget (algebraDiagram A) (NFin.pt.{u} 1)) := hα.1
  have hV : IsPresentable.{w} (CatInfty.obj ((algebraDiagram A').app (op ⦋0⦌) k)).obj := by
    obtain ⟨E, hE, -⟩ := exists_isEquivalence_diagramFunctor_rho ha' 1 0
    exact hE.isPresentable_iff.1 ((vertexFamily _).2 _).isPresentable
  have hc : SSet.PreservesSmallColimits.{w} (CatInfty.functor e).hom := by
    obtain ⟨q₁, q₂, R, hR, hR'⟩ := id hα'
    have hRe : IsEquivalence R := ⟨q₂, q₁, α', hR'.symm, hR.symm⟩
    have h := (hsq.comp_right R).trans ((congrArg (fun f => AreNaturallyEquivalent f _)
      (Category.assoc _ _ _).symm).mp (hR.symm.comp_left (CatInfty.functor e).hom))
    have h' : AreNaturallyEquivalent ((α ≫ fibreMap g hg.1 _) ≫ R) (CatInfty.functor e).hom :=
      (congrArg (AreNaturallyEquivalent _) (Category.comp_id _)).mp h
    exact preservesSmallColimits_of_areNaturallyEquivalent (fun _ hK => hV.hasColimitsOfShape hK)
      (PresentableObj.preservesSmallColimits_comp (PresentableObj.preservesSmallColimits_comp
        hα.preservesSmallColimits hgc) hRe.preservesSmallColimits) h'
  have he : Straightening.arrowOfEdge (C := CatObj.{u}) ((r.hom ≫ χ).app _ (verticalEdge k)) =
      Arrow.mk (show (EnrichedFunctor.obj ((algebraDiagram A).app (op ⦋0⦌) k) ⟨⟨0⟩⟩ : CatObj.{u}) ⟶
        EnrichedFunctor.obj ((algebraDiagram A').app (op ⦋0⦌) k) ⟨⟨0⟩⟩ from
          (CatInfty.functor e).hom) :=
    CatTransfer.arrowOfEdge_edge e
  -- the lift to the operad
  obtain ⟨t, htp, ht₀, ht₁, T, hT₀, hT₁, hTa, hTb, hT⟩ := exists_lift_homotopy (r.hom ≫ χ) h₀.symm
    h₁.symm ha ha' fun f hf => by
      have := hc
      obtain rfl := Arrow.mk_injective _ _ (he.symm.trans hf)
      exact this
  obtain ⟨j, hj, hj'⟩ := NFin.exists_inv_ofULift.{u}
  obtain ⟨h, hh⟩ := exists_algebraEdge_of_transformation (A := A) (A' := A') (j ▷ Δ[1] ≫ t)
    (by rw [Category.assoc, htp, whiskerRight_fst_assoc, hj, Category.comp_id])
    (by rw [ι₀_comp_assoc, ht₀, reassoc_of% hj])
    (by rw [ι₁_comp_assoc, ht₁, reassoc_of% hj])
  have hD : edgeDiagram h = r.inv ≫ t ≫ toCatInfty := edgeDiagram_eq h (by
    rw [show h.edge.1 = _ from hh, Equiv.symm_apply_apply, MonoidalClosed.uncurry_curry,
      ← MonoidalCategory.comp_whiskerRight_assoc, hj', MonoidalCategory.id_whiskerRight,
      Category.id_comp])
  have hr (i : NFin.{u} ⟶ NFin.{u} ⊗ Δ[1]) {i' : shape.{u} ⟶ shape.{u} ⊗ Δ[1]}
      (hi : SSet.uliftFunctor.{u + 1, u}.map i ≫ r.inv = i') {φ : shape.{u} ⟶ CatInfty.{u}}
      (h : i' ▷ Δ[1] ≫ T = fst _ _ ≫ φ) :
      SSet.uliftFunctor.{u + 1, u}.map i ▷ Δ[1] ≫ r.inv ▷ Δ[1] ≫ T = fst _ _ ≫ φ := by
    rw [← MonoidalCategory.comp_whiskerRight_assoc, hi, h]
  exact ⟨h, hχ.of_homotopy (H := r.inv ▷ Δ[1] ≫ T) (by rw [ι₀_comp_assoc, hT₀, hD])
    (by rw [ι₁_comp_assoc, hT₁, r.inv_hom_id_assoc]) (hT.restrict r.inv) (hr ι₀ rfl hTa)
    (hr ι₁ rfl hTb) _ _⟩

/-- A symmetric monoidal functor that preserves small colimits over `{*, 1}` underlies a map of the
classifying algebras. -/
theorem exists_algebraEdge {X X' : SSet.{u}} {q : X ⟶ NFin.{u}} {q' : X' ⟶ NFin.{u}}
    {c : catElements (algebraDiagram A) ⟶ X} {c' : catElements (algebraDiagram A') ⟶ X'}
    (g : X ⟶ X') (hg : IsSymMonFunctor q q' g)
    (hA : IsClassifyingEquivalence (algebraDiagram A) q c)
    (hA' : IsClassifyingEquivalence (algebraDiagram A') q' c')
    (hgc : SSet.PreservesSmallColimits.{w} (fibreMap g hg.1 (NFin.pt.{u} 1))) :
    ∃ h : Edge A A', AreNaturallyEquivalentOver q'
      (algebraFunctor h ≫ regularComparison A' c') (regularComparison A c ≫ g) :=
  have ⟨h, hh⟩ := exists_isFunctorOfMap g hg hA hA' hgc
  ⟨h, hh.areNaturallyEquivalentOver hA'.1⟩

end PrLTensor

end InfinityCat
