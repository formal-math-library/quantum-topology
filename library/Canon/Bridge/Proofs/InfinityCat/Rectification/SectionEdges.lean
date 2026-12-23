/-
CoCartesian edges of a lift and the invertible edges of its section.
-/
import Canon.Bridge.Proofs.FactorizationHomology.Agree.Sections
import Canon.Bridge.Proofs.InfinityCat.Powers.Composition
import Canon.Bridge.Proofs.InfinityCat.Rectification.CoCartesianEdges
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.Base
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SpecialHorn
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.TrivialFibrationColimits
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.FibreEquivalence

/-!
# Edges of sections and coCartesian edges

An edge with a slice section has a triangle on a coCartesian edge out of its source, its value and
an edge over an identity, the value of its last component at the identity.  So its value is
coCartesian exactly when that component is an equivalence of the rectified diagram.

## Main results

* `InfinityCat.Rectification.isCoCartesianEdge_value_iff`
* `InfinityCat.Rectification.isEquivalenceEdge_sectionOfLift_iff`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open Canon (SegalGamma NerveSection)

namespace InfinityCat.Rectification

noncomputable section

variable {I : Type u} [Category.{0} I] {C : SSet.{u}} {p : C ⟶ nerve I}

/-- The value of a coCartesian fibration at an edge with a slice section is coCartesian exactly
when its last component at the identity is. -/
theorem isCoCartesianEdge_value_iff_evalId (hp : InnerFibration p) (s : SectionSimplex p 1) :
    IsCoCartesianEdge p s.value ↔
      IsCoCartesianEdge p ((evalId p (s.base.obj 1)).app (op ⦋1⦌) (s.fibre 1)) := by
  let b := s.base
  let P : ComposableArrows (Arrow I) 1 := pushChain b 1
    (𝟙 ⦋1⦌ ≫ Canon.RelativeNerve.initialSegment (1 : Fin 2)).toOrderHom
    (fun l => Fin.le_last _) (idChain (b.obj 1) (op ⦋1⦌))
  let a : Arrow.mk (𝟙 (b.obj 0)) ⟶ P.obj 0 :=
    Arrow.homMk (𝟙 (b.obj 0)) (b.map (homOfLE (Fin.zero_le 1))) (by
      show 𝟙 _ ≫ b.map (homOfLE (Fin.zero_le 1)) ≫ 𝟙 _ = 𝟙 _ ≫ b.map _
      rw [Category.comp_id])
  let T : (nerve (Arrow I)) _⦋2⦌ := ComposableArrows.mk₂ a (P.map' 0 1)
  let d : (Δ[1] : SSet.{u}) _⦋2⦌ := (Δ[1] : SSet.{u}).σ 0 (genericSimplex (op ⦋1⦌))
  have hmem : ((d, T) : (Δ[1] ⊗ nerve (Arrow I) : SSet.{u}) _⦋2⦌) ∈
      (arrOver (SSet.yonedaEquiv.symm b : (Δ[1] : SSet.{u}) ⟶ nerve I)).obj (op ⦋2⦌) :=
    ComposableArrows.ext₂_of_arrow (congrArg Arrow.mk (b.map_id 0)) rfl
  let t : C _⦋2⦌ := s.sect.app (op ⦋2⦌) ⟨(d, T), hmem⟩
  have h₂ : IsCoCartesianEdge p (C.δ 2 t) := by
    rw [show C.δ 2 t = _ from (NatTrans.naturality_apply s.sect (SimplexCategory.δ 2).op
      ⟨(d, T), hmem⟩).symm]
    exact s.isSection.2 _ ⟨stdSimplex.const 1 0 _,
      SSet.stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl⟩
  have h₁ : C.δ 1 t = s.value := by
    refine ((NatTrans.naturality_apply s.sect (SimplexCategory.δ 1).op
      ⟨(d, T), hmem⟩).symm).trans ?_
    refine congrArg (s.sect.app _) (Subtype.ext (Prod.ext
      (SSet.stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl) ?_))
    have e₁ : P.obj 1 = Arrow.mk (𝟙 (b.obj 1)) :=
      congrArg Arrow.mk ((Category.comp_id _).trans (b.map_id _))
    refine (nerve.δ₁_mk₂_eq a (P.map' 0 1)).trans (ComposableArrows.ext₁ rfl e₁ ?_)
    refine Arrow.hom_ext _ _ ?_ ?_
    · simp only [Arrow.comp_left, arrow_eqToHom_left]
      exact (Category.id_comp _).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm
    · simp only [Arrow.comp_right, arrow_eqToHom_right]
      exact (Category.comp_id _).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm
  have h₀ : C.δ 0 t = (evalId p (b.obj 1)).app (op ⦋1⦌) (s.fibre 1) := by
    refine ((NatTrans.naturality_apply s.sect (SimplexCategory.δ 0).op
      ⟨(d, T), hmem⟩).symm).trans ?_
    refine congrArg (s.sect.app _) (Subtype.ext (Prod.ext
      (SSet.stdSimplex.ext _ _ fun m => by fin_cases m <;> rfl) ?_))
    exact (nerve.δ₀_mk₂_eq a (P.map' 0 1)).trans (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [← h₁, ← h₀]
  exact ⟨fun h => IsCoCartesianEdge.of_triangle hp t h₂ h,
    fun h => IsCoCartesianEdge.comp_triangle hp t h₂ h⟩

/-- An edge with a slice section has a coCartesian value exactly when its last component is an
equivalence. -/
theorem isCoCartesianEdge_value_iff (hp : IsCoCartesianFibration p) (s : SectionSimplex p 1) :
    IsCoCartesianEdge p s.value ↔ SSet.IsEquivalenceEdge_o (Edge.mk' (s.fibre 1)) := by
  have : InnerFibration p := hp.1
  have : Quasicategory C := quasicategory_of_innerFibration p
  let i := s.base.obj 1
  have := quasicategory_straightenObj hp i
  have := quasicategory_fibre p (nerveEquiv.symm i)
  let x : (fibre p (nerveEquiv.symm i) : SSet.{u}) _⦋1⦌ :=
    (evalFibre p i).app (op ⦋1⦌) (s.fibre 1)
  refine (isCoCartesianEdge_value_iff_evalId hp.1 s).trans ⟨fun h => ?_, fun h => ?_⟩
  · have hv : p.app _ ((evalId p i).app (op ⦋1⦌) (s.fibre 1)) =
        (nerve I).σ 0 (nerveEquiv.symm i) :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (evalId_comp p i) (op ⦋1⦌))
        (s.fibre 1)).trans (congrArg (fun k : (op ⦋0⦌ : SimplexCategoryᵒᵖ) ⟶ op ⦋1⦌ =>
          (nerve I).map k (nerveEquiv.symm i))
          (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _)))
    have hx : SSet.IsEquivalenceEdge_o (Edge.mk' x) :=
      SSet.isEquivalenceEdge_of_fibre (F := p) (j := (fibre p (nerveEquiv.symm i)).ι)
        hasEquivalenceHornLifts (fibre_ι_comp p _)
        (fun u hu => ⟨Subcomplex.lift u (range_le_fibre p _ u hu), rfl⟩) x
        (IsCoCartesianEdge.isEquivalenceEdge hp.1 h hv)
    exact SSet.isEquivalenceEdge_of_rlp (rlp_evalFibre hp i) (e := Edge.mk' (s.fibre 1))
      (SSet.isEquivalenceEdge_of_edge_eq (e := Edge.mk' x) rfl hx)
  · exact isCoCartesianEdge_of_isEquivalenceEdge hp.1
      (SSet.isEquivalenceEdge_mk'_app h (evalId p i))

variable {X : SSet.{0}} {V : SSet.{u}} {q : V ⟶ NFin.{u}}

/-- The section of a lift inverts an edge exactly when the lift sends it to a coCartesian
edge. -/
theorem isEquivalenceEdge_sectionOfLift_iff (hq : IsSymmetricMonoidal q)
    {b : X ⟶ nerve SegalGamma} {g : SSet.uliftFunctor.{u, 0}.obj X ⟶ elements q}
    (hg : g ≫ elementsBase q = SSet.uliftFunctor.map b ≫ segalNerve) (e : X _⦋1⦌) :
    SSet.IsEquivalenceEdge_o (Edge.mk' ((sectionOfLift b g hg).app (m := op ⦋1⦌) e)) ↔
      IsCoCartesianEdge q ((g ≫ elementsToTotal q).app _ (upSimplex e)) := by
  refine Iff.trans ?_
    (isCoCartesianEdge_value_iff (I := FinPtd.{u}) hq.isCoCartesianFibration
      (g.app _ (upSimplex e))).symm
  have key : ∀ (c : FinPtd.{u}) (h : (g.app _ (upSimplex e)).base.obj 1 = c),
      SSet.IsEquivalenceEdge_o (Edge.mk'
        (((straighten q).map (eqToHom h)).app (op ⦋1⦌) ((g.app _ (upSimplex e)).fibre 1))) ↔
        SSet.IsEquivalenceEdge_o (Edge.mk' ((g.app _ (upSimplex e)).fibre 1)) := by
    rintro c rfl
    rw [eqToHom_refl, CategoryTheory.Functor.map_id]
    rfl
  exact key _ _

end

end InfinityCat.Rectification
