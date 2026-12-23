import Canon.HigherCat.HomotopyRightKan.Witnesses.Criterion
import Canon.HigherFusion.Ribbon.Category
import Canon.Lemmas.FurtherTheory.HigherFusion.NaturalFamilies
import Canon.Lemmas.HigherCat.CobarResolution
import Canon.Lemmas.HigherCat.CoherentFibration
import Canon.Lemmas.HigherCat.CoherentYoneda

/-!
# Criteria for homotopy right Kan extensions along coherent transformations

The component of a coherent transformation is its transpose followed by evaluation, so it is a
weak equivalence at every object when its transpose is one.  Then, between diagrams of Kan
complexes, exhibiting a homotopy right Kan extension means that restriction of the
transformations out of every representable loses nothing.

## Main results

* `FurtherTheory.forall_isWeakEquivalence_component_iff`
* `FurtherTheory.isHomotopyRightKanExtension_transpose_iff`
* `FurtherTheory.isHomotopyRightKanExtension_transpose_ofNatTrans_iff`
-/

open CategoryTheory Simplicial Opposite HigherCat HigherFusion

noncomputable section

namespace FurtherTheory

variable {D : Type} [SmallCategory D] {F H : D ⥤ SSet.{0}}

/-- The component of a coherent transformation is the transpose followed by evaluation at the
identity. -/
theorem transpose_eval (φ : (coherentNat F H) _⦋0⦌) (d : D) :
    (cobar.transpose φ).app d ≫ cobar.eval H d = coherentNat.component φ d := by
  ext L x
  refine congrArg ((φ.1 0 (ComposableArrows.mk₀ d)).app L) (Prod.ext ?_
    (Prod.ext (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))))
      (SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
        (funext fun _ => Subsingleton.elim (α := Fin 1) _ _))))))
  change (F.map (𝟙 d)).app L
      ((SSet.yonedaEquiv.symm x).app L (SSet.stdSimplex.objEquiv.symm (𝟙 L.unop))) = x
  rw [F.map_id]
  exact SSet.yonedaEquiv.apply_symm_apply x

/-- A coherent transformation is a weak equivalence at every object exactly when the natural
transformation into the cobar resolution that it gives is one. -/
theorem forall_isWeakEquivalence_component_iff (φ : (coherentNat F H) _⦋0⦌) :
    (∀ d, IsWeakEquivalence (coherentNat.component φ d)) ↔
      ∀ d, IsWeakEquivalence ((cobar.transpose φ).app d) := by
  refine forall_congr' fun d => ?_
  rw [← transpose_eval]
  exact ⟨(cobar.isWeakEquivalence_eval H d).of_comp_right,
    fun h => h.comp (cobar.isWeakEquivalence_eval H d)⟩

/-- The cobar resolution of a diagram of Kan complexes consists of Kan complexes. -/
theorem kanComplex_cobar (hH : ∀ d, SSet.KanComplex (H.obj d)) (d : D) :
    SSet.KanComplex ((cobar H).obj d) :=
  coherentNat.kanComplex_of_kanComplex hH

section

variable {C : Type} [SmallCategory C] {f : C ⥤ D} {G : Dᵒᵖ ⥤ SSet.{0}}
  {V : Cᵒᵖ ⥤ SSet.{0}}

/-- For a coherent weak equivalence between diagrams of Kan complexes, exhibiting the homotopy
right Kan extension is losing nothing by restriction out of each representable. -/
theorem isHomotopyRightKanExtension_transpose_iff (hG : ∀ d, SSet.KanComplex (G.obj d))
    (hV : ∀ c, SSet.KanComplex (V.obj c)) {η : (coherentNat (f.op ⋙ G) V) _⦋0⦌}
    (hη : ∀ c, IsWeakEquivalence (coherentNat.component η c)) :
    IsHomotopyRightKanExtension f (cobar.transpose η) ↔ ∀ d : D, IsWeakEquivalence
      (coherentNat.reindex f.op (yoneda.obj d ⋙ SimplicialObject.const Type) G) := by
  refine (isHomotopyRightKanExtension_iff (kanComplex_cobar hV) _).trans
    (forall_congr' fun d => ?_)
  have hp := coherentNat.isWeakEquivalence_postcomp_of_levelwise
    (f.op ⋙ yoneda.obj d ⋙ SimplicialObject.const Type) (β := cobar.transpose η)
    ((forall_isWeakEquivalence_component_iff η).1 hη) (fun _ => hG _) (kanComplex_cobar hV)
  exact ⟨fun h => hp.of_comp_right h, fun h => h.comp hp⟩

/-- For a strict transformation into a diagram of Kan complexes, exhibiting the homotopy right Kan
extension through the cobar resolution is exhibiting it. -/
theorem isHomotopyRightKanExtension_transpose_ofNatTrans_iff
    (hV : ∀ c, SSet.KanComplex (V.obj c)) (η : f.op ⋙ G ⟶ V) :
    IsHomotopyRightKanExtension f (cobar.transpose (coherentNat.ofNatTrans η)) ↔
      IsHomotopyRightKanExtension f η := by
  rw [cobar.transpose_ofNatTrans, isHomotopyRightKanExtension_iff (kanComplex_cobar hV),
    isHomotopyRightKanExtension_iff hV]
  refine forall_congr' fun d => ?_
  rw [coherentNat.postcomp_comp, ← Category.assoc]
  have hp := coherentNat.isWeakEquivalence_postcomp_of_levelwise
    (f.op ⋙ yoneda.obj d ⋙ SimplicialObject.const Type) (cobar.isWeakEquivalence_unit_app V) hV
    (kanComplex_cobar hV)
  exact ⟨fun h => hp.of_comp_right h, fun h => h.comp hp⟩

end

end FurtherTheory

end
