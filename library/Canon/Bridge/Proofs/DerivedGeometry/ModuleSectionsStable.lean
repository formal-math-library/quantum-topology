import Canon.Bridge.Proofs.DerivedGeometry.ModuleStable
import Canon.Lemmas.DerivedGeometry.DG.ModuleFamilyLifts
import Canon.Lemmas.DerivedGeometry.DG.ModuleSections
import Canon.Lemmas.DerivedGeometry.DGModule.Restriction

/-!
# Sections of modules form a stable infinity-category

For a map `g : K ⟶ DGAlgebra k` over a field of characteristic zero, when the modules over each
algebra are presentable, the coCartesian sections of the modules over `g` with one position form a
stable infinity-category, in which pushout squares, pullback squares and zero objects are detected
by the values at the vertices of `K`.

## Main results

* `DerivedGeometry.isStableCategory_moduleSectionsUnderlying`;
* `DerivedGeometry.isPushoutSquare_moduleSections_iff`;
* `DerivedGeometry.isZeroVertex_of_moduleSectionsEval`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat

namespace DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] {K : SSet.{u + 1}} (g : K ⟶ DGAlgebra k)
  (hpres : ∀ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    ∃ h : Quasicategory (moduleCategory R), @IsPresentable.{u} (moduleCategory R) h)

/-- The shapes of squares and the empty shape are small. -/
theorem small_horn_two (i : Fin 3) (n : SimplexCategoryᵒᵖ) :
    Small.{u} ((Λ[2, i] : SSet.{u + 1}).obj n) := by
  have : Finite ((Λ[2, i] : SSet.{u + 1}).obj n) := Subtype.finite
  exact Countable.toSmall _

include hpres in
/-- The transports of the modules preserve small colimits and zero objects. -/
theorem exists_isAssociatedFunctor_moduleOne_field {s t : (DGAlgebra k) _⦋0⦌} (f : Edge s t) :
    ∃ F₂ : (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) ⟶
        InfinityCat.fibre (moduleOneProj k) t,
      IsAssociatedFunctor (moduleOneProj k) f F₂ ∧
        (∀ L : SSet.{u + 1}, (∀ n, Small.{u} (L.obj n)) → PreservesColimitsOfShape L F₂) ∧
        ∀ v, IsZeroVertex (InfinityCat.fibre (moduleOneProj k) s : SSet.{u + 1}) v →
          IsZeroVertex (InfinityCat.fibre (moduleOneProj k) t : SSet.{u + 1}) (F₂.app _ v) := by
  have := quasicategory_dgAlgebra k
  refine exists_isAssociatedFunctor_moduleOne hpres (isCoCartesianFibration_moduleFamilyProj k)
    isStableCategory_moduleCategory (fun R S φ => ?_) f
  obtain ⟨F, F₁, G, hF, -, hF₁, -, h⟩ := exists_transport_restriction (R := R) (S := S) φ
  exact ⟨F, F₁, G, hF, hF₁, h⟩

include hpres in
/-- **Sections of modules form a stable infinity-category.** -/
theorem isStableCategory_moduleSectionsUnderlying :
    IsStableCategory (moduleSectionsUnderlying g : SSet.{u + 1}) := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  obtain ⟨Ψ, -⟩ := exists_moduleSectionsIso hM g
  exact InfinityCat.isStableCategory_of_iso Ψ (isStableCategory_coCartesianSections
    (hM.of_isPullback isPullback_moduleOneProj) rfl
    (isStableCategory_moduleOne isStableCategory_moduleCategory)
    (fun v => exists_isFinalCone_moduleOne hpres v (small_horn_two 2))
    (fun v => hasColimitsOfShape_moduleOne hpres v (small_horn_two 0))
    (fun f => by
      obtain ⟨F, hF, hFc, hF₀⟩ := exists_isAssociatedFunctor_moduleOne_field hpres f
      exact ⟨F, hF, hFc _ (small_horn_two 0), hF₀⟩))

include hpres in
/-- Colimit cocones of sections of modules are detected by the values. -/
theorem isColimitCocone_moduleSections_iff {L : SSet.{u + 1}} (hL : ∀ n, Small.{u} (L.obj n))
    {d : L ⊗ Δ[1] ⟶ (moduleSectionsUnderlying g : SSet.{u + 1})}
    {x : (moduleSectionsUnderlying g : SSet.{u + 1}) _⦋0⦌} (hx : ι₁ ≫ d = SSet.const x) :
    InfinityCat.IsColimitCocone d x ↔ ∀ a, InfinityCat.IsColimitCocone
      (d ≫ moduleSectionsEval g a) ((moduleSectionsEval g a).app _ x) := by
  have := quasicategory_dgAlgebra k
  have hM := isCoCartesianFibration_moduleFamilyProj k
  obtain ⟨Ψ, hΨ⟩ := exists_moduleSectionsIso hM g
  rw [← isColimitCocone_comp_iso_iff Ψ.inv d x,
    isColimitCocone_coCartesianSections_iff (L := L) (hM.of_isPullback isPullback_moduleOneProj)
      rfl (fun v => hasColimitsOfShape_moduleOne hpres v hL)
      (fun f =>
        let ⟨F, hF, hFc, _⟩ := exists_isAssociatedFunctor_moduleOne_field hpres f
        ⟨F, hF, hFc L hL⟩)
      (fun a => Ψ.hom ≫ moduleSectionsEval g a ≫ (moduleFibreIso _).inv) hΨ
      (ι₁_comp_comp_eq_const Ψ.inv hx)]
  refine forall_congr' fun a => ?_
  rw [← isColimitCocone_comp_iso_iff (moduleFibreIso (g.app _ a)).inv
    (d ≫ moduleSectionsEval g a) _]
  refine iff_of_eq (congrArg₂ InfinityCat.IsColimitCocone
    (by rw [Category.assoc, Iso.inv_hom_id_assoc, Category.assoc]) ?_)
  exact congrArg (fun z => (moduleFibreIso _).inv.app _ ((moduleSectionsEval g a).app _ z))
    (ConcreteCategory.congr_hom (NatTrans.congr_app Ψ.inv_hom_id (op ⦋0⦌)) x)

include hpres in
/-- The values of sections of modules lie in quasicategories. -/
theorem quasicategory_moduleSectionsValue (a : K _⦋0⦌) :
    Quasicategory (underlying (modProj (g.app _ a)) : SSet.{u + 1}) := by
  obtain ⟨R, hR⟩ := exists_algebraVertex_eq (g.app _ a)
  obtain ⟨h, -⟩ := hpres R
  exact hR ▸ h

include hpres in
/-- **Pushout squares of sections of modules are detected by the values.** -/
theorem isPushoutSquare_moduleSections_iff
    (z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ (moduleSectionsUnderlying g : SSet.{u + 1})) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ↔
      ∀ a, IsPushoutSquare ((unitSquareTriangle 0 1).map (z ≫ moduleSectionsEval g a))
        ((unitSquareTriangle 1 0).map (z ≫ moduleSectionsEval g a)) := by
  have := quasicategory_moduleSectionsValue g hpres
  have := (isStableCategory_moduleSectionsUnderlying g hpres).quasicategory
  rw [isPushoutSquare_iff_isColimitCocone]
  rw [isColimitCocone_moduleSections_iff g hpres (small_horn_two 0) (ι₁_spanCollapse_comp z)]
  exact forall_congr' fun a => by
    rw [isPushoutSquare_iff_isColimitCocone, Category.assoc]
    rfl

include hpres in
/-- A section of modules whose values are zero objects is a zero object. -/
theorem isZeroVertex_of_moduleSectionsEval
    (x : (moduleSectionsUnderlying g : SSet.{u + 1}) _⦋0⦌)
    (hx : ∀ a, IsZeroVertex (underlying (modProj (g.app _ a)) : SSet.{u + 1})
      ((moduleSectionsEval g a).app _ x)) :
    IsZeroVertex (moduleSectionsUnderlying g : SSet.{u + 1}) x := by
  let E : SSet.{u + 1} := ((⊥ : (Δ[0] : SSet.{u + 1}).Subcomplex) : SSet.{u + 1})
  have hE₀ : ∀ n, IsEmpty (E.obj n) := fun n => ⟨fun z => z.2.elim⟩
  have := hE₀ (op ⦋0⦌)
  have : IsEmpty ((E ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌) :=
    inferInstanceAs (IsEmpty (E _⦋0⦌ × (Δ[1] : SSet.{u + 1}) _⦋0⦌))
  obtain ⟨h⟩ := nonempty_hom_of_isEmpty (X := E ⊗ Δ[1])
    (moduleSectionsUnderlying g : SSet.{u + 1})
  have hS := isStableCategory_moduleSectionsUnderlying g hpres
  have := hS.quasicategory
  have := quasicategory_moduleSectionsValue g hpres
  refine isZeroVertex_of_isStronglyInitial hS.exists_zero
    ((isColimitCocone_iff_isStronglyInitial_of_isEmpty h x).1 ?_)
  refine (isColimitCocone_moduleSections_iff g hpres (fun n => ?_) ?_).2 fun a => ?_
  · have := hE₀ n
    infer_instance
  · exact SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => ((hE₀ n).false z).elim
  · exact (isColimitCocone_iff_isStronglyInitial_of_isEmpty _ _).2
      (isStronglyInitial_of_isHomInitial (hx a).1)

end DerivedGeometry
