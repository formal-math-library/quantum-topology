import Canon.Lemmas.DerivedGeometry.EmptyFamilyComparison

/-!
# CoCartesian maps over one object

The objects over `c` of a category over `Cᵒᵖ × Fin_*` are its pullback along the functor that pairs
a pointed finite set with `c`.  So coCartesian maps over the identity of `c` are coCartesian over
pointed finite sets.

## Main results

* `DerivedGeometry.isCoCartesianEdge_operatorFibre`
* `DerivedGeometry.quasicategory_operatorFibre`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat

noncomputable section

namespace DerivedGeometry

variable {C : Type (u + 1)} [Category.{u} C] {T : Type (u + 1)} [Category.{u} T]
  {pr : T ⥤ Cᵒᵖ × FinPtd.{u + 1}} {A B : T} {f : A ⟶ B}

variable (pr) in
/-- The objects over `c` form a quasicategory. -/
theorem quasicategory_operatorFibre (c : C) :
    Quasicategory (operatorFibre pr c : SSet.{u + 1}) :=
  have : InnerFibration (operatorToBase pr) := innerFibration_nerveMap _
  quasicategory_fibre (operatorToBase pr) _

/-- The map of pointed finite sets under a map. -/
theorem operatorToNFin_app_mk₁ (f : A ⟶ B) :
    (operatorToNFin pr).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = ComposableArrows.mk₁ (pr.map f).2 :=
  ComposableArrows.ext₁ rfl rfl
    ((Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (Category.comp_id _).symm) |>.trans rfl)

/-- A strongly coCartesian map is a coCartesian edge of the nerve. -/
theorem isCoCartesianEdge_nerveMap_of_isStronglyCocartesian
    (hf : pr.IsStronglyCocartesian (pr.map f) f) :
    IsCoCartesianEdge (nerveMap pr) (ComposableArrows.mk₁ f) :=
  (isCoCartesianEdge_nerveMap_mk₁_iff pr f).2 fun z g w hw => by
    have : pr.IsHomLift (pr.map f ≫ w) g := hw ▸ IsHomLift.map pr g
    obtain ⟨h, ⟨hw', hh⟩, hu⟩ := hf.universal_property' w g
    exact ⟨h, ⟨(IsHomLift.fac' pr w h).trans (by simp), hh⟩, fun h' hh' =>
      hu h' ⟨hh'.1 ▸ IsHomLift.map pr h', hh'.2⟩⟩

/-- A coCartesian map over the identity of one object is a coCartesian edge over pointed finite
sets. -/
theorem isCoCartesianEdge_operatorFibre {c : C} {e : (operatorFibre pr c : SSet.{u + 1}) _⦋1⦌}
    (hf : pr.IsStronglyCocartesian (pr.map f) f) (he : e.1 = ComposableArrows.mk₁ f) :
    IsCoCartesianEdge ((operatorFibre pr c).ι ≫ operatorToNFin pr) e := fun n σ₀ τ hτ hσ₀ => by
  obtain ⟨σ, hσ, hσp⟩ := isCoCartesianEdge_nerveMap_of_isStronglyCocartesian hf n
    (σ₀ ≫ (operatorFibre pr c).ι) (τ ≫ constantPairs c)
    (by rw [Category.assoc, ← fibre_ι_nerveMap, ← Category.assoc Λ[n + 2, 0].ι, ← hτ]
        simp only [Category.assoc]) (he ▸ hσ₀ ▸ rfl)
  have hc : σ ≫ operatorToBase pr = SSet.const (nerveEquiv.symm (op c)) := by
    refine (congrArg (· ≫ nerveMap (CategoryTheory.Prod.fst Cᵒᵖ FinPtd.{u + 1})) hσp).trans
      (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_)
    exact (const_app_nerve (op c) d x).symm
  refine ⟨Subcomplex.lift σ (InfinityCat.range_le_fibre _ _ _ hc), ?_, ?_⟩
  · rw [← cancel_mono (operatorFibre pr c).ι, Category.assoc, Subcomplex.lift_ι, hσ]
  · rw [Subcomplex.lift_ι_assoc]
    exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => congrArg
      (fun y : ComposableArrows (Cᵒᵖ × FinPtd.{u + 1}) _ => y ⋙ CategoryTheory.Prod.snd _ _)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hσp d) x)

end DerivedGeometry

end
