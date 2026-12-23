/-
Pointed actions on the slices at the two ends of an inert edge.
-/
import Canon.Lemmas.InfinityCat.StronglyInitialEquivalence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ArrowActions
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.ClassEquivalence
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Proofs.Centre.InertLabels
import Canon.Lemmas.FieldTheoryResults.DefectTriple.Centre.SpanInverse

/-!
# Pointed actions along an inert edge

Let `τ` be an inert coCartesian edge.  Up to equivalence over the targets the slice under the end
is the part of the slice under the start on the arrows that use only the members `τ` keeps, also
for fine arrows, so pointed actions on the two are equivalent and their final members correspond
(Lurie, *Higher topos theory*, 2.4.1.10 and 1.2.7.3).

## Main results

* `FieldTheoryResults.DefectTriple.InertSlices.exists_comparison`.
* `FieldTheoryResults.DefectTriple.InertSlices.isEquivalence_classRestrict_of_comparison`.
* `FieldTheoryResults.DefectTriple.InertSlices.exists_fine_comparison`.
* `FieldTheoryResults.DefectTriple.InertSlices.isStronglyFinal_iff_fine`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Opposite InfinityCat ChainFactorization

noncomputable section

namespace FieldTheoryResults.DefectTriple.InertSlices

open Squares (cells cellsMap vertexMap classSections)

variable {D E V : SSet.{u}} {p : E ⟶ NFin.{u}} {q : V ⟶ NFin.{u}} {t₀ : D ⟶ E}
  {t : D ⟶ NFin.{u}} {τ : (Δ[1] : SSet.{u}) ⟶ D}
  {r : cells (𝟙 D) (vertexMap (1 : Fin 2) ≫ τ) ⟶ cells (𝟙 D) τ}
  {L₀ : (cells (𝟙 D) (vertexMap (0 : Fin 2) ≫ τ)).Subcomplex}
  {L₁ : (cells (𝟙 D) (vertexMap (1 : Fin 2) ≫ τ)).Subcomplex}

/-- Equal parts have the same inclusion. -/
theorem eqToIso_hom_comp_ι {X : SSet.{u}} {A A' : X.Subcomplex} (h : A = A') :
    (Subcomplex.eqToIso h).hom ≫ A'.ι = A.ι :=
  rfl

/-- **A section and restriction to the start compare the two parts.** -/
theorem exists_comparison
    (hLL : L₀.preimage (cellsMap (𝟙 D) (vertexMap (0 : Fin 2)) rfl) =
      L₁.preimage (cellsMap (𝟙 D) (vertexMap (1 : Fin 2)) rfl))
    (hr : r ≫ cellsMap (𝟙 D) (vertexMap (1 : Fin 2)) rfl = 𝟙 _) :
    ∃ e : (L₁ : SSet.{u}) ⟶ (L₀ : SSet.{u}),
      e ≫ L₀.ι = L₁.ι ≫ r ≫ cellsMap (𝟙 D) (vertexMap (0 : Fin 2)) rfl := by
  refine ⟨Subcomplex.lift (L₁.ι ≫ r ≫ cellsMap (𝟙 D) (vertexMap (0 : Fin 2)) rfl) ?_,
    Subcomplex.lift_ι _ _⟩
  rintro d _ ⟨y, rfl⟩
  change r.app d y.1 ∈ (L₀.preimage (cellsMap (𝟙 D) (vertexMap (0 : Fin 2)) rfl)).obj d
  rw [hLL]
  exact (congrArg (· ∈ L₁.obj d)
    (ConcreteCategory.congr_hom (NatTrans.congr_app hr d) y.1)).mpr y.2

/-- The comparison is over the targets. -/
theorem comparison_forget (hr : r ≫ cellsMap (𝟙 D) (vertexMap (1 : Fin 2)) rfl = 𝟙 _)
    {e : (L₁ : SSet.{u}) ⟶ (L₀ : SSet.{u})}
    (he : e ≫ L₀.ι = L₁.ι ≫ r ≫ cellsMap (𝟙 D) (vertexMap (0 : Fin 2)) rfl) :
    e ≫ L₀.ι ≫ altSlice.forget _ = L₁.ι ≫ altSlice.forget _ := by
  rw [reassoc_of% he, Squares.cellsMap_forget,
    ← Squares.cellsMap_forget (F := 𝟙 D) (vertexMap (1 : Fin 2)) (τ := τ) rfl, reassoc_of% hr]

/-- Pointed actions on parts of slices pull back along maps over the targets. -/
theorem isPointedAction_pullback {L L' : SSet.{u}} {f : L ⟶ D} {f' : L' ⟶ D} (e : L' ⟶ L)
    (he : e ≫ f = f') (g : nerve SmallFamily.{u} ⊗ L ⟶ V)
    (hg : IsPointedAction q (inertOver p (f ≫ t₀)) Set.univ g) :
    IsPointedAction q (inertOver p (f' ≫ t₀)) Set.univ (nerve SmallFamily.{u} ◁ e ≫ g) :=
  hg.comp e (fun l hl => by
    refine (congrArg (IsCoCartesianEdge p) ?_).mpr hl
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, reassoc_of% he])
    fun _ _ => trivial

/-- **Pointed actions on the two parts are equivalent.** -/
theorem isEquivalence_classRestrict_of_comparison [Quasicategory D] [InnerFibration q]
    [Epi (baseChain t τ).hom] {B : E ⟶ V} (hB : B ≫ q = p)
    (hτ : IsCoCartesianEdge t (SSet.yonedaEquiv τ))
    (hL : ∀ c ∈ L₀.obj (op ⦋0⦌), InertCylinders.Factors (baseChain t τ) (ArrowLabels.chain t c))
    (hLL : L₀.preimage (cellsMap (𝟙 D) (vertexMap (0 : Fin 2)) rfl) =
      L₁.preimage (cellsMap (𝟙 D) (vertexMap (1 : Fin 2)) rfl))
    (hr : r ≫ cellsMap (𝟙 D) (vertexMap (1 : Fin 2)) rfl = 𝟙 _)
    {e : (L₁ : SSet.{u}) ⟶ (L₀ : SSet.{u})}
    (he : e ≫ L₀.ι = L₁.ι ≫ r ≫ cellsMap (𝟙 D) (vertexMap (0 : Fin 2)) rfl) :
    IsEquivalence (classRestrict (u := nerve SmallFamily.{u} ◁ t₀ ≫ smashProj smallEnvelope p)
      (q := q) (m := nerveEquiv.symm smallModule.{u}) (B := t₀ ≫ B)
      (P := IsPointedAction q (inertOver p ((L₀.ι ≫ altSlice.forget _) ≫ t₀)) Set.univ)
      (P' := IsPointedAction q (inertOver p ((L₁.ι ≫ altSlice.forget _) ≫ t₀)) Set.univ) e
      (comparison_forget hr he)
      fun g _ hg => isPointedAction_pullback e (comparison_forget hr he) g hg) := by
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve FinPtd.{u}))
  have hB' : (t₀ ≫ B) ≫ q = lift (SSet.const (nerveEquiv.symm smallModule.{u})) (𝟙 D) ≫
      nerve SmallFamily.{u} ◁ t₀ ≫ smashProj smallEnvelope p := by
    rw [Category.assoc, hB, lift_whiskerLeft_assoc, Category.id_comp]
    conv_lhs => rw [← smallModule_comp_smashProj p]
    rw [comp_lift_assoc, Category.comp_id]
    exact congrArg (fun a => lift a t₀ ≫ smashProj smallEnvelope p) (comp_const _ _)
  let ρ₀ := cellsMap (𝟙 D) (vertexMap (0 : Fin 2)) (τ := τ) rfl
  let ρ₁ := cellsMap (𝟙 D) (vertexMap (1 : Fin 2)) (τ := τ) rfl
  let M := L₁.preimage ρ₁
  let f : (M : SSet.{u}) ⟶ (L₀ : SSet.{u}) :=
    (Subcomplex.eqToIso hLL.symm).hom ≫ L₀.fromPreimage ρ₀
  have hfι : f ≫ L₀.ι = M.ι ≫ ρ₀ := by
    rw [Category.assoc, Subcomplex.fromPreimage_ι, ← Category.assoc]
    exact congrArg (· ≫ ρ₀) (eqToIso_hom_comp_ι hLL.symm)
  have hf : trivialFibrations f := trivialFibrations_comp (trivialFibrations_of_isIso _)
    (trivialFibrations_fromPreimage_cellsMap hτ L₀ hL)
  have hg : trivialFibrations (L₁.fromPreimage ρ₁) :=
    SpanInverse.trivialFibrations_fromPreimage (Squares.trivialFibrations_cellsMap_last τ) L₁
  let r' : (L₁ : SSet.{u}) ⟶ (M : SSet.{u}) := Subcomplex.lift (L₁.ι ≫ r) (by
    rintro d _ ⟨y, rfl⟩
    exact (congrArg (· ∈ L₁.obj d)
      (ConcreteCategory.congr_hom (NatTrans.congr_app hr d) y.1)).mpr y.2)
  have hr' : r' ≫ L₁.fromPreimage ρ₁ = 𝟙 _ := by
    rw [← cancel_mono L₁.ι, Category.assoc, Subcomplex.fromPreimage_ι, ← Category.assoc,
      Category.id_comp]
    refine (congrArg (· ≫ ρ₁) (Subcomplex.lift_ι _ _)).trans ?_
    rw [Category.assoc, hr, Category.comp_id]
  have hef : r' ≫ f = e := by
    rw [← cancel_mono L₀.ι, Category.assoc, hfι, he, ← Category.assoc]
    exact (congrArg (· ≫ ρ₀) (Subcomplex.lift_ι _ _)).trans (Category.assoc _ _ _)
  obtain ⟨s, hs, ⟨H, h₀, h₁, hHt, hH⟩, H', h₀', h₁', hHt', hH'⟩ := SpanInverse.exists_inverse hf hg
    (fT := L₀.ι ≫ altSlice.forget _) (gT := L₁.ι ≫ altSlice.forget _)
    (by
      rw [reassoc_of% hfι, reassoc_of% (Subcomplex.fromPreimage_ι L₁ ρ₁)]
      exact congrArg (M.ι ≫ ·)
        ((Squares.cellsMap_forget _ _).trans (Squares.cellsMap_forget _ _).symm)) r' hr'
  rw [hef] at h₁ h₁'
  exact isEquivalence_classRestrict hB' e s (comparison_forget hr he) hs _
    (fun g _ hg => isPointedAction_pullback s hs g hg) H h₀ h₁ hHt hH H' h₀' h₁' hHt' hH'

/-- **The fine parts at the two ends of an inert edge.** -/
theorem exists_fine_comparison (hφ : FinPtd.IsInert (baseChain t τ).hom)
    (hr : r ≫ cellsMap (𝟙 D) (vertexMap (1 : Fin 2)) rfl = 𝟙 _) :
    ∃ e : (ArrowLabels.fineUsing t (vertexMap (1 : Fin 2) ≫ τ) Set.univ : SSet.{u}) ⟶
        (ArrowLabels.fineUsing t (vertexMap (0 : Fin 2) ≫ τ) (keptMembers t τ) : SSet.{u}),
      e ≫ Subcomplex.ι _ =
        Subcomplex.ι _ ≫ r ≫ cellsMap (𝟙 D) (vertexMap (0 : Fin 2)) rfl :=
  exists_comparison (preimage_fineUsing hφ) hr

/-- **Final pointed actions on the fine parts correspond.** -/
theorem isStronglyFinal_iff_fine [Quasicategory D] [InnerFibration q] {B : E ⟶ V}
    (hB : B ≫ q = p) (hτ : IsCoCartesianEdge t (SSet.yonedaEquiv τ))
    (hφ : FinPtd.IsInert (baseChain t τ).hom)
    (hr : r ≫ cellsMap (𝟙 D) (vertexMap (1 : Fin 2)) rfl = 𝟙 _)
    {e : (ArrowLabels.fineUsing t (vertexMap (1 : Fin 2) ≫ τ) Set.univ : SSet.{u}) ⟶
      (ArrowLabels.fineUsing t (vertexMap (0 : Fin 2) ≫ τ) (keptMembers t τ) : SSet.{u})}
    (he : e ≫ Subcomplex.ι _ =
      Subcomplex.ι _ ≫ r ≫ cellsMap (𝟙 D) (vertexMap (0 : Fin 2)) rfl)
    (z : (classSections (nerve SmallFamily.{u} ◁ t₀ ≫ smashProj smallEnvelope p) q
      (nerveEquiv.symm smallModule.{u}) (t₀ ≫ B)
      ((ArrowLabels.fineUsing t (vertexMap (0 : Fin 2) ≫ τ) (keptMembers t τ)).ι ≫
        altSlice.forget _)
      (IsPointedAction q (inertOver p
        (((ArrowLabels.fineUsing t (vertexMap (0 : Fin 2) ≫ τ) (keptMembers t τ)).ι ≫
          altSlice.forget _) ≫ t₀)) Set.univ) : SSet.{u}) _⦋0⦌)
    (w : (classSections (nerve SmallFamily.{u} ◁ t₀ ≫ smashProj smallEnvelope p) q
      (nerveEquiv.symm smallModule.{u}) (t₀ ≫ B)
      ((ArrowLabels.fineUsing t (vertexMap (1 : Fin 2) ≫ τ) Set.univ).ι ≫ altSlice.forget _)
      (IsPointedAction q (inertOver p
        (((ArrowLabels.fineUsing t (vertexMap (1 : Fin 2) ≫ τ) Set.univ).ι ≫
          altSlice.forget _) ≫ t₀)) Set.univ) : SSet.{u}) _⦋0⦌)
    (hw : lift (𝟙 _) (SSet.const w) ≫ uncurry (Subcomplex.ι _) =
      nerve SmallFamily.{u} ◁ e ≫ lift (𝟙 _) (SSet.const z) ≫ uncurry (Subcomplex.ι _)) :
    IsStronglyFinal w ↔ IsStronglyFinal z := by
  have := epi_of_isInert hφ
  have hE := isEquivalence_classRestrict_of_comparison (t₀ := t₀) hB hτ
    (fun c hc => factors_of_usesOnly hφ c
      (by simpa using (hc (0 : Fin 1)).2)) (preimage_fineUsing hφ) hr he
  refine ⟨fun h => ?_, fun h => isStronglyFinal_of_classRestrict hE h hw⟩
  have hw' := relativeSections_ext (hw.trans (lift_classRestrict e (comparison_forget hr he)
    (fun g _ hg => isPointedAction_pullback e (comparison_forget hr he) g hg) z).symm)
  exact (isStronglyFinal_iff_isStronglyInitial_op _).2
    (hE.op.isStronglyInitial_of_app
      ((isStronglyFinal_iff_isStronglyInitial_op _).1 ((congrArg IsStronglyFinal hw').mp h)))

end FieldTheoryResults.DefectTriple.InertSlices

end
