import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.AssociatedFunctors
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Cocontinuous
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Ends
import Canon.InfinityCat.PresentablyMonoidal
import Canon.InfinityCat.AlgebraObjects
import Canon.InfinityCat.UnitAndTensor
import Canon.Lemmas.InfinityCat.CommutativeModuleRestriction
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.RelativeTensor.Restriction
import Canon.Lemmas.InfinityCat.TransportCalculus
import Canon.Lemmas.InfinityCat.ForgetConservative
import Canon.Lemmas.InfinityCat.DualWords.CutMaps
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.UnitAndTensorOfValues

/-!
# The tensor product of a symmetric monoidal infinity-category, read over `N(Δᵒᵖ)`

Along the cut functor the three maps `[1] → [2]` become the two projections and the folding map
of `{*, 1, 2}`.  So a tensor product of a symmetric monoidal infinity-category gives, on the
monoidal one, a functor of two variables with which the functors associated to those maps agree.

## Main results

* `InfinityCat.exists_tensor_associativeMonoidal`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- The image under the cut functor of the edge of a map `[m] → [n]`. -/
theorem NDelta.cut_edgeOfHom {m n : ℕ} (h : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌) :
    (NDelta.cut.{u} 1).app _ (NDelta.edgeOfHom h).edge =
      (nerve.edgeMk ((DeltaN.cut.{u} 1).map (DualWords.ordHom h))).edge :=
  nerveMap_app_mk₁ (DeltaN.cut 1) (DualWords.ordHom h)

/-- A tensor product of a symmetric monoidal infinity-category gives one for its monoidal
infinity-category over `N(Δᵒᵖ)`, preserving colimits in each variable. -/
theorem exists_tensor_associativeMonoidal (C : SymmetricMonoidalInfinityCategory.{u})
    {T₀ : (underlying C.proj : SSet.{u}) ⊗ (underlying C.proj : SSet.{u}) ⟶ underlying C.proj}
    (hT₀ : C.IsTensorProduct T₀) (hT₀c : PreservesColimitsInEachVariable.{w} T₀) :
    ∃ M : (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) ⊗
        (deltaUnderlying 1 (associativeMonoidal C.proj) : SSet.{u}) ⟶
          deltaUnderlying 1 (associativeMonoidal C.proj),
      PreservesColimitsInEachVariable.{w} M ∧
      ∀ {F₀ F₁ T : (fibre (associativeMonoidal C.proj) (NDelta.pt fun _ => ⦋2⦌) : SSet.{u}) ⟶
          fibre (associativeMonoidal C.proj) (NDelta.corolla 1)},
        IsAssociatedFunctor (associativeMonoidal C.proj)
            (NDelta.edgeOfHom (SimplexCategory.δ (Fin.last 2) : ⦋1⦌ ⟶ ⦋2⦌)) F₀ →
          IsAssociatedFunctor (associativeMonoidal C.proj)
            (NDelta.edgeOfHom (SimplexCategory.δ (0 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌)) F₁ →
          IsAssociatedFunctor (associativeMonoidal C.proj)
            (NDelta.edgeOfHom (SimplexCategory.δ (1 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌)) T →
          AreNaturallyEquivalent (CartesianMonoidalCategory.lift F₀ F₁ ≫ M) T := by
  have hc := C.isSymmetricMonoidal.isCoCartesianFibration
  have := hc.1
  have : Quasicategory NFin.{u} := inferInstanceAs (Quasicategory (nerve _))
  have : Quasicategory (NDelta.{u} 1) :=
    inferInstanceAs (Quasicategory (nerve (DeltaN.{u} 1)ᵒᵖ))
  have sq : IsPullback (pullback.fst C.proj (NDelta.cut.{u} 1)) (associativeMonoidal C.proj)
      C.proj (NDelta.cut.{u} 1) := IsPullback.of_hasPullback _ _
  have hv₁ : (NDelta.cut.{u} 1).app _ (NDelta.pt fun _ : Fin 1 => ⦋1⦌) = NFin.pt 1 :=
    ComposableArrows.ext₀ rfl
  have hv₂ : (NDelta.cut.{u} 1).app _ (NDelta.pt fun _ : Fin 1 => ⦋2⦌) = NFin.pt 2 :=
    ComposableArrows.ext₀ rfl
  obtain ⟨e₁, he₁⟩ := exists_fibre_iso_of_isPullback sq hv₁
  obtain ⟨e₂, he₂⟩ := exists_fibre_iso_of_isPullback sq hv₂
  have := fun n => quasicategory_fibre C.proj (NFin.pt.{u} n)
  have : InnerFibration (associativeMonoidal C.proj) :=
    Straightening.innerFibration_of_isPullback sq hc.1
  have := fun s => quasicategory_fibre (associativeMonoidal C.proj) s
  have hh : (SimplexCategory.δ (Fin.last 2) : ⦋1⦌ ⟶ ⦋2⦌) = SimplexCategory.mkOfSucc (0 : Fin 2) :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))
  have hl : (SimplexCategory.δ (0 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌) = SimplexCategory.mkOfSucc (1 : Fin 2) :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => by fin_cases i <;> rfl))
  obtain ⟨F, G, hF, hG, hFG⟩ := hT₀
  refine ⟨(e₁.hom ⊗ₘ e₁.hom) ≫ T₀ ≫ e₁.inv, ?_, fun {F₀ F₁ T} h₀ h₁ hT => ?_⟩
  · have hi : SSet.PreservesSmallColimits.{w} e₁.hom :=
      (isEquivalence_of_isIso e₁.hom).preservesSmallColimits
    have hj : SSet.PreservesSmallColimits.{w} e₁.inv :=
      (isEquivalence_of_isIso e₁.inv).preservesSmallColimits
    exact (hT₀c.comp hj).tensorHom_comp hi hi
  have h₀' := exists_isAssociatedFunctor_app_of_isPullback sq hc _ (NFin.rho 2 0)
    (by
      rw [hh, NDelta.cut_edgeOfHom, DualWords.cut_interval_two]
      rfl) e₂ he₂ e₁ he₁ hv₂ hv₁ h₀
  have h₁' := exists_isAssociatedFunctor_app_of_isPullback sq hc _ (NFin.rho 2 1)
    (by
      rw [hl, NDelta.cut_edgeOfHom, DualWords.cut_interval_two]
      rfl) e₂ he₂ e₁ he₁ hv₂ hv₁ h₁
  have hT' := exists_isAssociatedFunctor_app_of_isPullback sq hc _ (NFin.fold 2)
    (by
      rw [NDelta.cut_edgeOfHom, DualWords.cut_merge_two]
      rfl) e₂ he₂ e₁ he₁ hv₂ hv₁ hT
  have k₀ := IsAssociatedFunctor.areNaturallyEquivalent hc rfl (hG 0) h₀'
  have k₁ := IsAssociatedFunctor.areNaturallyEquivalent hc rfl (hG 1) h₁'
  have kT := IsAssociatedFunctor.areNaturallyEquivalent hc rfl hT' hF
  have key : AreNaturallyEquivalent (e₂.inv ≫ T ≫ e₁.hom)
      (CartesianMonoidalCategory.lift (e₂.inv ≫ F₀ ≫ e₁.hom) (e₂.inv ≫ F₁ ≫ e₁.hom) ≫ T₀) :=
    kT.trans (hFG.trans ((k₀.prod_lift k₁).comp_right T₀))
  have := (key.comp_left e₂.hom).comp_right e₁.inv
  simp only [Category.assoc, comp_lift_assoc, Iso.hom_inv_id_assoc] at this
  exact (congrArg (AreNaturallyEquivalent · T)
    (lift_map_assoc F₀ F₁ e₁.hom e₁.hom (T₀ ≫ e₁.inv))).mpr (this.symm.trans
      (AreEquivalentMaps.areNaturallyEquivalent (.of_eq ((Category.assoc _ _ _).trans
        ((congrArg (T ≫ ·) e₁.hom_inv_id).trans (Category.comp_id _))))))

end InfinityCat
