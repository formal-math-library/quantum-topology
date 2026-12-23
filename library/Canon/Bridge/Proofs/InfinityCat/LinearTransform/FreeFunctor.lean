import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ExistenceOfAdjunction
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.LeftTensored
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.Target

/-!
# Free linear functors out of the monoidal infinity-category

For a monoidal functor `g : A ⟶ C` and an object `c` of `C` there is a linear functor from `A`, as
tensored over itself, to `C`, as tensored over `A`, whose functor of underlying
infinity-categories is `a ↦ g a ⊗ c`; these functors form a family in `c` (Lurie, *Higher
algebra*, Corollary 4.2.4.8).

## Main results

* `InfinityCat.exists_freeFunctors`: the family, with its underlying functors.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {A C : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1} {g : A ⟶ C}

/-- The monoidal infinity-category is a monoidal functor of itself. -/
theorem IsMonoidalFunctor.id (p : A ⟶ NDelta.{u} 1) : IsMonoidalFunctor p p (𝟙 A) :=
  ⟨Category.id_comp p, fun _ he => he⟩

open leftModuleOfFunctor in
/-- **Free linear functors.**  There is a family of linear functors from `A` to `C`, indexed by
the objects `c` of `C`, whose underlying functors are `a ↦ g a ⊗ c`. -/
theorem exists_freeFunctors (hp : IsDeltaMonoidal 1 p) (hqC : IsDeltaMonoidal 1 qC)
    (hg : IsMonoidalFunctor p qC g) :
    ∃ (T : leftModuleOfFunctor p (𝟙 A) ⊗ (deltaUnderlying 1 qC : SSet.{u}) ⟶
        leftModuleOfFunctor qC g)
      (hT : ∀ c, IsLinearFunctor p (toAlgebra p (𝟙 A)) (toAlgebra qC g)
        (lift (𝟙 _) (SSet.const c) ≫ T)),
      T ≫ toAlgebra qC g = fst _ _ ≫ toAlgebra p (𝟙 A) ∧
      ∀ {T₂ : (deltaUnderlying 1 qC : SSet.{u}) ⊗ (deltaUnderlying 1 qC : SSet.{u}) ⟶
          (deltaUnderlying 1 qC : SSet.{u})}, IsMonoidalProduct qC T₂ → ∀ c,
        AreNaturallyEquivalent ((hT c).underlying ≫ fibreSource hg.1 0)
          (lift (fibreSource (IsMonoidalFunctor.id p).1 0 ≫ fibreMap g hg.1 (NDelta.corolla 1))
            (SSet.const c) ≫ T₂) := by
  have hA := hp.isCoCartesianFibration
  have hC := hqC.isCoCartesianFibration
  have := hC.1
  have := quasicategory_nDelta_one.{u}
  have := quasicategory_fibre qC (NDelta.corolla.{u} 1)
  obtain ⟨t, ht, hts⟩ := transformData.exists_outputs (qB := p) (f := 𝟙 A) (hB := g) (qE := qC)
    (g := g) (Category.id_comp g)
  obtain ⟨T, H, hT, hTl, H₀, H₁, hH, hHi⟩ := transformData.exists_linearFamily hA hA hqC
    (IsMonoidalFunctor.id p) hg t ht hts
  refine ⟨T, hTl, hT, fun {T₂} hT₂ c => ?_⟩
  let M₀ := tensoredUnderlying p (toAlgebra p (𝟙 A))
  let j : (M₀ : SSet.{u}) ⊗ (deltaUnderlying 1 qC : SSet.{u}) ⟶ _ := M₀.ι ▷ _
  let T₀ : (M₀ : SSet.{u}) ⊗ (deltaUnderlying 1 qC : SSet.{u}) ⟶
      tensoredUnderlying p (toAlgebra qC g) :=
    Subcomplex.lift (j ≫ T) (range_le_fibre _ _ _ (by
      rw [Category.assoc, reassoc_of% hT, whiskerRight_fst_assoc, fibre_ι_comp, comp_const]))
  have h := (transformData.areEquivalentMaps_family hA (IsMonoidalFunctor.id p) hg hg.1 hT₂ ht hts
    H₀ H₁ hH hHi (T₀ := T₀) (Subcomplex.lift_ι _ _)).precomp (lift (𝟙 _) (SSet.const c))
  refine areNaturallyEquivalent_of_areEquivalentMaps ?_
  refine (AreEquivalentMaps.of_eq ?_).trans (h.trans (.of_eq
    ((lift_whiskerRight_assoc _ _ _ _).trans (congrArg (fun k => lift k _ ≫ T₂)
      (Category.id_comp _)))))
  refine Eq.trans (congrArg (· ≫ fibreSource hg.1 0) ?_) (Category.assoc _ _ _)
  rw [← cancel_mono (tensoredUnderlying p (toAlgebra qC g)).ι, Category.assoc,
    Subcomplex.lift_ι, IsLinearFunctor.underlying, fibreMap, Subcomplex.lift_ι]
  simp only [j, ← Category.assoc, comp_lift, comp_const, Category.comp_id]
  rfl

end InfinityCat
