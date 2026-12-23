import Canon.Bridge.Proofs.InfinityCat.SelfModule.WhiskerRight
import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldBar.RightSegal

/-!
# The fibres of the bar construction of two monoidal functors

For monoidal functors `f : A ⟶ B` and `g : A ⟶ C` the fibre over `[n]` of the bar construction
`B ×_A C` is the product of the fibre of `A` over `[n]` and of the underlying infinity-categories
of `B` and `C`, the last two projections being the first entry of the marked source in `B` and
the last one of the marked source in `C`.  So a map into such a fibre is an equivalence as soon as
its family and these two entries form one.

See more: Lurie, *Higher Algebra*, Section 4.4.2.

## Main results

* `InfinityCat.functorBar.isCategoricalEquivalence_fibreEntries`
* `InfinityCat.functorBar.isCategoricalEquivalence_of_transformations`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

noncomputable section

namespace InfinityCat

variable {A B C : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C}

namespace functorBar

/-- The family of `A` of an object of the bar construction over `[n]`. -/
abbrev fibreFamily (p : A ⟶ NDelta.{u} 1) (qB : B ⟶ NDelta.{u} 1) (qC : C ⟶ NDelta.{u} 1)
    (f : A ⟶ B) (g : A ⟶ C) (n : ℕ) :
    (fibre (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g)) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶
      fibre p (NDelta.pt fun _ => ⦋n⦌) :=
  fibreMap (pullback.fst _ _) rfl (NDelta.pt fun _ => ⦋n⦌) ≫
    fibreMap (rightModuleOfFunctor.toAlgebra qB f) rfl _

/-- The side in `B` of an object of the bar construction over `[n]`, the marked entry first. -/
abbrev fibreFirst (hf : f ≫ qB = p) (qC : C ⟶ NDelta.{u} 1) (g : A ⟶ C) (n : ℕ) :
    (fibre (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g)) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶
      fibre qB (NDelta.pt fun _ => ⦋n + 1⦌) :=
  fibreMap (pullback.fst _ _) rfl (NDelta.pt fun _ => ⦋n⦌) ≫
    rightModuleOfFunctor.fibreSource hf n

/-- The side in `C` of an object of the bar construction over `[n]`, the marked entry last. -/
abbrev fibreSecond (hg : g ≫ qC = p) (qB : B ⟶ NDelta.{u} 1) (f : A ⟶ B) (n : ℕ) :
    (fibre (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g)) (NDelta.pt fun _ => ⦋n⦌) : SSet.{u}) ⟶
      fibre qC (NDelta.pt fun _ => ⦋n + 1⦌) :=
  fibreMap (pullback.snd _ _) (pullback.condition_assoc _).symm (NDelta.pt fun _ => ⦋n⦌) ≫
    leftModuleOfFunctor.fibreSource hg n

/-- On the fibre over `[n]` the family of `A`, the first entry in `B` and the last one in `C` form
an equivalence. -/
theorem isCategoricalEquivalence_fibreEntries (hp : IsDeltaMonoidal 1 p)
    (hB : IsDeltaMonoidal 1 qB) (hC : IsDeltaMonoidal 1 qC) (hf : IsMonoidalFunctor p qB f)
    (hg : IsMonoidalFunctor p qC g) (n : ℕ)
    {GB : (fibre qB (NDelta.pt fun _ => ⦋n + 1⦌) : SSet.{u}) ⟶ fibre qB (NDelta.corolla 1)}
    (hGB : IsAssociatedFunctor qB
      (NDelta.edgeOfHom (SimplexCategory.mkOfSucc (0 : Fin (n + 1)))) GB)
    {GC : (fibre qC (NDelta.pt fun _ => ⦋n + 1⦌) : SSet.{u}) ⟶ fibre qC (NDelta.corolla 1)}
    (hGC : IsAssociatedFunctor qC
      (NDelta.edgeOfHom (SimplexCategory.mkOfSucc (Fin.last n))) GC) :
    IsCategoricalEquivalence_o
      (lift (fibreFamily p qB qC f g n)
        (lift (fibreFirst hf.1 qC g n ≫ GB) (fibreSecond hg.1 qB f n ≫ GC))) := by
  have hA := hp.isCoCartesianFibration
  have hB' := hB.isCoCartesianFibration
  have hC' := hC.isCoCartesianFibration
  have := hA.1
  have := hB'.1
  have := hC'.1
  have := (functorBar.isCoCartesianFibration_barToBase hA hB' hC' hf hg).1
  have := (hf.isCoCartesianFibration_rightModule hA hB').1
  have := (hg.isCoCartesianFibration_module hA hC').1
  let s : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋n⦌
  have := quasicategory_fibre qB (NDelta.corolla.{u} 1)
  have := quasicategory_fibre qC (NDelta.corolla.{u} 1)
  have := quasicategory_fibre p s
  have := quasicategory_fibre (rightModuleOfFunctor.toAlgebra qB f ≫ p) s
  have := quasicategory_fibre (leftModuleOfFunctor.toAlgebra qC g ≫ p) s
  have := quasicategory_fibre (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
    (leftModuleOfFunctor.toAlgebra qC g)) s
  have := quasicategory_tensor (X := (fibre p s : SSet.{u}))
    (Y := (fibre qB (NDelta.corolla.{u} 1) : SSet.{u}))
  have hl := isIsofibration_fibreMap p (leftModuleOfFunctor.toAlgebra qC g)
    (leftModuleOfFunctor.isIsofibration_toAlgebra (f := g) hA hC') s
  have h₁ := hl.isCategoricalEquivalence_lift_of_isPullback
    (leftModuleOfFunctor.isCategoricalEquivalence_fibreSource hA hC hg n hGC)
    (isPullback_fibreMap (IsPullback.of_hasPullback (rightModuleOfFunctor.toAlgebra qB f)
        (leftModuleOfFunctor.toAlgebra qC g))
      (qP := barToBase p _ _) (qX := rightModuleOfFunctor.toAlgebra qB f ≫ p)
      (qY := leftModuleOfFunctor.toAlgebra qC g ≫ p) rfl
      (pullback.condition_assoc _).symm rfl rfl s)
  have h₂ := isCategoricalEquivalence_whiskerRight (fibre qC (NDelta.corolla.{u} 1) : SSet.{u})
    (rightModuleOfFunctor.isCategoricalEquivalence_fibreSource hA hB hf n hGB)
  have h := h₁.comp (h₂.comp (isCategoricalEquivalence_of_isIso (α_ _ _ _).hom))
  refine h.congr_areEquivalentMaps (.of_eq ?_)
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  all_goals (simp [fibreFamily, fibreFirst, fibreSecond, s]; rfl)

/-- A map into the fibre over `[n]` is an equivalence if its family of `A` and the ends of two
coCartesian transformations out of its sides, along the first interval in `B` and along the last
one in `C`, form one. -/
theorem isCategoricalEquivalence_of_transformations (hp : IsDeltaMonoidal 1 p)
    (hB : IsDeltaMonoidal 1 qB) (hC : IsDeltaMonoidal 1 qC) (hf : IsMonoidalFunctor p qB f)
    (hg : IsMonoidalFunctor p qC g) (n : ℕ) {K : SSet.{u}} [Quasicategory K]
    {J : K ⟶ fibre (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g)) (NDelta.pt fun _ => ⦋n⦌)}
    {a : K ⟶ (fibre p (NDelta.pt fun _ => ⦋n⦌) : SSet.{u})}
    (ha : AreEquivalentMaps (J ≫ fibreFamily p qB qC f g n) a)
    {b : K ⟶ (fibre qB (NDelta.corolla 1) : SSet.{u})} {TB : K ⊗ Δ[1] ⟶ B}
    (hTB : IsCoCartesianTransformation qB
      (NDelta.edgeOfHom.{u} (SimplexCategory.mkOfSucc (0 : Fin (n + 1)))).edge TB)
    (hTB₀ : ι₀ ≫ TB = (J ≫ fibreFirst hf.1 qC g n) ≫ (fibre _ _).ι)
    (hTB₁ : ι₁ ≫ TB = b ≫ (fibre qB (NDelta.corolla 1)).ι)
    {c : K ⟶ (fibre qC (NDelta.corolla 1) : SSet.{u})} {TC : K ⊗ Δ[1] ⟶ C}
    (hTC : IsCoCartesianTransformation qC
      (NDelta.edgeOfHom.{u} (SimplexCategory.mkOfSucc (Fin.last n))).edge TC)
    (hTC₀ : ι₀ ≫ TC = (J ≫ fibreSecond hg.1 qB f n) ≫ (fibre _ _).ι)
    (hTC₁ : ι₁ ≫ TC = c ≫ (fibre qC (NDelta.corolla 1)).ι)
    (h : IsCategoricalEquivalence_o (lift a (lift b c))) : IsCategoricalEquivalence_o J := by
  obtain ⟨GB, hGB⟩ := hB.isCoCartesianFibration.exists_isAssociatedFunctor
    (NDelta.edgeOfHom.{u} (SimplexCategory.mkOfSucc (0 : Fin (n + 1))))
  obtain ⟨GC, hGC⟩ := hC.isCoCartesianFibration.exists_isAssociatedFunctor
    (NDelta.edgeOfHom.{u} (SimplexCategory.mkOfSucc (Fin.last n)))
  have := (functorBar.isCoCartesianFibration_barToBase hp.isCoCartesianFibration
    hB.isCoCartesianFibration hC.isCoCartesianFibration hf hg).1
  have := quasicategory_fibre (barToBase p (rightModuleOfFunctor.toAlgebra qB f)
    (leftModuleOfFunctor.toAlgebra qC g)) (NDelta.pt fun _ : Fin 1 => ⦋n⦌)
  have := hp.isCoCartesianFibration.1
  have := hB.isCoCartesianFibration.1
  have := hC.isCoCartesianFibration.1
  have := quasicategory_fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌)
  have := quasicategory_fibre qB (NDelta.corolla.{u} 1)
  have := quasicategory_fibre qC (NDelta.corolla.{u} 1)
  have := quasicategory_tensor (X := (fibre qB (NDelta.corolla.{u} 1) : SSet.{u}))
    (Y := (fibre qC (NDelta.corolla.{u} 1) : SSet.{u}))
  have := quasicategory_tensor (X := (fibre p (NDelta.pt fun _ : Fin 1 => ⦋n⦌) : SSet.{u}))
    (Y := (fibre qB (NDelta.corolla.{u} 1) : SSet.{u}) ⊗ fibre qC (NDelta.corolla 1))
  refine (isCategoricalEquivalence_fibreEntries hp hB hC hf hg n hGB hGC).of_comp (f := J) ?_
  refine h.congr_areEquivalentMaps ?_
  rw [comp_lift, comp_lift]
  refine SatakeTheory.QuasicategoryFacts.areEquivalentMaps_prod ?_
    (SatakeTheory.QuasicategoryFacts.areEquivalentMaps_prod ?_ ?_)
  · simpa using ha.symm
  · exact (hGB.areEquivalentMaps_of_transformation hB.isCoCartesianFibration hTB hTB₀ hTB₁).trans
      (.of_eq (Category.assoc _ _ _))
  · exact (hGC.areEquivalentMaps_of_transformation hC.isCoCartesianFibration hTC hTC₀ hTC₁).trans
      (.of_eq (Category.assoc _ _ _))

end functorBar

end InfinityCat
