import Canon.Bridge.Proofs.InfinityCat.Directions.Cells
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.LeftTensored
import Canon.Bridge.Proofs.InfinityCat.RelativeNerveComposite.EquivalentMaps
import Canon.InfinityCat.MonoidalTensor
import Canon.Lemmas.InfinityCat.TransportCalculus

/-!
# The action on a monoidal infinity-category along a monoidal functor

For a monoidal functor `f : A ⟶ B` the action of `A` on `B`, as tensored over it, is
`(a, b) ↦ f a ⊗ b` on underlying infinity-categories (Lurie, *Higher algebra*, Example 4.2.1.16).

## Main results

* `InfinityCat.IsActionFunctor.areEquivalentMaps_module`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {A B : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {q : B ⟶ NDelta.{u} 1} {f : A ⟶ B}

open leftModuleOfFunctor in
/-- **The action along a monoidal functor.**  An action functor of `B`, as tensored over `A` along
`f`, is `(a, b) ↦ f a ⊗ b`. -/
theorem IsActionFunctor.areEquivalentMaps_module (hp : IsDeltaMonoidal 1 p)
    (hf : IsMonoidalFunctor p q f)
    {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (tensoredUnderlying p (toAlgebra q f) : SSet.{u}) ⟶
      (tensoredUnderlying p (toAlgebra q f) : SSet.{u})}
    (hT : IsActionFunctor p (toAlgebra q f) T)
    {T₂ : (deltaUnderlying 1 q : SSet.{u}) ⊗ (deltaUnderlying 1 q : SSet.{u}) ⟶
      (deltaUnderlying 1 q : SSet.{u})} (hT₂ : IsMonoidalProduct q T₂) :
    AreEquivalentMaps (T ≫ fibreSource hf.1 0)
      ((fibreMap f hf.1 (NDelta.corolla 1) ⊗ₘ fibreSource hf.1 0) ≫ T₂) := by
  obtain ⟨F, D, hF, hD, hDT⟩ := hT
  obtain ⟨hq, F₀, F₁, D₂, G, hF₀, hF₁, hD₂, hunit, -, hGD⟩ := hT₂
  have hA := hp.isCoCartesianFibration
  have hB := hq.isCoCartesianFibration
  have hLT := hf.isLeftTensored_module hp hq
  have hM := hLT.isCoCartesianFibration
  have := hA.1
  have := hB.1
  have := hM.1
  have := quasicategory_nDelta_one.{u}
  have := fun t => quasicategory_fibre p t
  have := fun t => quasicategory_fibre q t
  have := fun t => quasicategory_fibre (toAlgebra q f ≫ p) t
  let P := fibreMap (toAlgebra q f) (rfl : toAlgebra q f ≫ p = _) (NDelta.pt fun _ => ⦋1⦌)
  let g₀ := fibreMap f hf.1 (NDelta.corolla.{u} 1)
  -- forgetting the marked entry keeps the first entry of the source
  have h₀ : AreEquivalentMaps (P ≫ g₀) (fibreSource hf.1 1 ≫ F₀) := by
    have e : fibreMap (pullback.snd f (selfTensored.toOperad q)) (snd_toBase hf.1)
        (NDelta.pt fun _ => ⦋1⦌) ≫ selfTensored.fibreSource q 1 = fibreSource hf.1 1 := by
      rw [← cancel_mono (fibre q _).ι, Category.assoc, fibreMapTo_ι, fibreMapTo_ι,
        ← Category.assoc, fibreMap, Subcomplex.lift_ι, Category.assoc]
      rfl
    have hF₀' : IsAssociatedFunctor q (NDelta.edgeOfHom.{u}
        (SimplexCategory.δ (Fin.last (1 + 1)) : ⦋1⦌ ⟶ ⦋1 + 1⦌)) F₀ := by
      refine (congrArg (fun e => IsAssociatedFunctor q e F₀) (Edge.ext ?_)).mpr hF₀
      refine ComposableArrows.ext₁ rfl rfl ?_
      refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
      refine congrArg Quiver.Hom.op (funext fun k => ?_)
      ext i : 3
      fin_cases i <;> rfl
    have h := (selfTensored.areEquivalentMaps_toOperad hB 1 hF₀').precomp
      (fibreMap (pullback.snd f (selfTensored.toOperad q)) (snd_toBase hf.1)
        (NDelta.pt fun _ => ⦋1⦌))
    refine (AreEquivalentMaps.of_eq ?_).trans (h.trans (.of_eq
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ F₀) e))))
    refine (cancel_mono (fibre q (NDelta.corolla.{u} 1)).ι).1 ?_
    refine (Category.assoc _ _ _).trans ((congrArg (P ≫ ·) (Subcomplex.lift_ι _ _)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ f) (Subcomplex.lift_ι _ _)).trans ?_)
    refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (fibreMap (pullback.snd f
      (selfTensored.toOperad q)) (snd_toBase hf.1) (NDelta.pt fun _ => ⦋1⦌) ≫ ·)
      (Subcomplex.lift_ι _ _)))).symm
    refine Eq.trans ?_ ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ selfTensored.toOperad q)
      (Subcomplex.lift_ι _ _)).trans (Category.assoc _ _ _))).symm
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) pullback.condition)
  have hδ₀ : NDelta.addMarked.app _
      (NDelta.edgeOf.{u} (SimplexCategory.δ (0 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌)).edge =
        (NDelta.cellEdge.{u} (fun _ => ⦋2⦌) fun _ => (1 : Fin 2)).edge := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
    refine congrArg Quiver.Hom.op (funext fun k => ?_)
    ext i : 3
    fin_cases i <;> rfl
  have hδ₁ : NDelta.addMarked.app _
      (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌)).edge =
        (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 3))).edge := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    refine Eq.trans ?_ ((Category.id_comp _).symm.trans (congrArg _ (Category.comp_id _).symm))
    refine congrArg Quiver.Hom.op (funext fun k => ?_)
    ext i : 3
    fin_cases i <;> rfl
  have h₁ := areEquivalentMaps_comp_fibreSource hA hB hf (n := 1) (m := 0) hδ₀ hF hF₁
  have h₂ := areEquivalentMaps_comp_fibreSource hA hB hf (n := 1) (m := 0) hδ₁ hD hD₂
  -- the pair is an equivalence by the Segal condition
  obtain ⟨F', hF', hE⟩ := hLT.segal 1
  have hδ : (NDelta.edgeOf.{u} (SimplexCategory.δ (0 : Fin 2) : ⦋0⦌ ⟶ ⦋1⦌)) =
      NDelta.lastVertexEdge 1 := by
    refine congrArg NDelta.edgeOf ?_
    ext i : 3
    fin_cases i; rfl
  rw [hδ] at hF
  obtain ⟨h, hh, hh₀, hh₁⟩ := hF
  have hFF : AreEquivalentMaps (lift P F') (lift P F) := by
    refine SatakeTheory.QuasicategoryFacts.areEquivalentMaps_prod ?_ ?_
    · rw [lift_fst, lift_fst]
      exact .refl _
    · rw [lift_snd, lift_snd]
      exact ((hF'.areEquivalentMaps_of_transformation hM hh
        (hh₀.trans (Category.id_comp _).symm) hh₁).trans (.of_eq (Category.id_comp _))).symm
  have := quasicategory_tensor (X := (fibre p (NDelta.pt fun _ => ⦋1⦌) : SSet.{u}))
    (Y := (tensoredUnderlying p (toAlgebra q f) : SSet.{u}))
  have hE' : IsCategoricalEquivalence_o (lift P F) :=
    ((isEquivalence_iff_isCategoricalEquivalence _).1 hE).congr_areEquivalentMaps hFF
  refine hE'.areEquivalentMaps_of_precomp ?_
  refine (((AreNaturallyEquivalent.areEquivalentMaps hDT).symm.postcomp _).trans h₂).trans ?_
  have hpair : AreEquivalentMaps (fibreSource hf.1 1 ≫ lift F₀ F₁)
      (lift P F ≫ (g₀ ⊗ₘ fibreSource hf.1 0)) := by
    refine SatakeTheory.QuasicategoryFacts.areEquivalentMaps_prod ?_ ?_
    · erw [Category.assoc, lift_fst, Category.assoc, tensorHom_fst, lift_fst_assoc]
      exact h₀.symm
    · erw [Category.assoc, lift_snd, Category.assoc, tensorHom_snd, lift_snd_assoc]
      exact h₁.symm
  refine AreEquivalentMaps.trans ?_ (hpair.postcomp T₂)
  refine AreEquivalentMaps.trans ?_
    ((AreNaturallyEquivalent.areEquivalentMaps hGD).precomp (fibreSource hf.1 1 ≫ lift F₀ F₁))
  have hu := ((AreNaturallyEquivalent.areEquivalentMaps hunit).precomp
    (fibreSource hf.1 1)).postcomp D₂
  simp only [Category.assoc, Category.id_comp] at hu ⊢
  exact hu

end InfinityCat
