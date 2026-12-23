import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Balanced
import Canon.Bridge.Proofs.InfinityCat.ExteriorProduct.Ends
import Canon.Lemmas.InfinityCat.PresentableTensor.InternalHom
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousTransfer
import Canon.Lemmas.InfinityCat.SmallColimits

/-!
# Exterior products are balanced and preserve colimits in each variable

When the two monoidal functors preserve colimits and the tensor product of the target preserves
them in each variable, an exterior product is balanced and cocontinuous in each variable.

## Main results

* `InfinityCat.rightModuleOfFunctor.isEquivalence_fibreSource`
* `InfinityCat.IsExteriorProduct.isBalancedCocontinuous`
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp

namespace InfinityCat

variable {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {qE : E ⟶ NDelta.{u} 1}
  {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E} {hC : C ⟶ E}

namespace PreservesColimitsInEachVariable

/-- Precomposing each variable with functors that preserve small colimits keeps colimits in each
variable. -/
theorem tensorHom_comp {X Y X' Y' Z : SSet.{u}} {G : X' ⊗ Y' ⟶ Z}
    (hG : PreservesColimitsInEachVariable.{w} G) {a : X ⟶ X'} {b : Y ⟶ Y'}
    (ha : SSet.PreservesSmallColimits.{w} a) (hb : SSet.PreservesSmallColimits.{w} b) :
    PreservesColimitsInEachVariable.{w} ((a ⊗ₘ b) ≫ G) := by
  refine ⟨fun y => ?_, fun x => ?_⟩
  · have e : lift (𝟙 X) (SSet.const y) ≫ (a ⊗ₘ b) ≫ G =
        a ≫ lift (𝟙 X') (SSet.const (b.app _ y)) ≫ G := by
      rw [lift_map_assoc, ← Category.assoc a, comp_lift, Category.id_comp, Category.comp_id,
        const_comp, comp_const]
    exact e ▸ PresentableObj.preservesSmallColimits_comp ha (hG.1 _)
  · have e : lift (SSet.const x) (𝟙 Y) ≫ (a ⊗ₘ b) ≫ G =
        b ≫ lift (SSet.const (a.app _ x)) (𝟙 Y') ≫ G := by
      rw [lift_map_assoc, ← Category.assoc b, comp_lift, Category.id_comp, Category.comp_id,
        const_comp, comp_const]
    exact e ▸ PresentableObj.preservesSmallColimits_comp hb (hG.2 _)

/-- Preservation of colimits in each variable is invariant under natural equivalence. -/
theorem of_areNaturallyEquivalent {X Y Z : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    [Quasicategory Z]
    (hZ : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)), HasColimitsOfShape K Z)
    {G G' : X ⊗ Y ⟶ Z} (hG : PreservesColimitsInEachVariable.{w} G)
    (h : AreNaturallyEquivalent G G') : PreservesColimitsInEachVariable.{w} G' :=
  ⟨fun y => preservesSmallColimits_of_areNaturallyEquivalent hZ (hG.1 y)
      (h.comp_left (lift (𝟙 X) (SSet.const y))),
    fun x => preservesSmallColimits_of_areNaturallyEquivalent hZ (hG.2 x)
      (h.comp_left (lift (SSet.const x) (𝟙 Y)))⟩

end PreservesColimitsInEachVariable

namespace rightModuleOfFunctor

/-- Over `[0]` the marked source identifies `B`, as right tensored over `A`, with its underlying
infinity-category. -/
theorem isEquivalence_fibreSource (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 qB)
    (hf : IsMonoidalFunctor p qB f) :
    IsEquivalence (fibreMapTo (source qB f) (source_comp hf.1) (NDelta.addMarkedFirst_pt 0) :
      (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) ⟶ fibre qB (NDelta.corolla 1)) := by
  let s : (NDelta.{u} 1) _⦋0⦌ := NDelta.pt fun _ => ⦋0⦌
  have hc := hq.isCoCartesianFibration
  have := hp.isCoCartesianFibration.1
  have := hc.1
  have hR := rightSelfTensored.isCoCartesianFibration_toBase hc
  have := hR.1
  have := (hf.isCoCartesianFibration_rightModule hp.isCoCartesianFibration hc).1
  have := quasicategory_nDelta_one.{u}
  have := fun t => quasicategory_fibre p t
  have := fun t => quasicategory_fibre qB t
  have := fun t => quasicategory_fibre (rightSelfTensored.toBase qB) t
  have := fun t => quasicategory_fibre (toAlgebra qB f ≫ p) t
  have : Quasicategory (fibre (rightSelfTensored.toOperad qB ≫ qB) s : SSet.{u}) :=
    quasicategory_fibre (rightSelfTensored.toBase qB) s
  have := quasicategory_tensor (X := (fibre qB s : SSet.{u}))
    (Y := (fibre qB (NDelta.pt fun _ => ⦋0 + 1⦌) : SSet.{u}))
  have := quasicategory_tensor (X := (fibre p s : SSet.{u}))
    (Y := (fibre qB (NDelta.pt fun _ => ⦋0 + 1⦌) : SSet.{u}))
  have hS := isCategoricalEquivalence_of_rlp (rightSelfTensored.rlp_fibreSource hc 0)
  have h₁ : IsCategoricalEquivalence_o
      (lift (fibreMap (rightSelfTensored.toOperad qB) rfl s)
        (rightSelfTensored.fibreSource qB 0)) := by
    refine IsCategoricalEquivalence_o.of_comp
      (hq.isCategoricalEquivalence_snd_pt_zero _) ?_
    erw [lift_snd]
    exact hS
  have hsnd : (pullback.snd f (rightSelfTensored.toOperad qB) :
      rightModuleOfFunctor qB f ⟶ _) ≫ rightSelfTensored.toBase qB = toAlgebra qB f ≫ p := by
    rw [rightSelfTensored.toBase, ← Category.assoc, ← pullback.condition, Category.assoc, hf.1]
    rfl
  have e : fibreMap (pullback.snd f (rightSelfTensored.toOperad qB)) hsnd s ≫
      rightSelfTensored.fibreSource qB 0 =
        fibreMapTo (source qB f) (source_comp hf.1) (NDelta.addMarkedFirst_pt 0) := by
    rw [← cancel_mono (fibre qB _).ι, Category.assoc, fibreMapTo_ι, fibreMapTo_ι,
      ← Category.assoc, fibreMap, Subcomplex.lift_ι, Category.assoc]
    rfl
  have : Quasicategory (fibre (pullback.fst f (rightSelfTensored.toOperad qB) ≫ p) s : SSet.{u}) :=
    quasicategory_fibre (toAlgebra qB f ≫ p) s
  have h₂ := (rightSelfTensored.isIsofibration_fibreMap_toOperad hc
      s).isCategoricalEquivalence_lift_of_isPullback h₁
    (isPullback_fibreMap (IsPullback.of_hasPullback f (rightSelfTensored.toOperad qB)) rfl
      hsnd hf.1 rfl s)
  rw [isEquivalence_iff_isCategoricalEquivalence]
  have h₃ := h₂.comp (hp.isCategoricalEquivalence_snd_pt_zero _)
  erw [lift_snd] at h₃
  exact (congrArg IsCategoricalEquivalence_o e).mp h₃

end rightModuleOfFunctor

namespace leftModuleOfFunctor

/-- Over `[0]` the marked source identifies `C`, as left tensored over `A`, with its underlying
infinity-category. -/
theorem isEquivalence_fibreSource (hp : IsDeltaMonoidal 1 p) (hq : IsDeltaMonoidal 1 qC)
    (hg : IsMonoidalFunctor p qC g) :
    IsEquivalence (fibreSource hg.1 0 :
      (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) ⟶ fibre qC (NDelta.corolla 1)) := by
  have hc := hq.isCoCartesianFibration
  have := hp.isCoCartesianFibration.1
  have := hc.1
  have := quasicategory_nDelta_one.{u}
  have := (hg.isCoCartesianFibration_module hp.isCoCartesianFibration hc).1
  have := fun t => quasicategory_fibre p t
  have := fun t => quasicategory_fibre qC t
  have := fun t => quasicategory_fibre (toAlgebra qC g ≫ p) t
  have := quasicategory_tensor (X := (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}))
    (Y := (fibre qC (NDelta.corolla 1) : SSet.{u}))
  have hid : IsAssociatedFunctor qC (NDelta.edgeOfHom.{u} (SimplexCategory.mkOfSucc (Fin.last 0)))
      (𝟙 (fibre qC (NDelta.corolla 1) : SSet.{u})) := by
    have e : (NDelta.edgeOfHom.{u} (SimplexCategory.mkOfSucc (Fin.last 0))) =
        Edge.id (NDelta.corolla.{u} 1) := by
      refine (congrArg NDelta.edgeOfHom (?_ : _ = 𝟙 ⦋1⦌)).trans ?_
      · ext i : 3
        fin_cases i <;> rfl
      · exact nerve.edgeMk_id _
    rw [e]
    exact isAssociatedFunctor_id hc _
  rw [isEquivalence_iff_isCategoricalEquivalence]
  have := (isCategoricalEquivalence_fibreSource hp.isCoCartesianFibration hq hg 0 hid).comp
    (hp.isCategoricalEquivalence_snd_pt_zero _)
  erw [lift_snd, Category.comp_id] at this
  exact this

end leftModuleOfFunctor

namespace IsExteriorProduct

open functorBar

/-- **An exterior product is balanced and preserves colimits in each variable** when the underlying
functors of `hB` and `hC` preserve small colimits and the tensor product of `E` is read off from a
functor of two variables that preserves them in each. -/
theorem isBalancedCocontinuous (hp : IsDeltaMonoidal 1 p) (hqB : IsDeltaMonoidal 1 qB)
    (hqC : IsDeltaMonoidal 1 qC) (hE : IsDeltaMonoidal 1 qE)
    {P : functorBar qB qC f g ⟶ (deltaUnderlying 1 qE : SSet.{u})}
    (hP : IsExteriorProduct qB qC qE f g hB hC p P)
    (hcol : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
      HasColimitsOfShape K (deltaUnderlying 1 qE : SSet.{u}))
    (hB' : SSet.PreservesSmallColimits.{w} (fibreMap hB hP.2.2.1.1 (NDelta.corolla 1)))
    (hC' : SSet.PreservesSmallColimits.{w} (fibreMap hC hP.2.2.2.1.1 (NDelta.corolla 1)))
    (hM : ∃ M : (deltaUnderlying 1 qE : SSet.{u}) ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
        deltaUnderlying 1 qE, PreservesColimitsInEachVariable.{w} M ∧
      ∀ {F₀ F₁ T : (fibre qE (NDelta.pt fun _ => ⦋2⦌) : SSet.{u}) ⟶
          fibre qE (NDelta.corolla 1)},
        IsAssociatedFunctor qE
            (NDelta.edgeOfHom (SimplexCategory.δ (Fin.last 2) : ⦋1⦌ ⟶ ⦋2⦌)) F₀ →
          IsAssociatedFunctor qE
            (NDelta.edgeOfHom (SimplexCategory.δ (0 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌)) F₁ →
          IsAssociatedFunctor qE
            (NDelta.edgeOfHom (SimplexCategory.δ (1 : Fin 3) : ⦋1⦌ ⟶ ⦋2⦌)) T →
          AreNaturallyEquivalent (CartesianMonoidalCategory.lift F₀ F₁ ≫ M) T) :
    IsBalancedCocontinuous.{w} p (rightModuleOfFunctor.toAlgebra qB f)
      (leftModuleOfFunctor.toAlgebra qC g) P := by
  obtain ⟨M, hM, hMT⟩ := hM
  obtain ⟨F₀, F₁, T, σ, hF₀, hF₁, hT, hσ, hends⟩ := hP.exists_ends hE
  have hc := hE.isCoCartesianFibration
  have := hc.1
  have := hqB.isCoCartesianFibration.1
  have := hqC.isCoCartesianFibration.1
  have := quasicategory_nDelta_one.{u}
  have := fun t => quasicategory_fibre qE t
  have := fun t => quasicategory_fibre qB t
  have := fun t => quasicategory_fibre qC t
  refine ⟨fun e he => hP.isInvertibleEdge_app hE hp.isCoCartesianFibration
    hqB.isCoCartesianFibration hqC.isCoCartesianFibration he,
    (fstEnd hP.1.1 hP.2.2.1.1 ⊗ₘ sndEnd hP.2.1.1 hP.2.2.2.1.1) ≫ σ ≫ T,
    PreservesColimitsInEachVariable.tensorHom_comp ?_ ?_ ?_, hends⟩
  · have h := ((hMT hF₀ hF₁ hT).comp_left σ).symm.trans (by
      simpa only [Category.assoc, Category.id_comp] using hσ.comp_right M)
    exact hM.of_areNaturallyEquivalent hcol h.symm
  · have := (hP.1.isCoCartesianFibration_rightModule hp.isCoCartesianFibration
      hqB.isCoCartesianFibration).1
    have := quasicategory_fibre (rightModuleOfFunctor.toAlgebra qB f ≫ p)
      (NDelta.pt fun _ : Fin 1 => ⦋0⦌)
    have e : fstEnd hP.1.1 hP.2.2.1.1 = fibreMapTo (rightModuleOfFunctor.source qB f)
        (rightModuleOfFunctor.source_comp hP.1.1) (NDelta.addMarkedFirst_pt 0) ≫
          fibreMap hB hP.2.2.1.1 (NDelta.corolla 1) := by
      refine (cancel_mono (fibre qE _).ι).1 ((fibreMapTo_ι _ _ _).trans (Eq.symm ?_))
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ hB) (fibreMapTo_ι _ _ _)).trans
          (Category.assoc _ _ _))))
    rw [e]
    exact PresentableObj.preservesSmallColimits_comp
      (rightModuleOfFunctor.isEquivalence_fibreSource hp hqB hP.1).preservesSmallColimits hB'
  · have := (hP.2.1.isCoCartesianFibration_module hp.isCoCartesianFibration
      hqC.isCoCartesianFibration).1
    have := quasicategory_fibre (leftModuleOfFunctor.toAlgebra qC g ≫ p)
      (NDelta.pt fun _ : Fin 1 => ⦋0⦌)
    have e : sndEnd hP.2.1.1 hP.2.2.2.1.1 = leftModuleOfFunctor.fibreSource hP.2.1.1 0 ≫
        fibreMap hC hP.2.2.2.1.1 (NDelta.corolla 1) := by
      refine (cancel_mono (fibre qE _).ι).1 ((fibreMapTo_ι _ _ _).trans (Eq.symm ?_))
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ hC) (fibreMapTo_ι _ _ _)).trans
          (Category.assoc _ _ _))))
    rw [e]
    exact PresentableObj.preservesSmallColimits_comp
      (leftModuleOfFunctor.isEquivalence_fibreSource hp hqC hP.2.1).preservesSmallColimits hC'

end IsExteriorProduct

end InfinityCat
