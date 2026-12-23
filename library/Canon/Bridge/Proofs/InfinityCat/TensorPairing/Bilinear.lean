import Canon.Bridge.Proofs.InfinityCat.BilinearDomain.Ends
import Canon.Bridge.Proofs.InfinityCat.SelfModule.Presentable
import Canon.Lemmas.InfinityCat.BilinearDomain.Bilinear
import Canon.Lemmas.InfinityCat.EquivalenceOverFibres
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Proofs.Preservation
import Canon.Lemmas.InfinityCat.TensorPairingExistence.Action
import Canon.Lemmas.InfinityCat.TensorPairingExistence.CoCartesianEdges
import Canon.Lemmas.FurtherNotions.ModuleUnit.ActionBilinear

/-!
# The pairing of left modules with objects preserves colimits in each variable

Over the empty set the underlying object of `N ⊗ m` is the action of the underlying object of
`N` on `m`, which preserves small colimits in each variable for a module in presentable
infinity-categories.  As the underlying object of a left module is conservative and preserves
small colimits, the pairing preserves them as well (Lurie, *Higher algebra*, Theorem 4.8.4.6).

## Main results

* `InfinityCat.PreservesColimitsInEachVariable.of_isConservative`
* `InfinityCat.pairingPairs.IsTensor.isBilinearFunctor`
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- A functor of two variables followed by a conservative map that preserves small colimits
preserves them in each variable if the composite does up to equivalence, the target having small
colimits. -/
theorem PreservesColimitsInEachVariable.of_isConservative {X Y Z Z' : SSet.{u}} [Quasicategory X]
    [Quasicategory Y] [Quasicategory Z] [Quasicategory Z'] {G : X ⊗ Y ⟶ Z} {W : X ⊗ Y ⟶ Z'}
    {U : Z ⟶ Z'} (e : AreNaturallyEquivalent (G ≫ U) W) (hU : IsConservative U)
    (hW : PreservesColimitsInEachVariable.{w} W) (hUp : SSet.PreservesSmallColimits.{w} U)
    (hZ : HasSmallColimits.{w} Z) : PreservesColimitsInEachVariable.{w} G :=
  ⟨fun y => preservesSmallColimits_of_isConservative
      (by simpa only [Category.assoc] using e.comp_left (lift (𝟙 X) (SSet.const y)))
      hU (hW.1 y) hUp hZ,
    fun x => preservesSmallColimits_of_isConservative
      (by simpa only [Category.assoc] using e.comp_left (lift (SSet.const x) (𝟙 Y)))
      hU (hW.2 x) hUp hZ⟩

/-- A natural equivalence over the target base restricts to the maps of fibres over a map of
bases. -/
theorem AreNaturallyEquivalentOver.fibreMapOver {X Y S T : SSet.{u}} {π : X ⟶ S} {π' : Y ⟶ T}
    {g : S ⟶ T} {F G : X ⟶ Y} {hF : F ≫ π' = π ≫ g} {hG : G ≫ π' = π ≫ g}
    (h : AreNaturallyEquivalentOver π' F G) (x : S _⦋0⦌) :
    AreNaturallyEquivalent (InfinityCat.fibreMapOver g F hF x)
      (InfinityCat.fibreMapOver g G hG x) := by
  have e := h.fibreMap (hF := hF) (hG := hG) (g.app _ x)
  have hi : (fibre π x).ι ≫ π ≫ g = SSet.const (g.app _ x) := by
    rw [← Category.assoc, fibre_ι_comp, const_comp]
  let i : (fibre π x : SSet.{u}) ⟶ fibre (π ≫ g) (g.app _ x) :=
    Subcomplex.lift (fibre π x).ι (range_le_fibre _ _ _ hi)
  have key : ∀ (K : X ⟶ Y) (hK : K ≫ π' = π ≫ g),
      InfinityCat.fibreMapOver g K hK x =
        i ≫ InfinityCat.fibreMap K hK (g.app _ x) := fun K hK => by
    rw [← cancel_mono (fibre π' (g.app _ x)).ι, Category.assoc, fibreMapOver_ι,
      Straightening.fibreMap_ι, Subcomplex.lift_ι_assoc]
  rw [key F hF, key G hG]
  exact e.comp_left i

namespace pairingPairs.IsTensor

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}
  {A : (algebraObjects (associativeMonoidal q)) _⦋0⦌}
  {P : modulePairs
      (leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A)
      (leftModuleFamily.toAlgebra q (selfModule.toBase q) (selfModule.toAlgebra q) A) s r ⟶
    leftModuleFamily q s r A}

/-- **The pairing is bilinear and preserves small colimits in each variable**, for underlying
objects of left modules in `q` and in the module that preserve small colimits, the second
conservative. -/
theorem isBilinearFunctor {h : IsCommutativeModule q s r} (hP : pairingPairs.IsTensor h P)
    (hM : IsPresentableCommutativeModule.{w} q s r)
    (hN : IsCommutativeModule q
      (leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A)
      (leftModuleFamily.toAlgebra q (selfModule.toBase q) (selfModule.toAlgebra q) A))
    {U : leftModuleFamily q s r A ⟶ M} (hU : leftModuleFamily.IsUnderlyingFunctor q s r A U)
    {U₁ : algebraModules q A ⟶ selfModule q}
    (hU₁ : leftModuleFamily.IsUnderlyingFunctor q (selfModule.toBase q) (selfModule.toAlgebra q) A
      U₁)
    (hUc : IsConservative (fibreMap U hU.comp_base (NMarked.pt 0)))
    (hUp : SSet.PreservesSmallColimits.{w} (fibreMap U hU.comp_base (NMarked.pt 0)))
    (hU₁p : SSet.PreservesSmallColimits.{w} (fibreMap U₁ hU₁.comp_base (NMarked.pt 0)))
    (hT : HasSmallColimits.{w}
      (fibre (leftModuleFamily.toBase q s r A) (NMarked.pt 0) : SSet.{u})) :
    modulePairs.IsBilinearFunctor.{w}
      (leftModuleFamily.toBase q (selfModule.toBase q) (selfModule.toAlgebra q) A)
      (leftModuleFamily.toAlgebra q (selfModule.toBase q) (selfModule.toAlgebra q) A) s r
      (leftModuleFamily.toBase q s r A) (leftModuleFamily.toAlgebra q s r A) P := by
  refine modulePairs.isBilinearFunctor_iff.2
    ⟨hP.1.2.1, hP.1.1, fun e he => hP.isCoCartesianEdge_map h e he, ?_⟩
  have hV := selfModule.isCommutativeModule h.isSymmetricMonoidal
  have := h.isCoCartesianFibration.1
  have := hN.isCoCartesianFibration.1
  have := hV.isCoCartesianFibration.1
  have := (leftModuleFamily.isCoCartesianFibration_toBase A h).1
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  let pt₂ := NMarked.pt.{u} (ι := Fin 2) 0
  have : Quasicategory (fibre s (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre (selfModule.toBase q) (NMarked.pt 0) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (fibre (leftModuleFamily.toBase q s r A) (NMarked.pt 0) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (fibre (leftModuleFamily.toBase q (selfModule.toBase q)
      (selfModule.toAlgebra q) A) (NMarked.pt 0) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨act, ha⟩ := IsSelfAction.exists_action h
  obtain ⟨-, hs, -, Ha, hHa, hact⟩ :=
    modulePairs.isBilinearFunctor_iff.1 (ha.isBilinearFunctor hM)
  obtain ⟨-, hX, G, hG₁, hG₂⟩ := bilinearDomain.isEquivalence_ends hN h
  let J := bilinearDomain.mapFst s r U₁ hU₁.comp_base hU₁.comp_algebra
  let J₀ := fibreMap J (bilinearDomain.mapFst_toBase s r U₁ hU₁.comp_base hU₁.comp_algebra) pt₂
  let P₀ := fibreMapOver (NMarked.relabel NMarked.keepBoth) P hP.1.1 pt₂
  let U₀ := fibreMap U hU.comp_base (NMarked.pt 0)
  refine ⟨G ≫ P₀, PreservesColimitsInEachVariable.of_isConservative (U := U₀) ?_ hUc
    (hHa.whiskerRight_comp hU₁p) hUp hT, ?_⟩
  · -- over the empty set the underlying object of the pairing is the action
    have θ := (hP.areNaturallyEquivalentOver_action h ha hU hU₁ (J' := J)
      (bilinearDomain.mapFst_fstVar s r U₁ _ _) (bilinearDomain.mapFst_sndVar s r U₁ _ _)
      (bilinearDomain.mapFst_toBase s r U₁ _ _)).comp_of_comm (q := s) (𝟙 M) (pullback.snd _ _)
        ((Category.id_comp s).trans (pullback.lift_snd _ _ _).symm)
    simp only [Category.comp_id] at θ
    have hJ : (J ≫ act) ≫ s = bilinearDomain.toBase _ _ s r ≫ NMarked.relabel NMarked.keepBoth := by
      rw [Category.assoc, hs]
      exact (Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ NMarked.relabel NMarked.keepBoth)
          (bilinearDomain.mapFst_toBase s r U₁ _ _))
    have hPU : (P ≫ U) ≫ s = bilinearDomain.toBase _ _ s r ≫ NMarked.relabel NMarked.keepBoth := by
      rw [Category.assoc, hU.comp_base]
      exact hP.1.1
    have key := θ.fibreMapOver (hF := hJ) (hG := hPU) pt₂
    have e₁ : fibreMapOver (NMarked.relabel NMarked.keepBoth) (J ≫ act) hJ pt₂ =
        J₀ ≫ fibreMapOver (NMarked.relabel NMarked.keepBoth) act hs pt₂ := by
      rw [← cancel_mono (fibre s _).ι, fibreMapOver_ι, Category.assoc, fibreMapOver_ι,
        Straightening.fibreMap_ι_assoc]
    have e₂ : fibreMapOver (NMarked.relabel NMarked.keepBoth) (P ≫ U) hPU pt₂ = P₀ ≫ U₀ := by
      refine (cancel_mono (fibre s _).ι).1 ?_
      refine (fibreMapOver_ι _ _ _ _).trans ?_
      refine Eq.trans ?_ (Category.assoc _ _ _).symm
      refine Eq.trans ?_ (congrArg (P₀ ≫ ·) (Straightening.fibreMap_ι _ _ _).symm)
      exact ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ U) (fibreMapOver_ι _ _ _ _).symm)).trans (Category.assoc _ _ _)
    rw [e₁, e₂] at key
    -- hence the pairing followed by the underlying object is the action on underlying objects
    have e₃ := congrArg (· ≫ Ha)
      (bilinearDomain.fibreMap_mapFst_ends s r U₁ hU₁.comp_base hU₁.comp_algebra)
    simp only [Category.assoc] at e₃
    have k₂ := key.symm.trans (hact.comp_left J₀)
    have k₃ := (e₃ ▸ k₂).comp_left G
    have k₄ := hG₂.comp_right ((fibreMap U₁ hU₁.comp_base (NMarked.pt 0) ▷ _) ≫ Ha)
    simp only [Category.assoc, Category.id_comp] at k₄
    exact (congrArg (AreNaturallyEquivalent · _) (Category.assoc G P₀ U₀)).mpr (k₃.trans k₄)
  · exact (congrArg₂ AreNaturallyEquivalent (Category.id_comp P₀) (Category.assoc _ _ _)).mp
      (hG₁.comp_right P₀)

end pairingPairs.IsTensor

end InfinityCat
