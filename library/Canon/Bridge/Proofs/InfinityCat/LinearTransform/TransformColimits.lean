import Canon.Bridge.Proofs.InfinityCat.LinearColimits.Existence
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.ExistenceOfAdjunction
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.Unique
import Canon.Lemmas.InfinityCat.FreeLinear.LeftTensoredEdges
import Canon.Lemmas.InfinityCat.LeftModuleConservative
import Canon.Lemmas.InfinityCat.LinearPrecomposition
import Canon.Lemmas.InfinityCat.Proofs.GeneratedConservative

/-!
# Generators and colimits for integral transforms

An edge of colimit-preserving linear functors is invertible as soon as its values at a set of
objects generating the underlying infinity-category are.  An integral transform preserves small
colimits in the kernel: its value at an object is the right adjoint of the tensor product with
that object, and colimits of linear functors are computed objectwise (Ben-Zvi, Francis and
Nadler, *Integral transforms and Drinfeld centers*, proof of Theorem 4.14).

## Main results

* `InfinityCat.isInvertibleEdge_cocontinuousLinearFunctors_of_generators`.
* `InfinityCat.transform_evalAt`: the values of a transform with a family.
* `InfinityCat.preservesSmallColimits_transform_of_family`: the transform preserves colimits.
* `InfinityCat.IsIntegralTransform.preservesSmallColimits`: so does every integral transform of
  a linear adjunction.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {A M N : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {r : M ⟶ A} {s : N ⟶ A}

/-- The underlying functor of a colimit-preserving linear functor is an object of `Fun^L`. -/
theorem range_cocontinuousLinearFunctorsUnderlying_le :
    Subcomplex.range (cocontinuousLinearFunctorsUnderlying.{w} p r s) ≤
      cocontinuousFunctors.{w} (tensoredUnderlying p r : SSet.{u})
        (tensoredUnderlying p s : SSet.{u}) := by
  refine range_le_fullSubcomplex _ fun x => ?_
  obtain ⟨h, hh⟩ := (linearFunctorsOn_vertex (P := fun F =>
    ∃ h : IsLinearFunctor p r s F, SSet.PreservesSmallColimits.{w} h.underlying) x).2
  refine (vertex_mem_fullSubcomplex_iff _).1 ((mem_cocontinuousFunctors_iff _).2 ?_)
  exact (congrArg SSet.PreservesSmallColimits.{w} (homOfVertex_linearFunctorsUnderlying
    (P := fun F => ∃ h : IsLinearFunctor p r s F, SSet.PreservesSmallColimits.{w} h.underlying)
    x h)).mpr hh

/-- A map whose values lie in a subcomplex inverts the edges that the map to the subcomplex
inverts. -/
theorem isInvertibleEdge_map_of_lift {X Y : SSet.{u}} {S : Y.Subcomplex} {φ : X ⟶ Y}
    (hφ : Subcomplex.range φ ≤ S) {a b : X _⦋0⦌} (f : Edge a b)
    (h : IsInvertibleEdge (Edge.mk' (f.map (Subcomplex.lift φ hφ)).edge)) :
    IsInvertibleEdge (f.map φ) :=
  isInvertibleEdge_of_edge_eq (f := (Edge.mk' _).map S.ι) rfl (h.map S.ι)

/-- **An edge of colimit-preserving linear functors is invertible when its values at generators
are.** -/
theorem isInvertibleEdge_cocontinuousLinearFunctors_of_generators (hM : IsLeftTensored p r)
    (hN : IsLeftTensored p s) {S : Set ((tensoredUnderlying p r : SSet.{u}) _⦋0⦌)}
    (hS : GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n)) S)
    {a b : (cocontinuousLinearFunctors.{w} p r s : SSet.{u}) _⦋0⦌} (f : Edge a b)
    (hf : ∀ m ∈ S, IsInvertibleEdge (f.map (cocontinuousLinearFunctorsUnderlying.{w} p r s ≫
      SSet.evalAt (tensoredUnderlying p s : SSet.{u}) m))) :
    IsInvertibleEdge f := by
  have := hN.innerFibration
  have := hM.innerFibration
  have := quasicategory_nDelta_one.{u}
  have := hN.isCoCartesianFibration.1
  have := hM.isCoCartesianFibration.1
  have : Quasicategory (tensoredUnderlying p r : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (tensoredUnderlying p s : SSet.{u}) := quasicategory_fibre _ _
  refine isInvertibleEdge_of_map_linearFunctorsUnderlying
    (P := fun F => ∃ h : IsLinearFunctor p r s F, SSet.PreservesSmallColimits.{w} h.underlying)
    hN hM.isCoCartesianFibration f ?_
  let L := Subcomplex.lift (cocontinuousLinearFunctorsUnderlying.{w} p r s)
    range_cocontinuousLinearFunctorsUnderlying_le
  have h := hS.isInvertibleEdge_of_evalAt (f.map L).edge fun m hm =>
    isInvertibleEdge_of_edge_eq
      (f := f.map (cocontinuousLinearFunctorsUnderlying.{w} p r s ≫
        SSet.evalAt (tensoredUnderlying p s : SSet.{u}) m)) rfl (hf m hm)
  exact isInvertibleEdge_map_of_lift range_cocontinuousLinearFunctorsUnderlying_le f h

section Transform

variable {B C E : SSet.{u}} {qB : B ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1}
  {qE : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E} {hC : C ⟶ E}

open leftModuleOfFunctor in
/-- The value at an object of a transform with family `T₀` followed by `R₀`. -/
theorem transform_evalAt {X : SSet.{u}}
    {Φ : X ⟶ cocontinuousLinearFunctors.{w} p (toAlgebra qB f) (toAlgebra qC g)}
    {T₀ : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) ⊗ X ⟶
      tensoredUnderlying p (toAlgebra qE (g ≫ hC))}
    {R₀ : (tensoredUnderlying p (toAlgebra qE (g ≫ hC)) : SSet.{u}) ⟶
      tensoredUnderlying p (toAlgebra qC g)}
    (hΦ : (tensoredUnderlying p (toAlgebra qB f)).ι ▷ _ ≫
        MonoidalClosed.uncurry (Φ ≫ (cocontinuousLinearFunctors.{w} p (toAlgebra qB f)
          (toAlgebra qC g)).ι) = (T₀ ≫ R₀) ≫ (tensoredUnderlying p (toAlgebra qC g)).ι)
    (m : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) _⦋0⦌) :
    Φ ≫ cocontinuousLinearFunctorsUnderlying.{w} p (toAlgebra qB f) (toAlgebra qC g) ≫
        SSet.evalAt (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) m =
      lift (SSet.const m) (𝟙 X) ≫ T₀ ≫ R₀ := by
  refine (cancel_mono (tensoredUnderlying p (toAlgebra qC g)).ι).1 ?_
  refine (Category.assoc Φ _ _).trans ((congrArg (Φ ≫ ·) (restrictToFibre_evalAt
    (hZ := uncurry_linearFunctorsOn_comp (P := fun F => ∃ h : IsLinearFunctor p
      (toAlgebra qB f) (toAlgebra qC g) F, SSet.PreservesSmallColimits.{w} h.underlying))
    m)).trans ?_)
  refine Eq.trans ?_ ((congrArg (lift (SSet.const m) (𝟙 _) ≫ ·) hΦ).trans (by
    simp only [Category.assoc]))
  rw [MonoidalClosed.uncurry_natural_left, lift_whiskerRight_assoc, lift_whiskerLeft_assoc]
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  ext n z <;> rfl

open leftModuleOfFunctor in
/-- **The transform preserves small colimits.**  If the family of `Φ` is a colimit-preserving map
`R₀` after tensor products that preserve colimits of kernels, then `Φ` preserves small
colimits. -/
theorem preservesSmallColimits_transform_of_family (hp : IsDeltaMonoidal 1 p)
    (hqB : IsDeltaMonoidal 1 qB) (hqE : IsDeltaMonoidal 1 qE) (hf : IsMonoidalFunctor p qB f)
    (hhB : IsMonoidalFunctor qB qE hB) (hgE : IsMonoidalFunctor p qE (g ≫ hC))
    (hN : IsPresentablyLeftTensored.{w} p (toAlgebra qC g))
    (hEK : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
      HasColimitsOfShape K (deltaUnderlying 1 qE : SSet.{u}))
    {P : (deltaUnderlying 1 qE : SSet.{u}) ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
      (deltaUnderlying 1 qE : SSet.{u})}
    (hPc : ∀ K, SSet.PreservesSmallColimits.{w} (lift (SSet.const K) (𝟙 _) ≫ P))
    {Φ : (deltaUnderlying 1 qE : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p (toAlgebra qB f) (toAlgebra qC g)}
    {T₀ : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) ⊗
      (deltaUnderlying 1 qE : SSet.{u}) ⟶ tensoredUnderlying p (toAlgebra qE (g ≫ hC))}
    {R₀ : (tensoredUnderlying p (toAlgebra qE (g ≫ hC)) : SSet.{u}) ⟶
      tensoredUnderlying p (toAlgebra qC g)}
    (hR₀ : SSet.PreservesSmallColimits.{w} R₀)
    (hΦ : (tensoredUnderlying p (toAlgebra qB f)).ι ▷ _ ≫
        MonoidalClosed.uncurry (Φ ≫ (cocontinuousLinearFunctors.{w} p (toAlgebra qB f)
          (toAlgebra qC g)).ι) = (T₀ ≫ R₀) ≫ (tensoredUnderlying p (toAlgebra qC g)).ι)
    (hT₀ : AreEquivalentMaps (T₀ ≫ fibreSource hgE.1 0)
      ((fibreSource hf.1 0 ≫ fibreMap hB hhB.1 (NDelta.corolla 1)) ▷ _ ≫ P)) :
    SSet.PreservesSmallColimits.{w} Φ := by
  have := quasicategory_nDelta_one.{u}
  have hM := hf.isLeftTensored_module hp hqB
  have := hM.innerFibration
  have := hN.1.innerFibration
  have := hqE.isCoCartesianFibration.1
  have := hM.isCoCartesianFibration.1
  have := hN.1.isCoCartesianFibration.1
  have := (hgE.isLeftTensored_module hp hqE).isCoCartesianFibration.1
  have := hqB.isCoCartesianFibration.1
  let U := (tensoredUnderlying p (toAlgebra qB f) : SSet.{u})
  have : Quasicategory U := quasicategory_fibre _ _
  have : Quasicategory (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (tensoredUnderlying p (toAlgebra qE (g ≫ hC)) : SSet.{u}) :=
    quasicategory_fibre _ _
  have : Quasicategory (deltaUnderlying 1 qE : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory
      (cocontinuousLinearFunctors.{w} p (toAlgebra qB f) (toAlgebra qC g) : SSet.{u}) :=
    quasicategory_linearFunctorsOn (p := p) (r := toAlgebra qB f) (s := toAlgebra qC g) fun H =>
      ∃ h : IsLinearFunctor p (toAlgebra qB f) (toAlgebra qC g) H,
        SSet.PreservesSmallColimits.{w} h.underlying
  have hSE := (isEquivalence_iff_isCategoricalEquivalence _).2
    (isCategoricalEquivalence_fibreSource_zero hp hqE hgE)
  refine (preservesSmallColimits_iff _).2 fun K hK h x hh => ?_
  refine isColimitCocone_cocontinuousLinearFunctors_of_evalAt hM hN hK
    (ι₁_comp_comp_eq_const Φ hh.1) fun m => ?_
  let V := lift (SSet.const m) (𝟙 (deltaUnderlying 1 qE : SSet.{u})) ≫ T₀
  have hV : SSet.PreservesSmallColimits.{w} (V ≫ R₀) := by
    refine PresentableObj.preservesSmallColimits_comp
      (preservesSmallColimits_of_comp_isEquivalence hSE ?_) hR₀
    refine preservesSmallColimits_of_areNaturallyEquivalent hEK
      (hPc ((fibreSource hf.1 0 ≫ fibreMap hB hhB.1 (NDelta.corolla 1)).app _ m))
      (areNaturallyEquivalent_of_areEquivalentMaps ?_)
    refine ((AreEquivalentMaps.of_eq (Category.assoc _ _ _)).trans
      ((hT₀.precomp (lift (SSet.const m) (𝟙 _))).trans (.of_eq ?_))).symm
    exact ((lift_whiskerRight_assoc _ _ _ _).trans
      (congrArg (fun k => lift k (𝟙 _) ≫ P) (const_comp m _)))
  have hval := transform_evalAt hΦ m
  have hev := (preservesSmallColimits_iff _).1 hV K hK h x hh
  rw [← Category.assoc (lift (SSet.const m) (𝟙 _)) T₀ R₀] at hval
  rw [← hval] at hev
  simpa only [Category.assoc, NatTrans.comp_app, ConcreteCategory.comp_apply] using hev

open leftModuleOfFunctor in
/-- **Every integral transform of a linear adjunction preserves small colimits**, as soon as the
right adjoint and the tensor product of `E` do. -/
theorem IsIntegralTransform.preservesSmallColimits (hp : IsDeltaMonoidal 1 p)
    (hqB : IsDeltaMonoidal 1 qB) (hqC : IsDeltaMonoidal 1 qC) (hqE : IsDeltaMonoidal 1 qE)
    {φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor qE (g ≫ hC)}
    (hφa : φ ≫ arrow qE (g ≫ hC) = arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC)
    {hM : Quasicategory (leftModuleOfFunctor qC g)}
    {hN' : Quasicategory (leftModuleOfFunctor qE (g ≫ hC))}
    {R : leftModuleOfFunctor qE (g ≫ hC) ⟶ leftModuleOfFunctor qC g}
    {adj : Adjunction (C := ⟨_, hM⟩) (D := ⟨_, hN'⟩) (ObjectProperty.homMk φ)
      (ObjectProperty.homMk R)}
    (hadj : IsLinearAdjunction p (M := ⟨_, hM⟩) (N := ⟨_, hN'⟩) (toAlgebra qC g)
      (toAlgebra qE (g ≫ hC)) adj)
    (hR : SSet.PreservesSmallColimits.{w} hadj.2.1.underlying)
    (hN : IsPresentablyLeftTensored.{w} p (toAlgebra qC g))
    {hhB : hB ≫ qE = qB} {hhC : hC ≫ qE = qC}
    (hBc : SSet.PreservesSmallColimits.{w} (fibreMap hB hhB (NDelta.corolla 1)))
    (hEK : ∀ (K : SSet.{u}) (_ : ∀ n, Small.{w} (K.obj n)),
      HasColimitsOfShape K (deltaUnderlying 1 qE : SSet.{u}))
    {P : (deltaUnderlying 1 qE : SSet.{u}) ⊗ (deltaUnderlying 1 qE : SSet.{u}) ⟶
      (deltaUnderlying 1 qE : SSet.{u})} (hP : IsMonoidalProduct qE P)
    (hP₁ : ∀ K, SSet.PreservesSmallColimits.{w} (lift (𝟙 _) (SSet.const K) ≫ P))
    (hP₂ : ∀ K, SSet.PreservesSmallColimits.{w} (lift (SSet.const K) (𝟙 _) ≫ P))
    {Ψ : (deltaUnderlying 1 qE : SSet.{u}) ⟶
      cocontinuousLinearFunctors.{w} p (toAlgebra qB f) (toAlgebra qC g)}
    (hΨ : IsIntegralTransform.{w} p qB f g hB hC hhC Ψ) :
    SSet.PreservesSmallColimits.{w} Ψ := by
  obtain ⟨hf, hg, hhB', hhC', hfg, -⟩ := id hΨ
  obtain ⟨Φ, hΦ, -, T₀, hT₀, hval⟩ := exists_isIntegralTransform_of_linearAdjunction hp hqB hqC hqE
    hf hg hhB' hhC' hfg hφa hadj hR hBc hEK hP hP₁
  have := quasicategory_nDelta_one.{u}
  have := hqE.isCoCartesianFibration.1
  have hgE : IsMonoidalFunctor p qE (g ≫ hC) :=
    ⟨hg.comp_proj hhC', fun e he => hhC'.2 _ (hg.2 e he)⟩
  have := hN.1.innerFibration
  have hMf := hf.isLeftTensored_module hp hqB
  have := hMf.isCoCartesianFibration.1
  have : Quasicategory (deltaUnderlying 1 qE : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory
      (cocontinuousLinearFunctors.{w} p (toAlgebra qB f) (toAlgebra qC g) : SSet.{u}) :=
    quasicategory_linearFunctorsOn (p := p) (r := toAlgebra qB f) (s := toAlgebra qC g) fun H =>
      ∃ h : IsLinearFunctor p (toAlgebra qB f) (toAlgebra qC g) H,
        SSet.PreservesSmallColimits.{w} h.underlying
  refine preservesSmallColimits_of_areNaturallyEquivalent (fun K hK d => ?_)
    (preservesSmallColimits_transform_of_family hp hqB hqE hf hhB' hgE hN hEK hP₂ hR hT₀ hval)
    (hΦ.areNaturallyEquivalent hp hqB hqC hqE hΨ)
  obtain ⟨c, y, hd, hc, -⟩ := exists_isColimitCocone_cocontinuousLinearFunctors hMf hN hK d
  exact ⟨c, y, hd, hc⟩

end Transform

end InfinityCat
