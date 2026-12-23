import Canon.Bridge.Proofs.InfinityCat.LinearTransform.GeneratedEquivalence
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.LinearOutOfUnit
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.TransformColimits
import Canon.Bridge.Proofs.InfinityCat.LinearTransform.TransformFreeObjects
import Canon.Lemmas.InfinityCat.LinearAdjoint.Underlying

/-!
# Integral transforms are equivalences

Let linear adjunctions `Fᵢ ⊣ Gᵢ` between `A` over itself and `B` have underlying functors that
preserve small colimits and values `Fᵢ u₀` at the unit that generate `B` and are sent by `hB` to
dualisable objects.  The values of a transform at the `Fᵢ u₀` then have free objects, and a
conservative transform that preserves small colimits is an equivalence onto the colimit-preserving
linear functors from `B` to `C` as soon as its transposes at the free objects are invertible
(Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, proof of Theorem 4.14).

## Main results

* `InfinityCat.IsLinearFunctor.exists_universalEdge_transform`: free objects and their edges.
* `InfinityCat.isEquivalence_transform_of_generators`: the equivalence.
-/

universe w u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

open leftModuleOfFunctor

/-- An equivalence lifts an edge out of a value universal for a composite with it. -/
theorem exists_edge_isUniversalArrow_map {X Y Z : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    [Quasicategory Z] {G : X ⟶ Y} {Q : Y ⟶ Z} (hQ : IsEquivalence Q) {x : Y _⦋0⦌} {a : X _⦋0⦌}
    (e : Edge (Q.app _ x) ((G ≫ Q).app _ a)) (he : IsUniversalArrow (d := a) (G ≫ Q) e) :
    ∃ ν : Edge x (G.app _ a), IsUniversalArrow (d := a) (G ≫ Q) (ν.map Q) := by
  obtain ⟨ν, hν⟩ :=
    exists_edge_homMk_map_eq Q (isFullyFaithful_iff.1 hQ.isFullyFaithful_mapSpace x (G.app _ a)) e
  have : IsIso (HomotopyCategory.homMk (Edge.id a).toTruncated) :=
    (HomotopyCategory.homMk_id _).symm ▸ inferInstanceAs (IsIso (𝟙 _))
  refine ⟨ν, he.of_homMk_eq (Edge.id a) ?_⟩
  rw [Edge.map_id]
  exact ((congrArg (_ ≫ ·) (HomotopyCategory.homMk_id _)).trans (Category.comp_id _)).trans
    hν.symm

variable {A B C : SSet.{u}} {E : SymmetricMonoidalInfinityCategory.{u}}
  {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1} {qC : C ⟶ NDelta.{u} 1}
  {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ associativeMonoidalTotal E.proj}
  {hC : C ⟶ associativeMonoidalTotal E.proj}
  {T : (InfinityCat.underlying E.proj : SSet.{u}) ⊗ (InfinityCat.underlying E.proj : SSet.{u}) ⟶
    InfinityCat.underlying E.proj}
  [hA₁ : Quasicategory (leftModuleOfFunctor p (𝟙 A))]
  [hB₁ : Quasicategory (leftModuleOfFunctor qB f)]
  [Quasicategory (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u})]
  {φ : leftModuleOfFunctor qC g ⟶ leftModuleOfFunctor (associativeMonoidal E.proj) (g ≫ hC)}
  {hC₁ : Quasicategory (leftModuleOfFunctor qC g)}
  {hE₁ : Quasicategory (leftModuleOfFunctor (associativeMonoidal E.proj) (g ≫ hC))}
  {R : leftModuleOfFunctor (associativeMonoidal E.proj) (g ≫ hC) ⟶ leftModuleOfFunctor qC g}
  {adjR : Adjunction (C := ⟨_, hC₁⟩) (D := ⟨_, hE₁⟩) (ObjectProperty.homMk φ)
    (ObjectProperty.homMk R)}
  {U : (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) ⟶ (deltaUnderlying 1 p : SSet.{u})}
  {y : (fibre p (NDelta.pt fun _ => ⦋0⦌) : SSet.{u}) _⦋0⦌}
  {u₀ : (tensoredUnderlying p (toAlgebra p (𝟙 A)) : SSet.{u}) _⦋0⦌}
  {Φ : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) ⟶
    cocontinuousLinearFunctors.{w} p (toAlgebra qB f) (toAlgebra qC g)}
  {T₀ : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) ⊗
    (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) ⟶
      tensoredUnderlying p (toAlgebra (associativeMonoidal E.proj) (g ≫ hC))}
  (hp : IsDeltaMonoidal 1 p) (hqC : IsDeltaMonoidal 1 qC) (hqE : IsDeltaMonoidal 1
    (associativeMonoidal E.proj)) (hf : IsMonoidalFunctor p qB f)
  (hg : IsMonoidalFunctor p qC g) (hhB : hB ≫ associativeMonoidal E.proj = qB)
  (hgE : IsMonoidalFunctor p (associativeMonoidal E.proj) (g ≫ hC))
  (hadjR : IsLinearAdjunction p (M := ⟨_, hC₁⟩) (N := ⟨_, hE₁⟩) (toAlgebra qC g)
    (toAlgebra (associativeMonoidal E.proj) (g ≫ hC)) adjR)
  (hU : IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.σ 0)) U)
  (hu : (source p (𝟙 A)).app _ u₀.1 = (U.app _ y).1)
  (hT : E.IsTensorProduct T)
  (hΦ : (tensoredUnderlying p (toAlgebra qB f)).ι ▷ _ ≫
      MonoidalClosed.uncurry (Φ ≫ (cocontinuousLinearFunctors.{w} p (toAlgebra qB f)
        (toAlgebra qC g)).ι) =
    (T₀ ≫ hadjR.2.1.underlying) ≫ (tensoredUnderlying p (toAlgebra qC g)).ι)
  (hval : haveI := isIso_associativeUnderlying E.proj
    AreEquivalentMaps (T₀ ≫ fibreSource hgE.1 0)
    ((fibreSource hf.1 0 ≫ fibreMap hB hhB (NDelta.corolla 1)) ▷ _ ≫
      (associativeUnderlying E.proj ⊗ₘ associativeUnderlying E.proj) ≫ T ≫
        (inv (associativeUnderlying E.proj) : (InfinityCat.underlying E.proj : SSet.{u}) ⟶
          deltaUnderlying 1 (associativeMonoidal E.proj))))

include hp hqC hqE hg hgE hadjR hU hu hT hΦ hval

omit hA₁ hB₁ in
/-- **Free objects of a transform.**  For a linear functor `x` out of `A` over itself and a
linear `F` with `hB (F u₀)` dualisable, some kernel `a` has an edge `ν : x ⟶ F ≫ Φ a` whose value
at the unit is universal. -/
theorem IsLinearFunctor.exists_universalEdge_transform
    {F : leftModuleOfFunctor p (𝟙 A) ⟶ leftModuleOfFunctor qB f}
    (hF : IsLinearFunctor p (toAlgebra p (𝟙 A)) (toAlgebra qB f) F)
    (hdual : IsDualisable E.proj ((associativeUnderlying E.proj).app _
      ((fibreSource hf.1 0 ≫ fibreMap hB hhB (NDelta.corolla 1)).app _
        (hF.underlying.app _ u₀))))
    (x : (linearFunctorsOn p (toAlgebra p (𝟙 A)) (toAlgebra qC g) (fun _ => True) :
      SSet.{u}) _⦋0⦌) :
    ∃ (a : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌)
      (ν : Edge x ((linearRestriction (P := fun _ => True)
        (Q := fun H => ∃ h : IsLinearFunctor p (toAlgebra qB f) (toAlgebra qC g) H,
          SSet.PreservesSmallColimits.{w} h.underlying) hF
        fun _ _ _ => trivial).app _ (Φ.app _ a))),
      IsUniversalArrow (d := a) ((Φ ≫ linearRestriction (s := toAlgebra qC g)
          (P := fun _ => True)
          (Q := fun H => ∃ h : IsLinearFunctor p (toAlgebra qB f) (toAlgebra qC g) H,
            SSet.PreservesSmallColimits.{w} h.underlying) hF fun _ _ _ => trivial) ≫
          linearFunctorsUnderlying p (toAlgebra p (𝟙 A)) (toAlgebra qC g) (fun _ => True) ≫
          SSet.evalAt (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) u₀)
        (ν.map (linearFunctorsUnderlying p (toAlgebra p (𝟙 A)) (toAlgebra qC g)
            (fun _ => True) ≫
          SSet.evalAt (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) u₀)) := by
  have := quasicategory_nDelta_one.{u}
  have := isIso_associativeUnderlying E.proj
  have hN := hg.isLeftTensored_module hp hqC
  have := hN.isIsofibration.2.2.1
  have := hN.isCoCartesianFibration.1
  have := (hgE.isLeftTensored_module hp hqE).isCoCartesianFibration.1
  have hN₀ : Quasicategory (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) :=
    quasicategory_fibre _ _
  have hE₀ : Quasicategory
      (tensoredUnderlying p (toAlgebra (associativeMonoidal E.proj) (g ≫ hC)) : SSet.{u}) :=
    quasicategory_fibre _ _
  obtain ⟨adj₀⟩ := hadjR.nonempty_underlyingAdjunction
  obtain ⟨a, e, he⟩ := exists_isUniversalArrow_familyValue hT
    (V := ⟨_, hE₀⟩) (W := ⟨_, hN₀⟩) (S := fibreSource hgE.1 0)
    ((isEquivalence_iff_isCategoricalEquivalence _).2
      (isCategoricalEquivalence_fibreSource_zero hp hqE hgE))
    hval (hF.underlying.app _ u₀) hdual adj₀
    ((linearFunctorsUnderlying p (toAlgebra p (𝟙 A)) (toAlgebra qC g) (fun _ => True) ≫
      SSet.evalAt (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) u₀).app _ x)
  have hq : (Φ ≫ linearRestriction (s := toAlgebra qC g) (P := fun _ => True)
      (Q := fun H => ∃ h : IsLinearFunctor p (toAlgebra qB f) (toAlgebra qC g) H,
        SSet.PreservesSmallColimits.{w} h.underlying) hF fun _ _ _ => trivial) ≫
      linearFunctorsUnderlying p (toAlgebra p (𝟙 A)) (toAlgebra qC g) (fun _ => True) ≫
        SSet.evalAt (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) u₀ =
      lift (SSet.const (hF.underlying.app _ u₀)) (𝟙 _) ≫ T₀ ≫ hadjR.2.1.underlying := by
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (Φ ≫ ·) (linearRestriction_evalAt hF (fun _ _ _ => trivial) u₀)).trans ?_
    exact transform_evalAt hΦ _
  obtain ⟨ν, hν⟩ := exists_edge_isUniversalArrow_map (G := Φ ≫ linearRestriction
      (s := toAlgebra qC g) (P := fun _ => True)
      (Q := fun H => ∃ h : IsLinearFunctor p (toAlgebra qB f) (toAlgebra qC g) H,
        SSet.PreservesSmallColimits.{w} h.underlying) hF fun _ _ _ => trivial)
    (hg.isEquivalence_evalAt_unit hp hqC hU hu)
    (e.ofEq rfl (congrArg (fun k => k.app _ a) hq.symm)) (he.of_eq hq rfl rfl)
  exact ⟨a, ν, hν⟩

/-- **A transform is an equivalence** when it preserves small colimits and is conservative, the
values `Fᵢ u₀` generate, and the transposes at the free objects are invertible. -/
theorem isEquivalence_transform_of_generators
    (hX : IsCocomplete.{w} (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}))
    (hΦcol : SSet.PreservesSmallColimits.{w} Φ) (hΦc : IsConservative Φ)
    (hqB : IsDeltaMonoidal 1 qB)
    (hN : IsPresentablyLeftTensored.{w} p (toAlgebra qC g))
    (hlin : ∀ {H : leftModuleOfFunctor p (𝟙 A) ⟶ leftModuleOfFunctor qC g}
      (hH : IsLinearFunctor p (toAlgebra p (𝟙 A)) (toAlgebra qC g) H),
      SSet.PreservesSmallColimits.{w} hH.underlying)
    {κ : Type w} [Small.{u} κ]
    {F : κ → ((⟨_, hA₁⟩ : SSet.QCat.{u}) ⟶ ⟨_, hB₁⟩)}
    {G : κ → ((⟨_, hB₁⟩ : SSet.QCat.{u}) ⟶ ⟨_, hA₁⟩)}
    {adj : ∀ i, Adjunction (F i) (G i)}
    (hadj : ∀ i, IsLinearAdjunction p (toAlgebra p (𝟙 A)) (toAlgebra qB f) (adj i))
    (hGc : ∀ i, SSet.PreservesSmallColimits.{w} (hadj i).2.1.underlying)
    (hdual : ∀ i, IsDualisable E.proj ((associativeUnderlying E.proj).app _
      ((fibreSource hf.1 0 ≫ fibreMap hB hhB (NDelta.corolla 1)).app _
        ((hadj i).1.underlying.app _ u₀))))
    (hgen : GeneratesUnderColimits (fun K : SSet.{u} => ∀ n, Small.{w} (K.obj n))
      (Set.range fun i => (hadj i).1.underlying.app _ u₀))
    (htr : ∀ i (x : (linearFunctorsOn p (toAlgebra p (𝟙 A)) (toAlgebra qC g)
        (fun _ => True) : SSet.{u}) _⦋0⦌)
      (a : (deltaUnderlying 1 (associativeMonoidal E.proj) : SSet.{u}) _⦋0⦌)
      (ν : Edge x ((linearRestriction (P := fun _ => True)
        (Q := fun H => ∃ h : IsLinearFunctor p (toAlgebra qB f) (toAlgebra qC g) H,
          SSet.PreservesSmallColimits.{w} h.underlying) (hadj i).1
        fun _ _ _ => trivial).app _ (Φ.app _ a))),
      IsUniversalArrow (d := a) ((Φ ≫ linearRestriction (s := toAlgebra qC g)
          (P := fun _ => True)
          (Q := fun H => ∃ h : IsLinearFunctor p (toAlgebra qB f) (toAlgebra qC g) H,
            SSet.PreservesSmallColimits.{w} h.underlying) (hadj i).1 fun _ _ _ => trivial) ≫
          linearFunctorsUnderlying p (toAlgebra p (𝟙 A)) (toAlgebra qC g) (fun _ => True) ≫
          SSet.evalAt (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) u₀)
        (ν.map (linearFunctorsUnderlying p (toAlgebra p (𝟙 A)) (toAlgebra qC g)
            (fun _ => True) ≫
          SSet.evalAt (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) u₀)) →
      ∀ b : (tensoredUnderlying p (toAlgebra qB f) : SSet.{u}) _⦋0⦌,
      ∀ w : Edge
        ((linearFunctorsUnderlying p (toAlgebra p (𝟙 A)) (toAlgebra qC g) (fun _ => True) ≫
          SSet.evalAt (tensoredUnderlying p (toAlgebra qC g) : SSet.{u})
            ((hadj i).2.1.underlying.app _ b)).app _
          ((linearRestriction (P := fun _ => True)
            (Q := fun H => ∃ h : IsLinearFunctor p (toAlgebra qB f) (toAlgebra qC g) H,
              SSet.PreservesSmallColimits.{w} h.underlying) (hadj i).1
            fun _ _ _ => trivial).app _ (Φ.app _ a)))
        ((cocontinuousLinearFunctorsUnderlying.{w} p (toAlgebra qB f) (toAlgebra qC g) ≫
          SSet.evalAt (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) b).app _ (Φ.app _ a)),
      w.edge.1 = ((homVertexEquiv (leftModuleOfFunctor qB f)
          (leftModuleOfFunctor qC g)).symm (Φ.app _ a).1).app _
          (SSet.yonedaEquiv (lift (SSet.const b.1) (𝟙 Δ[1]) ≫ (adj i).counit)) →
        haveI := hN.1.isCoCartesianFibration.1
        haveI := quasicategory_nDelta_one.{u}
        haveI : Quasicategory (tensoredUnderlying p (toAlgebra qC g) : SSet.{u}) :=
          quasicategory_fibre _ _
        IsIso (HomotopyCategory.homMk (ν.map
          (linearFunctorsUnderlying p (toAlgebra p (𝟙 A)) (toAlgebra qC g) (fun _ => True) ≫
            SSet.evalAt (tensoredUnderlying p (toAlgebra qC g) : SSet.{u})
              ((hadj i).2.1.underlying.app _ b))).toTruncated ≫
          HomotopyCategory.homMk w.toTruncated)) :
    IsEquivalence Φ := by
  have := hN.1.innerFibration
  have hM := hf.isLeftTensored_module hp hqB
  refine isEquivalence_linearFunctors_of_free hadj (hg.isEquivalence_evalAt_unit hp hqC hU hu)
    (fun i H hH => exists_preservesSmallColimits_comp (hadj i).2.1 (hGc i) ⟨hH, hlin hH⟩)
    hM hN Φ hX hΦcol hΦc id
    (fun {_ _} f' hf' => isInvertibleEdge_cocontinuousLinearFunctors_of_generators hM hN.1 hgen
      f' fun m ⟨i, hi⟩ => hi ▸ hf' i) fun i x => ?_
  obtain ⟨a, ν, hν⟩ := IsLinearFunctor.exists_universalEdge_transform hp hqC hqE hf hg hhB hgE
    hadjR hU hu hT hΦ hval (hadj i).1 (hdual i) x
  exact ⟨a, ν, hν, htr i x a ν hν⟩

end InfinityCat
