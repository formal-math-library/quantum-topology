import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Bridge.Proofs.LanglandsStatement.LocalSystemsP1.NonClassical.NotClassical
import Canon.LanglandsStatement.LocalSystemsProjectiveLine.Statements
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.Loops
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.CotangentBasis
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.Proofs.GluedContractible
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.Proofs.LineCorners
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.Proofs.OverlapCorners
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.FirstOrderSelfIntersection
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.NonClassical.Proofs.ClassicalDiagonal
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.OriginRetraction
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.ChartPostnikovLocal
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.ClassifyingLoops
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.ClassifyingPostnikovLocal
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.EquivalenceClause
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.GluedConnected
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.RigidifiedOrigin
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedLoops.Proofs.ChartLoops
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.StackExistence
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.TrivialLocalSystem

/-!
# Local systems on the projective line: proof

The setting's square root and pinnings are not used: the argument works for any connected
reductive group `G` and is applied to the dual group.  The stack of local systems of `G` on the
projective line is that of pairs of local systems on the two charts glued along the overlap.  The
universal connection on the
overlap gives a map from the self-intersection of the origin of `g/G` to it.  Rigidified at one, its
source and target are Postnikov local, points over discrete algebras and connected over
`T ⊕ N[n]` for `n ≥ 2`, and the map is bijective on components over `T ⊕ N[1]`, so it is an
equivalence.  The self-intersection is not classical unless `G` is trivial.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry InfinityCat Simplicial Opposite
open InfinityCat.LeftLocalization

noncomputable section

namespace LanglandsStatement

-- The statement must find finiteness and freeness over `ℤ` by the same instances.
attribute [local instance high] Module.free_of_finite_type_torsion_free' Module.Free.linearMap
  AddMonoid.fg_of_addGroup_fg in
/-- **Local systems on the projective line are the self-intersection of the origin of `ǧ/Ǧ`.**

Route: the cited page gives no proof of this claim and cites no result for it.  Gluing local
systems on two opens is `isEquivalenceOver_chartGluing`; (10.10) on the page after it is the same
with the bundle given on all of `X`.  Every other step is a departure.  Existence is
`exists_classifyingStack_origin` and `exists_trivialLocalSystem`, and `LS` is a derived stack by
`isDerivedStack_mappingFibration_of_isEquivalence`.  The comparison
with `pt/Ǧ ×_{ǧ/Ǧ} pt/Ǧ` is `exists_equivalence_trivialLocalSystem`: the two charts are glued on
their overlap along the universal connection of the coordinate.  It is an equivalence by
`isEquivalenceOver_rigidified_origin`: after rigidifying at the point `1`, on ordinary algebras by
`isWeakEquivalence_toUnit_algebraFibre_glued` and on split square-zero extensions by
`subsingleton_π₀_glued_of_isPostnikovLocal` and `bijective_mapπ₀_rigidified_one`, with
`squareCorners_line` and `squareCorners_overlap`.  That `LS` is not classical for non-trivial `Ǧ`
is `LocalSystemsP1.NonClassicalClause.not_isClassicalAmong`. -/
theorem localSystems_projectiveLine_proved (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
    (θ : (projectiveLine k).left.Modules) (_hθ : Scheme.Modules.IsLocallyFreeOfRank 1 θ)
    (_hθω : Nonempty
      (Scheme.Modules.tensorObj θ θ ≅ Scheme.canonicalBundle (projectiveLine k).hom))
    (H : Type u) [CommRing H] [HopfAlgebra k H] (_hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)]
    {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    (P : HopfAlgebra.Pinning k H X)
    (Hd : Type u) [CommRing Hd] [HopfAlgebra k Hd] (hGd : HopfAlgebra.IsReductive k Hd)
    [ConnectedSpace (PrimeSpectrum Hd)] (Pd : HopfAlgebra.Pinning k Hd (Module.Dual ℤ X))
    (_hPd : P.IsDual Pd) :
    (∃ (BG Q : Prestack k)
        (η : (ClassicalPrestack.classifying (affineGroupFunctor k Hd)).animatedPoints ⟶ BG.obj)
        (η' : (adjointQuotient k Hd).animatedPoints ⟶ Q.obj) (z : BG.obj ⟶ Q.obj),
      IsClassifyingStack k Hd η ∧ SSet.IsUniversalMapTo IsDerivedStack η' ∧
      AreNaturallyEquivalentOver Q.obj.hom (η ≫ z).left
        (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k Hd) ≫ η').left) ∧
    ∀ (BG Q : Prestack k)
      (η : (ClassicalPrestack.classifying (affineGroupFunctor k Hd)).animatedPoints ⟶ BG.obj)
      (η' : (adjointQuotient k Hd).animatedPoints ⟶ Q.obj) (z : BG.obj ⟶ Q.obj),
      IsClassifyingStack k Hd η → SSet.IsUniversalMapTo IsDerivedStack η' →
      AreNaturallyEquivalentOver Q.obj.hom (η ≫ z).left
        (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k Hd) ≫ η').left →
      let C := projectiveLine k
      let LS := (localSystems C BG).obj
      let D := (schemeDeRham C).obj.hom
      IsDerivedStack LS ∧
      (∃ τ : BG.obj ⟶ LS,
        AreNaturallyEquivalentOver BG.obj.hom
          (pullback.map BG.obj.hom D LS.hom D τ.left (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
            (universalLocalSystem C BG).left)
          (pullback.fst BG.obj.hom D)) ∧
      (∃ e : LS ⟶ pathFibreProduct z z,
        IsEquivalenceOver LS.hom (pathFibreProduct z z).hom e.left ∧
        ∀ τ : BG.obj ⟶ LS,
          AreNaturallyEquivalentOver BG.obj.hom
              (pullback.map BG.obj.hom D LS.hom D τ.left (𝟙 _) (𝟙 _) (by simp) (by simp) ≫
                (universalLocalSystem C BG).left)
              (pullback.fst BG.obj.hom D) →
            AreNaturallyEquivalentOver (pathFibreProduct z z).hom (τ ≫ e).left
              (pathFibreProduct.lift (𝟙 BG.obj) (𝟙 BG.obj) rfl).left) ∧
      (¬ Function.Bijective (algebraMap k Hd) → ¬ IsClassicalAmong IsDerivedStack LS) := by
  have hT := isEquivalence_toAnimated k
  refine ⟨exists_classifyingStack_origin k Hd, fun BG Q η η' z hη hη' hz => ?_⟩
  have hBG : SSet.leftFibrations BG.obj.hom := BG.property
  have hQ : SSet.leftFibrations Q.obj.hom := Q.property
  have := animatedAlgebras.quasicategory k
  have := hGd.1
  have : SSet.Quasicategory BG.obj.left := by
    have := hBG.innerFibration
    exact SSet.quasicategory_of_innerFibration BG.obj.hom
  have hloop : ∀ R : TrivialTorsors k Hd, IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex Hd η)) (arrowTarget BG.obj.left) ≫
        arrowSource BG.obj.left)
      ((torsorArrows η).app _ (universalPair R)) :=
    ProjectiveLine.isInitialOver_torsorArrows_of_isClassifyingStack hT hGd
      exists_generalLinear_loops
      hη
  have hlZ : IsPostnikovLocal BG.obj :=
    isPostnikovLocal_of_isClassifyingStack hT hη (hloop (Translation.torsor (CommAlgCat.of k k)))
  obtain ⟨d, ⟨β⟩⟩ : ∃ d, Nonempty (Module.Basis (Fin d) k
      (ProjectiveLine.counitKernel k Hd).Cotangent) :=
    ProjectiveLine.exists_basis_cotangent inferInstance
  have hk := isStronglyInitial_ofAlgebraFunctor_ground k
  obtain ⟨σ⟩ := exists_section_slice_torsorVertex η hk
  have hU : ∀ (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ ProjectiveLine.chartLine k)
      (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (m : ℕ), 2 ≤ m →
      Subsingleton (SSet.π₀ (HigherCat.hoPullback
        (mappingFibration.sectionFibrePoint (mappingFibration.constantsRigidSection
          (Over.homMk (sliceEnd (torsorVertex Hd η)) rfl :
            Over.mk (sliceEnd (torsorVertex Hd η) ≫ BG.obj.hom) ⟶ BG.obj) σ (pointSection p))
          (resolvedPoint (squareZeroShift k T N m)))
        (mappingFibration.sectionFibrePoint (mappingFibration.constantsRigidSection
          (Over.homMk (sliceEnd (torsorVertex Hd η)) rfl :
            Over.mk (sliceEnd (torsorVertex Hd η) ≫ BG.obj.hom) ⟶ BG.obj) σ (pointSection p))
          (resolvedPoint (squareZeroShift k T N m))))) := fun p T _ _ N _ _ _ _ _ _ m hm =>
    ProjectiveLine.subsingleton_π₀_loops_rigidified_chartLine hT η (hloop _) σ T N p hm
  have hU₀₁ : ∀ (p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶
        pullback (ProjectiveLine.chartIncl k 0) (ProjectiveLine.chartIncl k 1))
      (T : Type u) [CommRing T] [Algebra k T] (N : Type u) [AddCommGroup N] [Module k N]
      [Module T N] [Module Tᵐᵒᵖ N] [IsCentralScalar T N] [IsScalarTower k T N] (m : ℕ), 2 ≤ m →
      Subsingleton (SSet.π₀ (HigherCat.hoPullback
        (mappingFibration.sectionFibrePoint (mappingFibration.constantsRigidSection
          (Over.homMk (sliceEnd (torsorVertex Hd η)) rfl :
            Over.mk (sliceEnd (torsorVertex Hd η) ≫ BG.obj.hom) ⟶ BG.obj) σ (pointSection p))
          (resolvedPoint (squareZeroShift k T N m)))
        (mappingFibration.sectionFibrePoint (mappingFibration.constantsRigidSection
          (Over.homMk (sliceEnd (torsorVertex Hd η)) rfl :
            Over.mk (sliceEnd (torsorVertex Hd η) ≫ BG.obj.hom) ⟶ BG.obj) σ (pointSection p))
          (resolvedPoint (squareZeroShift k T N m))))) := fun p T _ _ N _ _ _ _ _ _ m hm =>
    ProjectiveLine.subsingleton_π₀_loops_rigidified_overlap hT η (hloop _) σ T N p hm
  have he := ProjectiveLine.exists_equivalence_trivialLocalSystem hT hη hη' hz
    fun Ψ hΨ ε c τ φ hc' hτ hφ₀ hφ₁ hdata m hm₁ hm₂ hm₃ =>
      ProjectiveLine.isEquivalenceOver_rigidified_origin hT hη hη' hz hloop β
        hlZ
        (ProjectiveLine.isPostnikovLocal_chartSystems hT hBG hlZ).1
        (ProjectiveLine.isPostnikovLocal_chartSystems hT hBG hlZ).2
        m
        (ProjectiveLine.isWeakEquivalence_toUnit_algebraFibre_glued hT hη hloop)
        (fun T _ _ N _ _ _ _ _ _ n hn =>
          ProjectiveLine.subsingleton_π₀_glued_of_isPostnikovLocal η hT hlZ σ
            (ProjectiveLine.isWeakEquivalence_toUnit_algebraFibre_glued hT hη hloop) hU T N n hn
            fun q => hU₀₁ q T N n hn)
        fun T _ _ N _ _ _ _ _ _ => by
          obtain ⟨F, L, h₀, h₁, hF, hL₀, hL₁, hι₀, hι₁⟩ := hdata
          exact ProjectiveLine.bijective_mapπ₀_rigidified_one hQ z η hk c hτ φ hφ₀ hφ₁
            h₀ h₁ hF hL₀ hL₁ hι₀ hι₁ m hm₁ hm₂ hm₃
            (ProjectiveLine.injective_mapπ₀_overFibreMap_origin hη hη' hz)
            T N
            (ProjectiveLine.squareCorners_overlap hT hη hη' hz hloop hlZ hc' T N)
            (fun i => ProjectiveLine.squareCorners_line hT hη hloop hlZ hτ i T N)
            (ProjectiveLine.subsingleton_range_mapπ₀_ends_of_isPostnikovLocal η hT hlZ σ
              (ProjectiveLine.isWeakEquivalence_toUnit_algebraFibre_glued hT hη hloop) hU T N 1
              le_rfl)
  refine ⟨isDerivedStack_mappingFibration_of_isEquivalence hT (schemeDeRham _).property hη.2.1,
    exists_trivialLocalSystem (projectiveLine k) BG, he, fun hnt => ?_⟩
  obtain ⟨e, he₁, -⟩ := he
  refine LocalSystemsP1.NonClassicalClause.not_isClassicalAmong hGd hnt hT
    (Prestack.isDerivedStack_spec hT _) hη hη' hz e he₁ ?_
  exact LocalSystemsP1.NonClassicalClause.areNaturallyEquivalentOver_classicalPoints hT hη hη' hz
    hloop

end LanglandsStatement
