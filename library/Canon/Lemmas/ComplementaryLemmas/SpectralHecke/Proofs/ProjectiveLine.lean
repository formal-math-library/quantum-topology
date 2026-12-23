import Canon.Bridge.Proofs.LanglandsStatement.LocalSystemsP1.NonClassical.NotClassical
import Canon.Lemmas.ComplementaryLemmas.SpectralHecke.Modification
import Canon.Lemmas.DerivedGeometry.ClassicalStacks
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.GeneralLinear.Loops
import Canon.Lemmas.InfinityCat.UniversalMapExtension
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.CotangentBasis
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.Proofs.GluedContractible
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.DiscreteSections.Proofs.OverlapCorners
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.FirstOrderSelfIntersection
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.NonClassical.Proofs.ClassicalDiagonal
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.ClassifyingLoops
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.EquivalenceClause
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.GluedConnected
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.Proofs.RigidifiedOrigin
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.RigidifiedLoops.Proofs.ChartLoops
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.StackExistence

/-!
# The spectral Hecke stack at a point of the projective line

For a nontrivial connected reductive group over an algebraically closed field of characteristic
zero, the spectral Hecke stack at the origin of the projective line is more than `LocSys`: its first
projection is no equivalence.

## Main results

* `ComplementaryLemmas.SpectralHecke.exists_gluedEquivalence`: the local systems on the projective line by
  charts.
* `ComplementaryLemmas.SpectralHecke.not_isEquivalenceOver_spectralHeckeLeft`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open DerivedGeometry LanglandsStatement InfinityCat SSet CatTransfer
open InfinityCat.LeftLocalization LanglandsStatement.ProjectiveLine

noncomputable section

namespace ComplementaryLemmas.SpectralHecke

section

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {Z : Prestack k}

/-- If the first projection is an equivalence, local systems with homotopic restrictions to `X - x`
are homotopic. -/
theorem areNaturallyEquivalentOver_of_isEquivalenceOver
    (h : IsEquivalenceOver (spectralHeckeStackAt x Z).proj (localSystems X Z).proj
      (Prestack.Hom.points (spectralHeckeLeft x Z)))
    {T : Prestack k} {F₁ F₂ : T ⟶ localSystems X Z}
    (hF : AreNaturallyEquivalentOver
      (localSystems (complement x) Z).obj.hom
      (F₁.hom ≫ restriction x Z).left (F₂.hom ≫ restriction x Z).left) :
    AreNaturallyEquivalentOver (localSystems X Z).proj F₁.hom.left F₂.hom.left := by
  have := animatedAlgebras.quasicategory k
  have cL := leftFibrations.isCoCartesianFibration (localSystems X Z).property
  have cH := leftFibrations.isCoCartesianFibration (spectralHeckeStackAt x Z).property
  have := (localSystems X Z).property.innerFibration
  have := (spectralHeckeStackAt x Z).property.innerFibration
  obtain ⟨φ, rfl, rfl⟩ := exists_modification hF
  obtain ⟨δ, hδ₁, hδ₂⟩ := exists_identity (x := x) (Z := Z)
  obtain ⟨-, ψ, hψ, h₁, -⟩ := h
  have e₁ : δ.hom.left ≫ (spectralHeckeLeft x Z).hom.left = 𝟙 _ :=
    congrArg (fun m => m.hom.left) hδ₁
  have e₂ : δ.hom.left ≫ (spectralHeckeRight x Z).hom.left = 𝟙 _ :=
    congrArg (fun m => m.hom.left) hδ₂
  -- the identity modification is the inverse of the first projection
  have h₂ : AreNaturallyEquivalentOver (spectralHeckeStackAt x Z).proj δ.hom.left ψ := by
    have := areNaturallyEquivalentOver_comp_left δ.hom.left h₁
    rwa [Category.comp_id, ← Category.assoc, e₁, Category.id_comp] at this
  have h₃ : AreNaturallyEquivalentOver (spectralHeckeStackAt x Z).proj (𝟙 _)
      ((spectralHeckeLeft x Z).hom.left ≫ δ.hom.left) :=
    areNaturallyEquivalentOver_trans cH h₁ (areNaturallyEquivalentOver_symm cH
      (areNaturallyEquivalentOver_comp_left (spectralHeckeLeft x Z).hom.left h₂))
  have h₄ := areNaturallyEquivalentOver_comp_left φ.hom.left
    (areNaturallyEquivalentOver_comp_right (r := (localSystems X Z).proj)
      (spectralHeckeRight x Z).hom.left (Over.w (spectralHeckeRight x Z).hom) h₃)
  rw [Category.assoc, e₂, Category.comp_id, Category.id_comp] at h₄
  exact areNaturallyEquivalentOver_symm cL h₄

end

/-- **Local systems on the projective line by charts.** Over an algebraically closed field of
characteristic zero they are the self-intersection of the origin of `g/G`, by an equivalence that
is, on the second chart, the constant local system at the second point of `pt/G`. -/
theorem exists_gluedEquivalence {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u}
    [CommRing H] [HopfAlgebra k H] (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)] {BG Q : Prestack k}
    {η : (ClassicalPrestack.classifying (affineGroupFunctor k H)).animatedPoints ⟶ BG.obj}
    {η' : (adjointQuotient k H).animatedPoints ⟶ Q.obj} {z : BG.obj ⟶ Q.obj}
    (hη : IsClassifyingStack k H η) (hη' : SSet.IsUniversalMapTo IsDerivedStack η')
    (hz : AreNaturallyEquivalentOver Q.obj.hom (η ≫ z).left
      (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H) ≫ η').left) :
    ∃ (τ : BG.obj ⟶ (localSystems (projectiveLine k) BG).obj)
      (g : pathFibreProduct z z ⟶ (localSystems (projectiveLine k) BG).obj),
      (mappingFibration.uncurry τ).left =
        pullback.fst BG.obj.hom (schemeDeRham (projectiveLine k)).obj.hom ∧
      AreNaturallyEquivalentOver (localSystems (chartLine k) BG).obj.hom
        (g ≫ mappingFibration.precomp (chartDeRhamMap (chartIncl k 1)) BG.obj).left
        (pathFibreProduct.snd z z ≫ τ ≫
          mappingFibration.precomp (chartDeRhamMap (chartIncl k 1)) BG.obj).left ∧
      IsEquivalenceOver (pathFibreProduct z z).hom (localSystems (projectiveLine k) BG).obj.hom
        g.left := by
  have hT := isEquivalence_toAnimated k
  have hBG : SSet.leftFibrations BG.obj.hom := BG.property
  have hQ : SSet.leftFibrations Q.obj.hom := Q.property
  have := animatedAlgebras.quasicategory k
  have := hG.1
  have : SSet.Quasicategory BG.obj.left := by
    have := hBG.innerFibration
    exact SSet.quasicategory_of_innerFibration BG.obj.hom
  have hloop : ∀ R : TrivialTorsors k H, IsInitialOver
      (pullback.snd (sliceEnd (torsorVertex H η)) (arrowTarget BG.obj.left) ≫
        arrowSource BG.obj.left)
      ((torsorArrows η).app _ (universalPair R)) :=
    ProjectiveLine.isInitialOver_torsorArrows_of_isClassifyingStack hT hG
      exists_generalLinear_loops hη
  have hlZ : IsPostnikovLocal BG.obj :=
    isPostnikovLocal_of_isClassifyingStack hT hη (hloop (Translation.torsor (CommAlgCat.of k k)))
  obtain ⟨d, ⟨β⟩⟩ : ∃ d, Nonempty (Module.Basis (Fin d) k
      (ProjectiveLine.counitKernel k H).Cotangent) :=
    ProjectiveLine.exists_basis_cotangent inferInstance
  have hk := isStronglyInitial_ofAlgebraFunctor_ground k
  obtain ⟨σ⟩ := exists_section_slice_torsorVertex η hk
  obtain ⟨Ψ, hΨ, ε, c, hc, hc'⟩ := exists_overlapFamily k η η' z hη hη' hz
  obtain ⟨τ, φ, g, hτ, hφ₀, hφ₁, -, hg₁, hg, -, -, hdata⟩ :=
    exists_gluedMap (IsPullback.of_hasPullback (chartIncl k 0) (chartIncl k 1))
      (range_chartIncl_union k) BG (restricts_unitArrows_of_isDerivedStack hT hη.2.1) hQ z c hc
  refine ⟨τ, g, hτ, hg₁, hg ?_⟩
  refine isEquivalenceOver_of_rigidified_one hQ z η hτ φ hφ₀
    (fun w => exists_cone_of_descentCone hη.2.1 hη'.2.1
      (fun N hN => isDerivedStack_mappingFibration_of_isEquivalence hT hN hη.2.1)
      _ _ z η (fun w => exists_descentCone_torsor hT H hη w) w) fun m hm₁ hm₂ hm₃ => ?_
  obtain ⟨F, L, h₀, h₁, hF, hL₀, hL₁, hι₀, hι₁⟩ := hdata
  have hcon := ProjectiveLine.isWeakEquivalence_toUnit_algebraFibre_glued hT hη hloop
  refine ProjectiveLine.isEquivalenceOver_rigidified_origin hT hη hη' hz hloop β hlZ
    (ProjectiveLine.isPostnikovLocal_chartSystems hT hBG hlZ).1
    (ProjectiveLine.isPostnikovLocal_chartSystems hT hBG hlZ).2 m hcon
    (fun T _ _ N _ _ _ _ _ _ n hn =>
      ProjectiveLine.subsingleton_π₀_glued_of_isPostnikovLocal η hT hlZ σ hcon
        (fun p T _ _ N _ _ _ _ _ _ m hm =>
          ProjectiveLine.subsingleton_π₀_loops_rigidified_chartLine hT η (hloop _) σ T N p hm)
        T N n hn fun q =>
          ProjectiveLine.subsingleton_π₀_loops_rigidified_overlap hT η (hloop _) σ T N q hn)
    fun T _ _ N _ _ _ _ _ _ => ?_
  exact ProjectiveLine.bijective_mapπ₀_rigidified_one hQ z η hk c hτ φ hφ₀ hφ₁
    h₀ h₁ hF hL₀ hL₁ hι₀ hι₁ m hm₁ hm₂ hm₃
    (ProjectiveLine.injective_mapπ₀_overFibreMap_origin hη hη' hz) T N
    (ProjectiveLine.squareCorners_overlap hT hη hη' hz hloop hlZ hc' T N)
    (fun i => ProjectiveLine.squareCorners_line hT hη hloop hlZ hτ i T N)
    (ProjectiveLine.subsingleton_range_mapπ₀_ends_of_isPostnikovLocal η hT hlZ σ hcon
      (fun p T _ _ N _ _ _ _ _ _ m hm =>
        ProjectiveLine.subsingleton_π₀_loops_rigidified_chartLine hT η (hloop _) σ T N p hm)
      T N 1 le_rfl)

/-- Maps that are homotopic after a map are so after its composite with a further one. -/
theorem areNaturallyEquivalentOver_comp_comp {B : SSet.{u}} {T L M N : Over B}
    (hN : leftFibrations N.hom) {F₁ F₂ : T ⟶ L} {a : L ⟶ M} {b : M ⟶ N}
    (h : AreNaturallyEquivalentOver M.hom (F₁ ≫ a).left (F₂ ≫ a).left) :
    AreNaturallyEquivalentOver N.hom (F₁ ≫ a ≫ b).left (F₂ ≫ a ≫ b).left := by
  have := hN.innerFibration
  have h' := areNaturallyEquivalentOver_comp_right (r := N.hom) b.left (Over.w b) h
  rwa [← Over.comp_left, ← Over.comp_left, Category.assoc, Category.assoc] at h'

/-- If the first projection is an equivalence at the origin of the projective line, local systems
with homotopic restrictions to the second chart are homotopic. -/
theorem areNaturallyEquivalentOver_of_chart {k : Type u} [Field k] {Z : Prestack k}
    (h : IsEquivalenceOver (spectralHeckeStackAt (origin k) Z).proj
      (localSystems (projectiveLine k) Z).proj
      (Prestack.Hom.points (spectralHeckeLeft (origin k) Z)))
    {T : Prestack k} {F₁ F₂ : T ⟶ localSystems (projectiveLine k) Z}
    (hF : AreNaturallyEquivalentOver (localSystems (chartLine k) Z).obj.hom
      (F₁.hom ≫ mappingFibration.precomp (chartDeRhamMap (chartIncl k 1)) Z.obj).left
      (F₂.hom ≫ mappingFibration.precomp (chartDeRhamMap (chartIncl k 1)) Z.obj).left) :
    AreNaturallyEquivalentOver (localSystems (projectiveLine k) Z).proj
      F₁.hom.left F₂.hom.left := by
  obtain ⟨j, hj⟩ := exists_comp_chartIncl_one k
  have e : restriction (origin k) Z =
      mappingFibration.precomp (chartDeRhamMap (chartIncl k 1)) Z.obj ≫
        mappingFibration.precomp (chartDeRhamMap j) Z.obj := by
    rw [← mappingFibration.precomp_comp', ← chartDeRhamMap_comp, hj]
  refine areNaturallyEquivalentOver_of_isEquivalenceOver h ?_
  generalize restriction (origin k) Z = r at e ⊢
  subst e
  exact areNaturallyEquivalentOver_comp_comp (localSystems _ Z).property hF

/-- A map `τ` with a retraction is an equivalence when an equivalence factors through it up to
homotopy. -/
theorem isEquivalenceOver_of_factor {B : SSet.{u}} [Quasicategory B] {S L Y : Over B}
    (hL : leftFibrations L.hom) (hY : leftFibrations Y.hom) {g : S ⟶ L}
    (hg : IsEquivalenceOver S.hom L.hom g.left) {q : S ⟶ Y} {τ : Y ⟶ L} {ev : L ⟶ Y}
    (h : AreNaturallyEquivalentOver L.hom g.left (q ≫ τ).left) (hev : τ ≫ ev = 𝟙 Y) :
    IsEquivalenceOver Y.hom L.hom τ.left := by
  have cL := leftFibrations.isCoCartesianFibration hL
  have cY := leftFibrations.isCoCartesianFibration hY
  have := hY.innerFibration
  obtain ⟨-, ψ, hψ, -, a⟩ := hg
  let ρ : L ⟶ Y := Over.homMk ψ hψ ≫ q
  have b₁ : AreNaturallyEquivalentOver L.hom (ρ ≫ τ).left (𝟙 L.left) := by
    have := areNaturallyEquivalentOver_trans cL (areNaturallyEquivalentOver_symm cL
      (areNaturallyEquivalentOver_comp_left ψ h)) a
    simpa [ρ] using this
  have b₂ := areNaturallyEquivalentOver_comp_left τ.left
    (areNaturallyEquivalentOver_comp_right (r := Y.hom) ev.left (Over.w ev) b₁)
  have e₁ : τ.left ≫ (ρ ≫ τ).left ≫ ev.left = τ.left ≫ ρ.left := by
    rw [← Over.comp_left, Category.assoc, hev, Category.comp_id]
  have e₂ : τ.left ≫ 𝟙 L.left ≫ ev.left = 𝟙 Y.left := by
    rw [Category.id_comp, ← Over.comp_left, hev, Over.id_left]
  rw [e₁, e₂] at b₂
  exact ⟨Over.w τ, ρ.left, Over.w ρ, areNaturallyEquivalentOver_symm cY b₂, b₁⟩

/-- **Value on the projective line.** For a nontrivial connected reductive group over an
algebraically closed field of characteristic zero, the spectral Hecke stack at the origin is not the
stack of local systems: the first projection is no equivalence. So there are modifications that do
not extend to isomorphisms. -/
theorem not_isEquivalenceOver_spectralHeckeLeft {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {H : Type u} [CommRing H] [HopfAlgebra k H] (hG : HopfAlgebra.IsReductive k H)
    [ConnectedSpace (PrimeSpectrum H)] (hnt : ¬ Function.Bijective (algebraMap k H))
    {BG : Prestack k}
    {η : (ClassicalPrestack.classifying (affineGroupFunctor k H)).animatedPoints ⟶ BG.obj}
    (hη : IsClassifyingStack k H η) :
    ¬ IsEquivalenceOver (spectralHeckeStackAt (origin k) BG).proj
      (localSystems (projectiveLine k) BG).proj
      (Prestack.Hom.points (spectralHeckeLeft (origin k) BG)) := by
  intro h
  have hT := isEquivalence_toAnimated k
  have := animatedAlgebras.quasicategory k
  have := hG.1
  have : Algebra ℚ k := DivisionRing.toRatAlgebra
  obtain ⟨Q, η', hη'⟩ := exists_isUniversalMapTo_isDerivedStack (adjointQuotient k H).animatedPoints
  obtain ⟨z, hz⟩ := (hη.2.2 Q hη'.1 hη'.2.1).exists_comp_areNaturallyEquivalentOver hη'.1
    (ClassicalPrestack.animatedPointsMap (adjointQuotientZero k H) ≫ η')
  obtain ⟨τ, g, hτ, hg₁, hg⟩ :=
    exists_gluedEquivalence hG (Q := ⟨Q, hη'.1⟩) hη hη' (z := z) hz
  have hS := pathFibreProduct.leftFibrations_hom z z BG.property BG.property hη'.1
  -- the glued local system is constant away from the origin, hence everywhere
  have h₁ := areNaturallyEquivalentOver_of_chart h (T := ⟨pathFibreProduct z z, hS⟩)
    (F₁ := ObjectProperty.homMk g) (F₂ := ObjectProperty.homMk (pathFibreProduct.snd z z ≫ τ)) hg₁
  -- so all local systems are constant
  have h₂ := isEquivalenceOver_of_factor (localSystems (projectiveLine k) BG).property
    BG.property hg h₁ (comp_evalSection_of_trivial BG (pointSection (origin k)) hτ)
  obtain ⟨-, ψ, hψ, a₁, a₂⟩ := hg
  have cL := leftFibrations.isCoCartesianFibration (localSystems (projectiveLine k) BG).property
  have cS := leftFibrations.isCoCartesianFibration hS
  refine LocalSystemsP1.NonClassicalClause.not_isClassicalAmong hG hnt hT
    (Prestack.isDerivedStack_spec hT _) hη hη' hz (Over.homMk ψ hψ)
    ⟨hψ, g.left, Over.w g, areNaturallyEquivalentOver_symm cL a₂,
      areNaturallyEquivalentOver_symm cS a₁⟩
    (LocalSystemsP1.NonClassicalClause.areNaturallyEquivalentOver_classicalPoints hT hη hη' hz
      (isInitialOver_torsorArrows_of_isClassifyingStack hT hG exists_generalLinear_loops hη)) ?_
  have hL := isDerivedStack_mappingFibration_of_isEquivalence hT
    (schemeDeRham (projectiveLine k)).property hη.2.1
  have := (localSystems (projectiveLine k) BG).property.innerFibration
  exact isUniversalMapTo_classicalPointsInclusion ((hη.isUniversalMapTo_iff_isEquivalenceOver
    (localSystems (projectiveLine k) BG).property hL
    (areNaturallyEquivalentOver_rfl (η ≫ τ).left)).2 h₂)

end ComplementaryLemmas.SpectralHecke

end
