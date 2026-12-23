import Canon.InfinityCat.MappingSpectrum
import Canon.InfinityCat.TStructure
import Canon.Lemmas.FoundationalLemmas.PrL.AdjointFunctors
import Canon.Lemmas.InfinityCat.CofinalIso
import Canon.Lemmas.InfinityCat.DiscreteFibres
import Canon.Lemmas.InfinityCat.MappingObjectSpaces
import Canon.Lemmas.InfinityCat.Monadicity.ComparisonCriterion
import Canon.Lemmas.InfinityCat.Monadicity.OppositeAdjunction
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowUnique
import Canon.Lemmas.InfinityCat.Stable.ExactLift
import Canon.Lemmas.InfinityCat.Stable.SuspensionTarget
import Canon.Lemmas.FurtherNotions.MappingSpectrum.ClassifyingUnique
import Canon.Lemmas.FurtherNotions.MappingSpectrum.DeterminedByLoops
import Canon.Lemmas.FurtherNotions.MappingSpectrum.InnerHomAdjoint
import Canon.Lemmas.FurtherNotions.MappingSpectrum.MappingLift
import Canon.Lemmas.FurtherNotions.MappingSpectrum.SmallFibres
import Canon.Lemmas.FurtherNotions.MappingSpectrum.ZeroCategory
import Canon.Lemmas.SSet.ContractibleCompact
import Canon.Lemmas.SSet.ContractibleKan
import Canon.Lemmas.SSet.UliftWeakEquivalence
import Canon.Lemmas.SatakeTheory.IndCompletion.TwistedArrowFibre

/-!
# Tests for mapping spectrum functors

The points of the mapping spectrum of `c` and `d` are the maps from `c` to `d`, and the points of
its `n`-th space are the maps from `c` to the `n`-fold suspension of `d`.  Composed with `Ω^∞` and
transposed a mapping spectrum functor is a Yoneda embedding.  In each variable it sends zero
objects to zero spectra, pullback and pushout squares to such squares, and shifts to shifts.

Small stable infinity-categories have mapping spectrum functors, and so do spectra, where the
mapping spectrum of the sphere and `E` is `E`.  The mapping spectrum functors of `C` are the
functors that are naturally equivalent to one of them.

When spectra act on `C`, the relative inner Hom of the action is a mapping spectrum functor: the
maps from `N` to `m (x, y)` are the maps from `a (N, x)` to `y`.  In one variable, `y ↦ m (x, y)` is
the right adjoint of tensoring with `x`, and its values are the mapping objects of the action.

The mapping spectra of the zero infinity-category are the zero spectra, although other spectra have
the right space of points.  A constant functor gives the mapping spectra of zero categories only.
The interval `{0 < 1}` and the empty simplicial set have no mapping spectrum functor.
-/

namespace InfinityCat.MappingSpectrumSanity

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityFoundations FurtherNotions.MappingSpectrum

universe w u

noncomputable section

variable {C : SSet.{w + 1}} {m : C.op ⊗ C ⟶ spectra.{w}}

section Points

/-- The composite with `Ω^∞`, transposed, is a Yoneda embedding: it is a mapping space functor. -/
theorem isYonedaEmbedding_curry (h : IsMappingSpectrumFunctor m) :
    IsYonedaEmbedding
      (MonoidalClosed.curry (m ≫ omegaInfinity) : C ⟶ SSet.presheaves.{w} C) := by
  rw [IsYonedaEmbedding, adjointFunctor, InfinityFoundations.evaluation,
    ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry]
  exact h.2.2.2

/-- Naturally equivalent maps are homotopic. -/
theorem nonempty_homotopy {X Y : SSet.{u}} {F G : X ⟶ Y} (h : AreNaturallyEquivalent F G) :
    Nonempty (SSet.Homotopy F G) := by
  obtain ⟨H, h₀, h₁, -⟩ := h
  exact ⟨{ h := H, h₀ := h₀, h₁ := h₁, rel := by ext _ ⟨⟨y, hy⟩, _⟩; exact hy.elim }⟩

/-- **The points of mapping spectra are the maps**: the space of maps from `c` to `d` is homotopy
equivalent to the space of points of `Ω^∞ (m (c, d))`. -/
theorem exists_isHomotopyEquivalence_value (h : IsMappingSpectrumFunctor m) (c d : C _⦋0⦌) :
    ∃ φ : C.mapSpace c d ⟶ SSet.mapSpace infinityCategoryOfSpaces.{w} kanComplexNerve.point
        (omegaInfinity.{w}.app _ (m.app (op ⦋0⦌) (opObjEquiv.symm c, d))),
      IsHomotopyEquivalence φ := by
  have := h.2.2.1.quasicategory
  obtain ⟨hl, χ, hχ⟩ := h.2.2.2
  let b : (C.op ⊗ C) _⦋0⦌ := (opObjEquiv.symm c, d)
  have := hl.innerFibration
  have := leftFibrations.innerFibration
    (SatakeTheory.ClassifiedFibration.leftFibrations_proj (m ≫ omegaInfinity.{w}))
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  have := underObjects.kanComplex_mapSpace c d
  have := underObjects.kanComplex_mapSpace (C := infinityCategoryOfSpaces.{w}) kanComplexNerve.point
    (omegaInfinity.{w}.app _ (m.app _ b))
  obtain ⟨_, _, G, h₁, h₂⟩ := hχ.isEquivalence_fibreMap b
  obtain ⟨e⟩ := SatakeTheory.ClassifiedFibration.exists_iso_fibre (m ≫ omegaInfinity.{w}) b
  exact exists_isHomotopyEquivalence_trans (SatakeTheory.exists_isHomotopyEquivalence_mapSpace
    (isPullback_fibre_const C.twistedDiagonal b))
    ⟨_, IsHomotopyEquivalence.comp_iso ⟨G, nonempty_homotopy h₁.symm, nonempty_homotopy h₂⟩
      ((isPullback_fibre_const (classifiedFibration.proj (m ≫ omegaInfinity.{w})) b).isoPullback ≪≫
        e)⟩

/-- Mapping spectra have zero maps: any two objects are joined by an edge. -/
theorem nonempty_edge (h : IsMappingSpectrumFunctor m) (c d : C _⦋0⦌) : Nonempty (Edge c d) := by
  obtain ⟨_, ψ, -⟩ := exists_isHomotopyEquivalence_value h c d
  obtain ⟨e⟩ := nonempty_edge_point_omegaInfinity (m.app (op ⦋0⦌) (opObjEquiv.symm c, d))
  obtain ⟨v, -⟩ := MapSpace.exists_vertexEdge_eq e
  exact ⟨MapSpace.vertexEdge (ψ.app _ v)⟩

end Points

section Exactness

/-- Exactness: a zero second argument gives a zero spectrum. -/
theorem isZeroVertex_app_right (h : IsMappingSpectrumFunctor m) (x : C.op _⦋0⦌) {d : C _⦋0⦌}
    (hd : IsZeroVertex C d) : IsZeroVertex spectra.{w} (m.app _ (x, d)) := by
  have e := isZeroVertex_app_of_isRightExact h.2.2.1
    FoundationalLemmas.StableSpectra.isStableCategory (h.2.1 x) hd
  rwa [show (lift (SSet.const x) (𝟙 C) ≫ m).app _ d = m.app _ (x, d) from
    congrArg (m.app _) (Prod.ext (SSet.const_app_vertex _ _) rfl)] at e

/-- Exactness: a zero first argument gives a zero spectrum. -/
theorem isZeroVertex_app_left (h : IsMappingSpectrumFunctor m) {x : C.op _⦋0⦌}
    (hx : IsZeroVertex C.op x) (d : C _⦋0⦌) : IsZeroVertex spectra.{w} (m.app _ (x, d)) := by
  have e := isZeroVertex_app_of_isRightExact (isStableCategory_op h.2.2.1)
    FoundationalLemmas.StableSpectra.isStableCategory (h.1 d) hx
  rwa [show (lift (𝟙 C.op) (SSet.const d) ≫ m).app _ x = m.app _ (x, d) from
    congrArg (m.app _) (Prod.ext rfl (SSet.const_app_vertex _ _))] at e

/-- Exactness: a pullback square of second arguments gives a pullback square of mapping spectra. -/
theorem isPullbackSquare_app_right (h : IsMappingSpectrumFunctor m) (x : C.op _⦋0⦌)
    {z : (Δ[1] : SSet.{w + 1}) ⊗ Δ[1] ⟶ C}
    (hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map (z ≫ lift (SSet.const x) (𝟙 C) ≫ m))
      ((unitSquareTriangle 1 0).map (z ≫ lift (SSet.const x) (𝟙 C) ≫ m)) :=
  isPullbackSquare_comp_of_isRightExact h.2.2.1 FoundationalLemmas.StableSpectra.isStableCategory
    (h.2.1 x) z hz

/-- Exactness: a pullback square of first arguments in `Cᵒᵖ`, so a pushout square in `C`, gives a
pullback square of mapping spectra. -/
theorem isPullbackSquare_app_left (h : IsMappingSpectrumFunctor m) (y : C _⦋0⦌)
    {z : (Δ[1] : SSet.{w + 1}) ⊗ Δ[1] ⟶ C.op}
    (hz : IsPullbackSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    IsPullbackSquare ((unitSquareTriangle 0 1).map (z ≫ lift (𝟙 C.op) (SSet.const y) ≫ m))
      ((unitSquareTriangle 1 0).map (z ≫ lift (𝟙 C.op) (SSet.const y) ≫ m)) :=
  isPullbackSquare_comp_of_isRightExact (isStableCategory_op h.2.2.1)
    FoundationalLemmas.StableSpectra.isStableCategory (h.1 y) z hz

/-- A right exact map keeps pushout squares. -/
theorem isPushoutSquare_comp_of_isRightExact {X Y : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    {F : X ⟶ Y} (hF : SSet.IsRightExact F) {z : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X}
    (hz : IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z)) :
    IsPushoutSquare ((unitSquareTriangle 0 1).map (z ≫ F))
      ((unitSquareTriangle 1 0).map (z ≫ F)) := by
  rw [isPushoutSquare_iff_squareSpan] at hz ⊢
  have h := (isRightExact_iff_isColimitCocone F).1 hF _ _ _ hz
  simp only [Category.assoc] at h
  exact h

/-- Right exact maps of stable categories keep suspensions. -/
theorem isSuspension_app {X Y : SSet.{u}} (hX : IsStableCategory X) (hY : IsStableCategory Y)
    {F : X ⟶ Y} (hF : SSet.IsRightExact F) {x y : X _⦋0⦌} (h : IsSuspension X x y) :
    IsSuspension Y (F.app _ x) (F.app _ y) := by
  have := hX.quasicategory
  have := hY.quasicategory
  obtain ⟨G, hG, rfl, rfl⟩ := h
  rw [mem_suspensionDiagrams_iff] at hG
  have hc : ∀ i j, squareCorner Y (diagramVertex (homOfVertex G ≫ F)) i j =
      F.app _ (squareCorner X G i j) := fun i j => by
    rw [squareCorner, homOfVertex_diagramVertex_eq]
    rfl
  refine ⟨diagramVertex (homOfVertex G ≫ F), ?_, hc 0 0, hc 1 1⟩
  rw [mem_suspensionDiagrams_iff, homOfVertex_diagramVertex_eq]
  exact ⟨⟨isZeroVertex_app_of_isRightExact hX hY hF hG.1.1,
    isPushoutSquare_comp_of_isRightExact hF hG.1.2⟩, isZeroVertex_app_of_isRightExact hX hY hF hG.2⟩

/-- Right exact maps of stable categories keep iterated suspensions. -/
theorem isIteratedSuspension_app {X Y : SSet.{u}} (hX : IsStableCategory X)
    (hY : IsStableCategory Y) {F : X ⟶ Y} (hF : SSet.IsRightExact F) (n : ℕ) {x y : X _⦋0⦌}
    (h : IsIteratedSuspension X n x y) : IsIteratedSuspension Y n (F.app _ x) (F.app _ y) := by
  have := hX.quasicategory
  have := hY.quasicategory
  induction n generalizing x with
  | zero =>
    obtain ⟨e⟩ := h
    exact ⟨(hoFunctor.map F).toFunctor.mapIso e⟩
  | succ n ih =>
    obtain ⟨z, hz, hzy⟩ := h
    exact ⟨_, isSuspension_app hX hY hF hz, ih hzy⟩

/-- Exactness in shifts: the mapping spectrum from `x` to `d[n]` is the shift by `n` of that from
`x` to `d`, for every integer `n`. -/
theorem isShift_app_right (h : IsMappingSpectrumFunctor m) (x : C.op _⦋0⦌) (n : ℤ) {d d' : C _⦋0⦌}
    (hd : IsShift C n d d') : IsShift spectra.{w} n (m.app _ (x, d)) (m.app _ (x, d')) := by
  have e : ∀ d, (lift (SSet.const x) (𝟙 C) ≫ m).app _ d = m.app _ (x, d) := fun d =>
    congrArg (m.app _) (Prod.ext (SSet.const_app_vertex _ _) rfl)
  have hS := FoundationalLemmas.StableSpectra.isStableCategory.{w}
  rw [← e, ← e]
  match n with
  | .ofNat n => exact isIteratedSuspension_app h.2.2.1 hS (h.2.1 x) n hd
  | .negSucc n => exact isIteratedSuspension_app h.2.2.1 hS (h.2.1 x) (n + 1) hd

/-- Isomorphic objects have homotopy equivalent spaces of maps into them. -/
theorem exists_isHomotopyEquivalence_mapSpace_of_iso {X : SSet.{u}} [Quasicategory X] (x : X _⦋0⦌)
    {y z : X _⦋0⦌} (i : hoObj y ≅ hoObj z) :
    ∃ φ : X.mapSpace x y ⟶ X.mapSpace x z, IsHomotopyEquivalence φ := by
  have := JoyalHorn.quasicategory_op (S := X)
  have := underObjects.kanComplex_mapSpace x y
  have := underObjects.kanComplex_mapSpace x z
  have := underObjects.kanComplex_mapSpace (C := X.op) (opObjEquiv.symm z) (opObjEquiv.symm x)
  obtain ⟨e, he⟩ := exists_isInvertibleEdge_of_iso i.symm
  obtain ⟨φ, ψ, h₁, h₂⟩ := exists_isHomotopyEquivalence_mapSpace_op x z
  exact exists_isHomotopyEquivalence_trans (exists_isHomotopyEquivalence_trans
    (exists_isHomotopyEquivalence_mapSpace_op x y)
      (exists_isHomotopyEquivalence_mapSpace_of_isInvertibleEdge he.opEdge _)) ⟨ψ, φ, h₂, h₁⟩

/-- **All spaces of the mapping spectrum**: the `n`-th space of the mapping spectrum of `c` and `d`
has as points the maps from `c` to the `n`-fold suspension of `d`. -/
theorem exists_isHomotopyEquivalence_term (h : IsMappingSpectrumFunctor m) (n : ℕ) (c : C _⦋0⦌)
    {d d' : C _⦋0⦌} (hd : IsShift C n d d') :
    ∃ φ : C.mapSpace c d' ⟶ SSet.mapSpace infinityCategoryOfSpaces.{w} kanComplexNerve.point
        ((pointedObjectCategory.forget infinityCategoryOfSpaces.{w}).app _
          ((evalAt _ (staircaseVertex n)).app _ (m.app (op ⦋0⦌) (opObjEquiv.symm c, d)).1)),
      IsHomotopyEquivalence φ := by
  have := h.2.2.1.quasicategory
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  have := underObjects.kanComplex_mapSpace c d'
  have := underObjects.kanComplex_mapSpace (C := infinityCategoryOfSpaces.{w}) kanComplexNerve.point
    ((pointedObjectCategory.forget infinityCategoryOfSpaces.{w}).app _
      ((evalAt _ (staircaseVertex n)).app _ (m.app (op ⦋0⦌) (opObjEquiv.symm c, d)).1))
  obtain ⟨i⟩ := SatakeTheory.DerivedFoundations.nonempty_iso_term_of_isShift n
    (isShift_app_right h (opObjEquiv.symm c) n hd) 0
  rw [Nat.zero_add] at i
  exact exists_isHomotopyEquivalence_trans (exists_isHomotopyEquivalence_value h c d')
    (exists_isHomotopyEquivalence_mapSpace_of_iso _
      ((hoFunctor.map (pointedObjectCategory.forget infinityCategoryOfSpaces.{w})).toFunctor.mapIso
        i))

end Exactness

section Examples

/-- **Example**: every small stable infinity-category has a mapping spectrum functor. -/
theorem exists_isMappingSpectrumFunctor_of_small [∀ n, Small.{w} (C.obj n)]
    (hC : IsStableCategory C) : ∃ m : C.op ⊗ C ⟶ spectra.{w}, IsMappingSpectrumFunctor m :=
  exists_isMappingSpectrumFunctor hC fun d _ => by
    have : Small.{w} ((edgewiseSubdivision.obj C).obj d) := inferInstanceAs (Small.{w} (C.obj _))
    infer_instance

/-- **Example**: spectra have a mapping spectrum functor. -/
theorem exists_isMappingSpectrumFunctor_spectra :
    ∃ m : spectra.{w}.op ⊗ spectra.{w} ⟶ spectra.{w}, IsMappingSpectrumFunctor m :=
  exists_isMappingSpectrumFunctor FoundationalLemmas.StableSpectra.isStableCategory
    small_fibre_twistedDiagonal_spectra

/-- Every mapping space functor of a stable infinity-category is `Ω^∞` of a mapping spectrum
functor. -/
theorem exists_isMappingSpectrumFunctor_lift (hC : IsStableCategory C)
    {F : C.op ⊗ C ⟶ infinityCategoryOfSpaces.{w}}
    (hF : IsClassifiedBySpaces (SSet.twistedDiagonal C) F) :
    ∃ m : C.op ⊗ C ⟶ spectra.{w}, IsMappingSpectrumFunctor m ∧ m ≫ omegaInfinity.{w} = F :=
  exists_comp_omegaInfinity_eq hC hF

/-- **Uniqueness**: a stable infinity-category has one mapping spectrum functor up to natural
equivalence. -/
theorem isMappingSpectrumFunctor_iff_areNaturallyEquivalent {m' : C.op ⊗ C ⟶ spectra.{w}}
    (h : IsMappingSpectrumFunctor m) :
    IsMappingSpectrumFunctor m' ↔ AreNaturallyEquivalent m m' := by
  have := h.2.2.1.quasicategory
  have := quasicategory_spectra.{w}
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have := quasicategory_tensorObj C.op C
  refine ⟨fun h' => areNaturallyEquivalent_of_comp h.2.2.1 h.2.1 h'.2.1
    (areNaturallyEquivalent_of_isClassifiedBySpaces h.2.2.2 h'.2.2.2), fun e =>
      ⟨fun y => ?_, fun x => ?_, h.2.2.1,
        isClassifiedBySpaces_of_areNaturallyEquivalent h.2.2.2 (e.comp_right _)⟩⟩
  · exact (isRightExact_iff_of_areNaturallyEquivalent (e.comp_left _)).1 (h.1 y)
  · exact (isRightExact_iff_of_areNaturallyEquivalent (e.comp_left _)).1 (h.2.1 x)

/-- The zero spectrum has one point up to a contractible choice. -/
theorem isHomTerminal_omegaInfinity {E : spectra.{w} _⦋0⦌} (hE : IsZeroVertex spectra.{w} E) :
    IsHomTerminal infinityCategoryOfSpaces.{w} (omegaInfinity.{w}.app _ E) := by
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  have : Quasicategory (pointedObjectCategory infinityCategoryOfSpaces.{w} : SSet.{w + 1}) :=
    fullSubcomplex_isQuasicategory _
  exact (isZeroVertex_pointedObject_iff _).1 (SatakeTheory.DerivedFoundations.isZeroVertex_term
    ⟨_, isZeroVertex_constPointedObject isHomTerminal_pt⟩ hE 0)

/-- **The mapping spectra of the zero infinity-category are the zero spectra.**  Other spectra have
a contractible space of points too; exactness excludes them. -/
theorem isMappingSpectrumFunctor_const_iff {E : spectra.{w} _⦋0⦌} :
    IsMappingSpectrumFunctor (SSet.const E : (Δ[0] : SSet.{w + 1}).op ⊗ Δ[0] ⟶ spectra.{w}) ↔
      IsZeroVertex spectra.{w} E := by
  have h₀ := ZeroCategory.isStableCategory_of_isTerminal
    (stdSimplex.isTerminalObj₀ : IsTerminal (Δ[0] : SSet.{w + 1}))
  have := quasicategory_spectra.{w}
  refine ⟨fun h => ?_, fun h => ⟨fun _ => ?_, fun _ => ?_, h₀,
    isClassifiedBySpaces_twistedDiagonal_point fun b => ?_⟩⟩
  · have e := isZeroVertex_app_right h (opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0))
      (ZeroCategory.isZeroVertex_of_isTerminal stdSimplex.isTerminalObj₀
        (stdSimplex.obj₀Equiv.symm 0))
    exact (congrArg (IsZeroVertex _) (SSet.const_app_vertex E _)).mp e
  · rw [SSet.comp_const]
    exact SSet.isRightExact_const_of_isHomInitial h.1
  · rw [SSet.comp_const]
    exact SSet.isRightExact_const_of_isHomInitial h.1
  · rw [NatTrans.comp_app_apply, SSet.const_app_vertex]
    exact isHomTerminal_omegaInfinity h

/-- Example: the zero infinity-category has a mapping spectrum functor. -/
theorem exists_isMappingSpectrumFunctor_point :
    ∃ m : (Δ[0] : SSet.{w + 1}).op ⊗ Δ[0] ⟶ spectra.{w}, IsMappingSpectrumFunctor m := by
  obtain ⟨E, hE, -⟩ := exists_isZeroVertex_spectra.{w}
  exact ⟨_, isMappingSpectrumFunctor_const_iff.2 hE⟩

/-- A Kan complex that is homotopy equivalent to a contractible one is contractible. -/
theorem trivialFibrations_toUnit_of_isHomotopyEquivalence {A B : SSet.{u}} [KanComplex A]
    (h : ∃ φ : A ⟶ B, IsHomotopyEquivalence φ) (hB : trivialFibrations (toUnit B)) :
    trivialFibrations (toUnit A) := by
  obtain ⟨φ, hφ⟩ := h
  refine trivialFibrations_toUnit_of_isWeakEquivalence ?_
  rw [← CartesianMonoidalCategory.comp_toUnit φ, SSet.Ulift.isWeakEquivalence_iff_higherCat]
  exact (IsHomotopyEquivalence.isWeakEquivalence hφ).comp
    ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).1 (isWeakEquivalence_of_trivialFibrations hB))

/-- Non-examples: a constant functor gives the mapping spectra of zero categories only. -/
theorem isZeroVertex_of_const {E : spectra.{w} _⦋0⦌}
    (h : IsMappingSpectrumFunctor (SSet.const E : C.op ⊗ C ⟶ spectra.{w})) (c : C _⦋0⦌) :
    IsZeroVertex C c := by
  have := h.2.2.1.quasicategory
  have := SSet.quasicategory_infinityCategoryOfSpaces.{w}
  obtain ⟨z, hz⟩ := h.2.2.1.exists_zero
  let A := SSet.mapSpace infinityCategoryOfSpaces.{w} kanComplexNerve.point (omegaInfinity.app _ E)
  have := underObjects.kanComplex_mapSpace (C := infinityCategoryOfSpaces.{w}) kanComplexNerve.point
    (omegaInfinity.app _ E)
  have key : ∀ c d : C _⦋0⦌, ∃ φ : C.mapSpace c d ⟶ A, IsHomotopyEquivalence φ := fun c d =>
    (congrArg (fun F => ∃ φ : C.mapSpace c d ⟶ SSet.mapSpace infinityCategoryOfSpaces.{w}
      kanComplexNerve.point (omegaInfinity.app _ F), IsHomotopyEquivalence φ)
        (SSet.const_app_vertex E _)).mp (exists_isHomotopyEquivalence_value h c d)
  have hA : trivialFibrations (toUnit A) := by
    obtain ⟨φ, ψ, h₁, h₂⟩ := key z z
    exact trivialFibrations_toUnit_of_isHomotopyEquivalence ⟨ψ, φ, h₂, h₁⟩ (hz.1 z)
  have hC : ∀ c d : C _⦋0⦌, trivialFibrations (toUnit (C.mapSpace c d)) := fun c d => by
    have := underObjects.kanComplex_mapSpace c d
    exact trivialFibrations_toUnit_of_isHomotopyEquivalence (key c d) hA
  exact ⟨fun d => hC c d, fun d => hC d c⟩

/-- Non-example: `{0 < 1}` has no mapping spectrum functor, having no arrow from `1` to `0`. -/
theorem not_isMappingSpectrumFunctor_interval
    (m : (Δ[1] : SSet.{w + 1}).op ⊗ Δ[1] ⟶ spectra.{w}) : ¬ IsMappingSpectrumFunctor m := by
  intro h
  obtain ⟨e⟩ := nonempty_edge h (stdSimplex.obj₀Equiv.symm 1) (stdSimplex.obj₀Equiv.symm 0)
  have hm := (stdSimplex.objEquiv e.edge).toOrderHom.monotone (Fin.zero_le (1 : Fin 2))
  have h₀ := congrArg stdSimplex.obj₀Equiv e.src_eq
  have h₁ := congrArg stdSimplex.obj₀Equiv e.tgt_eq
  rw [Equiv.apply_symm_apply] at h₀ h₁
  change (stdSimplex.objEquiv e.edge).toOrderHom 0 = 1 at h₀
  change (stdSimplex.objEquiv e.edge).toOrderHom 1 = 0 at h₁
  rw [h₀, h₁] at hm
  exact absurd hm (by decide)

/-- Non-example: the empty simplicial set is not a stable infinity-category, so it has no mapping
spectrum functor. -/
theorem not_isMappingSpectrumFunctor_of_isEmpty [∀ n, IsEmpty (C.obj n)]
    (m : C.op ⊗ C ⟶ spectra.{w}) : ¬ IsMappingSpectrumFunctor m := fun h => by
  obtain ⟨z, -⟩ := h.2.2.1.exists_zero
  exact isEmptyElim z

end Examples

section InnerHom

variable {S : spectra.{w} _⦋0⦌} {a : spectra.{w} ⊗ C ⟶ C} {η : C ⊗ Δ[1] ⟶ C}

/-- **The relative inner Hom.**  Let spectra act on a stable infinity-category `C` by `a`, and let
`m` be the relative inner Hom: the maps from `N` to `m (x, y)` are the maps from `a (N, x)` to `y`,
naturally in `N`, `x` and `y`.  Then `m` is a mapping spectrum functor, so by uniqueness every
mapping spectrum functor of `C` is naturally equivalent to it. -/
theorem isMappingSpectrumFunctor_of_isRelativeInnerHom (ha : IsUnitor.{w} S a η)
    (hm : FurtherNotions.IsRelativeInnerHom a m) : IsMappingSpectrumFunctor m := by
  obtain ⟨-, hη, ⟨e, he⟩, -, hC⟩ := ha
  have hSp := FoundationalLemmas.StableSpectra.isStableCategory.{w}
  have := hC.quasicategory
  have := hSp.quasicategory
  obtain ⟨m', hm', h⟩ :=
    exists_comp_omegaInfinity_eq hC (isClassifiedBySpaces_of_isRelativeInnerHom hm hη he)
  refine (isMappingSpectrumFunctor_iff_areNaturallyEquivalent hm').2
    (areNaturallyEquivalent_of_comp hC hm'.2.1 (fun x => ?_) (h ▸ areNaturallyEquivalent_refl _))
  obtain ⟨_, hL⟩ := exists_isLeftAdjoint_of_isRelativeInnerHom hm x
  exact isRightExact_of_isLeftAdjoint hSp hC hL

/-- The right adjoint of tensoring with `x` is the functor of mapping spectra out of `x`. -/
theorem areNaturallyEquivalent_rightAdjoint (h : IsMappingSpectrumFunctor m)
    (ha : IsUnitor.{w} S a η) {x : C _⦋0⦌} {R : C ⟶ spectra.{w}}
    (hR : IsLeftAdjoint (tensorWith a x) R) :
    AreNaturallyEquivalent R (lift (SSet.const (opObjEquiv.symm x)) (𝟙 C) ≫ m) :=
  have ⟨_, he⟩ := ha.2.2.1
  areNaturallyEquivalent_of_isLeftAdjoint h.2.2.1 h.2.1 h.2.2.2 he ha.2.1 hR

/-- **Mapping objects are mapping spectra**: the spectrum that represents the maps from `a (N, x)`
to `y` is the mapping spectrum of `x` and `y`, as spectra are presentable. -/
theorem vertexIso_of_isMappingObject [spectra.{w}.Quasicategory]
    (hSp : IsPresentable.{w} spectra.{w}) (h : IsMappingSpectrumFunctor m)
    (ha : IsUnitor.{w} S a η) {x y : C _⦋0⦌} {M : spectra.{w} _⦋0⦌}
    {ev : Edge (a.app (op ⦋0⦌) (M, x)) y} (hM : IsMappingObject a x ev) :
    VertexIso spectra.{w} M (m.app _ (opObjEquiv.symm x, y)) := by
  obtain ⟨_, hC⟩ := ha.2.2.2.1
  have := JoyalHorn.quasicategory_op (S := spectra.{w})
  have := JoyalHorn.quasicategory_op (S := C)
  obtain ⟨R, ⟨α⟩⟩ := (FoundationalLemmas.PrL.preservesSmallColimits_iff_exists_adjunction
    (X := ⟨spectra.{w}, inferInstance, hSp⟩) (Y := ⟨C, inferInstance, hC⟩) (tensorWith a x)).1
      (ha.1.1 x)
  obtain ⟨ev', hev'⟩ := α.exists_isMappingObject a x rfl y
  obtain ⟨g, hg⟩ := IsUniversalArrow.exists_isInvertibleEdge hev' hM
  obtain ⟨g, rfl⟩ := exists_opEdge_eq g
  obtain ⟨i⟩ := vertexIso_app_of_areNaturallyEquivalent
    (areNaturallyEquivalent_rightAdjoint h ha α.isLeftAdjoint) y
  have e : (lift (SSet.const (opObjEquiv.symm x)) (𝟙 C) ≫ m).app _ y =
      m.app _ (opObjEquiv.symm x, y) :=
    congrArg (m.app _) (Prod.ext (SSet.const_app_vertex _ _) rfl)
  rw [← e]
  exact ⟨@asIso _ _ _ _ _ ((isInvertibleEdge_iff_isIso_class g).1
    ((isInvertibleEdge_opEdge_iff g).1 hg)) ≪≫ i⟩

/-- Example: the mapping spectrum of the sphere and `E` is `E`, naturally in `E`. -/
theorem areNaturallyEquivalent_sphere {m : spectra.{w}.op ⊗ spectra.{w} ⟶ spectra.{w}}
    (h : IsMappingSpectrumFunctor m)
    {e : Edge kanComplexNerve.point.{w} (omegaInfinity.{w}.app _ S)}
    (he : IsUniversalArrow omegaInfinity.{w} e) :
    AreNaturallyEquivalent (𝟙 _) (lift (SSet.const (opObjEquiv.symm S)) (𝟙 _) ≫ m) := by
  have := quasicategory_spectra.{w}
  have hi : SSet.IsRightExact (𝟙 spectra.{w}) := fun _ _ _ _ hc => mapsToColimit_of_isIso (𝟙 _) hc
  exact areNaturallyEquivalent_mapsFrom h.2.2.1 h.2.1 h.2.2.2 hi (z := S) (e := e) he ⟨Iso.refl _⟩

end InnerHom

end

end InfinityCat.MappingSpectrumSanity
