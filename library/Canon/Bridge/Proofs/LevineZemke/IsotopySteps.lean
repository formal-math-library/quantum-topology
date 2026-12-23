/-
Elementary cobordisms without critical points are pruned.
-/
import Canon.Bridge.Proofs.ClarkMorrisonWalker.MovieValue
import Canon.Bridge.Proofs.Knot.Movie.Isotopy
import Canon.Bridge.Proofs.Knot.Movie.Reidemeister
import Canon.Bridge.Proofs.Knot.Movie.TraceEuler
import Canon.Bridge.Proofs.LevineZemke.CarriedDots
import Canon.Bridge.Proofs.LevineZemke.Labelling
import Canon.Bridge.Proofs.LevineZemke.PullbackClosure
import Canon.Lemmas.Knot.Cobordism.LevelTrack

/-!
# Elementary cobordisms without critical points are pruned

A moving family is a track, so its reverse undoes it, and it is labelled by the graph of its
bijection of components.  The map of an isotopy of the plane or of a Reidemeister move takes each
variable to that of the component that it becomes.  So both pull back along this graph.

## Main results

* `Canon.LinkHomology.MovieStep.IsSweptOut.exists_isDisorientedValue_liftClass`;
* `Knot.exists_value_of_isMatched`: the value of a product between matched drawings;
* `Knot.IsTrace.isTrack`, `Knot.IsTrace.isPruned`;
* `Knot.IsIsotopyStep.isPruned`, `Knot.IsReidemeisterStep.isPruned`.
-/

noncomputable section

open CategoryTheory Set
open scoped Manifold ContDiff

attribute [local instance] Mat_.linear

namespace Canon.LinkHomology

open Canon.ClarkMorrisonWalker LinkCobordism
open VirtualTangleDiagram (gaussianClass)

/-- A step that sweeps out a cobordism gives it the lift of a multiple of its formal class as
value. -/
theorem MovieStep.IsSweptOut.exists_isDisorientedValue_liftClass
    {κ : ∀ Z : DrawnDiagram,
      FormalComparison (plainFunctor GaussianInt gaussianUnitI) Z.drawing.isPlanar_ofLinkDiagram}
    (hκ : ∀ Z : DrawnDiagram, (∀ B, (κ Z).IsColouredAt (windingColour Z) B) ∧
      (κ Z).IsTwistedAt (VirtualTangleDiagram.ofLinkDiagram Z.diagram).orientedLayer.1
        (windingCycle Z).colour)
    {L L' : Link} {S T : LinkCobordism L L'} {D D' : LinkDiagram} {V : D.Drawing L}
    {V' : D'.Drawing L'} {step : MovieStep D D'} (hw : step.IsSweptOut T 0 1 V V')
    (hS : S.IsIsotopicRelBoundary T) :
    ∃ (ρ : drawnBracket ⟨L, D, V⟩ ⟶ drawnBracket ⟨L', D', V'⟩) (c : GaussianInt),
      step.IsFormalStepMap ℤ V.isPlanar_ofLinkDiagram V'.isPlanar_ofLinkDiagram ρ ∧
      S.IsDisorientedValue V V'
        ((κ ⟨L, D, V⟩).liftClass (κ ⟨L', D', V'⟩) (c • gaussianClass ρ)) := by
  have hms : MovieStep.IsMovieStep (X := ⟨L, D, V⟩) (Y := ⟨L', D', V'⟩) step :=
    ⟨_, _, T, 0, 1, zero_lt_one, subset_rfl, T.slice_zero, T.slice_one, hw⟩
  obtain ⟨χ, hχ, -⟩ := exists_isDisorientedStepMap_of_isMovieStep ⟨_, _, V⟩ ⟨_, _, V'⟩
    (isSquareZero GaussianInt gaussianUnitI D) (isSquareZero GaussianInt gaussianUnitI D') step
    hms
  obtain ⟨_, ⟨ρ, hρ, rfl⟩, hlift⟩ := exists_isNormalisedStep_of_isMovieStep hκ
    (exists_isLiftUpToUnit_and_hasValueOne hκ) _ _ (isSquareZero GaussianInt gaussianUnitI D)
    (isSquareZero GaussianInt gaussianUnitI D') step hms χ hχ
  refine ⟨ρ, Ring.inverse (BarNatan.colourPairing (windingCycle ⟨L, D, V⟩)
    (windingCycle ⟨L', D', V'⟩) ρ), hρ, ?_⟩
  have hv := Canon.LinkCobordism.IsDisorientedValue.of_step hS step hw hχ
  rw [hlift] at hv
  exact hv

/-- Maps that take variables to linked ones compose. -/
theorem eqOnHomology_comp_componentAction_X {R : Type*} [CommRing R] {Z W U : DrawnDiagram}
    {F : Chains R Z.diagram →ₗ[R] Chains R W.diagram}
    {F' : Chains R W.diagram →ₗ[R] Chains R U.diagram}
    (hF : khovanovDifferential R W.diagram ∘ₗ F = F ∘ₗ khovanovDifferential R Z.diagram)
    (hF' : khovanovDifferential R U.diagram ∘ₗ F' = F' ∘ₗ khovanovDifferential R W.diagram)
    {i j k} (h : EqOnHomology R (componentAction R W (MvPolynomial.X j) ∘ₗ F)
      (F ∘ₗ componentAction R Z (MvPolynomial.X i)))
    (h' : EqOnHomology R (componentAction R U (MvPolynomial.X k) ∘ₗ F')
      (F' ∘ₗ componentAction R W (MvPolynomial.X j))) :
    EqOnHomology R (componentAction R U (MvPolynomial.X k) ∘ₗ F' ∘ₗ F)
      ((F' ∘ₗ F) ∘ₗ componentAction R Z (MvPolynomial.X i)) :=
  ((h'.comp_right hF).trans (h.comp_left hF'))

end Canon.LinkHomology

namespace Knot

open Canon Canon.ClarkMorrisonWalker Canon.LinkHomology
open Canon.VirtualTangleDiagram (gaussianClass gaussianClass_comp)
open LinkCobordism (isIsotopicRelBoundary_toSlab isDisorientedValue_stack)

variable {κ : ∀ Z : Canon.DrawnDiagram,
    FormalComparison (plainFunctor GaussianInt gaussianUnitI) Z.drawing.isPlanar_ofLinkDiagram}
  (hκ : ∀ Z : Canon.DrawnDiagram, (∀ B, (κ Z).IsColouredAt (windingColour Z) B) ∧
    (κ Z).IsTwistedAt (Canon.VirtualTangleDiagram.ofLinkDiagram Z.diagram).orientedLayer.1
      (windingCycle Z).colour)

include hκ in
/-- Between matched drawings a product has as value the lift of a map that takes each variable to
itself. -/
theorem exists_value_of_isMatched {n : ℕ}
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    {D D' : Canon.LinkDiagram} {V : D.Drawing L.toPeriodOne} {V' : D'.Drawing L.toPeriodOne}
    (M : D.Relabelling D') (hM : V.IsMatched V' M.crossing M.circle) :
    ∃ (ρ : Canon.LinkCobordism.drawnBracket ⟨_, D, V⟩ ⟶
        Canon.LinkCobordism.drawnBracket ⟨_, D', V'⟩) (c : GaussianInt),
      (LinkCobordism.cylinder L).toSlab.IsDisorientedValue V V'
        ((κ ⟨_, D, V⟩).liftClass (κ ⟨_, D', V'⟩) (c • gaussianClass ρ)) ∧
      ∀ i, EqOnHomology GaussianInt
        (componentAction GaussianInt ⟨_, D', V'⟩ (MvPolynomial.X i) ∘ₗ formalChains GaussianInt ρ)
        (formalChains GaussianInt ρ ∘ₗ
          componentAction GaussianInt ⟨_, D, V⟩ (MvPolynomial.X i)) := by
  set T := (LinkCobordism.cylinder L).toSlab with hT
  have hslice : ∀ τ ∈ Icc (0 : ℝ) 1, T.IsSliceAt τ L.toPeriodOne := fun τ hτ => by
    rw [hT, (LinkCobordism.isCylinder_toSlab L).eq_product]
    exact Canon.LinkCobordism.isSliceAt_product _ hτ
  have hw : (Canon.LinkHomology.MovieStep.relabel M).IsSweptOut T 0 1 V V' :=
    Canon.LinkCobordism.isPlanarIsotopyPiece_of_forall_isSliceAt zero_le_one hslice
      (fun c => by simp only [Canon.LinkDiagram.Drawing.crossingPoint, hM.1 c true]) hM.2
  obtain ⟨ρ, c, hρ, hv⟩ := hw.exists_isDisorientedValue_liftClass hκ (.refl T)
  refine ⟨ρ, c, hv, fun i => ?_⟩
  obtain ⟨j, ⟨s, t, hj⟩, he⟩ := MovieStep.IsSweptOut.carriesDots (step := .relabel M) hw trivial
    GaussianInt zero_lt_one subset_rfl T.slice_zero T.slice_one hρ i
  obtain rfl : j = i := by
    obtain ⟨k, hk⟩ := exists_forall_mem_range L isPreconnected_univ ⟨0, trivial⟩
      (f := fun u => (hj.somePath u).1) (by fun_prop) fun u _ => (hj.somePath_mem u).1.1
    obtain ⟨a, ha⟩ := hk 0 trivial
    obtain ⟨b, hb⟩ := hk 1 trivial
    rw [Path.source] at ha
    rw [Path.target] at hb
    exact (L.injective hb).1.symm.trans (L.injective ha).1
  exact he

variable {X Y : Σ P : Diagram.PD, P.Orientation} {F : Frame X} {G : Frame Y}
  {E : LinkCobordism F.link G.link} {s : MovieStep X Y}

section track

variable {Φ : ℝ → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) F.n}
  {e : Fin F.n ≃ Fin G.n}

/-- **A moving family is a track.** -/
theorem IsTrace.isTrack (h : IsTrace F G E Φ e) : E.IsTrack :=
  LinkCobordism.isTrack_of_levels h.1 h.2.2.2

include hκ in
/-- A moving family with a value that takes each variable to a linked one pulls back along the graph
of its bijection of components. -/
theorem IsTrace.isPruned (h : IsTrace F G E Φ e)
    {φ : Canon.LinkCobordism.drawnBracket F.drawnDiagram ⟶
      Canon.LinkCobordism.drawnBracket G.drawnDiagram} {c : GaussianInt}
    (hv : E.toSlab.IsDisorientedValue F.toDrawing G.toDrawing
      ((κ F.drawnDiagram).liftClass (κ G.drawnDiagram) (c • gaussianClass φ)))
    (hφ : E.toSlab.CarriesDots 0 1 GaussianInt F.drawnDiagram G.drawnDiagram
      (formalChains GaussianInt φ)) :
    IsPruned κ F G E := by
  refine ⟨_, h.isLabelledBy, ?_, ?_⟩
  · rw [h.eulerCharacteristic_eq]
    simp [SaddleGraph.euler, SaddleGraph.ofMap]
    exact_mod_cast (Fintype.card_eq_zero (α := Empty)).symm
  obtain ⟨φ', c', hv'⟩ := exists_isDisorientedValue_liftClass hκ E.reverse
  obtain ⟨f, hf, -, hbot, htop⟩ := h.isLabelledBy
  refine hasPullback_ofMap h.isTrack.isotopicB_stack_reverse hv hv' e.symm fun j => ?_
  obtain ⟨j', ⟨a, b, hab⟩, he⟩ := hφ (e.symm j)
  suffices j' = j by subst this; exact he
  let γ : C(unitInterval, E.surface) :=
    ⟨fun u => ⟨hab.somePath u, (hab.somePath_mem u).1⟩, by fun_prop⟩
  have hconst : f (γ 0) = f (γ 1) :=
    (hf.comp_continuous γ.continuous).apply_eq_of_preconnectedSpace 0 1
  have h0' := hbot (γ 0) (e.symm j) (2 * Real.pi * a) (hab.somePath.source :)
  have h1' := htop (γ 1) j' (2 * Real.pi * b) (hab.somePath.target :)
  have := congrArg (Quot.lift (Sum.elim id Empty.elim)
    fun _ _ hh => absurd hh (Multiset.notMem_zero _)) (h0'.symm.trans (hconst.trans h1'))
  exact (e.symm.injective this).symm

end track

include hκ in
/-- **An isotopy of the plane is pruned.** -/
theorem IsIsotopyStep.isPruned (h : IsIsotopyStep F G E s) : IsPruned κ F G E := by
  obtain ⟨M, hw, -⟩ := h.exists_relabelling
  obtain ⟨Φ, e, htr, -⟩ := h
  obtain ⟨ρ, c, hρ, hv⟩ := MovieStep.IsSweptOut.exists_isDisorientedValue_liftClass
    (step := .relabel M) hκ hw (.refl E.toSlab)
  exact htr.isPruned hκ hv (MovieStep.IsSweptOut.carriesDots (step := .relabel M) hw trivial
    GaussianInt zero_lt_one subset_rfl E.toSlab.slice_zero E.toSlab.slice_one hρ)

include hκ in
/-- **A Reidemeister move is pruned.** -/
theorem IsReidemeisterStep.isPruned (h : IsReidemeisterStep F G E s) : IsPruned κ F G E := by
  obtain ⟨D, D', step, V, V', hiso, hw⟩ : ∃ (D D' : Canon.LinkDiagram)
      (step : Canon.LinkHomology.MovieStep D D') (V : D.Drawing F.link.toPeriodOne)
      (V' : D'.Drawing G.link.toPeriodOne),
      step.IsIsotopyStep ∧ step.IsSweptOut E.toSlab 0 1 V V' := by
    obtain ⟨c, r, D, D', m, e, hpiece, hdrawn, -⟩ := h.exists_sweptOut
    rcases hdrawn with ⟨V, V', hm, -⟩ | ⟨V, V', hm, -⟩
    exacts [⟨D, D', .move m, V, V', trivial, c, r, hpiece, hm⟩,
      ⟨D', D, .unmove m, V, V', trivial, c, r, hpiece, hm⟩]
  obtain ⟨Φ, e, _, _, _, _, htr, -⟩ := h
  obtain ⟨pre, hpre⟩ := F.toDrawing.exists_isMatched V
  obtain ⟨post, hpost⟩ := V'.exists_isMatched G.toDrawing
  obtain ⟨φ₀, c₀, hv₀, hφ₀⟩ := exists_value_of_isMatched hκ F.link pre hpre
  obtain ⟨χ, c₁, hχ, hv₁⟩ := hw.exists_isDisorientedValue_liftClass hκ (.refl E.toSlab)
  obtain ⟨φ₂, c₂, hv₂, hφ₂⟩ := exists_value_of_isMatched hκ G.link post hpost
  have hv := ((isDisorientedValue_stack hv₀ (isDisorientedValue_stack hv₁ hv₂)).of_isotopic
    (isIsotopicRelBoundary_toSlab
      (LinkCobordism.isotopic_cylinder_stack
        (E.stack (LinkCobordism.cylinder G.link))))).of_isotopic
    (isIsotopicRelBoundary_toSlab (LinkCobordism.isotopic_stack_cylinder E))
  have hv' : E.toSlab.IsDisorientedValue F.toDrawing G.toDrawing
      ((κ F.drawnDiagram).liftClass (κ G.drawnDiagram)
        ((c₀ * (c₁ * c₂)) • gaussianClass (φ₀ ≫ χ ≫ φ₂))) := by
    rw [gaussianClass_comp, gaussianClass_comp,
      show (c₀ * (c₁ * c₂)) • (gaussianClass φ₀ ≫ gaussianClass χ ≫ gaussianClass φ₂) =
          (c₀ • gaussianClass φ₀) ≫ (c₁ • gaussianClass χ) ≫ (c₂ • gaussianClass φ₂) by
        simp only [Linear.smul_comp, Linear.comp_smul, smul_smul]; congr 1; ring,
      ← FormalComparison.liftClass_comp _ (κ ⟨_, _, V⟩),
      ← FormalComparison.liftClass_comp _ (κ ⟨_, _, V'⟩)]
    exact hv
  refine htr.isPruned hκ hv' fun i => ?_
  obtain ⟨j, hj, he⟩ := hw.carriesDots hiso GaussianInt zero_lt_one subset_rfl
    E.toSlab.slice_zero E.toSlab.slice_one hχ i
  refine ⟨j, hj, ?_⟩
  have h₀ := khovanovDifferential_comp_formalChains (Z := ⟨_, _, F.toDrawing⟩) φ₀
  have h₁ := khovanovDifferential_comp_formalChains (Z := ⟨_, _, V⟩) (W := ⟨_, _, V'⟩) χ
  have h₂ := khovanovDifferential_comp_formalChains (Z := ⟨_, _, V'⟩) φ₂
  have hfin := eqOnHomology_comp_componentAction_X h₀
    (F' := formalChains GaussianInt φ₂ ∘ₗ formalChains GaussianInt χ)
    (by rw [← LinearMap.comp_assoc, h₂, LinearMap.comp_assoc, h₁, LinearMap.comp_assoc])
    (hφ₀ i) (eqOnHomology_comp_componentAction_X h₁ h₂ he (hφ₂ j))
  rwa [formalChains_comp, formalChains_comp]

end Knot

end
