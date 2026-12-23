/-
The data of the elementary moves carried along a based diffeomorphism.
-/
import Canon.FloerAnalysis.Naturality.TriangleStep
import Canon.Lemmas.FloerAnalysis.Naturality.PushVertex
import Canon.Lemmas.Manifold.ChartTransport

/-!
# Data of moves carried along a diffeomorphism

A based diffeomorphism carries the data of the elementary moves to data on the carried diagrams,
with the same surfaces, circles, paths and families: admissible triples go to admissible triples,
data of triangle steps and of stabilisations to such data, stretched stabilisations to stretched
stabilisations and generic deformations to generic deformations.

## Main definitions

* `FloerAnalysis.UpperTriangleStep.push`, `FloerAnalysis.LowerTriangleStep.push`: carried steps.
* `FloerAnalysis.StabilisationDatum.push`: the carried datum.

## Main results

* `FloerAnalysis.HasRestriction.push`: structures on the four-manifolds of triples.
* `FloerAnalysis.IsStretchedStabilisation.push`, `FloerAnalysis.IsLongNeck.push`: stretched
  stabilisations with long necks.
* `FloerAnalysis.IsJoinedByDeformation.push`: deformations.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer Topology

noncomputable section

namespace FloerAnalysis

variable {X X' : BasedThreeManifold} {d : BasedDiffeomorphism X X'} {f : Flavour}
  {s : X.SpinClass} {s' : X'.SpinClass} {D D' : AnalyticDiagram X.orientation}
  {J : D.StructurePath} {J' : D'.StructurePath}

/-- Triangle data on the carried diagram. -/
def TripleData.push (σ : TripleData D) (d : BasedDiffeomorphism X X') :
    TripleData (carriedDiagram d D) where
  third := σ.third
  isTripleDiagram := σ.isTripleDiagram
  transverse_lower := σ.transverse_lower
  transverse_upper := σ.transverse_upper
  no_triple_point := σ.no_triple_point
  marked := σ.marked
  basepoint_mem := σ.basepoint_mem
  nearDiagonal := σ.nearDiagonal
  metric := σ.metric
  exists_isNearlySymmetric := σ.exists_isNearlySymmetric
  meetsEveryRegion := σ.meetsEveryRegion
  disjoint_closure := σ.disjoint_closure

/-- A `Spin^c` structure on the four-manifold of a triple has carried restrictions. -/
theorem HasRestriction.push {a b c a' b' : Fin (D.genus + 1 - 1) → Circle → D.Surface}
    {K : CharacteristicVector a b c D.basepoint} (h : HasRestriction K a' b' s)
    (hs : d.PushesForward s s') : HasRestriction (D := carriedDiagram d D) K a' b' s' :=
  fun P k hP hk => h (P ∘ d.toDiffeomorph) k (isPeriodicDomain_comp_diffeomorph d.toDiffeomorph hP)
    (HasChernPairing.of_image d.toDiffeomorph d.preserves hs hk)

/-- A step of the upper circles, carried. -/
def UpperTriangleStep.push (σ : UpperTriangleStep f s D J D' J') (hs : d.PushesForward s s') :
    UpperTriangleStep f s' (carriedDiagram d D) J (carriedDiagram d D') J' where
  toTripleData := σ.toTripleData.push d
  surfaceEquiv := σ.surfaceEquiv
  holomorphic := σ.holomorphic
  bodies_eq := ⟨congrArg (d.toDiffeomorph '' ·) σ.bodies_eq.1,
    congrArg (d.toDiffeomorph '' ·) σ.bodies_eq.2⟩
  inclusion_eq := ⟨congrArg (d.toDiffeomorph ∘ ·) σ.inclusion_eq.1, σ.inclusion_eq.2⟩
  lower_eq := σ.lower_eq
  upper_eq := σ.upper_eq
  isEquivalent := σ.isEquivalent
  isAdmissible := σ.isAdmissible.imp fun _ h => ⟨h.1.push hs, h.2.1.push hs, h.2.2⟩
  output := σ.output
  intertwines := σ.intertwines
  isNearlySymmetric := σ.isNearlySymmetric

/-- A step of the lower circles, carried. -/
def LowerTriangleStep.push (σ : LowerTriangleStep f s D J D' J') (hs : d.PushesForward s s') :
    LowerTriangleStep f s' (carriedDiagram d D) J (carriedDiagram d D') J' where
  toTripleData := σ.toTripleData.push d
  surfaceEquiv := σ.surfaceEquiv
  holomorphic := σ.holomorphic
  bodies_eq := ⟨congrArg (d.toDiffeomorph '' ·) σ.bodies_eq.1,
    congrArg (d.toDiffeomorph '' ·) σ.bodies_eq.2⟩
  inclusion_eq := ⟨congrArg (d.toDiffeomorph ∘ ·) σ.inclusion_eq.1, σ.inclusion_eq.2⟩
  lower_eq := σ.lower_eq
  upper_eq := σ.upper_eq
  isEquivalent := σ.isEquivalent
  isAdmissible := σ.isAdmissible.imp fun _ h => ⟨h.1.push hs, h.2.1.push hs, h.2.2⟩
  output := σ.output
  intertwines := σ.intertwines
  isNearlySymmetric := σ.isNearlySymmetric

/-- The datum of stabilisation on the carried diagram. -/
def StabilisationDatum.push (K : StabilisationDatum D J) (d : BasedDiffeomorphism X X') :
    StabilisationDatum (carriedDiagram d D) J where
  chart := K.chart
  chart_mem := K.chart_mem
  closedBall_subset := K.closedBall_subset
  disjoint_disc := K.disjoint_disc
  mem_nearDiagonal := K.mem_nearDiagonal
  Torus := K.Torus
  isOfType := K.isOfType
  lowerCircle := K.lowerCircle
  upperCircle := K.upperCircle
  isSmoothEmbedding_lowerCircle := K.isSmoothEmbedding_lowerCircle
  isSmoothEmbedding_upperCircle := K.isSmoothEmbedding_upperCircle
  crossing := K.crossing
  inter_eq := K.inter_eq
  positive := K.positive
  torusChart := K.torusChart
  torusChart_mem := K.torusChart_mem
  closedBall_subset_torusChart := K.closedBall_subset_torusChart
  disjoint_torusDisc := K.disjoint_torusDisc
  interp := K.interp
  contMDiffOn_interp := K.contMDiffOn_interp
  isNearlySymmetric_interp := K.isNearlySymmetric_interp
  interp_of_one_le := K.interp_of_one_le
  interp_of_le_half := K.interp_of_le_half
  ConnectedSum := K.ConnectedSum
  sumTopology := K.sumTopology
  sumChartedSpace := K.sumChartedSpace
  sumRiemannSurface := K.sumRiemannSurface
  nonemptyConnectedSum := K.nonemptyConnectedSum
  oldPart := K.oldPart
  newPart := K.newPart
  isPlumbing := K.isPlumbing
  path := K.path
  isJoinedPath := K.isJoinedPath

/-- A point in general position stays in general position for the carried structure. -/
theorem StabilisationDatum.IsGeneralPosition.push {K : StabilisationDatum D J}
    (h : K.IsGeneralPosition s) (hs : d.PushesForward s s') :
    (K.push d).IsGeneralPosition s' := by
  have e := spinGenerators_pushforwardDiagram D d.toDiffeomorph d.preserves hs
  intro x y
  exact h ⟨x.1, e.le x.2⟩ ⟨y.1, e.le y.2⟩

/-- A placed connected sum is carried to one placed by the same biholomorphism. -/
theorem StabilisationDatum.IsPlacedBy.push {K : StabilisationDatum D J}
    {ε : Set.Ioo (0 : ℝ) (1 / 4)} {h : K.ConnectedSum ε ≃ₜ D'.Surface}
    (hh : K.IsPlacedBy ε D' J' h) : (K.push d).IsPlacedBy ε (carriedDiagram d D') J' h := by
  obtain ⟨h1, h2, h3, hl, hu, hb, c, hc, hball, hmeet, heq, hin, hlb, hub⟩ := hh
  have hinj : Function.Injective (d.toDiffeomorph : X.carrier → X'.carrier) :=
    d.toDiffeomorph.injective
  have himg : (Manifold.chartMap d.toDiffeomorph.toHomeomorph c).symm '' Metric.closedBall 0 1 =
      d.toDiffeomorph '' (c.symm '' Metric.closedBall 0 1) := by
    rw [image_image]
    rfl
  refine ⟨h1, h2, h3, hl, hu, hb, Manifold.chartMap d.toDiffeomorph.toHomeomorph c,
    Manifold.chartMap_mem_maximalAtlas (I := 𝓡 3) d.toDiffeomorph le_rfl hc,
    (Manifold.chartMap_target d.toDiffeomorph.toHomeomorph c).symm ▸ hball, ?_,
    fun x hx => congrArg d.toDiffeomorph (heq x hx),
    fun q hq => himg.symm ▸ mem_image_of_mem _ (hin q hq), ?_, ?_⟩
  · rw [himg]
    show _ ∩ range (d.toDiffeomorph ∘ D.inclusion) = d.toDiffeomorph ∘ D.inclusion '' _
    rw [range_comp, ← image_inter hinj, hmeet, ← image_comp]
    rfl
  · rw [himg]
    show d.toDiffeomorph '' _ \ _ = d.toDiffeomorph '' _ \ _
    rw [← image_sdiff hinj, ← image_sdiff hinj, hlb]
  · rw [himg]
    show d.toDiffeomorph '' _ \ _ = d.toDiffeomorph '' _ \ _
    rw [← image_sdiff hinj, ← image_sdiff hinj, hub]

/-- Stretched stabilisations are carried to stretched stabilisations. -/
theorem IsStretchedStabilisation.push {K : StabilisationDatum D J} {ε : ℝ}
    (h : IsStretchedStabilisation K ε D' J') :
    IsStretchedStabilisation (K.push d) ε (carriedDiagram d D') J' := by
  obtain ⟨hg, hε, e, he⟩ := h
  exact ⟨hg, hε, e, he.push⟩

/-- Long necks are carried to long necks. -/
theorem IsLongNeck.push {K : StabilisationDatum D J} {ε : ℝ} (h : IsLongNeck K ε s J')
    (hs : d.PushesForward s s') :
    IsLongNeck (D := carriedDiagram d D) (D' := carriedDiagram d D') (K.push d) ε s' J' := by
  have hD := spinGenerators_pushforwardDiagram D d.toDiffeomorph d.preserves hs
  exact ⟨h.1.push, h.2.1, fun ε' h₀ hle => (h.2.2 ε' h₀ hle).imp fun _ ⟨hη, hid⟩ =>
    ⟨hη, fun x hx y hy => hid x (hD.le hx) y (hD.le hy)⟩⟩

/-- An image under the identity stays one on carried diagrams. -/
theorem IsImageDiagram.carried {h : D.Surface ≃ₜ D'.Surface}
    (hh : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D D' h) :
    IsImageDiagram (Diffeomorph.refl (𝓡 3) X'.carrier ∞) (carriedDiagram d D)
      (carriedDiagram d D') h := by
  obtain ⟨g, l, u, c, a, b, z⟩ := hh
  simp only [Diffeomorph.coe_refl, image_id] at a b l u
  have key : ∀ {α : Fin (D.genus + 1 - 1) → Circle → D.Surface}
      {α' : Fin (D'.genus + 1 - 1) → Circle → D'.Surface},
      (range fun i => range (D.inclusion ∘ α i)) = (range fun i => range (D'.inclusion ∘ α' i)) →
      (range fun i => (Diffeomorph.refl (𝓡 3) X'.carrier ∞) ''
        range (d.toDiffeomorph ∘ D.inclusion ∘ α i)) =
        range fun i => range (d.toDiffeomorph ∘ D'.inclusion ∘ α' i) := by
    intro α α' e
    have := congrArg (fun T => (d.toDiffeomorph '' ·) '' T) e
    simp only [← range_comp, Function.comp_def] at this
    simpa [← range_comp, Function.comp_def] using this
  exact ⟨g, (image_id _).trans (congrArg (d.toDiffeomorph '' ·) l),
    (image_id _).trans (congrArg (d.toDiffeomorph '' ·) u),
    congrArg (d.toDiffeomorph ∘ ·) c, key a, key b, z⟩

/-- Deformations of analytic data are carried to deformations. -/
theorem IsDeformationFamily.push {T : ℝ} {E : ℝ → AnalyticDiagram X.orientation}
    {F : ∀ t, D.SymProduct → (E t).SymProduct} {F' : D.SymProduct → D'.SymProduct}
    {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}
    {U : ∀ t, Set (EndomorphismField 𝓘(ℝ, Fin ((E t).genus + 1 - 1) → ℂ) (E t).SymProduct)}
    (h : IsDeformationFamily D J D' J' T E U F F' K) :
    IsDeformationFamily (carriedDiagram d D) J (carriedDiagram d D') J' T
      (fun t => carriedDiagram d (E t)) U F F' K := by
  obtain ⟨hK, hlo, hhi, k, hk, hF, hcont, hN⟩ := h
  refine ⟨hK, fun t ht => ⟨?_, (hlo t ht).2⟩, fun t ht => ⟨?_, (hhi t ht).2⟩, k, fun t => ?_, hF,
    ?_, hN⟩
  · exact congrArg (fun c : (C : AnalyticDiagram X.orientation) × (D.SymProduct → C.SymProduct) =>
      (⟨carriedDiagram d c.1, c.2⟩ :
        (C : AnalyticDiagram X'.orientation) × (D.SymProduct → C.SymProduct))) (hlo t ht).1
  · exact congrArg (fun c : (C : AnalyticDiagram X.orientation) × (D.SymProduct → C.SymProduct) =>
      (⟨carriedDiagram d c.1, c.2⟩ :
        (C : AnalyticDiagram X'.orientation) × (D.SymProduct → C.SymProduct))) (hhi t ht).1
  · obtain ⟨e, he, hI⟩ := hk t
    exact ⟨e, he, hI.carried⟩
  · have h1 := (d.toDiffeomorph.contMDiff.continuous_tangentMap (by simp)).comp hcont
    refine h1.congr fun p => ?_
    obtain ⟨e, he, hI⟩ := hk p.1
    set q := p.2.1
    have hq : (E p.1).inclusion (k p.1 q) = D.inclusion q := he ▸ congrFun hI.2.2.2.1 q
    show (⟨d.toDiffeomorph (D.inclusion q), mfderiv (𝓡 3) (𝓡 3) d.toDiffeomorph (D.inclusion q) _⟩ :
        TangentBundle (𝓡 3) X'.carrier) = ⟨d.toDiffeomorph (D.inclusion q), _⟩
    congr 1
    show _ = mfderiv 𝓘(ℝ, ℂ) (𝓡 3) (d.toDiffeomorph ∘ (E p.1).inclusion) (k p.1 q) _
    erw [mfderiv_comp_apply (k p.1 q) (d.toDiffeomorph.mdifferentiable (by simp) _)
      ((E p.1).isDiagram.complexStructure.contMDiff.mdifferentiable (by simp) _), hq]
    rfl

/-- **Generic deformations are carried to generic deformations.** -/
theorem IsGenericDeformation.push {T : ℝ} {E : ℝ → AnalyticDiagram X.orientation}
    {F : ∀ t, D.SymProduct → (E t).SymProduct} {F' : D.SymProduct → D'.SymProduct}
    {K : StripFamily 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) D.SymProduct}
    (h : IsGenericDeformation D J D' J' T E F F' K) :
    IsGenericDeformation (carriedDiagram d D) J (carriedDiagram d D') J' T
      (fun t => carriedDiagram d (E t)) F F' K :=
  ⟨h.1.imp fun _ hU => ⟨hU.1, hU.2.push⟩, h.2⟩

/-- Diagrams joined by a deformation are carried to such diagrams. -/
theorem IsJoinedByDeformation.push (h : IsJoinedByDeformation D J D' J') :
    IsJoinedByDeformation (carriedDiagram d D) J (carriedDiagram d D') J' := by
  obtain ⟨T, E, F, F', K, hK⟩ := h
  exact ⟨T, fun t => carriedDiagram d (E t), F, F', K, hK.push⟩

end FloerAnalysis

end
