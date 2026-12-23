/-
The elementary moves and their composites carried along a based diffeomorphism.
-/
import Canon.Lemmas.FloerAnalysis.Naturality.CarriedData
import Canon.Lemmas.FloerAnalysis.Naturality.CountedMaps

/-!
# Moves carried along a diffeomorphism

A based diffeomorphism carries every edge of the system of a based manifold to one of the same
kind, whose map is the carried map, as the coefficients on the carried diagrams are those on the
diagrams.  So composites along paths of edges are carried to such composites.

## Main definitions

* `FloerAnalysis.FloerVertex.pushMap`, `FloerAnalysis.FloerVertex.pushIso`: carried maps.

## Main results

* `FloerAnalysis.ElementaryMove.exists_push`: edges.
* `FloerAnalysis.IsMoveComposite.push`: composites.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer Topology

noncomputable section

namespace FloerAnalysis

variable {X X' : BasedThreeManifold}

variable {d : BasedDiffeomorphism X X'}

/-- An image under a self-map is carried to an image under the conjugate map. -/
theorem IsImageDiagram.conj {φ : BasedDiffeomorphism X X} {D D' : AnalyticDiagram X.orientation}
    {h : D.Surface ≃ₜ D'.Surface} (hh : IsImageDiagram φ.toDiffeomorph D D' h) :
    IsImageDiagram (d.comp (φ.comp d.inv)).toDiffeomorph (carriedDiagram d D)
      (carriedDiagram d D') h := by
  obtain ⟨g, l, u, c, a, b, z⟩ := hh
  have hψ : ∀ p, (d.comp (φ.comp d.inv)).toDiffeomorph (d.toDiffeomorph p) =
      d.toDiffeomorph (φ.toDiffeomorph p) := fun p =>
    congrArg (fun x => d.toDiffeomorph (φ.toDiffeomorph x)) (d.inv_apply_apply p)
  have himg : ∀ A : Set X.carrier,
      (d.comp (φ.comp d.inv)).toDiffeomorph '' (d.toDiffeomorph '' A) =
        d.toDiffeomorph '' (φ.toDiffeomorph '' A) := fun A => by
    rw [image_image, image_image]
    exact image_congr fun p _ => hψ p
  have key : ∀ {α : Fin (D.genus + 1 - 1) → Circle → D.Surface}
      {α' : Fin (D'.genus + 1 - 1) → Circle → D'.Surface},
      (range fun i => φ.toDiffeomorph '' range (D.inclusion ∘ α i)) =
          (range fun i => range (D'.inclusion ∘ α' i)) →
      (range fun i => (d.comp (φ.comp d.inv)).toDiffeomorph ''
          range (d.toDiffeomorph ∘ D.inclusion ∘ α i)) =
        range fun i => range (d.toDiffeomorph ∘ D'.inclusion ∘ α' i) := by
    intro α α' e
    have e' := congrArg (fun T => (d.toDiffeomorph '' ·) '' T) e
    simp only [← range_comp, Function.comp_def] at e'
    simp only [range_comp d.toDiffeomorph, himg]
    simpa only [← range_comp, Function.comp_def] using e'
  exact ⟨g, (himg _).trans (congrArg (d.toDiffeomorph '' ·) l),
    (himg _).trans (congrArg (d.toDiffeomorph '' ·) u),
    funext fun p => (congrArg d.toDiffeomorph (congrFun c p)).trans (hψ _).symm,
    key a, key b, z⟩

variable {f : Flavour} {s : X.SpinClass} {s' : X'.SpinClass}

namespace FloerVertex

variable (hs : d.PushesForward s s') {n n' : FloerVertex X f s}

/-- A map of Floer groups read on the carried vertices. -/
def pushMap (m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup) :
    (n.push d hs).floerGroup →ₗ[(ZMod 2)[X]] (n'.push d hs).floerGroup :=
  (n'.pushEquiv hs).toLinearMap ∘ₗ m ∘ₗ (n.pushEquiv hs).symm.toLinearMap

/-- An isomorphism of Floer groups read on the carried vertices. -/
def pushIso (m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) :
    (n.push d hs).floerGroup ≃ₗ[(ZMod 2)[X]] (n'.push d hs).floerGroup :=
  (n.pushEquiv hs).symm.trans (m.trans (n'.pushEquiv hs))

/-- The carried isomorphism after the isomorphism to the carried vertex. -/
theorem pushIso_pushEquiv (m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup) (x : n.floerGroup) :
    pushIso hs m (n.pushEquiv hs x) = n'.pushEquiv hs (m x) := by
  simp [pushIso]

/-- The carried map of a map given by coefficients is given by the same coefficients. -/
theorem inducesOnHomology_pushMap {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}
    {c : n.diagram.spinGenerators s → n'.diagram.spinGenerators s → ℤ → ZMod 2}
    (hm : InducesOnHomology (levelMap c f.levels) m)
    (c₂ : (carriedDiagram d n.diagram).spinGenerators s' →
      (carriedDiagram d n'.diagram).spinGenerators s' → ℤ → ZMod 2)
    (hc : ∀ x y k, c₂ ⟨x.1, n.spinGenerators_push hs ▸ x.2⟩
      ⟨y.1, n'.spinGenerators_push hs ▸ y.2⟩ k = c x y k) :
    InducesOnHomology (levelMap c₂ f.levels) (pushMap hs m) :=
  InducesOnHomology.congr_sets n.diagram n.path f (D' := n'.diagram) (J' := n'.path)
    (B := (carriedDiagram d n.diagram).spinGenerators s')
    (B' := (carriedDiagram d n'.diagram).spinGenerators s')
    (n.spinGenerators_push hs) (n'.spinGenerators_push hs) hm c₂ hc

end FloerVertex

open FloerVertex

variable {n n' : FloerVertex X f s}

/-- The carried map of a continuation map is the continuation map of the same data. -/
theorem IsContinuationEdgeMap.push (hs : d.PushesForward s s') {D : AnalyticDiagram X.orientation}
    {J J' : D.StructurePath}
    {m : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D.homology J' f (D.spinGenerators s)}
    (hm : IsContinuationEdgeMap D f s J J' m) :
    IsContinuationEdgeMap (carriedDiagram d D) f s' J J'
      ((homologyCongr D J' f (A' := (carriedDiagram d D).spinGenerators s')
          (spinGenerators_pushforwardDiagram D d.toDiffeomorph d.preserves hs).symm).toLinearMap ∘ₗ
        m ∘ₗ (homologyCongr D J f (A' := (carriedDiagram d D).spinGenerators s')
          (spinGenerators_pushforwardDiagram D d.toDiffeomorph d.preserves hs).symm).symm.toLinearMap) := by
  obtain ⟨T, K, hK, hreg, hi⟩ := hm
  rw [continuationChainMap_eq_levelMap] at hi
  refine ⟨T, K, hK, hreg, ?_⟩
  rw [continuationChainMap_eq_levelMap (carriedDiagram d D) f s' K]
  exact InducesOnHomology.congr_sets D J f (D' := D) (J' := J')
    (B := (carriedDiagram d D).spinGenerators s') (B' := (carriedDiagram d D).spinGenerators s')
    _ _ hi _ fun _ _ _ => rfl

/-- The carried map of the map of a stabilisation edge is that of the carried edge. -/
theorem IsStabilisationEdgeMap.push (hs : d.PushesForward s s')
    {K : StabilisationDatum n.diagram n.path} {ε : ℝ} {J' : n'.diagram.StructurePath}
    {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup}
    (hm : IsStabilisationEdgeMap n n' K ε J' m) :
    IsStabilisationEdgeMap (n.push d hs) (n'.push d hs) (K.push d) ε J' (pushMap hs m) := by
  obtain ⟨σ, c, ⟨hg, hε, h, hh, hσ⟩, hc, rfl⟩ := hm
  have e := n'.spinGenerators_push hs
  refine ⟨(homologyCongr n'.diagram J' f
      (A' := (carriedDiagram d n'.diagram).spinGenerators s') e).toLinearMap ∘ₗ σ ∘ₗ
        (n.pushEquiv hs).symm.toLinearMap, _, ⟨hg, hε, h, hh.push, ?_⟩, hc.push hs, ?_⟩
  · exact InducesOnHomology.congr_sets n.diagram n.path f (D' := n'.diagram) (J' := J')
      (B := (carriedDiagram d n.diagram).spinGenerators s')
      (B' := (carriedDiagram d n'.diagram).spinGenerators s')
      (n.spinGenerators_push hs) e hσ _ fun _ _ _ => rfl
  · refine LinearMap.ext fun x => ?_
    exact congrArg (fun y => n'.pushEquiv hs (c y))
      ((homologyCongr n'.diagram J' f
        (A' := (carriedDiagram d n'.diagram).spinGenerators s') e).symm_apply_apply
          (σ ((n.pushEquiv hs).symm x))).symm

/-- **Every edge with its map is carried to an edge with the carried map.** -/
theorem ElementaryMove.exists_push (hs : d.PushesForward s s') (μ : ElementaryMove n n')
    {m : n.floerGroup →ₗ[(ZMod 2)[X]] n'.floerGroup} (hm : μ.IsMap m) :
    ∃ μ' : ElementaryMove (n.push d hs) (n'.push d hs), μ'.IsMap (pushMap hs m) := by
  cases μ with
  | tautological _ _ φ hφ tr =>
    obtain ⟨hss, h, ⟨hI, h1, h2, h3⟩, hi⟩ := hm
    exact ⟨.tautological _ _ (d.comp (φ.comp d.inv)) (hφ.conj d) ⟨h, hI.conj, h1, h2, h3⟩,
      (hs.inv.comp hss).comp hs, h, ⟨hI.conj, h1, h2, h3⟩,
      inducesOnHomology_pushMap hs hi _ fun _ _ _ => rfl⟩
  | continuation _ J hJP =>
    exact ⟨.continuation (n.push d hs) J hJP, IsContinuationEdgeMap.push hs hm⟩
  | deformation _ _ joined =>
    obtain ⟨T, E, F, F', K, hK, hi⟩ := hm
    exact ⟨.deformation _ _ joined.push, T, fun t => carriedDiagram d (E t), F, F', K,
      hK.push, inducesOnHomology_pushMap hs hi _ fun _ _ _ => rfl⟩
  | upper _ _ σ =>
    refine ⟨.upper _ _ (σ.push hs), ?_⟩
    obtain ⟨G, hG, hG', hGm⟩ := hm
    refine ⟨G, hG, hG', fun J hJ => ?_⟩
    obtain ⟨hθ, hall⟩ := hGm J hJ
    refine ⟨hθ, fun θ hθ' T hT => ?_⟩
    obtain ⟨hex, G', h1, h2, h3⟩ := hall θ hθ' T hT
    exact ⟨hex, G', h1, h2, fun K hK =>
      inducesOnHomology_pushMap hs (h3 K hK) _ fun _ _ _ => rfl⟩
  | lower _ _ σ =>
    refine ⟨.lower _ _ (σ.push hs), ?_⟩
    obtain ⟨G, hG, hG', hGm⟩ := hm
    refine ⟨G, hG, hG', fun J hJ => ?_⟩
    obtain ⟨hθ, hall⟩ := hGm J hJ
    refine ⟨hθ, fun θ hθ' T hT => ?_⟩
    obtain ⟨hex, G', h1, h2, h3⟩ := hall θ hθ' T hT
    exact ⟨hex, G', h1, h2, fun K hK =>
      inducesOnHomology_pushMap hs (h3 K hK) _ fun _ _ _ => rfl⟩
  | stabilisation _ _ K hsa hgen ε J' hst hlong =>
    exact ⟨.stabilisation (n.push d hs) (n'.push d hs) (K.push d)
      (isAdmissibleFor_pushforwardDiagram hsa d.toDiffeomorph d.preserves hs) (hgen.push hs) ε J'
      hst.push (hlong.push hs), IsStabilisationEdgeMap.push hs hm⟩
  | destabilisation _ _ K hsa hgen ε J' hst hlong =>
    obtain ⟨e, he, rfl⟩ := hm
    exact ⟨.destabilisation (n'.push d hs) (n.push d hs) (K.push d)
      (isAdmissibleFor_pushforwardDiagram hsa d.toDiffeomorph d.preserves hs) (hgen.push hs) ε J'
      hst.push (hlong.push hs), pushIso hs e, IsStabilisationEdgeMap.push hs he, rfl⟩

/-- **Composites along paths of edges are carried to such composites.** -/
theorem IsMoveComposite.push (hs : d.PushesForward s s')
    {m : n.floerGroup ≃ₗ[(ZMod 2)[X]] n'.floerGroup} (h : IsMoveComposite n n' m) :
    IsMoveComposite (n.push d hs) (n'.push d hs) (pushIso hs m) := by
  induction h with
  | refl n =>
    have e : pushIso hs (LinearEquiv.refl _ n.floerGroup) = LinearEquiv.refl _ _ :=
      LinearEquiv.ext fun x => by simp [pushIso]
    rw [e]
    exact .refl _
  | move μ m hm =>
    obtain ⟨μ', hμ'⟩ := μ.exists_push hs hm
    exact .move μ' _ hμ'
  | @trans n n' n'' m m' _ _ ih ih' =>
    have e : pushIso hs (m.trans m') = (pushIso hs m).trans (pushIso hs m') :=
      LinearEquiv.ext fun x => by simp [pushIso]
    rw [e]
    exact ih.trans ih'

end FloerAnalysis

end
