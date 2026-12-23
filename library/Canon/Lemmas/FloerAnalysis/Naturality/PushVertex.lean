/-
The vertices of a system carried along a based diffeomorphism.
-/
import Canon.FloerAnalysis.Naturality.System
import Canon.Lemmas.FloerAnalysis.Naturality.BasedDiffeomorphism
import Canon.Lemmas.FloerAnalysis.Naturality.InducedOnHomology
import Canon.Lemmas.HeegaardFloer.AdmissibleCongr
import Canon.Lemmas.HeegaardFloer.DiagramTransport

/-!
# Vertices carried along a based diffeomorphism

A based diffeomorphism `d` carries a diagram, with the same surface and data, to a diagram of the
second manifold, and every image of the diagram is admissible for the carried structure.  Generic
paths of the diagram are generic for the carried one, so vertices are carried to vertices, the
tautological map being the isomorphism that keeps every generator; the tautological map to any
other image is that of the identity after this one.

## Main definitions

* `FloerAnalysis.FloerVertex.push`: the carried vertex.
* `FloerAnalysis.FloerVertex.pushEquiv`: the isomorphism of the groups.

## Main results

* `FloerAnalysis.IsImageDiagram.isAdmissibleFor`: every image is admissible.
* `FloerAnalysis.FloerVertex.isTautologicalMap_pushEquiv`: the isomorphism is tautological.
* `FloerAnalysis.IsTautologicalMap.comp_pushEquiv`: the composition.
-/

open scoped Manifold ContDiff Polynomial
open Set HeegaardFloer Topology

noncomputable section

namespace FloerAnalysis

variable {X X' : BasedThreeManifold} (d : BasedDiffeomorphism X X')

/-- The diagram carried by a based diffeomorphism. -/
abbrev carriedDiagram (D : AnalyticDiagram X.orientation) : AnalyticDiagram X'.orientation :=
  pushforwardDiagram D d.toDiffeomorph d.preserves

/-- The carried diagram is an image, by the identity of the surface. -/
theorem isImageDiagram_carriedDiagram (D : AnalyticDiagram X.orientation) :
    IsImageDiagram d.toDiffeomorph D (carriedDiagram d D) (Homeomorph.refl D.Surface) :=
  ⟨rfl, rfl, rfl, rfl, congrArg range (funext fun _ => (range_comp _ _).symm),
    congrArg range (funext fun _ => (range_comp _ _).symm), rfl⟩

/-- The identity intertwines a path with itself. -/
theorem intertwinesPaths_id {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {n : ℕ} (J : ℝ → ∀ x : SymmetricProductSpace S n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x) :
    IntertwinesPaths id J J := by
  refine ⟨id, fun x => (carries_id_iff x x).2 rfl, fun r _ x v => ?_⟩
  erw [mfderiv_id]
  rfl

/-- A path is carried to itself. -/
theorem isTransport_carriedDiagram (D : AnalyticDiagram X.orientation) (J : D.StructurePath) :
    IsTransport d.toDiffeomorph D J (carriedDiagram d D) J (Homeomorph.refl D.Surface) :=
  ⟨isImageDiagram_carriedDiagram d D, mdifferentiable_id, mdifferentiable_id,
    intertwinesPaths_id J⟩

variable {d} {D : AnalyticDiagram X.orientation}

/-- The images of the carried diagram under `e` are those of the diagram under `e ∘ d`. -/
theorem isImageDiagram_carriedDiagram_iff {X'' : BasedThreeManifold}
    {e : BasedDiffeomorphism X' X''} {D'' : AnalyticDiagram X''.orientation}
    {h : D.Surface ≃ₜ D''.Surface} :
    IsImageDiagram e.toDiffeomorph (carriedDiagram d D) D'' h ↔
      IsImageDiagram (e.comp d).toDiffeomorph D D'' h := by
  have hA : ∀ A : Set X.carrier, e.toDiffeomorph '' (d.toDiffeomorph '' A) =
      (e.comp d).toDiffeomorph '' A := fun A => image_image _ _ _
  have key : ∀ α : Fin (D.genus + 1 - 1) → Circle → D.Surface,
      (range fun i => e.toDiffeomorph '' range (d.toDiffeomorph ∘ D.inclusion ∘ α i)) =
        range fun i => (e.comp d).toDiffeomorph '' range (D.inclusion ∘ α i) := fun α =>
    congrArg range (funext fun i => by rw [range_comp d.toDiffeomorph, hA])
  constructor
  · rintro ⟨g, l, u, c, a, b, z⟩
    exact ⟨g, (hA _).symm.trans l, (hA _).symm.trans u, c, (key D.lower).symm.trans a,
      (key D.upper).symm.trans b, z⟩
  · rintro ⟨g, l, u, c, a, b, z⟩
    exact ⟨g, (hA _).trans l, (hA _).trans u, c, (key D.lower).trans a, (key D.upper).trans b, z⟩

variable {D' : AnalyticDiagram X'.orientation} {h : D.Surface ≃ₜ D'.Surface}

/-- **Every image of an admissible diagram is admissible for the image structure.** -/
theorem IsImageDiagram.isAdmissibleFor (hh : IsImageDiagram d.toDiffeomorph D D' h) {f : Flavour}
    {s : X.SpinClass} {s' : X'.SpinClass} (hs : d.PushesForward s s')
    (hD : D.IsAdmissibleFor f s) : D'.IsAdmissibleFor f s' := by
  have hC := isAdmissibleFor_pushforwardDiagram hD d.toDiffeomorph d.preserves hs
  obtain ⟨g, l, u, c, a, b, z⟩ := hh
  have hz : D'.inclusion D'.basepoint = (carriedDiagram d D).inclusion D.basepoint :=
    z ▸ congrFun c D.basepoint
  have P := (carriedDiagram d D).isDiagram.isPointed
  have P' := D'.isDiagram.isPointed
  obtain ⟨τ, hτ⟩ := exists_equiv_of_circles P.lower_disjoint P'.lower_disjoint
    (a.symm.trans (congrArg range (funext fun _ => (range_comp _ _).symm)))
  obtain ⟨σ, hσ⟩ := exists_equiv_of_circles P.upper_disjoint P'.upper_disjoint
    (b.symm.trans (congrArg range (funext fun _ => (range_comp _ _).symm)))
  unfold AnalyticDiagram.IsAdmissibleFor at hC ⊢
  rw [← l, ← u, hz]
  exact ⟨fun hl => (hC.1 hl).congr_range P.lower_isEmbedding P'.lower_isEmbedding
      P.upper_isEmbedding P'.upper_isEmbedding hτ hσ,
    fun hl => (hC.2 hl).congr_range P.lower_isEmbedding P'.lower_isEmbedding
      P.upper_isEmbedding P'.upper_isEmbedding hτ hσ⟩

namespace FloerVertex

variable {f : Flavour} {s : X.SpinClass} {s' : X'.SpinClass}

/-- The vertex carried by a based diffeomorphism: the carried diagram with the same path. -/
def push (n : FloerVertex X f s) (d : BasedDiffeomorphism X X') (hs : d.PushesForward s s') :
    FloerVertex X' f s' where
  diagram := carriedDiagram d n.diagram
  path := n.path
  inclusion_basepoint :=
    (congrArg d.toDiffeomorph n.inclusion_basepoint).trans d.map_basepoint
  isAdmissible :=
    isAdmissibleFor_pushforwardDiagram n.isAdmissible d.toDiffeomorph d.preserves hs
  mem_generic := n.mem_generic

variable (n : FloerVertex X f s) {d : BasedDiffeomorphism X X'} (hs : d.PushesForward s s')

include hs in
/-- The generators of the carried vertex are those of the vertex. -/
theorem spinGenerators_push :
    n.diagram.spinGenerators s = (carriedDiagram d n.diagram).spinGenerators s' :=
  (spinGenerators_pushforwardDiagram n.diagram d.toDiffeomorph d.preserves hs).symm

/-- The isomorphism of Floer groups that keeps every generator. -/
def pushEquiv : n.floerGroup ≃ₗ[(ZMod 2)[X]] (n.push d hs).floerGroup :=
  homologyCongr n.diagram n.path f
    (A' := (carriedDiagram d n.diagram).spinGenerators s') (n.spinGenerators_push hs)

/-- The isomorphism is the tautological map to the carried vertex. -/
theorem isTautologicalMap_pushEquiv :
    IsTautologicalMap d f s s' n.diagram n.path (n.push d hs).diagram (n.push d hs).path
      (n.pushEquiv hs).toLinearMap :=
  ⟨hs, Homeomorph.refl n.diagram.Surface, isTransport_carriedDiagram d n.diagram n.path,
    inducesOnHomology_homologyCongr n.diagram n.path f
      (A' := (carriedDiagram d n.diagram).spinGenerators s') (n.spinGenerators_push hs)⟩

/-- The carried vertex is an image. -/
theorem isImage_push : n.IsImage d (n.push d hs) :=
  ⟨Homeomorph.refl n.diagram.Surface, isTransport_carriedDiagram d n.diagram n.path⟩

variable {n} {X'' : BasedThreeManifold} {s'' : X''.SpinClass} {e : BasedDiffeomorphism X' X''}
  {n'' : FloerVertex X'' f s''}

/-- The images of the carried vertex under `e` are those of the vertex under `e ∘ d`. -/
theorem isImage_push_iff : (n.push d hs).IsImage e n'' ↔ n.IsImage (e.comp d) n'' :=
  exists_congr fun _ => and_congr isImageDiagram_carriedDiagram_iff Iff.rfl

end FloerVertex

variable {f : Flavour} {s : X.SpinClass} {s' : X'.SpinClass}
   {n : FloerVertex X f s} {n' : FloerVertex X' f s'}

/-- Tautological maps between two diagrams under one diffeomorphism agree. -/
theorem IsTautologicalMap.unique {J : D.StructurePath} {J' : D'.StructurePath}
    {m m' : D.homology J f (D.spinGenerators s) →ₗ[(ZMod 2)[X]]
      D'.homology J' f (D'.spinGenerators s')}
    (hm : IsTautologicalMap d f s s' D J D' J' m) (hm' : IsTautologicalMap d f s s' D J D' J' m') :
    m = m' := by
  obtain ⟨-, h, hh, hi⟩ := hm
  obtain ⟨-, k, hk, hi'⟩ := hm'
  obtain rfl : h = k := Homeomorph.ext fun p =>
    D'.isDiagram.complexStructure.isEmbedding.injective
      ((congrFun hh.1.2.2.2.1 p).trans (congrFun hk.1.2.2.2.1 p).symm)
  exact hi.unique hi'

/-- **A tautological map of `e` after the isomorphism to the carried vertex is the tautological
map of `e ∘ d`.** -/
theorem IsTautologicalMap.comp_pushEquiv {X'' : BasedThreeManifold} {s'' : X''.SpinClass}
    {e : BasedDiffeomorphism X' X''} {n'' : FloerVertex X'' f s''} (hs : d.PushesForward s s')
    {m₁ : (n.push d hs).floerGroup →ₗ[(ZMod 2)[X]] n''.floerGroup}
    (hm₁ : IsTautologicalMap e f s' s'' (n.push d hs).diagram (n.push d hs).path n''.diagram
      n''.path m₁) :
    IsTautologicalMap (e.comp d) f s s'' n.diagram n.path n''.diagram n''.path
      (m₁ ∘ₗ (n.pushEquiv hs).toLinearMap) := by
  obtain ⟨hs'', k, ⟨hI, h1, h2, h3⟩, hi₁⟩ := hm₁
  refine ⟨hs.comp hs'', k, ⟨isImageDiagram_carriedDiagram_iff.1 hI, h1, h2, h3⟩, ?_⟩
  have hc := hi₁.comp (inducesOnHomology_homologyCongr n.diagram n.path f
    (A' := (carriedDiagram d n.diagram).spinGenerators s') (n.spinGenerators_push hs))
  have e' := levelMap_comp_carriesId n.diagram
    (A' := (carriedDiagram d n.diagram).spinGenerators s') (n.spinGenerators_push hs) f.levels
    (pointCoefficient fun (x : (carriedDiagram d n.diagram).spinGenerators s')
      (y : n''.diagram.spinGenerators s'') => Carries k x.1.1 y.1.1)
  erw [e'] at hc
  exact hc

end FloerAnalysis

end
