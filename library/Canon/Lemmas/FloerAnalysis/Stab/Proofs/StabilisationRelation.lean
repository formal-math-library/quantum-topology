/-
Lemmas only: relations of marked diagrams that hold for the model hold for every stabilisation.
-/
import Canon.Lemmas.FloerAnalysis.BP.MoveChain
import Canon.Lemmas.FloerAnalysis.Stab.Proofs.Invariance

/-!
# Relations along stabilisations

A stabilisation at any point is reached from the model at a point of the region of a basepoint by
diffeomorphisms and, across the upper circles, by pairs of handleslides (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, Theorem 10.1).  So an
equivalence relation of marked diagrams that holds for diffeomorphisms, handleslides and these
models holds for every stabilisation.

## Main definitions and results

* `FloerAnalysis.Stab.FollowsSlides Good R`: the relation `R` of the diagrams with the property
  `Good` holds for diffeomorphisms and handleslides.
* `FloerAnalysis.Stab.exists_model`: a model stabilisation at every point.
* `FloerAnalysis.Stab.FollowsSlides.of_isStabilisation`: every stabilisation.

This file contains lemmas and one auxiliary predicate.
-/

open Set FloerAnalysis.BP FloerAnalysis.PointedDiagram
open scoped Manifold ContDiff

namespace FloerAnalysis.Stab

/-- A model stabilisation exists at every point where a stabilisation may be made. -/
theorem exists_model (D : PointedDiagram) (z : Finset D.Surface) {p : D.Surface}
    (hp : p ∉ avoided D z) :
    ∃ (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = Metric.ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
      (z₁ : Finset (ModelSurface c)),
      c.point 0 = p ∧ Disjoint (c.coord 0).source (z : Set D.Surface) ∧
        (z₁ : Set (ModelSurface c)) = oldMap c '' z ∧
        IsStabilisationAt D (z : Set D.Surface) (modelDiagram D c hc hdis)
          (z₁ : Set (ModelSurface c)) p := by
  classical
  obtain ⟨c, hcp, hc, hcO⟩ := exists_coordinates isClosed_avoided.isOpen_compl hp
  have hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w) :=
    Set.disjoint_left.2 fun x hx h => hcO hx (Or.inl h)
  have hcz : Disjoint (c.coord 0).source (z : Set D.Surface) :=
    Set.disjoint_left.2 fun x hx h => hcO hx (Or.inr h)
  refine ⟨c, hc, hdis, z.image (oldMap c), hcp, hcz, Finset.coe_image, ?_⟩
  rw [Finset.coe_image, ← hcp]
  exact isStabilisation_modelDiagram D c hc hdis hcz

/-- The diagrams with the property `Good` are admissible with marks off the circles, stabilisations
and handleslides among such diagrams keep the property, and `R` is an equivalence relation on them
that holds for diffeomorphisms and handleslides. -/
structure FollowsSlides (Good : MarkedDiagram → Prop) (R : MarkedDiagram → MarkedDiagram → Prop) :
    Prop where
  isAdmissible : ∀ {P}, Good P → P.1.IsAdmissible
  notMem : ∀ {P}, Good P → ∀ x ∈ P.2, ∀ i, x ∉ range (P.1.lower i) ∪ range (P.1.upper i)
  of_stabilisation : ∀ {P Q : MarkedDiagram}, Good P →
    P.1.IsStabilisation (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface) → Good Q
  of_handleslide : ∀ {P Q : MarkedDiagram}, Good P → Q.1.IsAdmissible →
    (∀ x ∈ Q.2, ∀ i, x ∉ range (Q.1.lower i) ∪ range (Q.1.upper i)) →
    P.1.IsHandleslide (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface) → Good Q
  symm : ∀ {P Q}, R P Q → R Q P
  trans : ∀ {P Q S}, R P Q → R Q S → R P S
  diffeomorphic : ∀ {P Q : MarkedDiagram}, Good P → Good Q →
    AreDiffeomorphic P.1 (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface) → R P Q
  handleslide : ∀ {P Q : MarkedDiagram}, Good P → Good Q →
    P.1.IsHandleslide (P.2 : Set P.1.Surface) Q.1 (Q.2 : Set Q.1.Surface) → R P Q

variable {Good : MarkedDiagram → Prop} {R : MarkedDiagram → MarkedDiagram → Prop}
  (h : FollowsSlides Good R) {D : PointedDiagram} {z : Finset D.Surface}

include h

/-- **Every stabilisation** is related to the diagram when the models at the points in the regions
of the basepoints are. -/
theorem FollowsSlides.of_isStabilisation (hD : Good ⟨D, z⟩)
    (hmodel : ∀ (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = Metric.ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w))
      (z₁ : Finset (ModelSurface c)), Disjoint (c.coord 0).source (z : Set D.Surface) →
      (∃ m, c.point 0 ∈
        connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m)) →
      (z₁ : Set (ModelSurface c)) = oldMap c '' z → Good ⟨modelDiagram D c hc hdis, z₁⟩ →
        R ⟨D, z⟩ ⟨modelDiagram D c hc hdis, z₁⟩)
    {D' : PointedDiagram} {z' : Finset D'.Surface}
    (hS : D.IsStabilisation (z : Set D.Surface) D' (z' : Set D'.Surface)) :
    R ⟨D, z⟩ ⟨D', z'⟩ := by
  let I : D.Surface → Prop := fun p => ∀ (D' : PointedDiagram) (z' : Finset D'.Surface),
    IsStabilisationAt D (z : Set D.Surface) D' (z' : Set D'.Surface) p → R ⟨D, z⟩ ⟨D', z'⟩
  have hgood : ∀ {D' : PointedDiagram} {z' : Finset D'.Surface} {p : D.Surface},
      IsStabilisationAt D (z : Set D.Surface) D' (z' : Set D'.Surface) p → Good ⟨D', z'⟩ :=
    fun hp => h.of_stabilisation hD ((isStabilisation_iff _ _ _ _).2 ⟨_, hp⟩)
  -- one stabilisation settles a region
  have hone : ∀ {D₁ : PointedDiagram} {z₁ : Finset D₁.Surface} {p q : D.Surface},
      IsStabilisationAt D (z : Set D.Surface) D₁ (z₁ : Set D₁.Surface) p →
      R ⟨D, z⟩ ⟨D₁, z₁⟩ → q ∈ connectedComponentIn (avoided D z)ᶜ p → I q :=
    fun h₁ he hq _ _ h' => h.trans he (h.diffeomorphic (hgood h₁) (hgood h')
      (h₁.areDiffeomorphic_of_mem z.finite_toSet.isClosed h' hq))
  have hregion : ∀ a b, I a → b ∈ connectedComponentIn (avoided D z)ᶜ a → I b := fun a b ha hb => by
    obtain ⟨c, hc, hdis, z₁, -, -, -, h₁⟩ :=
      exists_model D z (connectedComponentIn_nonempty_iff.1 ⟨b, hb⟩)
    exact hone h₁ (ha (modelDiagram D c hc hdis) z₁ h₁) hb
  obtain ⟨p, hp⟩ := (isStabilisation_iff _ _ _ _).1 hS
  have hpa : p ∉ avoided D z := by
    obtain ⟨_, _, _, _, hp', -⟩ := hp
    exact hp'
  refine forall_of_crossing hregion (fun m a haA ha => ?_) (fun j q hq hql => ?_) hpa D' z' hp
  · obtain ⟨c, hc, hdis, z₁, hca, hcz, hz₁, h₁⟩ := exists_model D z haA
    exact hone h₁ (hmodel c hc hdis z₁ hcz ⟨m, hca ▸ ha⟩ hz₁ (hgood h₁))
      (mem_connectedComponentIn haA)
  obtain ⟨a, a', D₀, D₁, D₂, z₀, z₁, z₂, h₀, h₂, hD₁, hz₁, h₀₁, h₁₂, hnear⟩ :=
    hasMovingPoint D z (h.notMem hD) (h.isAdmissible hD) q (mem_iUnion.2 ⟨j, hq⟩) hql
  have hG₁ : Good ⟨D₁, z₁⟩ := h.of_handleslide (hgood h₀) hD₁ hz₁ h₀₁
  have h₀₂ : R ⟨D₀, z₀⟩ ⟨D₂, z₂⟩ :=
    h.trans (h.handleslide (hgood h₀) hG₁ h₀₁) (h.handleslide hG₁ (hgood h₂) h₁₂)
  have hmem : ∀ {r : D.Surface} {E : PointedDiagram} {y : Finset E.Surface},
      IsStabilisationAt D (z : Set D.Surface) E (y : Set E.Surface) r →
        r ∈ connectedComponentIn (avoided D z)ᶜ r := fun hr => by
    obtain ⟨_, _, _, _, hr', -⟩ := hr
    exact mem_connectedComponentIn hr'
  exact exists_nhds_of_regions hregion (fun ha => hone h₂ (h.trans (ha D₀ z₀ h₀) h₀₂) (hmem h₂))
    (fun ha => hone h₀ (h.trans (ha D₂ z₂ h₂) (h.symm h₀₂)) (hmem h₀)) hnear

end FloerAnalysis.Stab
