/-
Stabilised diagrams are plus equivalent, given one model for each multiplicity.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusMoves
import Canon.Lemmas.FloerAnalysis.Stab.MovePoint
import Canon.Lemmas.FloerAnalysis.Stab.Proofs.Crossing
import Canon.Lemmas.Manifold.MovePoints

/-!
# Stabilisation and the counts of all multiplicities

Let, for each multiplicity `N`, one model at some point in the region of the basepoint of each
admissible diagram with one basepoint have counts equivalent up to `N`; the length of the neck
may depend on `N`.  Stabilisations at two points of one region are diffeomorphic, and the point of
the connected sum crosses an upper circle by two handleslides through an admissible diagram.  So
every stabilisation is plus equivalent to the diagram (Ozsváth and Szabó, Section 10).

## Main definitions

* `FloerAnalysis.FlavourLevels.HasPlusModelInvariance`: what is used about the models.
* `FloerAnalysis.FlavourLevels.IsPlusInvariantAt`: invariance under stabilisations at a point.

## Main results

* `FloerAnalysis.FlavourLevels.arePlusEquivalent_of_isStabilisation`: the invariance.
-/

open Set Filter Topology HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.FlavourLevels

open PointedDiagram Stab

/-- For each `N` every admissible diagram with one basepoint has a model at some point in the
region of the basepoint with equivalent counts up to `N`. -/
def HasPlusModelInvariance : Prop :=
  ∀ D : PointedDiagram, D.k = 1 → D.IsAdmissible → ∀ N : ℕ,
    ∃ (c : BoundaryCoordinates D.Surface 1) (hc : (c.coord 0).target = Metric.ball 0 4)
      (hdis : Disjoint (c.coord 0).source
        (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)),
      (∃ m, c.point 0 ∈
        connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m)) ∧
      ArePlusEquivalentUpTo N D (modelDiagram D c hc hdis)

/-- Every stabilisation of `D` at `p` has counts equivalent up to `N` to those of `D`. -/
def IsPlusInvariantAt (N : ℕ) (D : PointedDiagram) (p : D.Surface) : Prop :=
  ∀ D' : PointedDiagram, IsStabilisationAt D ∅ D' ∅ p → ArePlusEquivalentUpTo N D D'

variable {D : PointedDiagram} (hk : D.k = 1) (hD : D.IsAdmissible)

/-- A model is a stabilisation at its point. -/
theorem isStabilisationAt_model {c : BoundaryCoordinates D.Surface 1}
    (hc : (c.coord 0).target = Metric.ball 0 4)
    (hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w)) :
    IsStabilisationAt D ∅ (modelDiagram D c hc hdis) ∅ (c.point 0) := by
  have h := isStabilisation_modelDiagram D c hc hdis (disjoint_empty (c.coord 0).source)
  convert h using 1
  exact (Set.image_empty _).symm

include hk hD in
/-- A stabilisation at a point is admissible, with one basepoint. -/
theorem admissible_and_k_of_isStabilisationAt {D' : PointedDiagram} {p : D.Surface}
    (h : IsStabilisationAt D ∅ D' ∅ p) : D'.IsAdmissible ∧ D'.k = 1 := by
  have hs : D.IsStabilisation ∅ D' ∅ := (isStabilisation_iff _ _ _ _).2 ⟨p, h⟩
  exact ⟨hs.isAdmissible hD,
    (k_eq_of_isMove (Or.inr (Or.inr (Or.inr (Or.inl hs))))).trans hk⟩

variable
  (hdiffeo : ∀ (E E' : PointedDiagram) (e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E'.Surface),
    E.k = 1 → E.IsAdmissible → E.IsPointedDiffeomorphism E' e → ArePlusEquivalent E E')
include hk hD hdiffeo

/-- **One stabilisation settles a region.** -/
theorem isPlusInvariantAt_of_stabilisation {N : ℕ} {D₁ : PointedDiagram} {p q : D.Surface}
    (h₁ : IsStabilisationAt D ∅ D₁ ∅ p) (he : ArePlusEquivalentUpTo N D D₁)
    (hq : q ∈ connectedComponentIn (avoided D ∅)ᶜ p) : IsPlusInvariantAt N D q := by
  intro D' h'
  obtain ⟨hadm, hk₁⟩ := admissible_and_k_of_isStabilisationAt hk hD h₁
  simp only [avoided, Finset.coe_empty] at hq
  obtain ⟨e, hed, -⟩ := h₁.areDiffeomorphic_of_mem isClosed_empty h' hq
  exact he.trans (by omega) (arePlusEquivalent_iff.1 (hdiffeo D₁ D' e hk₁ hadm hed) N)

/-- Invariance is the same at all points of a region. -/
theorem isPlusInvariantAt_of_mem {N : ℕ} {p q : D.Surface} (hp : IsPlusInvariantAt N D p)
    (hq : q ∈ connectedComponentIn (avoided D ∅)ᶜ p) : IsPlusInvariantAt N D q := by
  have hpa : p ∈ (avoided D ∅)ᶜ := connectedComponentIn_nonempty_iff.1 ⟨q, hq⟩
  obtain ⟨c, hcp, hc, hcO⟩ := exists_coordinates isClosed_avoided.isOpen_compl hpa
  have hdis : Disjoint (c.coord 0).source
      (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper ∪ range D.w) :=
    Set.disjoint_left.2 fun x hx h => hcO hx (Or.inl h)
  have h₁ := isStabilisationAt_model hc hdis
  rw [hcp] at h₁
  exact isPlusInvariantAt_of_stabilisation hk hD hdiffeo h₁ (hp _ h₁) hq

/-- Invariance in the region of a basepoint, from the model. -/
theorem isPlusInvariantAt_of_model (hmodel : HasPlusModelInvariance) {N : ℕ} {q : D.Surface}
    {m : Fin D.k} (hqa : q ∉ avoided D ∅)
    (hq : q ∈ connectedComponentIn (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ (D.w m)) :
    IsPlusInvariantAt N D q := by
  have := SmoothEmbedding.isManifold_real D.Surface
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  obtain ⟨c, hc, hdis, ⟨m', hpC⟩, he⟩ := hmodel D hk hD N
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  rw [Subsingleton.elim m' m] at hpC
  refine isPlusInvariantAt_of_stabilisation hk hD hdiffeo (isStabilisationAt_model hc hdis) he ?_
  have hopen : IsOpen (⋃ j, range (D.lower j) ∪ range (D.upper j))ᶜ :=
    (isClosed_iUnion_of_finite fun j =>
      (D.isClosed_circles j).1.union (D.isClosed_circles j).2).isOpen_compl
  have hconn := Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
    (by rw [Complex.rank_real_complex]; exact Nat.one_lt_ofNat) hopen.connectedComponentIn
    (isPreconnected_connectedComponentIn (x := D.w m))
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (finite_range D.w)
  refine hconn.subset_connectedComponentIn
    ⟨hpC, fun h => Set.disjoint_left.1 hdis (c.point_mem 0) (Or.inr h)⟩ ?_
    ⟨hq, fun h => hqa (Or.inl (Or.inr h))⟩
  rintro x ⟨hxC, hx⟩ (((h | h) | h) | h)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact connectedComponentIn_subset _ _ hxC (mem_iUnion.2 ⟨i, Or.inl hi⟩)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    exact connectedComponentIn_subset _ _ hxC (mem_iUnion.2 ⟨i, Or.inr hi⟩)
  · exact hx h
  · exact (Finset.notMem_empty x) h

/-- Invariance passes across an upper circle by two handleslides. -/
theorem exists_nhds_isPlusInvariantAt
    (hslide : ∀ E E' : PointedDiagram, E.k = 1 → E.IsAdmissible → E'.IsAdmissible →
      E.IsHandleslide ∅ E' ∅ → ArePlusEquivalent E E') {N : ℕ} {q : D.Surface}
    (hq : q ∈ Manifold3.circleSet D.upper) (hql : q ∉ Manifold3.circleSet D.lower) :
    ∃ U ∈ 𝓝 q, ∀ a ∈ U, ∀ b ∈ U, a ∉ avoided D ∅ → b ∉ avoided D ∅ →
      IsPlusInvariantAt N D a → IsPlusInvariantAt N D b := by
  obtain ⟨p, p', D₀, D₁, D₂, z₀, z₁, z₂, h₀, h₂, hD₁, -, -, h₀₁, h₁₂, hnear⟩ :=
    exists_movePoint D ∅ (fun x hx => absurd hx (Finset.notMem_empty x)) hD hq hql
  have hempty : ∀ {E : PointedDiagram} {s : Set E.Surface} {r : D.Surface},
      IsStabilisationAt D ((∅ : Finset D.Surface) : Set D.Surface) E s r → s = ∅ := by
    intro E s r hs
    obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, -, hz⟩ := hs
    simpa using hz.symm
  have hz₁ : (z₁ : Set D₁.Surface) = ∅ := by
    obtain ⟨e, -, he, -⟩ := h₀₁
    rw [← he, hempty h₀, image_empty]
  rw [hempty h₀, hz₁] at h₀₁
  rw [hempty h₂, hz₁] at h₁₂
  rw [hempty h₀, Finset.coe_empty] at h₀
  rw [hempty h₂, Finset.coe_empty] at h₂
  obtain ⟨hadm₀, hk₀⟩ := admissible_and_k_of_isStabilisationAt hk hD h₀
  obtain ⟨hadm₂, hk₂⟩ := admissible_and_k_of_isStabilisationAt hk hD h₂
  have hk₁ : D₁.k = 1 := (k_eq_of_isMove (Or.inr (Or.inr (Or.inl h₀₁)))).trans hk₀
  have h₀₂ : ArePlusEquivalent D₀ D₂ :=
    (hslide D₀ D₁ hk₀ hadm₀ hD₁ h₀₁).trans (by omega) (hslide D₁ D₂ hk₁ hD₁ hadm₂ h₁₂)
  have hmem : ∀ {r : D.Surface} {E : PointedDiagram} {s : Set E.Surface},
      IsStabilisationAt D ∅ E s r → r ∈ connectedComponentIn (avoided D ∅)ᶜ r :=
    fun h => mem_connectedComponentIn (by
      obtain ⟨_, _, _, _, hr, -⟩ := h
      simpa [avoided] using hr)
  exact exists_nhds_of_regions (fun a b ha hb => isPlusInvariantAt_of_mem hk hD hdiffeo ha hb)
    (fun h => isPlusInvariantAt_of_stabilisation hk hD hdiffeo h₂
      ((h _ h₀).trans (by omega) (arePlusEquivalent_iff.1 h₀₂ N)) (hmem h₂))
    (fun h => isPlusInvariantAt_of_stabilisation hk hD hdiffeo h₀
      ((h _ h₂).trans (by omega) (arePlusEquivalent_iff.1 h₀₂ N).symm) (hmem h₀))
    hnear

/-- **Stabilisation keeps the counts of all multiplicities up to equivalence**, given the models
and invariance under diffeomorphisms and handleslides. -/
theorem arePlusEquivalent_of_isStabilisation
    (hslide : ∀ E E' : PointedDiagram, E.k = 1 → E.IsAdmissible → E'.IsAdmissible →
      E.IsHandleslide ∅ E' ∅ → ArePlusEquivalent E E')
    (hmodel : HasPlusModelInvariance) {D' : PointedDiagram} (h : D.IsStabilisation ∅ D' ∅) :
    ArePlusEquivalent D D' := by
  obtain ⟨p, hp⟩ := (isStabilisation_iff _ _ _ _).1 h
  refine arePlusEquivalent_iff.2 fun N => ?_
  have hpa : p ∉ avoided D ∅ := by
    obtain ⟨_, _, _, _, hp', -⟩ := hp
    simpa [avoided] using hp'
  exact forall_of_crossing (I := IsPlusInvariantAt N D)
    (fun a b ha hb => isPlusInvariantAt_of_mem hk hD hdiffeo ha hb)
    (fun m a haA ha => isPlusInvariantAt_of_model hk hD hdiffeo hmodel haA ha)
    (fun j x hx hxl => exists_nhds_isPlusInvariantAt hk hD hdiffeo hslide
      (mem_iUnion.2 ⟨j, hx⟩) hxl) hpa D' hp

end FloerAnalysis.FlavourLevels
