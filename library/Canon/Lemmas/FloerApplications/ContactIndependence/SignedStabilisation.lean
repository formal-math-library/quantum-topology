/-
Systems of orientations that a stabilisation induces.
-/
import Canon.FloerApplications.ContactIndependence.SignedStabilisation
import Canon.Lemmas.FloerApplications.ContactIndependence.BorderImages
import Canon.Lemmas.FloerApplications.ContactIndependence.TimeFreeSign
import Canon.Lemmas.SymmetricProduct.Topology

/-!
# The signs of a stabilisation

A map `x ↦ x × c`, with the crossing `c` of the new circles, carries the boundaries of discs, as
these stay off the disc of a stabilisation.  So a system of orientations of a diagram and one of the
stabilisation that orient images at the border alike are induced by one another.  From a point to a
crossing a carried system, with no signs at the generators, has the signs of the products.

## Main results

* `Supplements.ContactIndependence.isStabilisedOrientation_of_orientsImages`: from images at the
  border.
* `FarFloer.ContactIndependence.hasProductSigns_of_carriesOrientation`: from a point to a crossing.
-/

open scoped Manifold ContDiff
open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.ContactIndependence
open Supplements.ContactIndependence

noncomputable section

/-- Systems of orientations that orient alike the images at the border, where the crossing is
appended to the tuples off the disc, are induced by one another. -/
theorem Supplements.ContactIndependence.isStabilisedOrientation_of_orientsImages
    {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation} {J : D.StructurePath}
    {K : StabilisationDatum D J} {ε : Ioo (0 : ℝ) (1 / 4)} {h : K.ConnectedSum ε ≃ₜ D'.Surface}
    {o : D.Orientations} {o' : D'.Orientations} {F : D.SymProduct → D'.SymProduct}
    (hF : ∀ x, (∀ q ∈ SymmetricProductSpace.points x, q ∉ K.chart.symm '' closedBall 0 1) →
      K.AppendsCrossing ε h x (F x))
    (ho : OrientsImages F (complexStructurePath D.SymProduct) (complexStructurePath D'.SymProduct)
      o o') : IsStabilisedOrientation K ε h o o' := by
  have hc : IsCompact (K.chart.symm '' closedBall 0 1) :=
    (isCompact_closedBall 0 1).image_of_continuousOn
      (K.chart.continuousOn_symm.mono K.closedBall_subset)
  have hoff : ∀ {a : Fin (D.genus + 1 - 1) → Set D.Surface},
      (⋃ i, a i) ⊆ (⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint} →
      ∀ x ∈ torus a, ∀ q ∈ SymmetricProductSpace.points x,
        q ∉ K.chart.symm '' closedBall 0 1 := by
    rintro a ha _ ⟨p, hp, rfl⟩ q hq hqK
    obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hq
    exact disjoint_left.1 K.disjoint_disc hqK (ha (mem_iUnion.2 ⟨k, hp k⟩))
  exact ⟨F, hF, fun x y x' y' hx hy φ φ' e r r' b hr hr' him =>
    ho x y x' y' hx hy φ φ' e r r' b hr hr' (isBorderImage_of_forall
      (SymmetricProductSpace.isOpen_setOf_forall_mem hc.isClosed.isOpen_compl)
      (hoff fun _ h => Or.inl (Or.inl h)) (hoff fun _ h => Or.inl (Or.inr h)) hr
      fun p hp hpU => by first | exact him p hp hpU | exact (him p hp).2)⟩

/-- On the tuples of no points a carried system, with no signs at the generators, has the signs of
the products. -/
theorem FarFloer.ContactIndependence.hasProductSigns_of_carriesOrientation {d d' : ℕ} {S M : Type*}
    [TopologicalSpace S] [ChartedSpace (Fin d → ℂ) (SymmetricProductSpace S d)]
    [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)] [TopologicalSpace M]
    [ChartedSpace (Fin d' → ℂ) M] [IsManifold 𝓘(ℝ, Fin d' → ℂ) ∞ M]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) M)} {Tα Tβ : Set (SymmetricProductSpace S d)}
    {Tα' Tβ' : Set M} {K : Set S} {F : SymmetricProductSpace S d → M}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) M} {o : CoherentOrientation 𝒥 Tα Tβ}
    {o' : CoherentOrientation 𝒥' Tα' Tβ'} (h : CarriesOrientation
      {x | ∀ q ∈ SymmetricProductSpace.points x, q ∉ K} F (fun _ => J) J' o o' 1)
    (hd : d = 0 := by rfl) : IsStabilisedOrientation.HasProductSigns
      {x | ∀ q ∈ SymmetricProductSpace.points x, q ∉ K} F J J' o o' := by
  have hU : ∀ x : SymmetricProductSpace S d, ∀ q ∈ SymmetricProductSpace.points x, q ∉ K :=
    fun x q hq => by
      obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
      exact ((SymmetricProductSpace.mem_points_mk.1 hq).choose.cast hd).elim0
  exact fun x y x' y' hx hy φ φ' e r r' b hr hr' him hsp hb hb' =>
    (h.2.2 x y x' y' hx hy φ φ' e r r' b b 1 hr hr'
      (fun p hp => ⟨hU _, by first | exact him p hp (hU _) | exact (him p hp).2⟩) hsp hb
      (transportSign_const_one (isLinearMap_operator r J) hb) hb').trans
        ((one_mul _).trans (one_mul _))

end
