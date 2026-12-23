import Canon.Lemmas.SingularHomology.CirclePower
import Canon.Lemmas.SingularHomology.MappingTorusWang
import Canon.Lemmas.SingularHomology.SphereHomology
import Canon.Lemmas.SingularHomology.TorusClass
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.FlatModels
import Canon.Lemmas.TopManifold.NonManifolds
import Canon.Lemmas.Topology.MappingTorus.Restrict
import Canon.Manifold3.BoundaryTori

/-!
# The solid Klein bottle has no torus boundary

The mapping torus of the complex conjugation of the closed unit disc is the solid Klein bottle.
Its boundary is the mapping torus of the inversion of the unit circle, the Klein bottle, whose
second integral homology vanishes; the second homology of the torus does not.  Hence a
3-manifold with boundary presented as the mapping torus of the conjugation of the disc does not
have a union of tori as its boundary.

## Main statements

* `AlgebraicTopology.subsingleton_homology_two_circle`,
  `AlgebraicTopology.eq_zero_of_homologyMap_inv_circle`: the second homology of the circle
  vanishes, and the inversion fixes no class of its first homology other than zero.
* `MappingTorusB.IsPresentation.subsingleton_homology_two_of_inv_circle`: the second homology of
  a space presented as the mapping torus of the inversion of the circle vanishes.
* `MappingTorusB.IsPresentation.isEmpty_homeomorph_torus_of_inv_circle`: such a space is not
  homeomorphic to the torus.
* `MappingTorusB.IsPresentation.apply_mem_boundary_iff`: a presentation of a mapping torus
  preserves and reflects boundary points.
* `MappingTorusB.IsPresentation.isEmpty_boundaryTori_conj`: the mapping torus of the conjugation
  of the closed disc has no structure of a manifold whose boundary is a union of tori.
-/

open Set Metric Topology CategoryTheory

open scoped Manifold ComplexConjugate

namespace AlgebraicTopology

/-- The second integral homology of the circle vanishes. -/
theorem subsingleton_homology_two_circle :
    Subsingleton ((singularChainComplexB ℤ Circle).homology 2) := by
  have h : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (1 + 1))) 1))) :=
    subsingleton_singularHomology_sphere (by norm_num) (by norm_num)
  exact ⟨fun a b => singularHomology_map_injective_of_leftInverse 2
    (Circle.homeomorphEuclideanSphere : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))
    (Circle.homeomorphEuclideanSphere.symm : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle))
    Circle.homeomorphEuclideanSphere.symm_apply_apply (Subsingleton.elim _ _)⟩

/-- The inversion of the circle fixes no class of the first integral homology of the circle
other than zero: it acts as the multiplication by `-1` on an infinite cyclic group. -/
theorem eq_zero_of_homologyMap_inv_circle (z : (singularChainComplexB ℤ Circle).homology 1)
    (hz : (HomologicalComplex.homologyMap
      (singularChainMap ℤ (Homeomorph.inv Circle : C(Circle, Circle))) 1).hom z = z) : z = 0 := by
  have hmap : (Homeomorph.inv Circle : C(Circle, Circle)) =
      ⟨fun u : Circle => u ^ (-1 : ℤ), continuous_zpow (-1)⟩ := by
    ext u : 1
    exact (zpow_neg_one u).symm
  have h1 := Hurewicz.circle_zpow_map (R := ℤ) (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    ULift.moduleEquiv (-1) z
  rw [← hmap] at h1
  have h2 : z = (-1 : ℤ) • z := hz.symm.trans h1
  have h3 : (2 : ℤ) • z = 0 := by
    have h4 : (2 : ℤ) • z = z - (-1 : ℤ) • z := by
      rw [neg_one_zsmul, sub_neg_eq_add, two_zsmul]
    rw [h4, ← h2, sub_self]
  have h5 : (2 : ℤ) • Hurewicz.circleHomologyOneEquiv (R := ℤ)
      (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv z = 0 :=
    (map_zsmul (Hurewicz.circleHomologyOneEquiv (R := ℤ) (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
      ULift.moduleEquiv) 2 z).symm.trans ((congrArg (Hurewicz.circleHomologyOneEquiv (R := ℤ)
        (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ)) ULift.moduleEquiv) h3).trans (map_zero _))
  rw [smul_eq_mul] at h5
  exact (Hurewicz.circleHomologyOneEquiv (R := ℤ) (A₀ := ModuleCat.of ℤ (ULift.{0} ℤ))
    ULift.moduleEquiv).injective
      (((mul_eq_zero.1 h5).resolve_left (by norm_num)).trans (map_zero _).symm)

end AlgebraicTopology

namespace MappingTorusB.IsPresentation

open AlgebraicTopology

section KleinBottle

variable {K : Type} [TopologicalSpace K] {q : Circle × ℝ → K}

/-- The second integral homology of the Klein bottle vanishes: a space presented as the mapping
torus of the inversion of the circle has no second homology. -/
theorem subsingleton_homology_two_of_inv_circle
    (hq : IsPresentation (Homeomorph.inv Circle) q) :
    Subsingleton ((singularChainComplexB ℤ K).homology 2) :=
  hq.subsingleton_homology_succ 1 subsingleton_homology_two_circle
    eq_zero_of_homologyMap_inv_circle

/-- The Klein bottle is not a torus: a space presented as the mapping torus of the inversion of
the circle is not homeomorphic to `S¹ × S¹`, whose second homology does not vanish. -/
theorem isEmpty_homeomorph_torus_of_inv_circle (hq : IsPresentation (Homeomorph.inv Circle) q) :
    IsEmpty (Circle × Circle ≃ₜ K) := ⟨fun e => by
  obtain ⟨α, hα, -⟩ := exists_isSurfaceClass_torus
  have := hq.subsingleton_homology_two_of_inv_circle
  exact hα (singularHomology_map_injective_of_leftInverse 2 (e : C(Circle × Circle, K))
    (e.symm : C(K, Circle × Circle)) e.symm_apply_apply
    (Subsingleton.elim (α := (singularChainComplexB ℤ K).homology 2) _ _))⟩

end KleinBottle

section Boundary

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M] {φ : X ≃ₜ X} {q : X × ℝ → M}

/-- A presentation of a mapping torus preserves and reflects boundary points: it is a local
homeomorphism. -/
theorem apply_mem_boundary_iff (hq : IsPresentation φ q) (n : ℕ) [NeZero n] (a : X × ℝ) :
    q a ∈ TopManifold.boundary n M ↔ a ∈ TopManifold.boundary n (X × ℝ) := by
  have hopen : IsOpen {b : X × ℝ | b.2 ∈ Ioo (a.2 - 1 / 2) (a.2 - 1 / 2 + 1)} :=
    isOpen_Ioo.preimage continuous_snd
  have ha : a ∈ {b : X × ℝ | b.2 ∈ Ioo (a.2 - 1 / 2) (a.2 - 1 / 2 + 1)} :=
    ⟨by linarith, by linarith⟩
  have h1 := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := n)
    (hq.isOpenEmbedding_restrict_Ioo (a.2 - 1 / 2)) ⟨a, ha⟩
  have h2 := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := n)
    hopen.isOpenEmbedding_subtypeVal ⟨a, ha⟩
  exact h1.trans h2.symm

end Boundary

/-- The boundary of the product of the closed unit disc with the line consists of the points
over the unit circle. -/
theorem mem_boundary_closedBall_prod_real_iff (a : closedBall (0 : ℂ) 1 × ℝ) :
    a ∈ TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × ℝ) ↔ ‖(a.1 : ℂ)‖ = 1 := by
  have h := TopManifold.mem_boundary_prod_iff (k := 2) (m := 1) (y := a.1) (x := a.2)
    (Manifold3.exists_complexClosedBall_chart a.1) (Real.exists_chart_euclideanSpace a.2)
  change a ∈ TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × ℝ) ↔ _ at h
  rw [h, TopManifold.boundary_complexClosedBall]
  rfl

/-- **The solid Klein bottle has no torus boundary.**  A 3-manifold with boundary presented as
the mapping torus of the complex conjugation of the closed unit disc does not have a union of
tori as boundary: its boundary is connected and is the mapping torus of the inversion of the
circle, a Klein bottle. -/
theorem isEmpty_boundaryTori_conj {M : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M]
    (ρ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1)
    (hρ : ∀ z, ((ρ z : ℂ)) = (starRingEnd ℂ) (z : ℂ))
    {q : closedBall (0 : ℂ) 1 × ℝ → M} (hq : IsPresentation ρ q) (k : ℕ) :
    IsEmpty (Manifold3.BoundaryTori M k) := ⟨fun B => by
  have : T2Space M := hq.t2Space
  -- the circle in the disc, on which the conjugation is the inversion
  let ι : Circle → closedBall (0 : ℂ) 1 := fun u =>
    ⟨(u : ℂ), mem_closedBall_zero_iff.2 (Circle.norm_coe u).le⟩
  have hι : IsEmbedding ι :=
    IsEmbedding.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      IsEmbedding.subtypeVal
  have hconj : ∀ u : Circle, ρ (ι u) = ι (Homeomorph.inv Circle u) := fun u =>
    Subtype.ext ((hρ (ι u)).trans (Circle.coe_inv_eq_conj u).symm)
  have hrange : ∀ z : closedBall (0 : ℂ) 1, z ∈ range ι ↔ ‖(z : ℂ)‖ = 1 := fun z =>
    ⟨by rintro ⟨u, rfl⟩; exact Circle.norm_coe u,
      fun hz => ⟨⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩⟩
  -- the boundary of `M` is the image of the points over the circle
  have hK : ∀ a : closedBall (0 : ℂ) 1 × ℝ, q a ∈ (𝓡∂ 3).boundary M ↔ a.1 ∈ range ι := fun a => by
    rw [← TopManifold.boundary_eq_modelBoundary, hq.apply_mem_boundary_iff 3,
      mem_boundary_closedBall_prod_real_iff, hrange]
  -- so the boundary is a Klein bottle
  have hq' := hq.restrict hι hconj hK
  have hconn : ConnectedSpace ↥((𝓡∂ 3).boundary M) := hq'.connectedSpace
  have hnot := hq'.isEmpty_homeomorph_torus_of_inv_circle
  -- one of the tori fills the boundary, since the boundary is connected
  obtain ⟨x₀⟩ := hconn.toNonempty
  have hx₀ : x₀.1 ∈ ⋃ i, range (B.torus i) := by
    rw [B.iUnion_range]
    exact x₀.2
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.1 hx₀
  have hcl : ∀ i, IsClosed (range (B.torus i)) := fun i =>
    (isCompact_range (B.isEmbedding i).continuous).isClosed
  have hcl' : IsClosed (⋃ j ∈ {j | j ≠ i₀}, range (B.torus j)) :=
    (Set.toFinite _).isClosed_biUnion fun j _ => hcl j
  have hpre : IsPreconnected ((𝓡∂ 3).boundary M) :=
    isPreconnected_iff_preconnectedSpace.2 hconn.toPreconnectedSpace
  have hsub : (𝓡∂ 3).boundary M ⊆ range (B.torus i₀) := by
    intro y hy
    by_contra hyi
    have hy' : y ∈ ⋃ i, range (B.torus i) := by
      rw [B.iUnion_range]
      exact hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy'
    have hji : j ≠ i₀ := fun h => hyi (h ▸ hj)
    obtain ⟨w, -, hw₁, hw₂⟩ := (isPreconnected_closed_iff.1 hpre) _ _ (hcl i₀) hcl'
      (fun w hw => by
        have hw' : w ∈ ⋃ i, range (B.torus i) := by
          rw [B.iUnion_range]
          exact hw
        obtain ⟨i, hi⟩ := mem_iUnion.1 hw'
        by_cases hii : i = i₀
        · exact Or.inl (hii ▸ hi)
        · exact Or.inr (mem_iUnion₂.2 ⟨i, hii, hi⟩))
      ⟨x₀.1, x₀.2, hi₀⟩ ⟨y, hy, mem_iUnion₂.2 ⟨j, hji, hj⟩⟩
    obtain ⟨j', hj', hw₃⟩ := mem_iUnion₂.1 hw₂
    exact Set.disjoint_left.1 (B.disjoint (Ne.symm hj')) hw₁ hw₃
  have heq : range (B.torus i₀) = (𝓡∂ 3).boundary M :=
    Subset.antisymm (fun y hy => by
      rw [← B.iUnion_range]
      exact mem_iUnion.2 ⟨i₀, hy⟩) hsub
  exact hnot.false ((B.isEmbedding i₀).toHomeomorph.trans (Homeomorph.setCongr heq))⟩

end MappingTorusB.IsPresentation
