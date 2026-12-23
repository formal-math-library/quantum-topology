/-
Tests for the complement of a link.
-/
import Canon.Knot.Complement
import Canon.Knot.Standard
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.Knot.TubeBoundary

/-!
# Tests for `Knot.Link.complement`

The complement of the round circle of `ℝ³` is computed; the complement of a link of the 3-sphere
coming from `ℝ³` is the complement in `ℝ³` together with the point at infinity; the complement
depends only on the image of the link, is the intersection of the complements of the components,
is the whole space for the empty link and a proper open subset otherwise; in the 3-sphere the
complement of a link with at least one component is not compact, and the complement of a knot is
path connected.  Isotopic links of `ℝ³`
and of the 3-sphere have homeomorphic complements, a link of `ℝ³` and its mirror image have
homeomorphic complements, and the complement is homeomorphic to the interior of the exterior
with respect to any tube.
-/

namespace Knot

namespace ComplementSanity

open scoped Manifold ContDiff EuclideanSpace

open Link

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {n : ℕ}

/-- Property. No point of a link lies in its complement. -/
theorem apply_notMem_complement (L : Link I M n) (i : Fin n) (t : ℝ) : L i t ∉ L.complement :=
  fun h => (L.mem_complement _).1 h i t rfl

/-- Property. The complement and the image of a link are disjoint and cover the ambient
manifold. -/
theorem isCompl_complement_carrier (L : Link I M n) :
    IsCompl (L.complement : Set M) L.carrier :=
  isCompl_compl.symm

/-- Property. The complement of a link is the intersection of the complements of its
components. -/
theorem coe_complement_eq_iInter_component (L : Link I M n) :
    (L.complement : Set M) = ⋂ i, ((L.component i).complement : Set M) := by
  ext x
  simp only [SetLike.mem_coe, Set.mem_iInter, mem_complement]
  constructor
  · intro h i _ t
    exact h i t
  · intro h i t
    exact h i 0 t

/-- Property. The complement depends only on the image of the link, not on the number, the
labelling or the parametrization of the components. -/
theorem complement_eq_of_carrier_eq {m : ℕ} (L : Link I M n) (L' : Link I M m)
    (h : L.carrier = L'.carrier) : L.complement = L'.complement :=
  TopologicalSpace.Opens.ext (congrArg compl h)

/-- Property. Relabelling the components does not change the complement. -/
theorem complement_reindex (L : Link I M n) (σ : Equiv.Perm (Fin n)) :
    (L.reindex σ).complement = L.complement :=
  complement_eq_of_carrier_eq _ _ (σ.surjective.iUnion_comp fun i => Set.range (L i))

/-- Property. Reversing the orientation of some components does not change the complement. -/
theorem complement_reorient (L : Link I M n) (ε : Fin n → Bool) :
    (L.reorient ε).complement = L.complement := by
  refine complement_eq_of_carrier_eq _ _ (Set.iUnion_congr fun i => ?_)
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨flip (ε i) t, rfl⟩
  · rintro ⟨t, rfl⟩
    exact ⟨flip (ε i) t, congrArg (L i) (flip_flip (ε i) t)⟩

/-- Degenerate case. The complement of the empty link is the whole manifold. -/
theorem complement_of_zero (L : Link I M 0) : L.complement = ⊤ := by
  ext x
  simp [mem_complement]

/-- Property. The complement of a link with at least one component is not the whole
manifold. -/
theorem complement_ne_top (L : Link I M (n + 1)) : L.complement ≠ ⊤ := fun h =>
  apply_notMem_complement L 0 0 (h ▸ TopologicalSpace.Opens.mem_top _)

/-- Property. The complement of a link in a smooth manifold is an open subset, and with the
charts restricted from the ambient manifold it is itself a smooth manifold. -/
theorem isOpen_and_isManifold_complement [IsManifold I ∞ M] (L : Link I M n) :
    IsOpen (L.complement : Set M) ∧ IsManifold I ∞ L.complement :=
  ⟨L.complement.isOpen, inferInstance⟩

/-- Property of the source: the complement is an open manifold, not a closed one. The complement
of a link with at least one component in the 3-sphere is not compact: it is a nonempty open
proper subset of a connected space. -/
theorem not_isCompact_complement_sphere
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)) :
    ¬ IsCompact (K.complement : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
  intro hc
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hclopen :
      IsClopen (K.complement : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    ⟨hc.isClosed, K.complement.isOpen⟩
  rcases isClopen_iff.1 hclopen with h | h
  · obtain ⟨T⟩ := Tube.nonempty_sphere K
    have hmem : T 0 (0, 1) ∈
        (K.complement : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) := by
      rw [SetLike.mem_coe, mem_complement]
      intro i t ht
      rw [← T.core i t] at ht
      exact zero_ne_one (T.injective ht).2.1
    rw [h] at hmem
    exact hmem
  · exact complement_ne_top K (TopologicalSpace.Opens.ext h)

/-- Property, in the setting of the source: the complement of a knot of the 3-sphere is path
connected. -/
theorem pathConnectedSpace_complement_knot_sphere
    (K : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) :
    PathConnectedSpace K.complement :=
  K.pathConnectedSpace_complement_knot

/-- Value. The image of the unknot is the unit circle of the plane `z = 0`. -/
theorem carrier_unknot :
    unknot.carrier = {x : EuclideanSpace ℝ (Fin 3) | x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0} := by
  ext x
  simp only [carrier, Set.mem_iUnion, Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, t, rfl⟩
    have h0 : unknot i t 0 = Real.cos t := rfl
    have h1 : unknot i t 1 = Real.sin t := rfl
    have h2 : unknot i t 2 = 0 := rfl
    rw [h0, h1, h2]
    exact ⟨Real.cos_sq_add_sin_sq t, rfl⟩
  · rintro ⟨h, h2⟩
    obtain ⟨t, hc, hs⟩ := exists_cos_eq_sin_eq h
    refine ⟨0, t, ?_⟩
    ext j
    fin_cases j
    · exact hc
    · exact hs
    · exact h2.symm

/-- Value. The complement of the unknot consists of the points of `ℝ³` off the unit circle of
the plane `z = 0`. -/
theorem coe_complement_unknot :
    (unknot.complement : Set (EuclideanSpace ℝ (Fin 3))) =
      {x | ¬(x 0 ^ 2 + x 1 ^ 2 = 1 ∧ x 2 = 0)} := by
  change unknot.carrierᶜ = _
  rw [carrier_unknot]
  rfl

/-- Example. The centre of the circle lies in the complement of the unknot. -/
theorem zero_mem_complement_unknot : (0 : EuclideanSpace ℝ (Fin 3)) ∈ unknot.complement := by
  have h : (0 : EuclideanSpace ℝ (Fin 3)) ∈ (unknot.complement : Set _) := by
    rw [coe_complement_unknot]
    simp
  exact h

/-- Non-example. The point `(1, 0, 0)` of the circle does not lie in the complement of the
unknot. -/
theorem notMem_complement_unknot :
    (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∉ unknot.complement := by
  intro h
  have h' : (!₂[1, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ (unknot.complement : Set _) := h
  rw [coe_complement_unknot] at h'
  exact h' (by simp)

/-- Non-example. No point of either circle of the Hopf link lies in the complement of the
Hopf link. -/
theorem hopfLink_apply_notMem_complement (i : Fin 2) (t : ℝ) :
    hopfLink i t ∉ hopfLink.complement :=
  apply_notMem_complement hopfLink i t

/-- The source's case. In the 3-sphere the complement of a link is the set of the points of the
sphere that are not on the link. -/
theorem coe_complement_sphere
    (L : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    (L.complement : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      Set.univ \ ⋃ i, Set.range (L i) := by
  rw [← Set.compl_eq_univ_sdiff]
  rfl

/-- Example. For a link of `ℝ³` seen in the 3-sphere, a point of `ℝ³` lies in the complement in
the sphere exactly when it lies in the complement in `ℝ³`. -/
theorem stereoInv_mem_complement_toSphere (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (x : EuclideanSpace ℝ (Fin 3)) : stereoInv x ∈ L.toSphere.complement ↔ x ∈ L.complement := by
  simp only [mem_complement, toSphere_apply]
  exact forall₂_congr fun i t => not_congr stereoInv_injective.eq_iff

/-- Example. For a link of `ℝ³` seen in the 3-sphere, the point at infinity lies in the
complement: the complement in the sphere is the complement in `ℝ³` with one point added. -/
theorem coe_complement_toSphere (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    (L.toSphere.complement : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      stereoInv '' (L.complement : Set (EuclideanSpace ℝ (Fin 3))) ∪
        {y | (y : EuclideanSpace ℝ (Fin 4)) 3 = 1} := by
  ext y
  simp only [SetLike.mem_coe, Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · intro hy
    by_cases h3 : (y : EuclideanSpace ℝ (Fin 4)) 3 = 1
    · exact Or.inr h3
    · have hr : y ∈ Set.range stereoInv := by
        rw [range_stereoInv]
        exact h3
      obtain ⟨x, rfl⟩ := hr
      exact Or.inl ⟨x, (stereoInv_mem_complement_toSphere L x).1 hy, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | h3)
    · exact (stereoInv_mem_complement_toSphere L x).2 hx
    · rw [mem_complement]
      intro i t h
      have h' : ((L.toSphere i t : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
          EuclideanSpace ℝ (Fin 4)) 3 = 1 := by rw [h]; exact h3
      rw [toSphere_apply] at h'
      exact stereoInv_apply_three_ne_one _ h'

/-! ### Homeomorphisms of complements -/

/-- Property. A homeomorphism of the ambient manifold that carries the image of one link onto
the image of another restricts to a homeomorphism of their complements. -/
theorem nonempty_homeomorph_complement_of_image_eq {m : ℕ} (L : Link I M n) (L' : Link I M m)
    (φ : M ≃ₜ M) (h : φ '' L.carrier = L'.carrier) :
    Nonempty (L.complement ≃ₜ L'.complement) := by
  refine ⟨φ.subtype fun x => ?_⟩
  show x ∈ L.carrierᶜ ↔ φ x ∈ L'.carrierᶜ
  rw [← h, Set.mem_compl_iff, Set.mem_compl_iff, φ.injective.mem_set_image]

/-- Property of the source, in its setting. Isotopic links of the 3-sphere have homeomorphic
complements. -/
theorem nonempty_homeomorph_complement_of_isotopic_sphere
    {L L' : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L') :
    Nonempty (L.complement ≃ₜ L'.complement) := by
  obtain ⟨φ, hφ⟩ := h.exists_homeomorph_sphere
  exact nonempty_homeomorph_complement_of_image_eq L L' φ (image_carrier_eq_of_forall hφ)

/-- Property. Isotopic links of `ℝ³` have homeomorphic complements. -/
theorem nonempty_homeomorph_complement_of_isotopic
    {L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (h : L.IsotopicB L') :
    Nonempty (L.complement ≃ₜ L'.complement) := by
  obtain ⟨φ, hφ⟩ := h.exists_homeomorph_image_carrier
  exact nonempty_homeomorph_complement_of_image_eq L L' φ hφ

/-- Property of the source. A link of `ℝ³` and its mirror image have homeomorphic complements:
the reflection restricts to a homeomorphism. -/
theorem nonempty_homeomorph_complement_mirror (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    Nonempty (L.complement ≃ₜ L.mirror.complement) :=
  nonempty_homeomorph_complement_of_image_eq L L.mirror mirrorMap.toHomeomorph
    (L.carrier_map _ _ _ _).symm

/-- Property of the source. The complement of a link in a 3-manifold is homeomorphic to the
interior of its exterior with respect to any tube. -/
theorem nonempty_complement_homeomorph_interior_exterior {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [T2Space N] {K : Link (𝓡 3) N n}
    (T : Tube K) : Nonempty (K.complement ≃ₜ interior T.exterior) :=
  T.nonempty_complement_homeomorph_interior_exterior

end ComplementSanity

end Knot
