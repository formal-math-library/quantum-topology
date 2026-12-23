/-
Tests for the link of the 3-sphere associated to a link of Euclidean 3-space.
-/
import Canon.Knot.AssociatedSphereLink
import Canon.Knot.Sphere.Sanity

/-!
# Tests for `Knot.Link.associatedSphereLink`

* The components in coordinates, `x ↦ (2x, ‖x‖² - 1) / (‖x‖² + 1)`; a link of the 3-sphere with
  these components is the associated link, so the choice in the definition is harmless; the
  associated link is `Knot.Link.toSphere`, the image under `Knot.stereoInv`.
* Examples: the plane circle goes to a great circle; the two components of the Hopf link and a
  point of the trefoil are computed.
* The map: the unit sphere of `ℝ³` is the equator, the pole `(0, 0, 0, 1)` is never met, the
  stereographic projection from the pole gives the link of `ℝ³` back, and the image of the
  associated link is the image of the link.  The complement is taken in the 3-sphere: it
  contains the pole.
* Labels and orientations are carried over: sublinks, components, relabellings and reversals;
  the mirror image in `ℝ³` goes to a mirror image in `ℝ⁴`.
* A great circle through the pole is not the associated link of a knot of `ℝ³`, but is isotopic
  to that of the unknot; every link of the 3-sphere is isotopic to an associated link, and two
  links of `ℝ³` are isotopic exactly when their associated links are, so a link of `ℝ³` and its
  associated link can stand for each other: the trefoil stays knotted, the Hopf link stays
  linked and different from its mirror image.  The pole may be moved, and the group of a knot
  does not change.
-/

namespace Knot

namespace AssociatedSphereLinkSanity

open scoped Manifold ContDiff

open Metric

/-! ### The components, uniqueness, and the link `toSphere` -/

/-- The components in coordinates: the point `x = L i t` goes to
`(2x₀, 2x₁, 2x₂, ‖x‖² - 1) / (‖x‖² + 1)`. -/
theorem coe_associatedSphereLink_apply {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (t : ℝ) :
    (L.associatedSphereLink i t : EuclideanSpace ℝ (Fin 4)) =
      !₂[2 * L i t 0 / (‖L i t‖ ^ 2 + 1), 2 * L i t 1 / (‖L i t‖ ^ 2 + 1),
        2 * L i t 2 / (‖L i t‖ ^ 2 + 1), (‖L i t‖ ^ 2 - 1) / (‖L i t‖ ^ 2 + 1)] := by
  rw [show (L.associatedSphereLink i t : EuclideanSpace ℝ (Fin 4)) = _ from
    Classical.choose_spec L.exists_sphere_apply_eq i t]
  ext j
  fin_cases j <;> simp [div_eq_inv_mul]

/-- A link of the 3-sphere whose components are at the points `(2x, ‖x‖² - 1) / (‖x‖² + 1)` is
the associated link: nothing depends on the choice made in the definition. -/
theorem eq_associatedSphereLink {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (h : ∀ i t, (K i t : EuclideanSpace ℝ (Fin 4)) =
      !₂[2 * L i t 0 / (‖L i t‖ ^ 2 + 1), 2 * L i t 1 / (‖L i t‖ ^ 2 + 1),
        2 * L i t 2 / (‖L i t‖ ^ 2 + 1), (‖L i t‖ ^ 2 - 1) / (‖L i t‖ ^ 2 + 1)]) :
    K = L.associatedSphereLink :=
  Link.eq_of_coe_apply_eq fun i t => (h i t).trans (coe_associatedSphereLink_apply L i t).symm

/-- The associated link is the link `L.toSphere`, the image of `L` under the map
`stereoInv`. -/
theorem associatedSphereLink_eq_toSphere {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) : L.associatedSphereLink = L.toSphere :=
  (eq_associatedSphereLink L L.toSphere (Link.coe_toSphere_apply L)).symm

/-- Each point of the associated link is the image under the inverse stereographic projection
`stereoInv` of the point of the link with the same label and parameter. -/
theorem associatedSphereLink_apply {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (t : ℝ) : L.associatedSphereLink i t = stereoInv (L i t) := by
  rw [associatedSphereLink_eq_toSphere, Link.toSphere_apply]

/-! ### Examples -/

/-- Example: the associated link of the plane circle `t ↦ (cos t, sin t, 0)` is the great circle
`t ↦ (cos t, sin t, 0, 0)`, with the same parametrization. -/
theorem associatedSphereLink_unknot (i : Fin 1) (t : ℝ) :
    (unknot.associatedSphereLink i t : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos t, Real.sin t, 0, 0] := by
  rw [associatedSphereLink_eq_toSphere, SphereSanity.toSphere_unknot]

/-- Example: the image of the associated link of the unknot is the unknot of the 3-sphere, the
great circle of the points whose last two coordinates vanish. -/
theorem associatedSphereLink_unknot_carrier :
    unknot.associatedSphereLink.carrier = sphereUnknot := by
  rw [associatedSphereLink_eq_toSphere, SphereSanity.toSphere_unknot_carrier]

/-- Example: the first component of the Hopf link goes to the great circle
`t ↦ (cos t, sin t, 0, 0)`. -/
theorem associatedSphereLink_hopfLink_zero (t : ℝ) :
    (hopfLink.associatedSphereLink 0 t : EuclideanSpace ℝ (Fin 4)) =
      !₂[Real.cos t, Real.sin t, 0, 0] := by
  rw [associatedSphereLink_eq_toSphere, SphereSanity.toSphere_hopfLink_zero]

/-- Example: the second component `t ↦ (1 + cos t, 0, sin t)` of the Hopf link goes to the circle
`t ↦ (2 (1 + cos t), 0, 2 sin t, 1 + 2 cos t) / (3 + 2 cos t)`. -/
theorem associatedSphereLink_hopfLink_one (t : ℝ) :
    (hopfLink.associatedSphereLink 1 t : EuclideanSpace ℝ (Fin 4)) =
      !₂[2 * (1 + Real.cos t) / (3 + 2 * Real.cos t), 0, 2 * Real.sin t / (3 + 2 * Real.cos t),
        (1 + 2 * Real.cos t) / (3 + 2 * Real.cos t)] := by
  rw [associatedSphereLink_eq_toSphere, SphereSanity.toSphere_hopfLink_one]

/-- Value: the point `(3, 0, 0)` of the left trefoil, outside the unit ball, goes to the point
`(3/5, 0, 0, 4/5)` of the hemisphere of the pole. -/
theorem associatedSphereLink_leftTrefoil_zero :
    (leftTrefoil.associatedSphereLink 0 0 : EuclideanSpace ℝ (Fin 4)) =
      !₂[3 / 5, 0, 0, 4 / 5] := by
  rw [associatedSphereLink_eq_toSphere, SphereSanity.toSphere_leftTrefoil_zero]

/-! ### The map, the image and the complement -/

/-- The unit sphere of `ℝ³` is the equator of the 3-sphere: where the link is at distance `1` from
the origin, the associated link is at the same point `(x₀, x₁, x₂, 0)` of the hyperplane
`x₃ = 0`. -/
theorem associatedSphereLink_of_norm_eq_one {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) (t : ℝ) (h : ‖L i t‖ = 1) :
    (L.associatedSphereLink i t : EuclideanSpace ℝ (Fin 4)) = !₂[L i t 0, L i t 1, L i t 2, 0] := by
  rw [associatedSphereLink_eq_toSphere, SphereSanity.toSphere_of_norm_eq_one L i t h]

/-- The associated link does not pass through the pole `(0, 0, 0, 1)`, the point at infinity of
`ℝ³`. -/
theorem associatedSphereLink_ne_pole {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (t : ℝ) :
    (L.associatedSphereLink i t : EuclideanSpace ℝ (Fin 4)) ≠ !₂[0, 0, 0, 1] := by
  rw [associatedSphereLink_eq_toSphere]
  exact SphereSanity.toSphere_ne_pole L i t

/-- The stereographic projection from the pole, `y ↦ (y₀, y₁, y₂) / (1 - y₃)`, gives the link of
`ℝ³` back. -/
theorem associatedSphereLink_project {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (t : ℝ) :
    (1 - (L.associatedSphereLink i t : EuclideanSpace ℝ (Fin 4)) 3)⁻¹ •
        (!₂[(L.associatedSphereLink i t : EuclideanSpace ℝ (Fin 4)) 0,
          (L.associatedSphereLink i t : EuclideanSpace ℝ (Fin 4)) 1,
          (L.associatedSphereLink i t : EuclideanSpace ℝ (Fin 4)) 2] :
            EuclideanSpace ℝ (Fin 3)) = L i t := by
  rw [associatedSphereLink_eq_toSphere]
  exact SphereSanity.toSphere_project L i t

/-- The image of the associated link is the image `σ(L)` of the link under the inverse
stereographic projection. -/
theorem associatedSphereLink_carrier {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.associatedSphereLink.carrier = stereoInv '' L.carrier := by
  rw [associatedSphereLink_eq_toSphere, Link.carrier_toSphere]

/-- The complement of the associated link is the complement of `σ(L)` in the 3-sphere. -/
theorem associatedSphereLink_complement {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    (L.associatedSphereLink.complement : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      (stereoInv '' L.carrier)ᶜ := by
  rw [← associatedSphereLink_carrier]
  rfl

/-- The complement is taken in the 3-sphere and not in `ℝ³`: it contains the pole, which is not
a point of `ℝ³`. -/
theorem pole_mem_complement_associatedSphereLink {n : ℕ}
    (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (N : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hN : (N : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, 0, 1]) :
    N ∈ L.associatedSphereLink.complement ∧ N ∉ Set.range stereoInv := by
  refine ⟨(Link.mem_complement _ N).2 fun i t h => ?_, ?_⟩
  · exact associatedSphereLink_ne_pole L i t ((congrArg Subtype.val h).trans hN)
  · rintro ⟨x, rfl⟩
    apply stereoInv_apply_three_ne_one x
    rw [hN]
    rfl

/-! ### Labels and orientations -/

/-- The sublinks of the associated link are the associated links of the sublinks. -/
theorem associatedSphereLink_sublink {m n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (f : Fin m ↪ Fin n) :
    (L.sublink f).associatedSphereLink = L.associatedSphereLink.sublink f := by
  rw [associatedSphereLink_eq_toSphere, associatedSphereLink_eq_toSphere, Link.toSphere_sublink]

/-- The `i`-th component of the associated link is the associated knot of the `i`-th component:
the components correspond, with their labels. -/
theorem associatedSphereLink_component {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) : (L.component i).associatedSphereLink = L.associatedSphereLink.component i := by
  rw [associatedSphereLink_eq_toSphere, associatedSphereLink_eq_toSphere,
    Link.toSphere_component]

/-- Relabelling the components commutes with the passage to the associated link. -/
theorem associatedSphereLink_reindex {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (σ : Equiv.Perm (Fin n)) :
    (L.reindex σ).associatedSphereLink = L.associatedSphereLink.reindex σ := by
  rw [associatedSphereLink_eq_toSphere, associatedSphereLink_eq_toSphere, Link.toSphere_reindex]

/-- Reversing some components commutes with the passage to the associated link: each component
of the associated link has the orientation of the corresponding component. -/
theorem associatedSphereLink_reorient {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (ε : Fin n → Bool) :
    (L.reorient ε).associatedSphereLink = L.associatedSphereLink.reorient ε := by
  rw [associatedSphereLink_eq_toSphere, associatedSphereLink_eq_toSphere, Link.toSphere_reorient]

/-- The associated link of the reverse of a link is the reverse of its associated link. -/
theorem associatedSphereLink_reverse {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.reverse.associatedSphereLink = L.associatedSphereLink.reverse := by
  rw [associatedSphereLink_eq_toSphere, associatedSphereLink_eq_toSphere, Link.toSphere_reverse]

/-- The mirror image in the plane `z = 0` of `ℝ³` goes to the mirror image in the hyperplane
`x₂ = 0` of `ℝ⁴`. -/
theorem associatedSphereLink_mirror {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (t : ℝ) :
    (L.mirror.associatedSphereLink i t : EuclideanSpace ℝ (Fin 4)) =
      !₂[(L.associatedSphereLink i t : EuclideanSpace ℝ (Fin 4)) 0,
        (L.associatedSphereLink i t : EuclideanSpace ℝ (Fin 4)) 1,
        -(L.associatedSphereLink i t : EuclideanSpace ℝ (Fin 4)) 2,
        (L.associatedSphereLink i t : EuclideanSpace ℝ (Fin 4)) 3] := by
  rw [associatedSphereLink_eq_toSphere, associatedSphereLink_eq_toSphere]
  exact SphereSanity.toSphere_mirror L i t

/-! ### Links of the 3-sphere and links of `ℝ³` -/

/-- Non-example: the great circle `t ↦ (0, 0, sin t, cos t)` is a knot of the 3-sphere through
the pole, so it is not the associated link of a knot of `ℝ³`. -/
theorem associatedSphereLink_ne_poleCircle (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.associatedSphereLink ≠ Link.poleCircle := by
  rw [associatedSphereLink_eq_toSphere]
  exact Link.toSphere_ne_poleCircle K

/-- The great circle through the pole is nevertheless isotopic to the associated link of the
unknot of `ℝ³`. -/
theorem poleCircle_isotopic_associatedSphereLink_unknot :
    Link.poleCircle.IsotopicB unknot.associatedSphereLink := by
  rw [associatedSphereLink_eq_toSphere]
  exact Link.poleCircle_isotopic_unknot_toSphere

/-- Distinct links of `ℝ³` have distinct associated links. -/
theorem associatedSphereLink_injective {n : ℕ} :
    Function.Injective
      (Link.associatedSphereLink : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n →
        Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) := fun L L' h =>
  Link.toSphere_injective
    (by rw [← associatedSphereLink_eq_toSphere, ← associatedSphereLink_eq_toSphere, h])

/-- Two links of `ℝ³` are isotopic if and only if their associated links are isotopic in the
3-sphere. -/
theorem associatedSphereLink_isotopic_iff {n : ℕ}
    (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.associatedSphereLink.IsotopicB L'.associatedSphereLink ↔ L.IsotopicB L' := by
  rw [associatedSphereLink_eq_toSphere, associatedSphereLink_eq_toSphere]
  exact Link.isotopic_toSphere_iff

/-- Two links of `ℝ³` are equivalent as oriented links if and only if their associated links are
so in the 3-sphere. -/
theorem associatedSphereLink_equivalent_iff {n : ℕ}
    (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.associatedSphereLink.Equivalent L'.associatedSphereLink ↔ L.Equivalent L' := by
  rw [associatedSphereLink_eq_toSphere, associatedSphereLink_eq_toSphere]
  exact Link.equivalent_toSphere_iff

/-- Every link of the 3-sphere is isotopic to the associated link of a link of `ℝ³`. -/
theorem exists_isotopic_associatedSphereLink {n : ℕ}
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, K.IsotopicB L.associatedSphereLink := by
  obtain ⟨L, hL⟩ := Link.exists_isotopic_toSphere K
  exact ⟨L, by rw [associatedSphereLink_eq_toSphere]; exact hL⟩

/-- The trefoil stays knotted in the 3-sphere: its associated link is not isotopic to that of
the unknot. -/
theorem associatedSphereLink_leftTrefoil_not_isotopic_unknot :
    ¬ leftTrefoil.associatedSphereLink.IsotopicB unknot.associatedSphereLink := by
  rw [associatedSphereLink_eq_toSphere, associatedSphereLink_eq_toSphere]
  exact SphereSanity.toSphere_leftTrefoil_not_isotopic_unknot

/-- The Hopf link stays linked in the 3-sphere: its associated link is not isotopic to that of
the trivial link with two components. -/
theorem associatedSphereLink_hopfLink_not_isotopic_unlink :
    ¬ hopfLink.associatedSphereLink.IsotopicB (unlink 2).associatedSphereLink := by
  rw [associatedSphereLink_eq_toSphere, associatedSphereLink_eq_toSphere]
  exact SphereSanity.toSphere_hopfLink_not_isotopic_unlink

/-- Mirror images stay distinct in the 3-sphere: the associated links of the Hopf link and of its
mirror image are not equivalent as oriented links. -/
theorem associatedSphereLink_hopfLink_not_equivalent_mirror :
    ¬ hopfLink.associatedSphereLink.Equivalent hopfLink.mirror.associatedSphereLink := by
  rw [associatedSphereLink_eq_toSphere, associatedSphereLink_eq_toSphere]
  exact SphereSanity.toSphere_hopfLink_not_equivalent_mirror

/-- The position of the pole does not matter: for every point `p` of the 3-sphere there is a
linear isometry `B` of `ℝ⁴` carrying the pole `(0, 0, 0, 1)` to `p` such that, for every link `L`
of `ℝ³`, the link `t ↦ B (L.associatedSphereLink i t)` is isotopic to the associated link. -/
theorem associatedSphereLink_pole_harmless (p : EuclideanSpace ℝ (Fin 4)) (hp : ‖p‖ = 1) :
    ∃ B : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      B (EuclideanSpace.single 3 1) = p ∧
        ∀ (n : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
          ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
            (∀ i t, (K i t : EuclideanSpace ℝ (Fin 4)) = B (L.associatedSphereLink i t)) ∧
              K.IsotopicB L.associatedSphereLink := by
  obtain ⟨B, hB, h⟩ := SphereSanity.toSphere_pole_harmless p hp
  refine ⟨B, hB, fun n L => ?_⟩
  rw [associatedSphereLink_eq_toSphere]
  exact h n L

/-- The group of a knot is the same in `ℝ³` and in the 3-sphere: the fundamental groups of the
complement of a knot of `ℝ³` and of the complement of its associated knot are isomorphic, at
all base points. -/
theorem associatedSphereLink_knotGroup (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (x : ↥(Set.range (K 0))ᶜ) (y : ↥K.associatedSphereLink.complement) :
    Nonempty (FundamentalGroup ↥K.associatedSphereLink.complement y ≃*
      FundamentalGroup ↥(Set.range (K 0))ᶜ x) := by
  revert y
  rw [associatedSphereLink_eq_toSphere]
  exact fun y => SphereSanity.toSphere_knotGroup K x y

end AssociatedSphereLinkSanity

end Knot
