/-
Tests for the passage `Knot.Link.toSphere` from links in `ℝ³` to links in the 3-sphere.
-/
import Canon.Knot.Sphere
import Canon.Knot.Standard
import Canon.Knot.SphereUnknot
import Canon.Lemmas.Kirby.HopfLinking
import Canon.Lemmas.Knot.LinkingIntegral
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereEquivalence
import Canon.Lemmas.Knot.StereographicOrientation
import Canon.Lemmas.Knot.SumHomCount
import Canon.Lemmas.Knot.TrefoilKnotted

/-!
# Tests for `Knot.Link.toSphere`

* Examples: the image of the plane circle is the great circle `t ↦ (cos t, sin t, 0, 0)`, whose
  image is the unknot of the 3-sphere; the two components of the Hopf link and a point of the
  trefoil are computed.
* The closed formula for the components, the image, the unit sphere of `ℝ³` as the equator, and
  the fact that the pole `(0, 0, 0, 1)` is never met; a great circle through the pole is a knot of
  the 3-sphere that is not of the form `K.toSphere`, but it is isotopic to the image of the unknot.
* The position of the pole does not matter: a rotation of the sphere that moves the pole to any
  other point carries `L.toSphere` to an isotopic link.
* Compatibility with sublinks, components, relabellings, reversals and mirror images.
* `toSphere` is injective, and it induces a bijection on isotopy classes: two links of `ℝ³` are
  isotopic in the 3-sphere exactly when they are isotopic in `ℝ³`, and every link of the 3-sphere
  is isotopic to the image of a link of `ℝ³`.  So the trefoil stays knotted, the Hopf link stays
  linked and stays different from its mirror image.
* Chirality: a link of `ℝ³` whose image is isotopic to two fibres of the Hopf fibration of the
  unit sphere of `ℂ²` has linking number `+1`.
* The group of a knot is the same in `ℝ³` and in the 3-sphere.
* The 3-sphere has the orientation of the boundary of the unit ball of `ℝ⁴`: the map behind
  `toSphere` carries the orientation of `ℝ³` to it and not to the opposite one.
-/

namespace Knot

namespace SphereSanity

open scoped Manifold ContDiff
open Metric

/-- Example: the image of the plane circle `t ↦ (cos t, sin t, 0)` is the great circle
`t ↦ (cos t, sin t, 0, 0)`, with the same parametrization. -/
theorem toSphere_unknot (i : Fin 1) (t : ℝ) :
    (unknot.toSphere i t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0] :=
  Link.coe_unknot_toSphere_apply i t

/-- Example: the image of the unknot of `ℝ³` is, as a set, the unknot of the 3-sphere: the great
circle of the points whose last two coordinates vanish. -/
theorem toSphere_unknot_carrier : unknot.toSphere.carrier = sphereUnknot := by
  have h : unknot.carrier = Set.range unknotCurve := by
    ext x
    simp only [Link.carrier, Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨_, t, rfl⟩
      exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨0, t, rfl⟩
  rw [Link.carrier_toSphere, h, stereoInv_image_range_unknotCurve]
  rfl

/-- Example: the first component of the Hopf link goes to the great circle
`t ↦ (cos t, sin t, 0, 0)`. -/
theorem toSphere_hopfLink_zero (t : ℝ) :
    (hopfLink.toSphere 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0] :=
  toSphere_unknot 0 t

/-- Example: the second component `t ↦ (1 + cos t, 0, sin t)` of the Hopf link goes to the circle
`t ↦ (2 (1 + cos t), 0, 2 sin t, 1 + 2 cos t) / (3 + 2 cos t)`. -/
theorem toSphere_hopfLink_one (t : ℝ) :
    (hopfLink.toSphere 1 t : EuclideanSpace ℝ (Fin 4)) =
      !₂[2 * (1 + Real.cos t) / (3 + 2 * Real.cos t), 0, 2 * Real.sin t / (3 + 2 * Real.cos t),
        (1 + 2 * Real.cos t) / (3 + 2 * Real.cos t)] := by
  have h1 : hopfLink 1 t = !₂[1 + Real.cos t, 0, Real.sin t] := rfl
  have h2 : ‖hopfLink 1 t‖ ^ 2 = 2 + 2 * Real.cos t := by
    rw [norm_sq_eq_sum_three, h1]
    simp
    nlinarith [Real.sin_sq_add_cos_sq t]
  rw [Link.coe_toSphere_apply, h2, h1]
  ext j
  fin_cases j <;> simp <;> ring

/-- Value: a point of the second component of the Hopf link above the plane of the first. -/
theorem toSphere_hopfLink_one_pi_div_two :
    (hopfLink.toSphere 1 (Real.pi / 2) : EuclideanSpace ℝ (Fin 4)) =
      !₂[2 / 3, 0, 2 / 3, 1 / 3] := by
  rw [toSphere_hopfLink_one]
  ext j
  fin_cases j <;> simp

/-- Value: the second component of the Hopf link passes through the origin of `ℝ³`, which goes to
the point `(0, 0, 0, -1)` opposite to the pole. -/
theorem toSphere_hopfLink_one_pi :
    (hopfLink.toSphere 1 Real.pi : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, 0, -1] := by
  rw [toSphere_hopfLink_one]
  ext j
  fin_cases j <;> norm_num

/-- Value: the point `(3, 0, 0)` of the left trefoil, outside the unit ball, goes to the point
`(3/5, 0, 0, 4/5)` of the hemisphere of the pole. -/
theorem toSphere_leftTrefoil_zero :
    (leftTrefoil.toSphere 0 0 : EuclideanSpace ℝ (Fin 4)) = !₂[3 / 5, 0, 0, 4 / 5] := by
  have h1 : leftTrefoil 0 0 = !₂[3, 0, 0] := by
    change trefoilCurve 0 = _
    ext j
    fin_cases j <;> norm_num [trefoilCurve]
  rw [Link.coe_toSphere_apply, norm_sq_eq_sum_three, h1]
  ext j
  fin_cases j <;> simp <;> norm_num

/-- The closed formula: the point `x = L i t` goes to `(2x, ‖x‖² - 1) / (‖x‖² + 1)`. -/
theorem toSphere_formula {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (t : ℝ) :
    (L.toSphere i t : EuclideanSpace ℝ (Fin 4)) =
      !₂[2 * L i t 0 / (‖L i t‖ ^ 2 + 1), 2 * L i t 1 / (‖L i t‖ ^ 2 + 1),
        2 * L i t 2 / (‖L i t‖ ^ 2 + 1), (‖L i t‖ ^ 2 - 1) / (‖L i t‖ ^ 2 + 1)] :=
  Link.coe_toSphere_apply L i t

/-- The unit sphere of `ℝ³` is the equator of the 3-sphere: where the link is at distance `1` from
the origin, its image is the same point `(x₀, x₁, x₂, 0)` of the hyperplane `x₃ = 0`. -/
theorem toSphere_of_norm_eq_one {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (t : ℝ) (h : ‖L i t‖ = 1) :
    (L.toSphere i t : EuclideanSpace ℝ (Fin 4)) = !₂[L i t 0, L i t 1, L i t 2, 0] :=
  Link.coe_toSphere_apply_of_norm_eq_one L h

/-- The stereographic projection from the pole, `y ↦ (y₀, y₁, y₂) / (1 - y₃)`, gives the link of
`ℝ³` back. -/
theorem toSphere_project {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (t : ℝ) :
    (1 - (L.toSphere i t : EuclideanSpace ℝ (Fin 4)) 3)⁻¹ •
        (!₂[(L.toSphere i t : EuclideanSpace ℝ (Fin 4)) 0,
          (L.toSphere i t : EuclideanSpace ℝ (Fin 4)) 1,
          (L.toSphere i t : EuclideanSpace ℝ (Fin 4)) 2] : EuclideanSpace ℝ (Fin 3)) = L i t :=
  stereoProj_stereoInv (L i t)

/-- The image of `L.toSphere` is the image of `L` under the inverse stereographic projection. -/
theorem toSphere_carrier {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.toSphere.carrier = stereoInv '' L.carrier :=
  Link.carrier_toSphere L

/-- A link that comes from `ℝ³` does not pass through the pole `(0, 0, 0, 1)`. -/
theorem toSphere_ne_pole {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (t : ℝ) : (L.toSphere i t : EuclideanSpace ℝ (Fin 4)) ≠ !₂[0, 0, 0, 1] := by
  intro h
  apply stereoInv_apply_three_ne_one (L i t)
  rw [show stereoInv (L i t) = L.toSphere i t from rfl, h]
  rfl

/-- Non-example: the great circle `t ↦ (0, 0, sin t, cos t)` is a knot of the 3-sphere through
the pole, so it is not of the form `K.toSphere`. -/
theorem toSphere_ne_poleCircle (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.toSphere ≠ Link.poleCircle :=
  Link.toSphere_ne_poleCircle K

/-- The great circle through the pole, which is not of the form `K.toSphere`, is nevertheless
isotopic to the image of the unknot of `ℝ³`: it is an unknot of the 3-sphere. -/
theorem poleCircle_isotopic_toSphere_unknot : Link.poleCircle.IsotopicB unknot.toSphere :=
  Link.poleCircle_isotopic_unknot_toSphere

/-- The position of the pole does not matter: for every point `p` of the 3-sphere there is a
linear isometry `B` of `ℝ⁴` carrying the pole `(0, 0, 0, 1)` to `p` such that, for every link `L`
of `ℝ³`, the link `t ↦ B (L.toSphere i t)` is isotopic to `L.toSphere`. -/
theorem toSphere_pole_harmless (p : EuclideanSpace ℝ (Fin 4)) (hp : ‖p‖ = 1) :
    ∃ B : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4),
      B (EuclideanSpace.single 3 1) = p ∧
        ∀ (n : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n),
          ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n,
            (∀ i t, (K i t : EuclideanSpace ℝ (Fin 4)) = B (L.toSphere i t)) ∧
              K.IsotopicB L.toSphere := by
  obtain ⟨B, hB, h⟩ := Link.exists_isometry_pole_forall_isotopic p hp
  exact ⟨B, hB, fun n L => h n L.toSphere⟩

/-- The sublinks of `L.toSphere` are the images of the sublinks of `L`. -/
theorem toSphere_sublink {m n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (f : Fin m ↪ Fin n) : (L.sublink f).toSphere = L.toSphere.sublink f :=
  Link.toSphere_sublink L f

/-- The components of `L.toSphere` are the images of the components of `L`, with the same
labels. -/
theorem toSphere_component {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n) :
    (L.component i).toSphere = L.toSphere.component i :=
  Link.toSphere_component L i

/-- Relabelling the components commutes with `toSphere`. -/
theorem toSphere_reindex {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (σ : Equiv.Perm (Fin n)) : (L.reindex σ).toSphere = L.toSphere.reindex σ :=
  Link.toSphere_reindex L σ

/-- Reversing some components commutes with `toSphere`: orientations are kept. -/
theorem toSphere_reorient {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (ε : Fin n → Bool) : (L.reorient ε).toSphere = L.toSphere.reorient ε :=
  Link.toSphere_reorient L ε

/-- Reversing all components commutes with `toSphere`. -/
theorem toSphere_reverse {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.reverse.toSphere = L.toSphere.reverse :=
  Link.toSphere_reverse L

/-- The mirror image in the plane `z = 0` of `ℝ³` goes to the mirror image in the hyperplane
`x₂ = 0` of `ℝ⁴`. -/
theorem toSphere_mirror {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (i : Fin n)
    (t : ℝ) :
    (L.mirror.toSphere i t : EuclideanSpace ℝ (Fin 4)) =
      !₂[(L.toSphere i t : EuclideanSpace ℝ (Fin 4)) 0,
        (L.toSphere i t : EuclideanSpace ℝ (Fin 4)) 1,
        -(L.toSphere i t : EuclideanSpace ℝ (Fin 4)) 2,
        (L.toSphere i t : EuclideanSpace ℝ (Fin 4)) 3] := by
  have h1 : L.mirror i t = !₂[L i t 0, L i t 1, -L i t 2] := rfl
  have h2 : ‖L.mirror i t‖ ^ 2 = ‖L i t‖ ^ 2 := by
    rw [norm_sq_eq_sum_three, norm_sq_eq_sum_three, h1]
    simp
  rw [Link.coe_toSphere_apply, Link.coe_toSphere_apply, h2, h1]
  ext j
  fin_cases j
  · simp
  · simp
  · simp
    ring
  · simp

/-- Distinct links of `ℝ³` give distinct links of the 3-sphere. -/
theorem toSphere_injective {n : ℕ} :
    Function.Injective
      (Link.toSphere : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n →
        Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :=
  Link.toSphere_injective

/-- Two links of `ℝ³` are isotopic in the 3-sphere if and only if they are isotopic in `ℝ³`. -/
theorem toSphere_isotopic_iff {n : ℕ} (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.toSphere.IsotopicB L'.toSphere ↔ L.IsotopicB L' :=
  Link.isotopic_toSphere_iff

/-- The trefoil stays knotted in the 3-sphere: its image is not isotopic to the image of the
unknot. -/
theorem toSphere_leftTrefoil_not_isotopic_unknot :
    ¬ leftTrefoil.toSphere.IsotopicB unknot.toSphere := fun h =>
  not_isotopic_leftTrefoil_unknot (Link.isotopic_toSphere_iff.1 h)

/-- The Hopf link stays linked in the 3-sphere: its image is not isotopic to the image of the
trivial link with two components. -/
theorem toSphere_hopfLink_not_isotopic_unlink :
    ¬ hopfLink.toSphere.IsotopicB (unlink 2).toSphere := fun h =>
  not_isotopic_hopfLink_unlink (Link.isotopic_toSphere_iff.1 h)

/-- Mirror images stay distinct in the 3-sphere: the images of the Hopf link and of its mirror
image are not equivalent as oriented links. -/
theorem toSphere_hopfLink_not_equivalent_mirror :
    ¬ hopfLink.toSphere.Equivalent hopfLink.mirror.toSphere := fun h =>
  not_equivalent_hopfLink_mirror (Link.equivalent_toSphere_iff.1 h)

/-- Every link of the 3-sphere is isotopic to the image of a link of `ℝ³`. -/
theorem exists_isotopic_toSphere {n : ℕ}
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, K.IsotopicB L.toSphere :=
  Link.exists_isotopic_toSphere K

/-- Two links of `ℝ³` are equivalent as oriented links in the 3-sphere if and only if they are so
in `ℝ³`. -/
theorem toSphere_equivalent_iff {n : ℕ} (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.toSphere.Equivalent L'.toSphere ↔ L.Equivalent L' :=
  Link.equivalent_toSphere_iff

/-- Two links of `ℝ³` are equivalent as unoriented links in the 3-sphere if and only if they are
so in `ℝ³`. -/
theorem toSphere_unorientedEquivalent_iff {n : ℕ}
    (L L' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) :
    L.toSphere.UnorientedEquivalent L'.toSphere ↔ L.UnorientedEquivalent L' :=
  Link.unorientedEquivalent_toSphere_iff

/-- In terms of Mathlib's stereographic chart from the pole `(0, 0, 0, 1)`, whose target is the
hyperplane orthogonal to the pole and which maps the equator to the sphere of radius `2`: the
point `x = L i t` goes to the inverse image of `2 (x₀, x₁, x₂, 0)`. -/
theorem toSphere_eq_stereographic_symm {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)
    (i : Fin n) (t : ℝ)
    (hv : ‖(EuclideanSpace.single 3 1 : EuclideanSpace ℝ (Fin 4))‖ = 1) :
    L.toSphere i t =
      (stereographic hv).symm
        ⟨(2 : ℝ) • !₂[L i t 0, L i t 1, L i t 2, 0], two_smul_mem_orthogonal_pole (L i t)⟩ :=
  stereoInv_eq_stereographic_symm (L i t) hv

/-- Chirality.  The two fibres `t ↦ (e^{it}, 0)` and `t ↦ (0, e^{it})` of the Hopf fibration of
the unit sphere of `ℂ² = ℝ⁴` form a link of the 3-sphere; it is isotopic to the image of a link
of `ℝ³`, and every link of `ℝ³` whose image is isotopic to it has linking number `+1`.  So the
image of the Hopf link `hopfLink`, whose linking number is `-1`, is not isotopic to the link of
the two fibres. -/
theorem toSphere_hopfFibres :
    ∃ K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 2,
      (∀ t, (K 0 t : EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0]) ∧
        (∀ t, (K 1 t : EuclideanSpace ℝ (Fin 4)) = !₂[0, 0, Real.cos t, Real.sin t]) ∧
        (∃ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2, K.IsotopicB L.toSphere) ∧
        (∀ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
          K.IsotopicB L.toSphere → L.linkingNumber 0 1 = 1) ∧
        hopfLink.linkingNumber 0 1 = -1 ∧ ¬ K.IsotopicB hopfLink.toSphere := by
  have hall : ∀ L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2,
      Kirby.complexHopf.IsotopicB L.toSphere → L.linkingNumber 0 1 = 1 := by
    intro L hL
    rw [← Link.sphereLinkingNumber_eq_of_isotopic_toSphere hL 0 1]
    exact Kirby.sphereLinkingNumber_complexHopf
  have hneg : hopfLink.linkingNumber 0 1 = -1 := Link.linkingNumber_hopfLink (by decide)
  refine ⟨Kirby.complexHopf, Kirby.coe_complexHopf_zero, Kirby.coe_complexHopf_one,
    Link.exists_isotopic_toSphere _, hall, hneg, fun h => ?_⟩
  have h1 := hall _ h
  rw [hneg] at h1
  norm_num at h1

/-- The group of a knot is the same in `ℝ³` and in the 3-sphere: the fundamental groups of the
complement of a knot of `ℝ³` and of the complement of its image in the 3-sphere are isomorphic,
at all base points. -/
theorem toSphere_knotGroup (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (x : ↥(Set.range (K 0))ᶜ) (y : ↥K.toSphere.complement) :
    Nonempty (FundamentalGroup ↥K.toSphere.complement y ≃*
      FundamentalGroup ↥(Set.range (K 0))ᶜ x) :=
  nonempty_mulEquiv_fundamentalGroup_complement_toSphere K x y

/-- Orientation: every link is carried to the 3-sphere by one map, and that map sends the standard
orientation of `ℝ³` to `Manifold.sphereOrientation 3`, the boundary of the unit ball of `ℝ⁴`, and
not to its opposite. -/
theorem toSphere_orientation :
    ∃ f : EuclideanSpace ℝ (Fin 3) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (∀ (n : ℕ) (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) i t, L.toSphere i t = f (L i t)) ∧
        (Manifold.Orientation.euclidean 3).Preserves (Manifold.sphereOrientation 3) f ∧
        ¬ (Manifold.Orientation.euclidean 3).Reverses (Manifold.sphereOrientation 3) f :=
  ⟨stereoInv, fun _ _ _ _ => rfl, preserves_stereoInv, not_reverses_stereoInv⟩

end SphereSanity

end Knot
