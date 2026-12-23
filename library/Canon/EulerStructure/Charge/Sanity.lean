/-
Tests for `Canon.EulerStructure.Charge`.
-/
import Canon.EulerStructure.Charge
import Canon.Lemmas.DehnSurgery.BorromeanSurgery
import Canon.Lemmas.EulerStructure.ChargeDetermined
import Canon.Lemmas.EulerStructure.DiscDegree
import Canon.Lemmas.EulerStructure.FlatCollar
import Canon.Lemmas.EulerStructure.SphereCharge
import Canon.Lemmas.EulerStructure.UnknotCharge
import Canon.Lemmas.EulerStructure.ZeroSurgery.Values
import Canon.Lemmas.EulerStructure.ZeroSurgeryCharge
import Canon.Lemmas.Kirby.SlideLinking
import Canon.Lemmas.Knot.TubeTwist
import Canon.Lemmas.Manifold.TangentSection
import Canon.Lemmas.Manifold3.OrientedSurgeryLink
import Canon.Lemmas.Manifold3.SurgeryGroupLink
import Canon.Lemmas.Manifold3.SurgeryMap
import Canon.Lemmas.Manifold3.SurgeryLinkingHomology
import Canon.Lemmas.Manifold3.SurgeryMapOrientation

/-!
# Tests for surgery presentations of Euler structures by charges

* Relative vector fields on a region: they have no zeros, and the zero field is not one; a field
  is homologous to itself, and the relation is symmetric and transitive.  On the upper half-space
  with its flat collar a constant field is directed outside exactly when it points downwards; such
  fields are relative vector fields and are homologous to each other, and the constant fields
  that are horizontal or point upwards are not relative.
* The opposite of a field: on a collar the field is `-∂/∂s`; the opposite is the field on the
  boundary, the field `∂/∂x` along the circles in the middle of the collar, and minus the field
  at the inner end, as on the rest of the region; without collars it is minus the field; the
  opposite of the constant field of the upper half-space which points downwards.
* The twist of a field along a knot: the twisted field is `∂/∂θ` on the knot, where it is minus
  the field, it is radial and points away from the knot half-way to the boundary torus, and it
  is the field on the boundary torus; no field is its own twist; on the 3-sphere of unit
  quaternions the field `x ↦ -x i` has a twist along a great circle.
* Collars, seams and solid tori of a tube: at `s = 0` the collars run through the boundary
  torus; the collar on the side `1` lies in the exterior and the collar of the solid torus in
  the solid torus, where it ends at the modulus `1 / 2` of the disc coordinate; the seam is the
  first with `s = 1 - 2 t` and the second with `s = 2 t - 1`, and crosses the torus at
  `t = 1 / 2`; the solid tori make up the closed tube and contain the components of the link.
* The gluing: the glued field is the field of the exterior at the outer end of a seam, the
  field `∂/∂x` on the boundary torus and the field of the solid tori at the inner end; the two
  fields leave no choice for the glued field; for the empty link it is the field of the
  exterior.
* The distinguished Euler structure of a solid torus: a field which represents it is a relative
  vector field on the solid torus and has no zeros on the core; on the solid torus of a great
  circle an explicit field which runs against the core represents it; every such field has the
  degree `-1` on a meridian disc, and the fields which run along the core with the outward
  normal on the boundary do not represent it: this fixes the sign of the Chern class.
* Charges: on a knot they are the odd integers; on the Hopf link both integers are even; the
  linking vector of the positive meridian of a knot is `1`.
* The solid tori of a surgery: for the unknot with framing `-1` the standard tube of the 3-sphere
  is directed by the positive meridian, its core.
* The Euler structures of the exterior: a field which represents one is a relative vector field
  on the exterior and has no zeros there; the field `x ↦ x i` of the 3-sphere represents the
  Euler structure of the exterior of the empty link; on the exterior of the unknot with framing
  `-1` fields with explicit profiles represent `e_1` and `e_{-1}`; a field of the exterior of the
  unknot represents `e_k` for one `k` alone, so the field which represents `e_{-1}` represents
  no other `e_k`, not even for odd `k`.
* The Euler structure presented by a charge: the 3-sphere presented by the empty link and by
  the unknot with framing `-1` and the charges `1` and `-1`, while `0` presents nothing there;
  the manifold is the result of the surgery, so it is Hausdorff and compact, and Euclidean space
  has no such structure; with the reversed orientation the same surgery map presents nothing;
  a representative is, away from the solid tori, the image of a field of the exterior with the
  Chern class given by the same charge; for the empty link it is the class of the image of a
  field which represents the Euler structure of the sphere; surgery on the unknot with framing
  `0` gives a manifold with infinite cyclic first homology, on which the charge `-1` presents the
  class of the field carried from minus the rotation of the second coordinate, not from the
  rotation itself: this fixes the sign of the charge.
* Surgery on the unknot with framing `0`: the charge and the Euler structure determine each
  other; the charge `2 - k` presents the opposite of what `k` presents; the twist along the core
  of the new solid torus, directed as the positive meridian, adds `2` to the charge; so the
  charge `1` presents a structure which is its own opposite and is the twist of the structure of
  the charge `-1`, and the latter is not its own opposite: twisted twice it is its opposite, its
  Chern class being the meridian taken `-2` times.  The 3-sphere has one Euler structure, which
  each of the charges `1` and `-1` presents.
-/

namespace Manifold3.IsChargeStructure

open scoped Manifold ContDiff
open Set Metric SmoothEulerStructure

section Region

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {C : Set (ℝ × ℝ × ℝ → Y)} {R : Set Y}
  {u v : ∀ x : Y, TangentSpace (𝓡 3) x}

/-! ### Relative vector fields on a region and homologous fields -/

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Property. A field which is directed outside on a set is directed outside on every smaller
set. -/
theorem IsOutwardOn.mono {A B : Set Y} (h : IsOutwardOn C A u) (hBA : B ⊆ A) :
    IsOutwardOn C B u :=
  ⟨fun x hx => h.1 x (hBA hx), fun c hc p hp hcp => h.2 c hc p hp (hBA hcp)⟩

/-- Property. A relative vector field on a region has no zeros on the region. -/
theorem IsRelativeOn.ne_zero (h : IsRelativeOn C R u) {x : Y} (hx : x ∈ R) : u x ≠ 0 :=
  h.2.1 x hx

/-- Failing example. The zero field is not a relative vector field on a region with a point. -/
theorem not_isRelativeOn_zero (hR : R.Nonempty) :
    ¬ IsRelativeOn C R (fun x => (0 : TangentSpace (𝓡 3) x)) := by
  obtain ⟨x, hx⟩ := hR
  exact fun h => h.ne_zero hx rfl

/-- Property. A relative vector field on a region is homologous to itself, by the constant
homotopy. -/
theorem homologousOn_refl (h : IsRelativeOn C R u) : HomologousOn C R u u := by
  refine ⟨h, h, fun x _ => ⟨fun _ => u, ?_, fun t _ => h.2.mono ?_, fun y _ => ⟨rfl, rfl⟩⟩⟩
  · exact h.1.comp continuous_snd.continuousOn
      fun p hp => connectedComponentIn_subset R x hp.2.1
  · exact fun y hy => connectedComponentIn_subset R x hy.1

/-- Property. The relation of being homologous on a region is symmetric: a homotopy is run
backwards. -/
theorem homologousOn_symm (h : HomologousOn C R u v) : HomologousOn C R v u :=
  h.symm

/-- Property. The relation of being homologous on a region is transitive: two homotopies are run
one after the other. -/
theorem homologousOn_trans {w : ∀ x : Y, TangentSpace (𝓡 3) x} (h₁ : HomologousOn C R u v)
    (h₂ : HomologousOn C R v w) : HomologousOn C R u w :=
  h₁.trans h₂

/-- Failing example. A field with a zero on the region is homologous to no field. -/
theorem not_homologousOn_of_eq_zero {x : Y} (hx : x ∈ R) (h0 : u x = 0) :
    ¬ HomologousOn C R u v :=
  fun h => h.1.ne_zero hx h0

end Region

section HalfSpace

/-! ### The upper half-space of Euclidean 3-space, with its flat collar -/

/-- Value. On the upper half-space `s ≥ 0` with the flat collar `(x, y, s) ↦ (x, y, s)`, a
constant field is directed outside exactly when its third coordinate is negative: the third
coordinate of a collar chart grows inwards. -/
theorem isOutwardOn_flatCollar_const_iff (a : EuclideanSpace ℝ (Fin 3)) :
    IsOutwardOn {(flatCollar : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3))}
      {y : EuclideanSpace ℝ (Fin 3) | 0 ≤ y 2} (fun _ => a) ↔ a 2 < 0 := by
  constructor
  · rintro ⟨-, h⟩
    obtain ⟨v, hv, hneg⟩ := h flatCollar rfl (0, 0, 0) rfl (by simp)
    rw [mfderiv_flatCollar] at hv
    have hv' : a = flatCollar v := hv
    rw [hv']
    exact hneg
  · refine fun ha => ⟨fun x _ h0 => ?_, fun c hc p _ _ => ?_⟩
    · have h1 : a 2 = 0 := congrArg (fun b : EuclideanSpace ℝ (Fin 3) => b 2) h0
      linarith
    · rw [mem_singleton_iff] at hc
      subst hc
      exact ⟨(a 0, a 1, a 2), by rw [mfderiv_flatCollar, flatCollar_mk], ha⟩

/-- Example. A constant field of the upper half-space which points downwards is a relative
vector field. -/
theorem isRelativeOn_flatCollar_const {a : EuclideanSpace ℝ (Fin 3)} (ha : a 2 < 0) :
    IsRelativeOn {(flatCollar : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3))}
      {y : EuclideanSpace ℝ (Fin 3) | 0 ≤ y 2} (fun _ => a) :=
  ⟨Manifold.continuousOn_tangent_modelSpace_iff.2 ⟨continuousOn_id, continuousOn_const⟩,
    (isOutwardOn_flatCollar_const_iff a).2 ha⟩

/-- Failing example. A constant field of the upper half-space which is horizontal or points
upwards, into the half-space, is not a relative vector field. -/
theorem not_isRelativeOn_flatCollar_const {a : EuclideanSpace ℝ (Fin 3)} (ha : 0 ≤ a 2) :
    ¬ IsRelativeOn {(flatCollar : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3))}
      {y : EuclideanSpace ℝ (Fin 3) | 0 ≤ y 2} (fun _ => a) :=
  fun h => not_lt.2 ha ((isOutwardOn_flatCollar_const_iff a).1 h.2)

/-- Example. Two constant fields of the upper half-space which point downwards are homologous,
by the straight homotopy, which points downwards at all times. -/
theorem homologousOn_flatCollar_const {a b : EuclideanSpace ℝ (Fin 3)} (ha : a 2 < 0)
    (hb : b 2 < 0) :
    HomologousOn {(flatCollar : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3))}
      {y : EuclideanSpace ℝ (Fin 3) | 0 ≤ y 2} (fun _ => a) (fun _ => b) := by
  refine ⟨isRelativeOn_flatCollar_const ha, isRelativeOn_flatCollar_const hb, fun x _ =>
    ⟨fun t _ => (1 - t) • a + t • b, ?_, fun t ht => ?_, fun y _ => ⟨?_, ?_⟩⟩⟩
  · refine Manifold.continuousOn_tangent_modelSpace_iff.2 ⟨continuous_snd.continuousOn, ?_⟩
    have hc : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) => (1 - p.1) • a + p.1 • b := by
      fun_prop
    exact hc.continuousOn
  · have h2 : ((1 - t) • a + t • b) 2 < 0 := by
      have e : ((1 - t) • a + t • b) 2 = (1 - t) * a 2 + t * b 2 := by simp
      rw [e]
      rcases le_or_gt t (1 / 2) with h | h
      · have h1 : (1 - t) * a 2 ≤ 1 / 2 * a 2 := by nlinarith
        have h3 : t * b 2 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1 hb.le
        linarith
      · have h1 : t * b 2 ≤ 1 / 2 * b 2 := by nlinarith
        have h3 : (1 - t) * a 2 ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) ha.le
        linarith
    exact ((isOutwardOn_flatCollar_const_iff _).2 h2).mono
      fun y hy => connectedComponentIn_subset _ x hy.1
  · change (1 - (0 : ℝ)) • a + (0 : ℝ) • b = a
    rw [sub_zero, one_smul, zero_smul, add_zero]
  · change (1 - (1 : ℝ)) • a + (1 : ℝ) • b = b
    rw [sub_self, one_smul, zero_smul, zero_add]

end HalfSpace

section RoundSphere

/-! ### The unit sphere of Euclidean 3-space as a region without boundary -/

/-- Example. On the unit sphere of Euclidean 3-space, as a region without collars, the radial
field and a constant field without zeros are homologous: away from any one point `x` of the
sphere the segments from the radial field to the constant `-x` miss zero, and the complement of
zero is path-connected.  They are not homotopic through fields without zeros on the whole sphere,
so a point has to be left out in the relation of being homologous. -/
theorem homologousOn_sphere_radial_const {e : EuclideanSpace ℝ (Fin 3)} (he : e ≠ 0) :
    HomologousOn (∅ : Set (ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)))
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (fun y => y) (fun _ => e) := by
  refine ⟨⟨Manifold.continuousOn_tangent_modelSpace_iff.2 ⟨continuousOn_id, continuousOn_id⟩,
      fun y hy => ne_zero_of_mem_unit_sphere ⟨y, hy⟩, fun c hc => absurd hc (Set.notMem_empty c)⟩,
    ⟨Manifold.continuousOn_tangent_modelSpace_iff.2 ⟨continuousOn_id, continuousOn_const⟩,
      fun _ _ => he, fun c hc => absurd hc (Set.notMem_empty c)⟩, fun x hx => ?_⟩
  have hx0 : x ≠ 0 := ne_zero_of_mem_unit_sphere ⟨x, hx⟩
  obtain ⟨γ, hγ⟩ := (isPathConnected_compl_singleton_of_one_lt_rank (E := EuclideanSpace ℝ (Fin 3))
    (by rw [← Module.finrank_eq_rank]; norm_num) 0).joinedIn (-x)
    (by simpa using hx0) e (by simpa using he)
  let F : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun p =>
    if p.1 ≤ 1 / 2 then (1 - 2 * p.1) • p.2 + (2 * p.1) • (-x) else γ.extend (2 * p.1 - 1)
  have hF : Continuous F := by
    refine Continuous.if_le (by fun_prop) (γ.continuous_extend.comp (by fun_prop))
      continuous_fst continuous_const fun p hp => ?_
    simp [hp]
  refine ⟨fun t y => F (t, y), Manifold.continuousOn_tangent_modelSpace_iff.2
    ⟨continuous_snd.continuousOn, hF.continuousOn⟩, fun t ht => ⟨fun y hy h0 => ?_,
      fun c hc => absurd hc (Set.notMem_empty c)⟩, fun y _ => ⟨?_, ?_⟩⟩
  · have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.1 (connectedComponentIn_subset _ x hy.1)
    have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    have h0' : F (t, y) = 0 := h0
    by_cases hle : t ≤ 1 / 2
    · rw [show F (t, y) = (1 - 2 * t) • y + (2 * t) • (-x) by simp only [F, if_pos hle],
        smul_neg, ← sub_eq_add_neg, sub_eq_zero] at h0'
      have hn := congrArg norm h0'
      rw [norm_smul, norm_smul, hy1, hx1, mul_one, mul_one, Real.norm_of_nonneg (by linarith),
        Real.norm_of_nonneg (by linarith [ht.1])] at hn
      obtain rfl : t = 1 / 4 := by linarith
      norm_num at h0'
      exact hy.2 h0'
    · rw [show F (t, y) = γ.extend (2 * t - 1) by simp only [F, if_neg hle],
        Path.extend_apply _ ⟨by linarith, by linarith [ht.2]⟩] at h0'
      exact hγ _ h0'
  · change F (0, y) = y
    simp [F]
  · change F (1, y) = e
    norm_num [F]

end RoundSphere

section Opposite

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {C : Set (ℝ × ℝ × ℝ → Y)} {R : Set Y} {u ū : ∀ x : Y, TangentSpace (𝓡 3) x}

/-! ### The opposite of a field -/

/-- Value. On the boundary, at `s = 0`, the opposite field is the field itself. -/
theorem IsOppositeOn.apply_collar_zero (h : IsOppositeOn C R u ū) {c : ℝ × ℝ × ℝ → Y} (hc : c ∈ C)
    {p : ℝ × ℝ × ℝ} (hp : p.2.2 = 0) : ū (c p) = u (c p) := by
  have h1 := (h.1 c hc p (by rw [hp]; exact ⟨le_rfl, zero_le_one⟩)).2
  rw [hp, mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] at h1
  exact h1

/-- Value. At the inner end of a collar, at `s = 1`, the opposite field is minus the field, as
on the rest of the region. -/
theorem IsOppositeOn.apply_collar_one (h : IsOppositeOn C R u ū) {c : ℝ × ℝ × ℝ → Y} (hc : c ∈ C)
    {p : ℝ × ℝ × ℝ} (hp : p.2.2 = 1) : ū (c p) = -u (c p) := by
  have h1 := (h.1 c hc p (by rw [hp]; exact ⟨zero_le_one, le_rfl⟩)).2
  rw [hp, mul_one, Real.cos_pi, Real.sin_pi, neg_one_smul, zero_smul, add_zero] at h1
  exact h1

/-- Value. In the middle of a collar, at `s = 1 / 2`, the opposite field is the field `∂/∂x`
along the circles of the tori parallel to the boundary. -/
theorem IsOppositeOn.apply_collar_half (h : IsOppositeOn C R u ū) {c : ℝ × ℝ × ℝ → Y} (hc : c ∈ C)
    {p : ℝ × ℝ × ℝ} (hp : p.2.2 = 1 / 2) :
    ū (c p) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) c p (1, 0, 0) := by
  have h1 := (h.1 c hc p (by rw [hp]; constructor <;> norm_num)).2
  rw [hp, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two,
    Real.sin_pi_div_two, zero_smul, one_smul, zero_add] at h1
  exact h1

/-- Value. On a collar the field is `-∂/∂s`, tangent to the lines across the collar and directed
towards the boundary. -/
theorem IsOppositeOn.field_apply_collar (h : IsOppositeOn C R u ū) {c : ℝ × ℝ × ℝ → Y} (hc : c ∈ C)
    {p : ℝ × ℝ × ℝ} (hp : p.2.2 ∈ Icc (0 : ℝ) 1) :
    u (c p) = -mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) c p (0, 0, 1) := by
  have e : ((0, 0, -1) : ℝ × ℝ × ℝ) = -((0, 0, 1) : ℝ × ℝ × ℝ) := by simp
  rw [(h.1 c hc p hp).1, e]
  exact (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) c p).map_neg _

/-- Value. On a region without collars, as a closed manifold, the opposite of a field is minus
the field. -/
theorem isOppositeOn_empty_iff :
    IsOppositeOn (∅ : Set (ℝ × ℝ × ℝ → Y)) R u ū ↔ ∀ x ∈ R, ū x = -u x :=
  ⟨fun h x hx => h.2 x hx fun c hc => absurd hc (notMem_empty c),
    fun h => ⟨fun c hc => absurd hc (notMem_empty c), fun x hx _ => h x hx⟩⟩

/-- Example. On the upper half-space with its flat collar, the opposite of the constant field
which points downwards: it points downwards on the boundary plane, turns through the horizontal
direction `∂/∂x` in the collar `0 ≤ s ≤ 1`, and points upwards above the collar. -/
theorem isOppositeOn_flatCollar :
    IsOppositeOn {(flatCollar : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3))}
      {y : EuclideanSpace ℝ (Fin 3) | 0 ≤ y 2} (fun _ => flatCollar (0, 0, -1))
      (fun y => if y 2 ≤ 1 then
        Real.cos (Real.pi * y 2) • flatCollar (0, 0, -1) +
          Real.sin (Real.pi * y 2) • flatCollar (1, 0, 0)
        else flatCollar (0, 0, 1)) := by
  refine ⟨fun c hc p hp => ?_, fun x hx hcol => ?_⟩
  · rw [mem_singleton_iff] at hc
    subst hc
    refine ⟨(mfderiv_flatCollar p _).symm, ?_⟩
    rw [mfderiv_flatCollar]
    exact if_pos hp.2
  · have h1 : ¬ x 2 ≤ 1 := fun h1 =>
      hcol flatCollar rfl (x 0, x 1, x 2) ⟨hx, h1⟩ (flatCollar_mk x).symm
    have h2 : flatCollar (0, 0, 1) = -flatCollar (0, 0, -1) := by
      rw [← map_neg]
      congr 1
      simp
    exact (if_neg h1).trans h2

end Opposite

section Twist

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {R : Set Y} {l : Knot.Link (𝓡 3) Y 1} {V : Knot.Tube l} {u v : ∀ x : Y, TangentSpace (𝓡 3) x}

/-! ### The twist of a field along a knot -/

/-- Value. On the knot, the core of the solid torus, the twisted field is `∂/∂θ`: it runs along
the knot in its direction. -/
theorem IsTwistOn.apply_core (h : IsTwistOn R V u v) (t : ℝ) :
    v (V 0 (t, 0)) = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V 0) (t, 0) (1, 0) := by
  have h1 := (h.2.1 t 0 (by simp)).2
  rw [norm_zero, mul_zero, Real.cos_zero, mul_zero] at h1
  exact h1

/-- Value. On the knot the twisted field is minus the field. -/
theorem IsTwistOn.apply_core_eq_neg (h : IsTwistOn R V u v) (t : ℝ) :
    v (V 0 (t, 0)) = -u (V 0 (t, 0)) := by
  have e : ((1, 0) : ℝ × ℂ) = -((-1, 0) : ℝ × ℂ) := by simp
  rw [h.apply_core t, (h.2.1 t 0 (by simp)).1, e]
  exact (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V 0) (t, 0)).map_neg _

/-- Value. On the boundary torus of the solid torus the twisted field is the field, as outside
the solid torus. -/
theorem IsTwistOn.apply_of_norm_eq_one (h : IsTwistOn R V u v) (t : ℝ) {w : ℂ} (hw : ‖w‖ = 1) :
    v (V 0 (t, w)) = u (V 0 (t, w)) := by
  obtain ⟨h1, h2⟩ := h.2.1 t w hw.le
  rw [hw, mul_one, Real.cos_pi, Real.sin_pi, zero_div, Complex.ofReal_zero, zero_mul] at h2
  rw [h1, h2]

/-- Value. Half-way between the knot and the boundary torus the twisted field is radial and
points away from the knot: it is `∂/∂r`, the image of the vector `2 w` of norm `1` of the disc. -/
theorem IsTwistOn.apply_of_norm_eq_half (h : IsTwistOn R V u v) (t : ℝ) {w : ℂ}
    (hw : ‖w‖ = 1 / 2) :
    v (V 0 (t, w)) = mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V 0) (t, w) (0, 2 * w) := by
  have h2 := (h.2.1 t w (by rw [hw]; norm_num)).2
  rw [hw, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two,
    Real.sin_pi_div_two, show ((1 / (1 / 2) : ℝ) : ℂ) = 2 by norm_num] at h2
  exact h2

/-- Failing example. No field is its own twist along a knot: on the knot the twisted field is
minus the field, which does not vanish there. -/
theorem not_isTwistOn_self : ¬ IsTwistOn R V u u := by
  intro h
  have h1 := h.apply_core_eq_neg 0
  have h0 : (2 : ℝ) • (u (V 0 (0, 0)) : EuclideanSpace ℝ (Fin 3)) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h1]
    exact neg_add_cancel _
  have h2 : u (V 0 (0, 0)) = 0 := (smul_eq_zero.1 h0).resolve_left two_ne_zero
  rw [(h.2.1 0 0 (by simp)).1] at h2
  have h3 := V.mfderiv_injective 0 (0, 0) (h2.trans (map_zero _).symm)
  have h4 : (-1 : ℝ) = 0 := congrArg Prod.fst h3
  norm_num at h4

/-- Example. On the 3-sphere of unit quaternions the field `x ↦ -x i` has a twist along a great
circle, the field with the coefficients `Knot.SphereTube.twistCoeff` in the quaternion frame. -/
theorem isTwistOn_greatCircle :
    IsTwistOn univ (Knot.SphereTube.tube (-1))
      (fun x => Manifold.quatFrame x (-EuclideanSpace.single 0 1))
      (fun x => Manifold.quatFrame x (Knot.SphereTube.twistCoeff x)) :=
  Knot.SphereTube.isTwistOn_tube_neg_one

end Twist

section Collar

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {n : ℕ} {L : Knot.Link (𝓡 3) Y n} (Tb : Knot.Tube L) (i : Fin n)

/-! ### Collars, seams and solid tori of a tube -/

/-- Value. At `s = 0` both collar charts of a boundary torus run through the torus: the point
`(x, y, 0)` goes to the point with the circle coordinate `x` and the disc coordinate `e^{iy}`. -/
theorem collar_apply_zero (ε x y : ℝ) :
    collar Tb i ε (x, y, 0) = Tb i (x, Complex.exp (y * Complex.I)) := by
  simp [collar]

/-- Property. At `s = 0` the collar charts take their values on the boundary torus. -/
theorem collar_mem_boundaryTorus (ε x y : ℝ) : collar Tb i ε (x, y, 0) ∈ Tb.boundaryTorus i := by
  rw [collar_apply_zero]
  exact ⟨(x, Complex.exp (y * Complex.I)), ⟨mem_univ _, by simp [Complex.norm_exp_ofReal_mul_I]⟩,
    rfl⟩

/-- Property. The collar chart on the side `1` takes its values in the exterior of the tube, for
`s ≥ 0`: the modulus of the disc coordinate is `1 + s / 2`. -/
theorem collar_one_mem_exterior (x y : ℝ) {s : ℝ} (hs : 0 ≤ s) :
    collar Tb i 1 (x, y, s) ∈ Tb.exterior := by
  rintro hmem
  obtain ⟨j, ⟨t, w⟩, ⟨-, hw⟩, hjw⟩ := mem_iUnion.1 hmem
  have h1 := (Tb.injective hjw).2.1
  have h2 : ‖w‖ = 1 + s / 2 := by
    rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    ring
  rw [mem_ball_zero_iff, h2] at hw
  linarith

/-- Property. The collar chart of a solid torus takes its values in the solid torus, for
`0 ≤ s ≤ 1`: the modulus of the disc coordinate is `1 - s / 2`. -/
theorem innerCollar_mem_solidTorus (x y : ℝ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    innerCollar Tb i (x, y, s) ∈ solidTorus Tb i := by
  refine ⟨(x, ((1 + -1 * s / 2 : ℝ) : ℂ) * Complex.exp (y * Complex.I)), ⟨mem_univ _, ?_⟩, rfl⟩
  rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
  linarith [hs.1]

/-- Value. At `s = 0` the collar chart of a solid torus runs through its boundary torus. -/
theorem innerCollar_mem_boundaryTorus (x y : ℝ) :
    innerCollar Tb i (x, y, 0) ∈ Tb.boundaryTorus i :=
  collar_mem_boundaryTorus Tb i (-1) x y

/-- Value. At its inner end, at `s = 1`, the collar chart of a solid torus runs through the
torus half-way between the core and the boundary torus: the modulus of the disc coordinate is
`1 / 2`. -/
theorem innerCollar_apply_one (x y : ℝ) :
    innerCollar Tb i (x, y, 1) = Tb i (x, ((1 / 2 : ℝ) : ℂ) * Complex.exp (y * Complex.I)) := by
  simp only [innerCollar, collar]
  congr 3
  norm_num

/-- Value. The chart across a boundary torus is the collar chart on the side `1`, with the
collar coordinate `s = 1 - 2 t`: the exterior part of the seam, `0 ≤ t ≤ 1 / 2`, is the collar
`0 ≤ s ≤ 1` of the exterior, run through towards the torus. -/
theorem seam_eq_collar_one (x y t : ℝ) :
    seam Tb i (x, y, t) = collar Tb i 1 (x, y, 1 - 2 * t) := by
  simp only [seam, collar]
  congr 3
  push_cast
  ring

/-- Value. The chart across a boundary torus is the collar chart of the solid torus, with the
collar coordinate `s = 2 t - 1`: the part of the seam in the solid torus, `1 / 2 ≤ t ≤ 1`, is
the collar `0 ≤ s ≤ 1` of the solid torus, run through away from the torus. -/
theorem seam_eq_innerCollar (x y t : ℝ) :
    seam Tb i (x, y, t) = innerCollar Tb i (x, y, 2 * t - 1) := by
  simp only [seam, innerCollar, collar]
  congr 3
  push_cast
  ring

/-- Property. At `t = 1 / 2` the chart across a boundary torus takes its values on the torus. -/
theorem seam_half_mem_boundaryTorus (x y : ℝ) : seam Tb i (x, y, 1 / 2) ∈ Tb.boundaryTorus i := by
  rw [seam_eq_collar_one, show (1 : ℝ) - 2 * (1 / 2) = 0 by norm_num]
  exact collar_mem_boundaryTorus Tb i 1 x y

/-- Property. The solid tori of a tube make up its closed tubular neighbourhood. -/
theorem iUnion_solidTorus : ⋃ i, solidTorus Tb i = Tb.closedTube :=
  rfl

/-- Property. The core of a solid torus of a tube, the component of the link, lies in it. -/
theorem core_mem_solidTorus (t : ℝ) : L i t ∈ solidTorus Tb i :=
  ⟨(t, 0), ⟨mem_univ _, by simp⟩, Tb.core i t⟩

end Collar

section Glue

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {n : ℕ} {L : Knot.Link (𝓡 3) Y n} {Tb : Knot.Tube L}
  {u₀ u₁ G : ∀ x : Y, TangentSpace (𝓡 3) x}

/-! ### The gluing of a field on the exterior with a field on the solid tori -/

/-- Value. At the outer end of a seam, at `t = 0`, the glued field is the field of the
exterior. -/
theorem IsGluedField.apply_seam_zero (h : IsGluedField Tb u₀ u₁ G) (i : Fin n) {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 = 0) : G (seam Tb i p) = u₀ (seam Tb i p) := by
  have h1 := (h.1 i p (by rw [hp]; constructor <;> norm_num)).2
  rw [hp, mul_zero, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero] at h1
  exact h1

/-- Value. At the inner end of a seam, at `t = 1`, the glued field is the field of the solid
tori. -/
theorem IsGluedField.apply_seam_one (h : IsGluedField Tb u₀ u₁ G) (i : Fin n) {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 = 1) : G (seam Tb i p) = u₁ (seam Tb i p) := by
  have h1 := (h.2.1 i p (by rw [hp]; constructor <;> norm_num)).2
  rw [hp, mul_one, Real.cos_pi, Real.sin_pi, neg_neg, one_smul, zero_smul, add_zero] at h1
  exact h1

/-- Value. On the boundary torus, at `t = 1 / 2`, the glued field is the field `∂/∂x` along the
circles of the torus that run alongside the component of the link. -/
theorem IsGluedField.apply_seam_half (h : IsGluedField Tb u₀ u₁ G) (i : Fin n) {p : ℝ × ℝ × ℝ}
    (hp : p.2.2 = 1 / 2) :
    G (seam Tb i p) = mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) (seam Tb i) p (1, 0, 0) := by
  have h1 := (h.1 i p (by rw [hp]; constructor <;> norm_num)).2
  rw [hp, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.cos_pi_div_two,
    Real.sin_pi_div_two, zero_smul, one_smul, zero_add] at h1
  exact h1

/-- Property. The gluing is unique: the field of the exterior and the field of the solid tori
leave no choice for the glued field, at any point. -/
theorem IsGluedField.unique {G' : ∀ x : Y, TangentSpace (𝓡 3) x} (h : IsGluedField Tb u₀ u₁ G)
    (h' : IsGluedField Tb u₀ u₁ G') : G = G' := by
  funext x
  by_cases hx : ∃ (i : Fin n) (p : ℝ × ℝ × ℝ), p.2.2 ∈ Icc (0 : ℝ) 1 ∧ x = seam Tb i p
  · obtain ⟨i, p, hp, rfl⟩ := hx
    rcases le_total p.2.2 (1 / 2) with hle | hge
    · rw [(h.1 i p ⟨hp.1, hle⟩).2, (h'.1 i p ⟨hp.1, hle⟩).2]
    · rw [(h.2.1 i p ⟨hge, hp.2⟩).2, (h'.2.1 i p ⟨hge, hp.2⟩).2]
  · have hx' : ∀ (i : Fin n) (p : ℝ × ℝ × ℝ), p.2.2 ∈ Icc (0 : ℝ) 1 → x ≠ seam Tb i p :=
      fun i p hp he => hx ⟨i, p, hp, he⟩
    by_cases hE : x ∈ Tb.exterior
    · rw [(h.2.2 x hx').1 hE, (h'.2.2 x hx').1 hE]
    · have hC : x ∈ Tb.closedTube :=
        iUnion_mono (fun i => image_mono (prod_mono subset_rfl ball_subset_closedBall))
          (not_not.1 hE)
      rw [(h.2.2 x hx').2 hC, (h'.2.2 x hx').2 hC]

/-- Value. For the empty link there is nothing to glue: the exterior is the whole manifold, and
the glued field is the field of the exterior. -/
theorem isGluedField_iff_of_zero {L : Knot.Link (𝓡 3) Y 0} (Tb : Knot.Tube L) :
    IsGluedField Tb u₀ u₁ G ↔ ∀ x, G x = u₀ x := by
  have hext : ∀ x : Y, x ∈ Tb.exterior := fun x hx => by
    obtain ⟨j, -⟩ := mem_iUnion.1 hx
    exact j.elim0
  constructor
  · exact fun h x => (h.2.2 x fun i => i.elim0).1 (hext x)
  · refine fun h => ⟨fun i => i.elim0, fun i => i.elim0, fun x _ => ⟨fun _ => h x, fun hx => ?_⟩⟩
    obtain ⟨j, -⟩ := mem_iUnion.1 hx
    exact j.elim0

end Glue

section Distinguished

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {n : ℕ} {L : Knot.Link (𝓡 3) Y n} {Tb : Knot.Tube L} {i : Fin n}
  {z : ∀ x : Y, TangentSpace (𝓡 3) x}

/-! ### The distinguished Euler structure of a solid torus -/

/-- Property. A field which represents the distinguished Euler structure of a solid torus is a
relative vector field on the solid torus: on the boundary torus it is directed outside, along
the collar chart of the solid torus. -/
theorem IsDistinguishedField.isRelativeOn_solidTorus (h : IsDistinguishedField Tb i z) :
    IsRelativeOn {innerCollar Tb i} (solidTorus Tb i) z := by
  obtain ⟨c, l, V, -, ū, ⟨u', hu', -⟩, -⟩ := h
  exact hu'.1

/-- Property. A field which represents the distinguished Euler structure of a solid torus has
no zeros on the core of the solid torus, the component of the link. -/
theorem IsDistinguishedField.ne_zero_core (h : IsDistinguishedField Tb i z) (t : ℝ) :
    z (L i t) ≠ 0 :=
  h.isRelativeOn_solidTorus.ne_zero (core_mem_solidTorus Tb i t)

/-- Property. The tube around the core run backwards along which the opposite is twisted is not
degenerate and lies in the solid torus: its radius `|c|` is positive and at most `1`. -/
theorem IsDistinguishedField.exists_radius (h : IsDistinguishedField Tb i z) :
    ∃ (c : ℝ) (l : Knot.Link (𝓡 3) Y 1) (V : Knot.Tube l), c ≠ 0 ∧ |c| ≤ 1 ∧
      (∀ (t : ℝ) (w : ℂ), V 0 (t, w) = Tb i (-t, (c : ℂ) * starRingEnd ℂ w)) ∧
        HasChernClassOn {innerCollar Tb i} (solidTorus Tb i) V z := by
  obtain ⟨c, l, V, hV, hchern⟩ := h
  refine ⟨c, l, V, fun e => ?_, ?_, hV, hchern⟩
  · have h01 := (V.injective (i := 0) (j := 0) (s := 0) (t := 0) (w := 0) (w' := 1)
      (by rw [hV, hV, e]; simp)).2.1
    simp at h01
  · obtain ⟨_, -, _, _, -, htw, -⟩ := hchern
    obtain ⟨⟨t, w⟩, ⟨-, hw⟩, he⟩ := interior_subset (htw.1 (show V 0 (0, 1) ∈ V.closedTube from
      mem_iUnion.2 ⟨0, (0, 1), ⟨mem_univ _, by simp⟩, rfl⟩))
    rw [hV] at he
    obtain ⟨-, hw', -⟩ := Tb.injective he
    rw [mem_closedBall_zero_iff, hw'] at hw
    simpa using hw

/-- Failing example. The zero field does not represent the distinguished Euler structure of a
solid torus. -/
theorem not_isDistinguishedField_zero :
    ¬ IsDistinguishedField Tb i (fun x => (0 : TangentSpace (𝓡 3) x)) :=
  fun h => h.ne_zero_core 0 rfl

open Knot.SphereTube UnknotCharge in
/-- Example. On the solid torus of the standard tube of a great circle of the 3-sphere the
distinguished Euler structure is represented by a field which is `-∂/∂θ` on the core and the
outward normal `∂/∂r` on the boundary torus. -/
theorem exists_isDistinguishedField_greatCircle :
    ∃ z : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x,
      IsDistinguishedField (tube 0) 0 z ∧
        (∀ t : ℝ, z (tube 0 0 (t, 0)) =
          mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tube 0 0) (t, 0) (-1, 0)) ∧
        ∀ (t : ℝ) (w : ℂ), ‖w‖ = 1 → z (tube 0 0 (t, w)) =
          mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tube 0 0) (t, w) (0, w) := by
  refine ⟨_, isDistinguishedField_solid, fun t => ?_, fun t w hw => ?_⟩
  · rw [torusField_tube]
    simp [solidAxial, coreCut_zero]
  · rw [torusField_tube, hw]
    have hr : innerRadius ((1 : ℝ) ^ 2 / (1 + 1 ^ 2)) = 1 := innerRadius_sq zero_le_one one_le_two
    rw [solidAxial, coreCut_of_ge (by rw [hr]; norm_num), solidRadial, hr]
    norm_num

open Knot.SphereTube in
/-- Property. On a meridian disc of the solid torus every field which represents the
distinguished Euler structure has the degree `-1`: its class is fixed by the Chern class
`h⁻¹`. -/
theorem IsDistinguishedField.hasPoleDegree
    {z : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}
    (h : IsDistinguishedField (tube 0) 0 z) : PoleDegree.HasPoleDegree (discField z) (-1) :=
  hasPoleDegree_of_isDistinguishedField h

open Knot.SphereTube UnknotCharge in
/-- Failing example. The field which runs along the core and turns to the outward normal of the
boundary torus is a relative vector field on the solid torus, and it does not represent the
distinguished Euler structure: the core is run backwards. -/
theorem not_isDistinguishedField_along :
    ¬ IsDistinguishedField (tube 0) 0 (torusField coreCut (solidRadial (1 / 2)) fun _ => 0) :=
  not_isDistinguishedField_torusField fun _ => (unitClamp_mem _).1

end Distinguished

section ChargeField

variable {n : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {Tb : Knot.Tube L} {k : Fin n → ℤ}
  {u : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}

/-! ### The Euler structures of the exterior of a link of the 3-sphere -/

/-- Property. A field which represents the Euler structure `e_k` of the exterior is a relative
vector field on the exterior. -/
theorem IsChargeField.isRelativeOn (h : IsChargeField Tb k u) :
    IsRelativeOn (range fun i => collar Tb i 1) Tb.exterior u := by
  obtain ⟨l, V, ⟨ū, ⟨u', hu', -⟩, -⟩, -⟩ := h
  exact hu'.1

/-- Property. A field which represents the Euler structure `e_k` of the exterior has no zeros on
the exterior. -/
theorem IsChargeField.ne_zero_of_mem_exterior (h : IsChargeField Tb k u)
    {x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (hx : x ∈ Tb.exterior) : u x ≠ 0 :=
  h.isRelativeOn.ne_zero hx

/-- Example. The field `x ↦ x i` of the 3-sphere of unit quaternions represents the Euler
structure of the exterior of the empty link, the whole sphere, for the empty charge. -/
theorem isChargeField_emptyTube_quatFrame (k : Fin 0 → ℤ) :
    IsChargeField CGP.emptyTube k
      (fun x => Manifold.quatFrame x (EuclideanSpace.single 0 1)) :=
  Manifold3.isChargeField_emptyTube k

/-- Failing example. The zero field does not represent the Euler structure of the exterior of
the empty link. -/
theorem not_isChargeField_emptyTube_zero (k : Fin 0 → ℤ) :
    ¬ IsChargeField CGP.emptyTube k
      (fun x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 => (0 : TangentSpace (𝓡 3) x)) := by
  intro h
  have hx : (⟨EuclideanSpace.single 0 1, by simp⟩ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈
      CGP.emptyTube.exterior := by
    rw [Manifold3.exterior_emptyTube]
    exact mem_univ _
  exact h.ne_zero_of_mem_exterior hx rfl

open Knot.SphereTube UnknotCharge in
/-- Example. On the exterior of the unknot with framing `-1` the Euler structures `e_1` and
`e_{-1}` are represented: near the core of the exterior, the circle `z₁ = 0`, the field of `e_k`
turns with the sign `-k`. -/
theorem exists_isChargeField_unknot (k : ℤ) (hk : k = 1 ∨ k = -1) :
    IsChargeField (tube (-1)) (fun _ => k)
      (torusField (outerAxial (-k)) (outerRadial 1) fun q => -outerAxial (-k) q) :=
  isChargeField_exterior k hk

end ChargeField

section Charge

open Knot.SphereTube

/-! ### Charges, linking vectors and directed solid tori -/

/-- Value. The charges on a knot are the odd integers. -/
theorem isCharge_knot_iff (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (k : Fin 1 → ℤ) : IsCharge K k ↔ Odd (k 0) := by
  constructor
  · intro h
    have h0 := h 0
    rw [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
      Knot.Link.sphereLinkingNumber_self, sub_zero] at h0
    obtain ⟨m, hm⟩ := h0
    exact ⟨m, by linarith⟩
  · rintro ⟨m, hm⟩ j
    obtain rfl := Subsingleton.elim j 0
    rw [Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero,
      Knot.Link.sphereLinkingNumber_self, sub_zero]
    exact ⟨m, by linarith⟩

/-- Value. On the Hopf link the charges are the pairs of even integers: each component has
linking number `1` with the other. -/
theorem isCharge_complexHopf_iff (k : Fin 2 → ℤ) :
    IsCharge Kirby.complexHopf k ↔ ∀ j, Even (k j) := by
  have hsum : ∀ j : Fin 2, ∑ i, Kirby.complexHopf.sphereLinkingNumber j i = 1 := by
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩ <;>
      simp [Fin.sum_univ_two, Kirby.sphereLinkingNumber_complexHopf,
        Kirby.sphereLinkingNumber_complexHopf']
  constructor
  · intro h j
    obtain ⟨m, hm⟩ := h j
    rw [hsum] at hm
    exact ⟨m + 1, by linarith⟩
  · intro h j
    obtain ⟨m, hm⟩ := h j
    rw [hsum]
    exact ⟨m - 1, by linarith⟩

/-- Value. The positive meridian of the great circle, the circle `t ↦ (0, e^{it})`, has the
linking vector `1` and no other. -/
theorem hasLinkingVector_greatCircle_iff (k : Fin 1 → ℤ) :
    HasLinkingVector greatCircle (greatCircle.mapDiffeo Kirby.swapDiffeomorph) k ↔ k 0 = 1 := by
  have h1 : ∀ t, Kirby.complexHopf 1 t =
      greatCircle.mapDiffeo Kirby.swapDiffeomorph 0 t := fun t => Subtype.ext <| by
    rw [Kirby.coe_complexHopf_one]
    change _ = Manifold.swapPairs (greatCircle 0 t : EuclideanSpace ℝ (Fin 4))
    rw [coe_greatCircle, Manifold.swapPairs_apply]
    simp
  have h0 : ∀ t, Kirby.complexHopf 0 t = greatCircle 0 t := fun t => Subtype.ext <| by
    rw [Kirby.coe_complexHopf_zero, coe_greatCircle]
  constructor
  · intro h
    obtain ⟨P, hP0, hP1, hk⟩ := h 0
    rw [← hk, Kirby.sphereLinkingNumber_eq_of_eq (L := Kirby.complexHopf) (k := 1) (l := 0)
      (by decide) (funext fun t => (hP0 t).trans (h1 t).symm)
      (funext fun t => (hP1 t).trans (h0 t).symm)]
    exact Kirby.sphereLinkingNumber_complexHopf'
  · intro hk j
    obtain rfl := Subsingleton.elim j 0
    refine ⟨Kirby.complexHopf.reindex (Equiv.swap 0 1), h1, h0, ?_⟩
    rw [hk, Knot.Link.sphereLinkingNumber_reindex, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Kirby.sphereLinkingNumber_complexHopf']

/-- Property. A knot in the complement of a link has one linking vector only: the class in the
first homology group of the complement fixes the exponents of the meridians, their signs
included. -/
theorem HasLinkingVector.eq {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {l : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {k k' : Fin n → ℤ}
    (h : HasLinkingVector L l k) (h' : HasLinkingVector L l k') : k = k' := by
  funext j
  obtain ⟨P, hP0, hP1, hk⟩ := h j
  obtain ⟨P', hP0', hP1', hk'⟩ := h' j
  rw [← hk, ← hk', Kirby.sphereLinkingNumber_eq_of_eq (L := P') (k := 0) (l := 1) (by decide)
    (funext fun t => (hP0 t).trans (hP0' t).symm)
    (funext fun t => (hP1 t).trans (hP1' t).symm)]

/-- Property. On the exterior of the unknot a field determines the charge: it represents `e_k`
for one family `k` alone, so the Chern class has to be that of a knot with the linking numbers
`k` and no other knot will do. -/
theorem isChargeField_tube_zero_unique {k k' : Fin 1 → ℤ}
    {u : ∀ x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) x}
    (h : IsChargeField (tube 0) k u) (h' : IsChargeField (tube 0) k' u) : k = k' :=
  ChargeDetermined.charge_eq h h'

/-- Failing example. The field of the exterior of the unknot which represents `e_{-1}` represents
`e_k` for no other `k`, not even for an odd one such as `1` or `3`. -/
theorem not_isChargeField_zeroExterior {k : ℤ} (hk : k ≠ -1) :
    ¬ IsChargeField (tube 0) (fun _ => k) UnknotCharge.zeroExteriorField := fun h =>
  hk (congrFun (isChargeField_tube_zero_unique h UnknotCharge.isChargeField_zeroExterior) 0)

/-- Example. In the surgery on the unknot with framing `-1` the standard tube of the 3-sphere
parametrizes the new solid torus, directed by the positive meridian. -/
theorem isDirectedTube_unknot :
    IsDirectedTube (tube (-1)) UnknotSurgery.unknotTwist (tube 0) := by
  refine ⟨fun _ => -1, fun j t a θ => ?_⟩
  obtain rfl := Subsingleton.elim j 0
  rw [← UnknotSurgery.unknotTwist_tube t a θ]
  congr 3
  push_cast
  ring

/-- Property. With a tube every twist of it parametrizes the new solid tori: the parallel of a
core is not prescribed, only its direction. -/
theorem IsDirectedTube.twist {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {K : Knot.Link (𝓡 3) M n}
    {Tb' : Knot.Tube K} (h : IsDirectedTube Tb φ Tb') (m : Fin n → ℤ) :
    IsDirectedTube Tb φ (Tb'.twist m) := by
  obtain ⟨s, hs⟩ := h
  refine ⟨s + m, fun j t a θ => ?_⟩
  have e : Complex.exp (m j * (t : ℂ) * Complex.I) *
      Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I) =
        Complex.exp ((a : ℂ) + ((θ + m j * t : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  change Tb' j (t, Complex.exp (m j * (t : ℂ) * Complex.I) *
    Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) = _
  rw [e, hs]
  congr 3
  push_cast [Pi.add_apply]
  ring

end Charge

end Manifold3.IsChargeStructure

namespace Manifold3

open scoped Manifold ContDiff
open Set Metric SmoothEulerStructure IsChargeStructure

section ChargeStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {Tb : Knot.Tube L}
  {o : Manifold.Orientation (𝓡 3) M} {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {k : Fin n → ℤ} {σ : SmoothEulerStructure (𝓡 3) M}

/-! ### The Euler structure presented by a charge -/

/-- Example. The 3-sphere is the result of the surgery on the empty link, through the identity,
and the class of the field `x ↦ x i` of the unit quaternions is the Euler structure presented by
the empty charge. -/
theorem isChargeStructure_sphere (k : Fin 0 → ℤ) :
    IsChargeStructure (Manifold.sphereOrientation 3) CGP.emptyTube id k
      (SmoothEulerStructure.mk _ isRelativeVectorField_quatFrame_single) :=
  isChargeStructure_emptyTube k

/-- Property. An Euler structure is presented by a charge only on the manifold obtained by the
surgery along the framing of the tube. -/
theorem IsChargeStructure.isSurgeryMap (h : IsChargeStructure o Tb φ k σ) :
    IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ :=
  h.1

/-- Property. A manifold with an Euler structure presented by a charge is Hausdorff. -/
theorem IsChargeStructure.t2Space (h : IsChargeStructure o Tb φ k σ) : T2Space M :=
  h.1.1

/-- Property. A manifold with an Euler structure presented by a charge is compact: it is
obtained by surgery on the 3-sphere. -/
theorem IsChargeStructure.compactSpace (h : IsChargeStructure o Tb φ k σ) : CompactSpace M := by
  obtain ⟨hN, -, h, r', s', he, hes, heo, hhs, hho, hcov, hdet, hglue, -⟩ := h.1
  exact Manifold3.SurgeryData.compactSpace he.isEmbedding hhs
    (fun i x => Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt (hho i x)) hcov hdet hglue

/-- Failing example. Euclidean space, which is not compact, has no Euler structure presented by
a charge. -/
theorem not_isChargeStructure_euclideanSpace
    {o : Manifold.Orientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → EuclideanSpace ℝ (Fin 3)}
    (σ : SmoothEulerStructure (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    ¬ IsChargeStructure o Tb φ k σ := fun h =>
  noncompact_univ (EuclideanSpace ℝ (Fin 3)) (isCompact_univ_iff.2 h.compactSpace)

/-- Property. The orientation matters: a charge presents no Euler structure of the manifold with
the reversed orientation through the same surgery map, if the complement of the link has a
point. -/
theorem IsChargeStructure.not_neg (h : IsChargeStructure o Tb φ k σ) (hne : Nonempty L.complement)
    (k' : Fin n → ℤ) (σ' : SmoothEulerStructure (𝓡 3) M) :
    ¬ IsChargeStructure (-o) Tb φ k' σ' :=
  fun h' => h.1.not_neg hne h'.1

/-- Failing example. On the 3-sphere with the reversed orientation the empty charge presents no
Euler structure through the identity. -/
theorem not_isChargeStructure_sphere_neg (k : Fin 0 → ℤ)
    (σ : SmoothEulerStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsChargeStructure (-Manifold.sphereOrientation 3) CGP.emptyTube id k σ := by
  refine (isChargeStructure_sphere k).not_neg ⟨⟨⟨EuclideanSpace.single 0 1, by simp⟩, ?_⟩⟩ k σ
  rw [Knot.Link.mem_complement]
  exact fun i => i.elim0

/-- Property. The Euler structure presented by a charge restricts on the exterior of the link to
the Euler structure `e_k`: some field represents it. -/
theorem IsChargeStructure.exists_isChargeField (h : IsChargeStructure o Tb φ k σ) :
    ∃ u : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y,
      IsChargeField Tb k u := by
  obtain ⟨-, -, u, K, Tb', u₀, u₁, G, hG, hu, -⟩ := h
  exact ⟨u, hu⟩

/-- Property. The Euler structure presented by a charge is the structure `e_k` on the exterior
itself: it has a representative which, outside the solid tori of radius `3 / 2`, is the image
under the differential of the surgery map of a field with the Chern class `∏ t_j ^ (k j)`.  The
same family `k`, neither the opposite one nor another, is the Chern class there. -/
theorem IsChargeStructure.exists_isChargeField_eqOn (h : IsChargeStructure o Tb φ k σ) :
    ∃ (u : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y)
      (G : ∀ x : M, TangentSpace (𝓡 3) x) (hG : IsRelativeVectorField (𝓡 3) G),
      IsChargeField Tb k u ∧ SmoothEulerStructure.mk G hG = σ ∧
        ∀ y, (∀ i t w, ‖w‖ ≤ 3 / 2 → Tb i (t, w) ≠ y) →
          G (φ y) = mfderiv (𝓡 3) (𝓡 3) φ y (u y) := by
  obtain ⟨hS, -, u, K, Tb', u₀, u₁, G, hG, hu, ⟨s, hs⟩, hu₀, -, hglue, hσ⟩ := h
  refine ⟨u, G, hG, hu, hσ, fun y hy => ?_⟩
  have hcompl : y ∈ L.complement := (Knot.Link.mem_complement L y).2 fun i t e =>
    hy i t 0 (by norm_num) ((Tb.core i t).trans e)
  have hext : y ∈ Tb.exterior := fun hy' => by
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hy'
    exact hy i t w (by linarith [mem_ball_zero_iff.1 hw]) rfl
  -- a point of a punctured new solid torus comes from the point of the old one of the same modulus
  have hpoint : ∀ (j : Fin n) (t : ℝ) (w : ℂ), w ≠ 0 → ∃ (t' : ℝ) (w' : ℂ),
      ‖w'‖ = ‖w‖ ∧ Tb j (t', w') ∈ L.complement ∧ φ (Tb j (t', w')) = Tb' j (t, w) := by
    intro j t w hw
    refine ⟨-Complex.arg w - (s j : ℝ) * t,
      Complex.exp ((Real.log ‖w‖ : ℂ) + (t : ℂ) * Complex.I), ?_,
      Tb.mem_complement j _ (Complex.exp_ne_zero _), ?_⟩
    · rw [Complex.norm_exp]
      simp [Real.exp_log (norm_pos_iff.2 hw)]
    · rw [← hs j t (Real.log ‖w‖) (Complex.arg w), Complex.exp_add, ← Complex.ofReal_exp,
        Real.exp_log (norm_pos_iff.2 hw), Complex.norm_mul_exp_arg_mul_I]
  -- so the image of `y` is outside the new solid tori of radius `3 / 2`
  have key : ∀ (j : Fin n) (t : ℝ) (w : ℂ), ‖w‖ ≤ 3 / 2 → Tb' j (t, w) ≠ φ y := by
    intro j t w hw e
    rcases ne_or_eq w 0 with hw0 | rfl
    · obtain ⟨t', w', hn, hm, he⟩ := hpoint j t w hw0
      exact hy j t' w' (by rwa [hn]) (hS.injOn hm hcompl (he.trans e))
    · have hclosed : IsClosed (⋃ i, Tb i '' (univ ×ˢ closedBall (0 : ℂ) (3 / 2))) :=
        isClosed_iUnion_of_finite fun i => (Tb.isCompact_image_closedBall i _).isClosed
      have hemb := hS
      obtain ⟨-, -, _, _, _, hemb, -⟩ := hemb
      have hopen := hemb.isOpenMap _
        (hclosed.isOpen_compl.preimage continuous_subtype_val : IsOpen
          ((Subtype.val : L.complement → _) ⁻¹'
            (⋃ i, Tb i '' (univ ×ˢ closedBall (0 : ℂ) (3 / 2)))ᶜ))
      have hmem : φ y ∈ (fun z : L.complement => φ z) ''
          ((Subtype.val : L.complement → _) ⁻¹'
            (⋃ i, Tb i '' (univ ×ˢ closedBall (0 : ℂ) (3 / 2)))ᶜ) := by
        refine ⟨⟨y, hcompl⟩, fun hy' => ?_, rfl⟩
        obtain ⟨i, ⟨t', w'⟩, ⟨-, hw'⟩, he⟩ := mem_iUnion.1 hy'
        exact hy i t' w' (mem_closedBall_zero_iff.1 hw') he
      have hc : Continuous fun r : ℝ => Tb' j (t, (r : ℂ)) :=
        (Tb'.contMDiff j).continuous.comp (continuous_const.prodMk Complex.continuous_ofReal)
      have hnhds : (fun r : ℝ => Tb' j (t, (r : ℂ))) ⁻¹' _ ∈ nhds (0 : ℝ) :=
        (hopen.preimage hc).mem_nhds (by simpa [e] using hmem)
      obtain ⟨r, hr0, hr1, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 3 / 2 ∧
          r ∈ (fun r : ℝ => Tb' j (t, (r : ℂ))) ⁻¹' _ := by
        obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hnhds
        refine ⟨min (ε / 2) 1, lt_min (by linarith) one_pos,
          (min_le_right _ _).trans (by norm_num), hsub ?_⟩
        rw [mem_ball_zero_iff, Real.norm_of_nonneg (le_min (by linarith) zero_le_one)]
        exact (min_le_left _ _).trans_lt (by linarith)
      obtain ⟨z, hz, hzr⟩ := hr
      obtain ⟨t', w', hn, hm, he⟩ := hpoint j t (r : ℂ) (by exact_mod_cast hr0.ne')
      refine hz (mem_iUnion.2 ⟨j, (t', w'), ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩,
        hS.injOn hm z.2 (he.trans hzr.symm)⟩)
      rw [hn, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact hr1
  refine ((hglue.2.2 (φ y) fun i p hp e => ?_).1 fun hy' => ?_).trans (hu₀ y hext)
  · refine key i p.1 _ ?_ e.symm
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_ofReal_mul_I, mul_one,
      Real.norm_of_nonneg (by linarith [hp.2])]
    linarith [hp.1]
  · obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, e⟩ := mem_iUnion.1 hy'
    exact key i t w (by linarith [mem_ball_zero_iff.1 hw]) e

/-- Property. Only charges present Euler structures: the family `k` has the parity of `1` plus
the linking numbers with the other components. -/
theorem IsChargeStructure.isCharge (h : IsChargeStructure o Tb φ k σ) : IsCharge L k :=
  h.2.1

/-- Value. On a framed knot only odd integers present Euler structures, whatever the manifold
obtained by the surgery is. -/
theorem IsChargeStructure.odd_of_knot
    {L₁ : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {Tb₁ : Knot.Tube L₁}
    {k₁ : Fin 1 → ℤ} (h : IsChargeStructure o Tb₁ φ k₁ σ) : Odd (k₁ 0) :=
  (isCharge_knot_iff L₁ k₁).1 h.2.1

/-- Example. Surgery on the unknot with framing `-1` gives the 3-sphere, and each of the charges
`1` and `-1` presents there the class of the field `x ↦ x i`. -/
theorem isChargeStructure_unknot (k : ℤ) (hk : k = 1 ∨ k = -1) :
    IsChargeStructure (Manifold.sphereOrientation 3) (Knot.SphereTube.tube (-1))
      UnknotSurgery.unknotTwist (fun _ => k)
      (SmoothEulerStructure.mk _ isRelativeVectorField_quatFrame_single) :=
  UnknotCharge.isChargeStructure_unknot k hk

/-- Failing example. The integer `0` presents no Euler structure on the unknot: it is not a
charge. -/
theorem not_isChargeStructure_unknot_zero
    (σ : SmoothEulerStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ¬ IsChargeStructure (Manifold.sphereOrientation 3) (Knot.SphereTube.tube (-1))
      UnknotSurgery.unknotTwist (fun _ => 0) σ :=
  fun h => by
    have h' := (isCharge_knot_iff _ _).1 h.2.1
    simp at h'

/-- Value. For every surgery on the unknot `z₂ = 0` framed by `0` the charge `-1` presents the
class of a field which off the new core is carried from the field `(z₁, z₂) ↦ (0, -i z₂)`, minus
the rotation of `z₂`.  Here the charge is not symmetric: the sign of `k` can be seen. -/
theorem exists_isChargeStructure_unknot_zero_neg_one
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0) 0 1 o φ) :
    ∃ (v : ∀ x : M, TangentSpace (𝓡 3) x) (hv : IsRelativeVectorField (𝓡 3) v),
      (∀ y ∈ Knot.SphereTube.greatCircle.complement, v (φ y) = mfderiv (𝓡 3) (𝓡 3) φ y
        (Knot.SphereTube.torusField (fun _ => 0) (fun _ => 0) (fun _ => -1) y)) ∧
      IsChargeStructure o (Knot.SphereTube.tube 0) φ (fun _ => -1)
        (SmoothEulerStructure.mk v hv) :=
  UnknotCharge.exists_isChargeStructure_zero_neg_one hφ

/-- Example. Surgery on the unknot with framing `0` exists, its first homology is infinite
cyclic, and the charge `-1` presents an Euler structure there. -/
theorem exists_isChargeStructure_infiniteCyclic :
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N) (oN : Manifold.Orientation (𝓡 3) N)
      (ψ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → N) (τ : SmoothEulerStructure (𝓡 3) N),
      IsChargeStructure oN (Knot.SphereTube.tube 0) ψ (fun _ => -1) τ ∧
        ∀ x : N, Nonempty
          (Abelianization (FundamentalGroup N x) ≃* Multiplicative (ZMod 0)) := by
  obtain ⟨N, i₁, i₂, i₃, oN, hN⟩ := exists_isOrientedDehnSurgery_sphere
    (Knot.SphereTube.tube 0) (fun i => Knot.SphereTube.preserves_sphereOrientation 0 i)
    (p := 0) (q := 1) fun _ => isCoprime_one_right
  obtain ⟨ψ, hψ⟩ := (isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ 0 1 oN).1 hN
  obtain ⟨v, hv, -, h⟩ := UnknotCharge.exists_isChargeStructure_zero_neg_one hψ
  refine ⟨N, i₁, i₂, i₃, oN, ψ, _, h, fun x => ?_⟩
  have := hψ.nonempty_abelianization_mulEquiv_zmod x
  rwa [Knot.SphereTube.sphereLinkingNumber_corePair_tube] at this

/-- Value. For the empty link the Euler structure presented by the empty charge is the class of
the image, under the differential of the surgery map, of a field which represents the Euler
structure of the exterior, the whole sphere. -/
theorem isChargeStructure_iff_of_zero
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 0} (Tb : Knot.Tube L)
    (k : Fin 0 → ℤ) :
    IsChargeStructure o Tb φ k σ ↔
      IsSurgeryMap (Manifold.sphereOrientation 3) Tb 0 1 o φ ∧
        ∃ (u : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y)
          (G : ∀ x : M, TangentSpace (𝓡 3) x) (hG : IsRelativeVectorField (𝓡 3) G),
          IsChargeField Tb k u ∧ (∀ y, G (φ y) = mfderiv (𝓡 3) (𝓡 3) φ y (u y)) ∧
            SmoothEulerStructure.mk G hG = σ := by
  have hext : ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, y ∈ Tb.exterior := fun y hy => by
    obtain ⟨j, -⟩ := mem_iUnion.1 hy
    exact j.elim0
  constructor
  · rintro ⟨hS, -, u, K, Tb', u₀, u₁, G, hG, hu, -, hu₀, -, hglue, hσ⟩
    refine ⟨hS, u, G, hG, hu, fun y => ?_, hσ⟩
    rw [(IsChargeStructure.isGluedField_iff_of_zero Tb').1 hglue (φ y)]
    exact hu₀ y (hext y)
  · rintro ⟨hS, u, G, hG, hu, hGφ, hσ⟩
    have : T2Space M := hS.1
    let K : Knot.Link (𝓡 3) M 0 :=
      ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0⟩
    let Tb' : Knot.Tube K :=
      ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
        fun i => i.elim0, fun i => i.elim0⟩
    exact ⟨hS, fun j => j.elim0, u, K, Tb', G, G, G, hG, hu,
      ⟨fun i => i.elim0, fun j => j.elim0⟩, fun y _ => hGφ y, fun j => j.elim0,
      (IsChargeStructure.isGluedField_iff_of_zero Tb').2 fun _ => rfl, hσ⟩

/-- Value. The 3-sphere has one Euler structure: on the unknot with framing `-1` each of the
charges `1` and `-1` presents every Euler structure of the sphere. -/
theorem isChargeStructure_unknot_forall (k : ℤ) (hk : k = 1 ∨ k = -1)
    (τ : SmoothEulerStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    IsChargeStructure (Manifold.sphereOrientation 3) (Knot.SphereTube.tube (-1))
      UnknotSurgery.unknotTwist (fun _ => k) τ :=
  SmoothEulerStructure.sphere_eq _ τ ▸ isChargeStructure_unknot k hk

end ChargeStructure

section ZeroSurgery

/-! ### The surgery on the unknot with framing zero

The manifold is `S¹ × S²`, with infinitely many Euler structures.  The tube `T'` of the new solid
torus below has as core the positive meridian of the unknot and as parallel the unknot. -/

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {k k' : Fin 1 → ℤ}
  {σ σ' : SmoothEulerStructure (𝓡 3) M} {K : Knot.Link (𝓡 3) M 1} {T' : Knot.Tube K}

/-- Property. On the surgery on the unknot framed by `0` a charge presents one Euler structure,
whatever fields, knots and tubes are chosen, and different charges present different ones. -/
theorem IsChargeStructure.eq_iff_of_unknot_zero
    (h : IsChargeStructure o (Knot.SphereTube.tube 0) φ k σ)
    (h' : IsChargeStructure o (Knot.SphereTube.tube 0) φ k' σ') : σ = σ' ↔ k = k' :=
  ZeroSurgery.eq_iff_charge_eq h h'

/-- Property. `e^M_{2 - k} = (e^M_k)⁻¹`: on the surgery on the unknot framed by `0` two charges
present opposite Euler structures exactly when their sum is `2`. -/
theorem IsChargeStructure.eq_conj_iff_of_unknot_zero [TopologicalSpace.MetrizableSpace M]
    (h : IsChargeStructure o (Knot.SphereTube.tube 0) φ k σ)
    (h' : IsChargeStructure o (Knot.SphereTube.tube 0) φ k' σ') :
    σ' = σ.conj ↔ k 0 + k' 0 = 2 :=
  ZeroSurgery.eq_conj_iff h h'

/-- Property. `e^M_{k + 2} = h e^M_k` for the class `h` of the core of the new solid torus,
directed as the positive meridian: twisting along this core adds `2` to the charge, and not
`-2`. -/
theorem IsChargeStructure.eq_mk_twist_iff_of_unknot_zero
    (hT' : ∀ t a θ : ℝ, T' 0 (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) =
      φ (Knot.SphereTube.tube 0 0 (-θ, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I))))
    (h : IsChargeStructure o (Knot.SphereTube.tube 0) φ k σ)
    (h' : IsChargeStructure o (Knot.SphereTube.tube 0) φ k' σ')
    {u v : ∀ x : M, TangentSpace (𝓡 3) x} {hu : IsRelativeVectorField (𝓡 3) u}
    {hv : IsRelativeVectorField (𝓡 3) v} (hmk : SmoothEulerStructure.mk u hu = σ)
    (htw : IsTwistOn univ T' u v) :
    σ' = SmoothEulerStructure.mk v hv ↔ k' 0 = k 0 + 2 :=
  ZeroSurgery.eq_mk_twist_iff hT' h h' hmk htw

/-- Value. On the surgery on the unknot framed by `0` the charges `1` and `-1` present different
Euler structures: that of `1` is the twist of that of `-1` along the directed core and is its own
opposite, that of `-1` is not. -/
theorem exists_isChargeStructure_unknot_zero_one_ne [TopologicalSpace.MetrizableSpace M]
    (hφ : IsSurgeryMap (Manifold.sphereOrientation 3) (Knot.SphereTube.tube 0) 0 1 o φ) :
    ∃ (σ₁ σ₀ : SmoothEulerStructure (𝓡 3) M) (K : Knot.Link (𝓡 3) M 1) (T' : Knot.Tube K)
      (u v : ∀ x : M, TangentSpace (𝓡 3) x) (hu : IsRelativeVectorField (𝓡 3) u)
      (hv : IsRelativeVectorField (𝓡 3) v),
      IsChargeStructure o (Knot.SphereTube.tube 0) φ (fun _ => 1) σ₁ ∧
      IsChargeStructure o (Knot.SphereTube.tube 0) φ (fun _ => -1) σ₀ ∧
      (∀ t a θ : ℝ, T' 0 (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) =
        φ (Knot.SphereTube.tube 0 0 (-θ, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I)))) ∧
      IsTwistOn univ T' u v ∧ SmoothEulerStructure.mk u hu = σ₀ ∧
      SmoothEulerStructure.mk v hv = σ₁ ∧ σ₁ ≠ σ₀ ∧ σ₁.conj = σ₁ ∧ σ₀.conj ≠ σ₀ := by
  have := hφ.1
  obtain ⟨σ₁, h₁⟩ := UnknotCharge.exists_isChargeStructure_zero_one hφ
  obtain ⟨w, hw, -, h₀⟩ := UnknotCharge.exists_isChargeStructure_zero_neg_one hφ
  obtain ⟨K, T', hT', -⟩ := UnknotCharge.exists_directedTube_zero hφ
  obtain ⟨u, v, hu, hv, hmk, htw⟩ := ZeroSurgery.exists_twist T' (SmoothEulerStructure.mk w hw)
  refine ⟨σ₁, _, K, T', u, v, hu, hv, h₁, h₀, hT', htw, hmk,
    ((h₀.eq_mk_twist_iff_of_unknot_zero hT' h₁ hmk htw).2 (by norm_num)).symm, fun he => ?_,
    ((h₁.eq_conj_iff_of_unknot_zero h₁).2 (by norm_num)).symm, fun he => ?_⟩
  · simpa using congrFun ((h₁.eq_iff_of_unknot_zero h₀).1 he) 0
  · simpa using (h₀.eq_conj_iff_of_unknot_zero h₀).1 he.symm

/-- Value. The Chern class `c(e^M_{-1})` is the class of the meridian taken `-2` times: the field
of the charge `-1`, twisted twice along the directed core, represents the opposite Euler
structure.  With `h` in place of `h⁻¹` it would be untwisted twice. -/
theorem IsChargeStructure.mk_twist_twist_of_unknot_zero [TopologicalSpace.MetrizableSpace M]
    (hT' : ∀ t a θ : ℝ, T' 0 (t, Complex.exp ((a : ℂ) + (θ : ℂ) * Complex.I)) =
      φ (Knot.SphereTube.tube 0 0 (-θ, Complex.exp ((a : ℂ) + (t : ℂ) * Complex.I))))
    (h : IsChargeStructure o (Knot.SphereTube.tube 0) φ k σ) (hk : k 0 = -1)
    {u v u' v' : ∀ x : M, TangentSpace (𝓡 3) x} {hu : IsRelativeVectorField (𝓡 3) u}
    {hv : IsRelativeVectorField (𝓡 3) v} (hmk : SmoothEulerStructure.mk u hu = σ)
    (htw : IsTwistOn univ T' u v) {hu' : IsRelativeVectorField (𝓡 3) u'}
    {hv' : IsRelativeVectorField (𝓡 3) v'}
    (hmk' : SmoothEulerStructure.mk u' hu' = SmoothEulerStructure.mk v hv)
    (htw' : IsTwistOn univ T' u' v') :
    SmoothEulerStructure.mk v' hv' = σ.conj :=
  ZeroSurgery.mk_twist_twist_eq_conj hT' h hk hmk htw hu' hv' hmk' htw'

end ZeroSurgery

end Manifold3
