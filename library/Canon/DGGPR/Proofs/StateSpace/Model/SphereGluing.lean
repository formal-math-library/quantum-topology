/-
A piece of space and its outside, glued to the 3-sphere.
-/
import Canon.Lemmas.CGP.HalfSpaceStereo
import Canon.Lemmas.CGP.UnitBall.Ball
import Canon.Lemmas.Knot.SphereBridge
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Geometry.Manifold.Sheaf.Basic

/-!
# A piece of space glued to its outside

Space is read in the 3-sphere in two ways: by the inverse stereographic projection, and by the
same map followed by the half turn which exchanges the two poles.  The two readings differ by
the inversion that keeps the orientation.  So a filling of a surface realised as a compact piece
of space about the origin, and a cofilling realised as its inverted outside, glue along the
surface to the 3-sphere.

## Main definitions

* `DGGPR.StateSpace.SphereGluing.near`, `DGGPR.StateSpace.SphereGluing.far`: the two readings of
  space in the 3-sphere;
* `DGGPR.StateSpace.SphereGluing.turnInv`: the inversion between them.

## Main results

* `DGGPR.StateSpace.SphereGluing.isGluing_sphere`: the 3-sphere is a gluing of a piece of space
  and its inverted outside.
-/

open scoped Manifold ContDiff Topology
open Set Function Metric BordismB

noncomputable section

namespace DGGPR.StateSpace.SphereGluing

private abbrev R3 := ℝ × ℝ × ℝ

private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The inversion in the unit sphere of space followed by the reflection in the first
coordinate; it sends the origin to itself. -/
def turnInv (p : R3) : R3 :=
  (-p.1 / (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2), p.2.1 / (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2),
    p.2.2 / (p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2))

/-- The sum of the squares of the coordinates is positive away from the origin. -/
theorem sq_sum_pos {p : R3} (hp : p ≠ 0) : 0 < p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 := by
  obtain ⟨x, y, z⟩ := p
  by_contra h
  have h' : x ^ 2 + y ^ 2 + z ^ 2 ≤ 0 := not_lt.1 h
  exact hp (Prod.ext (by nlinarith [sq_nonneg y, sq_nonneg z] : x = 0)
    (Prod.ext (by nlinarith [sq_nonneg x, sq_nonneg z] : y = 0)
      (by nlinarith [sq_nonneg x, sq_nonneg y] : z = 0)))

/-- The inversion of a point other than the origin is not the origin. -/
theorem turnInv_ne_zero {p : R3} (hp : p ≠ 0) : turnInv p ≠ 0 := by
  intro h
  have hs := (sq_sum_pos hp).ne'
  simp only [turnInv, Prod.mk_eq_zero, div_eq_zero_iff, neg_eq_zero, hs, or_false] at h
  exact hp (Prod.ext h.1 (Prod.ext h.2.1 h.2.2))

/-- The inversion is an involution. -/
theorem turnInv_turnInv (p : R3) : turnInv (turnInv p) = p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [turnInv]
  obtain ⟨x, y, z⟩ := p
  have hs : x ^ 2 + y ^ 2 + z ^ 2 ≠ 0 := (sq_sum_pos hp).ne'
  simp only [turnInv, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp

/-- The half turn of `ℝ⁴` about the plane of the middle two axes: it changes the signs of the
first and of the last coordinate. -/
def halfTurn : E4 ≃ₗᵢ[ℝ] E4 :=
  (Submodule.span ℝ {(EuclideanSpace.single 0 1 : E4)})ᗮ.reflection.trans
    (Submodule.span ℝ {(EuclideanSpace.single 3 1 : E4)})ᗮ.reflection

/-- The half turn in coordinates. -/
theorem halfTurn_apply (v : E4) : halfTurn v = !₂[-v 0, v 1, v 2, -v 3] := by
  ext i
  fin_cases i <;>
    simp [halfTurn, LinearIsometryEquiv.trans_apply, Submodule.reflection_orthogonal,
      Submodule.reflection_singleton_apply, EuclideanSpace.inner_single_left] <;> ring

/-- The half turn has positive determinant. -/
theorem det_halfTurn_pos :
    0 < LinearMap.det (halfTurn.toLinearEquiv : E4 →ₗ[ℝ] E4) := by
  have key : ∀ v : E4, v ≠ 0 →
      LinearMap.det ((Submodule.span ℝ {v})ᗮ.reflection.toLinearEquiv : E4 →ₗ[ℝ] E4) = -1 :=
    fun v hv => by
      have h1 := (Submodule.span ℝ {v})ᗮ.det_reflection
      rwa [Submodule.orthogonal_orthogonal, finrank_span_singleton hv, pow_one] at h1
  rw [halfTurn, LinearIsometryEquiv.toLinearEquiv_trans, LinearEquiv.coe_trans,
    LinearMap.det_comp, key _ (by simp), key _ (by simp)]
  norm_num

/-- The half turn as a diffeomorphism of the 3-sphere. -/
def turnSphere : sphere (0 : E4) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ sphere (0 : E4) 1 :=
  have _hfact := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  ⟨Manifold.sphereEquiv halfTurn,
    (Manifold.contMDiff_sphereEquiv (n := 3) halfTurn).of_le le_top,
    (Manifold.contMDiff_sphereEquiv (n := 3) halfTurn.symm).of_le le_top⟩

/-- The half turn keeps the orientation of the 3-sphere. -/
theorem preserves_turnSphere :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) turnSphere :=
  (Manifold.preserves_sphereEquiv_iff 3 halfTurn).2 det_halfTurn_pos

/-- The identity of the 3-sphere, onto the 3-sphere charted over the half-space. -/
private abbrev overHalf :=
  Manifold.OverHalfSpace.diffeomorph 3 (sphere (0 : E4) 1) ∞

/-- Space read in the 3-sphere by the inverse stereographic projection. -/
def near (p : R3) : (BordismB.sphere 2).carrier :=
  CGP.halfSpaceStereo p

/-- Space read in the 3-sphere from the other pole. -/
def far (p : R3) : (BordismB.sphere 2).carrier :=
  overHalf (turnSphere (CGP.stereoCoords p))

/-- The first reading of space is injective. -/
theorem injective_near : Injective near :=
  CGP.injective_halfSpaceStereo

/-- The second reading of space is injective. -/
theorem injective_far : Injective far :=
  overHalf.injective.comp (turnSphere.injective.comp CGP.injective_stereoCoords)

/-- Away from the origin the second reading is the first one of the inverted point. -/
theorem far_eq_near {p : R3} (hp : p ≠ 0) : far p = near (turnInv p) := by
  obtain ⟨x, y, z⟩ := p
  have hs := sq_sum_pos hp
  have hn : ∀ a b c : ℝ, ‖Skein.ofCoords3 (a, b, c)‖ ^ 2 = a ^ 2 + b ^ 2 + c ^ 2 := fun a b c => by
    simp [Skein.ofCoords3_apply, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  refine congrArg overHalf (Subtype.ext ?_)
  show halfTurn (Knot.stereoInv (Skein.ofCoords3 (x, y, z)) : E4) =
    (Knot.stereoInv (Skein.ofCoords3 (turnInv (x, y, z))) : E4)
  rw [halfTurn_apply, Knot.stereoInv_apply, Knot.stereoInv_apply]
  simp only [turnInv, hn]
  simp only [Skein.ofCoords3_apply]
  have h1 : x ^ 2 + y ^ 2 + z ^ 2 ≠ 0 := hs.ne'
  have h2 : x ^ 2 + y ^ 2 + z ^ 2 + 1 ≠ 0 := by positivity
  ext i
  fin_cases i <;> simp <;> field_simp <;> ring

/-- The first reading misses one point only, the image of the origin in the second. -/
theorem compl_range_near : (range near)ᶜ = {far 0} := by
  have hp : overHalf.symm (far 0) = Knot.spherePole := by
    show overHalf.symm (overHalf _) = _
    rw [Diffeomorph.symm_apply_apply]
    apply Subtype.ext
    show halfTurn (Knot.stereoInv (Skein.ofCoords3 0) : E4) = _
    rw [halfTurn_apply, Knot.stereoInv_apply, map_zero]
    ext i
    fin_cases i <;> simp [Knot.spherePole]
  ext q
  refine ⟨fun hq => ?_, ?_⟩
  · by_contra h
    have hq' : overHalf.symm q ∈ range Knot.stereoInv := by
      rw [Knot.range_stereoInv_eq_compl_pole, ← hp]
      exact fun e => h (overHalf.symm.injective e)
    obtain ⟨v, hv⟩ := hq'
    refine hq ⟨Knot.coords3 v, ?_⟩
    show overHalf (Knot.stereoInv (Skein.ofCoords3 (Knot.coords3 v))) = q
    rw [Skein.ofCoords3_coords3]
    exact (congrArg overHalf hv).trans (overHalf.apply_symm_apply q)
  · rintro rfl ⟨v, hv⟩
    have h : Knot.spherePole ∈ range Knot.stereoInv := by
      rw [← hp, ← hv]
      exact ⟨_, (overHalf.symm_apply_apply _).symm⟩
    rw [Knot.range_stereoInv_eq_compl_pole] at h
    exact h rfl

/-- The first reading is a local diffeomorphism. -/
theorem isLocalDiffeomorph_near :
    IsLocalDiffeomorph 𝓘(ℝ, R3) (𝓡∂ (2 + 1)) ∞ near := fun p =>
  IsLocalDiffeomorphAt.comp _ _
    ((ContinuousLinearEquiv.equivOfInverse Skein.ofCoords3 Knot.coords3 Skein.coords3_ofCoords3
      Skein.ofCoords3_coords3).toDiffeomorph.isLocalDiffeomorph p)
    (CGP.UnitBall.isLocalDiffeomorphAt_stereoInv _)

/-- The second reading is a local diffeomorphism. -/
theorem isLocalDiffeomorph_far :
    IsLocalDiffeomorph 𝓘(ℝ, R3) (𝓡∂ (2 + 1)) ∞ far := fun p => by
  have h := IsLocalDiffeomorphAt.comp _ _ (isLocalDiffeomorph_near p)
    (((overHalf.symm.trans turnSphere).trans overHalf).isLocalDiffeomorph _)
  exact Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h
    (Filter.Eventually.of_forall fun q => congrArg overHalf
      (congrArg turnSphere (overHalf.symm_apply_apply _)).symm)

/-- The first reading keeps the orientation. -/
theorem preservesAt_near (p : R3) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, R3) RibbonGraphB.spaceOrientation).PreservesAt
      (BordismB.sphere 2).orientation near p :=
  CGP.isOrientedCube_halfSpaceStereo.2.1 p

/-- The second reading keeps the orientation. -/
theorem preservesAt_far (p : R3) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, R3) RibbonGraphB.spaceOrientation).PreservesAt
      (BordismB.sphere 2).orientation far p :=
  (CGP.preserves_diffeomorph_overHalfSpace_sphere _).comp
    ((preserves_turnSphere _).comp (CGP.isOrientedCube_stereoCoords.2.1 p)
      ((turnSphere.contMDiff _).mdifferentiableAt (by simp))
      ((CGP.isOrientedCube_stereoCoords.1 p).mdifferentiableAt (by simp)))
    ((overHalf.contMDiff _).mdifferentiableAt (by simp))
    (((turnSphere.contMDiff _).comp p (CGP.isOrientedCube_stereoCoords.1 p)).mdifferentiableAt
      (by simp))

variable {S : ClosedOrientedManifold 2} {W₁ : BordismB (ClosedOrientedManifold.empty 2) S}
  {W₂ : BordismB S (ClosedOrientedManifold.empty 2)}

/-- **A piece of space and its inverted outside glue to the 3-sphere.**  Let a filling of a
surface be realised onto the piece `K` of space and a cofilling onto the inversion of the outside
of the inner part `U` of `K`, which holds the origin, both positively, `c` being a bicollar of
`K \ U` which restricts to the two collars.  Then the 3-sphere is a gluing of the two, read by
the two readings of space. -/
theorem isGluing_sphere {ι₁ : W₁.carrier → R3} {ι₂ : W₂.carrier → R3} {c : ℝ × S.carrier → R3}
    {K U : Set R3} (hUK : U ⊆ K) (h0 : (0 : R3) ∈ U)
    (hseam : K \ U ⊆ range fun y => c (0, y))
    (hι₁c : Continuous ι₁) (hι₁i : Injective ι₁) (hι₁r : range ι₁ = K)
    (hι₁l : ∀ w, w ∉ W₁.outCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, R3) ∞ ι₁ w ∧
        W₁.orientation.PreservesAt
          (Manifold.Orientation.ofModel 𝓘(ℝ, R3) RibbonGraphB.spaceOrientation) ι₁ w)
    (hι₂c : Continuous ι₂) (hι₂i : Injective ι₂)
    (hι₂r : range ι₂ = {q | q = 0 ∨ turnInv q ∉ U})
    (hι₂l : ∀ w, w ∉ W₂.inCollar '' {p | p.1.1 0 = 0} →
      IsLocalDiffeomorphAt (𝓡∂ (2 + 1)) 𝓘(ℝ, R3) ∞ ι₂ w ∧
        W₂.orientation.PreservesAt
          (Manifold.Orientation.ofModel 𝓘(ℝ, R3) RibbonGraphB.spaceOrientation) ι₂ w)
    (hc : ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, R3) ∞ c (0, y) ∧ c (0, y) ∉ U)
    (hcollar : ∃ ε : ℝ, 0 < ε ∧ ∀ t y, 0 ≤ t → t < ε →
      ι₁ (W₁.outCollar (Manifold.halfLineMk t, y)) = c (-t, y) ∧
        ι₂ (W₂.inCollar (Manifold.halfLineMk t, y)) = turnInv (c (t, y))) :
    IsGluing W₁ W₂ (BordismB.sphere 2) (near ∘ ι₁) (far ∘ ι₂) := by
  obtain ⟨ε, hε, hcol⟩ := hcollar
  have hne : ∀ y, c (0, y) ≠ 0 := fun y e => (hc y).2 (e ▸ h0)
  have hzero : ∀ y, ι₁ (W₁.outCollar (Manifold.halfLineMk 0, y)) = c (0, y) ∧
      ι₂ (W₂.inCollar (Manifold.halfLineMk 0, y)) = turnInv (c (0, y)) := fun y => by
    simpa using hcol 0 y le_rfl hε
  have hnfar : ∀ {q : R3}, q ≠ 0 → far (turnInv q) = near q := fun {q} hq => by
    rw [far_eq_near (turnInv_ne_zero hq), turnInv_turnInv]
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine IsGluing.mk (isLocalDiffeomorph_near.contMDiff.continuous.comp hι₁c)
    (isLocalDiffeomorph_far.contMDiff.continuous.comp hι₂c) (injective_near.comp hι₁i)
    (injective_far.comp hι₂i) ?_ ?_
    (fun w hw => IsLocalDiffeomorphAt.comp _ _ (hι₁l w hw).1 (isLocalDiffeomorph_near _))
    (fun w hw => (preservesAt_near _).comp (hι₁l w hw).2
      ((isLocalDiffeomorph_near _).mdifferentiableAt hn)
      ((hι₁l w hw).1.mdifferentiableAt hn))
    (fun w hw => IsLocalDiffeomorphAt.comp _ _ (hι₂l w hw).1 (isLocalDiffeomorph_far _))
    (fun w hw => (preservesAt_far _).comp (hι₂l w hw).2
      ((isLocalDiffeomorph_far _).mdifferentiableAt hn)
      ((hι₂l w hw).1.mdifferentiableAt hn)) ?_
    ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩ ⟨1, one_pos, fun p _ => isEmptyElim p.2⟩
  · refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ range near
    · obtain ⟨q, rfl⟩ := hx
      by_cases hq : q ∈ K
      · rw [← hι₁r] at hq
        obtain ⟨w, rfl⟩ := hq
        exact .inl ⟨w, rfl⟩
      · have hq0 : q ≠ 0 := fun e => hq (e ▸ hUK h0)
        have : turnInv q ∈ range ι₂ := by
          rw [hι₂r]
          exact .inr (by rw [turnInv_turnInv]; exact fun h => hq (hUK h))
        obtain ⟨w, hw⟩ := this
        exact .inr ⟨w, by rw [Function.comp_apply, hw, hnfar hq0]⟩
    · obtain rfl : x = far 0 := Set.eq_of_mem_singleton (compl_range_near ▸ mem_compl hx)
      have : (0 : R3) ∈ range ι₂ := hι₂r ▸ Or.inl rfl
      obtain ⟨w, hw⟩ := this
      exact .inr ⟨w, congrArg far hw⟩
  · intro w₁ w₂
    constructor
    · intro h
      have hq0 : ι₂ w₂ ≠ 0 := fun e => by
        have h' : far (0 : R3) ∈ (range near)ᶜ := compl_range_near ▸ rfl
        exact h' ⟨ι₁ w₁, h.trans (congrArg far e)⟩
      have hq : ι₁ w₁ = turnInv (ι₂ w₂) := injective_near (h.trans (far_eq_near hq0))
      have hnU : turnInv (ι₂ w₂) ∉ U :=
        ((hι₂r ▸ mem_range_self w₂ : ι₂ w₂ ∈ {q : R3 | q = 0 ∨ turnInv q ∉ U}).resolve_left hq0)
      obtain ⟨y, hy⟩ := hseam ⟨hι₁r ▸ mem_range_self w₁, hq ▸ hnU⟩
      refine ⟨y, hι₁i (hy.symm.trans (hzero y).1.symm), hι₂i ?_⟩
      rw [(hzero y).2, show c (0, y) = ι₁ w₁ from hy, hq, turnInv_turnInv]
    · rintro ⟨y, rfl, rfl⟩
      show near _ = far _
      rw [(hzero y).1, (hzero y).2, hnfar (hne y)]
  · intro y
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp _ _ (hc y).1 (isLocalDiffeomorph_near _)) ?_
    have h1 : ∀ᶠ p : ℝ × S.carrier in 𝓝 (0, y), |p.1| < ε :=
      (continuous_abs.comp continuous_fst).continuousAt.eventually_lt continuousAt_const
        (by simpa using hε)
    have h2 : ∀ᶠ p : ℝ × S.carrier in 𝓝 (0, y), c p ≠ 0 :=
      (hc y).1.contMDiffAt.continuousAt.eventually_ne (hne y)
    filter_upwards [h1, h2] with p hp hp0
    obtain ⟨hl, hr⟩ := abs_lt.1 hp
    unfold BordismB.bicollar
    split_ifs with hs
    · show near (c p) = near (ι₁ _)
      rw [(hcol _ _ (neg_nonneg.2 hs) (by linarith)).1, neg_neg]
    · show near (c p) = far (ι₂ _)
      rw [(hcol _ _ (not_le.1 hs).le hr).2, hnfar hp0]

end DGGPR.StateSpace.SphereGluing

end
