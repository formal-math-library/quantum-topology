/-
Convex bodies cut out by functionals, as cones from an interior point.
-/
import Canon.Other.Proofs.Lemmas.Manifold.PL.ConeExtension
import Canon.Other.Proofs.Lemmas.Manifold.PL.PLBall
import Canon.Other.Proofs.Lemmas.Manifold.PL.Piece

/-!
# Convex bodies as cones from an interior point

Finitely many affine functionals which vanish at a point `c` cut out by the inequalities `ℓ ≤ 1` a
convex set which, when compact, is the cone from `c` over the part where one of them is one.  So a
piecewise-affine bijection of that part with the base of a cone extends to the body.

## Main definitions and results

* `Canon.Ends.body`, `Canon.Ends.bodyBoundary`, `Canon.Ends.IsBody`: the bodies.
* `Canon.Ends.IsBody.exists_extend`: the extension onto a cone.
* `Canon.Ends.cubeFunctionals`: the cube seen from one of its interior points.
-/

noncomputable section

open Set Topology

namespace Canon.Ends

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- The points at which all the functionals are at most one. -/
def body (Λ : Set (E →ᴬ[ℝ] ℝ)) : Set E :=
  {y | ∀ ℓ ∈ Λ, ℓ y ≤ 1}

/-- The points of the body at which one of the functionals is one. -/
def bodyBoundary (Λ : Set (E →ᴬ[ℝ] ℝ)) : Set E :=
  {y | y ∈ body Λ ∧ ∃ ℓ ∈ Λ, ℓ y = 1}

/-- Finitely many functionals, zero at `c`, with a compact body. -/
structure IsBody (c : E) (Λ : Set (E →ᴬ[ℝ] ℝ)) : Prop where
  finite : Λ.Finite
  apply_center : ∀ ℓ ∈ Λ, ℓ c = 0
  isCompact : IsCompact (body Λ)

/-- An affine functional along a ray from one of its zeros. -/
theorem apply_ray_of_eq_zero {ℓ : E →ᴬ[ℝ] ℝ} {c : E} (h : ℓ c = 0) (y : E) (t : ℝ) :
    ℓ (c + t • (y - c)) = t * ℓ y := by
  rw [show c + t • (y - c) = AffineMap.lineMap c y t by
    rw [AffineMap.lineMap_apply_module', add_comm]]
  exact ((ℓ : E →ᵃ[ℝ] ℝ).apply_lineMap c y t).trans
    (by simp [AffineMap.lineMap_apply_module', h])

namespace IsBody

variable {c : E} {Λ : Set (E →ᴬ[ℝ] ℝ)} (hb : IsBody c Λ)
include hb

/-- The boundary of a body is compact. -/
theorem isCompact_boundary : IsCompact (bodyBoundary Λ) := by
  refine hb.isCompact.of_isClosed_subset ?_ fun y hy ↦ hy.1
  rw [show bodyBoundary Λ = body Λ ∩ ⋃ ℓ ∈ Λ, {y | ℓ y = 1} by ext; simp [bodyBoundary]]
  exact hb.isCompact.isClosed.inter
    (hb.finite.isClosed_biUnion fun ℓ _ ↦ isClosed_eq ℓ.continuous continuous_const)

/-- The centre is off the boundary. -/
theorem center_notMem : c ∉ bodyBoundary Λ := fun ⟨_, ℓ, hℓ, h⟩ ↦
  zero_ne_one ((hb.apply_center ℓ hℓ).symm.trans h)

/-- The centre lies in the body. -/
theorem center_mem : c ∈ body Λ := fun ℓ hℓ ↦ (hb.apply_center ℓ hℓ).le.trans zero_le_one

/-- A ray from the centre meets the boundary only once. -/
theorem ray_eq {y z : E} (hy : y ∈ bodyBoundary Λ) (hz : z ∈ bodyBoundary Λ) {s t : ℝ}
    (hs : s ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) (h : c + s • (y - c) = c + t • (z - c)) :
    y = z ∧ s = t := by
  have key : ∀ {y z : E} {s t : ℝ}, y ∈ bodyBoundary Λ → z ∈ bodyBoundary Λ → 0 ≤ t →
      c + s • (y - c) = c + t • (z - c) → s ≤ t := by
    intro y z s t hy hz ht h
    obtain ⟨ℓ, hℓ, h1⟩ := hy.2
    have := congrArg ℓ h
    rw [apply_ray_of_eq_zero (hb.apply_center ℓ hℓ),
      apply_ray_of_eq_zero (hb.apply_center ℓ hℓ), h1, mul_one] at this
    rw [this]
    exact (mul_le_mul_of_nonneg_left (hz.1 ℓ hℓ) ht).trans (mul_one t).le
  obtain rfl := le_antisymm (key hy hz ht.1.le h) (key hz hy hs.1.le h.symm)
  exact ⟨sub_left_injective (smul_right_injective E hs.1.ne' (add_left_cancel h)), rfl⟩

/-- A body is the cone from its centre over its boundary. -/
theorem coneOver_boundary [Nontrivial E] : coneOver c (bodyBoundary Λ) = body Λ := by
  refine Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ ℓ hℓ
    rw [apply_ray_of_eq_zero (hb.apply_center ℓ hℓ)]
    exact (mul_le_mul_of_nonneg_left (hy.1 ℓ hℓ) ht.1).trans (by linarith [ht.2])
  -- on a ray from the centre some functional is positive, as the body is bounded
  have hpos : ∀ y, y ≠ c → ∃ ℓ ∈ Λ, 0 < ℓ y := by
    intro y hy
    by_contra! hle
    obtain ⟨r, hr⟩ := hb.isCompact.isBounded.subset_closedBall c
    have hd : 0 < ‖y - c‖ := norm_pos_iff.2 (sub_ne_zero.2 hy)
    have hmem : c + ((|r| + 1) / ‖y - c‖) • (y - c) ∈ body Λ := fun ℓ hℓ ↦ by
      rw [apply_ray_of_eq_zero (hb.apply_center ℓ hℓ)]
      nlinarith [hle ℓ hℓ, show 0 ≤ (|r| + 1) / ‖y - c‖ by positivity]
    have h := hr hmem
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), div_mul_cancel₀ _ hd.ne'] at h
    linarith [le_abs_self r]
  -- the boundary point on the ray of a point other than the centre
  have hproj : ∀ y ∈ body Λ, y ≠ c → y ∈ coneOver c (bodyBoundary Λ) := by
    intro y hy hne
    obtain ⟨ℓ₀, hℓ₀, hmax⟩ := hb.finite.exists_maximalFor (fun ℓ ↦ ℓ y) Λ
      ((hpos y hne).imp fun ℓ h ↦ h.1)
    replace hmax : ∀ ℓ ∈ Λ, ℓ y ≤ ℓ₀ y := fun ℓ hℓ ↦
      (le_total (ℓ y) (ℓ₀ y)).elim id fun h ↦ hmax hℓ h
    obtain ⟨ℓ₁, hℓ₁, h1⟩ := hpos y hne
    have h0 : 0 < ℓ₀ y := h1.trans_le (hmax ℓ₁ hℓ₁)
    refine ⟨(c + (ℓ₀ y)⁻¹ • (y - c), ℓ₀ y), ⟨⟨fun ℓ hℓ ↦ ?_, ℓ₀, hℓ₀, ?_⟩, h0.le, hy ℓ₀ hℓ₀⟩, ?_⟩
    · rw [apply_ray_of_eq_zero (hb.apply_center ℓ hℓ), ← div_eq_inv_mul, div_le_one h0]
      exact hmax ℓ hℓ
    · rw [apply_ray_of_eq_zero (hb.apply_center ℓ₀ hℓ₀), inv_mul_cancel₀ h0.ne']
    · simp [smul_smul, mul_inv_cancel₀ h0.ne']
  rcases eq_or_ne y c with rfl | hne
  · obtain ⟨z, hz⟩ := exists_ne y
    obtain ⟨ℓ, hℓ, h⟩ := hpos z hz
    -- any boundary point will do
    obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 < r ∧ ∀ ℓ ∈ Λ, r * ℓ z ≤ 1 := by
      refine ⟨(1 + ∑ ℓ ∈ hb.finite.toFinset, |ℓ z|)⁻¹, by positivity, fun ℓ hℓ ↦ ?_⟩
      rw [inv_mul_le_iff₀ (by positivity), mul_one]
      linarith [le_abs_self (ℓ z), Finset.single_le_sum (f := fun ℓ : E →ᴬ[ℝ] ℝ ↦ |ℓ z|)
        (fun _ _ ↦ abs_nonneg _) (hb.finite.mem_toFinset.2 hℓ)]
    have hw : y + r • (z - y) ∈ body Λ := fun ℓ hℓ ↦ by
      rw [apply_ray_of_eq_zero (hb.apply_center ℓ hℓ)]
      exact hr ℓ hℓ
    obtain ⟨⟨b, t⟩, ⟨hbB, -⟩, -⟩ := hproj _ hw (by simp [hr0.ne', sub_eq_zero, hz])
    exact ⟨(b, 0), ⟨hbB, le_rfl, zero_le_one⟩, by simp⟩
  · exact hproj y hy hne

/-- A piecewise-affine bijection of the boundary of a body with the base of a cone whose segments
meet only in the apex extends to the body, the centre going to the apex. -/
theorem exists_extend [Nontrivial E] {φ : E → F} {B : Set F}
    (hφ : IsPiecewiseAffineBijOn φ (bodyBoundary Λ) B) (a : F)
    (huniq : ∀ y ∈ B, ∀ z ∈ B, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Ioc (0 : ℝ) 1,
      a + s • (y - a) = a + t • (z - a) → y = z ∧ s = t) :
    ∃ g, IsPiecewiseAffineBijOn g (body Λ) (coneOver a B) ∧ EqOn g φ (bodyBoundary Λ) ∧
      g c = a := by
  have ha : a ∉ B := fun ha ↦ by
    have := (huniq a ha a ha 1 ⟨one_pos, le_rfl⟩ (1 / 2) ⟨by norm_num, by norm_num⟩ (by simp)).2
    norm_num at this
  obtain ⟨g, hg, hval⟩ := exists_isPiecewiseAffineOn_coneOver hb.isCompact_boundary
    hφ.isPiecewiseAffineOn c a hb.finite
    (fun y hy ↦ hy.2.imp fun ℓ h ↦ ⟨h.1, hb.apply_center ℓ h.1, h.2⟩)
    fun y hy z hz s hs t ht ↦ hb.ray_eq hy hz hs ht
  rw [hb.coneOver_boundary] at hg
  refine ⟨g, ⟨hg, ?_, ?_, ?_⟩, fun y hy ↦ ?_, ?_⟩
  · intro x hx
    rw [← hb.coneOver_boundary] at hx
    obtain ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩ := hx
    show g (c + t • (y - c)) ∈ _
    rw [hval y hy t ht]
    exact add_smul_mem_coneOver (hφ.bijOn.mapsTo hy) ht
  · intro x hx x' hx' h
    rw [← hb.coneOver_boundary] at hx hx'
    obtain ⟨⟨y, s⟩, ⟨hy, hs⟩, rfl⟩ := hx
    obtain ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩ := hx'
    simp only at h hy hz hs ht ⊢
    rw [hval y hy s hs, hval z hz t ht] at h
    have hne : ∀ y ∈ bodyBoundary Λ, φ y - a ≠ 0 := fun y hy h ↦
      ha (sub_eq_zero.1 h ▸ hφ.bijOn.mapsTo hy)
    rcases hs.1.eq_or_lt with rfl | hs0 <;> rcases ht.1.eq_or_lt with rfl | ht0
    · simp
    · simp [hne z hz] at h
      exact absurd h ht0.ne'
    · simp [hs0.ne', hne y hy] at h
    · obtain ⟨hyz, rfl⟩ := huniq _ (hφ.bijOn.mapsTo hy) _ (hφ.bijOn.mapsTo hz) s ⟨hs0, hs.2⟩
        t ⟨ht0, ht.2⟩ h
      rw [hφ.bijOn.injOn hy hz hyz]
  · rintro _ ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hφ.bijOn.surjOn hw
    exact ⟨_, hb.coneOver_boundary.subset (add_smul_mem_coneOver hy ht), hval y hy t ht⟩
  · simpa using hval y hy 1 ⟨zero_le_one, le_rfl⟩
  · obtain ⟨⟨y, t⟩, ⟨hy, -⟩, -⟩ := hb.coneOver_boundary.superset hb.center_mem
    simpa using hval y hy 0 ⟨le_rfl, zero_le_one⟩

end IsBody

section Cube

variable {d : ℕ}

/-- The functional of a facet of the cube, zero at `p` and one on the facet: `q` gives the
coordinate and the sign. -/
def cubeFunctional (p : Fin d → ℝ) (q : Fin d × Bool) : (Fin d → ℝ) →ᴬ[ℝ] ℝ :=
  let σ : ℝ := cond q.2 1 (-1)
  (1 - σ * p q.1)⁻¹ •
    ((σ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) q.1).toContinuousAffineMap -
      ContinuousAffineMap.const ℝ (Fin d → ℝ) (σ * p q.1))

/-- The functionals of the facets of the cube, seen from `p`. -/
def cubeFunctionals (p : Fin d → ℝ) : Set ((Fin d → ℝ) →ᴬ[ℝ] ℝ) :=
  range (cubeFunctional p)

/-- The value of the functional of a facet. -/
theorem cubeFunctional_apply (p : Fin d → ℝ) (q : Fin d × Bool) (y : Fin d → ℝ) :
    cubeFunctional p q y = (cond q.2 (1 : ℝ) (-1) * y q.1 - cond q.2 (1 : ℝ) (-1) * p q.1) /
      (1 - cond q.2 (1 : ℝ) (-1) * p q.1) := by
  simp [cubeFunctional, div_eq_inv_mul]

/-- Seen from an interior point, the cube is a body and its sphere the boundary. -/
theorem isBody_cube {p : Fin d → ℝ} (hp : ∀ i, |p i| < 1) :
    IsBody p (cubeFunctionals p) ∧ body (cubeFunctionals p) = plBall d ∧
      bodyBoundary (cubeFunctionals p) = {y | y ∈ plBall d ∧ ∃ i, |y i| = 1} := by
  have hden : ∀ q : Fin d × Bool, 0 < 1 - cond q.2 (1 : ℝ) (-1) * p q.1 := by
    rintro ⟨i, b⟩
    cases b <;> simp <;> linarith [abs_lt.1 (hp i)]
  have hle : ∀ q y, cubeFunctional p q y ≤ 1 ↔ cond q.2 (1 : ℝ) (-1) * y q.1 ≤ 1 := fun q y ↦ by
    rw [cubeFunctional_apply, div_le_one (hden q)]
    exact sub_le_sub_iff_right _
  have heq : ∀ q y, cubeFunctional p q y = 1 ↔ cond q.2 (1 : ℝ) (-1) * y q.1 = 1 := fun q y ↦ by
    rw [cubeFunctional_apply, div_eq_one_iff_eq (hden q).ne']
    exact sub_left_inj
  have hbody : body (cubeFunctionals p) = plBall d := by
    ext y
    simp only [body, cubeFunctionals, forall_mem_range, mem_ofPred_eq, plBall, hle,
      Prod.forall, Bool.forall_bool, cond_false, cond_true, abs_le]
    exact forall_congr' fun i ↦ by constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  refine ⟨⟨finite_range _, ?_, hbody ▸ isCompact_plBall d⟩, hbody, ?_⟩
  · rintro _ ⟨q, rfl⟩
    simp [cubeFunctional_apply]
  · ext y
    rw [bodyBoundary, hbody]
    simp only [cubeFunctionals, exists_range_iff, heq, mem_ofPred_eq,
      Prod.exists, Bool.exists_bool, cond_false, cond_true, abs_eq zero_le_one]
    refine and_congr_right fun _ ↦ exists_congr fun i ↦ ?_
    constructor <;> rintro (h | h)
    exacts [.inr (by linarith), .inl (by linarith), .inr (by linarith), .inl (by linarith)]

end Cube

end Canon.Ends
