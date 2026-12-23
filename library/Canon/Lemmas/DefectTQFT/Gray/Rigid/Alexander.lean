import Canon.Lemmas.DefectTQFT.Gray.PiecewiseAffine
import Mathlib.Analysis.Convex.Basic

/-!
# The Alexander trick

A piecewise affine homeomorphism which is the identity outside a compact convex set `K` is shrunk
to a point of `K`: at time `t` it is the homeomorphism scaled by `t` about that point. As affine
maps scale to maps affine in the point and in the time, this is a piecewise affine family from the
identity, and each of its stages is the identity outside `K`.

## Main definitions and results

* `DefectTQFT.alexanderMap g c`: the family.
* `DefectTQFT.exists_alexanderTrack`: it is a piecewise affine homeomorphism keeping the time.
-/

open Set Filter Topology

noncomputable section

namespace DefectTQFT

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The map `g` scaled about `c` by the time, which is read in `[0, 1]`. -/
def alexanderMap (g : E → E) (c : E) (z : E × ℝ) : E :=
  let t := max 0 (min 1 z.2)
  z.1 + t • (g (c + t⁻¹ • (z.1 - c)) - (c + t⁻¹ • (z.1 - c)))

variable {g g' : E → E} {c : E} {K : Set E}

/-- Until time zero nothing moves. -/
theorem alexanderMap_of_nonpos (g : E → E) (c x : E) {s : ℝ} (hs : s ≤ 0) :
    alexanderMap g c (x, s) = x := by
  simp [alexanderMap, hs]

/-- From time one on the map itself is reached. -/
theorem alexanderMap_of_one_le (g : E → E) (c x : E) {s : ℝ} (hs : 1 ≤ s) :
    alexanderMap g c (x, s) = g x := by
  simp [alexanderMap, hs]

/-- Inverse maps give inverse families. -/
theorem alexanderMap_alexanderMap (h : ∀ x, g' (g x) = x) (z : E × ℝ) :
    alexanderMap g' c (alexanderMap g c z, z.2) = z.1 := by
  simp only [alexanderMap]
  set t := max 0 (min 1 z.2)
  rcases eq_or_ne t 0 with ht | ht
  · simp [ht]
  set u := c + t⁻¹ • (z.1 - c) with hu
  have e : c + t⁻¹ • (z.1 + t • (g u - u) - c) = g u := by
    rw [show z.1 + t • (g u - u) - c = (z.1 - c) + t • (g u - u) by abel, smul_add,
      inv_smul_smul₀ ht, ← add_assoc, ← hu]
    abel
  rw [e, h, smul_sub, smul_sub]
  abel

/-- Every stage fixes what lies outside a convex set around the centre. -/
theorem alexanderMap_eq_self (hK : Convex ℝ K) (hc : c ∈ K) (hg : ∀ x ∉ K, g x = x) {x : E}
    (hx : x ∉ K) (s : ℝ) : alexanderMap g c (x, s) = x := by
  simp only [alexanderMap]
  set t := max 0 (min 1 s)
  rcases eq_or_ne t 0 with ht | ht
  · simp [ht]
  have ht₀ : 0 ≤ t := le_max_left _ _
  have ht₁ : t ≤ 1 := max_le zero_le_one (min_le_left _ _)
  rw [hg _ fun hu => hx ?_]
  · simp
  have := hK.add_smul_sub_mem hc hu ⟨ht₀, ht₁⟩
  rwa [add_sub_cancel_left, smul_inv_smul₀ ht, add_sub_cancel] at this

/-- The family of a piecewise affine map that is the identity outside a compact set is piecewise
affine. -/
theorem isPiecewiseAffine_alexanderMap (hg : IsPiecewiseAffine g) (hK : IsCompact K)
    (hfix : ∀ x ∉ K, g x = x) (c : E) : IsPiecewiseAffine (alexanderMap g c) := by
  classical
  -- the time outside `[0, 1]` is composed in
  let H : E × ℝ → E := fun z =>
    z.1 + max 0 z.2 • (g (c + (max 0 z.2)⁻¹ • (z.1 - c)) - (c + (max 0 z.2)⁻¹ • (z.1 - c)))
  obtain ⟨A, hA⟩ := hg.exists_finset
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hg.continuous.sub continuous_id).continuousOn
  have bound : ∀ u, ‖g u - u‖ ≤ max M 0 := fun u => by
    by_cases hu : u ∈ K
    · exact (hM u hu).trans (le_max_left _ _)
    · simp [hfix u hu]
  have hm : Continuous fun z : E × ℝ => max 0 z.2 := continuous_const.max continuous_snd
  have hcont : Continuous H := by
    refine continuous_fst.add (continuous_iff_continuousAt.2 fun z => ?_)
    rcases le_or_gt z.2 0 with hz | hz
    · have h0 : max 0 z.2 = 0 := max_eq_left hz
      rw [ContinuousAt, h0, zero_smul]
      refine squeeze_zero_norm (a := fun w => max 0 w.2 * max M 0) (fun w => ?_) ?_
      · rw [norm_smul, Real.norm_of_nonneg (le_max_left _ _)]
        exact mul_le_mul_of_nonneg_left (bound _) (le_max_left _ _)
      · have := hm.tendsto z
        rw [h0] at this
        simpa using this.mul_const (max M 0)
    · have hne : max 0 z.2 ≠ 0 := (lt_of_lt_of_le hz (le_max_right _ _)).ne'
      have hu : ContinuousAt (fun w : E × ℝ => c + (max 0 w.2)⁻¹ • (w.1 - c)) z :=
        continuousAt_const.add
          ((hm.continuousAt.inv₀ hne).smul (continuous_fst.sub continuous_const).continuousAt)
      exact hm.continuousAt.smul ((hg.continuous.continuousAt.comp hu).sub hu)
  -- the pieces
  let L : (E →ᵃ[ℝ] E) → E × ℝ →ᵃ[ℝ] E := fun a =>
    (a.linear.comp (LinearMap.fst ℝ E ℝ) +
        (LinearMap.snd ℝ E ℝ).smulRight (a c - c)).toAffineMap +
      AffineMap.const ℝ _ (c - a.linear c)
  have hH : IsPiecewiseAffine H := by
    refine ⟨hcont, insert (LinearMap.fst ℝ E ℝ).toAffineMap (A.image L), fun z => ?_⟩
    rcases le_or_gt z.2 0 with hz | hz
    · exact ⟨_, Finset.mem_insert_self _ _, by simp [H, hz]⟩
    obtain ⟨a, ha, hga⟩ := hA (c + (max 0 z.2)⁻¹ • (z.1 - c))
    refine ⟨L a, Finset.mem_insert_of_mem (Finset.mem_image_of_mem L ha), ?_⟩
    simp only [max_eq_right hz.le] at hga
    simp only [H, max_eq_right hz.le, hga]
    rw [show a (c + z.2⁻¹ • (z.1 - c)) = z.2⁻¹ • a.linear (z.1 - c) + a c by
      rw [add_comm, ← map_smul]
      exact a.map_vadd c _]
    have hz' : z.2 ≠ 0 := hz.ne'
    simp only [L, AffineMap.coe_add, LinearMap.coe_toAffineMap, Pi.add_apply, LinearMap.add_apply,
      LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.smulRight_apply, LinearMap.snd_apply,
      AffineMap.coe_const, Function.const_apply, smul_sub, smul_add, smul_inv_smul₀ hz', map_sub]
    abel
  have := hH.comp (IsPiecewiseAffine.fst.prodMk
    ((IsPiecewiseAffine.const (1 : ℝ)).min IsPiecewiseAffine.snd))
  exact this

/-- A piecewise affine homeomorphism, the identity outside a compact convex set, is the final
stage of a piecewise affine homeomorphism keeping the time that starts at the identity, all stages
being the identity outside this set. -/
theorem exists_alexanderTrack (φ : E ≃ₜ E) (hφ : IsPiecewiseAffine φ)
    (hφ' : IsPiecewiseAffine φ.symm) (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    (hfix : ∀ x ∉ K, φ x = x) :
    ∃ T : (E × ℝ) ≃ₜ (E × ℝ), IsPiecewiseAffine T ∧ IsPiecewiseAffine T.symm ∧
      (∀ z, (T z).2 = z.2) ∧ (∀ x, ∀ s ≤ 0, T (x, s) = (x, s)) ∧
      (∀ x s, 1 ≤ s → T (x, s) = (φ x, s)) ∧ ∀ x ∉ K, ∀ s, T (x, s) = (x, s) := by
  obtain ⟨c, hc⟩ := hne
  have hfix' : ∀ x ∉ K, φ.symm x = x := fun x hx => by
    rw [φ.symm_apply_eq, hfix x hx]
  have h₁ := (isPiecewiseAffine_alexanderMap hφ hK hfix c).prodMk IsPiecewiseAffine.snd
  have h₂ := (isPiecewiseAffine_alexanderMap hφ' hK hfix' c).prodMk IsPiecewiseAffine.snd
  exact ⟨{ toFun := fun z => (alexanderMap φ c z, z.2)
           invFun := fun z => (alexanderMap φ.symm c z, z.2)
           left_inv := fun z => Prod.ext (alexanderMap_alexanderMap φ.symm_apply_apply z) rfl
           right_inv := fun z => Prod.ext (alexanderMap_alexanderMap φ.apply_symm_apply z) rfl
           continuous_toFun := h₁.continuous
           continuous_invFun := h₂.continuous },
    h₁, h₂, fun _ => rfl, fun x s hs => Prod.ext (alexanderMap_of_nonpos _ c x hs) rfl,
    fun x s hs => Prod.ext (alexanderMap_of_one_le _ c x hs) rfl,
    fun x hx s => Prod.ext (alexanderMap_eq_self hconv hc hfix hx s) rfl⟩

end DefectTQFT

end
