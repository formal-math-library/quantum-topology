import Canon.Lemmas.Checks.Proofs.PointedMorita.FlagHalfSpheres
import Canon.Topology.Stratified.Filtered
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The cones over the links of a flag

The open cone over the unit sphere of `ℝᵏ` is `ℝᵏ` with the strata of a flag.

## Main results

* `Topology.exists_homeomorph_cone_link`: the homeomorphism, by polar coordinates.
-/

universe u

noncomputable section

namespace Topology

/-- The depth of a vector does not change when it is scaled. -/
theorem flagDepth_smul {k n : ℕ} {c : ℝ} (hc : c ≠ 0) (x : Fin n → ℝ) :
    flagDepth k (c • x) = flagDepth k x :=
  le_antisymm
    (le_flagDepth (flagDepth_le _ _) fun _ hd =>
      (mul_eq_zero.1 (apply_eq_zero_of_lt_flagDepth hd)).resolve_left hc)
    (le_flagDepth (flagDepth_le _ _) fun _ hd =>
      mul_eq_zero_of_right c (apply_eq_zero_of_lt_flagDepth hd))

/-- **Polar coordinates**: the open cone over the unit sphere of `ℝᵏ` is `ℝᵏ`, with the cone point
at the origin and the strata of a flag. -/
theorem exists_homeomorph_cone_link (k : ℕ) : ∃ e : (Fin k → ℝ) ≃ₜ OpenCone (FlagLink.{u} k),
    e 0 = OpenCone.apex ∧ ∀ (p : ℕ) (v : Fin k → ℝ),
      coneLevel p (linkStrata k) (e v) = p + k - flagDepth k v := by
  have hs (y : FlagLink.{u} k) : ‖y.down.1‖ = 1 := mem_sphere_zero_iff_norm.1 y.down.2
  let g : OpenCone (FlagLink.{u} k) → (Fin k → ℝ) :=
    Quotient.lift (Sum.elim (fun _ => 0) fun z => (z.1 : ℝ) • z.2.down.1) fun a b h => by
      rcases h with rfl | ⟨ha, hb⟩
      · rfl
      · rcases a with _ | ⟨t, x⟩ <;> rcases b with _ | ⟨t', x'⟩ <;> simp_all
  have hn (c) : ‖g c‖ = OpenCone.radius c := by
    rcases OpenCone.eq_apex_or_eq_mk c with rfl | ⟨t, y, -, rfl⟩
    · exact norm_zero
    · change ‖(t : ℝ) • y.down.1‖ = t
      rw [norm_smul, hs, mul_one, NNReal.norm_eq]
  have hc : Continuous g := OpenCone.continuous_iff.2 <| .smul
    (NNReal.continuous_coe.comp continuous_fst)
    (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd))
  have hi : Function.Injective g := fun a b h => by
    have hr : OpenCone.radius a = OpenCone.radius b := NNReal.eq (by rw [← hn, ← hn, h])
    rcases OpenCone.eq_apex_or_eq_mk a with rfl | ⟨t, x, ht, rfl⟩
    · exact (OpenCone.radius_eq_zero_iff.1 hr.symm).symm
    · rcases OpenCone.eq_apex_or_eq_mk b with rfl | ⟨s, y, -, rfl⟩
      · exact absurd hr ht.ne'
      · obtain rfl : t = s := hr
        have h' : x.down.1 = y.down.1 := smul_right_injective _ (NNReal.coe_ne_zero.2 ht.ne') h
        exact congrArg _ (ULift.ext _ _ (Subtype.ext h'))
  have hg (v : Fin k → ℝ) (hv : v ≠ 0) : ∃ y : FlagLink.{u} k,
      y.down.1 = ‖v‖⁻¹ • v ∧ g (.mk ‖v‖₊ y) = v := by
    have h := norm_ne_zero_iff.2 hv
    refine ⟨⟨⟨‖v‖⁻¹ • v, mem_sphere_zero_iff_norm.2 ?_⟩⟩, rfl, smul_inv_smul₀ h v⟩
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h]
  have hb : Function.Bijective g := ⟨hi, fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    exacts [⟨.apex, rfl⟩, (hg v hv).elim fun y hy => ⟨_, hy.2⟩]⟩
  have hp : IsProperMap g := isProperMap_iff_isCompact_preimage.2 ⟨hc, fun K hK => by
    obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
    refine (OpenCone.isCompact_radius_le R.toNNReal).of_isClosed_subset
      (hK.isClosed.preimage hc) fun c hcK => ?_
    exact NNReal.coe_le_coe.1 ((hn c).symm.trans_le ((hR _ hcK).trans (Real.le_coe_toNNReal R)))⟩
  let e := ((Equiv.ofBijective g hb).toHomeomorphOfContinuousClosed hc hp.isClosedMap).symm
  have he (c) (v) (h : g c = v) : e v = c := e.symm_apply_eq.1 h |>.symm
  refine ⟨e, he _ _ rfl, fun p v => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv
  · rw [he .apex 0 rfl, le_antisymm (flagDepth_le k 0) (le_flagDepth le_rfl fun _ _ => rfl),
      Nat.add_sub_cancel]
    rfl
  · obtain ⟨y, hy, hyv⟩ := hg v hv
    obtain ⟨j, hj, -⟩ := exists_eq_flagDepth hv
    rw [he _ _ hyv]
    refine (if_neg (nnnorm_ne_zero_iff.2 hv)).trans ?_
    rw [linkStrata, hy, flagDepth_smul (inv_ne_zero (norm_ne_zero_iff.2 hv)), ← hj]
    omega

end Topology
