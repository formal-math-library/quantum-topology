/-
Complete ends of hyperbolic structures of finite volume are cusps.
-/
import Canon.Lemmas.DehnSurgeryCompleteness.CommutingIsometries
import Canon.Lemmas.DehnSurgeryCompleteness.VerticalGroup

/-!
# Complete ends of finite volume are cusps

Let a hyperbolic structure `P` of finite volume on a hyperbolic 3-manifold be complete near a cusp
of this manifold, as a metric space. The group of the cusp is abelian, so its holonomy keeps a
geodesic, up to finite index, or the heights over a point at infinity. In the first case the
developed points near the cusp have bounded distance from the geodesic, since the volume is finite;
but far inside the cusp there is room for paths of any length that lead away from it. In the second
case the heights of the developed points are bounded below, and as there is room for vertical paths
of any length, they tend to infinity along the cusp. So the developing map has a section over a
horoball, and the end is a cusp of `P`.

## Main result

* `ComparisonTheorems.CompleteEnd.isCuspEnd_of_developedVolume_ne_top`
-/

open Set Topology Filter
open Hyperbolic Hyperbolic.UpperHalfSpace
open scoped MatrixGroups Pointwise

namespace ComparisonTheorems.CompleteEnd

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {P : DevelopingPair S.homeomorph} {m l : S.Γ} {g k : SL(2, ℂ)} {z₁ z₂ : ℂ}

/-- If the developed points near a cusp have bounded distance from a geodesic, then the structure is
not complete near this cusp. -/
theorem not_isCompleteNear_of_forall_normSq_le (hz : LinearIndependent ℝ ![z₁, z₂])
    (hm : ∀ p, (m : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) = g • shift z₁ p)
    (hl : ∀ p, (l : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) = g • shift z₂ p)
    {M : ℝ} (hM : 0 ≤ M) (hle : ∀ p, 1 < (g⁻¹ • p).t → ∀ x, P.dev p = point k x →
      Complex.normSq x.1 ≤ M * Real.exp x.2 ^ 2) : ¬ P.IsCompleteNear m l := fun h => by
  obtain ⟨T, hT, hroom⟩ := exists_forall_exists_isLift h hz hm hl one_pos
    (.mk (M + 1) (by positivity))
  obtain ⟨p, hp⟩ : ∃ p : Hyperbolic.UpperHalfSpace, T < (g⁻¹ • p).t :=
    ⟨g • mk 0 (T + 1) (by linarith), by rw [inv_smul_smul]; exact lt_add_one T⟩
  obtain ⟨⟨z, u⟩, hx⟩ : ∃ x, point k x = P.dev p := (pointHomeomorph k).surjective _
  obtain ⟨v, hv, hzv⟩ : ∃ v : ℂ, ‖v‖ = 1 ∧ ∀ r : ℝ, r ≤ ‖z + r * v‖ := by
    rcases le_total 0 z.re with h | h
    · refine ⟨1, norm_one, fun r => le_trans ?_ (Complex.re_le_norm _)⟩
      simpa using h
    · refine ⟨-1, by simp, fun r => le_trans ?_ ((Complex.re_le_norm _).trans_eq (norm_neg _))⟩
      simpa using h
  have hpos := Real.exp_pos u
  obtain ⟨a, ha, haT⟩ := hroom p hp
    (fun s => point k (z + (s * ((M + 1) * Real.exp u) : ℝ) * v, u))
    ((continuous_point k).comp (by fun_prop)) (LipschitzOnWith.of_dist_le_mul fun s _ s' _ => by
      refine (dist_point_le k _ _ u).trans_eq ?_
      rw [add_sub_add_left_eq_sub, ← sub_mul, ← Complex.ofReal_sub, norm_mul, hv, mul_one,
        Complex.norm_real, ← sub_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < (M + 1) * Real.exp u), abs_sub_comm, Real.dist_eq,
        Real.exp_neg, NNReal.coe_mk]
      field_simp) (by simpa using hx.symm)
  have h1 := hle (a 1) (haT 1 (right_mem_Icc.2 zero_le_one)) _
    (ha.2.2 1 (right_mem_Icc.2 zero_le_one))
  have h2 := pow_le_pow_left₀ (by positivity) (hzv ((M + 1) * Real.exp u)) 2
  rw [one_mul, Complex.normSq_eq_norm_sq] at h1
  have h3 := h2.trans h1
  rw [mul_pow, mul_le_mul_iff_left₀ (by positivity)] at h3
  nlinarith

/-- Let a hyperbolic structure be complete near a cusp, and let the heights of the developed points
over some point at infinity be bounded below near the cusp. Then they tend to infinity along the
cusp. -/
theorem exists_forall_lt_of_forall_le (h : P.IsCompleteNear m l)
    (hz : LinearIndependent ℝ ![z₁, z₂])
    (hm : ∀ p, (m : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) = g • shift z₁ p)
    (hl : ∀ p, (l : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) = g • shift z₂ p) {M : ℝ}
    (hle : ∀ p, 1 < (g⁻¹ • p).t → ∀ x, P.dev p = point k x → M ≤ x.2) (C : ℝ) :
    ∃ T ≥ 1, ∀ p, T < (g⁻¹ • p).t → ∀ x, P.dev p = point k x → C < x.2 := by
  obtain ⟨T, hT, hroom⟩ := exists_forall_exists_isLift h hz hm hl one_pos
    (.mk (max 0 (C - M + 1)) (le_max_left _ _))
  refine ⟨T, hT, fun p hp x hx => ?_⟩
  obtain ⟨a, ha, haT⟩ := hroom p hp (fun s => point k (x.1, x.2 - s * max 0 (C - M + 1)))
    ((continuous_point k).comp (by fun_prop)) (LipschitzOnWith.of_dist_le_mul fun s _ s' _ => by
      refine (dist_point_point_le k le_rfl).trans_eq ?_
      rw [sub_self, norm_zero, mul_zero, zero_add, sub_sub_sub_cancel_left, ← sub_mul, abs_mul,
        abs_of_nonneg (le_max_left 0 (C - M + 1)), abs_sub_comm, Real.dist_eq, mul_comm]
      rfl) (by simpa using hx)
  have h1 := hle (a 1) (haT 1 (right_mem_Icc.2 zero_le_one)) _
    (ha.2.2 1 (right_mem_Icc.2 zero_le_one))
  rw [one_mul] at h1
  linarith [le_max_right 0 (C - M + 1)]

/-- **A complete end that develops to a cusp is a cusp.** Let a hyperbolic structure be complete
near a cusp, let the holonomies of its group keep the heights over some point at infinity, and let
the heights of the developed points tend to infinity along the cusp. Then the end is a cusp of this
structure. -/
theorem isCuspEnd_of_forall_exists_lt (h : P.IsCompleteNear m l)
    (hz : LinearIndependent ℝ ![z₁, z₂])
    (hm : ∀ p, (m : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) = g • shift z₁ p)
    (hl : ∀ p, (l : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) = g • shift z₂ p)
    (hkm : ∀ q, (k⁻¹ • P.hol m q).t = (k⁻¹ • q).t) (hkl : ∀ q, (k⁻¹ • P.hol l q).t = (k⁻¹ • q).t)
    (hlt : ∀ C : ℝ, ∃ T ≥ 1, ∀ p, T < (g⁻¹ • p).t → ∀ x, P.dev p = point k x → C < x.2) :
    P.IsCuspEnd m l := by
  let φ := pointHomeomorph k
  have hφ : ∀ x, φ x = point k x := fun x => rfl
  have hφt : ∀ q, Real.exp (φ.symm q).2 = (k⁻¹ • q).t := fun q => Real.exp_log (t_pos _)
  have ht : Continuous fun q : Hyperbolic.UpperHalfSpace => (k⁻¹ • q).t :=
    (continuous_snd.comp continuous_coords).comp (moebius k⁻¹).continuous
  -- the points of height one develop below some height
  obtain ⟨M, hM⟩ := exists_forall_le_of_invariant (ht.comp P.continuous_dev) hz hm hl
    (fun p => (congrArg (fun q => (k⁻¹ • q).t) (P.dev_apply m p)).trans (hkm _))
    (fun p => (congrArg (fun q => (k⁻¹ • q).t) (P.dev_apply l p)).trans (hkl _)) one_pos 1
  obtain ⟨T, hT, hTM⟩ := hlt M
  obtain ⟨p₀, hp₀⟩ : ∃ p : Hyperbolic.UpperHalfSpace, T < (g⁻¹ • p).t :=
    ⟨g • mk 0 (T + 1) (by linarith), by rw [inv_smul_smul]; exact lt_add_one T⟩
  have hdeep : ∀ p, T < (g⁻¹ • p).t → φ.symm (P.dev p) ∈ univ ×ˢ Ioi M := fun p hp =>
    ⟨mem_univ _, hTM p hp _ (φ.apply_symm_apply _).symm⟩
  obtain ⟨ψ, hψ, hψ₀, hψC⟩ := exists_section h hz hm hl one_pos
    (convex_univ.prod (convex_Ioi M)) (fun p hp x hx hpx => by
      have h1 := hM p ⟨hp.ge, hp.le⟩
      rw [Function.comp_apply, hpx, point, inv_smul_smul, mk_t] at h1
      exact (h1.trans_lt hx.2).not_ge ((lt_add_one _).le.trans (Real.add_one_le_exp _)))
    (hdeep p₀ hp₀) (hT.trans_lt hp₀) (φ.apply_symm_apply _).symm
  -- the section inverts the developing map far inside the cusp
  have hinv : ∀ p, T < (g⁻¹ • p).t → ψ (φ.symm (P.dev p)) = p := fun p hp => by
    have hpre := isPreconnected_image_smul_setOf_lt_t g (zero_le_one.trans hT)
    rw [image_smul, ← preimage_smul_inv] at hpre
    exact eqOn_of_dev_eqOn (P := P) hpre (f₁ := fun p => ψ (φ.symm (P.dev p))) (f₂ := fun p => p)
      (hψ.comp (φ.symm.continuous.comp P.continuous_dev).continuousOn hdeep) continuousOn_id
      (fun p hp => (hψC _ (hdeep p hp)).1.trans (φ.apply_symm_apply _)) hp₀ hψ₀ hp
  -- the covering transformations act on the section as their holonomies do
  have hsub : ∀ γ : S.Γ, (∀ p : Hyperbolic.UpperHalfSpace, (g⁻¹ • γ • p).t = (g⁻¹ • p).t) →
      (∀ q, (k⁻¹ • P.hol γ q).t = (k⁻¹ • q).t) → ∀ p ∈ ψ '' (univ ×ˢ Ioi M),
        γ • p ∈ ψ '' (univ ×ˢ Ioi M) := by
    rintro γ hγ hγk _ ⟨x, hx, rfl⟩
    have hC : ∀ x ∈ (univ : Set ℂ) ×ˢ Ioi M, φ.symm (P.hol γ (φ x)) ∈ univ ×ˢ Ioi M := fun x hx =>
      ⟨mem_univ _, by
        rw [mem_Ioi, ← Real.exp_lt_exp, hφt, hγk, ← hφt, φ.symm_apply_apply]
        exact Real.exp_lt_exp.2 hx.2⟩
    refine ⟨_, hC x hx, Eq.symm ?_⟩
    refine eqOn_of_dev_eqOn (P := P) (convex_univ.prod (convex_Ioi M)).isPreconnected
      (f₁ := fun x => γ • ψ x) (f₂ := fun x => ψ (φ.symm (P.hol γ (φ x))))
      (γ.1.continuous.comp_continuousOn hψ)
      (hψ.comp (φ.symm.continuous.comp ((P.hol γ).continuous.comp φ.continuous)).continuousOn hC)
      (fun x hx => ?_) (hdeep p₀ hp₀) ?_ hx
    · rw [P.dev_apply, (hψC x hx).1, (hψC _ (hC x hx)).1]
      exact (φ.apply_symm_apply _).symm
    · show γ • ψ _ = ψ _
      rw [hψ₀, φ.apply_symm_apply, ← P.dev_apply, hinv _ ((hγ p₀).symm ▸ hp₀)]
  have himage : ∀ {γ : S.Γ} {z : ℂ}, (∀ p, (γ : Hyperbolic.UpperHalfSpace ≃ᵢ _) (g • p) =
      g • shift z p) → (∀ q, (k⁻¹ • P.hol γ q).t = (k⁻¹ • q).t) →
        (γ : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace) '' (ψ '' (univ ×ˢ Ioi M)) =
          ψ '' (univ ×ˢ Ioi M) := fun {γ z} hγ hγk => by
    have hγt : ∀ p : Hyperbolic.UpperHalfSpace, (g⁻¹ • γ • p).t = (g⁻¹ • p).t := fun p => by
      have e : γ • g • g⁻¹ • p = g • shift z (g⁻¹ • p) := hγ _
      rw [smul_inv_smul] at e
      rw [e, inv_smul_smul]
      rfl
    refine Subset.antisymm (image_subset_iff.2 (hsub γ hγt hγk)) fun p hp =>
      ⟨γ⁻¹ • p, hsub γ⁻¹ (fun p => ?_) (fun q => ?_) p hp, smul_inv_smul γ p⟩
    · rw [← hγt, smul_inv_smul]
    · rw [← hγk, map_inv, IsometryEquiv.apply_inv_self]
  refine ⟨g, g * dilationMatrix T (one_pos.trans_le hT), k * dilationMatrix _ (Real.exp_pos M),
    ψ '' (univ ×ˢ Ioi M), ?_, ?_, himage hm hkm, himage hl hkl, ?_, ?_⟩
  · rw [horoball_mul_dilationMatrix]
    rintro _ ⟨p, hp, rfl⟩
    have hp' : T < (g⁻¹ • g • p).t := by rwa [inv_smul_smul]
    exact ⟨_, hdeep _ hp', hinv _ hp'⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact mem_smul_set_iff_inv_smul_mem.2 (hψC x hx).2
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [(hψC x hx).1, (hψC y hy).1] at hxy
    rw [φ.injective hxy]
  · rw [image_image, horoball_mul_dilationMatrix]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨mk x.1 _ (Real.exp_pos x.2), Real.exp_lt_exp.2 hx.2, (hψC x hx).1.symm⟩
    · rintro _ ⟨p, hp, rfl⟩
      have hp' : φ.symm (k • p) ∈ (univ : Set ℂ) ×ˢ Ioi M := ⟨mem_univ _, by
        rw [mem_Ioi, ← Real.exp_lt_exp, hφt, inv_smul_smul]
        exact hp⟩
      exact ⟨_, hp', (hψC _ hp').1.trans (φ.apply_symm_apply _)⟩

/-- **A complete end of a hyperbolic structure of finite volume is a cusp.** Let `m` and `l`
generate the group of a cusp of the complete hyperbolic structure `S` on `X`. If a hyperbolic
structure on `X` is complete near this end, as a metric space, and has finite volume, then the end
is a cusp of this structure. -/
theorem isCuspEnd_of_developedVolume_ne_top (hS : S.IsCuspGenerators m l)
    (h : P.IsCompleteNear m l) (hvol : Published2.DevelopedVolume.developedVolume P ≠ ⊤) :
    P.IsCuspEnd m l := by
  obtain ⟨g, z₁, z₂, hz, hm, hl, hg⟩ := hS
  have hml : Commute m l := Subtype.ext (commute_of_shift hm hl).eq
  obtain ⟨k, hk | hk⟩ := exists_forall_t_eq_or_axial (hml.map P.hol)
  · have hkm := hk _ (Or.inl rfl)
    have hkl := hk _ (Or.inr rfl)
    obtain ⟨M, hM, hle⟩ := exists_forall_le_mul_sq h hz hm hl hg hvol continuous_const
      (mul_mem (mem_verticalGroup_one hkm) (mem_verticalGroup_one hkm))
      (mul_mem (mem_verticalGroup_one hkl) (mem_verticalGroup_one hkl))
    refine isCuspEnd_of_forall_exists_lt h hz hm hl hkm hkl
      (exists_forall_lt_of_forall_le h hz hm hl (M := -M) fun p hp x hx => ?_)
    by_contra! hlt
    have h1 := hle p hp x hx
    have h2 : Real.exp x.2 * Real.exp M < 1 := by
      rw [← Real.exp_add, Real.exp_lt_one_iff]
      linarith
    have h3 := Real.add_one_le_exp M
    have h4 := Real.exp_pos x.2
    nlinarith
  · obtain ⟨u, hu⟩ := hk _ (Or.inl rfl)
    obtain ⟨v, hv⟩ := hk _ (Or.inr rfl)
    obtain ⟨M, hM, hle⟩ := exists_forall_le_mul_sq h hz hm hl hg hvol Complex.continuous_normSq
      (mul_self_mem_verticalGroup hu) (mul_self_mem_verticalGroup hv)
    exact absurd h (not_isCompleteNear_of_forall_normSq_le hz hm hl hM hle)

end ComparisonTheorems.CompleteEnd
