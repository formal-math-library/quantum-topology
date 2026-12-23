import Canon.CobordismProgram.CobordismCategory.Proofs.CutsResolution.RegularValue
import Canon.CobordismProgram.CobordismCategory.Proofs.Emptying.Flat

/-!
# Regular points are dense

For a member of a family and a subspace `Z` of the Euclidean space the points of `Z` which are
regular for the member are dense in `Z`.  The proof is by induction on the subspace: the fibre
over a regular point of a hyperplane of `Z`, moved in all directions of the hyperplane, is a
submanifold, and a regular value of the remaining coordinate on it completes the point.

## Main results

* `CobordismProgram.Emptying.exists_isRegular_dist_lt`: regular points are dense.
-/

open Set Filter Canon.Bordism
open CobordismProgram.Submanifolds
open scoped Topology InnerProductSpace ContDiff

noncomputable section

namespace CobordismProgram.Emptying

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {D : FieldKind E} {d : ℕ} {P : Type*} [TopologicalSpace P] {v : P → Member D}

/-- The projection to a subspace splits into the projections to a line in it and to the part of
the subspace orthogonal to the line. -/
theorem starProjection_inf_orthogonal_add {Z : Submodule ℝ E} {u : E} (hu : u ∈ Z) (x : E) :
    (Z ⊓ (ℝ ∙ u)ᗮ).starProjection x + (ℝ ∙ u).starProjection x = Z.starProjection x := by
  set p := (ℝ ∙ u).starProjection x with hp
  have hpu : p ∈ ℝ ∙ u := (ℝ ∙ u).starProjection_apply_mem x
  have hpZ : p ∈ Z := (Submodule.span_singleton_le_iff_mem u Z).2 hu hpu
  refine eq_sub_iff_add_eq.1 (Submodule.eq_starProjection_of_mem_orthogonal ?_ ?_)
  · refine ⟨Z.sub_mem (Z.starProjection_apply_mem x) hpZ, ?_⟩
    rw [show Z.starProjection x - p = (x - p) - (x - Z.starProjection x) by abel]
    refine Submodule.sub_mem _ ((ℝ ∙ u).sub_starProjection_mem_orthogonal x) ?_
    exact Submodule.orthogonal_le ((Submodule.span_singleton_le_iff_mem u Z).2 hu)
      (Z.sub_starProjection_mem_orthogonal x)
  · rw [show x - (Z.starProjection x - p) = (x - Z.starProjection x) + p by abel]
    exact Submodule.add_mem _ (Submodule.orthogonal_le inf_le_left
      (Z.sub_starProjection_mem_orthogonal x)) (Submodule.orthogonal_le inf_le_right
        (Submodule.le_orthogonal_orthogonal _ hpu))

/-- The points of a subspace which are regular for a member of a family are dense in it. -/
theorem exists_isRegular_dist_lt (hv : IsFamily D d univ v) (s : P) (Z : Submodule ℝ E) {z : E}
    (hz : z ∈ Z) {ε : ℝ} (hε : 0 < ε) :
    ∃ z' ∈ Z, dist z' z < ε ∧ IsRegular Z z' (v s) := by
  induction h : Module.finrank ℝ Z using Nat.strong_induction_on generalizing Z z ε with
  | _ n ih =>
    subst h
    rcases eq_or_ne Z ⊥ with rfl | hZ
    · exact ⟨z, hz, by rwa [dist_self], fun e _ _ ↦ bot_le⟩
    obtain ⟨u₀, hu₀, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hZ
    set u := ‖u₀‖⁻¹ • u₀ with hu_def
    have hu : u ∈ Z := Z.smul_mem _ hu₀
    have hu₁ : ‖u‖ = 1 := norm_smul_inv_norm hne
    have huu : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu₁, one_pow]
    set Z₀ := Z ⊓ (ℝ ∙ u)ᗮ with hZ₀
    have hlt : Z₀ < Z := lt_of_le_of_ne inf_le_left fun h ↦ by
      have := (h.ge hu).2
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, huu] at this
      exact one_ne_zero this
    have hsplit : ∀ x, Z₀.starProjection x + ⟪u, x⟫_ℝ • u = Z.starProjection x := fun x ↦ by
      rw [← Submodule.starProjection_unit_singleton ℝ hu₁]
      exact starProjection_inf_orthogonal_add hu x
    have hu₀Z : ∀ y ∈ Z₀, ⟪u, y⟫_ℝ = 0 := fun y hy ↦
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 hy.2
    obtain ⟨z₀, hz₀, hdist, hreg⟩ :=
      ih _ (Submodule.finrank_lt_finrank_of_lt hlt) Z₀ (Z₀.starProjection_apply_mem z)
        (half_pos hε) rfl
    let g : E × PUnit.{1} → E := fun q ↦ q.1 - Z₀.starProjection q.1 + z₀
    have hg : IsSmoothAlongFibres g univ :=
      IsSmoothAlongFibres.of_contDiff (g := fun e ↦ e - Z₀.starProjection e + z₀)
        ((contDiff_id.sub Z₀.starProjection.contDiff).add contDiff_const)
    have hd : ∀ q, fibreDeriv g q = 1 - Z₀.starProjection := fun q ↦
      (((hasFDerivAt_id q.1).sub Z₀.starProjection.hasFDerivAt).add_const z₀).fderiv
    have hPg : ∀ q, Z₀.starProjection (g q) = z₀ := fun q ↦ by
      simp only [g, map_add, map_sub, Submodule.starProjection_eq_self_iff.2 hz₀,
        Submodule.starProjection_eq_self_iff.2 (Z₀.starProjection_apply_mem q.1),
          sub_self, zero_add]
    obtain ⟨hS, hT⟩ := hv.isSubmanifold.preimage_transverse (Ψ := g) (g := fun _ ↦ s)
      (d' := d) continuous_const isOpen_univ hg rfl fun q _ hq ↦ by
        refine eq_top_iff.2 fun x _ ↦ ?_
        obtain ⟨w, hw, hwx⟩ := hreg _ hq (hPg q) (Z₀.starProjection_apply_mem x)
        refine Submodule.mem_sup.2 ⟨_, ⟨x - w, ?_⟩, w, hw, sub_add_cancel x w⟩
        rw [hd]
        change x - w - Z₀.starProjection (x - w) = x - w
        rw [map_sub, show Z₀.starProjection w = Z₀.starProjection x from hwx, sub_self, sub_zero]
    simp only [univ_inter] at hS hT
    obtain ⟨a, ha, hreg'⟩ := exists_isRegularHeight_mem (τ := innerSL ℝ u) hS PUnit.unit
      (lo := ⟪u, z⟫_ℝ - ε / 2) (hi := ⟪u, z⟫_ℝ + ε / 2) (by linarith)
    refine ⟨z₀ + a • u, Z.add_mem hz₀.1 (Z.smul_mem a hu), ?_, fun e he hez ↦ ?_⟩
    · have hzz : z₀ + a • u - z = (z₀ - Z₀.starProjection z) + (a - ⟪u, z⟫_ℝ) • u := by
        conv_lhs => rw [← Submodule.starProjection_eq_self_iff.2 hz, ← hsplit z]
        rw [sub_smul]
        abel
      rw [dist_eq_norm] at hdist ⊢
      rw [hzz]
      refine (norm_add_le _ _).trans_lt ?_
      rw [norm_smul, hu₁, mul_one, Real.norm_eq_abs]
      have : |a - ⟪u, z⟫_ℝ| < ε / 2 := abs_sub_lt_iff.2 ⟨by linarith [ha.2], by linarith [ha.1]⟩
      linarith
    have hea : ⟪u, e⟫_ℝ = a := by
      have h₁ : ⟪u, Z.starProjection e⟫_ℝ = ⟪u, e⟫_ℝ := by
        rw [← Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.2 hu]
      rw [← h₁, hez, inner_add_right, real_inner_smul_right, huu, hu₀Z _ hz₀, zero_add, mul_one]
    have he₀ : Z₀.starProjection e = z₀ := by
      have h := hsplit e
      rw [hez, hea] at h
      exact add_right_cancel h
    have hge : g (e, PUnit.unit) = e := by simp [g, he₀]
    have hmem : (e, PUnit.unit) ∈ (fun q : E × PUnit.{1} ↦ (g q, s)) ⁻¹' familyGraph v := by
      show g (e, PUnit.unit) ∈ carrier (v s)
      rwa [hge]
    obtain ⟨w, hw, hwu⟩ := hreg' e hmem hea
    rw [hT (e, PUnit.unit) hmem, hd, hge, Submodule.mem_comap] at hw
    change w - Z₀.starProjection w ∈ tangentSpan (carrier (v s)) e at hw
    rw [innerSL_apply_apply] at hwu
    set w' := w - Z₀.starProjection w
    have hw'₀ : Z₀.starProjection w' = 0 := by
      simp only [w', map_sub, Submodule.starProjection_eq_self_iff.2
        (Z₀.starProjection_apply_mem w), sub_self]
    have hw'u : ⟪u, w'⟫_ℝ = ⟪u, w⟫_ℝ := by
      rw [inner_sub_right, hu₀Z _ (Z₀.starProjection_apply_mem w), sub_zero]
    set M := (tangentSpan (carrier (v s)) e).map Z.starProjection.toLinearMap
    have huM : u ∈ M := by
      refine ⟨(⟪u, w⟫_ℝ)⁻¹ • w', Submodule.smul_mem _ _ hw, ?_⟩
      show Z.starProjection ((⟪u, w⟫_ℝ)⁻¹ • w') = u
      rw [map_smul, ← hsplit w', hw'₀, zero_add, hw'u, smul_smul, inv_mul_cancel₀ hwu, one_smul]
    intro y hy
    have hy' := hsplit y
    rw [Submodule.starProjection_eq_self_iff.2 hy] at hy'
    rw [← hy']
    refine M.add_mem ?_ (M.smul_mem _ huM)
    obtain ⟨x, hx, hxy⟩ := hreg e he he₀ (Z₀.starProjection_apply_mem y)
    change Z₀.starProjection x = Z₀.starProjection y at hxy
    rw [show Z₀.starProjection y = Z.starProjection x - ⟪u, x⟫_ℝ • u by
      rw [← hsplit x, add_sub_cancel_right, hxy]]
    exact M.sub_mem ⟨x, hx, rfl⟩ (M.smul_mem _ huM)

end CobordismProgram.Emptying
