/-
Top-dimensional faces of seminorm balls and the cones of linearity.
-/
import Canon.Analysis.Convex.SeminormFace
import Canon.Lemmas.Convexity.UniqueSupport
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Top-dimensional faces and cones of linearity

For a seminorm `p` of a finite-dimensional real vector space a top-dimensional face `F` of the
unit ball has a functional `ℓ ≤ p`, and the open cone over `F` is where `ℓ` is positive and `p`
agrees with `ℓ` on a neighbourhood.  So the cone is open and convex and `p` is linear on it, and a
vector near which `p` is linear and positive lies in the open cone over such a face.

## Main results

* `Seminorm.IsTopDimensionalFace.exists_linear_on_openConeOver`
* `Seminorm.exists_mem_openConeOver_of_linear_near`
* `Seminorm.eq_zero_or_exists_mem_openConeOver`
-/

open Set Filter Topology
open scoped Pointwise

namespace Seminorm

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A functional that is at most `1` on the unit ball is at most the seminorm. -/
theorem le_of_forall_mem_closedBall_le_one {p : Seminorm ℝ V} {ℓ : V →ₗ[ℝ] ℝ}
    (h : ∀ v ∈ p.closedBall 0 1, ℓ v ≤ 1) (x : V) : ℓ x ≤ p x := by
  rcases (apply_nonneg p x).eq_or_lt with h0 | hpos
  · rw [← h0]
    by_contra! hx
    have := h ((2 / ℓ x) • x) (by rw [mem_closedBall_zero, map_smul_eq_mul, ← h0]; simp)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hx.ne'] at this
    norm_num at this
  · have := h ((p x)⁻¹ • x) (by
      rw [mem_closedBall_zero, map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le),
        inv_mul_cancel₀ hpos.ne'])
    rw [map_smul, smul_eq_mul, inv_mul_le_one₀ hpos] at this
    exact this

section Topology

variable [TopologicalSpace V] [IsModuleTopology ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
/-- A functional on a space with the module topology is continuous. -/
theorem continuous_linearMap (ℓ : V →ₗ[ℝ] ℝ) : Continuous ℓ :=
  IsModuleTopology.continuous_of_linearMap ℓ

omit [TopologicalSpace V] [IsModuleTopology ℝ V] in
/-- The affine span of a top-dimensional face is the whole hyperplane that cuts it out. -/
theorem IsTopDimensionalFace.mem_affineSpan {p : Seminorm ℝ V} {F : Set V}
    (h : p.IsTopDimensionalFace F) {ℓ : V →ₗ[ℝ] ℝ} (hF : ∀ v ∈ F, ℓ v = 1) {x : V} (hx : ℓ x = 1) :
    x ∈ affineSpan ℝ F := by
  obtain ⟨v₀, hv₀⟩ := h.1.1
  have hle : (affineSpan ℝ F).direction ≤ LinearMap.ker ℓ := by
    rw [direction_affineSpan]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simp [hF a ha, hF b hb]
  have hne : ℓ ≠ 0 := fun h0 => by simpa [h0] using hF v₀ hv₀
  have hker := ℓ.finrank_range_add_finrank_ker
  have hrange : Module.finrank ℝ (LinearMap.range ℓ) = 1 := by
    rw [LinearMap.range_eq_top.2 (LinearMap.surjective hne), finrank_top, Module.finrank_self]
  have heq : (affineSpan ℝ F).direction = LinearMap.ker ℓ :=
    Submodule.eq_of_le_of_finrank_eq hle (by have := h.2; omega)
  have hxd : x - v₀ ∈ (affineSpan ℝ F).direction := by
    rw [heq]
    simp [hx, hF v₀ hv₀]
  exact (AffineSubspace.vsub_right_mem_direction_iff_mem
    (subset_affineSpan ℝ F hv₀) x).1 hxd

omit [FiniteDimensional ℝ V] in
/-- Near a vector near which the seminorm is linear and positive, the normalised vector is in the
relative interior of the face cut out by the functional. -/
theorem mem_intrinsicInterior_face {p : Seminorm ℝ V} {ℓ : V →ₗ[ℝ] ℝ} {w : V} (hw : 0 < ℓ w)
    (hev : ∀ᶠ x in 𝓝 w, p x = ℓ x) :
    (ℓ w)⁻¹ • w ∈ intrinsicInterior ℝ (p.closedBall 0 1 ∩ {v | ℓ v = 1}) := by
  have : ContinuousSMul ℝ V := IsModuleTopology.toContinuousSMul ℝ V
  set F := p.closedBall 0 1 ∩ {v | ℓ v = 1}
  have hsub : ∀ x ∈ affineSpan ℝ F, ℓ x = 1 := by
    intro x hx
    refine affineSpan_induction (p := fun y => ℓ y = 1) hx (fun y hy => hy.2) ?_
    intro c a b d ha hb hd
    simp [ha, hb, hd]
  have hv : (ℓ w)⁻¹ • w ∈ F := by
    refine ⟨?_, by simp [hw.ne']⟩
    rw [mem_closedBall_zero, map_smul_eq_mul, hev.self_of_nhds, Real.norm_of_nonneg
      (inv_nonneg.2 hw.le), inv_mul_cancel₀ hw.ne']
  refine mem_intrinsicInterior.2 ⟨⟨_, subset_affineSpan ℝ F hv⟩, ?_, rfl⟩
  have hc : Continuous fun y : affineSpan ℝ F => ℓ w • (y : V) :=
    continuous_const.smul continuous_subtype_val
  refine mem_interior_iff_mem_nhds.2 (mem_of_superset
    (hc.continuousAt.preimage_mem_nhds (by rwa [smul_inv_smul₀ hw.ne'])) fun y hy => ?_)
  have hy1 : ℓ y = 1 := hsub y y.2
  refine ⟨?_, hy1⟩
  have hy' : p (ℓ w • (y : V)) = ℓ (ℓ w • (y : V)) := hy
  rw [map_smul_eq_mul, map_smul, smul_eq_mul, Real.norm_of_nonneg hw.le] at hy'
  rw [mem_closedBall_zero, mul_left_cancel₀ hw.ne' hy', hy1]

/-- The open cone over a top-dimensional face is where its functional is positive and agrees with
the seminorm on a neighbourhood. -/
theorem IsTopDimensionalFace.mem_intrinsicInterior_iff {p : Seminorm ℝ V} {F : Set V}
    (h : p.IsTopDimensionalFace F) {ℓ : V →ₗ[ℝ] ℝ}
    (hF : F = p.closedBall 0 1 ∩ {v | ℓ v = 1}) (hℓ : ∀ x, ℓ x ≤ p x) {w : V} :
    (∃ t : ℝ, 0 < t ∧ ∃ v ∈ intrinsicInterior ℝ F, w = t • v) ↔
      0 < ℓ w ∧ ∀ᶠ x in 𝓝 w, p x = ℓ x := by
  refine ⟨?_, fun ⟨hw, hev⟩ => ⟨ℓ w, hw, _, hF ▸ mem_intrinsicInterior_face hw hev,
    (smul_inv_smul₀ hw.ne' w).symm⟩⟩
  rintro ⟨t, ht, v, hv, rfl⟩
  have : ContinuousSMul ℝ V := IsModuleTopology.toContinuousSMul ℝ V
  obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.1 hv
  have hFℓ : ∀ u ∈ F, ℓ u = 1 := fun u hu => by rw [hF] at hu; exact hu.2
  obtain ⟨O, hO, hOsub⟩ := (mem_interior.1 hy)
  obtain ⟨⟨W, hW, rfl⟩, hyO⟩ := hOsub
  have hy1 : ℓ (y : V) = 1 := hFℓ _ (hO hyO)
  have hℓw : ℓ (t • (y : V)) = t := by simp [hy1]
  refine ⟨hℓw.symm ▸ ht, ?_⟩
  have hcont : ContinuousAt (fun x => (ℓ x)⁻¹ • x) (t • (y : V)) :=
    ((continuous_linearMap ℓ).continuousAt.inv₀ (hℓw.symm ▸ ht.ne')).smul continuousAt_id
  have hmem : W ∈ 𝓝 ((ℓ (t • (y : V)))⁻¹ • t • (y : V)) := by
    rw [hℓw, inv_smul_smul₀ ht.ne']
    exact hW.mem_nhds hyO
  filter_upwards [hcont.preimage_mem_nhds hmem,
    (continuous_linearMap ℓ).continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (hℓw.symm ▸ ht : 0 < ℓ (t • (y : V))))] with x hxW (hx : 0 < ℓ x)
  have hz1 : ℓ ((ℓ x)⁻¹ • x) = 1 := by simp [hx.ne']
  have hz : (ℓ x)⁻¹ • x ∈ F :=
    hO (show (⟨_, h.mem_affineSpan hFℓ hz1⟩ : affineSpan ℝ F) ∈ _ from hxW)
  rw [hF] at hz
  refine le_antisymm ?_ (hℓ x)
  have := p.mem_closedBall_zero.1 hz.1
  rwa [map_smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 hx.le), inv_mul_le_one₀ hx] at this

end Topology

/-- **The open cone over a top-dimensional face.**  On it the seminorm is a linear functional
that it dominates everywhere and that is positive there; it is stable under positive combinations
and every vector can be moved a little in every direction within it. -/
theorem IsTopDimensionalFace.exists_linear_on_openConeOver [FiniteDimensional ℝ V]
    {p : Seminorm ℝ V} {F : Set V} (h : p.IsTopDimensionalFace F) :
    ∃ ℓ : V →ₗ[ℝ] ℝ, (∀ x, ℓ x ≤ p x) ∧ (∀ w ∈ openConeOver F, p w = ℓ w ∧ 0 < ℓ w) ∧
      (∀ a ∈ openConeOver F, ∀ b ∈ openConeOver F, ∀ s t : ℝ, 0 < s → 0 < t →
        s • a + t • b ∈ openConeOver F) ∧
      (∀ w ∈ openConeOver F, ∀ t : ℝ, 0 < t → t • w ∈ openConeOver F) ∧
      ∀ w ∈ openConeOver F, ∀ z : V, ∃ ε : ℝ, 0 < ε ∧
        ∀ s : ℝ, |s| ≤ ε → w + s • z ∈ openConeOver F := by
  let _ : TopologicalSpace V := moduleTopology ℝ V
  have : IsModuleTopology ℝ V := ⟨rfl⟩
  have : ContinuousSMul ℝ V := IsModuleTopology.toContinuousSMul ℝ V
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
  obtain ⟨-, ℓ, hball, hF⟩ := h.1
  have hℓ := le_of_forall_mem_closedBall_le_one hball
  have hmem : ∀ w, w ∈ openConeOver F ↔ 0 < ℓ w ∧ ∀ᶠ x in 𝓝 w, p x = ℓ x := fun w =>
    h.mem_intrinsicInterior_iff hF hℓ
  refine ⟨ℓ, hℓ, fun w hw => ⟨((hmem w).1 hw).2.self_of_nhds, ((hmem w).1 hw).1⟩,
    fun a ha b hb s t hs ht => (hmem _).2 ?_, fun w hw t ht => (hmem _).2 ?_, fun w hw z => ?_⟩
  · obtain ⟨ha1, ha2⟩ := (hmem a).1 ha
    obtain ⟨hb1, hb2⟩ := (hmem b).1 hb
    refine ⟨by simp only [map_add, map_smul, smul_eq_mul]; positivity, ?_⟩
    have hcont : ContinuousAt (fun x => s⁻¹ • (x + (-t) • b)) (s • a + t • b) :=
      (continuousAt_id.add continuousAt_const).const_smul _
    have hval : (fun x => s⁻¹ • (x + (-t) • b)) (s • a + t • b) = a := by
      simp [inv_smul_smul₀ hs.ne']
    filter_upwards [hcont.preimage_mem_nhds (hval.symm ▸ ha2)] with x hx
    have hx' : p (s⁻¹ • (x + (-t) • b)) = ℓ (s⁻¹ • (x + (-t) • b)) := hx
    refine le_antisymm ?_ (hℓ x)
    calc p x = p (s • (s⁻¹ • (x + (-t) • b)) + t • b) := by simp [smul_inv_smul₀ hs.ne']
      _ ≤ p (s • (s⁻¹ • (x + (-t) • b))) + p (t • b) := map_add_le_add p _ _
      _ = ℓ x := by
        rw [map_smul_eq_mul p s, hx', map_smul_eq_mul p t, hb2.self_of_nhds,
          Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.le]
        simp only [map_smul, map_add, smul_eq_mul]
        field_simp
        ring
  · obtain ⟨h1, h2⟩ := (hmem w).1 hw
    refine ⟨by simp only [map_smul, smul_eq_mul]; positivity, ?_⟩
    have hval : t⁻¹ • t • w = w := inv_smul_smul₀ ht.ne' w
    filter_upwards [(continuous_const_smul (T := V) t⁻¹).continuousAt.preimage_mem_nhds
      (hval.symm ▸ h2)] with x hx
    have hx' : p (t⁻¹ • x) = ℓ (t⁻¹ • x) := hx
    rw [map_smul_eq_mul, map_smul, smul_eq_mul, Real.norm_of_nonneg (inv_nonneg.2 ht.le)] at hx'
    exact mul_left_cancel₀ (inv_ne_zero ht.ne') hx'
  · obtain ⟨h1, h2⟩ := (hmem w).1 hw
    have hc : ContinuousAt (fun s : ℝ => w + s • z) 0 :=
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
    have hnhds : (fun s : ℝ => w + s • z) ⁻¹' openConeOver F ∈ 𝓝 (0 : ℝ) := by
      refine hc.preimage_mem_nhds ?_
      rw [zero_smul, add_zero]
      have hpos : ∀ᶠ x in 𝓝 w, 0 < ℓ x :=
        (continuous_linearMap ℓ).continuousAt.preimage_mem_nhds (Ioi_mem_nhds h1)
      filter_upwards [hpos, h2.eventually_nhds] with x hx hx'
      exact (hmem x).2 ⟨hx, hx'⟩
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 hnhds
    exact ⟨δ / 2, half_pos hδ, fun s hs => hsub (by
      rw [mem_ball_zero_iff, Real.norm_eq_abs]; linarith)⟩

/-- **A vector near which the seminorm is linear lies over a top-dimensional face.** -/
theorem exists_mem_openConeOver_of_linear_near [FiniteDimensional ℝ V] {p : Seminorm ℝ V} {φ : V}
    {ℓ : V →ₗ[ℝ] ℝ} {K : Finset (V →ₗ[ℝ] ℝ)} (hφ : 0 < p φ) (hℓ : ∀ x, ℓ x ≤ p x)
    (hℓφ : ℓ φ = p φ) (hK : ∀ k ∈ K, k φ < ℓ φ) (hnear : ∀ x, (∀ k ∈ K, k x < ℓ x) → p x = ℓ x) :
    ∃ F : Set V, p.IsTopDimensionalFace F ∧ φ ∈ openConeOver F := by
  let _ : TopologicalSpace V := moduleTopology ℝ V
  have : IsModuleTopology ℝ V := ⟨rfl⟩
  have hev : ∀ᶠ x in 𝓝 φ, p x = ℓ x := by
    have h1 : ∀ᶠ x in 𝓝 φ, ∀ k ∈ K, k x < ℓ x :=
      (eventually_all_finset K).2 fun k hk => (continuous_linearMap k).continuousAt.eventually_lt
        (continuous_linearMap ℓ).continuousAt (hK k hk)
    exact h1.mono hnear
  have hℓpos : 0 < ℓ φ := hℓφ ▸ hφ
  set F := p.closedBall 0 1 ∩ {v | ℓ v = 1}
  have hv := mem_intrinsicInterior_face hℓpos hev
  have hface : p.IsUnitBallFace F := ⟨⟨_, intrinsicInterior_subset hv⟩, ℓ,
    fun v hv => (hℓ v).trans (p.mem_closedBall_zero.1 hv), rfl⟩
  refine ⟨F, ⟨hface, ?_⟩, ℓ φ, hℓpos, _, hv, (smul_inv_smul₀ hℓpos.ne' φ).symm⟩
  have hne : ℓ ≠ 0 := fun h0 => hℓpos.ne' (by simp [h0])
  have hker := ℓ.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 (LinearMap.surjective hne), finrank_top, Module.finrank_self] at hker
  suffices hd : (affineSpan ℝ F).direction = LinearMap.ker ℓ by rw [hd]; omega
  refine le_antisymm ?_ fun u hu => ?_
  · rw [direction_affineSpan]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, ha, b, hb, rfl⟩
    simp [show ℓ a = 1 from ha.2, show ℓ b = 1 from hb.2]
  have hu0 : ℓ u = 0 := hu
  have : ContinuousSMul ℝ V := IsModuleTopology.toContinuousSMul ℝ V
  have : ContinuousAdd V := IsModuleTopology.toContinuousAdd ℝ V
  have hc : ContinuousAt (fun s : ℝ => φ + s • u) 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.1 (hc.preimage_mem_nhds (t := {x | p x = ℓ x})
    (by rw [zero_smul, add_zero]; exact hev))
  have hin : ∀ s : ℝ, |s| < δ → (ℓ φ)⁻¹ • (φ + s • u) ∈ F := fun s hs => by
    have hp : p (φ + s • u) = ℓ (φ + s • u) :=
      hsub (show s ∈ Metric.ball (0 : ℝ) δ by rwa [mem_ball_zero_iff, Real.norm_eq_abs])
    refine ⟨?_, by simp [hu0, hℓpos.ne']⟩
    rw [mem_closedBall_zero, map_smul_eq_mul, hp, Real.norm_of_nonneg (inv_nonneg.2 hℓpos.le)]
    simp [hu0, hℓpos.ne']
  have hdiff := AffineSubspace.vsub_mem_direction
    (subset_affineSpan ℝ F (hin (δ / 2) (by rw [abs_of_pos (half_pos hδ)]; linarith)))
    (subset_affineSpan ℝ F (hin 0 (by simpa using hδ)))
  rw [zero_smul, add_zero, vsub_eq_sub, ← smul_sub, add_sub_cancel_left, smul_smul] at hdiff
  have h := Submodule.smul_mem _ ((ℓ φ)⁻¹ * (δ / 2))⁻¹ hdiff
  rwa [inv_smul_smul₀ (by positivity)] at h

/-- If a maximum of absolute values of functionals is linear along `φ` in every lattice direction,
it is zero or `φ` lies in the open cone over a top-dimensional face of its unit ball. -/
theorem eq_zero_or_exists_mem_openConeOver {W : Type*} [AddCommGroup W] [Module ℝ W] {ι : Type*}
    [Fintype ι] (b : Module.Basis ι ℝ V) (P : V →ₗ[ℝ] W →ₗ[ℝ] ℝ) {B : Finset W} (hB : B.Nonempty)
    {p : Seminorm ℝ V} (hp : ∀ x, p x = B.sup' hB fun β ↦ |P x β|) {φ : V}
    (h : ∀ z ∈ Submodule.span ℤ (Set.range b),
      ∃ m : ℝ, 0 ≤ m ∧ p (m • φ + z) + p (m • φ - z) = 2 * m * p φ) :
    p = 0 ∨ ∃ F : Set V, p.IsTopDimensionalFace F ∧ φ ∈ openConeOver F := by
  have := b.finiteDimensional_of_finite
  refine (eq_zero_or_exists_linear_near b P hB hp h).imp_right ?_
  rintro ⟨hφ, ℓ, K, hℓ, hℓφ, hK, hnear⟩
  exact exists_mem_openConeOver_of_linear_near hφ hℓ hℓφ hK hnear

end Seminorm
