/-
Imaginary units on a punctured ball of a four-manifold, from quaternions without zeros.
-/
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.HomotopyTransporter
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.SmoothCurves
import Canon.Lemmas.FloerAnalysis.SpinCFour.Homologous.Transporter
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# Imaginary units on a punctured ball

On a punctured ball of dimension four every continuous map to the imaginary units has the form
`ψ⁻¹ i ψ` with a continuous `ψ`: the pull-back of the Hopf fibration to the three-sphere is trivial.

## Main results

* `FloerAnalysis.exists_spinor_ball`: the map `ψ` on a punctured ball of a normed space.
* `FloerAnalysis.exists_spinor_punctured`: the map `ψ` on a manifold.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Module Metric

noncomputable section

namespace FloerAnalysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A function that is continuous on an open part of an open subspace, on the whole space. -/
private theorem continuousOn_extend {E Z : Type*} [TopologicalSpace E] [TopologicalSpace Z] [Zero Z]
    {B S : Set E}
    (hB : IsOpen B) (hS : IsOpen S) (hSB : S ⊆ B) {z : B → Z}
    (hz : ContinuousOn z (Subtype.val ⁻¹' S)) :
    ContinuousOn (Function.extend Subtype.val z 0) S := fun x hx => by
  have h := (hB.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨x, hSB hx⟩)
    (g := Function.extend Subtype.val z 0)).1 (by
      rw [Function.extend_comp Subtype.val_injective]
      exact hz.continuousAt ((hS.preimage continuous_subtype_val).mem_nhds hx))
  exact h.continuousWithinAt

/-- **Imaginary units on a punctured ball** of a normed space of dimension at least four. -/
theorem exists_spinor_ball [FiniteDimensional ℝ E] (hE : 4 ≤ finrank ℝ E) {c : E} {r : ℝ}
    {u : E → ℍ[ℝ]} (hu : ContinuousOn u (ball c r \ {c}))
    (hu2 : ∀ x ∈ ball c r \ {c}, u x * u x = -1) :
    ∃ ψ : E → ℍ[ℝ], ContinuousOn ψ (ball c r \ {c}) ∧
      ∀ x ∈ ball c r \ {c}, ψ x ≠ 0 ∧ ψ x * u x = (Complex.I : ℍ[ℝ]) * ψ x := by
  rcases le_or_gt r 0 with hr | hr
  · exact ⟨0, by simp [ball_eq_empty.2 hr], by simp [ball_eq_empty.2 hr]⟩
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e, he⟩ := exists_norm_eq E (half_pos hr).le
  have he0 : e ≠ 0 := norm_pos_iff.1 (he ▸ half_pos hr)
  -- a radius of the ball, and the punctured ball without it
  set K : Set E := (fun t : ℝ => c + t • e) '' Icc 0 2 with hKdef
  have hKc : IsClosed K := (isCompact_Icc.image (by fun_prop)).isClosed
  have hcK : c ∈ K := ⟨0, by simp, by simp⟩
  have hK : LiesOnCurves K := ⟨Unit, inferInstance, fun _ t => c + t • e, fun _ => univ,
    fun _ x _ => by
      obtain ⟨C, t, ht, hL⟩ := (show ContDiffAt ℝ 1 (fun t : ℝ => c + t • e) x by
        fun_prop).exists_lipschitzOnWith
      exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, hL⟩,
    fun x ⟨t, _, h⟩ => mem_iUnion.2 ⟨(), t, trivial, h⟩⟩
  have hsub : ball c r \ K ⊆ ball c r \ {c} := fun x hx => ⟨hx.1, fun h => hx.2 (h ▸ hcK)⟩
  have hc : c - e ∈ ball c r := by
    rw [mem_ball, dist_eq_norm, show c - e - c = -e by abel, norm_neg, he]
    exact half_lt_self hr
  -- it is star-shaped
  have hstar : ∀ x ∈ ball c r \ K, ∀ s ∈ Icc (0 : ℝ) 1,
      AffineMap.lineMap x (c - e) s ∈ ball c r \ K := by
    rintro x ⟨hx, hxK⟩ s ⟨hs0, hs1⟩
    have hb : AffineMap.lineMap x (c - e) s ∈ ball c r :=
      (convex_ball c r).lineMap_mem hx hc ⟨hs0, hs1⟩
    refine ⟨hb, ?_⟩
    rintro ⟨t, ⟨ht0, -⟩, ht⟩
    rw [AffineMap.lineMap_apply_module] at ht
    have h1 : (1 - s) • (x - c) = (t + s) • e := by
      have : (1 - s) • x + s • (c - e) - c = t • e := by rw [← ht, add_sub_cancel_left]
      rw [add_smul, ← this]
      module
    rcases hs1.eq_or_lt with rfl | hs
    · rw [sub_self, zero_smul] at h1
      exact (smul_ne_zero (by linarith) he0) h1.symm
    · have h2 : x - c = ((t + s) / (1 - s)) • e := by
        rw [div_eq_inv_mul, mul_smul, ← h1, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
      have h3 : 0 ≤ (t + s) / (1 - s) := div_nonneg (by linarith) (by linarith)
      refine hxK ⟨_, ⟨h3, ?_⟩, show c + _ • e = x by rw [← h2, add_sub_cancel]⟩
      have h4 : ‖x - c‖ < r := by rwa [mem_ball, dist_eq_norm] at hx
      rw [h2, norm_smul, Real.norm_of_nonneg h3, he] at h4
      nlinarith
  -- there the units are joined to a constant
  have hp (p : ℝ × ↥(ball c r \ K)) : AffineMap.lineMap p.2.1 (c - e)
      (projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ) ∈ ball c r \ K := hstar _ p.2.2 _ (projIcc _ _ _ _).2
  obtain ⟨f, hf, hf0, hfu, -⟩ := exists_transporter_of_homotopy (Y := ↥(ball c r \ K))
    (U := fun p => u (AffineMap.lineMap p.2.1 (c - e) (projIcc (0 : ℝ) 1 zero_le_one p.1 : ℝ)))
    (hu.comp_continuous (by
      simp only [AffineMap.lineMap_apply_module]
      have := continuous_projIcc (a := (0 : ℝ)) (b := 1) (h := zero_le_one)
      fun_prop) fun p => hsub (hp p)) fun p => hu2 _ (hsub (hp p))
  have hce : c - e ∈ ball c r \ {c} := ⟨hc, by simpa using he0⟩
  have hI : (Complex.I : ℍ[ℝ]) * (Complex.I : ℍ[ℝ]) = -1 := by ext <;> simp
  obtain ⟨a, ha⟩ := exists_sub_mul_mul_ne_zero (hu2 _ hce) (Complex.I : ℍ[ℝ])
  set q : ℍ[ℝ] := a - Complex.I * a * u (c - e)
  have hq : q * u (c - e) = Complex.I * q := by
    simp only [q, sub_mul, mul_sub, mul_assoc, hu2 _ hce]
    rw [← mul_assoc (Complex.I : ℍ[ℝ]) (Complex.I : ℍ[ℝ]), hI]
    simp [sub_eq_add_neg, add_comm]
  have hfu' : ∀ y : ↥(ball c r \ K), f y * u y = u (c - e) * f y := fun y => by
    simpa using hfu y
  have ho : IsOpen (ball c r \ K) := isOpen_ball.sdiff hKc
  have hB : IsOpen (ball c r \ {c}) := isOpen_ball.sdiff isClosed_singleton
  set ψ₀ : E → ℍ[ℝ] := Function.extend Subtype.val (fun y => q * f y) 0
  have hψ₀ : ∀ x (hx : x ∈ ball c r \ K), ψ₀ x = q * f ⟨x, hx⟩ := fun x hx =>
    Subtype.val_injective.extend_apply (fun y => q * f y) 0 ⟨x, hx⟩
  -- small balls off the radius
  have hV (y : ↥(ball c r \ {c})) (U : Set ↥(ball c r \ {c})) (hU : U ∈ 𝓝 y) : ∃ V ⊆ U, IsOpen V ∧
      y ∈ V ∧ IsConnected (V \ Subtype.val ⁻¹' K) ∧ ∀ z : ↥(ball c r \ {c}) → ℂ,
        ContinuousOn z (V \ Subtype.val ⁻¹' K) → (∀ x ∈ V \ Subtype.val ⁻¹' K, z x ≠ 0) →
          ∃ l : ↥(ball c r \ {c}) → ℂ, ContinuousOn l (V \ Subtype.val ⁻¹' K) ∧
            ∀ x ∈ V \ Subtype.val ⁻¹' K, Complex.exp (l x) = z x := by
    obtain ⟨U', hU', hUU⟩ := mem_nhds_subtype _ _ _ |>.1 hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU' (hB.mem_nhds y.2))
    have hi : (interior (ball y.1 ε)).Nonempty := by
      rw [isOpen_ball.interior_eq]
      exact ⟨y, mem_ball_self hε⟩
    have hoε : IsOpen (ball y.1 ε \ K) := isOpen_ball.sdiff hKc
    have hBε : ball y.1 ε \ K ⊆ ball c r \ {c} := fun x hx => (hεU hx.1).2
    refine ⟨Subtype.val ⁻¹' ball y.1 ε, fun x hx => hUU (hεU hx).1,
      isOpen_ball.preimage continuous_subtype_val, mem_ball_self hε,
      (hK.isConnected_diff hE (convex_ball _ _) hi).preimage_of_isOpenMap Subtype.val_injective
        hB.isOpenMap_subtype_val (by rwa [Subtype.range_val]), fun z hz hz0 => ?_⟩
    have hzx : ∀ x (hx : x ∈ ball y.1 ε \ K), Function.extend Subtype.val z 0 x = z ⟨x, hBε hx⟩ :=
      fun x hx => Subtype.val_injective.extend_apply z 0 ⟨x, hBε hx⟩
    obtain ⟨l, hl, hlz⟩ := hK.exists_log hE (convex_ball _ _) hi
      (fun x hx => mem_nhdsWithin_of_mem_nhds (hKc.isOpen_compl.mem_nhds hx.2))
      (continuousOn_extend hB hoε hBε hz) fun x hx => by
        rw [hzx x hx]
        exact hz0 _ hx
    exact ⟨fun x => l x, hl.comp continuous_subtype_val.continuousOn fun _ h => h, fun x hx =>
      (hlz x hx).trans (hzx x hx)⟩
  -- the solution extends over the radius
  obtain ⟨g, hg, hg0, hgu, -⟩ := exists_transporter (Y := ↥(ball c r \ {c}))
    (K := Subtype.val ⁻¹' K) (O := univ) (u := fun y => u y) (v := fun _ => Complex.I)
    (f := fun y => ψ₀ y) (hKc.preimage continuous_subtype_val) isOpen_univ (subset_univ _)
    hV (continuousOn_iff_continuous_domRestrict.1 hu) continuous_const
    (fun y => hu2 y y.2) (fun _ => hI)
    ((continuousOn_extend ho ho subset_rfl (continuous_const.mul hf).continuousOn).comp
      continuous_subtype_val.continuousOn fun y hy => ⟨y.2.1, hy⟩)
    (fun y hy => by rw [hψ₀ y ⟨y.2.1, hy⟩]; exact mul_ne_zero ha (hf0 _))
    (fun y hy => by
      rw [hψ₀ y ⟨y.2.1, hy⟩, mul_assoc, hfu' ⟨y, y.2.1, hy⟩, ← mul_assoc, hq, mul_assoc])
  exact ⟨Function.extend Subtype.val g 0, continuousOn_extend hB hB subset_rfl hg.continuousOn,
    fun x hx => by
      rw [Subtype.val_injective.extend_apply g 0 ⟨x, hx⟩]
      exact ⟨hg0 _, hgu _⟩⟩

/-- **Imaginary units on a punctured ball** of a four-manifold. -/
theorem exists_spinor_punctured {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] {p : X} (hp : (𝓡∂ 4).IsInteriorPoint p) {U : Set X}
    (hU : U ∈ 𝓝 p) :
    ∃ V ⊆ U, IsOpen V ∧ p ∈ V ∧ ∀ u : X → ℍ[ℝ], ContinuousOn u (V \ {p}) →
      (∀ x ∈ V \ {p}, u x * u x = -1) → ∃ ψ : X → ℍ[ℝ], ContinuousOn ψ (V \ {p}) ∧
        ∀ x ∈ V \ {p}, ψ x ≠ 0 ∧ ψ x * u x = (Complex.I : ℍ[ℝ]) * ψ x := by
  set φ := extChartAt (𝓡∂ 4) p
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem
    (mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hp))
    (extChartAt_preimage_mem_nhds (I := 𝓡∂ 4) hU))
  refine ⟨φ.source ∩ φ ⁻¹' ball (φ p) ε, fun x hx => ?_,
    (continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p) isOpen_ball,
    ⟨mem_extChartAt_source p, mem_ball_self hε⟩, fun u hu hu2 => ?_⟩
  · have := (hball hx.2).2
    rwa [mem_preimage, φ.left_inv hx.1] at this
  have hV : ∀ w ∈ ball (φ p) ε \ {φ p}, φ.symm w ∈ (φ.source ∩ φ ⁻¹' ball (φ p) ε) \ {p} :=
    fun w hw => by
      have hwt := (hball hw.1).1
      refine ⟨⟨φ.map_target hwt, by rw [mem_preimage, φ.right_inv hwt]; exact hw.1⟩,
        fun h => hw.2 ?_⟩
      rw [mem_singleton_iff] at h ⊢
      rw [← h, φ.right_inv hwt]
  have hφ : ∀ x ∈ (φ.source ∩ φ ⁻¹' ball (φ p) ε) \ {p}, φ x ∈ ball (φ p) ε \ {φ p} := fun x hx =>
    ⟨hx.1.2, fun h => hx.2 (φ.injOn hx.1.1 (mem_extChartAt_source p) h)⟩
  obtain ⟨ψ, hψ, h⟩ := exists_spinor_ball (by simp)
    (hu.comp ((continuousOn_extChartAt_symm p).mono fun w hw => (hball hw.1).1) hV)
    fun w hw => hu2 _ (hV w hw)
  refine ⟨ψ ∘ φ, hψ.comp ((continuousOn_extChartAt p).mono fun x hx => hx.1.1) hφ, fun x hx => ?_⟩
  have := h _ (hφ x hx)
  rwa [Function.comp_apply, φ.left_inv hx.1.1] at this

end FloerAnalysis
