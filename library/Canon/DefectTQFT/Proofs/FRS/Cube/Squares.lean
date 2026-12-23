/-
The coupons in a column chart made upright, with the same vectors.
-/
import Canon.DefectTQFT.Proofs.FRS.Cube.ChartMotion
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.Column
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.DiscPart
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Cube.Upright
import Canon.Lemmas.DefectTQFT.FRS.Realisation.Half.StripLeg
import Canon.Lemmas.DefectTQFT.FRS.SurfacePairs

/-!
# Upright coupons in a column chart

An isotopy of the world sheet supported in the open square of a column chart carries the coupons
there to upright rectangles.  The moved network shows in the chart a planar drawing with the same
lines and the same linking, agrees with the first outside and has the same vectors.

## Main results

* `DefectTQFT.FRS.exists_upright`: the moved network.
-/

open CategoryTheory MonoidalCategory Set Filter DGGPR Function
open RibbonGraphB (unitSquare openSquare)
open scoped ContDiff Manifold Topology

noncomputable section

universe v u

namespace DefectTQFT.FRS

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {d : k} (Z : RTTheory k θ d)
  {A : C} [FrobeniusObj A] {X : WorldSheet k A}

/-- In a column chart a coupon inside is positive. -/
theorem planeArea_inv_plaque_pos {N : Network X} (Γ : ColumnChart X) {c : Fin N.graph.coupons}
    (hc : N.plaque c '' unitSquare ⊆ Γ '' openSquare) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    ContDiffOn ℝ ∞ (Γ.inv ∘ N.plaque c) unitSquare ∧
      0 < planeArea (fderivWithin ℝ (Γ.inv ∘ N.plaque c) unitSquare q (1, 0))
        (fderivWithin ℝ (Γ.inv ∘ N.plaque c) unitSquare q (0, 1)) := by
  have hdom : ∀ p ∈ unitSquare, N.plaque c p ∈ Γ '' Γ.dom := fun p hp =>
    image_mono (openSquare_subset_columnRect.trans Γ.rect_subset) (hc (mem_image_of_mem _ hp))
  set g := Γ.inv ∘ N.plaque c with hg
  have hgs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g unitSquare := fun p hp =>
    (Γ.contMDiffAt_inv (hdom p hp)).comp_contMDiffWithinAt p (N.plaque_contMDiffOn c p hp)
  refine ⟨hgs.contDiffOn, ?_⟩
  have hgq : g q ∈ Γ.dom := Γ.inv_mem (hdom q hq)
  have heq : ∀ v, squareDeriv (N.plaque c) q v = Γ.diff (g q) (fderivWithin ℝ g unitSquare q v) :=
    squareDeriv_eq_diff hdom hq
  obtain ⟨σ, -, hσ⟩ := exists_sign_isPositivePair X.orientation (N.plaque c q)
  have h2 := (hσ _ _).1 (N.plaque_positive c q hq)
  have h3 := Γ.positive (g q) hgq
  rw [show (Γ (g q)) = N.plaque c q from Γ.apply_inv (hdom q hq)] at h3
  have h4 := (hσ _ _).1 h3
  rw [heq, heq] at h2
  have harea : ∀ u w : ℝ × ℝ, area (Γ.diff (g q) u) (Γ.diff (g q) w) =
      area (Γ.diff (g q) (1, 0)) (Γ.diff (g q) (0, 1)) * planeArea u w := fun u w => by
    have hd : ∀ w : ℝ × ℝ, w = w.1 • ((1, 0) : ℝ × ℝ) + w.2 • ((0, 1) : ℝ × ℝ) := fun w => by simp
    conv_lhs => rw [hd u, hd w]
    simp only [area, planeArea, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have h2' : 0 < σ * area (Γ.diff (g q) (fderivWithin ℝ g unitSquare q (1, 0)))
      (Γ.diff (g q) (fderivWithin ℝ g unitSquare q (0, 1))) := h2
  rw [harea, ← mul_assoc] at h2'
  exact (mul_pos_iff_of_pos_left (show 0 < σ * area (Γ.diff (g q) (1, 0))
    (Γ.diff (g q) (0, 1)) from h4)).1 h2'

/-- **Upright coupons.** -/
theorem exists_upright {D : Double X} {Γ : ColumnChart X} {N : Network X} {n : ℕ}
    {a : Fin n → ℝ} (h : IsColumnPart Γ N a) :
    ∃ N₁ : Network X, IsColumnPart Γ N₁ a ∧ IsUprightIn Γ N₁ ∧
      Network.AgreeOn D.height N N₁ (Γ '' openSquare)ᶜ ∧
      HaveEqualVectors Z.map Z.unit D N N₁ ∧
      ∀ i j, ((a j, (1 : ℝ)) ∈ connectedComponentIn (Γ ⁻¹' N₁.trace ∩ unitSquare) (a i, 1) ↔
        (a j, (1 : ℝ)) ∈ connectedComponentIn (Γ ⁻¹' N.trace ∩ unitSquare) (a i, 1)) := by
  classical
  set ι := {c : Fin N.graph.coupons // N.plaque c '' unitSquare ⊆ Γ '' openSquare}
  have hVd : openSquare ⊆ Γ.dom := openSquare_subset_columnRect.trans Γ.rect_subset
  have hVo : IsOpen openSquare := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨φ, hφV, hφ⟩ := exists_isotopy_upright_family
    (g := fun c : ι => Γ.inv ∘ N.plaque c.1)
    (fun c => (planeArea_inv_plaque_pos Γ c.2 (q := (0, 0))
      ⟨left_mem_Icc.2 zero_le_one, left_mem_Icc.2 zero_le_one⟩).1)
    (fun c c' q hq q' hq' e => by
      have e' := congrArg Γ e
      simp only [Function.comp_apply] at e'
      rw [Γ.apply_inv (image_mono hVd (c.2 (mem_image_of_mem _ hq))),
        Γ.apply_inv (image_mono hVd (c'.2 (mem_image_of_mem _ hq')))] at e'
      obtain ⟨h1, h2⟩ := N.plaque_injective c.1 c'.1 q hq q' hq' e'
      exact ⟨Subtype.ext h1, h2⟩)
    (fun c q hq => (planeArea_inv_plaque_pos Γ c.2 hq).2) hVo (fun c => by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨p, hp, e⟩ := c.2 (mem_image_of_mem _ hq)
      rwa [Function.comp_apply, ← e, Γ.inv_apply (hVd hp)])
  obtain ⟨M, hM, hagree, hvec⟩ := exists_chartMotion Z (D := D) φ hφV
    (fun c => (h.coupon c).imp And.left id) fun r s hs hR =>
      ⟨(h.slice r s hs hR).1, (h.slice r s hs hR).2.1⟩
  obtain ⟨ε, hε, hstr⟩ := h.straight
  obtain ⟨ε₀, hε₀, hband⟩ := hM.exists_band
  have htop : ∀ i, (a i, (1 : ℝ)) ∈ Γ ⁻¹' N.trace ∩ unitSquare := fun i =>
    ⟨(hstr _ ⟨Ioo_subset_Icc_self (h.mem_Ioo i), by norm_num⟩ (by simpa using hε.le)).2
      ⟨i, rfl⟩, Ioo_subset_Icc_self (h.mem_Ioo i), by norm_num⟩
  refine ⟨M.moved, ⟨h.strictMono, h.mem_Ioo, fun c => ?_, fun r s hs hR => ?_, fun b' hb' => ?_,
    fun q hq hqT => ?_, ⟨min ε ε₀, lt_min hε hε₀, fun q hq hqε => ?_⟩, hM.linked htop h.linked⟩,
    fun c hc => ?_, hagree, hvec, fun i j => hM.component_top_iff (htop i)⟩
  · rcases h.coupon c with ⟨hs, hfan⟩ | hd
    · exact Or.inl ⟨(hM.plaque_square c).2 hs, hfan⟩
    · exact Or.inr ((hM.plaque_disjoint c).2 hd)
  · have hR' := (hM.mem_rect r s hs).1 hR
    exact ⟨congrArg Prod.snd (hM.strand_eq r s hs hR').1, (hM.strand_eq r s hs hR').2.2,
      (h.slice r s hs hR').2.2⟩
  · have hlev : RibbonGraphB.level b'.2 ∈ Icc (0 : ℝ) 1 := by
      rcases b' with ⟨_, _ | _⟩ <;> simp [RibbonGraphB.level]
    exact h.ends b' ((hM.mem_rect b'.1 _ hlev).1 hb')
  · have hi := (hM.mem_trace q hq).1 hqT
    by_cases h' : q ∈ φ.support
    · exact ⟨(hφV h').1, (hφV h').2.1, by linarith [(hφV h').2.2]⟩
    · rw [φ.inv_fixed 1 h'] at hi
      exact h.inside q hq hi
  · have hns : q ∉ φ.support := fun h' => by linarith [(hband q h').2, min_le_right ε ε₀]
    rw [hM.mem_trace q hq, φ.inv_fixed 1 hns]
    exact hstr q hq (by linarith [min_le_left ε ε₀])
  · have hc' := (hM.plaque_square c).1 hc
    obtain ⟨l, r, b₀, t, h1, h2, h3⟩ := hφ ⟨c, hc'⟩
    refine ⟨l, r, b₀, t, h1, h2, fun q hq => ?_⟩
    obtain ⟨e1, e2, e3⟩ := hM.plaque_eq c hc' q hq
    rw [e2] at e3
    rw [← h3 q hq]
    exact ⟨e3, e1⟩

end DefectTQFT.FRS

end
