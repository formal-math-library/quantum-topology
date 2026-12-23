/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.Present.Viewed

/-!
# Maps constant high above a drawn closed braid

The closed cap of the sphere of the points high above the page misses a drawn closed braid, so it
is squashed to any of its points by a homotopy that does not move this point.  Hence a map of the
result of surgery on the braid whose value at one high point is the base point is homotopic, the
value there kept, to one with this value at all high points.

## Main results

* `ShortProofs.SurgeryHQFT.exists_homotopy_high`: the homotopy.
-/

open Set CategoryTheory Topology FieldTheoryResults.SurgeryHQFT Braid
open scoped Manifold ContDiff unitInterval

universe v'

noncomputable section

namespace ShortProofs.SurgeryHQFT

/-- The height function of a cap is at least `1` at a point of height at least `1`. -/
theorem one_le_capHeight_stereoInv {p : EuclideanSpace ℝ (Fin 3)} (hp : 1 ≤ p 2) :
    1 ≤ capHeight (Knot.stereoInv p) := by
  rw [capHeight_stereoInv, le_add_iff_nonneg_right]
  exact div_nonneg (by linarith) (by positivity)

variable {X : Type v'} [TopologicalSpace X] {x : X} {M : Type} [TopologicalSpace M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {o : Manifold.Orientation J M} {n m : ℕ} {w : List (Fin (n - 1) × Bool)} {f : Fin m → Fin n}
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} {T : Knot.Tube L.toSphere}
  {surg : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M} {p q : Fin m → ℤ}

/-- **A map becomes constant high above a drawn closed braid**, by a homotopy that does not move
its value at a given high point. -/
theorem exists_homotopy_high (hL : ∀ c t, L c t = drawnLoop w (f c) t)
    (hsurg : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) T p q o surg) (g : C(M, X))
    {b : EuclideanSpace ℝ (Fin 3)} (hb : 1 ≤ b 2) (hgb : g (surg (Knot.stereoInv b)) = x) :
    ∃ F : C(M × I, X), (∀ y, F (y, 0) = g y) ∧ (∀ u, F (surg (Knot.stereoInv b), u) = x) ∧
      ∀ r : EuclideanSpace ℝ (Fin 3), 1 ≤ r 2 → F (surg (Knot.stereoInv r), 1) = x := by
  obtain ⟨_, -, _, _, _, hemb, -⟩ := hsurg
  set δ : ℝ := (((n : ℝ) + 2) ^ 2 + 1)⁻¹ with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ < 1 := inv_lt_one_of_one_lt₀ (lt_add_of_pos_left _ (by positivity))
  let cap : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) := {y | 1 - δ < capHeight y}
  have hcont : Continuous fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      capHeight y := by unfold capHeight; fun_prop
  have hopen : IsOpen cap := isOpen_lt continuous_const hcont
  have hcompl : ∀ y ∈ cap, y ∈ L.toSphere.complement := fun y hy => by
    rw [Knot.Link.mem_complement]
    intro i t e
    have e' : Knot.stereoInv (L i t) = y := e
    rw [hL, drawnLoop] at e'
    set θ := (Function.minimalPeriod (strandPerm w) (f i) : ℝ) * t
    have hr := FieldTheoryResults.SurgeryHQFT.Exact.drawnPoint_re_mem w (f i) θ
    have := capHeight_le_of_low (n := n) (θ := θ) (by linarith [hr.2]) (by linarith [hr.1])
      (abs_im_drawnPoint_le w (f i) θ)
    rw [e'] at this
    exact (not_lt.2 this) hy
  let ι : cap → M := fun y => surg y
  have hι : IsOpenEmbedding ι :=
    hemb.comp (g := fun y : L.toSphere.complement => surg y)
      (f := fun y : cap => (⟨y, hcompl y y.2⟩ : L.toSphere.complement))
      (IsOpenEmbedding.of_comp _ L.toSphere.complement.isOpen.isOpenEmbedding_subtypeVal
        hopen.isOpenEmbedding_subtypeVal)
  let m₀ : EuclideanSpace ℝ (Fin 4) := Knot.stereoInv b
  have hm₀ : 1 ≤ capHeight m₀ := one_le_capHeight_stereoInv hb
  -- the weight of the squash
  let fac : cap × I → ℝ := fun z =>
    (z.2 : ℝ) * max 0 (min 1 ((capHeight (z.1 : EuclideanSpace ℝ (Fin 4)) - (1 - δ / 2)) / (δ / 2)))
  have hfc : Continuous fac := by
    refine (continuous_subtype_val.comp continuous_snd).mul (continuous_const.max
      (continuous_const.min ((((hcont.comp continuous_subtype_val).comp continuous_fst).sub
        continuous_const).div_const _)))
  have hf01 : ∀ z, fac z ∈ Icc (0 : ℝ) 1 := fun z =>
    ⟨mul_nonneg z.2.2.1 (le_max_left _ _),
      mul_le_one₀ z.2.2.2 (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))⟩
  let sq : cap × I → EuclideanSpace ℝ (Fin 4) := fun z =>
    (1 - fac z) • (z.1 : EuclideanSpace ℝ (Fin 4)) + fac z • m₀
  have hsq : ∀ z, 1 - δ < capHeight (sq z) ∧ ‖sq z‖ ≤ 1 ∧ sq z ≠ 0 := fun z => by
    obtain ⟨h0, h1⟩ := hf01 z
    have hy : 1 - δ < capHeight (z.1 : EuclideanSpace ℝ (Fin 4)) := z.1.2
    have hlt : 1 - δ < capHeight (sq z) := by
      have e : capHeight (sq z) =
          (1 - fac z) * capHeight (z.1 : EuclideanSpace ℝ (Fin 4)) + fac z * capHeight m₀ := by
        simp [sq, capHeight]
        ring
      rw [e]
      rcases h0.eq_or_lt with h | h
      · rw [← h]
        simpa using hy
      · nlinarith
    refine ⟨hlt, (norm_add_le _ _).trans ?_, fun e => ?_⟩
    · rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg (by linarith),
        show ‖(z.1 : EuclideanSpace ℝ (Fin 4))‖ = 1 from mem_sphere_zero_iff_norm.1 z.1.1.2,
        show ‖m₀‖ = 1 from mem_sphere_zero_iff_norm.1 (Knot.stereoInv b).2]
      linarith
    · rw [e] at hlt
      simp [capHeight] at hlt
      linarith
  have hsph : ∀ z, ‖sq z‖⁻¹ • sq z ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun z => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hsq z).2.2)]
  have hcap : ∀ z, (⟨_, hsph z⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∈ cap :=
    fun z => by
      obtain ⟨h1, h2, h3⟩ := hsq z
      have hn : (1 : ℝ) ≤ ‖sq z‖⁻¹ := one_le_inv₀ (norm_pos_iff.2 h3) |>.2 h2
      show 1 - δ < capHeight (‖sq z‖⁻¹ • sq z)
      rw [show capHeight (‖sq z‖⁻¹ • sq z) = ‖sq z‖⁻¹ * capHeight (sq z) by
        simp [capHeight, mul_add]]
      nlinarith
  have hsqc : Continuous sq := by fun_prop
  let Φ : C(cap × I, cap) := ⟨fun z => ⟨⟨_, hsph z⟩, hcap z⟩,
    (((hsqc.norm.inv₀ fun z => norm_ne_zero_iff.2 (hsq z).2.2).smul hsqc).subtype_mk
      _).subtype_mk _⟩
  have hfix : ∀ y u, (fac (y, u) = 0 ∨ (y : EuclideanSpace ℝ (Fin 4)) = m₀) → Φ (y, u) = y :=
    fun y u hl => by
      refine Subtype.ext (Subtype.ext ?_)
      show ‖sq (y, u)‖⁻¹ • sq (y, u) = (y : EuclideanSpace ℝ (Fin 4))
      have hy : sq (y, u) = (y : EuclideanSpace ℝ (Fin 4)) := by
        rcases hl with h | h
        · simp [sq, h]
        · simp only [sq, h, ← add_smul, sub_add_cancel, one_smul]
      rw [hy, mem_sphere_zero_iff_norm.1 y.1.2, inv_one, one_smul]
  let K : Set cap := {y | 1 - δ / 2 ≤ capHeight (y : EuclideanSpace ℝ (Fin 4))}
  have hK : IsCompact K := by
    rw [Subtype.isCompact_iff]
    refine ((isClosed_le continuous_const hcont).isCompact).of_isClosed_subset ?_
      (image_subset_iff.2 fun y hy => hy)
    rw [show Subtype.val '' K = {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
      1 - δ / 2 ≤ capHeight y} from Set.ext fun y =>
        ⟨fun ⟨z, hz, e⟩ => e ▸ hz, fun hy => ⟨⟨y, by
          show 1 - δ < _
          linarith [show 1 - δ / 2 ≤ capHeight y from hy]⟩, hy, rfl⟩⟩]
    exact isClosed_le continuous_const hcont
  obtain ⟨Ψ, hΨ, hΨ'⟩ := exists_extend_motion hι hK Φ fun y u hy => hfix y u (Or.inl (by
    have : (capHeight (y : EuclideanSpace ℝ (Fin 4)) - (1 - δ / 2)) / (δ / 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (by linarith [not_le.1 (show ¬1 - δ / 2 ≤ capHeight _ from hy)]) (by linarith)
    simp [fac, this]))
  have hmem : ∀ r : EuclideanSpace ℝ (Fin 3), 1 ≤ r 2 → Knot.stereoInv r ∈ cap := fun r hr =>
    lt_of_lt_of_le (by linarith) (one_le_capHeight_stereoInv hr)
  refine ⟨g.comp Ψ, fun y => ?_, fun u => ?_, fun r hr => ?_⟩
  · show g (Ψ (y, 0)) = g y
    congr 1
    by_cases hy : y ∈ range ι
    · obtain ⟨z, rfl⟩ := hy
      rw [hΨ, hfix z 0 (Or.inl (by simp [fac]))]
    · exact hΨ' y 0 hy
  · show g (Ψ (ι ⟨_, hmem b hb⟩, u)) = x
    rw [hΨ, hfix _ u (Or.inr rfl)]
    exact hgb
  · show g (Ψ (ι ⟨_, hmem r hr⟩, 1)) = x
    rw [hΨ]
    refine Eq.trans (congrArg (fun z => g (ι z)) ?_ : _ = g (ι ⟨_, hmem b hb⟩)) hgb
    refine Subtype.ext (Subtype.ext ?_)
    show ‖sq (⟨_, hmem r hr⟩, 1)‖⁻¹ • sq (⟨_, hmem r hr⟩, 1) = m₀
    have hl : fac (⟨_, hmem r hr⟩, 1) = 1 := by
      simp only [fac, Icc.coe_one, one_mul]
      rw [min_eq_left ((one_le_div (by linarith)).2 (by linarith [one_le_capHeight_stereoInv hr])),
        max_eq_right zero_le_one]
    simp [sq, hl, m₀]

end ShortProofs.SurgeryHQFT

end
