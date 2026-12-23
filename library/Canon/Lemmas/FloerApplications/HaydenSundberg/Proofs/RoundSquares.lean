/-
Horizontal squares and their round circles.
-/
import Canon.Lemmas.Kirby.DualHandles.RoundSquare
import Canon.Lemmas.Knot.PolygonChain.Class
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.StandardCurves

/-!
# Horizontal squares and their round circles

The smooth links near squares inscribed in horizontal circles at different heights are isotopic to
these circles.

## Main results

* `FarFloer.HaydenSundberg.isotopicB_of_isRoundedBy_squares`.
-/

open Set Real Knot PolyLink Kirby.DualHandles
open scoped ContDiff Manifold Topology InnerProductSpace

noncomputable section

namespace FarFloer.HaydenSundberg

variable {n : ℕ}

/-- The point `x` of the unit square or circle placed at the centre `C` with radius `R`. -/
private def placeAt (C : R3) (R : ℝ) (x : R3) : R3 := C + R • x

private theorem placeAt_comb (C : R3) (R a : ℝ) (x y : R3) :
    (1 - a) • placeAt C R x + a • placeAt C R y = placeAt C R ((1 - a) • x + a • y) := by
  simp only [placeAt]
  module

/-- A realised polygonal link, each component moved back to the unit. -/
private theorem realises_unit {P : PolyLink n} {B : Fin n → Set ℝ} {γ : ℝ} {q : Fin n → ℝ → R3}
    (h : Realises P B γ q) (C : Fin n → R3) {R : Fin n → ℝ} (hR : ∀ i, 0 < R i) :
    Realises (fun i => (P i).map fun x => (R i)⁻¹ • (x - C i)) B γ
      fun i t => (R i)⁻¹ • (q i t - C i) := by
  have he : ∀ i, edgeList ((P i).map fun x => (R i)⁻¹ • (x - C i)) =
      (edgeList (P i)).map (Prod.map (fun x => (R i)⁻¹ • (x - C i))
        (fun x => (R i)⁻¹ • (x - C i))) := fun i => by
    rw [edgeList, edgeList, ← List.map_rotate, List.zip_map]
  refine ⟨h.lt_pi, h.breaks, fun i => ⟨(h.pl i).1, fun a b hab hf x hx => ?_⟩,
    fun i t => by simp only [h.periodic i t], fun i e hmem => ?_, fun i a b hg => ?_,
    fun i a b ha hb hab => h.inj_breaks i a b ha hb ?_⟩
  · simp only [(h.pl i).2 a b hab hf x hx]
    module
  · rw [he, List.mem_map] at hmem
    obtain ⟨f, hf, rfl⟩ := hmem
    obtain ⟨a, b, hg, h1, h2⟩ := h.edge_mem i f hf
    exact ⟨a, b, hg, by simp [h1], by simp [h2]⟩
  · rw [he]
    exact List.mem_map.2 ⟨_, h.mem_edge i a b hg, rfl⟩
  · exact sub_left_injective (smul_right_injective _ (inv_ne_zero (hR i).ne') hab)

/-- A curve that advances at a rate along every direction of a path moves in these directions. -/
private theorem dirNear_self {g : ℝ → R3} (hg : Differentiable ℝ g) {ρ : ℝ} (hρ : 0 < ρ) :
    DirNear g g ρ := by
  intro x w m hm hmono
  refine hm.trans_le ?_
  have hd : HasDerivAt (fun y => ⟪g y, w⟫_ℝ) ⟪deriv g x, w⟫_ℝ x := by
    simpa using (hg x).hasDerivAt.inner ℝ (hasDerivAt_const x w)
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' (s := Ioi x) (lt_irrefl x)).1
    hd.hasDerivWithinAt) ?_
  filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right x hρ)] with y hy
  rw [slope_def_field, le_div_iff₀ (sub_pos.2 hy.1), ← inner_sub_left]
  exact hmono x y (by linarith) hy.1.le hy.2.le

/-- Advancing in some direction on short intervals is not changed by placing the unit. -/
private theorem locDir_placeAt {q : ℝ → R3} {δ δ' : ℝ} (h : LocDir q δ) (hδ : δ' ≤ δ) (C : R3)
    {R : ℝ} (hR : 0 < R) : LocDir (fun t => placeAt C R (q t)) δ' := by
  intro s
  obtain ⟨w, m, hm, hmono⟩ := h s
  refine ⟨w, R * m, mul_pos hR hm, fun a b ha hab hb => ?_⟩
  have := mul_le_mul_of_nonneg_left (hmono a b ha hab (hb.trans (by linarith))) hR.le
  simp only [placeAt]
  rw [add_sub_add_left_eq_sub, ← smul_sub, real_inner_smul_left, mul_assoc]
  exact this

/-- **Squares are round circles**: a link in the class of squares inscribed in horizontal circles
at different heights is isotopic to the circles. -/
theorem isotopicB_of_isRoundedBy_squares {C : Fin n → R3} {R : Fin n → ℝ} (hR : ∀ i, 0 < R i)
    (hz : ∀ i j, C i 2 = C j 2 → i = j) {P : PolyLink n}
    (hsq : ∀ i, P i = [circlePt 0, circlePt (π / 2), circlePt π, circlePt (3 * π / 2)].map
      fun x => C i + R i • x)
    {L : Link 𝓘(ℝ, R3) R3 n} (hL : IsRoundedBy P L) {M : Link 𝓘(ℝ, R3) R3 n}
    (hM : ∀ i t, M i t = C i + R i • xyCircle 0 t) : L.IsotopicB M := by
  obtain ⟨B, γ, q, hq, hN⟩ := hL
  set q₁ : Fin n → ℝ → R3 := fun i t => (R i)⁻¹ • (q i t - C i) with hq₁def
  have hq₁ := realises_unit hq C hR
  have hback : ∀ i t, placeAt (C i) (R i) (q₁ i t) = q i t := fun i t => by
    simp only [hq₁def, placeAt, smul_inv_smul₀ (hR i).ne', add_sub_cancel]
  have hunit : ∀ i, (P i).map (fun x => (R i)⁻¹ • (x - C i)) =
      [circlePt 0, circlePt (π / 2), circlePt π, circlePt (3 * π / 2)] := fun i => by
    simp [hsq i, add_sub_cancel_left, inv_smul_smul₀ (hR i).ne']
  choose θ hθs hθd hθp δ hδ hθ using fun i => hq₁.exists_round_square (hunit i)
  obtain ⟨δ', hδ', hδle⟩ := exists_pos_forall_le_of_finite δ hδ
  set p : Fin n → ℝ → R3 := fun i t => placeAt (C i) (R i) (circlePt (θ i t)) with hpdef
  have hcp : ∀ i, Continuous (p i) := fun i => by
    have := (hθs i).continuous
    simp only [hpdef, placeAt, circlePt]
    fun_prop
  have hperp : ∀ i, Function.Periodic (p i) (2 * π) := fun i t => by
    simp [hpdef, hθp i t, circlePt]
  have hG : ∀ (a : ℝ) i t, (1 - a) • q i t + a • p i t =
      placeAt (C i) (R i) ((1 - a) • q₁ i t + a • circlePt (θ i t)) := fun a i t => by
    rw [← hback i t, hpdef, placeAt_comb]
  have hNp : NearIso p L := by
    refine hN.of_segment (fun i => hq.continuous i) hcp hq.periodic hperp hδ'
      (fun a ha i j s t he => ?_) fun a ha i => ?_
    · rw [hG, hG] at he
      have h2 := congrArg (fun x : R3 => x 2) he
      simp only [hq₁def, placeAt, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2
      have z1 := ((hθ i a ha).2.1 s).1
      have z2 := ((hθ j a ha).2.1 t).1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at z1 z2
      rw [z1, z2, mul_zero, mul_zero, add_zero, add_zero] at h2
      obtain rfl := hz i j h2
      exact ⟨rfl, (hθ i a ha).2.2 s t
        (smul_right_injective _ (hR i).ne' (add_left_cancel he))⟩
    · simp only [hG]
      exact locDir_placeAt (hθ i a ha).1 (hδle i) _ (hR i)
  obtain ⟨ρ, hρ, ε, hε, H⟩ := hNp
  set M' := M.reparam θ hθs hθd hθp
  have hM' : (M' : Fin n → ℝ → R3) = p := by
    funext i t
    show M.reparam θ hθs hθd hθp i t = p i t
    rw [Link.reparam_apply, hM, hpdef]
    simp [placeAt, xyCircle, circlePt]
  refine (H M' ⟨fun i t => by simp [hM', hε.le], fun i => ?_⟩).symm.trans
    (M.isotopic_reparam θ hθs hθd hθp).symm
  rw [hM']
  have hd : Differentiable ℝ (p i) := hM' ▸ (M'.contDiff i).differentiable (by simp)
  exact dirNear_self hd hρ

end FarFloer.HaydenSundberg

end
