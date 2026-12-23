/-
Affine selections on convex pieces of the plane use only maps that are used on open sets.
-/
import Canon.Lemmas.PL.AffineGerm
import Canon.PL.Orientable
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Order.IntermediateValue

/-!
# Selections among affine maps

A continuous selection among finitely many affine maps on a convex set with interior is at every
point one of those maps that equal it on an open subset.  For a map with a contracting difference
from the identity these maps have positive determinant.

## Main results

* `BordismPresentation.StringNets.exists_open_eqOn`: an open set on which one map is used.
* `BordismPresentation.StringNets.exists_eq_of_selection`: the maps used at a point.
* `BordismPresentation.StringNets.exists_pos_selection`: positive selections on closures.
* `BordismPresentation.StringNets.det_id_add_pos`: the determinant near the identity.
-/

namespace BordismPresentation.StringNets

open Set Filter Topology

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A continuous selection on a nonempty open set is one of its maps on a nonempty open subset. -/
theorem exists_open_eqOn {f : ℂ → W} : ∀ (A : Finset (ℂ →ᵃ[ℝ] W)) {V : Set ℂ}, IsOpen V →
    V.Nonempty → ContinuousOn f V → (∀ z ∈ V, ∃ a ∈ A, f z = a z) →
    ∃ a ∈ A, ∃ V' ⊆ V, IsOpen V' ∧ V'.Nonempty ∧ ∀ z ∈ V', f z = a z := by
  classical
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro V _ hne _ h
    obtain ⟨z, hz⟩ := hne
    obtain ⟨a, ha, -⟩ := h z hz
    exact absurd ha (Finset.notMem_empty a)
  | @insert a B _ ih =>
    intro V hV hne hc h
    by_cases hall : ∀ z ∈ V, f z = a z
    · exact ⟨a, Finset.mem_insert_self a B, V, Subset.rfl, hV, hne, hall⟩
    push Not at hall
    obtain ⟨z₀, hz₀, hne₀⟩ := hall
    have hV' : IsOpen (V ∩ (fun z => f z - a z) ⁻¹' {0}ᶜ) :=
      (hc.sub a.continuous_of_finiteDimensional.continuousOn).isOpen_inter_preimage hV
        isClosed_singleton.isOpen_compl
    obtain ⟨b, hb, V', hV'V, hV'o, hV'ne, hV'eq⟩ := ih hV' ⟨z₀, hz₀, sub_ne_zero.2 hne₀⟩
      (hc.mono inter_subset_left) fun z hz => by
        obtain ⟨b, hb, e⟩ := h z hz.1
        rcases Finset.mem_insert.1 hb with rfl | hb
        · exact absurd (sub_eq_zero.2 e) hz.2
        · exact ⟨b, hb, e⟩
    exact ⟨b, Finset.mem_insert_of_mem hb, V', hV'V.trans inter_subset_left, hV'o, hV'ne, hV'eq⟩

/-- **The maps used at a point**: near any point of a convex set with interior, a continuous
selection takes the value of a map which it equals on an open subset. -/
theorem exists_eq_of_selection {f : ℂ → W} {Q O : Set ℂ} (A : Finset (ℂ →ᵃ[ℝ] W))
    (hQ : Convex ℝ Q) (hQi : (interior Q).Nonempty) (hO : IsOpen O)
    (hc : ContinuousOn f (Q ∩ O)) (hA : ∀ z ∈ Q ∩ O, ∃ a ∈ A, f z = a z) {y : ℂ}
    (hy : y ∈ Q ∩ O) :
    ∃ a ∈ A, f y = a y ∧
      ∃ V ⊆ interior Q ∩ O, IsOpen V ∧ V.Nonempty ∧ ∀ z ∈ V, f z = a z := by
  classical
  have hnear : ∀ᶠ z in 𝓝[Q ∩ O] y, ∀ a ∈ A, f y ≠ a y → f z ≠ a z := by
    rw [Finset.eventually_all]
    intro a _
    by_cases ha : f y = a y
    · exact Eventually.of_forall fun _ h => absurd ha h
    · filter_upwards
        [((hc y hy).sub a.continuous_of_finiteDimensional.continuousWithinAt).eventually
        (isClosed_singleton.isOpen_compl.mem_nhds (sub_ne_zero.2 ha))] with z hz _
      exact fun e => hz (sub_eq_zero.2 e)
  obtain ⟨N, hN, hyN, hNsub⟩ : ∃ N, IsOpen N ∧ y ∈ N ∧
      ∀ z ∈ N ∩ (Q ∩ O), ∀ a ∈ A, f y ≠ a y → f z ≠ a z := by
    obtain ⟨N, hN, hyN, hsub⟩ := mem_nhdsWithin.1 hnear
    exact ⟨N, hN, hyN, hsub⟩
  have hcl : y ∈ closure (interior Q) := by
    rw [hQ.closure_interior_eq_closure_of_nonempty_interior hQi]
    exact subset_closure hy.1
  obtain ⟨z, hzN, hzQ⟩ : ((N ∩ O) ∩ interior Q).Nonempty :=
    mem_closure_iff.1 hcl _ (hN.inter hO) ⟨hyN, hy.2⟩
  have hsub : N ∩ O ∩ interior Q ⊆ Q ∩ O := fun w hw => ⟨interior_subset hw.2, hw.1.2⟩
  obtain ⟨a, ha, V, hV, hVo, hVne, hVeq⟩ := exists_open_eqOn A
    ((hN.inter hO).inter isOpen_interior) ⟨z, hzN, hzQ⟩ (hc.mono hsub) fun w hw => hA w (hsub hw)
  refine ⟨a, ha, ?_, V, fun w hw => ⟨(hV hw).2, (hV hw).1.2⟩, hVo, hVne, hVeq⟩
  by_contra hne
  obtain ⟨w, hw⟩ := hVne
  exact hNsub w ⟨(hV hw).1.1, hsub (hV hw)⟩ a ha hne (hVeq w hw)

/-- An affine map with a contracting difference from the identity on an open set has a linear part
with a contracting difference from the identity. -/
theorem linear_sub_le {a : ℂ →ᵃ[ℝ] ℂ} {V : Set ℂ} (hV : IsOpen V) (hne : V.Nonempty) {c : ℝ}
    (h : ∀ x ∈ V, ∀ y ∈ V, ‖(a x - x) - (a y - y)‖ ≤ c * ‖x - y‖) (v : ℂ) :
    ‖a.linear v - v‖ ≤ c * ‖v‖ := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV x hx
  obtain ⟨t, ht, htv⟩ : ∃ t : ℝ, 0 < t ∧ t * ‖v‖ < r :=
    ⟨r / (‖v‖ + 1), by positivity, by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [norm_nonneg v]⟩
  have hy : x + t • v ∈ V :=
    hball (by simpa [dist_eq_norm, norm_smul, abs_of_pos ht] using htv)
  have := h _ hy x hx
  have e : a (x + t • v) = a.linear (t • v) + a x := by
    rw [add_comm x (t • v)]; exact a.map_vadd x (t • v)
  rw [add_sub_cancel_left, e, map_smul] at this
  rw [show t • a.linear v + a x - (x + t • v) - (a x - x) = t • (a.linear v - v) by
    rw [smul_sub]; abel, norm_smul, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at this
  exact le_of_mul_le_mul_left (by linarith) ht

/-- A linear map with a difference from the identity of norm less than `1` has positive
determinant. -/
theorem det_id_add_pos {L : ℂ →ₗ[ℝ] ℂ} {c : ℝ} (hc : c < 1)
    (h : ∀ v, ‖L v - v‖ ≤ c * ‖v‖) : 0 < LinearMap.det L := by
  have hne : ∀ s ∈ Icc (0 : ℝ) 1,
      LinearMap.det ((1 - s) • LinearMap.id + s • L) ≠ 0 := by
    intro s hs hdet
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero hdet).ne'
    simp only [LinearMap.mem_ker, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply] at hv
    have hvv : v = -(s • (L v - v)) := by
      rw [smul_sub, neg_sub, eq_comm, ← sub_eq_zero]
      linear_combination (norm := module) (-1 : ℝ) • hv
    have h1 : ‖v‖ ≤ s * (c * ‖v‖) := by
      calc ‖v‖ = ‖-(s • (L v - v))‖ := by rw [← hvv]
        _ = s * ‖L v - v‖ := by rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
        _ ≤ s * (c * ‖v‖) := mul_le_mul_of_nonneg_left (h v) hs.1
    have hvp : 0 < ‖v‖ := norm_pos_iff.2 hv0
    rcases le_total c 0 with hc0 | hc0
    · have : c * ‖v‖ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc0 hvp.le
      nlinarith [hs.1]
    · nlinarith [hs.2, mul_le_mul_of_nonneg_right hs.2 (mul_nonneg hc0 hvp.le)]
  have hcont : Continuous fun s : ℝ => LinearMap.det ((1 - s) • LinearMap.id + s • L) := by
    simp_rw [← LinearMap.det_toMatrix Complex.basisOneI, map_add, map_smul]
    fun_prop
  by_contra hn
  obtain ⟨s, hs, e⟩ := intermediate_value_Icc' zero_le_one hcont.continuousOn
    (show (0 : ℝ) ∈ Icc (LinearMap.det ((1 - (1 : ℝ)) • LinearMap.id + (1 : ℝ) • L))
      (LinearMap.det ((1 - (0 : ℝ)) • LinearMap.id + (0 : ℝ) • L)) from
      ⟨by simpa using not_lt.1 hn, by simp⟩)
  exact hne s hs e

/-- An affine map of the plane of positive determinant has an inverse of positive determinant. -/
theorem exists_affine_inverse {a : ℂ →ᵃ[ℝ] ℂ} (ha : 0 < LinearMap.det a.linear) :
    ∃ b : ℂ →ᵃ[ℝ] ℂ, (∀ z, b (a z) = z) ∧ 0 < LinearMap.det b.linear := by
  obtain ⟨L, hL⟩ := (LinearMap.isUnit_iff_isUnit_det a.linear |>.2
    (isUnit_iff_ne_zero.2 ha.ne')).exists_left_inv
  have hL' : ∀ z, L (a.linear z) = z := fun z => LinearMap.congr_fun hL z
  let b := L.toAffineMap.comp (AffineMap.id ℝ ℂ - AffineMap.const ℝ ℂ (a 0))
  have hb : b.linear.comp a.linear = LinearMap.id := LinearMap.ext fun z => by simp [b, hL']
  refine ⟨b, fun z => ?_, (pos_iff_pos_of_mul_pos ?_).2 ha⟩
  · simp only [b, AffineMap.coe_comp, Function.comp_apply, AffineMap.coe_sub, Pi.sub_apply,
      AffineMap.coe_const, AffineMap.id_apply, LinearMap.coe_toAffineMap, Function.const_apply]
    rw [show a z - a 0 = a.linear z by
      rw [← vsub_eq_sub, ← a.linearMap_vsub, vsub_eq_sub, sub_zero], hL']
  · rw [← LinearMap.det_comp, hb, LinearMap.det_id]
    exact one_pos

/-- A selection positive on a dense open part uses only affine maps of positive determinant. -/
theorem exists_pos_selection {K O : Set ℂ} (hO : IsOpen O) (hOK : O ⊆ K) (hKO : K ⊆ closure O)
    {g : ℂ → ℂ} (hg : ContinuousOn g K) {A : Finset (ℂ →ᵃ[ℝ] ℂ)}
    (hsel : ∀ z ∈ K, ∃ a ∈ A, g z = a z)
    (hpos : ∀ z ∈ O, PL.IsSignedAffineSelectionAt 1 (id : ℂ → ℂ) g z) {z : ℂ} (hz : z ∈ K) :
    ∃ a ∈ A, 0 < LinearMap.det a.linear ∧ g z = a z := by
  classical
  by_contra hne
  push Not at hne
  have hev : ∀ᶠ v in 𝓝[K] z, ∀ a ∈ A, 0 < LinearMap.det a.linear → g v ≠ a v := by
    refine (eventually_all_finset A).2 fun a ha => ?_
    by_cases hdet : 0 < LinearMap.det a.linear
    · filter_upwards [((hg z hz).sub
        a.continuous_of_finiteDimensional.continuousWithinAt).eventually_ne
          (sub_ne_zero.2 (hne a ha hdet))] with v hv _
      exact sub_ne_zero.1 hv
    · exact Eventually.of_forall fun v h => absurd h hdet
  obtain ⟨W, hW, hzW, hWK⟩ := mem_nhdsWithin.1 hev
  obtain ⟨v, hvW, hvO⟩ := mem_closure_iff.1 (hKO hz) W hW hzW
  obtain ⟨u, hu, B, hB, hBu⟩ := hpos v hvO
  obtain ⟨U, hU, hUo, hvU⟩ := mem_nhds_iff.1 hu
  obtain ⟨x, ⟨hxW, hxO, hxU⟩, hx⟩ :=
    (PL.isOpen_and_dense_setOf_forall_eq_imp_eq (A ∪ B)).2.inter_open_nonempty (W ∩ (O ∩ U))
      (hW.inter (hO.inter hUo)) ⟨v, hvW, hvO, hvU⟩
  obtain ⟨a, ha, e⟩ := hsel x (hOK hxO)
  obtain ⟨b, hb, e'⟩ := hBu x (hU hxU)
  obtain rfl : a = b := hx a (Finset.mem_union_left _ ha) b (Finset.mem_union_right _ hb)
    (e.symm.trans e')
  exact hWK ⟨hxW, hOK hxO⟩ a ha (by simpa using hB a hb) e

end BordismPresentation.StringNets
