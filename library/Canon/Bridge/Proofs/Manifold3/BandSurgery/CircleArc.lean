/-
Arcs in circles and the arcs that complete them to the circle.
-/
import Canon.Other.Proofs.Lemmas.Topology.CircleMapLoop
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.IntermediateValue

/-!
# The complement of an arc in a circle

An arc in an embedded circle is completed to the circle by a second arc, and the circle is
null-homotopic after a map exactly when the loop of the two arcs is. A map to the circle with
lifts along the two arcs that agree at both ends is null on this loop.

## Main results

* `Canon.exists_returnArc`
* `Canon.homotopic_refl_map_of_lifts`
-/

noncomputable section

open Set Function Topology
open scoped unitInterval Real

namespace Canon

universe u

variable {X : Type*} [TopologicalSpace X]

/-- An arc in a circle is completed by an arc to a loop that is null after a map exactly when the
circle is. -/
theorem exists_returnArc {X : Type u} [TopologicalSpace X] [T2Space X] (c : C(Circle, X)) (hc : Injective c) {a b : X}
    (p : Path a b) (hp : Injective p) (hpc : range p ⊆ range c) :
    ∃ β : Path b a, Injective β ∧ range β ⊆ range c ∧ range c ⊆ range p ∪ range β ∧
      (∀ s, β s ∈ range p → s = 0 ∨ s = 1) ∧
      ∀ {Z : Type u} [TopologicalSpace Z] (j : C(X, Z)), (j.comp c).Nullhomotopic ↔
        ((p.trans β).map j.continuous).Homotopic (Path.refl (j a)) := by
  have hce : IsEmbedding c := (c.continuous.isClosedEmbedding hc).isEmbedding
  let e := hce.toHomeomorph
  let τ : C(I, Circle) := ⟨fun t => e.symm ⟨p t, hpc ⟨t, rfl⟩⟩, by fun_prop⟩
  have hτ : ∀ t, c (τ t) = p t := fun t => congrArg Subtype.val (e.apply_symm_apply _)
  obtain ⟨a₀, ha₀⟩ : ∃ r, Circle.exp r = τ 0 := ⟨_, Circle.exp_arg _⟩
  let l : C(I, ℝ) := Circle.isCoveringMap_exp.liftPath τ a₀ ha₀.symm
  have hl : ∀ t, Circle.exp (l t) = τ t := fun t =>
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts τ a₀ ha₀.symm) t
  have hl0 : l 0 = a₀ := Circle.isCoveringMap_exp.liftPath_zero τ a₀ ha₀.symm
  have hli : Injective l := fun s t h => hp (by rw [← hτ, ← hτ, ← hl, ← hl, h])
  -- oriented along the arc
  obtain ⟨ε, hε, hmono⟩ : ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ StrictMono fun t => ε * (l t - a₀) := by
    rcases l.continuous.strictMono_of_inj_boundedOrder' hli with h | h
    · exact ⟨1, .inl rfl, fun s t hst => by simpa using h hst⟩
    · exact ⟨-1, .inr rfl, fun s t hst => by simpa using h hst⟩
  let m : C(I, ℝ) := ⟨fun t => ε * (l t - a₀), by fun_prop⟩
  let h : C(Circle, Circle) := ⟨fun z => Circle.exp a₀ * if ε = 1 then z else z⁻¹, by
    rcases hε with rfl | rfl <;> norm_num <;> fun_prop⟩
  have hh : ∀ r, h (Circle.exp r) = Circle.exp (a₀ + ε * r) := fun r => by
    rcases hε with rfl | rfl <;> norm_num [h, Circle.exp_add, Circle.exp_neg, Circle.exp_sub, div_eq_mul_inv, sub_eq_add_neg]
  have hhi : Bijective h := by
    rcases hε with rfl | rfl
    · simpa [h] using (Equiv.mulLeft (Circle.exp a₀)).bijective
    · have : (h : Circle → Circle) = fun z => Circle.exp a₀ * z⁻¹ := by
        funext z; simp [h]; norm_num
      rw [this]
      exact ((Equiv.inv Circle).trans (Equiv.mulLeft (Circle.exp a₀))).bijective
  let Λ : C(ℝ, X) := ⟨fun r => c (h (Circle.exp r)), by fun_prop⟩
  have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hΛm : ∀ t, Λ (m t) = p t := fun t => by
    show c (h (Circle.exp (ε * (l t - a₀)))) = _
    rw [hh, show a₀ + ε * (ε * (l t - a₀)) = l t by rw [← mul_assoc, hεε]; ring, hl, hτ]
  have hΛ : ∀ r r', Λ r = Λ r' → |r - r'| < 2 * π → r = r' := fun r r' hr hlt => by
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (hhi.1 (hc hr))
    rw [abs_lt] at hlt
    have h1 : (k : ℝ) < 1 ∧ -1 < (k : ℝ) := by
      constructor <;> nlinarith [Real.pi_pos]
    obtain rfl : k = 0 := by
      have := h1.1; have := h1.2; norm_cast at *; omega
    simpa using hk
  have hΛper : Λ (2 * π) = Λ 0 := congrArg (c ∘ h) (by simp)
  have hm0 : m 0 = 0 := show ε * (l 0 - a₀) = 0 by rw [hl0, sub_self, mul_zero]
  set L := m 1 with hLdef
  have hmL : ∀ t, m t ∈ Icc 0 L := fun t =>
    ⟨hm0 ▸ hmono.monotone t.2.1, hmono.monotone (show t ≤ 1 from t.2.2)⟩
  have hL0 : 0 < L := hm0 ▸ hmono (show (0 : I) < 1 from zero_lt_one)
  have hL : L < 2 * π := by
    by_contra! hge
    obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) 1 m.continuous
      (show 2 * π ∈ Icc (m 0) (m 1) from ⟨hm0 ▸ by positivity, hge⟩)
    have : p t = p 0 := by rw [← hΛm, ← hΛm, ht, hm0, hΛper]
    rw [hp this, hm0] at ht
    linarith [Real.pi_pos]
  have ha : Λ 0 = a := by rw [← hm0, hΛm, p.source]
  have hb : Λ L = b := by rw [hLdef, hΛm, p.target]
  let g : Path L (2 * π) := Path.segment L (2 * π)
  have hg : ∀ s : I, g s ∈ Icc L (2 * π) ∧ g s = L + s * (2 * π - L) := fun s => by
    have e : g s = L + s * (2 * π - L) := by
      show AffineMap.lineMap L (2 * π) (s : ℝ) = _
      simp [AffineMap.lineMap_apply_ring']
      ring
    refine ⟨?_, e⟩
    rw [e]
    constructor <;> nlinarith [s.2.1, s.2.2]
  let β : Path b a := (g.map Λ.continuous).cast hb.symm (ha.symm.trans hΛper.symm)
  have hβ : ∀ s, β s = Λ (g s) := fun s => rfl
  have hβc : range β ⊆ range c := range_subset_iff.2 fun s => ⟨_, (hβ s).symm⟩
  have hcov : range c ⊆ range p ∪ range β := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, rfl⟩ := hhi.2 z
    obtain ⟨r, rfl⟩ : ∃ r, Circle.exp r = w := ⟨_, Circle.exp_arg _⟩
    set r' := toIcoMod Real.two_pi_pos 0 r
    have hr : c (h (Circle.exp r)) = Λ r' := congrArg (c ∘ h) (Circle.exp_eq_exp.2
      ⟨toIcoDiv Real.two_pi_pos 0 r, by
        rw [← zsmul_eq_mul]; exact (toIcoMod_add_toIcoDiv_zsmul _ _ _).symm⟩)
    obtain ⟨h0, h1⟩ := toIcoMod_mem_Ico Real.two_pi_pos 0 r
    rw [hr]
    rcases le_or_gt r' L with hle | hgt
    · obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) 1 m.continuous
        (show r' ∈ Icc (m 0) (m 1) from ⟨hm0 ▸ h0, hle⟩)
      exact .inl ⟨t, by rw [← hΛm, ht]⟩
    · refine .inr ⟨⟨(r' - L) / (2 * π - L), div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
      rw [hβ, (hg _).2]
      refine congrArg Λ ?_
      show L + (r' - L) / (2 * π - L) * (2 * π - L) = r'
      rw [div_mul_cancel₀ _ (by linarith : 2 * π - L ≠ 0)]
      ring
  refine ⟨β, fun s t hst => ?_, hβc, hcov, fun s ⟨t, ht⟩ => ?_, fun {Z} _ j => ?_⟩
  · obtain ⟨⟨h1, h2⟩, es⟩ := hg s
    obtain ⟨⟨h3, h4⟩, et⟩ := hg t
    have := hΛ _ _ hst (abs_lt.2 ⟨by linarith, by linarith⟩)
    rw [es, et] at this
    exact Subtype.ext (mul_right_cancel₀ (show 2 * π - L ≠ 0 by linarith) (by linarith))
  · rw [hβ, ← hΛm] at ht
    obtain ⟨⟨h1, h2⟩, es⟩ := hg s
    obtain ⟨h3, h4⟩ := hmL t
    have hne : (2 * π - L) ≠ 0 := by linarith
    rcases h3.eq_or_lt with h0 | h0
    · rcases h2.eq_or_lt with h5 | h5
      · rw [es] at h5
        exact .inr (Subtype.ext (mul_right_cancel₀ hne (by rw [Icc.coe_one]; linarith)))
      · have := hΛ _ _ ht (abs_lt.2 ⟨by linarith, by linarith⟩)
        linarith
    · have := hΛ _ _ ht (abs_lt.2 ⟨by linarith, by linarith⟩)
      have hs0 : g s = L := by linarith
      rw [es] at hs0
      exact .inl (Subtype.ext (mul_right_cancel₀ hne (by rw [Icc.coe_zero]; linarith)))
  -- the loop is the turn of the circle
  let κ : C(Circle, Z) := (j.comp c).comp h
  let P : Path (j a) (j a) :=
    { toFun := fun t => κ (Circle.exp (2 * π * t))
      source' := by rw [← ha]; simp [κ, Λ]
      target' := by rw [← ha]; simp [κ, Λ] }
  have hP : P.circleCurve = κ := ContinuousMap.ext fun z => by
    obtain ⟨t, rfl⟩ := surjective_exp_two_pi z
    exact P.circleCurve_exp t
  have hloop : ((p.trans β).map j.continuous).Homotopic P := by
    let mp : Path (0 : ℝ) L := { toContinuousMap := m, source' := hm0, target' := rfl }
    let full : Path (0 : ℝ) (2 * π) :=
      { toFun := fun t => 2 * π * t
        source' := by simp
        target' := by simp }
    have : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible ℝ
    have H := ((SimplyConnectedSpace.paths_homotopic (mp.trans g) full).map
      (⟨fun r => j (Λ r), by fun_prop⟩ : C(ℝ, Z))).pathCast (x₂ := j a) (x₃ := j a)
        (congrArg j ha.symm) (congrArg j (ha.symm.trans hΛper.symm))
    convert H using 1
    · refine Path.ext (funext fun t => ?_)
      simp only [Path.map_coe, comp_apply, Path.cast_coe, Path.trans_apply, ContinuousMap.coe_mk]
      split_ifs with ht
      · exact congrArg j (hΛm _).symm
      · rfl
    · exact Path.ext (funext fun t => rfl)
  have hiff : (j.comp c).Nullhomotopic ↔ P.Homotopic (Path.refl _) := by
    let H := (Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h hhi) h.continuous)
    constructor
    · intro hn
      exact homotopic_refl_of_nullhomotopic_circleCurve (hP ▸ hn.comp_left h)
    · intro hn
      have h1 := homotopic_circleCurve hn
      rw [hP, show (Path.refl (j a)).circleCurve = ContinuousMap.const Circle (j a) from
        ContinuousMap.ext fun z => by
          obtain ⟨t, rfl⟩ := surjective_exp_two_pi z
          exact Path.circleCurve_exp _ t] at h1
      have := ContinuousMap.Nullhomotopic.comp_left (⟨_, h1⟩ : κ.Nullhomotopic) (H.symm : C(Circle, Circle))
      rwa [show κ.comp (H.symm : C(Circle, Circle)) = j.comp c from ContinuousMap.ext fun z =>
        congrArg (fun w => j (c w)) (H.apply_symm_apply z)] at this
  rw [hiff]
  exact ⟨fun h' => hloop.trans h', fun h' => hloop.symm.trans h'⟩

/-- A map to the circle with lifts along two arcs that agree at both ends is null on their
loop. -/
theorem homotopic_refl_map_of_lifts {a b : X} (p : Path a b) (β : Path b a) (f : C(X, Circle))
    (gp gb : C(I, ℝ)) (hgp : ∀ t, Circle.exp (gp t) = f (p t))
    (hgb : ∀ t, Circle.exp (gb t) = f (β t)) (h1 : gp 1 = gb 0) (h0 : gb 1 = gp 0) :
    ((p.trans β).map f.continuous).Homotopic (Path.refl (f a)) := by
  let P : Path (gp 0) (gp 1) := { toContinuousMap := gp, source' := rfl, target' := rfl }
  let Q : Path (gp 1) (gp 0) := { toContinuousMap := gb, source' := h1.symm, target' := h0 }
  have : SimplyConnectedSpace ℝ := SimplyConnectedSpace.ofContractible ℝ
  have hfa : f a = Circle.exp (gp 0) := by rw [hgp, p.source]
  have H := ((SimplyConnectedSpace.paths_homotopic (P.trans Q) (Path.refl _)).map
    (⟨Circle.exp, Circle.exp.continuous⟩ : C(ℝ, Circle))).pathCast hfa hfa
  convert H using 1
  · refine Path.ext (funext fun t => ?_)
    simp only [Path.map_coe, comp_apply, Path.cast_coe, Path.trans_apply, ContinuousMap.coe_mk]
    split_ifs with ht
    · exact (hgp _).symm
    · exact (hgb _).symm
  · exact Path.ext (funext fun t => hfa)

end Canon

end
