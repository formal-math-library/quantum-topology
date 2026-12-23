/-
Isotopies which move one level of a cylinder in a surface to another one.
-/
import Canon.Lemmas.BordismPresentation.Markings.Nerve.Parallel
import Canon.Surface.MappingClassGroup

/-!
# Moves along a band

An isotopy of a space with compact support extends by the identity along an open embedding.  So one
level of an embedded cylinder is carried to any other level, with any given point going to any
other, by an isotopy which moves only points near the band between them.

## Main results

* `AdditionalLemmas.Lego.exists_isotopic_extend`: extension of isotopies.
* `AdditionalLemmas.Lego.exists_bandMove`: moves along a band.
-/

open Set Function Topology
open Homeomorph (IsotopicThrough fixing isotopicThrough_iff)
open BordismPresentation.Markings (levelMap exists_levelChange)

noncomputable section

namespace AdditionalLemmas.Lego

variable {A M : Type*} [TopologicalSpace A] [TopologicalSpace M] [T2Space M] {j : A → M} {K : Set A}

/-- A family of maps which are the identity outside a compact set extends by the identity along an
open embedding. -/
theorem continuous_extend (hj : IsOpenEmbedding j) (hK : IsCompact K) {T : Type*}
    [TopologicalSpace T] {k : T → A → A} (hk : Continuous fun p : T × A => k p.1 p.2)
    (hid : ∀ t, ∀ a ∉ K, k t a = a) :
    Continuous fun p : T × M => extend j (j ∘ k p.1) id p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
  by_cases hx : x ∈ range j
  · obtain ⟨a, rfl⟩ := hx
    have h := (IsOpenEmbedding.id (X := T)).prodMap hj
    refine (h.continuousAt_iff (x := (t, a))).1 ?_
    refine ((hj.continuous.comp hk).continuousAt).congr (.of_forall fun p => ?_)
    exact (hj.injective.extend_apply (j ∘ k p.1) id p.2).symm
  · refine continuousAt_snd.congr ?_
    have hx' : (t, x) ∈ (univ ×ˢ (j '' K)ᶜ : Set (T × M)) :=
      ⟨mem_univ t, fun h => hx (image_subset_range j K h)⟩
    have hop := (hK.image hj.continuous).isClosed.isOpen_compl
    filter_upwards [(isOpen_univ.prod hop).mem_nhds hx'] with p hp
    by_cases hr : p.2 ∈ range j
    · obtain ⟨a, ha⟩ := hr
      have hp' := hp.2
      rw [← ha] at hp' ⊢
      rw [hj.injective.extend_apply]
      exact congrArg j (hid p.1 a fun h => hp' (mem_image_of_mem j h)).symm
    · exact (extend_apply' (j ∘ k p.1) id _ hr).symm

/-- **Extension of isotopies.**  An isotopy which moves only points of a compact set extends along
an open embedding. -/
theorem exists_isotopic_extend (hj : IsOpenEmbedding j) (hK : IsCompact K) {u : A ≃ₜ A}
    (hu : IsotopicThrough (fixing Kᶜ) u 1) :
    ∃ e : M ≃ₜ M, IsotopicThrough (fixing (j '' K)ᶜ) e 1 ∧ ∀ a, e (j a) = j (u a) := by
  have hinv : ∀ k k' : A ≃ₜ A, (∀ a, k' (k a) = a) →
      ∀ x, extend j (j ∘ k') id (extend j (j ∘ k) id x) = x := by
    intro k k' h x
    by_cases hx : x ∈ range j
    · obtain ⟨a, rfl⟩ := hx
      rw [hj.injective.extend_apply, comp_apply, hj.injective.extend_apply, comp_apply, h]
    · rw [extend_apply' _ _ _ hx, id, extend_apply' _ _ _ hx, id]
  have hc : ∀ k : A ≃ₜ A, k ∈ fixing Kᶜ → Continuous (extend j (j ∘ k) id) := fun k hk =>
    (continuous_extend hj hK (T := Unit) (k := fun _ => k) (k.continuous.comp continuous_snd)
      fun _ a ha => hk a ha).comp (Continuous.prodMk_right ())
  let ex (k : A ≃ₜ A) (hk : k ∈ fixing Kᶜ) : M ≃ₜ M :=
    { toFun := extend j (j ∘ k) id
      invFun := extend j (j ∘ (k⁻¹ : A ≃ₜ A)) id
      left_inv := hinv k k⁻¹ k.symm_apply_apply
      right_inv := hinv k⁻¹ k k.apply_symm_apply
      continuous_toFun := hc k hk
      continuous_invFun := hc k⁻¹ (inv_mem hk) }
  have hex : ∀ k hk x, x ∉ j '' K → ex k hk x = x := fun k hk x hx => by
    show extend j (j ∘ k) id x = x
    by_cases hr : x ∈ range j
    · obtain ⟨a, rfl⟩ := hr
      rw [hj.injective.extend_apply, comp_apply, hk a fun h => hx (mem_image_of_mem j h)]
    · exact extend_apply' _ _ _ hr
  obtain ⟨F, h0, h1, hF⟩ := isotopicThrough_iff.1 hu
  choose k hk hkF using hF
  have hc' : Continuous fun p : unitInterval × M => extend j (j ∘ k p.1) id p.2 :=
    continuous_extend hj hK (F.continuous.congr fun p => (hkF p.1 p.2).symm) hk
  refine ⟨ex u hu.mem_left, isotopicThrough_iff.2 ⟨⟨_, hc'⟩, fun x => ?_, fun x => ?_,
    fun t => ⟨ex (k t) (hk t), fun x hx => hex _ (hk t) x hx, fun x => rfl⟩⟩,
    fun a => hj.injective.extend_apply _ _ _⟩
  · rw [ContinuousMap.coe_mk, show k 0 = u from Homeomorph.ext fun a => (hkF 0 a).trans (h0 a)]
    rfl
  · rw [ContinuousMap.coe_mk, show k 1 = 1 from Homeomorph.ext fun a => (hkF 1 a).trans (h1 a)]
    by_cases hr : x ∈ range j
    · obtain ⟨a, rfl⟩ := hr
      exact hj.injective.extend_apply _ _ _
    · exact extend_apply' _ _ _ hr

omit [T2Space M] in
/-- Changes of levels are isotopic to the identity. -/
theorem isotopicThrough_levelMap {τ : ℝ ≃ₜ ℝ} (hτ : StrictMono τ) {a b : ℝ}
    (hid : ∀ t, t ∉ Ioo a b → τ t = t) :
    IsotopicThrough (fixing (univ ×ˢ Icc a b : Set (Circle × ℝ))ᶜ) (levelMap τ) 1 := by
  have hmono : ∀ s : unitInterval, StrictMono fun t => t + (1 - (s : ℝ)) * (τ t - t) := by
    intro s x y hxy
    have h1 := hτ hxy
    obtain ⟨h0, h2⟩ := s.2
    show x + (1 - (s : ℝ)) * (τ x - x) < y + (1 - (s : ℝ)) * (τ y - y)
    rcases h0.eq_or_lt with h | h
    · rw [← h]
      linarith
    · nlinarith [mul_pos h (sub_pos.2 hxy), mul_nonneg (sub_nonneg.2 h2) (sub_pos.2 h1).le]
  have hsurj : ∀ s : unitInterval, Surjective fun t => t + (1 - (s : ℝ)) * (τ t - t) := by
    intro s
    have hc : Continuous fun t => t + (1 - (s : ℝ)) * (τ t - t) := by fun_prop
    refine hc.surjective ?_ ?_
    · refine Filter.tendsto_id.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop b] with t ht
      rw [hid t fun h => ht.not_gt h.2, sub_self, mul_zero, add_zero, id]
    · refine Filter.tendsto_id.congr' ?_
      filter_upwards [Filter.eventually_le_atBot a] with t ht
      rw [hid t fun h => ht.not_gt h.1, sub_self, mul_zero, add_zero, id]
  refine isotopicThrough_iff.2 ⟨⟨fun p => (p.2.1, p.2.2 + (1 - (p.1 : ℝ)) * (τ p.2.2 - p.2.2)),
    by fun_prop⟩, fun p => ?_, fun p => ?_, fun s => ⟨levelMap
      ((hmono s).orderIsoOfSurjective _ (hsurj s)).toHomeomorph, fun p hp => ?_, fun p => rfl⟩⟩
  · exact Prod.ext rfl (by simp [levelMap])
  · simp
  · refine Prod.ext rfl ?_
    show p.2 + (1 - (s : ℝ)) * (τ p.2 - p.2) = p.2
    rw [hid p.2 fun h => hp ⟨mem_univ _, Ioo_subset_Icc_self h⟩, sub_self, mul_zero, add_zero]

/-- The map of the cylinder which turns each level. -/
def turnLevels (c : C(ℝ, Circle)) : Circle × ℝ ≃ₜ Circle × ℝ where
  toFun p := (p.1 * c p.2, p.2)
  invFun p := (p.1 * (c p.2)⁻¹, p.2)
  left_inv p := by simp
  right_inv p := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Turns of the levels are isotopic to the identity. -/
theorem isotopicThrough_turnLevels {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hid : ∀ t, t ∉ Ioo a b → f t = 0) :
    IsotopicThrough (fixing (univ ×ˢ Icc a b : Set (Circle × ℝ))ᶜ)
      (turnLevels ⟨fun t => Circle.exp (f t), by fun_prop⟩) 1 := by
  refine isotopicThrough_iff.2 ⟨⟨fun p => (p.2.1 * Circle.exp ((1 - (p.1 : ℝ)) * f p.2.2), p.2.2),
    by fun_prop⟩, fun p => ?_, fun p => ?_, fun s => ⟨turnLevels
      ⟨fun t => Circle.exp ((1 - (s : ℝ)) * f t), by fun_prop⟩, fun p hp => ?_, fun p => rfl⟩⟩
  · simp [turnLevels]
  · simp
  · refine Prod.ext ?_ rfl
    show p.1 * Circle.exp ((1 - (s : ℝ)) * f p.2) = p.1
    rw [hid p.2 fun h => hp ⟨mem_univ _, Ioo_subset_Icc_self h⟩, mul_zero, Circle.exp_zero, mul_one]

/-- **Moves along a band.**  One level of a cylinder in a surface is carried to another one, and a
point of it to any point of the other, by an isotopy which moves only points of the band. -/
theorem exists_bandMove {φ : Circle × ℝ → M} (hφ : IsOpenEmbedding φ) {a b s t : ℝ}
    (hs : s ∈ Ioo a b) (ht : t ∈ Ioo a b) (z w : Circle) :
    ∃ e : M ≃ₜ M, IsotopicThrough (fixing (φ '' (univ ×ˢ Icc a b))ᶜ) e 1 ∧
      e '' (φ '' (univ ×ˢ {s})) = φ '' (univ ×ˢ {t}) ∧ e (φ (z, s)) = φ (w, t) := by
  obtain ⟨τ, hτ, rfl, hid⟩ := exists_levelChange hs ht
  obtain ⟨θ, hθ⟩ := Circle.exp_surjective (w / z)
  set f : ℝ → ℝ := fun x => θ * (max 0 (min (x - a) (b - x)) / min (τ s - a) (b - τ s))
  have hpos : 0 < min (τ s - a) (b - τ s) := lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2)
  have hf : Continuous f := by fun_prop
  have hf0 : ∀ x, x ∉ Ioo a b → f x = 0 := fun x hx => by
    have : min (x - a) (b - x) ≤ 0 := by
      by_contra! h
      exact hx ⟨sub_pos.1 (h.trans_le (min_le_left _ _)), sub_pos.1 (h.trans_le (min_le_right _ _))⟩
    simp [f, max_eq_left this]
  have hfs : f (τ s) = θ := by
    simp only [f]
    rw [max_eq_right hpos.le, div_self hpos.ne', mul_one]
  obtain ⟨e, he, heφ⟩ := exists_isotopic_extend hφ (isCompact_univ.prod isCompact_Icc)
    ((isotopicThrough_turnLevels hf hf0).mul_one (isotopicThrough_levelMap hτ hid))
  have hval : ∀ x, e (φ (x, s)) = φ (x * Circle.exp θ, τ s) := fun x => by
    rw [heφ]
    exact congrArg φ (Prod.ext (by simp [turnLevels, levelMap, hfs]) rfl)
  refine ⟨e, he, ?_, by rw [hval, hθ, mul_div_cancel]⟩
  have hlev : ∀ t, φ '' (univ ×ˢ {t}) = range fun y => φ (y, t) := fun t => by
    rw [prod_singleton, image_univ, ← range_comp]
    rfl
  have hcomp : e ∘ (fun y => φ (y, s)) = (fun y => φ (y, τ s)) ∘ Equiv.mulRight (Circle.exp θ) :=
    funext hval
  rw [hlev, hlev, ← range_comp, hcomp, (Equiv.mulRight (Circle.exp θ)).surjective.range_comp]

end AdditionalLemmas.Lego
