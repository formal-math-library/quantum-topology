/-
The carried map of a saddle is no proper multiple.
-/
import Canon.Bridge.Proofs.KhRTwo.Carried
import Canon.Bridge.Proofs.KhRTwo.Comparison
import Canon.Lemmas.FloerLinks.FlatMap.CircleInverse
import Canon.Lemmas.FloerLinks.MorseFlat.MovedSteps
import Canon.Lemmas.FoamCategories.KhRTwo.SaddleUnit

/-!
# The carried map of a saddle is no proper multiple

By its degree a flat step round a square is a saddle: the segments run back along two opposite
sides.  So its map of labelled states is no proper multiple, as in the resolution along the
orientations.

## Main results

* `KhRTwo.exists_flow_of_degree`: the degree of a step round a square tells where the segments run.
* `KhRTwo.isUnit_of_hasLevelStep`: its carried map is no proper multiple.
-/

noncomputable section

open FloerLinks FloerLinks.MorseFlat FoamCat FoamCat.KhRTwo GlFoam GlFoam.PlaneWeb
open Canon.LinkHomology

namespace KhRTwo

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- The flow of a web of thickness one between two points. -/
theorem netFlow_of_thickness_eq_one {Γ : PlaneWeb} (h : ∀ e, Γ.thickness e = 1) (p q : ℝ × ℝ) :
    Γ.netFlow p q = -1 ∨ Γ.netFlow p q = 0 ∨ Γ.netFlow p q = 1 := by
  by_cases h₁ : ∃ e, Γ.tail e = p ∧ Γ.head e = q
  · obtain ⟨e, ht, hh⟩ := h₁
    exact .inr (.inr (by rw [netFlow_eq ht hh, h, Nat.cast_one]))
  by_cases h₂ : ∃ e, Γ.tail e = q ∧ Γ.head e = p
  · obtain ⟨e, ht, hh⟩ := h₂
    refine .inl ?_
    rw [show Γ.netFlow p q = -Γ.netFlow q p by simp [netFlow], netFlow_eq ht hh, h, Nat.cast_one]
  · exact .inr (.inl (netFlow_eq_zero fun e => ⟨fun h => h₁ ⟨e, h⟩, fun h => h₂ ⟨e, h⟩⟩))

variable {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {P : Fin 4 → ℝ × ℝ} {C : ℝ × ℝ}

/-- A step round a square of degree one is a saddle. -/
theorem exists_flow_of_degree (h : IsFlatStep D D' U P C) {r : D.State} (hr : ∀ c, (r c : ℕ) = 0)
    (hd : ∑ i : Fin 4, legWeight 2 1 (edgeFlow D (P (i - 1)) (P i))
      (edgeFlow D (P i) (P (i + 1))) = 4) :
    ∃ k : Fin 4, ∀ j, edgeFlow D (P (k + j)) (P (k + j + 1)) = ![-1, 0, -1, 0] j := by
  obtain ⟨-, -, -, -, hDu, hDu'⟩ := h.disc
  obtain ⟨left, hc⟩ := h.exists_isCycleStep (h.sameOuter_state r)
  have hflow : ∀ j, edgeFlow D (P j) (P (j + 1)) = -1 ∨ edgeFlow D (P j) (P (j + 1)) = 0 :=
    fun j => by
      have h₁ := netFlow_of_thickness_eq_one (thickness_eq_one hDu hr) (P j) (P (j + 1))
      have h₂ := netFlow_of_thickness_eq_one (thickness_eq_one hDu' (r := h.state r)
        fun c => hr _) (P j) (P (j + 1))
      rw [hc.netFlow_side, h.netFlow_side r (h.corner_mem _)] at h₂
      rw [h.netFlow_side r (h.corner_mem _)] at h₁
      push_cast at h₂
      omega
  obtain ⟨f, hf⟩ : ∃ f : Fin 4 → ℤ, ∀ j, edgeFlow D (P j) (P (j + 1)) = f j := ⟨_, fun _ => rfl⟩
  have hf' : ∀ j, edgeFlow D (P (j - 1)) (P j) = f (j - 1) := fun j => by
    rw [← hf, sub_add_cancel]
  simp only [hf, hf'] at hd hflow ⊢
  rw [Fin.sum_univ_four] at hd
  change legWeight 2 1 (f 3) (f 0) + legWeight 2 1 (f 0) (f 1) + legWeight 2 1 (f 1) (f 2) +
    legWeight 2 1 (f 2) (f 3) = 4 at hd
  have h₀ : f 0 = -1 ∧ f 1 = 0 ∧ f 2 = -1 ∧ f 3 = 0 ∨ f 0 = 0 ∧ f 1 = -1 ∧ f 2 = 0 ∧ f 3 = -1 := by
    rcases hflow 0 with h₀ | h₀ <;> rcases hflow 1 with h₁ | h₁ <;>
      rcases hflow 2 with h₂ | h₂ <;> rcases hflow 3 with h₃ | h₃ <;>
      simp [h₀, h₁, h₂, h₃, legWeight] at hd ⊢
  rcases h₀ with ⟨h₀, h₁, h₂, h₃⟩ | ⟨h₀, h₁, h₂, h₃⟩
  · exact ⟨0, fun j => by fin_cases j <;> simpa⟩
  · exact ⟨1, fun j => by fin_cases j <;> simpa⟩

/-- **The carried map of a saddle is no proper multiple.** -/
theorem isUnit_of_hasLevelStep {X Y : DrawnLink} {φ : ∀ i, X.diagram.Chain 2 ℤ i →+ MirrorChains X}
    {φ' : ∀ i, Y.diagram.Chain 2 ℤ i →+ MirrorChains Y} (h : IsComparison X φ)
    (h' : IsComparison Y φ') {U : Set (ℝ × ℝ)} {T : LocalTerm 2}
    {F : GradedChainMap 2 X.diagram Y.diagram (((2 : ℕ) : ℤ) - 1)} (hF : HasLevelStep 4 U T F)
    {u : MirrorChains X →ₗ[ℤ] MirrorChains Y} {n : ℤ} (hn : carry h φ' F.toFun = n • u) :
    IsUnit n := by
  classical
  obtain ⟨P, C, hs, hd, hm⟩ := hF
  let r₀ : X.diagram.State := fun c => ⟨0, Nat.succ_pos _⟩
  obtain ⟨k, hk⟩ := exists_flow_of_degree hs (r := r₀) (fun _ => rfl) (by push_cast at hd; linarith)
  refine hs.isUnit_of_saddle k hk (r := r₀) (fun _ => rfl) fun x => ?_
  obtain ⟨i, hi⟩ : ∃ i, X.diagram.stateDegree r₀ = i := ⟨_, rfl⟩
  have hi' : Y.diagram.stateDegree (hs.state r₀) = i :=
    (hs.stateDegree_state (N := 2) r₀).1.trans hi
  let y : X.diagram.Chain 2 ℤ i := LinearMap.single (SymPoly 2 ℤ)
    (fun s : {r : X.diagram.State // X.diagram.stateDegree r = i} =>
      StateSpace 2 ℤ (X.diagram.resolution s.1)) ⟨r₀, hi⟩ x
  have e₁ : φ' i (F.toFun i y) = n • u (φ i y) := by
    rw [← carry_apply h h' F.toFun i, hn, LinearMap.smul_apply]
  obtain ⟨z, hz⟩ : ∃ z, φ' i (F.toFun i y - n • z) = 0 := by
    by_cases h0 : n = 0
    · exact ⟨0, by rw [smul_zero, sub_zero, e₁, h0, zero_smul]⟩
    obtain ⟨z, hz⟩ := (h'.mem_range_iff i (u (φ i y))).2 fun g hg => by
      have e₂ := (h'.mem_range_iff i _).1 ⟨F.toFun i y, rfl⟩ g hg
      rw [e₁] at e₂
      exact (smul_eq_zero.1 e₂).resolve_left h0
    exact ⟨z, by rw [map_sub, map_zsmul, hz, e₁, sub_self]⟩
  refine ⟨z ⟨hs.state r₀, hi'⟩, ?_⟩
  have e₂ := mem_smul_top_pi.1 ((h'.apply_eq_zero_iff i _).1 hz) ⟨hs.state r₀, hi'⟩
  have e₃ : y ⟨r₀, hi⟩ = x := by simp only [y, LinearMap.single_apply, Pi.single_eq_same]
  rwa [Pi.sub_apply, hs.toFun_apply_state hm.isMap hm.component_eq y ⟨r₀, hi⟩ hi', e₃] at e₂

end KhRTwo

end
