/-
Bends of a set in a smooth chart by the model of a birth.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Stabilisation
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.BirthDefs

/-!
# Bends in smooth charts

`Bridge.Stable.IsBend U V` says that in one smooth chart the set `U` is the negative side of the
model function without critical points and `V` that of the model function with a birth of
different signs, and that the two agree outside the chart. Unlike `Canon.IsBirthBend` the chart
is smooth, so the local picture determines the pair up to diffeomorphisms.

## Main definitions

* `Bridge.Stable.IsBend U V`.

## Main results

* `Bridge.Stable.IsBend.mem_iff_of_notMem`: the sets agree outside the core ball;
* `Bridge.Stable.IsBend.exists_of_isFlowMovable`: bends follow the moves of the set;
* `Bridge.Stable.IsBirth.isBend`: an inserted birth of different signs bends the cut.
-/

noncomputable section

open Set Metric
open scoped Manifold ContDiff

namespace Bridge.Stable

open Canon Canon.BirthModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- In a smooth chart about the ball of radius `128`, `U` and `V` are the negative sides of the
model functions of a birth with the signs `1` and `-1`, and outside the chart they agree. -/
def IsBend (U V : Set M) : Prop :=
  ∃ ψ : OpenPartialHomeomorph M Space, ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M ∧
    closedBall 0 128 ⊆ ψ.target ∧
    (∀ x ∈ ψ.source, (x ∈ U ↔ flat 1 (-1) (ψ x) < 0) ∧
      (x ∈ V ↔ height 1 (-1) 0 (ψ x) < 0)) ∧
    ∀ x ∉ ψ.source, (x ∈ V ↔ x ∈ U)

/-- The second and third coordinates exchanged. -/
def swapYZ : Space ≃ₗᵢ[ℝ] Space :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap 1 2)

/-- Exchanging the coordinates exchanges the signs of the model without critical points. -/
theorem flat_swapYZ (s s' : ℝ) (p : Space) : flat s s' (swapYZ p) = flat s' s p := by
  simp [flat, swapYZ, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft',
    Equiv.swap_apply_def]
  ring

/-- Exchanging the coordinates exchanges the signs of the model with a birth. -/
theorem height_swapYZ (s s' m : ℝ) (p : Space) :
    height s s' m (swapYZ p) = height s' s m p := by
  have hn : ‖swapYZ p‖ = ‖p‖ := swapYZ.norm_map p
  simp only [height, coeff, cutoff, hn]
  simp [swapYZ, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', Equiv.swap_apply_def]
  ring

variable [IsManifold (𝓡 3) ∞ M]

/-- An inserted birth of different signs bends the negative side of a function which is the
height less a constant in the chart. -/
theorem IsBirth.isBend {G G' : M → ℝ} {s s' a c : ℝ} {ψ : OpenPartialHomeomorph M Space}
    (hb : IsBirth G G' s s' a c ψ) (hss : s ≠ s') {h : M → ℝ}
    (hlevel : ∀ x ∈ ψ.source, h x = G x - c) :
    IsBend {x | h x < 0} {x | h x + (G' x - G x) < 0} := by
  classical
  have ha := hb.scale_pos
  -- the signs are the standard ones, possibly exchanged
  obtain ⟨T, hTflat, hTheight⟩ : ∃ T : Space ≃ₗᵢ[ℝ] Space,
      (∀ p, flat 1 (-1) (T p) = flat s s' p) ∧ ∀ p, height 1 (-1) 0 (T p) = height s s' 0 p := by
    rcases sq_eq_one_iff.1 hb.sq with rfl | rfl <;> rcases sq_eq_one_iff.1 hb.sq' with rfl | rfl
    · exact absurd rfl hss
    · exact ⟨LinearIsometryEquiv.refl ℝ Space, fun _ => rfl, fun _ => rfl⟩
    · exact ⟨swapYZ, fun p => flat_swapYZ 1 (-1) p, fun p => height_swapYZ 1 (-1) 0 p⟩
    · exact absurd rfl hss
  set ψ' := ψ.trans T.toHomeomorph.toOpenPartialHomeomorph with hψ'
  have hsrc : ψ'.source = ψ.source := by simp [hψ']
  refine ⟨ψ', ?_, fun y hy => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · refine ψ'.mem_maximalAtlas_of_contMDiffOn ?_ ?_
    · exact T.toContinuousLinearEquiv.contDiff.contMDiff.comp_contMDiffOn
        ((contMDiffOn_of_mem_maximalAtlas hb.mem_atlas).mono (fun x hx => hsrc ▸ hx))
    · refine (contMDiffOn_symm_of_mem_maximalAtlas hb.mem_atlas).comp
        T.symm.toContinuousLinearEquiv.contDiff.contMDiff.contMDiffOn fun y hy => hy.2
  · refine ⟨mem_univ _, hb.closedBall_subset ?_⟩
    rw [mem_closedBall_zero_iff] at hy ⊢
    exact (T.symm.norm_map y).le.trans hy
  · rw [hsrc] at hx
    have e : ψ' x = T (ψ x) := rfl
    simp only [mem_ofPred_eq, e, hTflat, hTheight, hlevel x hx]
    rw [hb.eq_flat x hx, hb.eq_height x hx]
    constructor <;> constructor <;> intro h' <;> nlinarith
  · rw [hsrc] at hx
    simp [hb.eq_outside x hx]

variable {U V : Set M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The two sets of a bend agree outside the ball in which the cut-off lives. -/
theorem mem_iff_of_notMem_core {ψ : OpenPartialHomeomorph M Space}
    (hin : ∀ x ∈ ψ.source, (x ∈ U ↔ flat 1 (-1) (ψ x) < 0) ∧
      (x ∈ V ↔ height 1 (-1) 0 (ψ x) < 0))
    (hout : ∀ x ∉ ψ.source, (x ∈ V ↔ x ∈ U)) {x : M}
    (hx : x ∈ ψ.source → 46 ≤ ‖ψ x‖) : x ∈ V ↔ x ∈ U := by
  by_cases hxs : x ∈ ψ.source
  · rw [(hin x hxs).1, (hin x hxs).2, height_zero_eq_flat]
    have := hx hxs
    nlinarith
  · exact hout x hxs

/-- A diffeomorphism carries a bend to a bend. -/
theorem IsBend.image (h : IsBend U V) (e : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) : IsBend (e '' U) (e '' V) := by
  obtain ⟨ψ, hψ, hball, hin, hout⟩ := h
  set ψ' := e.symm.toHomeomorph.toOpenPartialHomeomorph.trans ψ
  have hmem : ∀ (S : Set M) (x : M), x ∈ e '' S ↔ e.symm x ∈ S := fun S x =>
    ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ (e.symm_apply_apply y).symm ▸ hy,
      fun hx => ⟨_, hx, e.apply_symm_apply x⟩⟩
  refine ⟨ψ', ?_, by simpa [ψ'] using hball, fun x hx => ?_, fun x hx => ?_⟩
  · exact ψ'.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hψ).comp e.symm.contMDiff.contMDiffOn fun x hx => hx.2)
      (e.contMDiff.comp_contMDiffOn
        ((contMDiffOn_symm_of_mem_maximalAtlas hψ).mono fun y hy => hy.1))
  · rw [hmem, hmem]
    exact hin _ (by simpa [ψ'] using hx)
  · rw [hmem, hmem]
    exact hout _ (by simpa [ψ'] using hx)

/-- A bend of a set is moved to a bend of any set to which that set is moved. -/
theorem IsBend.exists_of_isFlowMovable {U' : Set M} (h : IsBend U V)
    (hU : IsFlowMovable 3 U U') : ∃ V', IsBend U' V' ∧ IsFlowMovable 3 V V' := by
  induction hU with
  | refl => exact ⟨V, h, .refl⟩
  | tail _ hs ih =>
    obtain ⟨V', hV', hm⟩ := ih
    obtain ⟨φ, Y, hY, hφ, rfl⟩ := hs
    exact ⟨φ 1 '' V', hV'.image (hφ.timeDiffeo 1), hm.tail ⟨φ, Y, hY, hφ, rfl⟩⟩

end Bridge.Stable

end
