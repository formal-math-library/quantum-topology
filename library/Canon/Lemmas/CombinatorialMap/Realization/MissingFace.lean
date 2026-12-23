/-
A disc in the surface of a combinatorial map misses a face.
-/
import Canon.Lemmas.CombinatorialMap.Realization.Surface
import Canon.Lemmas.Surface.PlanarPoint

/-!
# Discs in closed surfaces

A closed disc in a surface without boundary is not open, so it does not fill a component of the
surface.

## Main results

* `Surface.not_isOpen_range_of_isEmbedding`: a closed disc in a surface without boundary is not
  open.
* `CombinatorialMapB.exists_face_notMem`: a disc in the surface of a combinatorial map that contains
  some closed faces misses a face in their component.
-/

open Set Topology Metric

/-- A closed disc in a surface without boundary is not open. -/
theorem Surface.not_isOpen_range_of_isEmbedding {X : Type*} [TopologicalSpace X]
    (hX : ∀ p : X, Surface.IsPlanarAt p) {h : closedBall (0 : ℂ) 1 → X} (hh : IsEmbedding h) :
    ¬ IsOpen (range h) := fun ho => by
  have h1 : (1 : ℂ) ∈ closedBall (0 : ℂ) 1 := by simp
  refine Surface.not_isPlanarAt_of_mem_closure_compl h1 ?_ ?_
    ((hX (h ⟨1, h1⟩)).comap ⟨hh, ho⟩)
  · exact (Surface.isPlanarAt_homeomorph_iff
      (ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := ℂ) (F := EuclideanSpace ℝ (Fin 2))
        (by simp)).toHomeomorph).1 (Surface.isPlanarAt_euclideanSpace _)
  · rw [closure_compl, interior_closedBall _ one_ne_zero]
    simp

namespace CombinatorialMapB

variable {D V E F : Type*} [Finite D] {M : CombinatorialMapB D V E F}

/-- A disc in the surface of a combinatorial map that contains some closed faces misses a face in
their component. -/
theorem exists_face_notMem (hM : ∀ p : M.Realization, Surface.IsPlanarAt p)
    {h : closedBall (0 : ℂ) 1 → M.Realization} (hh : IsEmbedding h) {S : Set F}
    (hS : ∀ f ∈ S, M.closedFace f ⊆ range h) :
    ∃ d₀, M.face d₀ ∉ S ∧
      ∀ d, M.face d ∈ S → ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s d₀ = d := by
  classical
  obtain ⟨x₀, t₀, hx₀⟩ := FlagSpace.exists_mk (h ⟨0, by simp⟩)
  -- the darts in the component of the disc
  let O : Set D := {d | ∃ s ∈ Subgroup.closure {M.rot, M.flip}, s x₀.1 = d}
  have hO {s : Equiv.Perm D} (hs : s ∈ Subgroup.closure {M.rot, M.flip}) (d : D) :
      s d ∈ O ↔ d ∈ O :=
    ⟨fun ⟨g, hg, h⟩ => ⟨s⁻¹ * g, mul_mem (inv_mem hs) hg, by simp [h]⟩,
      fun ⟨g, hg, h⟩ => ⟨s * g, mul_mem hs hg, by simp [h]⟩⟩
  have hrot : M.rot ∈ Subgroup.closure {M.rot, M.flip} := Subgroup.subset_closure (.inl rfl)
  have hflip : M.flip ∈ Subgroup.closure {M.rot, M.flip} := Subgroup.subset_closure (.inr rfl)
  let k : M.Realization → Bool := FlagSpace.desc (fun x _ => decide (x.1 ∈ O)) fun i x t _ => by
    refine decide_eq_decide.2 ?_
    obtain ⟨d, b⟩ := x
    fin_cases i
    · exact hO hflip d
    · cases b
      · exact hO (inv_mem hrot) d
      · exact hO hrot d
    · rfl
  have hk : Continuous k := FlagSpace.continuous_desc _ fun x => continuous_const
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  have hkh (z) : k (h z) = true := by
    refine (PreconnectedSpace.constant inferInstance (hk.comp hh.continuous)
      (y := ⟨0, by simp⟩)).trans ?_
    rw [Function.comp_apply, ← hx₀]
    exact decide_eq_true ⟨1, one_mem _, rfl⟩
  have hSO (d : D) (hd : M.face d ∈ S) : d ∈ O := by
    obtain ⟨z, hz⟩ := hS _ hd ⟨(d, true), t₀, rfl, rfl⟩
    exact of_decide_eq_true ((congrArg k hz).symm.trans (hkh z))
  obtain ⟨d₀, ⟨g, hg, rfl⟩, h₀⟩ : ∃ d ∈ O, M.face d ∉ S := by
    by_contra! hall
    refine Surface.not_isOpen_range_of_isEmbedding hM hh ?_
    have : range h = k ⁻¹' {true} := by
      refine (range_subset_iff.2 hkh).antisymm fun p hp => ?_
      obtain ⟨x, t, rfl⟩ := FlagSpace.exists_mk p
      have hx : x.1 ∈ O := of_decide_eq_true hp
      refine hS (M.flagFace x) ?_ ⟨x, t, rfl, rfl⟩
      rw [flagFace]
      split_ifs
      · exact hall _ hx
      · exact hall _ ((hO hflip _).2 hx)
    rw [this]
    exact (isOpen_discrete _).preimage hk
  refine ⟨_, h₀, fun d hd => ?_⟩
  obtain ⟨s, hs, rfl⟩ := hSO d hd
  exact ⟨s * g⁻¹, mul_mem hs (inv_mem hg), by simp⟩

end CombinatorialMapB
