/-
A critical connection of layers for each meeting of their word.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.AppendLayers
import Canon.InstantonFloer.Closed.Proofs.Casson.ClassMap
import Canon.InstantonFloer.Closed.Proofs.Casson.CollarPath
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.PairBasic

/-!
# Connections with given meetings

If a meeting of the word of layers, conjugated, is joined to the trivial one by meetings of a
longer word whose further times begin at zero, and a path of meetings has a path of critical
connections with the given tuples on the first side, then the meeting is the tuple of a critical
connection of the layers alone, joined to the trivial connection by critical connections of the
longer word.

## Main results

* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_criticalPath`: the connection with its
  path from the trivial one.
* `FarTopology.InstantonClosed.Casson.CollarLayers.exists_isLayerCritical_of_meeting`: the
  connection alone, as the class map asks.
* `FarTopology.InstantonClosed.Casson.isSplittingPair_map`: a splitting pair in other free
  generators is one.
-/

noncomputable section

open Set Filter Topology InstantonFloer.Closed Canon.CassonHeegaard
open scoped Manifold ContDiff Quaternion

namespace FarTopology.InstantonClosed.Casson

/-- A splitting pair read in other free generators of the two handlebodies is a splitting pair. -/
theorem isSplittingPair_map {G : ℕ} {wU wV : Fin G × Fin 2 → FreeGroup (Fin G)}
    (hp : IsSplittingPair wU wV) (α β : FreeGroup (Fin G) ≃* FreeGroup (Fin G)) :
    IsSplittingPair (fun j => α (wU j)) fun j => β (wV j) := by
  have hl : ∀ (γ : FreeGroup (Fin G) ≃* FreeGroup (Fin G))
      (w : Fin G × Fin 2 → FreeGroup (Fin G)),
      FreeGroup.lift (fun j => γ (w j)) = γ.toMonoidHom.comp (FreeGroup.lift w) :=
    fun γ w => FreeGroup.ext_hom _ _ fun j => by simp
  have hγ : ∀ (γ : FreeGroup (Fin G) ≃* FreeGroup (Fin G)) x,
      γ x = FreeGroup.lift (fun i => γ (FreeGroup.of i)) x := fun γ =>
    DFunLike.congr_fun (f := γ.toMonoidHom) (FreeGroup.ext_hom _ _ fun i => by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hl, MonoidHom.comp_apply, hp.relator_left, map_one]
  · rw [hl, MonoidHom.comp_apply, hp.relator_right, map_one]
  · rw [hl]; exact α.surjective.comp hp.surjective_left
  · rw [hl]; exact β.surjective.comp hp.surjective_right
  · simp only [hγ α (wU _), hγ β (wV _), det_homologyMatrix_changeGenerators]
    exact ((isUnit_det_exponentMatrix α).mul (isUnit_det_exponentMatrix β)).mul hp.isUnit_det

end FarTopology.InstantonClosed.Casson

namespace FarTopology.InstantonClosed.Casson.CollarLayers

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {o o' : Manifold.Orientation (𝓡 3) M} {g N : ℕ} (C : CollarLayers o g) {e : OrientedFrame o'}
  {T : Fin N → SU2Rep.TwistCurve g} {u : Fin N → ℝ}

omit [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The signed times of a word with further times zero. -/
theorem signedTimes_append_zero {L : ℕ} (T₂ : Fin L → SU2Rep.TwistCurve g) :
    C.signedTimes e (Fin.append T T₂) (Fin.append u 0) = Fin.append (C.signedTimes e T u) 0 :=
  funext fun k => by refine Fin.addCases (fun i => ?_) (fun j => ?_) k <;> simp [signedTimes]

/-- **A critical connection for a meeting, with a path to it from the trivial one**, given the
connections of a path of meetings, which end at the trivial one, and a path from the trivial
meeting to this one, conjugated, in a longer word. -/
theorem exists_criticalPath
    (hfam : ∀ (L : ℕ) (T' : Fin L → SU2Rep.TwistCurve g) (a b : ℝ → SUTwoTuple (Fin g))
      (w : ℝ → Fin L → ℝ), Continuous a → Continuous b → Continuous w →
      a 1 = 1 → b 1 = 1 → w 1 = 0 →
      (∀ t ∈ Icc (0 : ℝ) 1,
        layerWord T' (w t) (restriction C.leftWord (a t)) = restriction C.rightWord (b t)) →
      ∃ B : ℝ → Form M, (∀ t, IsConnection (B t)) ∧
        (∀ c, Continuous fun q : ℝ × M => B q.1 c q.2) ∧ B 1 = 0 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, C.IsLayerCritical e T' (C.signedTimes e T' (w t)) (B t) ∧
          C.IsLeftTuple e (B t) (a t))
    {x : SUTwoTuple (Fin g)}
    (hpath : ∃ (L : ℕ) (T₂ : Fin L → SU2Rep.TwistCurve g) (a b : ℝ → SUTwoTuple (Fin g))
      (w : ℝ → Fin (N + L) → ℝ), Continuous a ∧ Continuous b ∧ Continuous w ∧
      a 0 = 1 ∧ b 0 = 1 ∧ w 0 = 0 ∧ (∃ k, conjugate k x = a 1) ∧ w 1 = Fin.append u 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, layerWord (Fin.append T T₂) (w t) (restriction C.leftWord (a t)) =
        restriction C.rightWord (b t)) :
    ∃ (L : ℕ) (T₂ : Fin L → SU2Rep.TwistCurve g) (a : ℝ → SUTwoTuple (Fin g))
      (w : ℝ → Fin (N + L) → ℝ) (B : ℝ → Form M),
      Continuous w ∧ w 0 = 0 ∧ w 1 = Fin.append u 0 ∧ (∀ t, IsConnection (B t)) ∧
      (∀ c, Continuous fun q : ℝ × M => B q.1 c q.2) ∧ B 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        C.IsLayerCritical e (Fin.append T T₂) (C.signedTimes e (Fin.append T T₂) (w t)) (B t) ∧
          C.IsLeftTuple e (B t) (a t)) ∧
      (∃ k, conjugate k x = a 1) ∧ C.IsLayerCritical e T (C.signedTimes e T u) (B 1) := by
  obtain ⟨L, T₂, a, b, w, ha, hb, hw, ha0, hb0, hw0, hk, hw1, he⟩ := hpath
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, 1 - t ∈ Icc (0 : ℝ) 1 := fun t ht =>
    ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  have hrev : Continuous fun t : ℝ => 1 - t := by fun_prop
  obtain ⟨B, hB, hBc, hB1, hBt⟩ := hfam (N + L) (Fin.append T T₂) (fun t => a (1 - t))
    (fun t => b (1 - t)) (fun t => w (1 - t)) (ha.comp hrev) (hb.comp hrev) (hw.comp hrev)
    (by simp [ha0]) (by simp [hb0]) (by simp [hw0]) fun t ht => he _ (hmem t ht)
  refine ⟨L, T₂, a, w, fun t => B (1 - t), hw, hw0, hw1, fun t => hB _,
    fun c => (hBc c).comp ((hrev.comp continuous_fst).prodMk continuous_snd), by simpa using hB1,
    fun t ht => by simpa using hBt _ (hmem t ht), hk, ?_⟩
  have h1 : C.IsLayerCritical e (Fin.append T T₂)
      (C.signedTimes e (Fin.append T T₂) (w 1)) (B 0) := by
    simpa using (hBt 0 ⟨le_rfl, zero_le_one⟩).1
  rw [hw1, C.signedTimes_append_zero] at h1
  simpa using (C.isLayerCritical_append_zero_iff e T T₂ _).1 h1

/-- **Every meeting has a critical connection**, in the form which the class map asks. -/
theorem exists_isLayerCritical_of_meeting
    (hfam : ∀ (L : ℕ) (T' : Fin L → SU2Rep.TwistCurve g) (a b : ℝ → SUTwoTuple (Fin g))
      (w : ℝ → Fin L → ℝ), Continuous a → Continuous b → Continuous w →
      a 1 = 1 → b 1 = 1 → w 1 = 0 →
      (∀ t ∈ Icc (0 : ℝ) 1,
        layerWord T' (w t) (restriction C.leftWord (a t)) = restriction C.rightWord (b t)) →
      ∃ B : ℝ → Form M, (∀ t, IsConnection (B t)) ∧
        (∀ c, Continuous fun q : ℝ × M => B q.1 c q.2) ∧ B 1 = 0 ∧
        ∀ t ∈ Icc (0 : ℝ) 1, C.IsLayerCritical e T' (C.signedTimes e T' (w t)) (B t) ∧
          C.IsLeftTuple e (B t) (a t))
    {x : SUTwoTuple (Fin g)}
    (hpath : ∃ (L : ℕ) (T₂ : Fin L → SU2Rep.TwistCurve g) (a b : ℝ → SUTwoTuple (Fin g))
      (w : ℝ → Fin (N + L) → ℝ), Continuous a ∧ Continuous b ∧ Continuous w ∧
      a 0 = 1 ∧ b 0 = 1 ∧ w 0 = 0 ∧ (∃ k, conjugate k x = a 1) ∧ w 1 = Fin.append u 0 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, layerWord (Fin.append T T₂) (w t) (restriction C.leftWord (a t)) =
        restriction C.rightWord (b t)) :
    ∃ A, C.IsLayerCritical e T (C.signedTimes e T u) A ∧
      ∃ x' k, C.IsLeftTuple e A x' ∧ conjugate k x = x' := by
  obtain ⟨_, _, a, _, B, -, -, -, -, -, -, hBt, ⟨k, hk⟩, h1⟩ :=
    C.exists_criticalPath hfam hpath
  exact ⟨B 1, h1, a 1, k, (hBt 1 ⟨zero_le_one, le_rfl⟩).2, hk⟩

end FarTopology.InstantonClosed.Casson.CollarLayers

end
