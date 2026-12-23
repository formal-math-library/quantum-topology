/-
Paths from the trivial meeting to the meetings of collar words.
-/
import Canon.InstantonFloer.Closed.Proofs.Casson.MeetingPath
import Canon.InstantonFloer.Closed.Proofs.Casson.StabilisedMeetings
import Canon.Other.Proofs.Lemmas.Manifold.Casson.Heegaard.Change

/-!
# Paths of meetings in the words of a collar

Every meeting of old layers in a twice stabilised pair has the new generators at `1`.  So with
more layers it is joined to the trivial meeting, and this also holds when the free generators of
the handlebodies are changed, as for the words of collar layers of a stabilised splitting.

## Main results

* `FarTopology.InstantonClosed.Casson.eq_snoc_of_layerWord_stabilise`
* `FarTopology.InstantonClosed.Casson.exists_collarPath`
-/

noncomputable section

open Set Function Canon Canon.CassonHeegaard SU2Rep

namespace FarTopology.InstantonClosed.Casson

variable {g N : ℕ}

/-- A meeting of old layers in a stabilised pair is an old one with the new generators at `1`. -/
theorem eq_snoc_of_layerWord_stabilise {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)}
    (T : Fin N → TwistCurve g) (u : Fin N → ℝ) {a b : SUTwoTuple (Fin (g + 1))}
    (e : layerWord (fun i => (T i).stabilise) u (restriction (stabiliseLeft wU) a) =
      restriction (stabiliseRight wV) b) :
    a = Fin.snoc (α := fun _ => SUTwoGroup) (Fin.init a) 1 ∧
      b = Fin.snoc (α := fun _ => SUTwoGroup) (Fin.init b) 1 ∧
      layerWord T u (restriction wU (Fin.init a)) = restriction wV (Fin.init b) := by
  rw [restriction_stabiliseLeft, restriction_stabiliseRight, ← Function.comp_apply
    (f := layerWord (fun i => (T i).stabilise) u), layerWord_stabilise_comp] at e
  refine ⟨?_, ?_, funext fun j => by
    simpa [stabiliseMap, addHandle_oldSlot] using congrFun e (oldSlot j)⟩
  · conv_lhs => rw [← Fin.snoc_init_self a]
    congr 1
    simpa [stabiliseMap] using congrFun e (Fin.last g, 0)
  · conv_lhs => rw [← Fin.snoc_init_self b]
    congr 1
    simpa [stabiliseMap] using (congrFun e (Fin.last g, 1)).symm

/-- **The path to a collar meeting.**  A meeting of old layers, in words which are the twice
stabilised ones in changed free generators, is reached from the trivial one by meetings of the
same and more layers for varying times. -/
theorem exists_collarPath {wU wV : Fin g × Fin 2 → FreeGroup (Fin g)} (hp : IsSplittingPair wU wV)
    {cU cV : Fin (g + 1 + 1) × Fin 2 → FreeGroup (Fin (g + 1 + 1))}
    (aU aV : FreeGroup (Fin (g + 1 + 1)) ≃* FreeGroup (Fin (g + 1 + 1)))
    (hU : ∀ j, cU j = aU (stabiliseLeft (stabiliseLeft wU) j))
    (hV : ∀ j, cV j = aV (stabiliseRight (stabiliseRight wV) j))
    (T : Fin N → TwistCurve g) (u : Fin N → ℝ) {a b : SUTwoTuple (Fin (g + 1 + 1))}
    (h : layerWord (fun i => (T i).stabilise.stabilise) u (restriction cU a) =
      restriction cV b) :
    ∃ (M : ℕ) (T' : Fin M → TwistCurve (g + 1 + 1)) (A B : ℝ → SUTwoTuple (Fin (g + 1 + 1)))
      (v : ℝ → Fin (N + M) → ℝ),
      Continuous A ∧ Continuous B ∧ Continuous v ∧
      A 0 = 1 ∧ B 0 = 1 ∧ v 0 = 0 ∧ A 1 = a ∧ B 1 = b ∧ v 1 = Fin.append u 0 ∧
      ∀ t, layerWord (Fin.append (fun i => (T i).stabilise.stabilise) T') (v t)
          (restriction cU (A t)) = restriction cV (B t) := by
  have hlift : ∀ γ : FreeGroup (Fin (g + 1 + 1)) ≃* FreeGroup (Fin (g + 1 + 1)),
      FreeGroup.lift (fun i => γ (FreeGroup.of i)) = γ.toMonoidHom :=
    fun γ => FreeGroup.ext_hom _ _ fun i => by simp
  have ra : restriction cU = restriction (stabiliseLeft (stabiliseLeft wU)) ∘
      wordMap fun i => aU (FreeGroup.of i) := by
    rw [restriction_eq_wordMap, show cU = fun j => FreeGroup.lift
      (fun i => aU (FreeGroup.of i)) (stabiliseLeft (stabiliseLeft wU) j) from
        funext fun j => by simp [hlift, hU], wordMap_lift]
    rfl
  have rb : restriction cV = restriction (stabiliseRight (stabiliseRight wV)) ∘
      wordMap fun i => aV (FreeGroup.of i) := by
    rw [restriction_eq_wordMap, show cV = fun j => FreeGroup.lift
      (fun i => aV (FreeGroup.of i)) (stabiliseRight (stabiliseRight wV) j) from
        funext fun j => by simp [hlift, hV], wordMap_lift]
    rfl
  simp only [ra, rb, Function.comp_apply] at h ⊢
  obtain ⟨ha, hb, h₁⟩ := eq_snoc_of_layerWord_stabilise (fun i => (T i).stabilise) u h
  obtain ⟨ha₁, hb₁, h₀⟩ := eq_snoc_of_layerWord_stabilise T u h₁
  obtain ⟨M, T', A, B, v, hA, hB, hv, hA0, hB0, hv0, hA1, hB1, hv1, hpath⟩ :=
    exists_meetingPath hp T u h₀
  rw [← ha₁, ← ha] at hA0
  rw [← hb₁, ← hb] at hB0
  have haa : ∀ x, wordMap (fun i => aU (FreeGroup.of i))
      (wordMap (fun i => aU.symm (FreeGroup.of i)) x) = x :=
    congrFun (wordMap_symm_comp aU.symm)
  have hbb : ∀ x, wordMap (fun i => aV (FreeGroup.of i))
      (wordMap (fun i => aV.symm (FreeGroup.of i)) x) = x :=
    congrFun (wordMap_symm_comp aV.symm)
  have hone : ∀ w : Fin (g + 1 + 1) → FreeGroup (Fin (g + 1 + 1)), wordMap w 1 = 1 := fun w =>
    funext fun i => DFunLike.congr_fun (FreeGroup.ext_hom
      (FreeGroup.lift (1 : SUTwoTuple (Fin (g + 1 + 1)))) 1 fun j => by simp) (w i)
  refine ⟨M, T', fun t => wordMap (fun i => aU.symm (FreeGroup.of i)) (A (1 - t)),
    fun t => wordMap (fun i => aV.symm (FreeGroup.of i)) (B (1 - t)), fun t => v (1 - t),
    (continuous_wordMap _).comp (hA.comp (by fun_prop)),
    (continuous_wordMap _).comp (hB.comp (by fun_prop)), hv.comp (by fun_prop),
    by simp [hA1, hone], by simp [hB1, hone], by simp [hv1], ?_, ?_, by simp [hv0],
    fun t => by simpa [haa, hbb] using hpath (1 - t)⟩
  · simpa [hA0] using congrFun (wordMap_symm_comp aU) a
  · simpa [hB0] using congrFun (wordMap_symm_comp aV) b

end FarTopology.InstantonClosed.Casson
