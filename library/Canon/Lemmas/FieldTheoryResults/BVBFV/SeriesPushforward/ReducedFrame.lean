/-
Lagrangian frames of the second of two stages of a pushforward.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.FrameLines
import Canon.Lemmas.FieldTheoryResults.BVBFV.SeriesPushforward.LagrangianSpan

/-!
# Frames of the second stage

Let `L` be a Lagrangian subspace of the orthogonal of the image of `M`, and let `L` and the image of
`L'` span a Lagrangian subspace of the orthogonal of the image of the composite of `M'` and `M`.
Then `L'` is a Lagrangian subspace of the orthogonal of the image of `M'`.

## Main results

* `FieldTheoryResults.BVBFV.IsLagrangianFrame.exists_of_comp`: the frame for `L'`.
-/

open scoped Manifold ContDiff Matrix

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

open _root_.BVBFV QuantisationTheory.BVBFV

variable {n : ℕ} {ι ρ ρ' ρ'' : Type} [Fintype ι] [Fintype ρ] [Fintype ρ'] [Fintype ρ'']
  {deg : ρ → ℕ} {deg' : ρ' → ℕ} {deg'' : ρ'' → ℕ} {M : Bool × ι × ρ' → Bool × ι × ρ → ℝ}
  {M' : Bool × ι × ρ'' → Bool × ι × ρ' → ℝ} {L : Submodule ℝ (Bool × ι × ρ → ℝ)}
  {L' : Submodule ℝ (Bool × ι × ρ' → ℝ)} {m m₂ : ℕ} {de : Fin m → ℤ}
  {e f : Fin m → Bool × ι × ρ → ℝ} {de₂ : Fin m₂ → ℤ} {e₂ f₂ : Fin m₂ → Bool × ι × ρ → ℝ}

/-- **The subspace of the second stage has a Lagrangian frame.** -/
theorem IsLagrangianFrame.exists_of_comp (hM : IsSymplecticEmbedding n deg deg' M)
    (hM₂ : IsSymplecticEmbedding n deg deg'' fun x => Fintype.linearCombination ℝ M (M' x))
    (hL : IsLagrangianFrame n deg M L de e f)
    (hL₂ : IsLagrangianFrame n deg (fun x => Fintype.linearCombination ℝ M (M' x))
      (L ⊔ L'.map (Fintype.linearCombination ℝ M)) de₂ e₂ f₂) :
    ∃ (m' : ℕ) (de' : Fin m' → ℤ) (e' f' : Fin m' → Bool × ι × ρ' → ℝ),
      IsLagrangianFrame n deg' M' L' de' e' f' := by
  set i := Fintype.linearCombination ℝ M with hi
  set p := projectionCoordinate n deg deg' M with hp
  have hpi : p ∘ₗ i = LinearMap.id := LinearMap.ext fun w => projectionCoordinate_sum hM w
  have hpL : L.map p = ⊥ := by
    rw [← LinearMap.le_ker_iff_map, ← hL.1, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    refine LinearMap.mem_ker.2 (funext fun x => ?_)
    rw [hp, projectionCoordinate_apply]
    simp [fun z => (hL.2.2.1 r z).1]
  have hLp : (L ⊔ L'.map i).map p = L' := by
    rw [Submodule.map_sup, hpL, bot_sup_eq, ← Submodule.map_comp, hpi, Submodule.map_id]
  have hspan : Submodule.span ℝ (Set.range fun r => p (e₂ r)) = L' := by
    rw [← hLp, ← hL₂.1, Submodule.map_span, ← Set.range_comp]
    rfl
  have hK := mem_lagrangian_iff hL₂.2.2.1 hL₂.2.2.2.2 hL₂.2.2.2.1
  rw [hL₂.1] at hK
  have hiL : ∀ {v}, v ∈ L' → i v ∈ L ⊔ L'.map i := fun hv =>
    Submodule.mem_sup_right (Submodule.mem_map_of_mem hv)
  have hmem : ∀ r, p (e₂ r) ∈ L' := fun r => hspan ▸ Submodule.subset_span ⟨r, rfl⟩
  have hpair : ∀ v r,
      coordinatePairing n deg (i v) (e₂ r) = coordinatePairing n deg' v (p (e₂ r)) := fun v r => by
    have h : pairingForm deg n (e₂ r - i (p (e₂ r))) (i v) = 0 :=
      coordinatePairing_linearCombination (coordinatePairing_sub_image hM (e₂ r)) v
    rw [LinearMap.map_sub₂, sub_eq_zero] at h
    exact (coordinatePairing_symm deg _ _).trans (h.trans ((hM.pairing _ _).trans
      (coordinatePairing_symm deg' _ _)))
  rw [← hspan]
  refine (exists_isLagrangianFrame (hM.of_comp hM₂) (du := de₂)
    (fun r y hy => projectionCoordinate_eq_zero hM (fun y => (hL₂.2.1 r y).1) y hy)
    (fun r x => ?_) (fun r s => ?_) fun v hv hv' => ?_).imp fun _ ⟨_, f', hf'⟩ => ⟨_, _, f', hf'⟩
  · rw [← hM.pairing]
    exact ((hK _).1 (hiL (hmem r))).1 x
  · rw [← hpair]
    exact ((hK _).1 (hiL (hmem r))).2 s
  · rw [hspan, ← hLp]
    refine ⟨i v, (hK _).2 ⟨fun x => (hM.pairing _ _).trans (hv x), fun r => ?_⟩,
      LinearMap.congr_fun hpi v⟩
    rw [hpair]
    exact hv' r

end FieldTheoryResults.BVBFV
