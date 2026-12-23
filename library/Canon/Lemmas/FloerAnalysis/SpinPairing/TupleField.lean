/-
The field of a tuple kept on the caps and off small discs.
-/
import Canon.Lemmas.FloerAnalysis.SpinClass.JoinedClass
import Canon.Lemmas.FloerAnalysis.SpinClass.PushOff
import Canon.Lemmas.FloerAnalysis.SpinPairing.TupleBands

/-!
# The field of a tuple

Near a point of the surface whose only band is the one about its own circle there are no other
bands and no edges (`FloerAnalysis.SpinPairing.eventually_avoid_bands`).  If the base point and
the points of a tuple are of that kind for both families, the class of the tuple has a field equal
to the compatible one on all the caps and off any open set of the surface about these points
(`FloerAnalysis.SpinPairing.exists_eqOn_caps`).
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function FloerAnalysis.SpinClass FloerAnalysis.SpinClass.LowerFlow
  HeegaardFloer HeegaardFloer.IsGeneratorSpinClass

noncomputable section

namespace FloerAnalysis.SpinPairing

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {L : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ}

omit [CompactSpace M] in
/-- Near a point of `k` alone there are no other bands and no edges. -/
theorem eventually_avoid_bands {F : LowerFlow w g} (B : F.Bands L)
    (hC : ∀ i, IsCompact (F.circle i)) (hne : ∀ i, (F.circle i).Nonempty) {κ : Type*} {k : κ}
    {e : Fin g → κ} {p : M} (hp : ∀ i, p ∈ B.band i → k = e i ∧ p ∈ F.circle i) :
    ∀ᶠ q in 𝓝 p, (∀ i, q ∈ B.band i → k = e i) ∧
      ∀ i, q ∉ range (fun θ => B.param i (B.ε i, θ)) ∪ range fun θ => B.param i (-B.ε i, θ) := by
  have hb : ∀ i, IsCompact (B.band i) := fun i =>
    (B.band_spec i (θ := 0) one_pos (by linarith [Real.pi_gt_three])).1
  have hK : IsClosed ((⋃ i ∈ {i | k ≠ e i}, B.band i) ∪
      ⋃ i, range (fun θ => B.param i (B.ε i, θ)) ∪ range fun θ => B.param i (-B.ε i, θ)) :=
    ((Set.toFinite _).isClosed_biUnion fun i _ => (hb i).isClosed).union
      (isCompact_iUnion fun i => isCompact_edges B i).isClosed
  have hedge : ∀ i, range (fun θ => B.param i (B.ε i, θ)) ∪ range (fun θ => B.param i (-B.ε i, θ))
      ⊆ B.band i := fun i => union_subset
    (range_subset_iff.2 fun θ =>
      mem_image_of_mem _ ⟨⟨by linarith [B.ε_pos i], le_rfl⟩, mem_univ _⟩)
    (range_subset_iff.2 fun θ =>
      mem_image_of_mem _ ⟨⟨le_rfl, by linarith [B.ε_pos i]⟩, mem_univ _⟩)
  filter_upwards [hK.isOpen_compl.mem_nhds (show p ∈ _ from fun h => by
    rcases h with h | h
    · obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 h
      exact hi (hp i hpi).1
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      obtain ⟨θ, hθ⟩ := (B.mem_circle_iff_param hC hne).1 (hp i (hedge i hi)).2
      exact notMem_edges B i θ (hθ.symm ▸ hi))] with q hq
  exact ⟨fun i hi => by_contra fun hne' => hq (Or.inl (mem_iUnion₂.2 ⟨i, hne', hi⟩)),
    fun i hi => hq (Or.inr (mem_iUnion.2 ⟨i, hi⟩))⟩

variable {S : Type} [TopologicalSpace S] [CompactSpace S] {ι : S → M}

/-- **The field kept on the caps and off an open set about the tuple.** -/
theorem exists_eqOn_caps {H₁ H₂ : Set M} {α β : Fin g → Circle → M}
    (hw : IsCompatibleField H₁ H₂ α β w) {F : LowerFlow w g} {G : LowerFlow (fun q => -w q) g}
    (hlev : G.level = F.level) {L' : ∀ q : M, TangentSpace (𝓡 3) q →ₗ[ℝ] ℝ × ℂ} (B : F.Bands L)
    (B' : G.Bands L') (hC : ∀ i, IsCompact (F.circle i)) (hne : ∀ i, (F.circle i).Nonempty)
    (hC' : ∀ j, IsCompact (G.circle j)) (hne' : ∀ j, (G.circle j).Nonempty)
    (hι : Continuous ι) (hinj : Injective ι) (hlevel : ∀ p, ι p ∈ F.level) {z : S}
    {x : Fin g → S} (σ : Equiv.Perm (Fin g)) (hxα : ∀ k, ι (x k) ∈ range (α k))
    (hxβ : ∀ k, ι (x k) ∈ range (β (σ k))) (hz : ι z ∈ H₁ ∩ H₂)
    (hzx : ∀ p, (p = z ∨ p ∈ range x) →
      (∀ i, ι p ∈ B.band i → ι p ∈ F.circle i) ∧ ∀ j, ι p ∈ B'.band j → ι p ∈ G.circle j)
    {v : ∀ q : M, TangentSpace (𝓡 3) q}
    (hv : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) v)
    (hball : SpinBalls.IsBallChange w (ι z) (ι ∘ x) v) {U : Set S} (hU : IsOpen U) (hzU : z ∈ U)
    (hxU : ∀ k, x k ∈ U) :
    ∃ (u : ∀ q : M, TangentSpace (𝓡 3) q)
      (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u),
      Manifold.VectorFieldClass.mk u hu = Manifold.VectorFieldClass.mk v hv ∧
        ∀ q ∈ ((⋃ i, B.caps i) ∪ ⋃ j, B'.caps j) ∪ ι '' Uᶜ, u q = w q := by
  refine SpinBalls.exists_eqOn_compact (x := ι ∘ x) hw (Equiv.refl _) σ hxα hxβ hz hv hball
    (((isCompact_iUnion fun i => (B.caps_spec i (hC i) (hne i)).1).union
      (isCompact_iUnion fun j => (B'.caps_spec j (hC' j) (hne' j)).1)).union
      (hU.isClosed_compl.isCompact.image hι)) fun γ hγ h0 => ?_
  obtain ⟨p, hp, hp0⟩ : ∃ p, (p = z ∨ p ∈ range x) ∧ γ 0 = ι p := h0.elim
    (fun h => ⟨z, Or.inl rfl, h⟩) fun ⟨k, h⟩ => ⟨x k, Or.inr (mem_range_self k), h⟩
  have hpU : p ∈ U := hp.elim (fun h => h ▸ hzU) fun ⟨k, h⟩ => h ▸ hxU k
  have h0l : γ 0 ∈ F.level := hp0 ▸ hlevel p
  have hclo : closure (range fun t => γ (-t)) = closure (range γ) :=
    congrArg closure (neg_surjective.range_comp γ)
  refine disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨?_, ?_⟩, ?_⟩
  · refine F.disjoint_trajectory hγ h0l fun q hq => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hq
    obtain ⟨-, hw0, hexit⟩ := (B.caps_spec i (hC i) (hne i)).2 q hi
    refine ⟨hw0, fun hcr e => (hexit hcr).2 ?_⟩
    rw [e, hp0]
    exact (hzx p hp).1 i (hp0 ▸ e ▸ (hexit hcr).1)
  · rw [← hclo]
    refine G.disjoint_trajectory (isMIntegralCurve_comp_neg hγ)
      (by rw [neg_zero]; exact hlev.ge h0l) fun q hq => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 hq
    obtain ⟨-, hw0, hexit⟩ := (B'.caps_spec j (hC' j) (hne' j)).2 q hj
    refine ⟨hw0, fun hcr e => (hexit hcr).2 ?_⟩
    rw [neg_zero] at e
    rw [e, hp0]
    exact (hzx p hp).2 j (hp0 ▸ e ▸ (hexit hcr).1)
  · refine F.disjoint_trajectory hγ h0l ?_
    rintro _ ⟨p', hp', rfl⟩
    refine ⟨F.ne_zero_of_level (hlevel p'), fun _ e => hp' ?_⟩
    rw [F.exit_level (hlevel p'), hp0] at e
    exact hinj e ▸ hpU

end FloerAnalysis.SpinPairing
