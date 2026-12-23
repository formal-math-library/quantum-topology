/-
Lemmas only: the solutions of a family of equations are a closed set of maps.
-/
import Canon.Lemmas.BareCurves.Exact.SolutionLimits
import Canon.Lemmas.BareCurves.LimitClass

/-!
# Solutions are closed

If a bare map is a limit of solutions of a family of perturbations, then it is a solution itself.

## Main result

* `BareCurves.Family.eventually_notMem_solutions`
-/

open AlgebraicTopology Filter Function Manifold Metric Module Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type}
  [NormedAddCommGroup T] [NormedSpace ℝ T] {σ : T → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : T → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {m : ℤ} {A : Set T}
  {ε₁ : ℝ}

/-- **The solutions are closed**: near a map that is no solution there are none. -/
theorem Family.eventually_notMem_solutions (h : IsTamedFamily w σ J J₀ i)
    (hlim : HasCurveLimits σ J 𝒜 m A ε₁) {Λ : Family σ J J₀ (range i)} {ε : ℝ} (hε₀ : 0 ≤ ε)
    (hε : ε < ε₁)
    (hΛ : ∀ t ∈ A, ∀ u k p x, IsWithin (σ t) (J t) ε x (Λ.branch t u k p x) (J t x)) {t : T}
    {u : BareMap (range i)} (hu : t ∈ A → u ∉ Λ.solutions 𝒜 m t) (P : Finset u.carrier) :
    ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P, q.1 ∈ A → q.2.1 ∉ Λ.solutions 𝒜 m q.1 := by
  let α : Type 1 := T × Σ v : BareMap (range i), u.carrier → v.carrier
  by_contra hne
  obtain ⟨l, hl⟩ := @Ultrafilter.exists_le α _ (frequently_iff_neBot.1 (not_eventually.1 hne))
  have hq : (l : Filter α) ≤ 𝓝 t ×ˢ nearly (σ t) (J t) u P := hl.trans inf_le_left
  have hs : ∀ᶠ q in (l : Filter α), q.1 ∈ A ∧ q.2.1 ∈ Λ.solutions 𝒜 m q.1 :=
    mem_of_superset (le_principal_iff.1 (hl.trans inf_le_right)) fun q hq => by
      simpa using hq
  have : Nonempty (Fin Λ.number) := ⟨⟨0, Λ.number_pos⟩⟩
  choose! k hk using fun (q : α) (hq : q.2.1 ∈ Λ.solutions 𝒜 m q.1) => hq.1
  have hc : ∀ᶠ q in (l : Filter α),
      IsCurveWithin σ J 𝒜 m A ε₁ q.1 q.2.1 (Λ.branch q.1 q.2.1 (k q)) := hs.mono fun q hq =>
    { mem := hq.1
      comp_self := Λ.comp_self _ _ _
      isWithin := fun p => isWithin_mono (h.isTamed _) hε₀ hε.le (hΛ _ hq.1 _ _ p _)
      isHolomorphic := hk q hq.2
      le_eulerCharacteristic := hq.2.2.1
      exists_hasClass := hq.2.2.2 }
  -- the parameter
  have ht : t ∈ A := by
    obtain ⟨t', ht', u', P', l', h1, h2, -⟩ := hlim.exists_tendsto l Prod.fst (fun q => q.2.1) _ hc
    have h3 : Tendsto (fun q : Σ q : α, u'.carrier → q.2.1.carrier => q.1) l' l := by
      rw [← h1]
      exact tendsto_map
    have h4 := tendsto_fst.comp h2
    rwa [tendsto_nhds_unique ((tendsto_fst.mono_left hq).comp h3) h4]
  refine hu ht ?_
  obtain ⟨k₀, hk₀⟩ := Λ.exists_forall_isCompact_eventually_isWithin (h.isTamed t) l id hq k
  refine ⟨⟨k₀, hlim.isHolomorphic l Prod.fst (fun q => q.2.1) _ hc t ht u P (fun q => q.2.2) hq _
    (Λ.comp_self t u k₀) (Λ.contMDiff t u k₀) fun O hO hPO K hK δ hδ =>
      (hk₀ O hO hPO K hK δ hδ).mono fun q hq p hp => hq p hp _⟩, ?_, ?_⟩
  · obtain ⟨q, h1, h2⟩ := ((Eventually.filter_mono hq
      (hlim.eulerCharacteristic_le t ht u P)).and hc).exists
    exact h2.le_eulerCharacteristic.trans (h1 _ h2)
  · have : TopologicalSpace.MetrizableSpace X := h.isSmoothEmbedding.isEmbedding.metrizableSpace
    obtain ⟨W, hW, hPW, U, hU, huU, h1⟩ := exists_hasClass_of_isCloseOff E
      (EuclideanSpace ℝ (Fin 3)) ⟨(h.isLagrangianEmbedding t).1.isEmbedding, h.isClosed_range⟩ u P
    obtain ⟨q, h2, h3⟩ := ((eventually_isCloseOff ((tendsto_snd.mono_left hq).mono_right
      inf_le_left) hW hPW hU huU).and hc).exists
    exact h3.exists_hasClass.imp fun a ha => ⟨ha.1, h1 _ _ h2 a ha.2⟩

end BareCurves
