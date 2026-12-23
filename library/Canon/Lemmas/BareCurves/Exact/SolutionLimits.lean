/-
Limits of curves for structures near those of a family of perturbations are solutions.
-/
import Canon.Lemmas.BareCurves.CompactSolutions
import Canon.Lemmas.BareCurves.Exact.Setting

/-!
# Limits of curves for structures near a family of perturbations

If the curves for structures near `J` have limits, then the limits of curves for structures that
tend to the branches of a family of perturbations are solutions of the family.

## Main results

* `BareCurves.HasCurveLimits.exists_mem_solutions`
-/

open AlgebraicTopology Filter Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {T : Type}

/-- Along an ultrafilter of maps that tend to `u`, any choice of branches tends to one branch at
`u`, on all compact sets. -/
theorem Family.exists_forall_isCompact_eventually_isWithin [TopologicalSpace T]
    {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {L : Set X}
    (Λ : Family σ J J₀ L) {t : T} (ht : (σ t).IsTamed (J t)) {u : BareMap L} {P : Finset u.carrier}
    {α : Type*} (l : Ultrafilter α) (q : α → T × Σ v : BareMap L, u.carrier → v.carrier)
    (hq : Tendsto q l (𝓝 t ×ˢ nearly (σ t) (J t) u P)) (k : α → Fin Λ.number) :
    ∃ k₀, ∀ O, IsOpen O → ↑P ⊆ O → ∀ K, IsCompact K → ∀ ε > 0, ∀ᶠ a in l, ∀ p ∉ O, ∀ x ∈ K,
      IsWithin (σ t) (J t) ε x (Λ.branch (q a).1 (q a).2.1 (k a) ((q a).2.2 p) x)
        (Λ.branch t u k₀ p x) := by
  by_contra! h
  choose O hO hP K hK ε hε h using h
  obtain ⟨k₀, hk₀⟩ := Λ.exists_forall_eventually_isWithin ht l q hq k (isCompact_iUnion hK)
  obtain ⟨a, ha, p, hp, x, hx, hpx⟩ := ((hk₀ (O k₀) (hO k₀) (hP k₀) (ε k₀) (hε k₀)).and
    (h k₀)).exists
  exact hpx (ha p hp x (mem_iUnion_of_mem k₀ hx))

variable [FiniteDimensional ℝ E] [NormedAddCommGroup T] [NormedSpace ℝ T]
  {σ : T → SymplecticForm 𝓘(ℝ, E) X} {J J₀ : T → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] {w : X → V}
  {𝒜 : Set (relativeHomology ℤ (univ : Set X) (range i) (subset_univ _) 2)} {m : ℤ} {A : Set T}
  {ε : ℝ}

/-- **Limits of curves** for structures that tend to those of branches are solutions. -/
theorem HasCurveLimits.exists_mem_solutions (hlim : HasCurveLimits σ J 𝒜 m A ε)
    (h : IsTamedFamily w σ J J₀ i) (Λ : Family σ J J₀ (range i)) {α : Type 1} (l : Ultrafilter α)
    (s : α → T) (v : α → BareMap (range i)) (J' : ∀ a, (v a).carrier → EndoField E X)
    (k : α → Fin Λ.number)
    (hv : ∀ᶠ a in (l : Filter α), IsCurveWithin σ J 𝒜 m A ε (s a) (v a) (J' a))
    (hJ' : ∀ δ > 0, ∀ᶠ a in (l : Filter α), ∀ p x,
      IsWithin (σ (s a)) (J (s a)) δ x (J' a p x) (Λ.branch (s a) (v a) (k a) p x)) :
    ∃ t ∈ A, ∃ u ∈ Λ.solutions 𝒜 m t, ∃ (P : Finset u.carrier)
      (l' : Ultrafilter (Σ a, u.carrier → (v a).carrier)), l'.map Sigma.fst = l ∧
        Tendsto (fun q : Σ a, u.carrier → (v a).carrier =>
          (s q.1, (⟨v q.1, q.2⟩ : Σ v : BareMap (range i), u.carrier → v.carrier))) l'
            (𝓝 t ×ˢ nearly (σ t) (J t) u P) := by
  obtain ⟨t, ht, u, P, l', rfl, hq, hu, hcl⟩ := hlim.exists_tendsto l s v J' hv
  obtain ⟨k₀, hk₀⟩ := Λ.exists_forall_isCompact_eventually_isWithin (h.isTamed t) l' _ hq
    fun q => k q.1
  refine ⟨t, ht, u, ⟨⟨k₀, hlim.isHolomorphic l' (fun q => s q.1) (fun q => v q.1)
    (fun q => J' q.1) (eventually_map.1 hv) t ht u P (fun q => q.2) hq _ (Λ.comp_self t u k₀)
      (Λ.contMDiff t u k₀) fun O hO hPO K hK δ hδ => ?_⟩, hu, hcl⟩, P, l', rfl, hq⟩
  obtain ⟨_, -, N, hN, htN, hnear⟩ :=
    h.isContinuousFamily.exists_nearby (h.isSmoothFamily t) h.isTamed hK one_pos
  filter_upwards [hk₀ O hO hPO K hK (δ / 2) (half_pos hδ),
    eventually_map.1 (hJ' (δ / 4) (by positivity)),
    (tendsto_fst.comp hq).eventually (hN.mem_nhds htN)] with q hq hqδ hqN p hp x hx
  have h₁ := isWithin_mono (h.isTamed t) (by positivity) (by linarith : 2 * (δ / 4) ≤ δ / 2)
    ((hnear _ hqN x hx).2 _ _ _ (hqδ (q.2 p) x))
  have h₂ := isWithin_two_mul (h.isTamed t) (isWithin_symm h₁) (hq p hp x hx)
  rwa [mul_div_cancel₀ _ two_ne_zero] at h₂

end BareCurves
