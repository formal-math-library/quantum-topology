/-
Solutions near which the branches have finitely many parameters.
-/
import Canon.Lemmas.BareCurves.CurveCount.Basic
import Canon.Lemmas.BareCurves.PathLevel.Marks
import Canon.Lemmas.BareCurves.Neck.Times
import Canon.Lemmas.BareCurves.Path.StandardPath

/-!
# Models of the branches near a solution

## Main results

* `BareCurves.Family.IsGivenBy.hasModel`: labels that do not depend on the point of the domain.
* `BareCurves.IsFixed.hasModel`: fixed solutions.
-/

open AlgebraicTopology Filter Function Manifold Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J J₀ : ℝ → EndoField E X} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X}
  {Γ : Family σ J J₀ (range i)} {t : ℝ} {u : BareMap (range i)}

/-- Near an empty map all maps are empty. -/
theorem eventually_isEmpty {L : Set X} {u : BareMap L} [IsEmpty u.carrier] (P : Finset u.carrier) :
    ∀ᶠ q in u.exactApproach P, IsEmpty q.1.carrier := by
  have h := mem_iInf_of_mem (f := fun W : Set u.carrier => ⨅ (_ : W ∈ {W : Set u.carrier |
    IsOpen W ∧ ↑P ⊆ W}), ⨅ U ∈ {U : Set (u.carrier × X) | IsOpen U ∧ ∀ p, (p, u.toFun p) ∈ U},
      𝓟 {q : Σ v : BareMap L, u.carrier → v.carrier | BareMap.IsExactOff W U q.2}) ∅
    (mem_iInf_of_mem ⟨isOpen_empty, fun p => isEmptyElim p⟩ (mem_iInf_of_mem univ
      (mem_iInf_of_mem ⟨isOpen_univ, fun _ => trivial⟩ (mem_principal_self _))))
  refine mem_of_superset h fun q hq => ⟨fun x => ?_⟩
  obtain ⟨p, -⟩ := hq.2.2 x fun ⟨p, _⟩ => isEmptyElim p
  exact isEmptyElim p

variable [FiniteDimensional ℝ E]

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- **Labels that do not depend on the point** are a model of the branches. -/
theorem Family.IsGivenBy.hasModel (hJ : IsSmoothFamily J t) (hJ₀ : IsSmoothFamily J₀ t)
    (hσ : (σ t).IsTamed (J t)) (hΓ : ∀ k p, (σ t).IsTamed (Γ.branch t u k p)) {O : Set X}
    {ρ : ℝ → BareMap (range i) → ℝ} (hρ : IsMapContinuous σ J (range i) ρ) {N : ℕ}
    {R : Fin N → EndoField E X} {W : Fin N → Set X}
    {D : Labels σ J (range i) Γ.number (Fin N → ℝ)} (h : Γ.IsGivenBy O ρ R W D)
    (hD : ∀ t u, 0 < ρ t u → ∀ k p q, D.label t u k p = D.label t u k q) (hu : 0 < ρ t u) :
    HasModel Γ t u := by
  rcases isEmpty_or_nonempty u.carrier with he | ⟨⟨p₀⟩⟩
  · refine ⟨0, fun _ _ => J t, fun _ => 0, fun k hk => ⟨IsSmoothFamily.comp
      (J' := fun _ => J t) (g := fun _ => (0 : ℝ)) (isSmoothFamily_const
        hJ.isAlmostComplexStructure _) univ_mem contDiffOn_const, hσ, hk.1, fun p => isEmptyElim p⟩,
      tendsto_const_nhds, ?_⟩
    refine mem_iSup.2 fun P => mem_map.2 ?_
    filter_upwards [tendsto_snd.eventually ((eventually_isEmpty P).filter_mono inf_le_left)]
      with q hq
    exact ⟨1, fun k _ p => hq.elim p⟩
  obtain ⟨r, hr, hr'⟩ := h.exists_isUnit
  -- the labels of a map, in the order that is the best one
  choose π hπ using fun q : ℝ × BareMap (range i) => Finite.exists_min
    fun π : Equiv.Perm (Fin Γ.number) => ‖(fun k => D.value q.1 q.2 (π k)) - D.value t u‖
  have hπu : (fun k => D.value t u (π (t, u) k)) = D.value t u := by
    simpa [sub_eq_zero] using hπ (t, u) 1
  let e : (Fin (Module.finrank ℝ (ℝ × (Fin Γ.number → Fin N → ℝ))) → ℝ) ≃L[ℝ]
    ℝ × (Fin Γ.number → Fin N → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp)
  refine ⟨_, fun k y => movedField R (J₀ (e y).1) ((e y).2 k),
    fun q => e.symm (q.1, fun k => D.value q.1 q.2 (π q k)), fun k hk => ?_, ?_, ?_⟩
  · simp only [e.apply_symm_apply, hπu]
    have h1 : Γ.branch t u k = fun _ => movedField R (J₀ t) (D.value t u k) := by
      funext p
      rw [h.branch_eq t u hu, Labels.value_eq hD hu k p]
    refine ⟨?_, congrFun h1 p₀ ▸ hΓ k p₀, h1 ▸ hk⟩
    refine IsSmoothFamily.comp (J' := fun y : ℝ × (Fin N → ℝ) => movedField R (J₀ y.1) y.2)
      (g := fun y => ((e y).1, (e y).2 k)) ?_ univ_mem (ContDiff.contDiffOn (by fun_prop))
    simp only [e.apply_symm_apply]
    refine h.isWindowed.isTemplate.isSmoothFamily_movedField hJ₀ fun x => ?_
    rw [Labels.value_eq hD hu k p₀]
    exact (hr' t u k p₀ _ (by simpa using hr.le)).2 x
  · refine (e.symm.continuous.tendsto _).comp (tendsto_iSup.2 fun P => tendsto_map'_iff.2
      (tendsto_fst.prodMk_nhds (Metric.tendsto_nhds.2 fun ε hε => ?_)))
    have : Nonempty u.carrier := ⟨p₀⟩
    filter_upwards [Labels.eventually_exists_perm_value hρ hD hu P (half_pos hε)]
      with q ⟨_, π', hπ'⟩
    simp only [hπu, dist_eq_norm]
    exact ((hπ (q.1, q.2.1) π').trans ((pi_norm_le_iff_of_nonneg (half_pos hε).le).2 hπ')).trans_lt
      (half_lt_self hε)
  · refine mem_iSup.2 fun P => mem_map.2 ?_
    filter_upwards [(hρ t u P).eventually (lt_mem_nhds hu)] with q hq
    refine ⟨π (q.1, q.2.1), fun k _ p => ?_⟩
    simp only [e.apply_symm_apply]
    rw [h.branch_eq _ _ hq, Labels.value_eq hD hq]

/-- Near a fixed solution the time is the parameter of the branches. -/
theorem IsFixed.hasModel {o : Orientation (𝓡 3) M}
    {closes : C(Circle, OrientedFrameBundle o) → Prop} (hJ₀ : IsSmoothFamily J₀ t) {O : Set X}
    {Q : ℝ × BareMap (range i) → Fin Γ.number → Prop} (h : IsFixed closes O Γ Q t u) :
    HasModel Γ t u := by
  obtain ⟨-, N, R, c, hR, hc, ⟨G, hG, huG, h1⟩, h2⟩ := h
  refine ⟨1, fun k y => movedField R (J₀ (y 0)) (c k (y 0)), fun q _ => q.1, fun k hk => ?_, ?_, ?_⟩
  · obtain ⟨h3, h4, ⟨s, hs⟩, -⟩ := h2 k hk
    exact ⟨IsSmoothFamily.comp (J' := fun s => movedField R (J₀ s) (c k s))
      (g := fun y : Fin 1 → ℝ => y 0) (hR.isTemplate.isSmoothFamily_movedPath hJ₀ (hc k) h3)
        univ_mem (ContDiff.contDiffOn (by fun_prop)), h4, hs.isHolomorphic⟩
  · exact tendsto_pi_nhds.2 fun _ => tendsto_iSup.2 fun P => tendsto_map'_iff.2 tendsto_fst
  · filter_upwards [mem_nearbyAt_of_isOpen hG huG] with q hq
    exact (h1 q hq).imp fun π hπ k hk p => (hπ k hk).2 p _ mem_connectedComponent

end BareCurves
