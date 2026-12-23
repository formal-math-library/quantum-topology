/-
The curves of a bordered diagram as branches, and sums over their crossings.
-/
import Canon.Lemmas.BorderedFloer.Crossings
import Canon.Lemmas.BorderedFloer.IndexAdditivity.Crossing

/-!
# The curves of a bordered diagram as branches

Away from the puncture each α-curve, and everywhere each β-circle, is near each of its points the
set of its family.  The crossings are met once on either family, so a sum over the crossing angles
of one family is a sum over the crossings.

## Main results

* `BorderedFloer.IndexAdditivity.isBranch_alphaCurve`, `BorderedFloer.IndexAdditivity.isBranch_beta`.
* `BorderedFloer.IndexAdditivity.exists_sum_crossings`: sums over crossing angles.
-/

noncomputable section

open Set Filter Topology HeegaardFloer BorderedFloer.DomainFiniteness
open scoped Manifold ContDiff Real

namespace BorderedFloer.IndexAdditivity

variable {k : ℕ} {Z : PointedMatchedCircle k} (H : AnalyticBorderedDiagram Z)

/-- An embedded curve that is all of a set near one of its regular points is a branch there. -/
theorem isBranch_of_isEmbedding {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] {A : Set S} {c : Circle → S} (hc : Topology.IsEmbedding c) {θ : ℝ}
    (hs : ∀ᶠ s in 𝓝 (Circle.exp θ), ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c s)
    (hv : velocity c (Circle.exp θ) ≠ 0) (hsub : range c ⊆ A)
    (hA : ∀ᶠ x in 𝓝 (c (Circle.exp θ)), x ∈ A → x ∈ range c) : IsBranch A c θ where
  smooth := (Circle.exp.continuous.tendsto θ).eventually hs |>.mono fun a ha =>
    ContMDiffAt.comp a (g := c) (ha.of_le (by simp))
      ((contMDiff_circleExp.of_le le_top).contMDiffAt)
  velocity_ne := hv
  subset := hsub
  near ρ hρ := by
    obtain ⟨O, hO, hOc⟩ := hc.isInducing.isOpen_iff.1
      (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap _ (Metric.isOpen_ball (x := θ) (ε := ρ)))
    have hθO : c (Circle.exp θ) ∈ O := by
      have : Circle.exp θ ∈ c ⁻¹' O := hOc.symm ▸ ⟨θ, Metric.mem_ball_self hρ, rfl⟩
      exact this
    filter_upwards [hO.mem_nhds hθO, hA] with x hx hxA hmem
    obtain ⟨s, rfl⟩ := hxA hmem
    obtain ⟨a, ha, rfl⟩ : s ∈ Circle.exp '' Metric.ball θ ρ := hOc ▸ hx
    exact ⟨a, by simpa [Real.dist_eq] using ha, rfl⟩

/-- An α-curve runs in the lower set. -/
theorem range_alphaCurve_subset (i : Fin H.alphaCount ⊕ Fin (2 * k)) :
    range (alphaCurve H i) ⊆ H.alphaSet := by
  rintro _ ⟨s, rfl⟩
  rcases i with i | i
  · exact Or.inl (Or.inr (mem_iUnion.2 ⟨i, s, rfl⟩))
  · exact Or.inr (mem_iUnion.2 ⟨i, s, rfl⟩)

/-- An α-curve is a branch of the lower set off the puncture. -/
theorem isBranch_alphaCurve (i : Fin H.alphaCount ⊕ Fin (2 * k)) {θ : ℝ}
    (h : alphaCurve H i (Circle.exp θ) ≠ H.puncture) :
    IsBranch H.alphaSet (alphaCurve H i) θ := by
  obtain ⟨hemb, hsm⟩ := alphaCurve_spec H i
  exact isBranch_of_isEmbedding hemb
    ((hemb.continuous.continuousAt.eventually_ne h).mono fun s hs => (hsm s hs).1)
    (hsm _ h).2 (range_alphaCurve_subset H i)
    (eventually_mem_range_alphaCurve H h (mem_range_self _))

/-- A β-circle is a branch of the upper set. -/
theorem isBranch_beta (j : Fin H.genus) (θ : ℝ) : IsBranch H.betaSet (H.beta j) θ :=
  isBranch_of_isEmbedding (H.circle_spec.1 j).1.isEmbedding
    (Eventually.of_forall fun s => (H.circle_spec.1 j).1.contMDiff s)
    (velocity_ne_zero (H.circle_spec.1 j).1 _) (subset_iUnion (fun j => range (H.beta j)) j)
    (eventually_mem_range_beta H (mem_range_self _))

/-- The lower and the upper curve through a crossing cross there. -/
theorem transverse_alphaCurve (i : Fin H.alphaCount ⊕ Fin (2 * k)) (j : Fin H.genus) {s t : Circle}
    (h : alphaCurve H i s = H.beta j t) :
    ((starRingEnd ℂ) (velocity (alphaCurve H i) s) * velocity (H.beta j) t).im ≠ 0 := by
  rcases i with i | i
  exacts [H.transverse.1 i j s t h, H.transverse.2 i j s t h]

/-- Only an arc passes through the puncture, at the parameter one. -/
theorem eq_one_of_alphaCurve_eq_puncture {i : Fin H.alphaCount ⊕ Fin (2 * k)} {s : Circle}
    (h : alphaCurve H i s = H.puncture) : (∃ a, i = .inr a) ∧ s = 1 := by
  rcases i with i | i
  · exact absurd ((show H.alpha i s = H.puncture from h).symm ▸ H.endChart_spec.1 :
        H.alpha i s ∈ H.endChart.source)
      (disjoint_left.1 (H.circle_spec.2.1 i).2 ⟨s, rfl⟩)
  · exact ⟨⟨i, rfl⟩, (H.arc_spec.1 i).1.injective (h.trans (H.arc_spec.1 i).2.1.symm)⟩

/-- Angles in one turn that give the same point of the circle are equal. -/
theorem circleExp_injOn_Ico : InjOn Circle.exp (Ico 0 (2 * π)) := fun a ha b hb h => by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  have hπ := Real.pi_pos
  obtain rfl : m = 0 := by
    by_contra hm0
    rcases lt_or_gt_of_ne hm0 with hneg | hpos
    · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      nlinarith [ha.1, hb.2]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hpos
      nlinarith [ha.2, hb.1]
  simpa using hm

/-- Every angle is one of the first turn and a number of whole turns. -/
theorem exists_Ico_turn (θ : ℝ) : ∃ v ∈ Ico 0 (2 * π), ∃ m : ℤ, θ = v + m * (2 * π) ∧
    Circle.exp v = Circle.exp θ := by
  refine ⟨toIcoMod Real.two_pi_pos 0 θ, by simpa using toIcoMod_mem_Ico Real.two_pi_pos 0 θ,
    toIcoDiv Real.two_pi_pos 0 θ, ?_, ?_⟩
  · have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 θ
    rw [zsmul_eq_mul] at this
    exact this.symm
  · refine Circle.exp_eq_exp.2 ⟨-toIcoDiv Real.two_pi_pos 0 θ, ?_⟩
    have := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 θ
    rw [zsmul_eq_mul] at this
    push_cast
    linarith

/-- The angles in one turn at which an injective closed curve passes a finite set. -/
theorem exists_angles {S : Type*} {c : Circle → S} (hc : Function.Injective c) (P : Finset S) :
    ∃ T : Finset ℝ, ∀ v, v ∈ T ↔ v ∈ Ico 0 (2 * π) ∧ c (Circle.exp v) ∈ P := by
  have hfin : {v | v ∈ Ico 0 (2 * π) ∧ c (Circle.exp v) ∈ P}.Finite :=
    Set.Finite.of_finite_image (P.finite_toSet.subset (image_subset_iff.2 fun v hv => hv.2))
      fun a ha b hb h => circleExp_injOn_Ico ha.1 hb.1 (hc h)
  exact ⟨hfin.toFinset, fun v => hfin.mem_toFinset⟩

/-- For disjoint injective curves through the points of a finite set, a sum over the angles at
which they pass it is a sum over the set. -/
theorem exists_sum_crossings {S ι : Type*} [Fintype ι] {c : ι → Circle → S} {P : Finset S}
    (hinj : ∀ i, Function.Injective (c i)) (hcover : ∀ p ∈ P, ∃ i s, c i s = p)
    (huniq : ∀ p ∈ P, ∀ i i', p ∈ range (c i) → p ∈ range (c i') → i = i') {T : ι → Finset ℝ}
    (hT : ∀ i v, v ∈ T i ↔ v ∈ Ico 0 (2 * π) ∧ c i (Circle.exp v) ∈ P) (G : ι → ℝ → ℤ) :
    ∃ K : S → ℤ, (∀ i, ∀ v ∈ T i, K (c i (Circle.exp v)) = G i v) ∧
      ∑ p ∈ P, K p = ∑ i, ∑ v ∈ T i, G i v := by
  classical
  have hex : ∀ p ∈ P, ∃ q : (Σ _ : ι, ℝ), q ∈ Finset.univ.sigma T ∧
      c q.1 (Circle.exp q.2) = p := by
    intro p hp
    obtain ⟨i, s, hs⟩ := hcover p hp
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective s
    obtain ⟨v, hv, m, -, hexp⟩ := exists_Ico_turn θ
    exact ⟨⟨i, v⟩, Finset.mem_sigma.2 ⟨Finset.mem_univ _, (hT i v).2 ⟨hv, by rw [hexp, hs]; exact hp⟩⟩,
      by rw [hexp, hs]⟩
  choose q hqT hqc using hex
  set K : S → ℤ := fun p => if hp : p ∈ P then G (q p hp).1 (q p hp).2 else 0 with hK
  have hone : ∀ i, ∀ v ∈ T i, ∀ hp : c i (Circle.exp v) ∈ P,
      q (c i (Circle.exp v)) hp = ⟨i, v⟩ := fun i v hv hp => by
    have hc := hqc _ hp
    have hmem := hqT _ hp
    generalize q (c i (Circle.exp v)) hp = e at hc hmem
    obtain ⟨i', v'⟩ := e
    obtain rfl : i' = i := huniq _ hp i' i ⟨_, hc⟩ (mem_range_self _)
    obtain rfl : v' = v := circleExp_injOn_Ico ((hT _ _).1 (Finset.mem_sigma.1 hmem).2).1
      ((hT _ _).1 hv).1 (hinj _ hc)
    rfl
  have hKG : ∀ i, ∀ v ∈ T i, K (c i (Circle.exp v)) = G i v := fun i v hv => by
    have hp := ((hT i v).1 hv).2
    simp only [hK, dif_pos hp, hone i v hv hp]
  refine ⟨K, hKG, ?_⟩
  rw [Finset.sum_sigma', eq_comm]
  refine Finset.sum_bij' (fun e _ => c e.1 (Circle.exp e.2)) q ?_ hqT ?_ hqc ?_
  · exact fun e he => ((hT _ _).1 (Finset.mem_sigma.1 he).2).2
  · exact fun e he => hone e.1 e.2 (Finset.mem_sigma.1 he).2 _
  · exact fun e he => (hKG e.1 e.2 (Finset.mem_sigma.1 he).2).symm

end BorderedFloer.IndexAdditivity
