/-
Away from boundedly many heights a curve over the strip is nearly constant.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.Convergence

/-!
# Quiet heights

The square integral of the density of a curve with bounded multiplicities is bounded, so it can
exceed a given amount in boundedly many disjoint windows of height two only.  At the other heights
the surface image of every part over a disc of a fixed radius is small.  This is the quantum of the
levels: there are boundedly many, and between them the curve is nearly constant.

## Main results

* `BorderedFloer.Strips.exists_quiet_heights`: the boundedly many heights.
* `BorderedFloer.Strips.exists_quiet_matched`: the same for the tautological maps.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal Real
open Set Filter MeasureTheory HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {e : H.Surface → G}
  {J : H.StructureFamily}

/-- **Quiet heights.**  There is a radius and for every `ε` a number such that every curve with
multiplicities at most `M` has at most that many heights off whose neighbourhoods of radius two the
surface image of every part over a disc of that radius has diameter at most `ε`. -/
theorem exists_quiet_heights
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : H.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : IsInvariantI g) {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, G) 1 e) (hinj : Function.Injective e) (M : ℕ) :
    ∃ δ > 0, ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ (x y : H.Generator)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))
      (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace (EuclideanHalfSpace 2) X)
      (Pm Pp E : Set X) (u : X → H.Surface) (v : X → ℂ) (n : H.Surface → ℤ),
      H.IsEmbeddedCurve J x y ρs Pm Pp E u v → H.IsDomain u n →
      (∀ a ∉ H.alphaSet ∪ H.betaSet, n a ≤ M) →
      ∃ T : Finset ℝ, T.card ≤ K ∧ ∀ z : ℂ, (∀ t ∈ T, 2 ≤ |z.im - t|) →
        ∀ P : Set X, IsPreconnected P → P ⊆ (𝓡∂ 2).interior X → MapsTo v P (Metric.ball z δ) →
          ∀ p ∈ P, ∀ q ∈ P, dist (e (u p)) (e (u q)) ≤ ε := by
  classical
  obtain ⟨C, hC⟩ := exists_density hg hJ he
  refine ⟨Real.exp (-2) * (Real.exp (-2) * (1 / 4) / 2), by positivity, fun ε hε => ?_⟩
  obtain ⟨η, hη, hsmall⟩ := exists_image_small_of_energy hJ he.continuous hinj hε
  set ħ : ℝ := η ^ 2 / (8 * π) with hħdef
  have hħ : 0 < ħ := by positivity
  refine ⟨⌈C * M / ħ⌉₊, fun x y ρs X _ _ Pm Pp E u v n h hn hM => ?_⟩
  obtain ⟨B, ρ, hB, hρm, hρE, hsheet⟩ := hC x y ρs X _ _ Pm Pp E u v n M h hn hM
  set W : ℝ → Set ℂ := fun t => {w : ℂ | w.re ∈ Ioo (0 : ℝ) 1} ∩ {w | |w.im - t| < 1}
  have hWm : ∀ t, MeasurableSet (W t) := fun t =>
    ((isOpen_Ioo.preimage Complex.continuous_re).inter
      (isOpen_lt (by fun_prop) continuous_const)).measurableSet
  -- separated heights with much energy
  let Bad : Finset ℝ → Prop := fun T => (∀ t ∈ T, ENNReal.ofReal ħ < ∫⁻ w in W t, ρ w ^ 2) ∧
    (T : Set ℝ).Pairwise fun a b => 2 ≤ |a - b|
  have hbound : ∀ T, Bad T → T.card ≤ ⌈C * M / ħ⌉₊ := fun T ⟨hT, hsep⟩ => by
    have hdisj : (T : Set ℝ).PairwiseDisjoint W := fun a ha b hb hne => disjoint_left.2
      fun w hwa hwb => by
        have h1 : |w.im - a| < 1 := hwa.2
        have h2 : |w.im - b| < 1 := hwb.2
        have := hsep ha hb hne
        linarith [abs_sub_le a w.im b, abs_sub_comm a w.im]
    have hsum : ENNReal.ofReal (T.card * ħ) ≤ ENNReal.ofReal (C * M) := by
      rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← nsmul_eq_mul,
        ← Finset.sum_const, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_natCast,
        ENNReal.ofReal_coe_nnreal]
      refine (Finset.sum_le_sum fun t ht => (hT t ht).le).trans ?_
      rw [← lintegral_biUnion_finset hdisj fun t _ => hWm t]
      exact (lintegral_mono_set (iUnion₂_subset fun t _ => inter_subset_left)).trans hρE
    have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hsum
    exact_mod_cast ((le_div_iff₀ hħ).2 h2).trans (Nat.le_ceil _)
  set P : ℕ → Prop := fun m => ∃ T, Bad T ∧ T.card = m
  obtain ⟨T, hT, hcard⟩ : P (Nat.findGreatest P ⌈C * M / ħ⌉₊) :=
    Nat.findGreatest_spec (P := P) (Nat.zero_le _) ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  refine ⟨T, hbound T hT, fun z hz Q hQ hQi hQv p hp q hq => hsmall 2 one_le_two x y ρs X _ _ Pm Pp
    E u v h B ρ hB hρm hsheet z ?_ Q hQ hQi hQv p hp q hq⟩
  rw [show ((2 : ℝ) - 1) * η ^ 2 / (8 * π) = ħ by rw [hħdef]; ring]
  by_contra! hbad
  have hzT : z.im ∉ T := fun h' => by
    have := hz _ h'
    rw [sub_self, abs_zero] at this
    linarith
  have hT' : Bad (insert z.im T) := by
    refine ⟨fun t ht => ?_, ?_⟩
    · rcases Finset.mem_insert.1 ht with rfl | ht
      · exact hbad
      · exact hT.1 t ht
    · rw [Finset.coe_insert]
      exact hT.2.insert fun b hb _ => ⟨hz b hb, by rw [abs_sub_comm]; exact hz b hb⟩
  have h1 := Nat.le_findGreatest (P := P) (hbound _ hT') ⟨_, hT', rfl⟩
  rw [Finset.card_insert_of_notMem hzT, ← hcard] at h1
  omega

/-- **Quiet heights of tautological maps.**  Off the neighbourhoods of radius two of boundedly
many heights the tuples of a tautological map at points less than a fixed radius apart are matched
up to `ε`. -/
theorem exists_quiet_matched
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : H.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : IsInvariantI g) {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, G) 1 e) (hinj : Function.Injective e) (M : ℕ) :
    ∃ δ > 0, ∀ ε > (0 : ℝ), ∃ K : ℕ, ∀ (x y : H.Generator)
      (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))
      (w : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)),
      IsCurveMap H J x y ρs M w → ∃ T : Finset ℝ, T.card ≤ K ∧ ∀ p ∈ closedStrip,
        (∀ t ∈ T, 2 ≤ |p.2 - t|) → ∀ p' ∈ closedStrip, dist p p' < δ →
          IsMatched e ε (stripForm w p) (stripForm w p') := by
  obtain ⟨δ, hδ, hall⟩ := exists_quiet_heights hg hJ he hinj M
  refine ⟨δ / 4, by positivity, fun ε hε => ?_⟩
  obtain ⟨K, hK⟩ := hall ε hε
  refine ⟨K, fun x y ρs w hw => ?_⟩
  obtain ⟨X, _, _, Pm, Pp, E, u, v, n, h, hn, hM, hT⟩ := hw
  obtain ⟨T, hTK, hquiet⟩ := hK x y ρs X inferInstance inferInstance Pm Pp E u v n h hn hM
  exact ⟨T, hTK, fun p hp hpT p' hp' hpp => isMatched_of_image_small h hT he.continuous hδ hp
    (hquiet _ fun t ht => by simpa using hpT t ht) hp' hpp⟩

end BorderedFloer.Strips
