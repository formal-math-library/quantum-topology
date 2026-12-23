/-
Weights of the branches of all maps near finitely many curves.
-/
import Canon.Lemmas.BareCurves.FiniteSolutions
import Canon.Lemmas.BareCurves.Freezing.Classes
import Canon.Lemmas.BareCurves.LabelOrders
import Canon.Lemmas.BareCurves.Labels.Near
import Canon.Lemmas.BareCurves.Sheets.SeparateCurves

/-!
# Weights of branches

For finitely many immersed maps, no two of them isomorphic, there are continuous weights of the
branches of all maps: near each branch of one of these maps one weight is one, and the others are
zero.

## Main results

* `BareCurves.Labels.exists_weights_path`: the weights, for maps at different times.
* `BareCurves.Labels.exists_weights`: the weights, without times.
-/

open Filter Function Manifold Metric Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

/-- Finitely many points of a metric space have continuous functions that are one near them, with
disjoint supports in given neighbourhoods. -/
private theorem exists_bumps {Y ι : Type*} [MetricSpace Y] [Finite ι] {c : ι → Y}
    (hc : Injective c) {O : ι → Set Y} (hO : ∀ a, O a ∈ 𝓝 (c a)) :
    ∃ b : ι → Y → ℝ, (∀ a, Continuous (b a)) ∧ (∀ a y, b a y ∈ Icc (0 : ℝ) 1) ∧
      (∀ a y, b a y ≠ 0 → y ∈ O a) ∧ (∀ a a' y, b a y ≠ 0 → b a' y ≠ 0 → a = a') ∧
        ∃ r > 0, ∀ a, ∀ y ∈ ball (c a) r, b a y = 1 := by
  obtain ⟨r, ⟨h1, h0⟩, hr⟩ : ∃ r, ((∀ a a', a ≠ a' → 4 * r < dist (c a) (c a')) ∧
      ∀ a, ball (c a) (2 * r) ⊆ O a) ∧ 0 < r := by
    have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a a', a ≠ a' → 4 * r < dist (c a) (c a') :=
      eventually_all.2 fun a => eventually_all.2 fun a' => by
        by_cases h : a = a'
        · simp [h]
        · exact nhdsWithin_le_nhds ((ContinuousAt.eventually_lt (by fun_prop) continuousAt_const
            (by simpa using hc.ne h)).mono fun r hr _ => hr)
    have h2 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ a, ball (c a) (2 * r) ⊆ O a := eventually_all.2 fun a => by
      obtain ⟨s, hs, h⟩ := Metric.mem_nhds_iff.1 (hO a)
      exact nhdsWithin_le_nhds ((ContinuousAt.eventually_lt (f := fun r => 2 * r) (by fun_prop)
        continuousAt_const (by simpa using hs)).mono fun r hr => (ball_subset_ball hr.le).trans h)
    exact ((h1.and h2).and self_mem_nhdsWithin).exists
  have h2 {a y} (h : (thickenedIndicator hr (ball (c a) r) y : ℝ) ≠ 0) : dist y (c a) < 2 * r := by
    by_contra h3
    refine h ?_
    rw [thickenedIndicator_zero hr _ fun h4 => ?_, NNReal.coe_zero]
    obtain ⟨z, hz, hyz⟩ := mem_thickening_iff.1 h4
    exact h3 ((dist_triangle y z _).trans_lt (by linarith [mem_ball.1 hz]))
  refine ⟨fun a y => thickenedIndicator hr (ball (c a) r) y, fun a =>
    NNReal.continuous_coe.comp (thickenedIndicator hr _).continuous, fun a y =>
      ⟨NNReal.coe_nonneg _, NNReal.coe_le_one.2 (thickenedIndicator_le_one hr _ y)⟩,
    fun a y h => h0 a (h2 h), fun a a' y h h' => by_contra fun h3 => ?_, r, hr, fun a y hy => ?_⟩
  · linarith [h1 a a' h3, dist_triangle_left (c a) (c a') y, h2 h, h2 h']
  · exact congrArg NNReal.toReal (thickenedIndicator_one hr _ hy)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {X : Type}
  [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {i : M → X} {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {w : X → V} {N : ℕ} {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℕ}
  {u : Fin r → BareMap (range i)}

/-- **Weights** `f` of the branches of all maps, at all times.  Each weight `b` belongs to a branch
`x b` of one of the maps `u j`, and vanishes at times off `U j`; it is one on an open set `G` round
this branch, where the other weights are zero. -/
theorem Labels.exists_weights_path {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsSmoothFamily J t) (hσ : ∀ t, (σ t).IsTamed (J t)) (hσ' : IsContinuousFamily σ J)
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (D : Labels σ J (range i) N F) {t : Fin r → ℝ}
    (hu : ∀ j, IsNearlyHolomorphic (σ (t j)) (J (t j)) (u j))
    (hu' : ∀ j p, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (u j).toFun p))
    (huS : ∀ j, ∃ S : Set (u j).carrier, S.Finite ∧
      ∀ p ∉ S, ∀ q, (u j).toFun q = (u j).toFun p → q = p)
    (hne : ∀ j j', t j = t j' → (u j).IsIsomorphic (u j') → j = j')
    {U : Fin r → Set ℝ} (hU : ∀ j, U j ∈ 𝓝 (t j)) :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → Fin r × Fin N)
      (f : ℝ → BareMap (range i) → Fin N → ι → ℝ) (G : ℝ → BareMap (range i) → Fin N → ι → Prop),
      D.IsContinuous f ∧
      (∀ t v k b, f t v k b ∈ Icc (0 : ℝ) 1) ∧ (∀ t v k, ∑ b, f t v k b ≤ 1) ∧
      (∀ t v k b, f t v k b ≠ 0 → t ∈ U (x b).1) ∧
      (∀ t v k b, G t v k b → f t v k b = 1 ∧ ∀ b' ≠ b, f t v k b' = 0) ∧
      (∀ t v k b, G t v k b → ∀ P, ∀ᶠ y in D.near t v k P, G y.1.1 y.1.2.1 y.2 b) ∧
      ∀ j k, ∃ b, G (t j) (u j) k b ∧
        ∃ k', x b = (j, k') ∧ D.label (t j) (u j) k' = D.label (t j) (u j) k := by
  choose S hS huS using huS
  choose m I hI hI' using fun j => D.exists_isContinuous hw hJ hσ hσ' hi hc (hu j) (hu' j) (hS j)
    (huS j)
  have hsep (j j') : ∃ g : ℝ → BareMap (range i) → ℝ, IsMapContinuous σ J (range i) g ∧
      (t j = t j' → j ≠ j' → g (t j) (u j) ≠ g (t j') (u j')) := by
    by_cases hj : t j = t j' ∧ j ≠ j'
    · have h1 (j) (p) (_ : p ∈ (𝓡∂ 2).interior (u j).carrier) :
          ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) (u j).toFun q) := .of_forall (hu' j)
      obtain ⟨g, hg, hg'⟩ := Sheets.exists_tendsto_ne hw hJ hσ hσ' hi hc (hu j) (hj.1 ▸ hu j')
        (h1 j) (h1 j') (mt (hne j j' hj.1) hj.2)
      exact ⟨g, hg, fun h _ => h ▸ hg'⟩
    · exact ⟨fun _ _ => 0, fun _ _ _ => tendsto_const_nhds, fun h h' => absurd ⟨h, h'⟩ hj⟩
  choose g hg hg' using hsep
  let Θ (s : ℝ) (v : BareMap (range i)) (k : Fin N) :
      ℝ × (∀ j, Fin (m j) → ℝ) × (Fin r → Fin r → ℝ) :=
    (s, fun j => I j s v k, fun j j' => g j j' s v)
  have hΘ : D.IsContinuous Θ := fun s v k P => by
    have h1 : Tendsto Prod.fst (D.near s v k P) (𝓝 s ×ˢ nearly (σ s) (J s) v P) :=
      tendsto_fst.mono_left inf_le_left
    exact (tendsto_fst.comp h1).prodMk_nhds ((tendsto_pi_nhds.2 fun j => hI j s v k P).prodMk_nhds
      (tendsto_pi_nhds.2 fun j => tendsto_pi_nhds.2 fun j' => (hg j j' s v P).comp h1))
  choose x hx using fun c : range (fun x : Fin r × Fin N => Θ (t x.1) (u x.1) x.2) => c.2
  obtain ⟨b, hb, hb', hbU, hbb, ε, hε, hb₁⟩ := exists_bumps
    (c := (Subtype.val : range (fun x : Fin r × Fin N => Θ (t x.1) (u x.1) x.2) → _))
      Subtype.val_injective (O := fun c => Prod.fst ⁻¹' U (x c).1) fun c =>
        continuous_fst.continuousAt.preimage_mem_nhds (by
          rw [← hx c]
          exact hU _)
  have := Fintype.ofFinite (range (fun x : Fin r × Fin N => Θ (t x.1) (u x.1) x.2))
  refine ⟨_, this, x, fun s v k c => b c (Θ s v k), fun s v k c => Θ s v k ∈ ball c.1 ε,
    fun s v k P => tendsto_pi_nhds.2 fun c => ((hb c).tendsto _).comp (hΘ s v k P),
    fun s v k c => hb' c _, fun s v k => ?_, fun s v k c hc => hbU c _ hc,
    fun s v k c hc => ⟨hb₁ c _ hc, fun c' hcc => ?_⟩,
    fun s v k c hc P => (hΘ s v k P).eventually (isOpen_ball.mem_nhds hc), fun j k =>
      ⟨⟨_, mem_range_self (j, k)⟩, mem_ball_self hε, ?_⟩⟩
  · by_cases h : ∃ c, b c (Θ s v k) ≠ 0
    · obtain ⟨c, hc⟩ := h
      exact (Fintype.sum_eq_single c fun c' h => by_contra fun h' => h (hbb _ _ _ h' hc)).trans_le
        (hb' c _).2
    · exact (Finset.sum_eq_zero fun c _ => by_contra fun h' => h ⟨c, h'⟩).trans_le zero_le_one
  · exact by_contra fun h => hcc (hbb c' c _ h (by rw [hb₁ c _ hc]; exact one_ne_zero))
  · have h := hx ⟨_, mem_range_self (j, k)⟩
    generalize x ⟨_, mem_range_self (j, k)⟩ = y at h ⊢
    obtain ⟨j', k'⟩ := y
    obtain rfl : j' = j := by_contra fun h1 => hg' j' j (congrArg Prod.fst h) h1
      (congrFun (congrFun (congrArg (fun x => x.2.2) h) j') j)
    exact ⟨k', rfl, hI' j' k' k (congrFun (congrArg (fun x => x.2.1) h) j')⟩

/-- **Weights** `f` of the branches of all maps.  Each weight `b` belongs to a branch `x b` of one
of the maps `u j`; it is one on an open set `G` round this branch, where the other weights are
zero. -/
theorem Labels.exists_weights {σ : SymplecticForm 𝓘(ℝ, E) X} {J : EndoField E X}
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) (hJ : IsAlmostComplexStructure J)
    (hσ : σ.IsTamed J) (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    (D : Labels (fun _ : Unit => σ) (fun _ => J) (range i) N F) (hu : ∀ j, IsClean E (u j))
    (hu' : ∀ j, IsNearlyHolomorphic σ J (u j)) (hne : ∀ j j', (u j).IsIsomorphic (u j') → j = j') :
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → Fin r × Fin N) (f : BareMap (range i) → Fin N → ι → ℝ)
      (G : BareMap (range i) → Fin N → ι → Prop), D.IsContinuous (fun _ => f) ∧
      (∀ v k b, f v k b ∈ Icc (0 : ℝ) 1) ∧ (∀ v k, ∑ b, f v k b ≤ 1) ∧
      (∀ v k b, G v k b → f v k b = 1 ∧ ∀ b' ≠ b, f v k b' = 0) ∧
      (∀ v k b, G v k b → ∀ P, ∀ᶠ y in D.near () v k P, G y.1.2.1 y.2 b) ∧
      ∀ j k, ∃ b, G (u j) k b ∧ ∃ k', x b = (j, k') ∧ D.label () (u j) k' = D.label () (u j) k := by
  obtain ⟨D', hD⟩ := D.exists_comap (continuous_const : Continuous fun _ : ℝ => ())
  have hnear := Labels.tendsto_near_comap (D := D') (D' := D)
    (continuous_const : Continuous fun _ : Unit => (0 : ℝ)) fun _ => (hD 0).symm
  obtain ⟨ι, hι, x, f, G, hf, hf', hf1, -, hG, hG', hb⟩ := D'.exists_weights_path (u := u)
    (t := fun _ => 0) (U := fun _ => univ) hw (fun t => ⟨univ, univ_mem, fun _ _ => hJ,
      (hJ.contMDiff.comp contMDiff_snd).contMDiffOn⟩) (fun _ => hσ)
    (isContinuousFamily_of_isTamed hσ) (fun _ => hi) hc hu' (fun j => (hu j).2.2.1)
    (fun j => ⟨∅, finite_empty, fun p _ q h => (hu j).2.1 h⟩) (fun j j' _ => hne j j')
    fun _ => univ_mem
  exact ⟨ι, hι, x, f 0, G 0, fun _ v k P => (hf 0 v k P).comp (hnear () v k P), hf' 0, hf1 0, hG 0,
    fun v k b h P => (hnear () v k P).eventually (hG' 0 v k b h P), by simpa [hD] using hb⟩

end BareCurves
