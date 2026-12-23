import Canon.Lemmas.BareCurves.Confinement
import Canon.Lemmas.BareCurves.Double
import Canon.Lemmas.BareCurves.DoubleGenus
import Canon.Lemmas.BareCurves.Limit
import Canon.Lemmas.BareCurves.LimitApproach
import Canon.Lemmas.BareCurves.LimitBare
import Canon.Lemmas.BareCurves.RealCover
import Canon.Lemmas.BareCurves.ResolvingPoints
import Canon.Lemmas.BareCurves.Taut

/-!
# Compactness of tame maps

Tame maps in a compact set, of bounded area and with bounded Euler characteristic, have a limit
along each ultrafilter: a bare map, reached away from finitely many points.  The doubles of the
domains are covers of the sphere with a bounded number of sheets and branch values, so the doubles
have a limit; components on which the limit is constant are dropped.

## Main results

* `BareCurves.exists_tendsto_approach`
-/

open AlgebraicTopology Filter Manifold MeasureTheory Module Set SkeinCount Topology
open scoped ComplexConjugate ContDiff

noncomputable section

namespace BareCurves

open Double (upper lower fold swap)

section

variable {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] [RiemannSurface D]

/-- More branch values. -/
theorem IsBranchedCover.mono {f : D → ℂ} {P : Finset D} {Z Z' : Finset ℂ} {d : ℕ}
    (h : IsBranchedCover f P Z d) (hZ : Z ⊆ Z') : IsBranchedCover f P Z' d :=
  { h with
    isLocalDiffeomorphAt := fun x hx hfx => h.isLocalDiffeomorphAt x hx fun h' => hfx (hZ h')
    encard_eq := fun w hw => h.encard_eq w fun h' => hw (hZ h') }

/-- More points resolve a measure, too. -/
theorem IsResolved.mono {ħ : ℝ} {Z Z' : Finset ℂ} {ν : Measure ℂ} (h : IsResolved ħ Z ν)
    (hZ : Z ⊆ Z') : IsResolved ħ Z' ν := fun c r R h' => h c r R fun z hz => h' z (hZ hz)

end

variable {X : Type} [TopologicalSpace X]

/-- For the limit of a family along an ultrafilter a large part of the family is enough. -/
theorem exists_tendsto_of_mem {L : Set X} {p : BareMap L → Prop} {α : Type*} (l : Ultrafilter α)
    {u : α → BareMap L} [∀ k, Nonempty (u k).carrier] {A : Set α} (hA : A ∈ l)
    (h : ∀ l' : Ultrafilter A,
      ∃ (v : BareMap L) (P : Finset v.carrier) (ψ : ∀ k : A, v.carrier → (u k).carrier),
        Tendsto (fun k : A => (⟨u k, ψ k⟩ : Σ v' : BareMap L, v.carrier → v'.carrier)) l'
          (v.exactApproach P) ∧ p v) :
    ∃ (v : BareMap L) (P : Finset v.carrier) (ψ : ∀ k, v.carrier → (u k).carrier),
      Tendsto (fun k => (⟨u k, ψ k⟩ : Σ v' : BareMap L, v.carrier → v'.carrier)) l
        (v.exactApproach P) ∧ p v := by
  classical
  obtain ⟨v, P, ψ, h1, h2⟩ := h (l.comap Subtype.val_injective (by rwa [Subtype.range_coe]))
  refine ⟨v, P, fun k => if hk : k ∈ A then ψ ⟨k, hk⟩ else fun _ => Classical.arbitrary _,
    fun S hS => ?_, h2⟩
  obtain ⟨T, hT, hTS⟩ := h1 hS
  refine Filter.mem_map.2 (mem_of_superset (inter_mem hT hA) fun k hk => ?_)
  have := hTS (show (⟨k, hk.2⟩ : A) ∈ Subtype.val ⁻¹' T from hk.1)
  simpa only [mem_preimage, dif_pos hk.2] using this

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [FiniteDimensional ℝ V] {σ : SymplecticForm 𝓘(ℝ, E) X}

/-- The limit of maps whose doubles are covers with the same number of sheets. -/
theorem exists_tendsto_approach_of_isBranchedCover {w : X → V}
    (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w) {i : M → X}
    (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) {K : Set X}
    (hK : IsCompact K) (C a : ℝ) {α : Type*} (l : Ultrafilter α)
    (u : α → BareMap (range i)) [∀ k, Nonempty (u k).carrier]
    (hu : ∀ k, IsTameMap σ (u k) w C) (hu' : ∀ k p, (u k).toFun p ∈ K)
    (ha : ∀ k, area (u k) σ ≤ a) {f : ∀ k, Double (u k).carrier → ℂ}
    {P : ∀ k, Finset (Double (u k).carrier)} {Z : α → Finset ℂ} {d N : ℕ}
    (hf : ∀ k, IsBranchedCover (f k) (P k) (Z k) d) (hN : ∀ k, (Z k).card ≤ N)
    (hP : ∀ k x, swap x ∈ P k ↔ x ∈ P k) (hfτ : ∀ k, ∀ x ∉ P k, f k (swap x) = conj (f k x))
    (hZ : ∀ k, ∀ z ∈ Z k, conj z ∈ Z k) :
    ∃ (v : BareMap (range i)) (P : Finset v.carrier) (ψ : ∀ k, v.carrier → (u k).carrier),
      Tendsto (fun k => (⟨u k, ψ k⟩ : Σ v' : BareMap (range i), v.carrier → v'.carrier)) l
        (v.exactApproach P) ∧ ∀ p, v.toFun p ∈ K := by
  classical
  obtain ⟨ħ, η, C', hħ, hη, htaut⟩ := exists_isTaut hw hi hc hK C
  obtain ⟨δ, hδ, hsize⟩ := exists_le_norm_sub hw hi hc hK C
  choose μ hμ using fun k => (hu k).exists_isAreaMeasure
  let _ (k : α) : MeasurableSpace (Double (u k).carrier) := borel _
  have _ (k : α) : BorelSpace (Double (u k).carrier) := ⟨rfl⟩
  have _ (k : α) : Nonempty (Double (u k).carrier) := ⟨upper (Classical.arbitrary _)⟩
  let ν (k : α) : Measure (Double (u k).carrier) :=
    (μ k).map upper + (μ k).map (swap ∘ upper)
  let g (k : α) (x : Double (u k).carrier) : V := w ((u k).toFun (fold x))
  have hgτ (k : α) (x : Double (u k).carrier) : g k (swap x) = g k x := by
    simp only [g, Double.fold_swap]
  have hg (k : α) : IsTaut ħ η C' (ν k) (g k) := htaut (u k) (hu k) (hu' k) (μ k) (hμ k)
    Double.isRealStructure_swap Double.isHalf_upper (g k) (fun s => rfl) (hgτ k)
  have hm (k : α) : Measurable (upper : (u k).carrier → Double (u k).carrier) ∧
      Measurable (swap ∘ upper : (u k).carrier → Double (u k).carrier) :=
    ⟨Double.isClosedEmbedding_upper.continuous.measurable,
      Double.isClosedEmbedding_lower.continuous.measurable⟩
  have _ (k : α) : IsFiniteMeasure (μ k) := (hμ k).1
  have _ (k : α) : IsFiniteMeasure (ν k) := inferInstance
  have _ (k : α) : NullSingletonClass (ν k) := by
    have := (hu k).nullSingletonClass (hμ k)
    refine ⟨fun x => ?_⟩
    rw [Measure.add_apply, Measure.map_apply (hm k).1 (measurableSet_singleton x),
      Measure.map_apply (hm k).2 (measurableSet_singleton x)]
    exact (congrArg₂ (· + ·)
      ((subsingleton_singleton.preimage Double.isClosedEmbedding_upper.injective).measure_zero _)
      ((subsingleton_singleton.preimage Double.isClosedEmbedding_lower.injective).measure_zero
        _)).trans (add_zero 0)
  have hν (k : α) : (ν k).real univ ≤ 2 * a := by
    rw [measureReal_add_apply, map_measureReal_apply (hm k).1 .univ,
      map_measureReal_apply (hm k).2 .univ, preimage_univ, preimage_univ, (hμ k).real_univ]
    linarith [ha k]
  obtain ⟨N', hN'⟩ := exists_isResolved (hħ (2 * d)) (2 * a)
  choose R hRc hR using fun k => hN' ((ν k).map (f k)) inferInstance (by
    refine le_trans ?_ (hν k)
    by_cases h : AEMeasurable (f k) (ν k)
    · rw [Measure.real, Measure.map_apply_of_aemeasurable h .univ, preimage_univ]
      rfl
    · rw [Measure.map_of_not_aemeasurable h]
      simp)
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hw.isEmbedding.continuous.continuousOn
  obtain ⟨Y, _, _, _, _, σ', Q, h, ψ, H⟩ := exists_isLimit (l := l) (N := N + 2 * N')
    (Z := fun k => Z k ∪ (R k ∪ (R k).image conj)) (fun k => Double.isRealStructure_swap)
    (fun k => (hf k).mono Finset.subset_union_left) (fun k => by
      have h1 := Finset.card_union_le (Z k) (R k ∪ (R k).image conj)
      have h2 := Finset.card_union_le (R k) ((R k).image conj)
      have h3 := Finset.card_image_le (s := R k) (f := (conj : ℂ → ℂ))
      have h4 := hN k
      have h5 := hRc k
      omega)
    hP hfτ (fun k z hz => by
      simp only [Finset.mem_union, Finset.mem_image] at hz ⊢
      rcases hz with hz | hz | ⟨z, hz, rfl⟩
      · exact Or.inl (hZ k z hz)
      · exact Or.inr (Or.inr ⟨z, hz, rfl⟩)
      · exact Or.inr (Or.inl (by rwa [Complex.conj_conj])))
    hν hη hg hgτ (fun k x => hB _ (hu' k _)) fun k => (hR k).mono
      (Finset.subset_union_left.trans Finset.subset_union_right)
  obtain ⟨Y', _, _, _, _, σ', Q', h', ψ', H', hY'⟩ := H.exists_ne (fun k => (hg k).continuous) hδ
    fun k x => by
      obtain ⟨s, rfl⟩ | ⟨s, rfl⟩ := Double.upper_or_lower x <;>
        obtain ⟨q, hq, hqs⟩ := hsize (u k) (hu k) (hu' k) s
      · exact ⟨upper q, Double.isClosedEmbedding_upper.continuous.image_connectedComponent_subset s
          (mem_image_of_mem _ hq), hqs⟩
      · exact ⟨lower q, Double.isClosedEmbedding_lower.continuous.image_connectedComponent_subset s
          (mem_image_of_mem _ hq), hqs⟩
  exact H'.exists_tendsto_approach hw.isEmbedding hK hc hu' (fun k => Double.isHalf_upper)
    (fun k s => rfl) hY'

/-- **Compactness**: a family of tame maps in a compact set, of bounded area and with bounded Euler
characteristic, has a limit. -/
theorem exists_tendsto_approach {w : X → V} (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    {i : M → X} (hi : σ.IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i)) {K : Set X}
    (hK : IsCompact K) (C a : ℝ) (n : ℤ) {α : Type*} (l : Ultrafilter α)
    (u : α → BareMap (range i)) [∀ k, Nonempty (u k).carrier]
    (hu : ∀ k, IsTameMap σ (u k) w C) (hu' : ∀ k p, (u k).toFun p ∈ K)
    (ha : ∀ k, area (u k) σ ≤ a) (hn : ∀ k, n ≤ eulerCharacteristic (u k).carrier) :
    ∃ (v : BareMap (range i)) (P : Finset v.carrier) (ψ : ∀ k, v.carrier → (u k).carrier),
      Tendsto (fun k => (⟨u k, ψ k⟩ : Σ v' : BareMap (range i), v.carrier → v'.carrier)) l
        (v.exactApproach P) ∧ ∀ p, v.toFun p ∈ K := by
  obtain ⟨ħ, hħ, hcomp⟩ := exists_forall_mul_card_le hw hi hc hK C
  set c := ⌊a / ħ⌋₊
  have h1 (k : α) : Nat.card (ConnectedComponents (u k).carrier) ≤ c := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀' hħ]
    exact (hcomp (u k) (hu k) (hu' k)).2.trans (ha k)
  obtain ⟨N, hN⟩ := exists_isBranchedCover (2 * c) (2 * c - n).toNat
  have h2 (k : α) := finrank_holomorphicOneForms_eq (S := (u k).carrier)
    Double.isRealStructure_swap Double.isHalf_upper
  choose f P Z d hf hd hZ hP hfτ hZτ using fun k => hN (Double (u k).carrier) swap
    Double.isRealStructure_swap ((h2 k).2.trans (Nat.mul_le_mul_left 2 (h1 k))) (by
      have h3 := h1 k
      have h4 := hn k
      obtain ⟨h5, h6⟩ := h2 k
      omega)
  obtain ⟨d₀, -, hd₀⟩ := (l.eventually_exists_mem_iff (P := fun d₀ k => d k = d₀)
    (finite_Iic N)).1 (Eventually.of_forall fun k => ⟨d k, hd k, rfl⟩)
  exact exists_tendsto_of_mem l (A := {k | d k = d₀}) hd₀ fun l' =>
    exists_tendsto_approach_of_isBranchedCover hw hi hc hK C a l' (fun k => u k) (fun k => hu k)
      (fun k => hu' k) (fun k => ha k) (fun k => k.2 ▸ hf k) (fun k => hZ k) (fun k => hP k)
      (fun k => hfτ k) fun k => hZτ k

end BareCurves

end
