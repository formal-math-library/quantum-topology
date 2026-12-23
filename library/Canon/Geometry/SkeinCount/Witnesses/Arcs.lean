/-
Weighted arcs of curves over a path of parameters.
-/
import Canon.Geometry.SkeinCount.Scheme
import Canon.Lemmas.SkeinCount.Sections
import Mathlib.Order.Monotone.Union

/-!
# Arcs of curves over a path

A continuous section of the curves over a path is a weighted arc, and so is a fold, at which two
curves of opposite weights are born.

## Main results

* `SkeinsOnBranes.PerturbationScheme.IsWeightedArc.of_section`, `….IsWeightedArc.of_fold`.
* `SkeinsOnBranes.PerturbationScheme.isAdequate_of_unique`: one moving curve is adequate.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.PerturbationScheme

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : RadialBraneFamily σ IM M} {A : B.RelativeClass}
  {S : PerturbationScheme B.toBraneFamily A} {w : S.Param → S.Point → ℤ} {γ : ℝ → S.Param}

/-- A continuous section of the curves over a path is a weighted arc. -/
theorem IsWeightedArc.of_section {a : ℝ → S.Point} {T : Set ℝ} {O : Set S.Point} (hT : IsOpen T)
    (ha : ContinuousOn a T) (hO : IsOpen O) (h : ∀ t ∈ T, O ∩ S.moduli (γ t) = {a t})
    {q : S.over γ} (hq : q.1.1 ∈ T) (hqa : q.1.2 = a q.1.1) {W : ℤ}
    (hW : ∀ t ∈ T, t ≠ q.1.1 → w (γ t) (a t) = W) : S.IsWeightedArc w γ q := by
  obtain ⟨δ, hδ, hδ0, hm, hemb, hδa⟩ :=
    exists_line_of_section (m := fun t => S.moduli (γ t)) hT ha hO h hq hqa
  refine ⟨δ, W, hδ, hδ0, hemb.toHomeomorph.isProperMap,
    fun I _ => ⟨1, Or.inl ⟨rfl, hm.strictMonoOn _⟩, fun x hx => ?_⟩⟩
  rw [one_mul, (hδa x).2]
  refine hW _ (hδa x).1 fun h' => hx.2 (hm.injective ?_)
  rw [h', hδ0]

/-- Two curves of opposite weights which are born or die at a time form a weighted arc. -/
theorem IsWeightedArc.of_fold {c : ℝ → S.Point} (hc : IsOpenEmbedding c) {T : Set ℝ}
    (hT : IsOpen T) {q : S.over γ} (hq : q.1.1 ∈ T) (hq0 : q.1.2 = c 0) {k : ℝ} (hk : k ≠ 0)
    (h : ∀ t ∈ T, ∀ x, c x ∈ S.moduli (γ t) ↔ t = q.1.1 + k * x ^ 2) {W : ℤ}
    (hW : ∀ t ∈ T, ∀ x, t = q.1.1 + k * x ^ 2 → (0 < x → w (γ t) (c x) = W) ∧
      (x < 0 → w (γ t) (c x) = -W)) : S.IsWeightedArc w γ q := by
  obtain ⟨δ, e, hδ, hδ0, hp, he, he0, hδe, hmono⟩ :=
    exists_line_of_fold (m := fun t => S.moduli (γ t)) hc hT hq hq0 hk h
  have hw : ∀ r, r ≠ 0 → w (γ (δ r).1.1) (δ r).1.2 = if 0 < r then W else -W := fun r hr => by
    obtain ⟨h1, h2, h3⟩ := hδe r
    rw [h3]
    have := hW _ h1 _ h2
    split_ifs with h
    exacts [this.1 (he0 ▸ he h), this.2 (he0 ▸ he (lt_of_le_of_ne (not_lt.1 h) hr))]
  refine ⟨δ, if 0 < k then W else -W, hδ, hδ0, hp, ?_⟩
  rintro I (rfl | rfl)
  · refine ⟨if 0 < k then -1 else 1, ?_, fun x hx => (hw x hx.2).trans ?_⟩
    · split_ifs at hmono ⊢
      exacts [Or.inr ⟨rfl, hmono.1⟩, Or.inl ⟨rfl, hmono.1⟩]
    · rw [if_neg (not_lt.2 hx.1)]
      split_ifs <;> ring
  · refine ⟨if 0 < k then 1 else -1, ?_, fun x hx => (hw x hx.2).trans ?_⟩
    · split_ifs at hmono ⊢
      exacts [Or.inl ⟨rfl, hmono.2⟩, Or.inr ⟨rfl, hmono.2⟩]
    · rw [if_pos (lt_of_le_of_ne hx.1 (Ne.symm hx.2))]
      split_ifs <;> ring

/-- An arc of curves of one weight other than zero runs through each time once. -/
theorem IsWeightedArc.exists_injOn {q : S.over γ} (h : S.IsWeightedArc w γ q) {W : ℤ} (hW : W ≠ 0)
    (hw : ∀ l c, w l c = W) :
    ∃ O : Set (S.over γ), IsOpen O ∧ q ∈ O ∧ InjOn (fun q : S.over γ => q.1.1) O := by
  obtain ⟨δ, V, hδ, hδ0, -, harc⟩ := h
  obtain ⟨e, he, hw1⟩ := harc (Iic 0) (Or.inl rfl)
  obtain ⟨e', he', hw2⟩ := harc (Ici 0) (Or.inr rfl)
  have h1 := hw1 (-1) ⟨by norm_num, by norm_num⟩
  have h2 := hw2 1 ⟨by norm_num, by norm_num⟩
  rw [hw] at h1 h2
  have hV : V ≠ 0 := by
    rintro rfl
    exact hW (h1.trans (mul_zero e))
  have hee : e = e' := mul_right_cancel₀ hV (h1.symm.trans h2)
  have hinj : Function.Injective fun x => (δ x).1.1 := by
    rcases he with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rcases he' with ⟨rfl, h'⟩ | ⟨rfl, h'⟩
    · exact (StrictMonoOn.Iic_union_Ici h h').injective
    · norm_num at hee
    · norm_num at hee
    · exact (StrictAntiOn.Iic_union_Ici h h').injective
  refine ⟨range δ, hδ.isOpen_range, ⟨0, hδ0⟩, ?_⟩
  rintro _ ⟨r, rfl⟩ _ ⟨r', rfl⟩ hr
  exact congrArg δ (hinj hr)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Maps of one topological type are compact by type if they are compact. -/
theorem isCompactByType_of_const {Y : Type*} [TopologicalSpace Y] {Z : Set Y}
    {curve : Y → NodalMap E X} {p₀ : ℤ × ℕ} (h : ∀ y ∈ Z, (curve y).topologicalType = p₀)
    (hZ : IsCompact Z) : IsCompactByType Z curve := fun p => by
  by_cases hp : p₀ = p
  · convert hZ using 1
    exact sep_eq_self_iff_mem_true.2 fun y hy => (h y hy).trans hp
  · convert isCompact_empty using 1
    exact eq_empty_of_forall_notMem fun y hy => hp ((h y hy.1).symm.trans hy.2)

/-- A path without crossings is generic if its curves are compact by type and form weighted arcs,
and its critical points are finitely many, at different times. -/
theorem IsGenericPath.of_isEmbedded {a b : S.Param} {γ : Path a b}
    (hT : ∀ q : S.over γ.extend, (S.curve q.1.2).IsEmbedded ∧
      (S.curve q.1.2).IsTransverse B.toBraneFamily (S.time (γ.extend q.1.1)))
    (hc : IsCompactByType (S.over γ) fun q => S.curve q.2)
    (harc : ∀ q : S.over γ.extend, S.IsWeightedArc w γ.extend q)
    (hinj : InjOn (fun q => q.1.1) (S.criticalPoints γ.extend))
    (hfin : ((fun q => q.1.1) '' S.criticalPoints γ.extend).Finite) : S.IsGenericPath w γ := by
  have hcross : S.crossings γ.extend = ∅ := eq_empty_of_forall_notMem fun q hq => hq.2 (hT q)
  refine ⟨hc, fun q _ => harc q, ?_, ?_, fun p => hfin.subset (image_mono ?_), ?_⟩
  · rwa [hcross, union_empty]
  · rw [hcross]
    exact disjoint_bot_right
  · rw [hcross, union_empty]
    exact sep_subset _ _
  · rw [hcross]
    exact fun q hq => absurd hq (notMem_empty q)

/-- **A moving curve is adequate**: a scheme in which each parameter has one curve, which moves
continuously with it and is always embedded and transverse, with constant weight. -/
theorem isAdequate_of_unique {f : S.Param → S.Point} (hf : Continuous f)
    (h : ∀ l, S.moduli l = {f l}) (hT : ∀ l, (S.curve (f l)).IsEmbedded ∧
      (S.curve (f l)).IsTransverse B.toBraneFamily (S.time l))
    (hcoh : ∀ l c, (S.curve c).IsCurveAt B.toBraneFamily A (S.time l) →
      (c ∈ S.moduli l ↔ ∃ c' ∈ S.moduli l, (S.curve c').Isomorphic (S.curve c).normalisation))
    (htype : ∀ l l', (S.curve (f l)).topologicalType = (S.curve (f l')).topologicalType) (W : ℤ) :
    S.IsAdequate univ fun _ _ => W := by
  refine ⟨hcoh, fun l _ => ?_, fun l _ => ?_, fun l _ c hc => ?_, fun a b γ _ => ⟨?_, .const _⟩,
    fun a _ b _ => ?_⟩
  · exact isCompactByType_of_const (fun c hc => congrArg (fun c => (S.curve c).topologicalType)
      ((h l).subset hc)) ((h l).symm ▸ isCompact_singleton)
  · rw [h l]
    exact subsingleton_singleton.isDiscrete
  · obtain rfl : c = f l := (h l).subset hc
    exact hT l
  · exact isCoveringMap_of_sections (m := fun t => S.moduli (γ t)) (ι := Unit)
      (a := fun _ t => f (γ t)) (fun _ => hf.comp γ.continuous) (fun _ _ _ _ => rfl)
      fun t => (h _).trans (by simp)
  · obtain ⟨γ⟩ := S.pathConnected.joined a b
    have hsec : ∀ t ∈ (univ : Set ℝ), univ ∩ S.moduli (γ.extend t) = {f (γ.extend t)} :=
      fun t _ => (univ_inter _).trans (h _)
    have hγ : ContinuousOn (fun t => f (γ.extend t)) univ :=
      (hf.comp γ.continuous_extend).continuousOn
    have hq : ∀ q : S.over γ.extend, q.1.2 = f (γ.extend q.1.1) := fun q => (h _).subset q.2
    have hcrit : S.criticalPoints γ.extend = ∅ := eq_empty_of_forall_notMem fun q hcon =>
      hcon.2 (isLocalHomeomorphOn_of_section (m := fun t => S.moduli (γ.extend t)) isOpen_univ hγ
        isOpen_univ hsec (mem_univ _) (hq q))
    refine ⟨γ, .of_isEmbedded (fun q => by rw [hq q]; exact hT _) ?_
      (fun q => .of_section isOpen_univ hγ isOpen_univ hsec (mem_univ _) (hq q) fun _ _ _ => rfl)
      ?_ ?_⟩
    · refine isCompactByType_of_const (p₀ := (S.curve (f a)).topologicalType) (fun q hq => ?_) ?_
      · rw [show q.2 = f (γ q.1) from (h _).subset hq, htype _ a]
      · convert isCompact_range (continuous_id.prodMk (hf.comp γ.continuous)) using 1
        refine Set.ext fun q => ⟨fun hq => ⟨q.1, Prod.ext rfl ((h _).subset hq).symm⟩, ?_⟩
        rintro ⟨t, rfl⟩
        exact (h _).symm.subset rfl
    · rw [hcrit]
      exact injOn_empty _
    · rw [hcrit, image_empty]
      exact finite_empty

end SkeinsOnBranes.PerturbationScheme
