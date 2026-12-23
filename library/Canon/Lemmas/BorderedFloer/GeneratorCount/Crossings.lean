/-
Degrees of maps to the circle along the curves of a bordered diagram.
-/
import Canon.Lemmas.BorderedFloer.ClosedDiagram
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Periodic.SystemLagrangian
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.AxisCurves
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.SmoothSurface

/-!
# Degrees along the curves of a bordered diagram

The β-circles of a bordered diagram span a Lagrangian in the first homology of its surface.  So a
map of the surface to the circle that has degree zero along them is dual to a combination of them,
and its degrees along the α-circles and loops are the crossing numbers with this combination.

## Main results

* `BorderedFloer.GeneratorCount.exists_smooth_circles`: crossing circles are smooth on some Riemann
  surface.
* `BorderedFloer.GeneratorCount.exists_degree_eq_sum`: degrees are crossing numbers.
* `BorderedFloer.GeneratorCount.exists_degree_cast_two`: the same modulo two, read off a code.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Function Module HeegaardFloer FloerTheory.BorderedUniqueness
open Bruschlinsky FloerAnalysis FloerTheory.AbsoluteGrading

noncomputable section

namespace BorderedFloer.GeneratorCount

/-- **Crossing circles made smooth.**  Circles of a closed surface that cross as the axes of given
charts are smooth circles of a Riemann surface homeomorphic to it, and cross transversely. -/
theorem exists_smooth_circles {S : Type*} [TopologicalSpace S] {n : ℕ}
    (hS : Nonempty (S ≃ₜ frontier (Manifold3.handlebody n))) {ι : Type*} [Finite ι]
    {a : ι → Circle → S} (ha : ∀ i, Topology.IsEmbedding (a i)) {m : ℕ} {pt : Fin m → S}
    (hpt : Injective pt) (hmeet : ∀ i k, i ≠ k → range (a i) ∩ range (a k) ⊆ range pt)
    {c : Fin m → OpenPartialHomeomorph S ℂ}
    (hc : ∀ p, pt p ∈ (c p).source ∧ c p (pt p) = 0 ∧
      ∀ z ∈ (c p).target, (c p).symm z ∈ (⋃ i, range (a i)) ↔ z.im = 0 ∨ z.re = 0)
    (hax : ∀ i p, (∀ z ∈ (c p).target, (c p).symm z ∈ range (a i) → z.im = 0) ∨
      ∀ z ∈ (c p).target, (c p).symm z ∈ range (a i) → z.re = 0) (p₀ : Fin m) :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : ChartedSpace ℂ X) (_ : RiemannSurface X)
      (_ : CompactSpace X) (Φ : X ≃ₜ S) (γ : ι → Circle → X),
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i)) ∧
      (∀ i, range (γ i) = Φ ⁻¹' range (a i)) ∧
      ∀ i k s t p, Φ (γ i s) = pt p → γ i s = γ k t →
        (∀ z ∈ (c p).target, (c p).symm z ∈ range (a i) → z.im = 0) →
        (∀ z ∈ (c p).target, (c p).symm z ∈ range (a k) → z.re = 0) →
          (conj (velocity (γ i) s) * velocity (γ k) t).im ≠ 0 := by
  obtain ⟨X, _, _, _, _, -, Φ, -, -, χ, -, -, -, -, -, -, hχ, hline⟩ :=
    exists_riemannSurface_straight hS ha hpt hmeet hc p₀ (u := 1) norm_one
  have : IsManifold 𝓘(ℝ, ℂ) ∞ X := RiemannSurface.isManifold_real
  have hcont : ∀ i, Continuous fun u => Φ.symm (a i u) := fun i =>
    Φ.symm.continuous.comp (ha i).continuous
  -- in a crossing chart a circle stays on its axis
  have hval : ∀ {p i} {q : ℂ → ℝ}, (∀ z ∈ (c p).target, (c p).symm z ∈ range (a i) → q z = 0) →
      ∀ x ∈ (χ p).source, Φ x ∈ range (a i) → q (χ p x) = 0 := fun {p i q} h x hx hxi => by
    obtain ⟨h1, h2⟩ := (hχ p).2.2.2 x hx
    rw [h2]
    exact h _ ((c p).map_source h1) (by rwa [(c p).left_inv h1])
  have hstraight : ∀ i u, ∃ φ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞,
      Φ.symm (a i u) ∈ φ.source ∧ ∀ᶠ v in 𝓝 u, (φ (Φ.symm (a i v))).im = 0 := by
    intro i u
    by_cases hp : a i u ∈ range pt
    · obtain ⟨p, hp⟩ := hp
      let ξ : PartialDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X ℂ ∞ :=
        { toPartialEquiv := (χ p).toPartialEquiv
          open_source := (χ p).open_source
          open_target := (χ p).open_target
          contMDiffOn_toFun := (hχ p).2.1
          contMDiffOn_invFun := (hχ p).2.2.1 }
      have hx : Φ.symm (a i u) ∈ (χ p).source := hp ▸ (hχ p).1
      have hnear : ∀ᶠ v in 𝓝 u, Φ.symm (a i v) ∈ (χ p).source :=
        (hcont i).continuousAt.eventually_mem ((χ p).open_source.mem_nhds hx)
      rcases hax i p with h | h
      · exact ⟨ξ, hx, hnear.mono fun v hv => hval h _ hv (by simp)⟩
      · let L : ℂ ≃L[ℝ] ℂ :=
          ContinuousLinearEquiv.smulLeft (Units.mk0 Complex.I Complex.I_ne_zero)
        refine ⟨ξ.trans L.toDiffeomorph.toPartialDiffeomorph, ⟨hx, mem_univ _⟩,
          hnear.mono fun v hv => ?_⟩
        show (Complex.I * χ p (Φ.symm (a i v))).im = 0
        rw [Complex.I_mul_im]
        exact hval h _ hv (by simp)
    · have hU : ∀ v, Φ (Φ.symm (a i v)) ∈ ⋃ i, range (a i) := fun v => by
        rw [Φ.apply_symm_apply]
        exact mem_iUnion.2 ⟨i, v, rfl⟩
      obtain ⟨φ, hφ, hev⟩ := hline _ (hU u) (by rwa [Φ.apply_symm_apply])
      exact ⟨φ, hφ, ((hcont i).continuousAt.eventually hev).mono fun v hv => hv.1 (hU v)⟩
  choose γ hγr' using fun i =>
    Surface.exists_isSmoothEmbedding_range_eq (Φ.symm.isEmbedding.comp (ha i)) (hstraight i)
  have hγ := fun i => (hγr' i).1
  have hr : ∀ i, range (γ i) = Φ ⁻¹' range (a i) := fun i => by
    rw [(hγr' i).2.1, range_comp, Φ.symm.image_eq_preimage_symm, Φ.symm_symm]
  have hmem : ∀ i s, Φ (γ i s) ∈ range (a i) := fun i s => (hr i).subset ⟨s, rfl⟩
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, Φ, γ, hγ, hr,
    fun i k s t p hp hst hi hk => ?_⟩
  have hs : γ i s ∈ (χ p).source := by
    rw [← Φ.symm_apply_apply (γ i s), hp]
    exact (hχ p).1
  refine crosses_of_axes (hγ i) (hγ k) hst (χ := χ p) (hχ p).2.1 (hχ p).2.2.1 hs ?_ ?_
  · exact ((hγ i).isEmbedding.continuous.continuousAt.eventually_mem
      ((χ p).open_source.mem_nhds hs)).mono fun v hv => hval hi _ hv (hmem i v)
  · exact ((hγ k).isEmbedding.continuous.continuousAt.eventually_mem
      ((χ p).open_source.mem_nhds (hst ▸ hs))).mono fun v hv => hval hk _ hv (hmem k v)

section Smooth

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- Modulo two the intersection number counts the common points. -/
theorem algebraicIntersection_cast_two {γ δ : Circle → X} (hγ : Injective γ) (hδ : Injective δ)
    (hfin : (range γ ∩ range δ).Finite) (htr : ∀ s t, γ s = δ t → crossingSign γ δ s t ≠ 0) :
    ((algebraicIntersection γ δ : ℤ) : ZMod 2) = (range γ ∩ range δ).ncard := by
  have hb : BijOn (fun q : Circle × Circle => γ q.1) {q | γ q.1 = δ q.2} (range γ ∩ range δ) := by
    refine ⟨fun q hq => ⟨⟨q.1, rfl⟩, q.2, (mem_ofPred.1 hq).symm⟩, fun q hq q' hq' h => ?_, ?_⟩
    · exact Prod.ext (hγ h) (hδ (((mem_ofPred.1 hq).symm.trans h).trans (mem_ofPred.1 hq')))
    · rintro _ ⟨⟨s, rfl⟩, t, ht⟩
      exact ⟨(s, t), ht.symm, rfl⟩
  have hT : {q : Circle × Circle | γ q.1 = δ q.2}.Finite := hb.finite_iff_finite.2 hfin
  rw [← hb.ncard_eq, algebraicIntersection, finsum_mem_eq_finite_toFinset_sum _ hT, Int.cast_sum,
    ncard_eq_toFinset_card _ hT, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  have key : ∀ σ : SignType, (σ : ℤ) ≠ 0 → ((σ : ℤ) : ZMod 2) = ((1 : ℕ) : ZMod 2) := by decide
  exact key _ (htr q.1 q.2 (hT.mem_toFinset.1 hq))

variable [RiemannSurface X] [CompactSpace X] {n : ℕ} {b : Fin n → Circle → X} {z : X}

/-- **Degrees from crossings.**  A class of maps to the circle that has degree zero along the
circles of an attaching system is an integral combination of the crossing numbers with them. -/
theorem exists_degree_eq_sum (hX : Surface.IsOfType X n 0 0) (hb : IsAttachingFamily b z)
    (v : H1 X) (hv : ∀ j, degree (circleMap (hb.1 j)) v = 0) :
    ∃ y : Fin n → ℤ, ∀ (c : Circle → X) (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c),
      (∀ j s t, b j s = c t → crossingSign (b j) c s t ≠ 0) →
        degree (circleMap hc) v = ∑ j, y j * algebraicIntersection (b j) c := by
  obtain ⟨Q, hQ, halt, hn, hfd, hdim⟩ := exists_intersectionForm_of_system ℚ hX hb
  let ev : Module.Dual ℚ (H1 X →ₗ[ℤ] ℚ) :=
    { toFun := fun φ => φ v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨β, hβ⟩ : ∃ β, ∀ φ, Q β φ = φ v :=
    ⟨(Q.toDual hn).symm ev, fun φ => LinearMap.BilinForm.apply_toDual_symm_apply ev φ⟩
  have hmem : β ∈ systemSpan ℚ hb := by
    rw [← hQ.orthogonal_systemSpan hn hdim hb]
    intro φ hφ
    obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hφ
    rw [← halt.neg_eq, hβ]
    simp [LinearMap.sum_apply, hv]
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hmem
  have key : ∀ (c : Circle → X) (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c),
      (∀ j s t, b j s = c t → crossingSign (b j) c s t ≠ 0) →
        (degree (circleMap hc) v : ℚ) = ∑ j, r j * algebraicIntersection (b j) c := by
    intro c hc htr
    rw [← circleClass_apply ℚ, ← hβ, ← hr]
    simp [map_sum, LinearMap.sum_apply,
      hQ.apply_eq_algebraicIntersection (hb.1 _) hc (htr _)]
  choose c hc hone hdis htr using exists_circle_crossing_once hb
  have hr' : ∀ i, r i =
      ((algebraicIntersection (b i) (c i) * degree (circleMap (hc i)) v : ℤ) : ℚ) := fun i => by
    obtain ⟨p, hp⟩ := hone i
    have h1 := algebraicIntersection_mul_self_of_meet_once (hb.isCurveFamily.injective i)
      (hc i).isEmbedding.injective hp (htr i i)
    have h2 := key (c i) (hc i) (htr i)
    rw [Finset.sum_eq_single i (fun j _ hji => by
      rw [algebraicIntersection_eq_zero_of_disjoint (hdis i j hji), Int.cast_zero, mul_zero])
      (by simp)] at h2
    rw [Int.cast_mul, h2, mul_left_comm, ← Int.cast_mul, h1, Int.cast_one, mul_one]
  refine ⟨fun i => algebraicIntersection (b i) (c i) * degree (circleMap (hc i)) v,
    fun d hd hdtr => ?_⟩
  have h := key d hd hdtr
  simp only [hr'] at h
  exact_mod_cast h

end Smooth

/-- Embedded circles with the same image have the same degrees up to sign. -/
theorem degree_comp_of_range_eq {Y : Type*} [TopologicalSpace Y] {γ δ : C(Circle, Y)}
    (hγ : Topology.IsEmbedding γ) (hδ : Topology.IsEmbedding δ) (h : range γ = range δ)
    (f : C(Y, Circle)) :
    Circle.degree (f.comp γ) = Circle.degree (f.comp δ) ∨
      Circle.degree (f.comp γ) = -Circle.degree (f.comp δ) := by
  let θ : Circle ≃ₜ Circle :=
    hγ.toHomeomorph.trans ((Homeomorph.setCongr h).trans hδ.toHomeomorph.symm)
  have e : f.comp γ = (f.comp δ).comp (θ : C(Circle, Circle)) := ContinuousMap.ext fun u => by
    have : δ (θ u) = γ u := congrArg Subtype.val (hδ.toHomeomorph.apply_symm_apply _)
    exact (congrArg f this).symm
  rw [e, Circle.degree_comp]
  rcases Circle.degree_homeomorph θ with h | h <;> rw [h]
  exacts [.inl (mul_one _), .inr (mul_neg_one _)]

variable {M : Type*} [TopologicalSpace M] {S : Set M} {g m : ℕ} {a : Fin g → Circle → M}
  {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M} {e : OpenPartialHomeomorph S ℂ} {z : M}
  {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {low : Fin m → Fin g ⊕ Fin 2}
  {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}

/-- **Degrees from the code.**  A map of the surface to the circle that has degree zero along the
β-circles has along the α-circles and loops, modulo two, a combination of the numbers of their
crossings with the β-circles as degree. -/
theorem exists_degree_cast_two (hd : IsBorderedDiagram S a b l e z)
    (hcode : IsBorderedCode S a b l p₀ edge low up P) (f : C(S, Circle))
    (hf : ∀ j (γ : C(Circle, S)), (∀ u, (γ u : M) = b j u) → Circle.degree (f.comp γ) = 0) :
    ∃ y : Fin (g + 1) → ZMod 2, ∀ i (γ : C(Circle, S)), (∀ u, (γ u : M) = Sum.elim a l i u) →
      (Circle.degree (f.comp γ) : ZMod 2) =
        ∑ j, y j * (Finset.univ.filter fun p => p ≠ p₀ ∧ low p = i ∧ up p = j).card := by
  classical
  obtain ⟨pt, c, -, ⟨hinj, h0, h0B, hiff⟩, hcur, hc, -⟩ := hcode
  set A : Set M := (⋃ i, range (a i)) ∪ ⋃ s, range (l s)
  set B : Set M := ⋃ j, range (b j)
  obtain ⟨haa, hal, hll, hl1⟩ := hd.lower_disjoint
  -- the circles of the surface
  let r : Fin g ⊕ Fin 2 → Circle → M := Sum.elim a l
  let k : (Fin g ⊕ Fin 2) ⊕ Fin (g + 1) → Circle → M := Sum.elim r b
  have hk : ∀ i, Topology.IsEmbedding (k i) ∧ range (k i) ⊆ S := by
    rintro ((i | s) | j)
    exacts [hd.lower_isEmbedding.1 i, hd.lower_isEmbedding.2 s, hd.upper_isEmbedding j]
  let kS : (Fin g ⊕ Fin 2) ⊕ Fin (g + 1) → Circle → S := fun i u => ⟨k i u, (hk i).2 ⟨u, rfl⟩⟩
  have hkS : ∀ i, Topology.IsEmbedding (kS i) := fun i => (hk i).1.codRestrict S _
  have hmemS : ∀ i (v : S), v ∈ range (kS i) ↔ (v : M) ∈ range (k i) := fun i v =>
    ⟨fun ⟨u, h⟩ => ⟨u, congrArg Subtype.val h⟩, fun ⟨u, h⟩ => ⟨u, Subtype.ext h⟩⟩
  have hA : ∀ i, range (r i) ⊆ A := by
    rintro (i | s)
    exacts [fun x hx => .inl (mem_iUnion.2 ⟨i, hx⟩), fun x hx => .inr (mem_iUnion.2 ⟨s, hx⟩)]
  have hB : ∀ j, range (b j) ⊆ B := fun j x hx => mem_iUnion.2 ⟨j, hx⟩
  have hrr : ∀ i i', i ≠ i' → ∀ y ∈ range (r i), y ∈ range (r i') → y = pt p₀ := by
    rw [h0]
    rintro (i | s) (i' | s') hne y hy hy'
    · exact ((haa fun h => hne (congrArg Sum.inl h)).ne_of_mem hy hy' rfl).elim
    · exact ((hal i s').ne_of_mem hy hy' rfl).elim
    · exact ((hal i' s).ne_of_mem hy' hy rfl).elim
    · refine mem_singleton_iff.1 (hll.subset ?_)
      fin_cases s <;> fin_cases s' <;>
        first | exact absurd rfl hne | exact ⟨hy, hy'⟩ | exact ⟨hy', hy⟩
  have hptS : ∀ p, pt p ∈ S := fun p => (hc p).2.1 ▸ ((c p).symm 0).2
  let ptS : Fin m → S := fun p => ⟨pt p, hptS p⟩
  -- the charts show the curves as axes
  have hne : ∀ {p}, p ≠ p₀ → ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((((c p).symm z : S) : M) ∈ A ↔ z.im = 0) ∧ ((((c p).symm z : S) : M) ∈ B ↔ z.re = 0) :=
    fun {p} hp z hz => by simpa [hp] using And.intro ((hc p).2.2 z hz).1 ((hc p).2.2 z hz).2.1
  have heq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((((c p₀).symm z : S) : M) ∈ range (l 0) ↔ z.im = 0) ∧
        ((((c p₀).symm z : S) : M) ∈ range (l 1) ↔ z.re = 0) ∧
          (((c p₀).symm z : S) : M) ∉ B := fun z hz => by
    obtain ⟨h1, h2, -, h4⟩ := (hc p₀).2.2 z hz
    exact ⟨by simpa using h1, by simpa using h2, h4 rfl⟩
  have heqa : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ i, (((c p₀).symm z : S) : M) ∉ range (a i) := by
    intro z hz i hi
    rcases ((hc p₀).2.2 z hz).2.2.1 rfl (hA (.inl i) hi) with h | h
    · exact (hal i 0).ne_of_mem hi ((heq z hz).1.2 h) rfl
    · exact (hal i 1).ne_of_mem hi ((heq z hz).2.1.2 h) rfl
  have hrow : ∀ i p, p ≠ p₀ → ∀ z ∈ (c p).target, (c p).symm z ∈ range (kS (.inl i)) → z.im = 0 :=
    fun i p hp z hz h => (hne hp z ((hc p).1 ▸ hz)).1.1 (hA i ((hmemS _ _).1 h))
  have hcol : ∀ j p, ∀ z ∈ (c p).target, (c p).symm z ∈ range (kS (.inr j)) → z.re = 0 := by
    intro j p z hz h
    rw [(hc p).1] at hz
    have hb := hB j ((hmemS _ _).1 h)
    by_cases hp : p = p₀
    · subst hp
      exact ((heq z hz).2.2 hb).elim
    · exact (hne hp z hz).2.1 hb
  have hU : ∀ v : S, v ∈ (⋃ i, range (kS i)) ↔ (v : M) ∈ A ∨ (v : M) ∈ B := fun v => by
    simp only [mem_iUnion, hmemS, Sum.exists, k, r, Sum.elim_inl, Sum.elim_inr, A, B, mem_union]
  obtain ⟨X, _, _, _, _, Φ, γ, hγ, hγr, hcross⟩ :=
    exists_smooth_circles hd.nonempty_homeomorph hkS (pt := ptS)
      (fun p q h => hinj (congrArg Subtype.val h)) (fun i i' hii v hv => by
        have h1 := (hmemS _ _).1 hv.1
        have h2 := (hmemS _ _).1 hv.2
        suffices (v : M) ∈ range pt from this.imp fun p h => Subtype.ext h
        rcases i with i | j <;> rcases i' with i' | j'
        · exact ⟨p₀, (hrr i i' (fun h => hii (congrArg Sum.inl h)) _ h1 h2).symm⟩
        · exact (hiff _).2 (.inr ⟨hA i h1, hB j' h2⟩)
        · exact (hiff _).2 (.inr ⟨hA i' h2, hB j h1⟩)
        · exact ((hd.upper.2 fun h => hii (congrArg Sum.inr h)).ne_of_mem h1 h2 rfl).elim)
      (c := c) (fun p => by
        have h0t : (0 : ℂ) ∈ (c p).target := (hc p).1 ▸ Metric.mem_ball_self one_pos
        rw [show ptS p = (c p).symm 0 from Subtype.ext (hc p).2.1.symm]
        refine ⟨(c p).map_target h0t, (c p).right_inv h0t, fun z hz => ?_⟩
        rw [(hc p).1] at hz
        rw [hU]
        by_cases hp : p = p₀
        · subst hp
          obtain ⟨h1, h2, h3⟩ := heq z hz
          exact ⟨fun h => ((hc p).2.2 z hz).2.2.1 rfl (h.resolve_right h3),
            fun h => .inl (h.elim (fun h => hA (.inr 0) (h1.2 h)) fun h => hA (.inr 1) (h2.2 h))⟩
        · exact or_congr (hne hp z hz).1 (hne hp z hz).2)
      (fun i p => by
        rcases i with i | j
        · by_cases hp : p = p₀
          · subst hp
            rw [(hc p).1]
            rcases i with i | s
            · exact .inl fun z hz h => (heqa z hz i ((hmemS _ _).1 h)).elim
            · fin_cases s
              exacts [.inl fun z hz h => (heq z hz).1.1 ((hmemS _ _).1 h),
                .inr fun z hz h => (heq z hz).2.1.1 ((hmemS _ _).1 h)]
          · exact .inl (hrow i p hp)
        · exact .inr (hcol j p)) p₀
  have hmem : ∀ i x, x ∈ range (γ i) ↔ (Φ x : M) ∈ range (k i) := fun i x => by
    rw [hγr, mem_preimage, hmemS]
  -- the β-circles are an attaching system
  have hset : (Manifold3.circleSet fun j => γ (.inr j))ᶜ = Φ.symm '' {x : S | (x : M) ∉ B} := by
    rw [Φ.symm.image_eq_preimage_symm, Φ.symm_symm]
    ext x
    simp only [Manifold3.circleSet, mem_compl_iff, mem_iUnion, hmem, mem_preimage, mem_ofPred_eq,
      B, k, Sum.elim_inr]
  have hatt : IsAttachingFamily (fun j => γ (.inr j)) (Φ.symm (ptS p₀)) := by
    refine ⟨fun j => hγ _, fun j j' hjj => disjoint_left.2 fun x h h' =>
      (hd.upper.2 hjj).ne_of_mem ((hmem _ x).1 h) ((hmem _ x).1 h') rfl, ?_, ?_⟩
    · rw [hset]
      have := hd.isConnected_upper
      rw [sdiff_eq_image_val, isConnected_image_val] at this
      exact this.isPreconnected.image _ Φ.symm.continuous.continuousOn
    · rw [← mem_compl_iff, hset]
      exact ⟨_, h0B, rfl⟩
  have hX : Surface.IsOfType X (g + 1) 0 0 :=
    have ⟨η⟩ := hd.nonempty_homeomorph
    (Manifold3.isOfType_frontier_handlebody (g + 1)).of_homeomorph (Φ.trans η).symm
  let v : H1 X := cls (f.comp Φ)
  have hdeg : ∀ i, degree (circleMap (hγ i)) v = Circle.degree (f.comp ⟨kS i, (hkS i).continuous⟩) ∨
      degree (circleMap (hγ i)) v = -Circle.degree (f.comp ⟨kS i, (hkS i).continuous⟩) := fun i =>
    degree_comp_of_range_eq (γ := (Φ : C(X, S)).comp (circleMap (hγ i)))
      (Φ.isEmbedding.comp (hγ i).isEmbedding) (hkS i) ((range_comp Φ (γ i)).trans (by
        rw [hγr, Φ.surjective.image_preimage]; rfl)) f
  obtain ⟨y, hy⟩ := exists_degree_eq_sum hX hatt v fun j => by
    have := hf j ⟨kS (.inr j), (hkS (.inr j)).continuous⟩ fun u => rfl
    rcases hdeg (.inr j) with h | h <;> rw [h, this]
    exact neg_zero
  refine ⟨fun j => y j, fun i δ hδ => ?_⟩
  obtain rfl : δ = ⟨kS (.inl i), (hkS (.inl i)).continuous⟩ :=
    ContinuousMap.ext fun u => Subtype.ext (hδ u)
  have htr : ∀ j s t, γ (.inr j) s = γ (.inl i) t →
      crossingSign (γ (.inr j)) (γ (.inl i)) s t ≠ 0 := fun j s t h => by
    obtain ⟨p, hp⟩ := (hiff _).2 (.inr ⟨hA i ((hmem (.inl i) _).1 ⟨t, rfl⟩),
      hB j ((hmem (.inr j) _).1 ⟨s, h⟩)⟩)
    have hp0 : p ≠ p₀ := by
      rintro rfl
      exact h0B (hp ▸ hB j ((hmem (.inr j) _).1 ⟨s, h⟩))
    have hsign : ∀ σ : SignType, (σ : ℤ) = 0 → σ = 0 := by decide
    refine fun h0 => hcross (.inl i) (.inr j) t s p (Subtype.ext hp.symm) h.symm (hrow i p hp0)
      (hcol j p) ?_
    rw [← neg_eq_zero, ← Complex.conj_im, map_mul, Complex.conj_conj, mul_comm]
    exact sign_eq_zero_iff.1 (hsign _ h0)
  have hcount : ∀ j, (range (γ (.inr j)) ∩ range (γ (.inl i))).Finite ∧
      (range (γ (.inr j)) ∩ range (γ (.inl i))).ncard =
        (Finset.univ.filter fun p => p ≠ p₀ ∧ low p = i ∧ up p = j).card := fun j => by
    have hbij : BijOn (fun p => Φ.symm (ptS p))
        (Finset.univ.filter fun p => p ≠ p₀ ∧ low p = i ∧ up p = j : Finset (Fin m))
        (range (γ (.inr j)) ∩ range (γ (.inl i))) := by
      refine ⟨fun p hp => ?_, fun p _ q _ h => hinj (congrArg Subtype.val (Φ.symm.injective h)),
        fun x hx => ?_⟩
      · simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq] at hp
        obtain ⟨hp0, rfl, rfl⟩ := hp
        rw [mem_inter_iff, hmem, hmem, Φ.apply_symm_apply]
        exact ⟨(hcur p hp0).2, (hcur p hp0).1⟩
      · have h1 := (hmem _ _).1 hx.1
        have h2 := (hmem _ _).1 hx.2
        obtain ⟨p, hp⟩ := (hiff _).2 (.inr ⟨hA i h2, hB j h1⟩)
        have hp0 : p ≠ p₀ := by
          rintro rfl
          exact h0B (hp ▸ hB j h1)
        refine ⟨p, ?_, Φ.symm_apply_eq.2 (Subtype.ext hp)⟩
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, mem_ofPred_eq]
        refine ⟨hp0, ?_, ?_⟩
        · by_contra hl
          exact hp0 (hinj (hp.trans (hrr _ _ hl _ (hp ▸ (hcur p hp0).1) h2)))
        · by_contra hu
          exact (hd.upper.2 hu).ne_of_mem (hp ▸ (hcur p hp0).2) h1 rfl
    exact ⟨hbij.finite_iff_finite.1 (Finset.finite_toSet _), by
      rw [← hbij.ncard_eq, ncard_coe_finset]⟩
  have h2 : (Circle.degree (f.comp ⟨kS (.inl i), (hkS (.inl i)).continuous⟩) : ZMod 2) =
      (degree (circleMap (hγ (.inl i))) v : ZMod 2) := by
    rcases hdeg (.inl i) with h | h <;> rw [h]
    rw [Int.cast_neg, ZMod.neg_eq_self_mod_two]
  rw [h2, hy _ (hγ _) htr, Int.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Int.cast_mul, algebraicIntersection_cast_two (hγ _).isEmbedding.injective
    (hγ _).isEmbedding.injective (hcount j).1 (htr j), (hcount j).2]

end BorderedFloer.GeneratorCount
