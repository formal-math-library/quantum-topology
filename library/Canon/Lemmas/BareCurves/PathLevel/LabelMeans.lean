/-
Means of labels that are locally constant near embedded curves.
-/
import Canon.Lemmas.BareCurves.PathLevel.Mass
import Canon.Lemmas.BareCurves.PathLevel.Means
import Canon.Lemmas.BareCurves.PathLevel.Thin
import Canon.Lemmas.BareCurves.Sheets.WindowCover

/-!
# Means of locally constant labels

If labels are locally constant near embedded curves, they are the same at points whose images are
near each other.  So they are functions on the target, which do not depend on the point of the
domain.

## Main result

* `BareCurves.exists_forall_mean_eq`: the labels are equal to their means over small parts of the
  target.
-/

open AlgebraicTopology Filter Function Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X}
  {J : ℝ → EndoField E X} {V : Type} [NormedAddCommGroup V] {w : X → V}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {i : M → X}

omit [IsManifold 𝓘(ℝ, E) ∞ X] [ChartedSpace E X] in
/-- Lebesgue numbers. -/
theorem exists_forall_norm_lt_mem (hw : IsInducing w) {C : Set X} (hC : IsCompact C)
    {U : X → Set X} (hU : ∀ x ∈ C, U x ∈ 𝓝 x) (h : ∀ x ∈ C, ∀ y ∈ C, y ∈ U x → U x ⊆ U y) :
    ∃ η > 0, ∀ x ∈ C, ∀ y, ‖w y - w x‖ < η → y ∈ U x := by
  have h1 (x) (hx : x ∈ C) : ∃ r > 0, ∀ y, ‖w y - w x‖ < 2 * r → y ∈ U x := by
    have h2 := hU x hx
    rw [hw.nhds_eq_comap, (Metric.nhds_basis_ball.comap w).mem_iff] at h2
    obtain ⟨r, hr, h2⟩ := h2
    exact ⟨r / 2, half_pos hr, fun y hy => h2 (mem_ball_iff_norm.2 (by linarith))⟩
  choose! r hr hrU using h1
  obtain ⟨T, hTC, hT⟩ := hC.elim_nhds_subcover (fun x => {y | ‖w y - w x‖ < r x}) fun x hx =>
    (isOpen_lt (hw.continuous.sub continuous_const).norm continuous_const).mem_nhds
      (by simpa using hr x hx)
  obtain ⟨η, hηT, hη⟩ := (((Filter.eventually_all_finset T).2 fun x hx =>
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hr x (hTC x hx)))).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨η, hη, fun x hx y hy => ?_⟩
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hT hx)
  have hxz' : ‖w x - w z‖ < r z := hxz
  have hz' := hr z (hTC z hz)
  refine h z (hTC z hz) x hx (hrU z (hTC z hz) x (by linarith)) (hrU z (hTC z hz) y ?_)
  have h3 := norm_add_le (w y - w x) (w x - w z)
  rw [sub_add_sub_cancel] at h3
  have h4 : η < r z := hηT z hz
  linarith

/-- Locally constant functions are constant on connected sets. -/
theorem eq_of_isPreconnected {S Y : Type*} [TopologicalSpace S] {C : Set S} (hC : IsPreconnected C)
    {f : S → Y} (hf : ∀ x ∈ C, ∀ᶠ y in 𝓝 x, f y = f x) {x y : S} (hx : x ∈ C) (hy : y ∈ C) :
    f x = f y := by
  have := isPreconnected_iff_preconnectedSpace.1 hC
  have h : IsLocallyConstant fun x : C => f x := (IsLocallyConstant.iff_eventually_eq _).2 fun x =>
    continuous_subtype_val.continuousAt.eventually (hf x x.2)
  exact h.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨y, hy⟩

variable [FiniteDimensional ℝ E] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [IsManifold (𝓡 3) ∞ M]

/-- **Means of locally constant labels.** -/
theorem exists_forall_mean_eq (hw : IsSmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ w)
    (hJ : ∀ t, IsAlmostComplexStructure (J t)) (hσ : ∀ t, (σ t).IsTamed (J t))
    (hi : ∀ t, (σ t).IsLagrangianEmbedding (𝓡 3) i) (hc : IsClosed (range i))
    {μ : ℝ → ∀ u : BareMap (range i), Measure u.carrier} (hμ : HasLimits σ J μ)
    (hμ' : ∀ t (u : BareMap (range i)), ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u.toFun →
      (∀ p, 0 ≤ areaDensity (σ t) u p) → IsAreaMeasure u (σ t) (μ t u))
    {O : Set X} {N ν : ℕ} {R : Fin N → EndoField E X} {W : Fin N → Set X}
    (hR : IsWindowed (range i) O R W) {D : Labels σ J (range i) ν (Fin N → ℝ)} {B : ℝ}
    (hB : ∀ t u k p, ‖D.label t u k p‖ ≤ B) {m : ℤ} {A : Set (ℝ × BareMap (range i))}
    (hA : ∀ g : Ultrafilter (ℝ × BareMap (range i)), A ∈ g → ∃ x ∈ A, ↑g ≤ nearbyAt σ J x.1 x.2)
    (h₁ : ∀ x ∈ A, IsNearlyHolomorphic (σ x.1) (J x.1) x.2)
    (h₂ : ∀ x ∈ A, ∀ p ∈ (𝓡∂ 2).interior x.2.carrier,
      ∀ᶠ q in 𝓝[≠] p, Injective (curveDeriv (E := E) x.2.toFun q))
    (h₃ : ∀ x ∈ A, (∀ p q, x.2.toFun p = x.2.toFun q → p = q ∨ x.2.toFun p ∈ range i) ∧
      eulerCharacteristic x.2.carrier = m)
    (h₄ : ∀ x ∈ A, ∃ G, IsMapOpen σ J G ∧ x ∈ G ∧ ∀ q ∈ G, ∀ k j p, q.2.toFun p ∈ W j →
      ∀ᶠ p' in 𝓝 p, D.label q.1 q.2 k p' j = D.label q.1 q.2 k p j) :
    ∃ (a : ℕ) (ζ : Fin a → X → ℝ) (b : Fin a → ℝ → BareMap (range i) → Fin ν → Fin N → ℝ)
      (e : Fin a → Fin N → ℝ) (G : Set (ℝ × BareMap (range i))),
      (∀ l, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (ζ l)) ∧ (∀ l x, 0 ≤ ζ l x) ∧ (∀ x, ∑ l, ζ l x ≤ 1) ∧
      (∀ l j, e l j = 0 ∨ e l j = 1) ∧
      (∀ j x, R j x ≠ 0 → ∑ l, ζ l x = 1 ∧ ∀ l, ζ l x ≠ 0 → e l j = 1) ∧
      (∀ l, D.IsContinuous (b l)) ∧ (∀ l t u k C, Convex ℝ C → IsClosed C → 0 ∈ C →
        (∀ p, D.label t u k p ∈ C) → b l t u k ∈ C) ∧
      IsOpen[mapTopology σ J (range i)] G ∧ A ⊆ G ∧ ∀ x ∈ G, eulerCharacteristic x.2.carrier ≤ m ∧
        ∀ k l, (eulerCharacteristic x.2.carrier = m → ∀ j, e l j ≠ 0 → ∀ p, ζ l (x.2.toFun p) ≠ 0 →
            b l x.1 x.2 k j = D.label x.1 x.2 k p j) ∧
          ∀ y j, R j y ≠ 0 → ζ l y ≠ 0 → (∃ p, y ∈ connectedComponent (x.2.toFun p)) →
            ∀ (T : (Fin N → ℝ) →ₗ[ℝ] (E →L[ℝ] E)) z, (∀ p, y ∈ connectedComponent (x.2.toFun p) →
              T (D.label x.1 x.2 k p) = z) → T (b l x.1 x.2 k) = z := by
  classical
  have := ChartedSpace.locallyConnectedSpace E X
  have := hw.isEmbedding.t2Space
  have := hw.isEmbedding.secondCountableTopology
  have := hμ.1
  have hwi := hw.isEmbedding.isInducing
  -- the supports of the templates
  obtain ⟨K, hK, hKi, hRK⟩ := hR.isTemplate.exists_support
  choose S hS hSW hRS using hR.exists_support
  have hC (j) : IsCompact (S j ∩ K) := (hS j).inter_right hK.isClosed
  have hRC {j x} (h : R j x ≠ 0) : x ∈ S j ∩ K :=
    ⟨not_not.1 (mt (hRS j x) h), not_not.1 (mt (hRK j x) h)⟩
  have hCK : IsCompact (⋃ j, S j ∩ K) := isCompact_iUnion hC
  have hCi : Disjoint (⋃ j, S j ∩ K) (range i) :=
    hKi.mono_left (iUnion_subset fun j => inter_subset_right)
  -- small parts of the target lie in a window and in a component
  obtain ⟨η, hη, hηW, hηC⟩ : ∃ η > 0, (∀ j, ∀ x ∈ S j ∩ K, ∀ y, ‖w y - w x‖ < η → y ∈ W j) ∧
      ∀ x ∈ ⋃ j, S j ∩ K, ∀ y, ‖w y - w x‖ < η → y ∈ connectedComponent x := by
    choose η hη hηW using fun j => exists_forall_norm_lt_mem hwi (hC j) (U := fun _ => W j)
      (fun x hx => (hR.isOpen j).mem_nhds (hSW j hx.1).1) fun _ _ _ _ _ => subset_rfl
    obtain ⟨η', hη', hηC⟩ := exists_forall_norm_lt_mem hwi hCK (U := connectedComponent)
      (fun x _ => isOpen_connectedComponent.mem_nhds mem_connectedComponent)
      fun x _ y _ h => (connectedComponent_eq h).subset
    obtain ⟨r, ⟨hr, hr'⟩, hr0⟩ := (((eventually_all.2 fun j => mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (hη j))).and (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hη'))).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨r, hr0, fun j x hx y hy => hηW j x hx y (hy.trans (hr j)),
      fun x hx y hy => hηC x hx y (hy.trans hr')⟩
  -- the curves are thin
  obtain ⟨δ₁, hδ₁, G₁, hG₁, hAG₁, h5⟩ := exists_isOpen_isThin hw hJ hσ hi hc hCK hCi hA h₃
    (Q := fun q => ∀ k j p, q.2.toFun p ∈ W j →
      ∀ᶠ p' in 𝓝 p, D.label q.1 q.2 k p' j = D.label q.1 q.2 k p j) h₄ (half_pos hη)
  obtain ⟨δ, hδ, hδ1, hδη⟩ : ∃ δ > 0, δ < δ₁ ∧ δ < η / 2 :=
    ⟨min δ₁ (η / 2) / 2, by positivity, (half_lt_self (by positivity)).trans_le (min_le_left _ _),
      (half_lt_self (by positivity)).trans_le (min_le_right _ _)⟩
  obtain ⟨a, α, κ, ζ, h6, hζ1, hζK⟩ := exists_windows hw hJ hσ hi hc hCK hCi hδ
  have hα (l) {x} (hx : κ l x ≠ 0) : α l x < 0 := ((h6 l).1.le x hx).trans_lt (by norm_num)
  -- the components that belong to the windows
  have h7 (l) : ∃ Z : Set X, IsClopen Z ∧ (∀ x, κ l x ≠ 0 → x ∈ Z) ∧
      ∀ x ∈ ⋃ j, S j ∩ K, α l x < 0 → Z = connectedComponent x := by
    by_cases h : ∃ x ∈ ⋃ j, S j ∩ K, α l x < 0
    · obtain ⟨x, hx, hxα⟩ := h
      have h8 {y} (hy : α l y < 0) : y ∈ connectedComponent x :=
        hηC x hx y (((h6 l).2.2.2.1 y hy x hxα).trans_lt (hδη.trans (half_lt_self hη)))
      exact ⟨connectedComponent x, isClopen_connectedComponent, fun y hy => h8 (hα l hy),
        fun y _ hy => connectedComponent_eq (h8 hy)⟩
    · push Not at h
      exact ⟨univ, isClopen_univ, fun _ _ => mem_univ _, fun x hx hx' => absurd hx' (h x hx).not_gt⟩
  choose Z hZ hκZ hZC using h7
  have he (l) : Continuous ((Z l).indicator fun _ => (1 : ℝ)) :=
    (hZ l).continuous_indicator continuous_const
  have he0 (l) (x : X) : 0 ≤ (Z l).indicator (fun _ => (1 : ℝ)) x :=
    indicator_nonneg (fun _ _ => zero_le_one) x
  have heZ {l x} (hx : x ∈ Z l) : (0 : ℝ) < (Z l).indicator (fun _ => (1 : ℝ)) x := by
    simp [hx]
  -- the curves have area in the windows that they meet
  choose c₁ hc₁ G₂ hG₂ hAG₂ h8 using fun l => exists_isOpen_le_integral hJ hσ hμ hμ' hA h₁ h₂
    (h6 l).1.continuous (fun x => ((h6 l).1.mem_Icc x).1)
    (isClosed_le (h6 l).1.continuous_left (continuous_const (y := (-4 : ℝ)))) fun x hx =>
      (h6 l).2.1 x (hx.trans_lt (by norm_num))
  choose c₂ hc₂ G₃ hG₃ hAG₃ h9 using fun l => exists_isOpen_le_integral hJ hσ hμ hμ' hA h₁ h₂
    (he l) (he0 l) (hZ l).isClosed fun x hx => heZ hx
  have hc0 (l) : 0 < min (c₁ l) (c₂ l) := lt_min (hc₁ l) (hc₂ l)
  have hG : IsOpen[mapTopology σ J (range i)] (G₁ ∩ ((⋂ l, G₂ l) ∩ ⋂ l, G₃ l)) := by
    let := mapTopology σ J (range i)
    exact hG₁.inter ((isOpen_iInter_of_finite hG₂).inter (isOpen_iInter_of_finite hG₃))
  refine ⟨a, ζ, fun l => D.mean μ (κ l) ((Z l).indicator fun _ => 1) (min (c₁ l) (c₂ l)),
    fun l j => if ∃ x ∈ S j ∩ K, α l x < 0 then 1 else 0, _, fun l => (h6 l).2.2.2.2.2.1,
    fun l => (h6 l).2.2.2.2.2.2.1, hζ1, fun l j => (ite_eq_or_eq _ _ _).symm,
    fun j x hx => ⟨hζK x (mem_iUnion.2 ⟨j, hRC hx⟩), fun l hl =>
      if_pos ⟨x, hRC hx, ((h6 l).2.2.2.2.2.2.2 x hl).trans_lt (by norm_num)⟩⟩,
    fun l => Labels.isContinuous_mean hμ hB (h6 l).1.continuous (he l) (hc0 l),
    fun l t u k C' h1 h2 h3 => Labels.mean_mem (h6 l).1.continuous (he l)
      (fun x => ((h6 l).1.mem_Icc x).1) (he0 l) (hc0 l) h1 h2 h3, hG, fun x hx => ⟨hAG₁ hx,
        mem_iInter.2 fun l => hAG₂ l hx, mem_iInter.2 fun l => hAG₃ l hx⟩,
    fun x ⟨hx1, hx2, hx3⟩ => ⟨(h5 x hx1).1, fun k l => ⟨fun hm j hj p hp => ?_,
      fun y j hj hy ⟨p, hp⟩ T z hz => ?_⟩⟩⟩
  · obtain ⟨x₀, hx₀, hx₀'⟩ : ∃ x ∈ S j ∩ K, α l x < 0 := by_contra fun h => hj (if_neg h)
    obtain ⟨hthin, hloc⟩ := (h5 x hx1).2 hm
    have hpα := (h6 l).2.2.2.2.2.2.2 _ hp
    refine Labels.mean_eq (hc0 l) ((min_le_left _ _).trans
      ((h8 l x (mem_iInter.1 hx2 l)).resolve_right fun h => h p hpα)) fun p' hp' => ?_
    have h10 {y} (hy : α l y < 0) : ‖w y - w x₀‖ < δ₁ :=
      ((h6 l).2.2.2.1 y hy x₀ hx₀').trans_lt hδ1
    obtain ⟨S', hS', hpS, hpS', h11⟩ := hthin p p' x₀ (mem_iUnion.2 ⟨j, hx₀⟩)
      (h10 (hpα.trans_lt (by norm_num))) (h10 (hα l hp'))
    refine eq_of_isPreconnected hS' (f := fun p => D.label x.1 x.2 k p j) (fun z hz => hloc k j z
      (hηW j x₀ hx₀ _ ?_)) hpS' hpS
    have h12 := (h6 l).2.2.2.1 _ (hpα.trans_lt (by norm_num)) x₀ hx₀'
    have h13 := norm_add_le (w (x.2.toFun z) - w (x.2.toFun p)) (w (x.2.toFun p) - w x₀)
    rw [sub_add_sub_cancel] at h13
    linarith [h11 z hz]
  · have hyα : α l y < 0 := ((h6 l).2.2.2.2.2.2.2 y hy).trans_lt (by norm_num)
    have hZy := hZC l y (mem_iUnion.2 ⟨j, hRC hj⟩) hyα
    have h10 {p} : y ∈ connectedComponent (x.2.toFun p) ↔ x.2.toFun p ∈ Z l := by
      rw [hZy, ← connectedComponent_eq_iff_mem, ← connectedComponent_eq_iff_mem, eq_comm]
    exact Labels.apply_mean (h6 l).1.continuous (he l) (fun x hx => (heZ (hκZ l x hx)).ne') (hc0 l)
      ((min_le_right _ _).trans ((h9 l x (mem_iInter.1 hx3 l)).resolve_right fun h =>
        h p (h10.1 hp))) T fun p' hp' => hz p' (h10.2 (mem_of_indicator_ne_zero hp'))

end BareCurves
