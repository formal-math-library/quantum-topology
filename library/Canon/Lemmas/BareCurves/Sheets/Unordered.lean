/-
Functions on the domains of bare maps which depend continuously on the map, up to their order.
-/
import Canon.Lemmas.BareCurves.Sheets.Stable

/-!
# Unordered functions on the domains of bare maps

Finitely many functions on the domain of a bare map, such as the labels of its sheets, may depend
continuously on the map up to their order only.  Their means with a kernel which depends
continuously on the map have the same property.

## Main definition

* `BareCurves.IsUnordered σ J φ`: the functions `φ t v k` depend continuously on the map `v` and the
  time `t`, up to their order.

## Main results

* `BareCurves.IsUnordered.integral`: means of unordered functions are unordered.
* `BareCurves.IsUnordered.exists_forall_homeomorph`: they converge everywhere if the domain remains
  the same.
-/

open Filter Manifold MeasureTheory Set SkeinCount Topology
open scoped ContDiff

noncomputable section

namespace BareCurves

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {L : Set X} {n : ℕ}

/-- The functions `φ t v k`, for `k < n`, on the domains of all bare maps `v` depend continuously on
the map and the time, **up to their order**. -/
structure IsUnordered (σ : ℝ → SymplecticForm 𝓘(ℝ, E) X) (J : ℝ → EndoField E X)
    (φ : ℝ → ∀ v : BareMap L, Fin n → v.carrier → ℝ) : Prop where
  mem_Icc : ∀ t v k p, φ t v k p ∈ Icc (0 : ℝ) 1
  continuous : ∀ t v k, Continuous (φ t v k)
  continuity : ∀ (t : ℝ) (u : BareMap L) (P : Finset u.carrier) (O : Set u.carrier), IsOpen O →
    ↑P ⊆ O → ∀ ε > 0, ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P,
      ∃ π : Equiv.Perm (Fin n), ∀ k, ∀ p ∉ O, |φ q.1 q.2.1 (π k) (q.2.2 p) - φ t u k p| ≤ ε

variable {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {J : ℝ → EndoField E X}
  {μ : ℝ → ∀ u : BareMap L, Measure u.carrier} {C : ℝ → ∀ v : BareMap L, v.carrier → v.carrier → ℝ}
  {φ : ℝ → ∀ v : BareMap L, Fin n → v.carrier → ℝ} {t : ℝ} {u : BareMap L} {P : Finset u.carrier}

/-- The integrals of continuous functions that converge off finitely many points converge. -/
theorem HasLimits.tendsto_integral (hμ : HasLimits σ J μ) {ι : Type 1} {l : Filter ι}
    {a : ι → ℝ × Σ v : BareMap L, u.carrier → v.carrier}
    (ha : Tendsto a l (𝓝 t ×ˢ nearly (σ t) (J t) u P)) {f : ∀ k, (a k).2.1.carrier → ℝ}
    {g : u.carrier → ℝ} {B : ℝ} (hf : ∀ k, Continuous (f k)) (hB : ∀ᶠ k in l, ∀ x, |f k x| ≤ B)
    (hg : Continuous g)
    (h : ∀ O, IsOpen O → ↑P ⊆ O → ∀ ε > 0, ∀ᶠ k in l, ∀ p ∉ O, |f k ((a k).2.2 p) - g p| ≤ ε) :
    Tendsto (fun k => ∫ x, f k x ∂μ (a k).1 (a k).2.1) l (𝓝 (∫ p, g p ∂μ t u)) := by
  classical
  obtain ⟨B', hB'⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have h1 (k : ι) : (if ∀ x, |f k x| ≤ B then f k else 0) = f k ∨
      (if ∀ x, |f k x| ≤ B then f k else 0) = 0 := by
    split_ifs
    exacts [.inl rfl, .inr rfl]
  have h2 := hμ.2 t u P ha (fun k => if ∀ x, |f k x| ≤ B then f k else 0) g (max |B| B')
    (fun k => by
      rcases h1 k with h1 | h1 <;> rw [h1]
      exacts [(hf k).measurable, measurable_zero])
    (fun k x => by
      split_ifs with h3
      · exact (h3 x).trans ((le_abs_self B).trans (le_max_left _ _))
      · simp)
    (fun p => (hB' p (mem_univ _)).trans (le_max_right _ _)) hg.continuousOn
    fun O hO hP ε hε => by
      filter_upwards [h O hO hP ε hε, hB] with k h3 h4
      simpa only [if_pos h4] using h3
  refine h2.congr' (hB.mono fun k hk => ?_)
  simp only [if_pos hk]

namespace IsUnordered

/-- Means of unordered functions are continuous. -/
theorem continuous_integral (hμ : HasLimits σ J μ) (hC : IsStable σ J C) (hφ : IsUnordered σ J φ)
    (t : ℝ) (v : BareMap L) (k : Fin n) :
    Continuous fun p => ∫ y, C t v p y * φ t v k y ∂μ t v := by
  have := hμ.1 t v
  have : SecondCountableTopology (EuclideanHalfSpace 2) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 2) // 0 ≤ x 0})
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 2) v.carrier
  simpa using continuous_parametric_integral_of_continuous (μ := μ t v)
    (f := fun p y => C t v p y * φ t v k y)
    ((hC.continuous t v).mul ((hφ.continuous t v k).comp continuous_snd)) isCompact_univ

/-- Along an ultrafilter unordered functions converge, for one permutation. -/
theorem exists_forall_eventually (hφ : IsUnordered σ J φ) {ι : Type*} {l : Ultrafilter ι}
    {a : ι → ℝ × Σ v : BareMap L, u.carrier → v.carrier}
    (ha : Tendsto a l (𝓝 t ×ˢ nearly (σ t) (J t) u P)) :
    ∃ π : Equiv.Perm (Fin n), ∀ O : Set u.carrier, IsOpen O → ↑P ⊆ O → ∀ ε > 0, ∀ᶠ k in l, ∀ j,
      ∀ p ∉ O, |φ (a k).1 (a k).2.1 (π j) ((a k).2.2 p) - φ t u j p| ≤ ε := by
  by_contra! h
  choose O hO hP ε hε h using h
  obtain ⟨π₀, hπ₀⟩ := Finite.exists_min ε
  obtain ⟨π, hπ⟩ := Ultrafilter.eventually_exists_iff.1 (ha.eventually (hφ.continuity t u P
    (⋂ π, O π) (isOpen_iInter_of_finite hO) (subset_iInter hP) (ε π₀) (hε π₀)))
  obtain ⟨k, ⟨j, p, hp, h1⟩, h2⟩ := ((h π).and hπ).exists
  exact h1.not_ge ((h2 j p fun h3 => hp (mem_iInter.1 h3 π)).trans (hπ₀ π))

/-- The means of unordered functions converge where the kernel does. -/
theorem eventually_exists_forall (hμ : HasLimits σ J μ) (hC : IsStable σ J C)
    (hφ : IsUnordered σ J φ) {ι : Type 1} {l : Filter ι}
    {a : ι → ℝ × Σ v : BareMap L, u.carrier → v.carrier}
    (ha : Tendsto a l (𝓝 t ×ˢ nearly (σ t) (J t) u P)) {e : ∀ k, u.carrier → (a k).2.1.carrier}
    {Z : Set u.carrier} (h : ∀ O : Set u.carrier, IsOpen O → ↑P ⊆ O → ∀ ε > 0, ∀ᶠ k in l, ∀ p ∉ Z,
      ∀ y ∉ O, |C (a k).1 (a k).2.1 (e k p) ((a k).2.2 y) - C t u p y| ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in l, ∃ π : Equiv.Perm (Fin n), ∀ j, ∀ p ∉ Z,
      |∫ y, C (a k).1 (a k).2.1 (e k p) y * φ (a k).1 (a k).2.1 (π j) y ∂μ (a k).1 (a k).2.1 -
        ∫ y, C t u p y * φ t u j y ∂μ t u| ≤ ε := by
  by_contra hcon
  obtain ⟨U, hU⟩ := exists_ultrafilter_iff.2 (frequently_iff_neBot.1 (not_eventually.1 hcon))
  have haU := ha.mono_left (hU.trans inf_le_left)
  obtain ⟨π, hπ⟩ := hφ.exists_forall_eventually haU
  obtain ⟨B, hB⟩ := hC.exists_abs_le t u P
  have key (j : Fin n) := eventually_forall_abs_sub_le (L := (U : Filter ι)) (O := Z)
    (f := fun k p => ∫ y, C (a k).1 (a k).2.1 (e k p) y * φ (a k).1 (a k).2.1 (π j) y
      ∂μ (a k).1 (a k).2.1) (g := fun p => ∫ y, C t u p y * φ t u j y ∂μ t u)
    (fun l' hl' b hb b₀ hb₀ => ?_) hε
  · obtain ⟨k, h1, h2⟩ := ((eventually_all.2 key).and
      (hU (mem_inf_of_right (mem_principal_self _)))).exists
    exact h2 ⟨π, h1⟩
  have h1 := ((hφ.continuous_integral hμ hC t u j).tendsto b₀).comp hb₀
  have h2 := hμ.tendsto_integral (haU.mono_left hl')
    (f := fun k y => C (a k).1 (a k).2.1 (e k (b k)) y * φ (a k).1 (a k).2.1 (π j) y)
    (g := fun y => C t u b₀ y * φ t u j y) (B := |B|)
    (fun k => ((hC.continuous _ _).comp (.prodMk_right _)).mul (hφ.continuous _ _ _)) ?_
    (((hC.continuous _ _).comp (.prodMk_right _)).mul (hφ.continuous _ _ _))
    fun O hO hP ε' hε' => eventually_forall_abs_sub_le (fun l'' hl'' y hy y₀ hy₀ => ?_) hε'
  · simpa using h2.sub h1
  · filter_upwards [(haU.mono_left hl').eventually hB] with k hk y
    have h3 := hφ.mem_Icc (a k).1 (a k).2.1 (π j) y
    rw [abs_mul, abs_of_nonneg h3.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) h3.2).trans ((hk _ _).trans (le_abs_self B))
  · have h3 {f : ι → ℝ} (hf : ∀ ε > 0, ∀ᶠ k in l'', |f k| ≤ ε) : Tendsto f l'' (𝓝 0) :=
      Metric.tendsto_nhds.2 fun ε hε => (hf (ε / 2) (half_pos hε)).mono fun k hk => by
        rw [Real.dist_0_eq_abs]
        exact hk.trans_lt (half_lt_self hε)
    have h4 := h3 fun ε hε => ((h O hO hP ε hε).filter_mono ((hl''.trans hl').trans
      (hU.trans inf_le_left))).mono fun k hk => hk _ (hb k) _ (hy k)
    have h5 := h3 fun ε hε => ((hπ O hO hP ε hε).filter_mono (hl''.trans hl')).mono
      fun k hk => hk j _ (hy k)
    have h6 := ((hC.continuous t u).tendsto (b₀, y₀)).comp ((hb₀.mono_left hl'').prodMk_nhds hy₀)
    have h7 := ((hφ.continuous t u j).tendsto y₀).comp hy₀
    have h8 := (((hC.continuous t u).comp (.prodMk_right b₀)).tendsto y₀).comp hy₀
    have h9 := ((h4.add h6).mul (h5.add h7)).sub (h8.mul h7)
    simpa [Function.comp_def] using h9

/-- **Means of unordered functions** are unordered. -/
theorem integral (hμ : HasLimits σ J μ) (hC : IsStable σ J C) (hφ : IsUnordered σ J φ) {G : ℝ → ℝ}
    (hG : Continuous G) (hG' : ∀ x, G x ∈ Icc (0 : ℝ) 1) :
    IsUnordered σ J fun t v k p => G (∫ y, C t v p y * φ t v k y ∂μ t v) := by
  refine ⟨fun _ _ _ _ => hG' _, fun t v k => hG.comp (hφ.continuous_integral hμ hC t v k),
    fun t u P O hO hP ε hε => ?_⟩
  have hK : IsCompact (⋃ k, range fun p => ∫ y, C t u p y * φ t u k y ∂μ t u) :=
    isCompact_iUnion fun k => isCompact_range (hφ.continuous_integral hμ hC t u k)
  obtain ⟨δ, hδ, h1⟩ := Metric.mem_uniformity_dist.1 (hK.uniformContinuousAt_of_continuousAt G
    (fun x _ => hG.continuousAt) (Metric.dist_mem_uniformity hε))
  filter_upwards [hφ.eventually_exists_forall hμ hC tendsto_id (e := fun q => q.2.2) (Z := O)
    (fun O₁ hO₁ hP₁ ε' hε' => (hC.tendsto t u P (O ∩ O₁) (hO.inter hO₁) (subset_inter hP hP₁) ε'
      hε').mono fun q hq p hp y hy => hq p (fun h => hp h.1) y fun h => hy h.2) (half_pos hδ)]
    with q ⟨π, hπ⟩
  refine ⟨π, fun k p hp => ?_⟩
  rw [← Real.dist_eq, dist_comm]
  refine (h1 ?_ (mem_iUnion_of_mem k (mem_range_self p))).le
  rw [dist_comm, Real.dist_eq]
  exact (hπ k p hp).trans_lt (half_lt_self hδ)

/-- Means of unordered functions converge everywhere, also near `P`, if the domain remains the same
up to a homeomorphism `θ`, and the kernel `C` does so. -/
theorem exists_forall_homeomorph (hμ : HasLimits σ J μ) (hC : IsStable σ J C)
    (hφ : IsUnordered σ J φ) {V : Type} [NormedAddCommGroup V] {w : X → V}
    (hC' : ∀ O₁ : Set u.carrier, IsOpen O₁ → ↑P ⊆ O₁ → ∀ ε > 0, ∃ O, IsOpen O ∧ ↑P ⊆ O ∧ ∃ δ > 0,
      ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P, ∀ θ : u.carrier ≃ₜ q.2.1.carrier,
        (∀ p ∉ O, θ p = q.2.2 p) → (∀ p, ‖w (q.2.1.toFun (θ p)) - w (u.toFun p)‖ ≤ δ) →
          ∀ p, ∀ y ∉ O₁, |C q.1 q.2.1 (θ p) (q.2.2 y) - C t u p y| ≤ ε) {ε : ℝ} (hε : 0 < ε) :
    ∃ O, IsOpen O ∧ ↑P ⊆ O ∧ ∃ δ > 0,
      ∀ᶠ q in 𝓝 t ×ˢ nearly (σ t) (J t) u P, ∀ θ : u.carrier ≃ₜ q.2.1.carrier,
        (∀ p ∉ O, θ p = q.2.2 p) → (∀ p, ‖w (q.2.1.toFun (θ p)) - w (u.toFun p)‖ ≤ δ) →
          ∃ π : Equiv.Perm (Fin n), ∀ k p, |∫ y, C q.1 q.2.1 (θ p) y * φ q.1 q.2.1 (π k) y
            ∂μ q.1 q.2.1 - ∫ y, C t u p y * φ t u k y ∂μ t u| ≤ ε := by
  let F := 𝓝 t ×ˢ nearly (σ t) (J t) u P
  let D (i : Set u.carrier × ℝ) :
      Set (Σ q : ℝ × Σ v : BareMap L, u.carrier → v.carrier, u.carrier ≃ₜ q.2.1.carrier) :=
    {x | (∀ p ∉ i.1, x.2 p = x.1.2.2 p) ∧
      ∀ p, ‖w (x.1.2.1.toFun (x.2 p)) - w (u.toFun p)‖ ≤ i.2}
  let R (i : Set u.carrier × ℝ) : Prop := IsOpen i.1 ∧ ↑P ⊆ i.1 ∧ 0 < i.2
  have hD : (⨅ (i) (_ : R i), 𝓟 (D i)).HasBasis R D := by
    refine hasBasis_biInf_principal' (fun i hi j hj => ⟨(i.1 ∩ j.1, min i.2 j.2),
      ⟨hi.1.inter hj.1, subset_inter hi.2.1 hj.2.1, lt_min hi.2.2 hj.2.2⟩, fun x hx => ?_,
      fun x hx => ?_⟩) ⟨(univ, 1), isOpen_univ, subset_univ _, one_pos⟩
    · exact ⟨fun p hp => hx.1 p fun h => hp h.1, fun p => (hx.2 p).trans (min_le_left _ _)⟩
    · exact ⟨fun p hp => hx.1 p fun h => hp h.2, fun p => (hx.2 p).trans (min_le_right _ _)⟩
  have h1 : Tendsto Sigma.fst (comap Sigma.fst F ⊓ ⨅ (i) (_ : R i), 𝓟 (D i)) F :=
    tendsto_comap.mono_left inf_le_left
  have h2 := hφ.eventually_exists_forall hμ hC h1 (e := fun x => x.2) (Z := ∅)
    (fun O₁ hO₁ hP₁ ε' hε' => ?_) hε
  · obtain ⟨A, hA, B, hB, h3⟩ := mem_inf_iff_superset.1 h2
    obtain ⟨A', hA', hA⟩ := mem_comap.1 hA
    obtain ⟨i, hi, hiB⟩ := hD.mem_iff.1 hB
    refine ⟨i.1, hi.1, hi.2.1, i.2, hi.2.2, mem_of_superset hA' fun q hq θ h4 h5 => ?_⟩
    obtain ⟨π, hπ⟩ := h3 (a := ⟨q, θ⟩) ⟨hA hq, hiB ⟨h4, h5⟩⟩
    exact ⟨π, fun k p => hπ k p (notMem_empty p)⟩
  · obtain ⟨O, hO, hP, δ, hδ, h3⟩ := hC' O₁ hO₁ hP₁ ε' hε'
    filter_upwards [h1.eventually h3, mem_inf_of_right (hD.mem_of_mem (i := (O, δ)) ⟨hO, hP, hδ⟩)]
      with x h4 h5 p _ y hy
    exact h4 x.2 h5.1 h5.2 p y hy

end IsUnordered

end BareCurves
