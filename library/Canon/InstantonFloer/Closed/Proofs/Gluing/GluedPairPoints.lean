/-
The glued trajectories at a broken pair of trajectories.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.ConstantData
import Canon.InstantonFloer.Closed.Proofs.Gluing.ConstantEnd
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedCorrections
import Canon.InstantonFloer.Closed.Proofs.Gluing.GluedPairFields
import Canon.InstantonFloer.Closed.Proofs.Gluing.HomotopyFieldData
import Canon.InstantonFloer.Closed.Proofs.Gluing.SplicedFamily
import Canon.InstantonFloer.Closed.Proofs.Gluing.WeightedHalfLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CorrectedHalfLine
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.NearIndexOne

/-!
# The glued trajectories at a broken pair

For constant data small decaying sections which solve the equation near the paths spliced from two
trajectories at each length give, in the temporal gauge, trajectories between the outer ends: the
first end is kept and the second one is a gauge image of it with the same value of the functional,
so that the drops of the pair add.  The trajectories depend continuously on the length, are
uniformly near the spliced paths and move slowly away from them.  Two regular trajectories of
index one have such sections, from their glued pair of fields.

## Main results

* `FarTopology.InstantonClosed.exists_radius_perturbedChernSimons_transform`: the value at the
  late end.
* `FarTopology.InstantonClosed.exists_pairTrajectories`: the trajectories of given sections.
* `FarTopology.InstantonClosed.exists_pairCorrections`: the sections along two trajectories.
* `FarTopology.InstantonClosed.exists_gluedPairPoints`: the glued trajectories of a pair.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed.Cylinder

noncomputable section

set_option maxSynthPendingDepth 3

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  {P : PerturbationFamily e} {π : P.Element} {H : Homotopy P π P π}

/-- **Small sections keep the value at the late end.**  Near a bounded path to a critical point a
trajectory which is the transform to the temporal gauge of the path corrected by a small section
ends at a gauge image with the value of that point. -/
theorem exists_radius_perturbedChernSimons_transform {γ : Form M} (hγ : γ ∈ criticalSet P π)
    {δ : ℝ} (hδ : 0 < δ) (L₀ : ℝ) : ∃ r > 0, ∀ {α : Form M} {A B : ℝ → Form M} {v : PairPath M}
      {u : ℝ → M → ℍ[ℝ]} {g : M → ℍ[ℝ]}, IsEndPath e α γ A → (∀ t i x, ‖A t i x‖ ≤ L₀) →
      g ∈ gaugeGroup M → IsFlowLine P π α (gaugeTransform e g γ) B →
      (∀ t, B t = gaugeTransform e (u t) (A t + (v t).2)) →
      IsSmoothFamily (fun t => (v t).1) → (∀ t x, ((v t).1 x).re = 0) → IsSmoothFamily u →
      (∀ t, u t ∈ gaugeGroup M) →
      (∀ t x, HasDerivAt (fun s => u s x) (-(v t).1 x * u t x) t) →
      (∀ x, Tendsto (fun t => u t x) atBot (𝓝 1)) →
      (∀ i x, Tendsto (fun t => e.deriv i (u t) x) atBot (𝓝 0)) → ∀ ρ ≤ r,
      (∀ t x, ‖(v t).1 x‖ ≤ ρ * Real.exp (-δ * |t|) ∧ ∀ i,
        ‖e.deriv i (v t).1 x‖ ≤ ρ * Real.exp (-δ * |t|) ∧ ‖(v t).2 i x‖ ≤ ρ) →
      perturbedChernSimons P π (gaugeTransform e g γ) = perturbedChernSimons P π γ := by
  obtain ⟨r, hr, hsame⟩ := exists_radius_perturbedChernSimons_eq P π
  obtain ⟨C, hC, hnear⟩ := exists_norm_temporal_sub_le (M := M) (o := o) (e := e) (Λ := 1) hδ
  set K := C * (2 + |L₀|) + 1 with hK
  refine ⟨min 1 (r / K), lt_min one_pos (by positivity),
    fun {α A B v u g} hA hAb hg hflow hB hs hre hus hug hud h1 h2 ρ hρ hv => ?_⟩
  have hρr : ρ * K ≤ r := by
    rw [← le_div_iff₀ (by positivity)]
    exact hρ.trans (min_le_right _ _)
  conv_rhs => rw [← gaugeTransform_one_apply (e := e) γ]
  refine (hsame γ hγ 1 one_mem_gaugeGroup _ hg fun i x => ?_).symm
  rw [gaugeTransform_one_apply]
  have hlimA := tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop hA.2.2.2 i x
  have hlimB := tendsto_of_isExpSmall (Ici_mem_atTop 0) tendsto_abs_atTop_atTop
    hflow.2.2.2.2 i x
  refine le_of_tendsto (hlimA.sub hlimB).norm (Eventually.of_forall fun t => ?_)
  have hb := ((hv t x).2 i).2
  have hρ0 : 0 ≤ ρ := (norm_nonneg _).trans hb
  have h := hnear (fun t => (v t).1) u ρ hs hus hre hug hud h1 h2
    (fun s y => (hv s y).1) (fun c s y => ((hv s y).2 c).1) e
    (A t + (v t).2) t i x fun c => by
      rw [transition_self_eq_one]
      rcases eq_or_ne i c with rfl | h <;> simp [*]
  have hAv : ‖(A t + (v t).2) i x‖ ≤ |L₀| + 1 := (norm_add_le _ _).trans
    (add_le_add ((hAb t i x).trans (le_abs_self _)) (hb.trans (hρ.trans (min_le_left _ _))))
  rw [hB, norm_sub_rev]
  calc ‖gaugeTransform e (u t) (A t + (v t).2) i x - A t i x‖
      ≤ ‖gaugeTransform e (u t) (A t + (v t).2) i x - (A t + (v t).2) i x‖ +
          ‖(A t + (v t).2) i x - A t i x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ C * ρ * (1 + (|L₀| + 1)) + ρ := by
        refine add_le_add (h.trans ?_) ?_
        · gcongr
        · rwa [Pi.add_apply, Pi.add_apply, add_sub_cancel_left]
    _ = ρ * K := by rw [hK]; ring
    _ ≤ r := hρr

/-- **Trajectories from sections along a family of paths.**  For constant data paths `A T` from
`α` to a critical point `γ`, bounded and of bounded speed in the length, and sections `v T` which
solve the equation near them and are, with their speeds, at most `ρ T` tending to zero, give for
long lengths trajectories `E T` from `α` to gauge images of `γ` with the value of `γ`: continuous
in the length, uniformly near the paths and moving slowly away from them. -/
theorem exists_pairTrajectories (hf : ∀ t, H.frame t = e) (hc : ∀ t, H.coeff t = 0)
    {α γ : Form M} (hα : IsConnection α) (hγ : γ ∈ criticalSet P π) {δ T₁ L₀ : ℝ} (hδ : 0 < δ)
    {A : ℝ → ℝ → Form M} (hA : ∀ T, T₁ ≤ T → IsEndPath e α γ (A T))
    (hAb : ∀ T T', T₁ ≤ T → T₁ ≤ T' → ∀ t i x,
      ‖A T t i x‖ ≤ L₀ ∧ ‖A T t i x - A T' t i x‖ ≤ L₀ * |T - T'|)
    {v : ℝ → PairPath M} {ρ : ℝ → ℝ} (hρ : Tendsto ρ atTop (𝓝 0))
    (hρK : ∃ K, ∀ T, T₁ ≤ T → ρ T ≤ K)
    (hsol : ∀ T, T₁ ≤ T → v T ∈ sections e ∧ ∀ t i x,
      deriv (fun s => A T s i x) t - pathField e H.frame H.baseGradient t (A T t) i x +
        (H.linearizedOperator (A T) (v T) t).2 i x -
          (pathRemainder e H.frame H.baseGradient t (A T t) (v T t)).2 i x = 0)
    (hv : ∀ T, T₁ ≤ T → ∀ t x, ‖(v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧ ‖(v T t).2 i x‖ ≤ ρ T ∧
        ∀ k, ‖e.deriv k ((v T t).2 i) x‖ ≤ ρ T)
    (hd : ∀ T, T₁ ≤ T → ∀ T' ∈ Icc T (T + 1), ∀ t x,
      ‖(v T t).1 x - (v T' t).1 x‖ ≤ ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
      ∀ i, ‖e.deriv i (v T t).1 x - e.deriv i (v T' t).1 x‖ ≤
          ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
        ‖(v T t).2 i x - (v T' t).2 i x‖ ≤ ρ T * |T - T'| ∧
        ∀ k, ‖e.deriv k ((v T t).2 i) x - e.deriv k ((v T' t).2 i) x‖ ≤ ρ T * |T - T'|)
    {P₀ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])} (hP₀ : ∀ T, T₁ ≤ T → ∀ t x i, P₀ T (t, x) i = A T t i x) :
    ∃ (T₂ : ℝ) (E : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])) (B : ℝ → ℝ → Form M) (g : ℝ → M → ℍ[ℝ])
      (u : ℝ → ℝ → M → ℍ[ℝ]),
      T₁ ≤ T₂ ∧ ContinuousOn E (Ici T₂) ∧
      (∀ T, T₂ ≤ T → g T ∈ gaugeGroup M ∧
        IsFlowLine P π α (gaugeTransform e (g T) γ) (B T) ∧
        perturbedChernSimons P π (gaugeTransform e (g T) γ) = perturbedChernSimons P π γ ∧
        (∀ t x i, E T (t, x) i = B T t i x) ∧
        (∀ t, B T t = gaugeTransform e (u T t) (A T t + (v T t).2)) ∧
        IsSmoothFamily (fun t => (v T t).1) ∧ (∀ t x, ((v T t).1 x).re = 0) ∧
        IsSmoothFamily (u T) ∧ (∀ t, u T t ∈ gaugeGroup M) ∧
        (∀ t x, HasDerivAt (fun s => u T s x) (-(v T t).1 x * u T t x) t) ∧
        (∀ x, Tendsto (fun t => u T t x) atBot (𝓝 1)) ∧
        ∀ i x, Tendsto (fun t => e.deriv i (u T t) x) atBot (𝓝 0)) ∧
      (∀ ε > 0, ∀ᶠ T in atTop, ∀ z, ‖E T z - P₀ T z‖ ≤ ε) ∧
      ∀ ε > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, ∀ z,
        ‖(E (T + Δ) z - P₀ (T + Δ) z) - (E T z - P₀ T z)‖ ≤ ε * Δ := by
  classical
  obtain ⟨r, hr, hsame⟩ := exists_radius_perturbedChernSimons_transform (e := e) hγ hδ L₀
  have hΛ : ∀ (t : ℝ) a c x, |e.transition (H.frame t) x a c| ≤ (1 : ℝ) := fun t a c x => by
    simp only [hf, transition_self_eq_one]
    rcases eq_or_ne a c with rfl | h <;> simp [*]
  obtain ⟨T₃, hT₃⟩ := eventually_atTop.1 ((eventually_ge_atTop T₁).and
    (hρ.eventually (eventually_le_nhds hr)))
  set T₂ := max T₁ T₃
  have hmem : ∀ {T}, T₂ ≤ T → T₁ ≤ T := fun hT => (le_max_left _ _).trans hT
  have key : ∀ T, T₁ ≤ T → ∃ (u : ℝ → M → ℍ[ℝ]) (g : M → ℍ[ℝ]), IsSmoothFamily u ∧
      (∀ t, u t ∈ gaugeGroup M) ∧ g ∈ gaugeGroup M ∧
      (∀ t x, HasDerivAt (fun s => u s x) (-(v T t).1 x * u t x) t) ∧
      (∀ x, Tendsto (fun t => u t x) atBot (𝓝 1)) ∧
      IsFlowLine P π α (gaugeTransform e g γ)
        fun t => gaugeTransform e (u t) (A T t + (v T t).2) := fun T hT => by
    obtain ⟨u, g, h1, h2, h3, h4, h5, h6⟩ := exists_homotopy_isFlowLine_of_section H hα hγ.1
      (hA T hT).1 (hA T hT).2.1 (hA T hT).2.2.1 (hA T hT).2.2.2 (hsol T hT).1
      fun t i x => (hsol T hT).2 t i x
    refine ⟨u, g, h1, h2, h3, h4, h5, ?_⟩
    simpa only [hf] using (isFlowLine_constantData_iff hf hc _ _ _).1 h6
  choose u g hu hug hg hud hlim hflow using key
  have hu' : ∀ T (hT : T₁ ≤ T), IsSmoothFamily (fun t => (v T t).1) ∧
      (∀ t x, ((v T t).1 x).re = 0) ∧
      ∀ i x, Tendsto (fun t => e.deriv i (u T hT t) x) atBot (𝓝 0) := fun T hT => by
    obtain ⟨hs, hs', hre, hdec⟩ := (hsol T hT).1
    obtain ⟨δ', hδ', hvb⟩ := (isExpSmall_iff_isFamilyBounded hs hs').1 hdec
    exact ⟨hs, fun t x => (hre t x).1, fun i x => tendsto_deriv_of_temporalGauge hs
      (fun t x => (hre t x).1) hδ' (fun n => (hvb n).1) (hud T hT) (hlim T hT) i x⟩
  let m : ℝ → ℝ := fun T => max T T₁
  have hm : ∀ T, T₁ ≤ m T := fun T => le_max_right T T₁
  let B : ℝ → ℝ → Form M := fun T t =>
    gaugeTransform e (u (m T) (hm T) t) (A (m T) t + (v (m T) t).2)
  let U : ℝ → ℝ → M → ℍ[ℝ] := fun T => u (m T) (hm T)
  let G : ℝ → M → ℍ[ℝ] := fun T => g (m T) (hm T)
  have hcongr : ∀ {T} (hT : T₁ ≤ T), U T = u T hT ∧ G T = g T hT ∧
      B T = fun t => gaugeTransform e (u T hT t) (A T t + (v T t).2) := fun {T} hT => by
    have : ∀ R (hR : T₁ ≤ R), R = T → u R hR = u T hT ∧ g R hR = g T hT ∧
        (fun t => gaugeTransform e (u R hR t) (A R t + (v R t).2)) =
          fun t => gaugeTransform e (u T hT t) (A T t + (v T t).2) := by
      rintro R hR rfl
      exact ⟨rfl, rfl, rfl⟩
    exact this _ (hm T) (max_eq_left hT)
  let E : ℝ → (univ : Set C(ℝ × M, Fin 3 → ℍ[ℝ])) := fun T =>
    ⟨⟨fun p i => B T p.1 i p.2,
      continuous_pi fun i => ((hflow (m T) (hm T)).2.1 i).continuous⟩, trivial⟩
  have hE : ∀ T, T₁ ≤ T → ∀ t x i,
      (E T).1 (t, x) i = gaugeTransform (H.frame t) (U T t) (A T t + (v T t).2) i x :=
    fun T hT t x i => by
      rw [hf, (hcongr hT).1]
      exact congrFun (congrFun (congrFun (hcongr hT).2.2 t) i) x
  have hU : ∀ T, T₁ ≤ T → IsSmoothFamily (fun t => (v T t).1) ∧
      (∀ t x, ((v T t).1 x).re = 0) ∧ IsSmoothFamily (U T) ∧ (∀ t, U T t ∈ gaugeGroup M) ∧
      (∀ t x, HasDerivAt (fun r => U T r x) (-(v T t).1 x * U T t x) t) ∧
      (∀ x, Tendsto (fun t => U T t x) atBot (𝓝 1)) ∧
      ∀ i x, Tendsto (fun t => e.deriv i (U T t) x) atBot (𝓝 0) := fun T hT => by
    rw [(hcongr hT).1]
    exact ⟨(hu' T hT).1, (hu' T hT).2.1, hu T hT, hug T hT, hud T hT, hlim T hT, (hu' T hT).2.2⟩
  have hEc : ContinuousOn E (Ici T₁) :=
    continuousOn_temporalPoints hδ H.frame hΛ E (fun T t => A T t + (v T t).2)
      (fun T t => (v T t).1) U hE (fun T hT => ⟨(hU T hT).1, (hU T hT).2.1⟩)
      (fun T hT => ⟨(hU T hT).2.2.1, (hU T hT).2.2.2.1, (hU T hT).2.2.2.2.1,
        (hU T hT).2.2.2.2.2.1, (hU T hT).2.2.2.2.2.2⟩)
      fun T hT => exists_halfLine_speed hδ.le hρK hAb
        (fun T hT t x => ⟨(hv T hT t x).1, fun i =>
          ⟨((hv T hT t x).2 i).1, ((hv T hT t x).2 i).2.1⟩⟩)
        (fun T hT T' hT' t x => ⟨(hd T hT T' hT' t x).1, fun i =>
          ⟨((hd T hT T' hT' t x).2 i).1, ((hd T hT T' hT' t x).2 i).2.1⟩⟩) hT
  refine ⟨T₂, fun T => (E T).1, B, G, U, le_max_left _ _,
    continuous_subtype_val.comp_continuousOn (hEc.mono (Ici_subset_Ici.2 (le_max_left _ _))),
    fun T hT => ?_,
    fun ε hε => eventually_norm_point_sub_le hv hρ hAb hU hΛ hE hP₀ hδ hε,
    fun ε hε => eventually_norm_point_correction_sub_le hv hd hρ hAb hU hΛ hE hP₀ hδ le_rfl hε⟩
  have hT1 := hmem hT
  obtain ⟨hUT, hGT, hBT⟩ := hcongr hT1
  have hflow' : IsFlowLine P π α (gaugeTransform e (G T) γ) (B T) := by
    rw [hGT, hBT]; exact hflow T hT1
  have hG : G T ∈ gaugeGroup M := hGT ▸ hg T hT1
  obtain ⟨hs, hre, hus, hug', hud', h1, h2⟩ := hU T hT1
  refine ⟨hG, hflow', ?_, fun t x i => rfl, fun t => by rw [hBT, hUT], hs, hre, hus, hug', hud',
    h1, h2⟩
  exact hsame (hA T hT1) (fun t i x => (hAb T T hT1 hT1 t i x).1) hG hflow'
    (fun t => by rw [hBT, hUT]) hs hre hus hug' hud' h1 h2 (ρ T)
    (hT₃ T ((le_max_right _ _).trans hT)).2 fun t x => ⟨(hv T hT1 t x).1, fun i =>
      ⟨((hv T hT1 t x).2 i).1, ((hv T hT1 t x).2 i).2.1⟩⟩

variable [ConnectedSpace M] {α η γ : Form M} {L L' : ℝ → Form M}

/-- **The sections along two trajectories.**  For constant data two regular trajectories of index
one between ends with injective Hessians have, along the paths spliced from them at long lengths,
sections which solve the equation near them, with their speeds at most `ρ T` tending to zero and
with forms decaying in time uniformly in the length. -/
theorem exists_pairCorrections (hf : ∀ t, H.frame t = e) (hc : ∀ t, H.coeff t = 0)
    (hL : IsFlowLine P π α η L) (hL' : IsFlowLine P π η γ L') (hα : IsConnection α)
    (hη : IsConnection η) (hγ : IsConnection γ) (hreg : IsRegular P π L)
    (hidx : HasIndexOne P π L) (hreg' : IsRegular P π L') (hidx' : HasIndexOne P π L')
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjη : Function.Injective (hessianEnd P π hη))
    (hinjγ : Function.Injective (hessianEnd P π hγ)) :
    ∃ (δ T₁ R : ℝ) (ρ : ℝ → ℝ) (v : ℝ → PairPath M),
      0 < δ ∧ 2 ≤ T₁ ∧ Tendsto ρ atTop (𝓝 0) ∧ (∃ K, ∀ T, T₁ ≤ T → ρ T ≤ K) ∧
      ∀ T, T₁ ≤ T → v T ∈ sections e ∧
        (∀ t i x, deriv (fun s => preglue η L L' T (s - T) i x) t -
            pathField e H.frame H.baseGradient t (preglue η L L' T (t - T)) i x +
          (H.linearizedOperator (fun s => preglue η L L' T (s - T)) (v T) t).2 i x -
            (pathRemainder e H.frame H.baseGradient t (preglue η L L' T (t - T))
              (v T t)).2 i x = 0) ∧
        (∀ t x, ‖(v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i (v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧ ‖(v T t).2 i x‖ ≤ ρ T ∧
            ∀ k, ‖e.deriv k ((v T t).2 i) x‖ ≤ ρ T) ∧
        (∀ t i x, ‖(v T t).2 i x‖ ≤ R * Real.exp (-δ * |t|) ∧
          ∀ k, ‖e.deriv k ((v T t).2 i) x‖ ≤ R * Real.exp (-δ * |t|)) ∧
        ∀ T' ∈ Icc T (T + 1), ∀ t x,
          ‖(v T t).1 x - (v T' t).1 x‖ ≤ ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i (v T t).1 x - e.deriv i (v T' t).1 x‖ ≤
              ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
            ‖(v T t).2 i x - (v T' t).2 i x‖ ≤ ρ T * |T - T'| ∧
            ∀ k, ‖e.deriv k ((v T t).2 i) x - e.deriv k ((v T' t).2 i) x‖ ≤ ρ T * |T - T'| := by
  obtain ⟨Φ, Λ, hΦ⟩ := exists_homotopyFieldData H
  obtain ⟨-, -, hΦv, -, hΛv, -, -, hΦd, hΦD, hΦL, -, -, -, hdΦ⟩ := hΦ 3 (by norm_num)
  obtain ⟨δ, μ, _, _, _, _, _, _, w, v₁, P₁, T₀, C, _, _, hδ, hδμ, -, -, -, -, -, -, -, hT₀, -, -,
      hall⟩ := exists_gluedPairFields (n := 3) hf hc hL hL' hα hη hγ hreg hidx hreg' hidx' hinjα
    hinjη hinjγ (by norm_num) (Φ := fun t x => Φ 3 (t, x)) (Λ := Λ 3) hΦd hΦD hΦL hΦv hΛv hdΦ
  obtain ⟨D, -, hwb⟩ := exists_weightExponent_end_bounds
  have h := fun s => hwb δ hδ.le s
  obtain ⟨u, hu⟩ := exists_correctionSections_after H (fun k hk => (hΦ k hk).1)
    (fun k hk => (hΦ k hk).2.1) (fun k hk => (hΦ k hk).2.2.1) (fun k hk => (hΦ k hk).2.2.2.2.2.1)
    (fun k hk => (hΦ k hk).2.2.2.1) (fun k hk => (hΦ k hk).2.2.2.2.1)
    (fun k hk => (hΦ k hk).2.2.2.2.2.2.1) hη hα hγ (n := 3) le_rfl hδ (C₀ := δ)
    (fun s => ⟨(h s).1.1, (h s).1.2.1⟩) (fun s => ⟨(h s).2.1.1, (h s).2.1.2.1⟩)
    (isBddSmooth_deriv_weightExponent (-δ) 0) (isBddSmooth_deriv_weightExponent 0 δ) hT₀
    ((isFlowLine_constantData_iff hf hc _ _ L).2 hL) hL'
    (fun s => (h s).1.2.2.1) (fun s => (h s).2.1.2.2.1)
    (fun T hT => ⟨(hall T hT).1, (hall T hT).2.1, (hall T hT).2.2.1⟩)
  obtain ⟨ρ, hρ, hanti, hbound⟩ := exists_weightedHalfLine_bounds H (n := 3) le_rfl (C' := C)
    hδ.le hδμ (fun s => ⟨(h s).1.2.1, (h s).1.2.2.1⟩)
    (fun s => ⟨(h s).2.1.2.1, (h s).2.1.2.2.1⟩) (fun s => ⟨(h s).2.1.1, (h s).2.1.2.2.2.1⟩)
  obtain ⟨R, -, hdecay⟩ := exists_weightedHalfLine_decay H (n := 3) le_rfl (C' := C) (C₀ := δ)
    (φ := fun T t => weightExponent (-δ) 0 t + weightExponent 0 δ (t - 2 * T)) hδμ.le
    fun T hT t => by
      rcases abs_choice t with ht | ht <;> rw [ht]
      · nlinarith [(h (t - 2 * T)).2.1.2.2.1, (h t).1.2.1]
      · nlinarith [(h t).1.2.2.1, (h (t - 2 * T)).2.1.2.1, mul_nonneg hδ.le hT]
  have h0 : (0 : ℝ) ≤ T₀ := zero_le_two.trans hT₀
  refine ⟨δ, T₀, R, ρ, fun T => (u T : PairPath M), hδ, hT₀, hρ,
    ⟨ρ T₀, fun T hT => hanti hT⟩, fun T hT => ?_⟩
  obtain ⟨hb, hd⟩ := hbound T₀ u w h0 (fun T hT => (hu T hT).2.1)
    (fun T hT => (hall T hT).2.2.2.1)
    (fun T T' hT hT' => ((hall T hT).2.2.2.2.2.2.1 T' hT').1) T hT
  exact ⟨(hu T hT).1, fun t i x => (hu T hT).2.2 t i x, hb,
    hdecay T₀ u w h0 (fun T hT => (hu T hT).2.1) (fun T hT => (hall T hT).2.2.2.1) T hT, hd⟩

/-- **The glued trajectories of a pair.**  For constant data two regular trajectories of index one
between ends with injective Hessians, the last critical, give for long lengths trajectories `B T`
in temporal gauge from the first end to gauge images of the last with its value of the functional,
so that the drops add: continuous in the length, uniformly near the spliced paths `P₀ T`, moving
slowly away from them, and near each trajectory on its window, with the first derivatives of the
corrected paths. -/
theorem exists_gluedPairPoints (hf : ∀ t, H.frame t = e) (hc : ∀ t, H.coeff t = 0)
    (hL : IsFlowLine P π α η L) (hL' : IsFlowLine P π η γ L') (hα : IsConnection α)
    (hη : IsConnection η) (hγ : γ ∈ criticalSet P π) (hreg : IsRegular P π L)
    (hidx : HasIndexOne P π L) (hreg' : IsRegular P π L') (hidx' : HasIndexOne P π L')
    (hinjα : Function.Injective (hessianEnd P π hα))
    (hinjη : Function.Injective (hessianEnd P π hη))
    (hinjγ : Function.Injective (hessianEnd P π hγ.1)) :
    ∃ (δ T₁ R L₀ : ℝ) (ρ : ℝ → ℝ) (v : ℝ → PairPath M) (u : ℝ → ℝ → M → ℍ[ℝ])
      (g : ℝ → M → ℍ[ℝ]) (B : ℝ → ℝ → Form M) (E P₀ : ℝ → C(ℝ × M, Fin 3 → ℍ[ℝ])),
      0 < δ ∧ 2 ≤ T₁ ∧ Tendsto ρ atTop (𝓝 0) ∧ (∃ K, ∀ T, T₁ ≤ T → ρ T ≤ K) ∧
      ContinuousOn E (Ici T₁) ∧
      (∀ T t i x, P₀ T (t, x) i = preglue η L L' T (t - T) i x) ∧
      (∀ T Δ z, ‖P₀ (T + Δ) z - P₀ T z‖ ≤ L₀ * |Δ|) ∧
      (∀ T, T₁ ≤ T → IsEndPath e α γ fun t => preglue η L L' T (t - T)) ∧
      (∀ T, T₁ ≤ T → g T ∈ gaugeGroup M ∧
        IsFlowLine P π α (gaugeTransform e (g T) γ) (B T) ∧
        perturbedChernSimons P π (gaugeTransform e (g T) γ) = perturbedChernSimons P π γ ∧
        (∀ t x i, E T (t, x) i = B T t i x) ∧
        (∀ t, B T t = gaugeTransform e (u T t) (preglue η L L' T (t - T) + (v T t).2)) ∧
        IsSmoothFamily (fun t => (v T t).1) ∧ (∀ t x, ((v T t).1 x).re = 0) ∧
        IsSmoothFamily (u T) ∧ (∀ t, u T t ∈ gaugeGroup M) ∧
        (∀ t x, HasDerivAt (fun s => u T s x) (-(v T t).1 x * u T t x) t) ∧
        (∀ x, Tendsto (fun t => u T t x) atBot (𝓝 1)) ∧
        ∀ i x, Tendsto (fun t => e.deriv i (u T t) x) atBot (𝓝 0)) ∧
      (∀ T, T₁ ≤ T → v T ∈ sections e ∧
        (∀ t x, ‖(v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i (v T t).1 x‖ ≤ ρ T * Real.exp (-δ * |t|) ∧ ‖(v T t).2 i x‖ ≤ ρ T ∧
            ∀ k, ‖e.deriv k ((v T t).2 i) x‖ ≤ ρ T) ∧
        (∀ t i x, ‖(v T t).2 i x‖ ≤ R * Real.exp (-δ * |t|) ∧
          ∀ k, ‖e.deriv k ((v T t).2 i) x‖ ≤ R * Real.exp (-δ * |t|)) ∧
        ∀ T' ∈ Icc T (T + 1), ∀ t x,
          ‖(v T t).1 x - (v T' t).1 x‖ ≤ ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
          ∀ i, ‖e.deriv i (v T t).1 x - e.deriv i (v T' t).1 x‖ ≤
              ρ T * |T - T'| * Real.exp (-δ * |t|) ∧
            ‖(v T t).2 i x - (v T' t).2 i x‖ ≤ ρ T * |T - T'| ∧
            ∀ k, ‖e.deriv k ((v T t).2 i) x - e.deriv k ((v T' t).2 i) x‖ ≤ ρ T * |T - T'|) ∧
      (∀ S, ∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-S) S, ∀ i x,
        ‖(preglue η L L' T (s - T) + (v T s).2) i x - L s i x‖ ≤ ε ∧
        ∀ k, ‖e.deriv k ((preglue η L L' T (s - T) + (v T s).2) i) x - e.deriv k (L s i) x‖ ≤
          ε) ∧
      (∀ S, ∀ ε > 0, ∀ᶠ T in atTop, ∀ s ∈ Icc (-S) S, ∀ i x,
        ‖(preglue η L L' T (2 * T + s - T) + (v T (2 * T + s)).2) i x - L' s i x‖ ≤ ε ∧
        ∀ k, ‖e.deriv k ((preglue η L L' T (2 * T + s - T) + (v T (2 * T + s)).2) i) x -
          e.deriv k (L' s i) x‖ ≤ ε) ∧
      (∀ ε > 0, ∀ᶠ T in atTop, ∀ z, ‖E T z - P₀ T z‖ ≤ ε) ∧
      ∀ ε > 0, ∀ᶠ T in atTop, ∀ Δ ∈ Icc (0 : ℝ) 1, ∀ z,
        ‖(E (T + Δ) z - P₀ (T + Δ) z) - (E T z - P₀ T z)‖ ≤ ε * Δ := by
  obtain ⟨δ, T₀, R, ρ, v, hδ, hT₀, hρ, hρK, hv⟩ := exists_pairCorrections hf hc hL hL' hα hη
    hγ.1 hreg hidx hreg' hidx' hinjα hinjη hinjγ
  obtain ⟨P₀, L₀, -, hP, hsz, hlip, hP'⟩ := exists_splicedFamily hα hη hη hγ.1 hη
    (isEndPath_of_isFlowLine hL) (isEndPath_of_isFlowLine hL') (-1)
  simp only [neg_one_mul, ← sub_eq_add_neg] at hP hsz hlip
  have hend := fun T => isEndPath_rightPreglue H ((isFlowLine_constantData_iff hf hc _ _ L).2 hL)
    hL' hα hγ.1 hη T
  obtain ⟨T₁, E, B, g, u, hT₁, hEc, hB, hnear, hslow⟩ := exists_pairTrajectories
    (A := fun T t => preglue η L L' T (t - T)) (L₀ := L₀) (v := v) hf hc hα hγ hδ
    (fun T _ => hend T) (fun T T' _ _ t i x => ⟨hsz T t i x, hlip T T' t i x⟩) hρ hρK
    (fun T hT => ⟨(hv T hT).1, (hv T hT).2.1⟩) (fun T hT => (hv T hT).2.2.1)
    (fun T hT => (hv T hT).2.2.2.2) fun T _ t x i => hP T t i x
  have hvc : ∀ T, T₀ ≤ T → ∀ t, IsConnection (v T t).2 := fun T hT t =>
    (isSmoothPair_of_mem_sections (hv T hT).1 t).2.2
  have hwin := fun {κ : ℝ} {Z : ℝ → Form M} (S : ℝ) (hZ : ∀ᶠ T in atTop, ∀ s ∈ Icc (-S) S,
      preglue η L L' T (κ * T + s - T) = Z s) (hZc : ∀ s, IsConnection (Z s)) {ε : ℝ}
      (hε : 0 < ε) =>
    eventually_corrected_window_sub_le (e := e) (f := e)
      (A := fun T t => preglue η L L' T (t - T)) (L := Z) (κ := κ) (R := S)
      (fun T hT => (hv T hT).2.2.1) hρ hZ hZc hvc hε
  refine ⟨δ, T₁, R, L₀, ρ, v, u, g, B, E, P₀, hδ, hT₀.trans hT₁, hρ,
    hρK.imp fun K hK T hT => hK T (hT₁.trans hT), hEc, hP, hP', fun T _ => hend T, hB,
    fun T hT => ?_, fun S ε hε => ?_, fun S ε hε => hwin S ?_ hL'.1 hε, hnear, hslow⟩
  · have h := hv T (hT₁.trans hT)
    exact ⟨h.1, h.2.2⟩
  · refine (hwin (κ := 0) S ?_ hL.1 hε).mono fun T hT s hs => by
      simpa only [zero_mul, zero_add] using hT s hs
    filter_upwards [eventually_ge_atTop (S + 1)] with T hT s hs
    rw [preglue_of_le _ _ _ _ (by linarith [hs.2])]
    exact congrArg L (by ring)
  · filter_upwards [eventually_ge_atTop (S + 1)] with T hT s hs
    rw [preglue_of_ge _ _ _ _ (by linarith [hs.1])]
    exact congrArg L' (by ring)

end FarTopology.InstantonClosed

end
