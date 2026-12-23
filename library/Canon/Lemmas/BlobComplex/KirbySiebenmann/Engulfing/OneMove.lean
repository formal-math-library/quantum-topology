/-
One move of a thin set in a chart.
-/
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.ChartMoves
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.Gaps
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.PLCube
import Canon.Lemmas.BlobComplex.KirbySiebenmann.Engulfing.Push
import Canon.Lemmas.StatementNotions.PLTopology.Approximation

/-!
# One move

A piecewise-linear embedding `f` of a thin set in a manifold is changed in a chart, where all points
move in one direction, each by its own length.  As near to the changed map as one likes there is a
piecewise-linear embedding `g` such that an open set that contains the image of `g` and finitely
many arcs can be pushed over the image of `f`.

## Main results

* `KirbySiebenmann.exists_direction`: general directions.
* `KirbySiebenmann.exists_move`: the move.
* `KirbySiebenmann.hasMoves_of_isThin`: if the part that moves is so thin that there are no arcs,
  then moves lead back to engulfed sets.
-/

open Set Metric Topology PLBlob PLTopology

noncomputable section

namespace KirbySiebenmann

variable {n : ℕ}

/-- Two maps that differ in one direction of a chart differ by a continuous function. -/
theorem exists_displacement {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (φ : OpenPartialHomeomorph Y (Fin n → ℝ)) {f f' : C(X, Y)} {K : Set X}
    (hK : IsClosed K) (hff' : EqOn f' f Kᶜ) (hf : MapsTo f K φ.source)
    (hf' : MapsTo f' K φ.source) {v : Fin n → ℝ} (hv : v ≠ 0)
    (h : ∀ x ∈ K, ∃ t : ℝ, 0 ≤ t ∧ φ (f' x) = φ (f x) + t • v) :
    ∃ d : C(X, ℝ), (∀ x, 0 ≤ d x) ∧ (∀ x, f' x = f x → d x = 0) ∧
      ∀ x ∈ K, φ (f' x) = φ (f x) + d x • v := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  let D (x : X) : ℝ := if x ∈ K then (φ (f' x) i - φ (f x) i) / v i else 0
  have hD {x} (hx : x ∈ K) : 0 ≤ D x ∧ φ (f' x) = φ (f x) + D x • v := by
    obtain ⟨t, ht, htx⟩ := h x hx
    have : D x = t := by
      simp only [D, if_pos hx, htx, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
      exact mul_div_cancel_right₀ t hi
    exact this ▸ ⟨ht, htx⟩
  have hD0 {x} (hx : f' x = f x) : D x = 0 := by
    simp only [D, hx, sub_self, zero_div, ite_self]
  have hc {g : C(X, Y)} (hg : MapsTo g K φ.source) : ContinuousOn (fun x => φ (g x)) K :=
    φ.continuousOn.comp (map_continuous g).continuousOn hg
  have h1 : ContinuousOn D K :=
    (((continuous_apply i).comp_continuousOn (hc hf')).sub
      ((continuous_apply i).comp_continuousOn (hc hf)) |>.div_const (v i)).congr
        fun x hx => if_pos hx
  have h2 : ContinuousOn D (closure Kᶜ) := (continuousOn_const (c := (0 : ℝ))).congr fun x hx =>
    hD0 (hff'.closure (map_continuous f') (map_continuous f) hx)
  have h3 : Continuous D := by
    rw [← continuousOn_univ, ← union_compl_self K]
    exact (h1.union_of_isClosed h2 hK isClosed_closure).mono
      (union_subset_union_right K subset_closure)
  exact ⟨⟨D, h3⟩, fun x => by
    by_cases hx : x ∈ K
    · exact (hD hx).1
    · exact (hD0 (hff' hx)).ge, fun x => hD0, fun x hx => (hD hx).2⟩

/-- Near every direction there is one for which finitely many pairs lie behind each other and no two
points have the same end. -/
theorem exists_direction {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {p : X → V} (hp : Function.Injective p) {τ : X → ℝ} (hτ : ∀ x, 0 ≤ τ x)
    {d d' : ℕ} {S T : Set V} (hS : IsThin d S) (hT : IsThin d' T)
    (hd : d + d' < Module.finrank ℝ V) (hpS : ∀ x, 0 < τ x → p x ∈ S) (hpT : ∀ x, p x ∈ T) {v : V}
    (hv : v ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : V, ‖u - v‖ < ε ∧ u ≠ 0 ∧ (movingPairs p τ u).Finite ∧
      (d + d' + 1 < Module.finrank ℝ V → movingPairs p τ u = ∅) ∧
        Function.Injective fun x => p x + τ x • u := by
  obtain ⟨G, -, hGd, hG⟩ := hS.exists_isOpen_dense hT hd
  obtain ⟨w, hw, hwG⟩ := Metric.dense_iff.1 hGd v (min (ε / 2) ‖v‖)
    (lt_min (half_pos hε) (norm_pos_iff.2 hv))
  rw [mem_ball_iff_norm, lt_min_iff] at hw
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw
  obtain ⟨h1, h2⟩ := hG w hwG
  -- the pairs do not depend on the length of the direction
  have hsub : ∀ z ∈ movingPairs p τ w, (p z.1, p z.2) ∈ pairsAlong S T w := fun z ⟨h, h0, r, hr⟩ =>
    ⟨hpS _ h0, hpT _, hp.ne h, r, by rw [hr, add_sub_cancel_left]⟩
  have hfin : (movingPairs p τ w).Finite :=
    (h1.preimage (hp.prodMap hp).injOn).subset hsub
  have hpair (l : ℝ) (hl : l ≠ 0) : movingPairs p τ (l • w) = movingPairs p τ w := by
    ext z
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun ⟨r, hr⟩ => ⟨r * l, ?_⟩,
      fun ⟨r, hr⟩ => ⟨r / l, ?_⟩⟩
    · rw [hr, smul_smul]
    · rw [hr, smul_smul, div_mul_cancel₀ r hl]
  choose! r hr using fun z (h : z ∈ movingPairs p τ w) => h.2.2
  have hθ : 0 < min 1 (ε / (2 * ‖w‖)) := lt_min one_pos (by positivity)
  obtain ⟨l, hl, hlb⟩ := ((Ioo_infinite (sub_lt_self 1 hθ)).sdiff
    (hfin.image fun z => r z / (τ z.1 - τ z.2))).nonempty
  have hl0 : 0 < l := by linarith [hl.1, min_le_left 1 (ε / (2 * ‖w‖))]
  refine ⟨l • w, ?_, smul_ne_zero hl0.ne' hw0, hpair l hl0.ne' ▸ hfin, fun h => ?_, ?_⟩
  · have h3 : ‖l • w - w‖ ≤ ε / 2 := by
      have h4 : l • w - w = (l - 1) • w := by rw [sub_smul, one_smul]
      rw [h4, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith [hl.2])]
      have h5 : -(l - 1) ≤ ε / (2 * ‖w‖) := by linarith [hl.1, min_le_right 1 (ε / (2 * ‖w‖))]
      calc _ ≤ ε / (2 * ‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right h5 (norm_nonneg w)
        _ = ε / 2 := by field_simp [norm_ne_zero_iff.2 hw0]
    calc ‖l • w - v‖ = ‖(l • w - w) + (w - v)‖ := by rw [sub_add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ < ε := by linarith [hw.1]
  · rw [hpair l hl0.ne', eq_empty_iff_forall_notMem]
    exact fun z hz => notMem_empty _ (h2 h ▸ hsub z hz)
  · have key {x y : X} (hxy : x ≠ y) (h : p x + τ x • l • w = p y + τ y • l • w) : ¬ 0 < τ x := by
      intro h0
      have hz : (x, y) ∈ movingPairs p τ w := ⟨hxy, h0, (τ x - τ y) * l, by
        rw [mul_smul, sub_smul, ← add_sub_assoc, h, add_sub_cancel_right]⟩
      have h3 : p y = p x + ((τ x - τ y) * l) • w := by
        rw [mul_smul, sub_smul, ← add_sub_assoc, h, add_sub_cancel_right]
      have h4 : r (x, y) = (τ x - τ y) * l :=
        smul_left_injective ℝ hw0 (add_left_cancel ((hr (x, y) hz).symm.trans h3))
      have h5 : τ x - τ y ≠ 0 := by
        intro h5
        rw [h5, zero_mul, zero_smul, add_zero] at h3
        exact hxy (hp h3.symm)
      exact hlb ⟨(x, y), hz, (congrArg (· / (τ x - τ y)) h4).trans (mul_div_cancel_left₀ l h5)⟩
    intro x y h
    by_contra hxy
    have hx := (hτ x).antisymm' (not_lt.1 (key hxy h))
    have hy := (hτ y).antisymm' (not_lt.1 (key (Ne.symm hxy) h.symm))
    simp only [hx, hy, zero_smul, add_zero] at h
    exact hxy (hp h)

variable {W : Manifold n} {O : Set W} {P : Set (Fin W.ambientDim → ℝ)} {A : Set P}

/-- The image of a thin set in a chart is thin. -/
theorem isThin_image_chart [CompactSpace P] (c : PLCube W O) {f : P → W} (hf : IsPL f) {d : ℕ}
    {B : Set P} (hB : IsThin d (Subtype.val '' B)) {L : Set P} (hL : IsCompact L) (hBL : B ⊆ L)
    (hLc : MapsTo f L c.toChart.source) : IsThin d ((fun x => c.toChart (f x)) '' B) := by
  obtain ⟨F, hF⟩ := exists_extension f
  obtain ⟨κ, hκ, hκ'⟩ := c.exists_isPLOn
  have hP : IsCompact P := isCompact_iff_compactSpace.2 ‹_›
  have hFP : IsPLOn F P := isPLOn_of_isCompact hP ((isPL_iff_isPLOn hF).1 hf)
  have h1 : IsThin d (F '' (Subtype.val '' B)) := hB.image (hFP.mono (Subtype.coe_image_subset P B))
  have h2 : F '' (Subtype.val '' B) ⊆ F '' (Subtype.val '' L) := by gcongr
  have h3 : IsPLOn κ (F '' (Subtype.val '' L)) := by
    refine hκ' _ ?_ ((hL.image continuous_subtype_val).image_of_continuousOn
      (hFP.1.mono (Subtype.coe_image_subset P L)))
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact hF x ▸ hLc hx
  have h4 := h1.image (h3.mono h2)
  rwa [image_image, image_image, image_congr fun x hx => (congrArg κ (hF x)).trans
    (hκ (f x) (hLc (hBL hx)))] at h4

/-- A map that is changed by a piecewise-linear displacement in a chart is piecewise linear. -/
theorem isPL_of_displacement [CompactSpace P] (c : PLCube W O) {f g : P → W} (hf : IsPL f)
    {K : Set P} (hK : IsClosed K) (hfK : MapsTo f K c.toChart.source)
    {τ : (Fin W.ambientDim → ℝ) → ℝ} (hτ : IsPLOn τ univ) {u : Fin n → ℝ} {L : Set (Fin n → ℝ)}
    (hL : IsCompact L) (hL1 : L ⊆ ball 0 1) (hmem : ∀ x ∈ K, c.toChart (f x) + τ x • u ∈ L)
    (hgK : ∀ x ∈ K, g x = c.toChart.symm (c.toChart (f x) + τ x • u))
    (hg : ∀ x ∉ K, g x = f x) (hτ0 : ∀ x ∉ K, τ x = 0) : IsPL g := by
  obtain ⟨F, hF⟩ := exists_extension f
  obtain ⟨G, hG⟩ := exists_extension g
  obtain ⟨κ, hκ, hκ'⟩ := c.exists_isPLOn
  have hP : IsCompact P := isCompact_iff_compactSpace.2 ‹_›
  have hFP : IsPLOn F P := isPLOn_of_isCompact hP ((isPL_iff_isPLOn hF).1 hf)
  have hKP : Subtype.val '' K ⊆ P := Subtype.coe_image_subset P K
  have hKc : IsCompact (Subtype.val '' K) := hK.isCompact.image continuous_subtype_val
  have h1 : IsPLOn (fun x => κ (F x) + τ x • u) (Subtype.val '' K) := by
    refine ((hκ' (F '' (Subtype.val '' K)) ?_ (hKc.image_of_continuousOn (hFP.1.mono hKP))).comp
      (hFP.mono hKP) (mapsTo_image _ _)).add ?_
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact hF x ▸ hfK hx
    · exact (isPLOn_of_isLinearMap (LinearMap.toSpanSingleton ℝ _ u).isLinear univ).comp
        (hτ.mono (subset_univ _)) (mapsTo_univ _ _)
  have h2 : IsPLOn G (Subtype.val '' K) := by
    refine ((c.isPLOn_symm hL hL1).comp h1 ?_).congr ?_
    · rintro _ ⟨x, hx, rfl⟩
      show κ (F x) + τ x • u ∈ L
      rw [hF, hκ _ (hfK hx)]
      exact hmem x hx
    · rintro _ ⟨x, hx, rfl⟩
      rw [hG, hgK x hx, Function.comp_apply, hF, hκ _ (hfK hx)]
  have h3 : IsPLOn G {x | x ∈ P ∧ τ x = 0} := by
    refine (hFP.mono fun x hx => hx.1).congr ?_
    rintro x ⟨hxP, hx0⟩
    lift x to P using hxP
    rw [hG, hF]
    by_cases hxK : x ∈ K
    · rw [hgK _ hxK, hx0, zero_smul, add_zero, c.toChart.left_inv (hfK hxK)]
    · rw [hg _ hxK]
  refine (isPL_iff_isPLOn hG).2 fun x _ => ⟨P, self_mem_nhdsWithin, ?_⟩
  refine (h2.union hKc.isClosed (hP.isClosed.inter (isClosed_eq
    (continuousOn_univ.1 hτ.1) continuous_const)) h3).mono fun x hx => ?_
  by_cases hxK : (⟨x, hx⟩ : P) ∈ K
  · exact .inl ⟨_, hxK, rfl⟩
  · exact .inr ⟨hx, hτ0 _ hxK⟩

/-- **One move.**  A map `f'` differs from the embedding `f` in one direction of a chart.  Near it
there is an embedding `g`, and there are finitely many segments `{a + r • u | 0 ≤ r ≤ l}` in the
chart, each given by `(a, l)`, with only their ends on the image of `g`, such that an open set that
contains all these can be pushed over the image of `f`.  If the part that moves is thinner still,
there are no segments. -/
theorem exists_move [CompactSpace P] (c : PLCube W O) {f f' : C(P, W)} (hf : f ∈ plEmbeddings W P A)
    {K : Set P} (hK : IsClosed K) (hff' : EqOn f' f Kᶜ) (hA : EqOn f' f A)
    (hfK : MapsTo f K c.toChart.source) (hfK' : MapsTo f' K c.toChart.source) {v : Fin n → ℝ}
    (hv : ∀ x ∈ K, ∃ t : ℝ, 0 ≤ t ∧ c.toChart (f' x) = c.toChart (f x) + t • v)
    {N : Set C(P, W)} (hN : N ∈ 𝓝 f') {d d' : ℕ} (hd : IsThin d (Subtype.val '' Aᶜ))
    (hd' : IsThin d' P) (hdn : d + d' < n) :
    ∃ g ∈ plEmbeddings W P A ∩ N, ∃ (Γ : Set ((Fin n → ℝ) × ℝ)) (u : Fin n → ℝ), Γ.Finite ∧
      (d + d' + 1 < n → Γ = ∅) ∧
      (∀ γ ∈ Γ, 0 < γ.2 ∧ (∀ r ∈ Icc 0 γ.2, γ.1 + r • u ∈ ball 0 1) ∧
        c.toChart.symm γ.1 ∈ range g ∧ c.toChart.symm (γ.1 + γ.2 • u) ∈ range g ∧
          ∀ r ∈ Ioo 0 γ.2, c.toChart.symm (γ.1 + r • u) ∉ range g) ∧
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, ∀ r ∈ Ioo 0 γ.2, ∀ r' ∈ Icc 0 γ'.2, γ.1 + r • u = γ'.1 + r' • u →
        γ = γ') ∧
      ∀ G, IsOpen G → range g ⊆ G →
        (∀ γ ∈ Γ, ∀ r ∈ Icc 0 γ.2, c.toChart.symm (γ.1 + r • u) ∈ G) →
          ∃ h : W.Homeo W, (∀ x, h (f x) ∈ G) ∧ ∃ C ⊆ O, IsCompact C ∧ ∀ x ∉ C, h x = x := by
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = c.toChart := ⟨_, rfl⟩
  have hφt : φ.target = ball 0 1 := hφ ▸ c.target_eq
  rw [← hφ] at hfK hfK' hv ⊢
  by_cases hv0 : v = 0
  · have h : f' = f := ContinuousMap.ext fun x => by
      by_cases hx : x ∈ K
      · obtain ⟨t, -, ht⟩ := hv x hx
        rw [hv0, smul_zero, add_zero] at ht
        exact φ.injOn (hfK' hx) (hfK hx) ht
      · exact hff' hx
    exact ⟨f, ⟨hf, h ▸ mem_of_mem_nhds hN⟩, ∅, 0, finite_empty, fun _ => rfl, by simp, by simp,
      fun G _ hG _ => ⟨.refl _, fun x => hG (mem_range_self x), ∅, empty_subset _, isCompact_empty,
        fun _ _ => rfl⟩⟩
  have hKc : IsCompact K := hK.isCompact
  have hcont {g : C(P, W)} (hg : MapsTo g K φ.source) : ContinuousOn (fun x => φ (g x)) K :=
    φ.continuousOn.comp (map_continuous g).continuousOn hg
  -- the radius of a smaller cube that contains the move
  obtain ⟨r, ⟨hr0, hr1⟩, hr⟩ := exists_pos_lt_subset_ball one_pos
    ((hKc.image_of_continuousOn (hcont hfK)).union
      (hKc.image_of_continuousOn (hcont hfK'))).isClosed
    (x := 0) (union_subset (by
      rintro _ ⟨x, hx, rfl⟩
      exact hφt ▸ φ.map_source (hfK hx)) (by
      rintro _ ⟨x, hx, rfl⟩
      exact hφt ▸ φ.map_source (hfK' hx)))
  obtain ⟨hrf, hrf'⟩ := union_subset_iff.1 hr
  obtain ⟨R, hrR, hR1⟩ := exists_between hr1
  have hR : closedBall (0 : Fin n → ℝ) R ⊆ ball 0 1 := closedBall_subset_ball hR1
  -- the displacement
  obtain ⟨δ, hδ0, hδz, hδK⟩ := exists_displacement φ hK hff' hfK hfK' hv0 hv
  obtain ⟨D, hD0, hD⟩ : ∃ D, 0 ≤ D ∧ ∀ x, δ x ≤ D := by
    obtain ⟨D, hD⟩ := (isCompact_range δ.continuous).bddAbove
    exact ⟨max D 0, le_max_right _ _, fun x => (hD (mem_range_self x)).trans (le_max_left _ _)⟩
  obtain ⟨ε, hε, hεN⟩ := Metric.mem_nhds_iff.1 hN
  have huc : UniformContinuousOn φ.symm (closedBall 0 R) :=
    (isCompact_closedBall 0 R).uniformContinuousOn_of_continuous
      (φ.continuousOn_symm.mono (hφt ▸ hR))
  obtain ⟨ρ₀, hρ₀, hρ₀'⟩ := Metric.uniformContinuousOn_iff.1 huc ε hε
  obtain ⟨ρ, hρ, hρρ₀, hρr⟩ : ∃ ρ > 0, ρ ≤ ρ₀ ∧ ρ ≤ R - r :=
    ⟨min ρ₀ (R - r), lt_min hρ₀ (sub_pos.2 hrR), min_le_left _ _, min_le_right _ _⟩
  obtain ⟨τ, hτ, hτ0, hτδ⟩ := exists_isPLOn_abs_sub_lt_of_nonneg hδ0
    (ε := ρ / (2 * (‖v‖ + 1))) (by positivity)
  have hτz {x : P} (hx : f' x = f x) : τ x = 0 := (hτδ x).2 (hδz x hx)
  have hτc : Continuous fun x : P => τ x := (continuousOn_univ.1 hτ.1).comp continuous_subtype_val
  -- the points that may lie in the way
  let X₁ : Set P := f ⁻¹' (φ.symm '' closedBall 0 R)
  have hX₁ : IsClosed X₁ := ((isCompact_closedBall 0 R).image_of_continuousOn
    (φ.continuousOn_symm.mono (hφt ▸ hR))).isClosed.preimage (map_continuous f)
  have hX₁' {y : W} (hy : y ∈ φ.symm '' closedBall 0 R) : y ∈ φ.source ∧ φ y ∈ closedBall 0 R := by
    obtain ⟨z, hz, rfl⟩ := hy
    exact ⟨φ.map_target (hφt ▸ hR hz), (φ.right_inv (hφt ▸ hR hz)).symm ▸ hz⟩
  have hKX₁ : K ⊆ X₁ := fun x hx => ⟨φ (f x),
    ball_subset_closedBall (ball_subset_ball hrR.le (hrf ⟨x, hx, rfl⟩)), φ.left_inv (hfK hx)⟩
  have : CompactSpace X₁ := isCompact_iff_compactSpace.1 hX₁.isCompact
  have hp : Function.Injective fun x : X₁ => φ (f x) := fun x y h =>
    Subtype.ext (hf.2.1 (φ.injOn (hX₁' x.2).1 (hX₁' y.2).1 h))
  have hpc : Continuous fun x : X₁ => φ (f x) :=
    continuousOn_univ.1 (φ.continuousOn.comp
      ((map_continuous f).comp continuous_subtype_val).continuousOn fun x _ => (hX₁' x.2).1)
  have hS : IsThin d ((fun x => φ (f x)) '' (K ∩ Aᶜ)) := hφ ▸ isThin_image_chart c hf.1
    (hd.mono (image_mono inter_subset_right)) hKc inter_subset_left (hφ ▸ hfK)
  have hT : IsThin d' ((fun x => φ (f x)) '' X₁) := hφ ▸ isThin_image_chart c hf.1
    (hd'.mono (Subtype.coe_image_subset P X₁)) hX₁.isCompact subset_rfl
      fun x hx => hφ ▸ (hX₁' hx).1
  have hτK {x : P} (hx : 0 < τ x) : x ∈ K ∩ Aᶜ :=
    ⟨by_contra fun h => hx.ne' (hτz (hff' h)), fun h => hx.ne' (hτz (hA h))⟩
  obtain ⟨u, hu, hu0, hfin, hemp, hinj⟩ := exists_direction hp (τ := fun x => τ x)
    (fun x => hτ0 x) hS hT (by simpa using hdn) (fun x hx => ⟨x, hτK hx, rfl⟩)
    (fun x => ⟨x, x.2, rfl⟩) hv0 (ε := min 1 (ρ / (2 * (D + 1)))) (by positivity)
  rw [lt_min_iff] at hu
  have hest {x : P} (hx : x ∈ K) : ‖φ (f x) + τ x • u - φ (f' x)‖ < ρ := by
    have h1 : φ (f x) + τ x • u - φ (f' x) = (τ x - δ x) • u + δ x • (u - v) := by
      rw [hδK x hx]
      module
    have h2 : ‖u‖ ≤ ‖v‖ + 1 := by
      calc ‖u‖ = ‖v + (u - v)‖ := by rw [add_sub_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (by linarith [hu.1])
    have h3 : |τ x - δ x| * ‖u‖ ≤ ρ / 2 := by
      calc _ ≤ ρ / (2 * (‖v‖ + 1)) * (‖v‖ + 1) :=
            mul_le_mul (hτδ x).1.le h2 (norm_nonneg u) (by positivity)
        _ = ρ / 2 := by field_simp
    have h4 : δ x * ‖u - v‖ < ρ / 2 := by
      calc _ ≤ D * (ρ / (2 * (D + 1))) := mul_le_mul (hD x) hu.2.le (norm_nonneg _) hD0
        _ < ρ / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
          nlinarith
    rw [h1]
    refine (norm_add_le _ _).trans_lt ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (hδ0 x)]
    linarith
  have hend {x : P} (hx : x ∈ K) : φ (f x) + τ x • u ∈ ball 0 R := by
    have h1 := hrf' ⟨x, hx, rfl⟩
    rw [mem_ball_zero_iff] at h1 ⊢
    calc ‖φ (f x) + τ x • u‖ = ‖φ (f' x) + (φ (f x) + τ x • u - φ (f' x))‖ := by rw [add_sub_cancel]
      _ ≤ _ := norm_add_le _ _
      _ < R := by linarith [hest hx]
  -- the moved map
  obtain ⟨g, hgK, hg⟩ := exists_eqOn_chart φ hK hfK (u := fun x => φ (f x) + τ x • u)
    ((hcont hfK).add (hτc.smul continuous_const).continuousOn)
    (fun x hx => hφt ▸ hR (ball_subset_closedBall (hend hx)))
    fun x hx => by
      rw [hτz (hff'.closure (map_continuous f') (map_continuous f) hx.2), zero_smul, add_zero]
  have hgK' {x : P} (hx : x ∉ K) : g x = f x ∧ τ x = 0 := ⟨hgK hx, hτz (hff' hx)⟩
  have hgX (x : X₁) : g x ∈ φ.symm '' closedBall 0 R ∧ φ (g x) = φ (f x) + τ x • u := by
    by_cases hx : x.1 ∈ K
    · have h1 := ball_subset_closedBall (hend hx)
      refine ⟨⟨_, h1, (hg x hx).symm⟩, ?_⟩
      rw [hg x hx, φ.right_inv (hφt ▸ hR h1)]
    · obtain ⟨h1, h2⟩ := hgK' hx
      rw [h1, h2, zero_smul, add_zero]
      exact ⟨x.2, rfl⟩
  have hgX' {x : P} (hx : g x ∈ φ.symm '' closedBall 0 R) : x ∈ X₁ := by
    by_cases hxK : x ∈ K
    · exact hKX₁ hxK
    · exact mem_preimage.2 ((hgK' hxK).1 ▸ hx)
  have hginj : Function.Injective g := fun x y h => by
    by_cases hx : x ∈ X₁
    · have hy : y ∈ X₁ := hgX' (h ▸ (hgX ⟨x, hx⟩).1)
      exact congrArg Subtype.val (hinj (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩)
        ((hgX ⟨x, hx⟩).2.symm.trans ((congrArg φ h).trans (hgX ⟨y, hy⟩).2)))
    · have hy : y ∉ X₁ := fun hy => hx (hgX' (h.symm ▸ (hgX ⟨y, hy⟩).1))
      exact hf.2.1 ((hgK' fun h => hx (hKX₁ h)).1.symm.trans
        (h.trans (hgK' fun h => hy (hKX₁ h)).1))
  have hgPL : IsPL g := by
    subst hφ
    exact isPL_of_displacement c hf.1 hK hfK hτ (isCompact_closedBall 0 R) hR
      (fun x hx => ball_subset_closedBall (hend hx)) hg (fun x hx => (hgK' hx).1)
      fun x hx => (hgK' hx).2
  have hgA : ∀ x ∈ A, g x = f x := fun x hx => by
    by_cases hxK : x ∈ K
    · rw [hg x hxK, hτz (hA hx), zero_smul, add_zero, φ.left_inv (hfK hxK)]
    · exact hgK hxK
  have hgf' : dist g f' < ε := (ContinuousMap.dist_lt_iff hε).2 fun x => by
    by_cases hx : x ∈ K
    · rw [hg x hx, ← φ.left_inv (hfK' hx)]
      refine hρ₀' _ (ball_subset_closedBall (hend hx)) _ (ball_subset_closedBall
        (ball_subset_ball hrR.le (hrf' ⟨x, hx, rfl⟩))) ?_
      rw [dist_eq_norm]
      exact (hest hx).trans_le hρρ₀
    · rwa [hgK hx, hff' hx, dist_self]
  have hseg {x : X₁} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ τ x) (h0 : 0 < τ x) :
      φ (f x) + t • u ∈ ball 0 R := by
    have hxK := (hτK h0).1
    have h1 := (convex_ball 0 R).add_smul_mem (ball_subset_ball hrR.le (hrf ⟨x, hxK, rfl⟩))
      (hend hxK) (t := t / τ x) ⟨div_nonneg ht h0.le, div_le_one_of_le₀ ht' h0.le⟩
    rwa [smul_smul, div_mul_cancel₀ t h0.ne'] at h1
  have hΓ {γ : (Fin n → ℝ) × ℝ} (hγ : γ ∈ gaps (fun x : X₁ => φ (f x)) (fun x => τ x) u) {r : ℝ}
      (hr : r ∈ Icc 0 γ.2) : γ.1 + r • u ∈ ball 0 R := by
    obtain ⟨hl, -, -, -, x, s, hs, hsl, hx⟩ := hγ
    rw [hx, add_assoc, ← add_smul]
    exact hseg (add_nonneg hs hr.1) ((add_le_add_right hr.2 s).trans hsl) (by linarith)
  have hsymm (x : X₁) : φ.symm (φ (f x) + τ x • u) = g x := by
    rw [← (hgX x).2, φ.left_inv (hX₁' (hgX x).1).1]
  refine ⟨g, ⟨⟨hgPL, hginj, fun x hx => (congrArg Subtype.val (hgA x hx)).trans (hf.2.2 x hx)⟩,
    hεN hgf'⟩, gaps (fun x : X₁ => φ (f x)) (fun x => τ x) u, u, finite_gaps hu0 hfin,
    fun h => gaps_eq_empty hu0 (hemp (by simpa using h)), fun γ hγ => ⟨hγ.1,
    fun r hr => hR (ball_subset_closedBall (hΓ hγ hr)), ?_, ?_, ?_⟩,
    fun γ hγ γ' hγ' r hr r' hr' h => gaps_eq_of_mem hγ hγ' hr hr' h, fun G hG hgG hΓG => ?_⟩
  · obtain ⟨x, hx⟩ := hγ.2.1
    exact ⟨x, by rw [hx, hsymm]⟩
  · obtain ⟨x, hx⟩ := hγ.2.2.1
    exact ⟨x, by rw [hx, hsymm]⟩
  · rintro r hr ⟨x, hx⟩
    have h1 := ball_subset_closedBall (hΓ hγ (Ioo_subset_Icc_self hr))
    have hxX : x ∈ X₁ := hgX' ⟨_, h1, hx.symm⟩
    refine hγ.2.2.2.1 r hr ⟨x, hxX⟩ ?_
    rw [← (hgX ⟨x, hxX⟩).2, hx, φ.right_inv (hφt ▸ hR h1)]
  -- the push
  have hG' : IsOpen (ball 0 1 ∩ φ.symm ⁻¹' G) := hφt ▸ φ.symm.isOpen_inter_preimage hG
  obtain ⟨H, hH, hHb, ⟨K₀, hK₀, hK₀c, hHK⟩, hHG⟩ := exists_parallel_push hpc
    (hτc.comp continuous_subtype_val) (fun x => hτ0 x) (N := ball 0 R)
    (B := range fun x : X₁ => φ (f x) + τ x • u) isOpen_ball hG'
    (isCompact_range (hpc.add ((hτc.comp continuous_subtype_val).smul continuous_const))).isClosed
    (fun x hx t ht => hseg ht.1 ht.2 hx) (fun x => mem_range_self x) fun x t ht hB t' ht' => by
      obtain ⟨y, hy⟩ := hB
      rcases mem_range_or_exists_gap hu0 hfin ht.1 ⟨y, hy.symm⟩ ht'.1 ht'.2 with
        ⟨y, hy⟩ | ⟨γ, hγ, r, hr, hr'⟩
      · refine (congrArg (· ∈ ball 0 1 ∩ φ.symm ⁻¹' G) hy).mpr ⟨?_, ?_⟩
        · exact hR ((hgX y).2 ▸ (hX₁' (hgX y).1).2)
        · exact mem_preimage.2 (hsymm y ▸ hgG (mem_range_self y.1))
      · exact (congrArg (· ∈ ball 0 1 ∩ φ.symm ⁻¹' G) hr').mpr
          ⟨hR (ball_subset_closedBall (hΓ hγ hr)), hΓG γ hγ r hr⟩
  obtain ⟨h, hh, hhK⟩ := c.exists_homeo hK₀c
    (fun z hz => hR (ball_subset_closedBall (hK₀ hz).1)) hH hHb hHK
  rw [← hφ] at hh hhK
  refine ⟨h, fun x => ?_, φ.symm '' K₀, ?_, ?_, hhK⟩
  · by_cases hx : x ∈ X₁
    · rw [← φ.left_inv (hX₁' hx).1, hh _ (hR (hX₁' hx).2)]
      exact (hHG ⟨x, hx⟩).2
    · rw [hhK _ fun h => hx (image_mono (fun z hz => ball_subset_closedBall (hK₀ hz).1) h),
        ← (hgK' fun h => hx (hKX₁ h)).1]
      exact hgG (mem_range_self x)
  · rintro _ ⟨z, hz, rfl⟩
    subst hφ
    exact c.source_subset (c.toChart.map_target (hR (ball_subset_closedBall (hK₀ hz).1)))
  · exact hK₀c.image_of_continuousOn (φ.continuousOn_symm.mono fun z hz =>
      hφt ▸ hR (ball_subset_closedBall (hK₀ hz).1))

/-- A set is engulfed if a homeomorphism with support in `O` carries it into an engulfed set. -/
theorem IsEngulfed.of_mapsTo {U R S : Set W} (hS : IsEngulfed O U S) {h : W.Homeo W} {C : Set W}
    (hR : MapsTo h R S) (hCO : C ⊆ O) (hC : IsCompact C) (hhC : ∀ x ∉ C, h x = x) :
    IsEngulfed O U R := by
  obtain ⟨k, hk, D, hDO, hD, hkD⟩ := hS
  refine ⟨k.trans h.symm, fun x hx => ?_, D ∪ C, union_subset hDO hCO, hD.union hC, fun x hx => ?_⟩
  · obtain ⟨y, hy, hyx⟩ := hk (hR hx)
    exact ⟨y, hy, by rw [PLHomeo.trans_apply, hyx, PLHomeo.symm_apply_apply]⟩
  · rw [mem_union, not_or] at hx
    rw [PLHomeo.trans_apply, hkD x hx.1]
    conv_lhs => rw [← hhC x hx.2]
    exact h.symm_apply_apply x

/-- If the part that moves is so thin that its points meet no others, then moves in charts lead back
to engulfed sets. -/
theorem hasMoves_of_isThin [CompactSpace P] {U : Set W} (hU : IsOpen U) {d d' : ℕ}
    (hd : IsThin d (Subtype.val '' Aᶜ)) (hd' : IsThin d' P) (hdn : d + d' + 1 < n) :
    HasMoves (PLCube.toChart : PLCube W O → _) A (plEmbeddings W P A)
      {f | IsEngulfed O U (range f)} := by
  intro c f hf f' v K hK hff' hA hfK hfK' hv N hN
  obtain ⟨g, hg, Γ, u, -, hΓ, -, -, hpush⟩ :=
    exists_move c hf hK hff' hA hfK hfK' hv hN hd hd' (by omega)
  refine ⟨g, hg, fun hgU => ?_⟩
  obtain ⟨k, hk, D, hDO, hD, hkD⟩ := id hgU
  obtain ⟨h, hh, C, hCO, hC, hhC⟩ := hpush (k '' U) (k.toHomeomorph.isOpenMap U hU) hk
    (by simp [hΓ hdn])
  exact (IsEngulfed.of_mapsTo ⟨k, subset_rfl, D, hDO, hD, hkD⟩ (mapsTo_range_iff.2 hh) hCO hC hhC :)

end KirbySiebenmann

end
