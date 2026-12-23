/-
The ends of the arcs of a bordered pointed Heegaard diagram are interlaced.
-/
import Canon.Lemmas.BorderedFloer.PointedDiagram.Loops
import Canon.Lemmas.BorderedFloer.PuncturedSurface
import Canon.Lemmas.FloerTheory.BorderedUniqueness.AlphaSystems.Baer.Proofs.CurveCount

/-!
# The arcs are interlaced

If the ends of one arc were neighbours on the boundary, the two arcs could be closed up by disjoint
segments.  Together with the circles this would make more curves than the genus allows.

## Main results

* `BorderedFloer.FilledArcs.fst_eq`: the ends of an arc are opposite.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace BorderedFloer

variable {F X : Type*} [TopologicalSpace F] [TopologicalSpace X] {g : ℕ}
  {E : ℂ → X} {j : F → X} {c : Fin 2 → I → F} {τ : Fin 4 ≃ Fin 2 × Fin 2} {a : Fin g → Circle → F}

/-- Each point of the disc reaches the circle in each direction. -/
theorem exists_norm_add_eq {z d : ℂ} (hz : ‖z‖ < 1 / 2) (hd : d ≠ 0) :
    ∃ t : ℝ, ‖z + t • d‖ = 1 / 2 := by
  have hd0 : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hf : Continuous fun t : ℝ => ‖z + t • d‖ := by fun_prop
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (show (0 : ℝ) ≤ 1 / ‖d‖ by positivity) hf.continuousOn
    (show (1 / 2 : ℝ) ∈ Icc _ _ from ⟨by simpa using hz.le, by
      have h1 : ‖(1 / ‖d‖ : ℝ) • d‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity), one_div, inv_mul_cancel₀ hd0.ne']
      have h2 := norm_sub_norm_le ((1 / ‖d‖ : ℝ) • d) (-z)
      rw [norm_neg, sub_neg_eq_add, add_comm, h1] at h2
      linarith⟩)
  exact ⟨t, ht⟩

/-- A closed surface is connected outside curves if it is so outside a disc that they leave
along two parallel chords. -/
theorem isConnected_of_parallel {O : Set X} (hE : IsOpenEmbedding E)
    (hO : IsConnected (O \ E '' ball 0 1)) {f : ℂ →ₗ[ℝ] ℝ} {d : ℂ} (hd : d ≠ 0) (hfd : f d = 0)
    (hf : ∀ z w, ‖z‖ ≤ 1 → ‖w‖ ≤ 1 → f z = f w → E z ∈ O → E w ∈ O) : IsConnected O := by
  let e₀ : OpenPartialHomeomorph ℂ X := (Homeomorph.mulLeft₀ (2 : ℂ)
    two_ne_zero).transOpenPartialHomeomorph (hE.toOpenPartialHomeomorph E)
  let e : OpenPartialHomeomorph X ℂ := (e₀.restrOpen (ball 0 1) isOpen_ball).symm
  have he : ∀ z, e.symm z = E (2 * z) := fun z => rfl
  have ht : e.target = ball 0 1 := by
    simp [e, e₀]
  have hn : ∀ z : ℂ, ‖2 * z‖ = 2 * ‖z‖ := fun z => by simp
  have hball : e.symm '' ball 0 (1 / 2) = E '' ball 0 1 := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨2 * z, mem_ball_zero_iff.2 ?_, rfl⟩
      rw [hn]
      linarith [mem_ball_zero_iff.1 hz]
    · rintro ⟨z, hz, rfl⟩
      refine ⟨z / 2, mem_ball_zero_iff.2 ?_, by rw [he, mul_div_cancel₀ _ two_ne_zero]⟩
      rw [norm_div, Complex.norm_ofNat]
      linarith [mem_ball_zero_iff.1 hz]
  refine isConnected_of_sdiff_disc ht (hball ▸ hO) fun z hz hzO => ?_
  have hz1 := mem_ball_zero_iff.1 hz
  obtain ⟨t, ht⟩ := exists_norm_add_eq hz1 hd
  refine ⟨_, ht, fun v hv => hf (2 * z) (2 * v) ?_ ?_ ?_ hzO⟩
  · rw [hn]
    linarith
  · have := (convex_closedBall (0 : ℂ) (1 / 2)).segment_subset (mem_closedBall_zero_iff.2 hz1.le)
      (mem_closedBall_zero_iff.2 ht.le) hv
    rw [hn]
    linarith [mem_closedBall_zero_iff.1 this]
  · obtain ⟨p, q, -, -, hpq, rfl⟩ := hv
    have h1 : 2 * (p • z + q • (z + t • d)) = 2 * z + (2 * (q * t)) • d := by
      have hpq' : (p : ℂ) + q = 1 := by exact_mod_cast hpq
      simp only [Complex.real_smul]
      push_cast
      linear_combination 2 * z * hpq'
    rw [h1, map_add, map_smul, hfd, smul_zero, add_zero]

/-- The coordinate that is constant along the chord from `v` to `-i v`. -/
def chordCoord (v : ℂ) : ℂ →ₗ[ℝ] ℝ :=
  (Complex.reLm - Complex.imLm) ∘ₗ LinearMap.mulRight ℝ (starRingEnd ℂ v)

theorem chordCoord_mul {v : ℂ} (hv : ‖v‖ = 1) (z : ℂ) : chordCoord v (z * v) = z.re - z.im := by
  have h : v * starRingEnd ℂ v = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hv]
    simp
  simp [chordCoord, mul_assoc, h]

/-- The chord from `v` to `-i v`. -/
theorem mem_segment_iff {v z : ℂ} (hv : ‖v‖ = 1) :
    z ∈ segment ℝ v (-Complex.I * v) ↔ ‖z‖ ≤ 1 ∧ chordCoord v z = 1 := by
  obtain ⟨ζ, rfl⟩ : ∃ ζ, z = ζ * v := ⟨z / v, by
    rw [div_mul_cancel₀ _ (norm_ne_zero_iff.1 (hv ▸ one_ne_zero))]⟩
  rw [chordCoord_mul hv, norm_mul, hv, mul_one]
  have hsq : ‖ζ‖ ^ 2 = ζ.re ^ 2 + ζ.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  constructor
  · rintro ⟨p, q, hp, hq, hpq, h⟩
    have hζ : ζ = ⟨p, -q⟩ := by
      refine mul_right_cancel₀ (norm_ne_zero_iff.1 (hv ▸ one_ne_zero) : v ≠ 0) (h.symm.trans ?_)
      rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul]
      congr 1
      exact Complex.ext (by simp) (by simp)
    rw [hζ] at hsq ⊢
    refine ⟨?_, by simp only; linarith⟩
    rw [← sq_le_one_iff₀ (norm_nonneg _), hsq]
    simp only
    nlinarith
  · rintro ⟨h1, h2⟩
    rw [← sq_le_one_iff₀ (norm_nonneg _), hsq] at h1
    have h3 : 0 ≤ ζ.re := by nlinarith
    have h4 : 0 ≤ -ζ.im := by nlinarith
    refine ⟨ζ.re, -ζ.im, h3, h4, by linarith, ?_⟩
    rw [Complex.real_smul, Complex.real_smul, ← mul_assoc, ← add_mul]
    congr 1
    exact Complex.ext (by simp) (by simp)

/-- **The ends of an arc are not neighbours** on the boundary. -/
theorem FilledArcs.false_of_neighbours [T2Space X] (h : FilledArcs E j c τ)
    (hX : Surface.IsOfType X (g + 1) 0 0)
    (ha : (∀ i, IsEmbedding (a i)) ∧ Pairwise fun i i' => Disjoint (range (a i)) (range (a i')))
    (hac : ∀ i s, Disjoint (range (a i)) (range (c s))) (hoff : ∀ z i, E z ∉ j '' range (a i))
    (hconn : IsConnected ((⋃ i, range (a i)) ∪ ⋃ s, range (c s))ᶜ) {k : Fin 4 → Fin 4}
    (hk : Function.Bijective k) {v : ℂ} (hv : ‖v‖ = 1)
    (hkv : ∀ m, (-Complex.I) ^ (k m : ℕ) = (-Complex.I) ^ (m : ℕ) * v)
    (h01 : (τ (k 0)).1 = (τ (k 1)).1) (h23 : (τ (k 2)).1 = (τ (k 3)).1)
    (h02 : (τ (k 0)).1 ≠ (τ (k 2)).1) : False := by
  obtain ⟨γ, hγ, hγr, hγj, -⟩ := h.exists_loop (hk.1.ne (by decide : (0 : Fin 4) ≠ 1)) h01
  obtain ⟨γ', hγ', hγr', hγj', -⟩ := h.exists_loop (hk.1.ne (by decide : (2 : Fin 4) ≠ 3)) h23
  have hv0 : (-Complex.I) ^ (k 0 : ℕ) = v := by simp [hkv]
  have hv1 : (-Complex.I) ^ (k 1 : ℕ) = -Complex.I * v := by simp [hkv]
  have hv2 : (-Complex.I) ^ (k 2 : ℕ) = -v := by simp [hkv]
  have hv3 : (-Complex.I) ^ (k 3 : ℕ) = -Complex.I * -v := by simp [hkv, pow_succ]
  rw [hv0, hv1] at hγr
  rw [hv2, hv3] at hγr'
  have hneg : ∀ z, chordCoord (-v) z = -chordCoord v z := fun z => by simp [chordCoord]; ring
  have hE := h.isOpenEmbedding
  have hcs : ∀ s, s = (τ (k 0)).1 ∨ s = (τ (k 2)).1 := fun s =>
    (by decide : ∀ s i i' : Fin 2, i ≠ i' → s = i ∨ s = i') s _ _ h02
  -- the ends of the arcs are on the chords
  have hend : ∀ s z, ‖z‖ ≤ 1 → E z ∈ j '' range (c s) →
      (s = (τ (k 0)).1 ∧ chordCoord v z = 1) ∨ (s = (τ (k 2)).1 ∧ chordCoord v z = -1) :=
    fun s z hz hzs => by
    have h1 : 1 ≤ ‖z‖ := not_lt.1 fun hlt =>
      h.range_eq.subset (image_subset_range _ _ hzs) ⟨z, mem_ball_zero_iff.2 hlt, rfl⟩
    obtain ⟨m, rfl, hm⟩ := (h.mem_iff s z h1).1 hzs
    obtain ⟨m, rfl⟩ := hk.2 m
    rw [hz.antisymm h1, Complex.ofReal_one, one_mul, hkv] at hm
    rw [hm, chordCoord_mul hv]
    fin_cases m
    · exact .inl ⟨rfl, by simp⟩
    · exact .inl ⟨h01.symm, by simp⟩
    · exact .inr ⟨rfl, by simp⟩
    · exact .inr ⟨h23.symm, by simp [pow_succ]⟩
  have hin : ∀ z, ‖z‖ ≤ 1 → (E z ∈ range γ ↔ chordCoord v z = 1) := fun z hz => by
    rw [hγr, mem_union, hE.injective.mem_set_image, mem_segment_iff hv]
    refine ⟨fun hz' => ?_, fun h1 => .inl ⟨hz, h1⟩⟩
    rcases hz' with hz' | hz'
    · exact hz'.2
    · exact ((hend _ z hz hz').resolve_right fun h3 => h02 h3.1).2
  have hin' : ∀ z, ‖z‖ ≤ 1 → (E z ∈ range γ' ↔ chordCoord v z = -1) := fun z hz => by
    rw [hγr', mem_union, hE.injective.mem_set_image, mem_segment_iff ((norm_neg v).trans hv), hneg,
      neg_eq_iff_eq_neg]
    refine ⟨fun hz' => ?_, fun h1 => .inl ⟨hz, h1⟩⟩
    rcases hz' with hz' | hz'
    · exact hz'.2
    · exact ((hend _ z hz hz').resolve_left fun h3 => h02 h3.1.symm).2
  have hdisj : Disjoint (range (c (τ (k 0)).1)) (range (c (τ (k 2)).1)) := by
    generalize (τ (k 0)).1 = i, (τ (k 2)).1 = i' at h02
    have := h.disjoint
    fin_cases i <;> fin_cases i'
    exacts [absurd rfl h02, this, this.symm, absurd rfl h02]
  have hpt : ∀ x : X, (∃ y, x = j y) ∨ ∃ z, ‖z‖ ≤ 1 ∧ x = E z := fun x => by
    by_cases hx : x ∈ E '' ball 0 1
    · obtain ⟨z, hz, rfl⟩ := hx
      exact .inr ⟨z, (mem_ball_zero_iff.1 hz).le, rfl⟩
    · obtain ⟨y, rfl⟩ := h.range_eq.symm.subset hx
      exact .inl ⟨y, rfl⟩
  have hγγ' : Disjoint (range γ) (range γ') := disjoint_left.2 fun x hx hx' => by
    rcases hpt x with ⟨y, rfl⟩ | ⟨z, hz, rfl⟩
    · exact disjoint_left.1 hdisj ((hγj y).1 hx) ((hγj' y).1 hx')
    · have := ((hin z hz).1 hx).symm.trans ((hin' z hz).1 hx')
      norm_num at this
  have hγa : ∀ i, Disjoint (range γ) (j '' range (a i)) ∧ Disjoint (range γ') (j '' range (a i)) :=
    fun i => ⟨disjoint_left.2 fun _ hx ⟨y, hy, hyx⟩ => by
      subst hyx
      exact disjoint_left.1 (hac i _) hy ((hγj y).1 hx), disjoint_left.2 fun _ hx ⟨y, hy, hyx⟩ => by
      subst hyx
      exact disjoint_left.1 (hac i _) hy ((hγj' y).1 hx)⟩
  let C : Fin (g + 2) → Set X := Fin.cons (range γ) (Fin.cons (range γ') fun i => j '' range (a i))
  have hC : ∀ x, x ∈ ⋃ i, C i ↔
      x ∈ range γ ∨ x ∈ range γ' ∨ ∃ i, x ∈ j '' range (a i) := fun x => by
    rw [mem_iUnion, Fin.exists_fin_succ, Fin.exists_fin_succ]
    rfl
  have hcard := hX.card_le_of_isConnected_compl (a := C) ?_ ?_ ?_
  · omega
  · exact Fin.cases ⟨γ, hγ, rfl⟩ (Fin.cases ⟨γ', hγ', rfl⟩ fun i =>
      ⟨j ∘ a i, h.isEmbedding.comp (ha.1 i), range_comp _ _⟩)
  · refine pairwise_fin_succ_iff_of_isSymm.2 ⟨?_, pairwise_fin_succ_iff_of_isSymm.2 ⟨?_, ?_⟩⟩
    · exact Fin.cases hγγ' fun i => (hγa i).1
    · exact fun i => (hγa i).2
    · exact fun i i' hi => (disjoint_image_iff h.isEmbedding.injective).2 (ha.2 hi)
  · refine isConnected_of_parallel (f := chordCoord v) (d := (1 + Complex.I) * v) hE ?_ ?_ ?_ ?_
    · have : (⋃ i, C i)ᶜ \ E '' ball 0 1 = j '' ((⋃ i, range (a i)) ∪ ⋃ s, range (c s))ᶜ := by
        have hj : ∀ y, j y ∈ ⋃ i, C i ↔ y ∈ (⋃ i, range (a i)) ∪ ⋃ s, range (c s) := fun y => by
          rw [hC, hγj, hγj', mem_union, mem_iUnion, mem_iUnion]
          simp only [h.isEmbedding.injective.mem_set_image]
          constructor
          · rintro (hy | hy | hy)
            exacts [.inr ⟨_, hy⟩, .inr ⟨_, hy⟩, .inl hy]
          · rintro (hy | ⟨s, hy⟩)
            · exact .inr (.inr hy)
            · rcases hcs s with rfl | rfl
              exacts [.inl hy, .inr (.inl hy)]
        ext x
        constructor
        · rintro ⟨hx, hxE⟩
          obtain ⟨y, rfl⟩ := h.range_eq.symm.subset hxE
          exact ⟨y, mt (hj y).2 hx, rfl⟩
        · rintro ⟨y, hy, rfl⟩
          exact ⟨mt (hj y).1 hy, h.range_eq.subset (mem_range_self y)⟩
      rw [this]
      exact hconn.image _ h.isEmbedding.continuous.continuousOn
    · refine mul_ne_zero (fun h0 => ?_) (norm_ne_zero_iff.1 (hv ▸ one_ne_zero))
      simpa using congrArg Complex.im h0
    · rw [chordCoord_mul hv]
      simp
    · intro z w hz hw hzw hzO hwO
      refine hzO ((hC _).2 ?_)
      rcases (hC _).1 hwO with h1 | h1 | ⟨i, h1⟩
      · exact .inl ((hin z hz).2 (hzw.trans ((hin w hw).1 h1)))
      · exact .inr (.inl ((hin' z hz).2 (hzw.trans ((hin' w hw).1 h1))))
      · exact absurd h1 (hoff w i)

/-- **The ends of an arc are opposite** on the boundary. -/
theorem FilledArcs.fst_eq [T2Space X] (h : FilledArcs E j c τ) (hX : Surface.IsOfType X (g + 1) 0 0)
    (ha : (∀ i, IsEmbedding (a i)) ∧ Pairwise fun i i' => Disjoint (range (a i)) (range (a i')))
    (hac : ∀ i s, Disjoint (range (a i)) (range (c s))) (hoff : ∀ z i, E z ∉ j '' range (a i))
    (hconn : IsConnected ((⋃ i, range (a i)) ∪ ⋃ s, range (c s))ᶜ) :
    (τ 0).1 = (τ 2).1 ∧ (τ 3).1 = (τ 1).1 ∧ (τ 0).1 ≠ (τ 3).1 := by
  have h3 : ∀ p q r : Fin 4, p ≠ q → q ≠ r → p ≠ r → (τ p).1 = (τ q).1 → (τ q).1 ≠ (τ r).1 :=
    fun p q r hpq hqr hpr h1 h2 => (by decide : ∀ i i' i'' : Fin 2, i = i' ∨ i' = i'' ∨ i = i'')
      (τ p).2 (τ q).2 (τ r).2 |>.elim (fun h => hpq (τ.injective (Prod.ext h1 h)))
      fun h => h.elim (fun h => hqr (τ.injective (Prod.ext h2 h)))
        fun h => hpr (τ.injective (Prod.ext (h1.trans h2) h))
  have h2 : ∀ p q r : Fin 4, (τ p).1 ≠ (τ q).1 → (τ r).1 = (τ p).1 ∨ (τ r).1 = (τ q).1 :=
    fun p q r => (by decide : ∀ i i' i'' : Fin 2, i ≠ i' → i'' = i ∨ i'' = i') _ _ _
  have h02 : (τ 0).1 = (τ 2).1 := by
    by_contra h02
    rcases h2 0 2 1 h02 with h1 | h1
    · have h13 := h3 0 1 3 (by decide) (by decide) (by decide) h1.symm
      refine h.false_of_neighbours hX ha hac hoff hconn (k := id) Function.bijective_id norm_one
        (fun m => (mul_one _).symm) h1.symm ((h2 0 2 3 h02).resolve_left fun h => h13 ?_).symm h02
      exact h1.trans h.symm
    · have h13 := h3 1 2 3 (by decide) (by decide) (by decide) h1
      have h30 : (τ 3).1 = (τ 0).1 := (h2 0 2 3 h02).resolve_right fun h => h13 h.symm
      refine h.false_of_neighbours hX ha hac hoff hconn (k := ![1, 2, 3, 0]) (by decide)
        (v := -Complex.I) (by simp) (fun m => ?_) h1 h30
        fun h => h02 (h30.symm.trans (h.symm.trans h1))
      rw [← pow_succ]
      fin_cases m <;> simp [pow_succ]
  have h03 : (τ 0).1 ≠ (τ 3).1 := fun h => h3 2 0 3 (by decide) (by decide) (by decide) h02.symm h
  have h01 : (τ 0).1 ≠ (τ 1).1 := fun h => h3 2 0 1 (by decide) (by decide) (by decide) h02.symm h
  exact ⟨h02, (h2 0 1 3 h01).resolve_left fun h => h03 h.symm, h03⟩

end BorderedFloer
