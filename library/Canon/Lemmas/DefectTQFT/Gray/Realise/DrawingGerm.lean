/-
Drawings of sequences near a point are fans.
-/
import Canon.Lemmas.DefectTQFT.Gray.Realise.Fan
import Canon.Lemmas.DefectTQFT.Gray.Drawing.Strips
import Canon.Lemmas.DefectTQFT.Gray.Semilinear

/-!
# Germs of drawings

Near every point a drawing of a sequence is a fan, the earlier times above the first axis: empty
at a bulk, one letter on both sides at a surface, and at the point of a generator its source
above and its target below.

## Main definitions and results

* `DefectTQFT.IsPiecewiseAffine.exists_slope`
* `DefectTQFT.eventually_stackMark_window`
* `DefectTQFT.IsFanGerm`, `DefectTQFT.HasFanCentre`
* `DefectTQFT.StepSequence.exists_isFanGerm_drawingAt`
-/

open Set Filter Topology

noncomputable section

universe u

namespace DefectTQFT

/-- To one side of a point a piecewise affine function of a number is affine. -/
theorem IsPiecewiseAffine.exists_slope {f : ℝ → ℝ} (hf : IsPiecewiseAffine f) (τ σ : ℝ) :
    ∃ k : ℝ, ∀ᶠ v in 𝓝[>] (0 : ℝ), f (τ + σ * v) = f τ + k * v := by
  classical
  obtain ⟨A, hA⟩ := hf.exists_finset
  have hval : ∀ (a : ℝ →ᵃ[ℝ] ℝ) (v : ℝ), a (τ + σ * v) = a τ + a.linear σ * v := fun a v => by
    have h := a.map_vadd τ (v • σ)
    simp only [vadd_eq_add, map_smul] at h
    rw [show τ + σ * v = v • σ + τ by simp; ring, h, smul_eq_mul]
    ring
  have hall : ∀ᶠ v in 𝓝[>] (0 : ℝ), ∀ a ∈ A, ∀ b ∈ A, a (τ + σ * v) = b (τ + σ * v) →
      ∀ w, a (τ + σ * w) = b (τ + σ * w) := by
    refine (eventually_all_finset A).2 fun a _ => (eventually_all_finset A).2 fun b _ => ?_
    by_cases h : a.linear σ = b.linear σ
    · refine .of_forall fun v e w => ?_
      rw [hval, hval, h, add_left_inj] at e
      rw [hval, hval, h, e]
    · have hne : ∀ᶠ v in 𝓝[>] (0 : ℝ), v ≠ (b τ - a τ) / (a.linear σ - b.linear σ) := by
        rcases le_or_gt ((b τ - a τ) / (a.linear σ - b.linear σ)) 0 with h0 | h0
        · exact eventually_nhdsWithin_of_forall fun v hv => (h0.trans_lt hv).ne'
        · exact (eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds h0)).mono
            fun v hv => hv.ne
      refine hne.mono fun v hv e => absurd ?_ hv
      rw [hval, hval] at e
      rw [eq_div_iff (sub_ne_zero.2 h)]
      linarith
  obtain ⟨η, hη, hη'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hall
  have hmid : η / 2 ∈ Ioo 0 η := by
    simp only [Set.mem_Ioi] at hη
    constructor <;> linarith
  obtain ⟨a, ha, hmida⟩ := hA (τ + σ * (η / 2))
  have hon : ∀ v ∈ Ioo 0 η, f (τ + σ * v) = a (τ + σ * v) := fun v hv =>
    eq_of_selection isPreconnected_Ioo A (fun b w => b (τ + σ * w)) (fun w => f (τ + σ * w))
      (hf.continuous.comp (by fun_prop)).continuousOn
      (fun b _ => ((AffineMap.continuous_of_finiteDimensional b).comp (by fun_prop)).continuousOn)
      (fun w _ => hA _) (fun b hb c hc w hw e u _ => hη' hw b hb c hc e u) hmid hv ha hmida
  have hnear : ∀ᶠ v in 𝓝[>] (0 : ℝ), f (τ + σ * v) = a (τ + σ * v) :=
    mem_of_superset (Ioo_mem_nhdsGT hη) hon
  have h0 : f τ = a τ := by
    have h1 : Tendsto (fun v => f (τ + σ * v)) (𝓝[>] 0) (𝓝 (f τ)) :=
      ((hf.continuous.comp (by fun_prop)).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique h1 (Tendsto.congr' (hnear.mono fun v hv => hv.symm) ?_)
    exact (((AffineMap.continuous_of_finiteDimensional a).comp (by fun_prop)).tendsto' 0 _
      (by simp)).mono_left nhdsWithin_le_nhds
  exact ⟨a.linear σ, hnear.mono fun v hv => by rw [hv, hval, h0]⟩

/-- Reflection in the first axis keeps the origin. -/
theorem tendsto_reflect : Tendsto (fun u : ℝ × ℝ => (u.1, -u.2)) (𝓝 0) (𝓝 0) :=
  Continuous.tendsto' (by fun_prop) _ _ (by simp)

variable {D : DefectData.{u} 3} {A : AdjacencyReading D} {a b s₀ e₀ : D.Label 3}
  {L B R : List (D.Label 2 × ℤˣ)}

/-- Near the meeting point of a block inside a stack, the stack is the block at its slopes to the
one side, and to the left and to the right of the point the bulks beside the block. -/
theorem eventually_stackMark_window (hL : IsChainFrom A.data a L s₀)
    (hB : IsChainFrom A.data s₀ B e₀) {H : ℝ → ℕ → ℝ} (hc : ∀ i, Continuous fun v => H v i)
    {x₀ : ℝ} (habove : ∀ i < L.length, x₀ < H 0 i)
    (hbelow : ∀ i < R.length, H 0 (L.length + B.length + i) < x₀)
    (hmid : ∀ i < B.length, H 0 (L.length + i) = x₀) {k : ℕ → ℝ}
    (hk : ∀ᶠ v in 𝓝[>] (0 : ℝ), ∀ i < B.length, H v (L.length + i) = x₀ + k i * v) :
    ∀ᶠ u : ℝ × ℝ in 𝓝 0,
      (0 < u.2 → stackMark A.source A.target a (placed (L ++ (B ++ R)) (H u.2)) (x₀ + u.1) =
        stackMark A.source A.target s₀ (placed B k) (u.1 / u.2)) ∧
      (u.2 = 0 → u.1 ≠ 0 → stackMark A.source A.target a (placed (L ++ (B ++ R)) (H u.2))
        (x₀ + u.1) = .bulk (if 0 < u.1 then s₀ else e₀)) := by
  have hcont : ∀ i, Continuous fun u : ℝ × ℝ => H u.2 i - (x₀ + u.1) := fun i =>
    ((hc i).comp continuous_snd).sub (continuous_const.add continuous_fst)
  have e1 : ∀ᶠ u : ℝ × ℝ in 𝓝 0, ∀ i < L.length, x₀ + u.1 < H u.2 i :=
    (eventually_all_finite (finite_Iio L.length)).2 fun i hi =>
      (((hcont i).tendsto' 0 _ rfl).eventually (eventually_gt_nhds
        (show (0 : ℝ) < H (0 : ℝ × ℝ).2 i - (x₀ + (0 : ℝ × ℝ).1) by
          simpa using habove i hi))).mono fun u hu => sub_pos.1 hu
  have e2 : ∀ᶠ u : ℝ × ℝ in 𝓝 0, ∀ i < R.length,
      H u.2 (L.length + B.length + i) < x₀ + u.1 :=
    (eventually_all_finite (finite_Iio R.length)).2 fun i hi =>
      (((hcont _).tendsto' 0 _ rfl).eventually (eventually_lt_nhds
        (show H (0 : ℝ × ℝ).2 (L.length + B.length + i) - (x₀ + (0 : ℝ × ℝ).1) < 0 by
          simpa using hbelow i hi))).mono fun u hu => sub_neg.1 hu
  have e3 : ∀ᶠ u : ℝ × ℝ in 𝓝 0, 0 < u.2 → ∀ i < B.length,
      H u.2 (L.length + i) = x₀ + k i * u.2 :=
    (continuous_snd.tendsto' (0 : ℝ × ℝ) 0 rfl).eventually (eventually_nhdsWithin_iff.1 hk)
  filter_upwards [e1, e2, e3] with u h1 h2 h3
  have hsplit : stackMark A.source A.target a (placed (L ++ (B ++ R)) (H u.2)) (x₀ + u.1) =
      stackMark A.source A.target s₀ (placed B fun i => H u.2 (L.length + i)) (x₀ + u.1) := by
    rw [placed_append L, stackMark_append_right a _ _ fun p hp => ?_, map_fst_placed,
      length_placed]
    · erw [IsChainFrom.bulkAfter_length hL]
      rw [placed_append B, stackMark_append_left s₀ _ _ fun p hp => ?_]
      obtain ⟨i, hi, e⟩ := exists_index_of_mem_placed hp
      rw [e, ← Nat.add_assoc]
      exact h2 i hi
    · obtain ⟨i, hi, e⟩ := exists_index_of_mem_placed hp
      exact e ▸ h1 i hi
  refine ⟨fun hv => ?_, fun hv hu => ?_⟩
  · rw [hsplit, placed_congr (h' := fun i => x₀ + k i * u.2) (h3 hv),
      ← map_placed B k fun r => x₀ + r * u.2,
      show x₀ + u.1 = (fun r => x₀ + r * u.2) (u.1 / u.2) by simp [div_mul_cancel₀ _ hv.ne'],
      stackMark_map (ψ := fun r => x₀ + r * u.2)
        fun p q hpq => by simpa using mul_lt_mul_of_pos_right hpq hv]
  · have hall : ∀ p ∈ placed B (fun i => H u.2 (L.length + i)), p.2 = x₀ := fun p hp => by
      obtain ⟨i, hi, e⟩ := exists_index_of_mem_placed hp
      rw [e, hv]
      exact hmid i hi
    rw [hsplit]
    rcases hu.lt_or_gt with hneg | hpos
    · rw [if_neg hneg.not_gt, stackMark_of_below s₀ _ fun p hp => by rw [hall p hp]; linarith,
        map_fst_placed, length_placed]
      erw [IsChainFrom.bulkAfter_length hB]
    · rw [if_pos hpos, stackMark_of_above s₀ _ fun p hp => by rw [hall p hp]; linarith]

variable {G : ∀ {c d : A.data.D3}, SurfaceWord A.data c d → SurfaceWord A.data c d → Type u}

variable (A) in
/-- The picture `F` is near the origin, away from it, the fan of `U` and `Lo`. -/
def IsFanGerm (F : ℝ × ℝ → Mark D.Label) (s₀ e₀ : D.Label 3)
    (U Lo : List (D.Label 2 × ℤˣ)) : Prop :=
  ∃ k m : ℕ → ℝ, IsChainFrom A.data s₀ U e₀ ∧ IsChainFrom A.data s₀ Lo e₀ ∧
    StrictAntiOn k (Iio U.length) ∧ StrictAntiOn m (Iio Lo.length) ∧
      ∀ᶠ u in 𝓝 0, u ≠ 0 → F u = fanMark A s₀ e₀ U Lo k m u

/-- The centre of a fan: a bulk, a surface that goes on, or a generator between the two words. -/
def HasFanCentre (glyph : Glyph A G) (μ : Mark D.Label) (s₀ e₀ : D.Label 3)
    (U Lo : List (D.Label 2 × ℤˣ)) : Prop :=
  (μ = .bulk s₀ ∧ U = [] ∧ Lo = []) ∨ (∃ w, μ = .surface w ∧ U = [w] ∧ Lo = [w]) ∨
    ∃ (src tgt : SurfaceWord A.data s₀ e₀) (gen : G src tgt),
      μ = glyph gen ∧ U = src.letters ∧ Lo = tgt.letters

/-- Near a point of a stack at piecewise affine heights in time the marks form a fan. -/
theorem exists_isFanGerm_stack (glyph : Glyph A G) {l : List (D.Label 2 × ℤˣ)}
    (hl : IsChainFrom A.data a l b) {h : ℕ → ℝ → ℝ} (hpa : ∀ j, IsPiecewiseAffine (h j))
    {τ x₀ : ℝ} (hh : StrictAntiOn (fun j => h j τ) (Iio l.length)) :
    ∃ s₀ e₀ U Lo, HasFanCentre glyph
        (stackMark A.source A.target a (placed l fun j => h j τ) x₀) s₀ e₀ U Lo ∧
      IsFanGerm A (fun u => stackMark A.source A.target a (placed l fun j => h j (τ - u.2))
        (x₀ + u.1)) s₀ e₀ U Lo := by
  have hc : ∀ j, Continuous (h j) := fun j => (hpa j).continuous
  by_cases hex : ∃ j < l.length, h j τ = x₀
  · obtain ⟨j, hj, hjx⟩ := hex
    obtain ⟨hL, hdrop⟩ := IsChainFrom.take_drop hl (k := j) hj.le
    erw [List.drop_eq_getElem_cons hj] at hdrop
    set e₁ := DefectData₃.signedEnd A.target A.source l[j]
    have hB : IsChainFrom A.data (bulkAfter A.source A.target a l j) [l[j]] e₁ := ⟨hdrop.1, rfl⟩
    have hsplit : l = l.take j ++ ([l[j]] ++ l.drop (j + 1)) := by
      rw [List.singleton_append, ← List.drop_eq_getElem_cons hj, List.take_append_drop]
    have hlen : (l.take j).length = j := List.length_take_of_le hj.le
    obtain ⟨k, hk⟩ := (hpa j).exists_slope τ (-1)
    obtain ⟨m, hm⟩ := (hpa j).exists_slope τ 1
    refine ⟨bulkAfter A.source A.target a l j, e₁, [l[j]], [l[j]],
      .inr (.inl ⟨l[j], by subst hjx; exact stackMark_placed_level a hh hj, rfl, rfl⟩),
      fun _ => k, fun _ => m, hB, hB, ?_, ?_, ?_⟩
    · intro p hp q hq hpq
      simp only [Set.mem_Iio, List.length_singleton] at hp hq
      omega
    · intro p hp q hq hpq
      simp only [Set.mem_Iio, List.length_singleton] at hp hq
      omega
    have side : ∀ σ k', (∀ᶠ v in 𝓝[>] (0 : ℝ), h j (τ + σ * v) = h j τ + k' * v) →
        ∀ᶠ u : ℝ × ℝ in 𝓝 0,
          (0 < u.2 → stackMark A.source A.target a (placed l fun i => h i (τ + σ * u.2))
            (x₀ + u.1) = stackMark A.source A.target (bulkAfter A.source A.target a l j)
              (placed [l[j]] fun _ => k') (u.1 / u.2)) ∧
          (u.2 = 0 → u.1 ≠ 0 → stackMark A.source A.target a
            (placed l fun i => h i (τ + σ * u.2)) (x₀ + u.1) =
              .bulk (if 0 < u.1 then bulkAfter A.source A.target a l j else e₁)) := by
      intro σ k' hk'
      have := eventually_stackMark_window (A := A) (a := a) (L := l.take j) (B := [l[j]])
        (R := l.drop (j + 1)) hL hB
        (H := fun v i => h i (τ + σ * v)) (fun i => (hc i).comp (by fun_prop)) (x₀ := x₀)
        (fun i hi => by
          rw [hlen] at hi
          simp only [mul_zero, add_zero, ← hjx]
          exact hh (mem_Iio.2 (by omega)) (mem_Iio.2 hj) hi)
        (fun i hi => by
          rw [List.length_drop] at hi
          simp only [mul_zero, add_zero, ← hjx, hlen, List.length_singleton]
          exact hh (mem_Iio.2 hj) (mem_Iio.2 (by omega)) (by omega))
        (fun i hi => by
          obtain rfl : i = 0 := by simpa using hi
          simp [hlen, hjx])
        (k := fun _ => k') (hk'.mono fun v hv i hi => by
          obtain rfl : i = 0 := by simpa using hi
          simp [hlen, hv, hjx])
      rw [← hsplit] at this
      exact this
    have upper := side (-1) k hk
    have lower := tendsto_reflect.eventually (side 1 m hm)
    filter_upwards [upper, lower] with u hu hl' hne
    rw [show τ - u.2 = τ + -1 * u.2 by ring]
    simp only [fanMark]
    rcases lt_trichotomy u.2 0 with h2 | h2 | h2
    · rw [if_neg h2.not_gt, if_pos h2, ← hl'.1 (by simpa using h2)]
      congr 2
      ext i
      ring_nf
    · rw [if_neg h2.not_gt, if_neg h2.not_lt]
      exact hu.2 h2 fun h1 => hne (Prod.ext h1 h2)
    · rw [if_pos h2]
      exact hu.1 h2
  · push Not at hex
    obtain ⟨c, hcl, habove, hbelow⟩ := exists_between hh hex
    refine ⟨bulkAfter A.source A.target a l c, bulkAfter A.source A.target a l c, [], [],
      .inl ⟨stackMark_placed_between a hcl habove hbelow, rfl, rfl⟩, fun _ => 0, fun _ => 0,
      rfl, rfl, fun p hp => absurd hp (by simp), fun p hp => absurd hp (by simp), ?_⟩
    have hcont : ∀ i, Continuous fun u : ℝ × ℝ => h i (τ - u.2) - (x₀ + u.1) := fun i =>
      ((hc i).comp (continuous_const.sub continuous_snd)).sub (continuous_const.add continuous_fst)
    have e1 : ∀ᶠ u : ℝ × ℝ in 𝓝 0, ∀ i < c, x₀ + u.1 < h i (τ - u.2) :=
      (eventually_all_finite (finite_Iio c)).2 fun i hi =>
        (((hcont i).tendsto' 0 (h i τ - x₀) (by simp)).eventually (eventually_gt_nhds
          (sub_pos.2 (habove i hi)))).mono fun u hu => sub_pos.1 hu
    have e2 : ∀ᶠ u : ℝ × ℝ in 𝓝 0, ∀ i, c ≤ i → i < l.length → h i (τ - u.2) < x₀ + u.1 := by
      refine ((eventually_all_finite (finite_Ico c l.length)).2 fun i hi =>
        (((hcont i).tendsto' 0 (h i τ - x₀) (by simp)).eventually (eventually_lt_nhds
          (sub_neg.2 (hbelow i hi.1 hi.2)))).mono fun u hu => sub_neg.1 hu).mono
        fun u hu i h1 h2 => hu i ⟨h1, h2⟩
    filter_upwards [e1, e2] with u h1 h2 _
    rw [stackMark_placed_between a hcl h1 h2]
    simp [fanMark, placed, stackMark, bulkAfter]

namespace StepSequence

variable (glyph : Glyph A G) {f g : SurfaceWord A.data a b}

/-- Inside a window a drawing is that of its step. -/
theorem exists_step : ∀ {g : SurfaceWord A.data a b} (X : StepSequence G f g) {i : ℕ},
    i < X.gens.length → ∃ (g₁ g₂ : SurfaceWord A.data a b) (s : Step G g₁ g₂),
      ∀ τ ∈ Ioo (i : ℝ) (i + 1), ∀ x,
        X.drawingAt glyph τ x = s.drawing glyph (τ - i) x
  | _, .nil, i, hi => absurd hi (by simp [gens])
  | _, .cons p s, i, hi => by
    simp only [gens, List.length_append, List.length_singleton] at hi
    rcases (by omega : i < p.gens.length ∨ i = p.gens.length) with h | h
    · obtain ⟨g₁, g₂, s', hs'⟩ := exists_step p h
      refine ⟨g₁, g₂, s', fun τ hτ x => ?_⟩
      have : (i : ℝ) + 1 ≤ p.gens.length := by exact_mod_cast h
      rw [drawingAt, if_pos (by linarith [hτ.2])]
      exact hs' τ hτ x
    · subst h
      refine ⟨_, _, s, fun τ hτ x => ?_⟩
      rw [drawingAt, if_neg (not_le.2 hτ.1)]

end StepSequence

/-- The heights of a step next to the middle of its window. -/
theorem convergeSpot_near_middle (K m N i : ℕ) (v : ℝ) :
    convergeSpot (1 - 4 * v) K m N i = spot (N - m + 1) (convergeIndex K m i) +
      4 * (spot N i - spot (N - m + 1) (convergeIndex K m i)) * v := by
  simp only [convergeSpot, converge]
  ring

/-- Around the point of its generator a step is the fan of the two blocks. -/
theorem Step.exists_isFanGerm (glyph : Glyph A G) {g₁ g₂ : SurfaceWord A.data a b}
    (s : Step G g₁ g₂) :
    IsFanGerm A (fun u => s.drawing glyph (1 / 2 - u.2)
        (slot (s.left.letters.length + 1 + s.right.letters.length) s.left.letters.length + u.1))
      s.start s.finish s.src.letters s.tgt.letters := by
  obtain ⟨hg₁, hg₂⟩ := s.length_letters
  set K := s.left.letters.length
  set x₀ := slot (K + 1 + s.right.letters.length) K with hx₀
  let slope : ℕ → ℕ → ℝ := fun N i => 4 * (spot N ((K + i : ℕ) : ℝ) - x₀)
  have hanti : ∀ (N M : ℕ), StrictAntiOn (slope N) (Iio M) := fun N M p _ q _ hpq => by
    simp only [slope]
    linarith [spot_lt_spot N (show ((K + p : ℕ) : ℝ) < (K + q : ℕ) by
      exact_mod_cast Nat.add_lt_add_left hpq K)]
  refine ⟨slope g₁.letters.length, slope g₂.letters.length, s.src.isChain, s.tgt.isChain,
    hanti _ _, hanti _ _, ?_⟩
  have side : ∀ (w : SurfaceWord A.data a b) (B : SurfaceWord A.data s.start s.finish),
      w.letters = s.left.letters ++ (B.letters ++ s.right.letters) →
      ∀ᶠ u : ℝ × ℝ in 𝓝 0,
        (0 < u.2 → stackMark A.source A.target a
          (converging (1 - 4 * u.2) K B.letters.length w.letters) (x₀ + u.1) =
            stackMark A.source A.target s.start
              (placed B.letters (slope w.letters.length)) (u.1 / u.2)) ∧
        (u.2 = 0 → u.1 ≠ 0 → stackMark A.source A.target a
          (converging (1 - 4 * u.2) K B.letters.length w.letters) (x₀ + u.1) =
            .bulk (if 0 < u.1 then s.start else s.finish)) := by
    intro w B hw
    set N := w.letters.length
    set m := B.letters.length
    have hN : N = K + (m + s.right.letters.length) := by simp [N, m, K, hw]
    have hM : N - m + 1 = K + 1 + s.right.letters.length := by omega
    have hx : x₀ = spot (K + 1 + s.right.letters.length) K := rfl
    have h := eventually_stackMark_window (A := A) (R := s.right.letters) s.left.isChain B.isChain
      (H := fun v => convergeSpot (1 - 4 * v) K m N)
      (fun i => by simp only [convergeSpot_near_middle]; fun_prop) (x₀ := x₀)
      (fun i (hi : i < K) => by
        show x₀ < convergeSpot (1 - 4 * 0) K m N i
        rw [convergeSpot_near_middle]
        simp only [convergeIndex, if_pos hi, mul_zero, add_zero, hM, hx]
        exact spot_lt_spot _ (Nat.cast_lt.2 hi))
      (fun i hi => by
        show convergeSpot (1 - 4 * 0) K m N (K + m + i) < x₀
        rw [convergeSpot_near_middle]
        simp only [convergeIndex, if_neg (show ¬K + m + i < K by omega),
          if_neg (show ¬K + m + i < K + m by omega), mul_zero, add_zero, hM, hx]
        exact spot_lt_spot _ (Nat.cast_lt.2 (by omega)))
      (fun i (hi : i < m) => by
        show convergeSpot (1 - 4 * 0) K m N (K + i) = x₀
        rw [convergeSpot_near_middle]
        simp only [convergeIndex, if_neg (show ¬K + i < K by omega),
          if_pos (show K + i < K + m by omega), mul_zero, add_zero, hM, hx])
      (k := slope N) (.of_forall fun v i (hi : i < m) => by
        show convergeSpot (1 - 4 * v) K m N (K + i) = x₀ + slope N i * v
        simp only [convergeSpot_near_middle, convergeIndex, if_neg (show ¬K + i < K by omega),
          if_pos (show K + i < K + m by omega), hM, slope, hx])
    have e : ∀ p, converging p K m w.letters =
      placed (s.left.letters ++ (B.letters ++ s.right.letters))
        (convergeSpot p K m N) := fun p => by
      rw [← hw]
      exact converging_eq p K m w.letters
    refine h.mono fun u hu => ⟨fun hv => ?_, fun hv hne => ?_⟩ <;> erw [e]
    exacts [hu.1 hv, hu.2 hv hne]
  have h1 := side g₁ s.src (congrArg SurfaceWord.letters s.src_eq)
  have h2 := tendsto_reflect.eventually (side g₂ s.tgt (congrArg SurfaceWord.letters s.tgt_eq))
  have hv : ∀ᶠ u : ℝ × ℝ in 𝓝 0, |u.2| < 1 / 4 :=
    ((continuous_snd.abs).tendsto' (0 : ℝ × ℝ) 0 (by simp)).eventually
      (eventually_lt_nhds (by norm_num))
  filter_upwards [h1, h2, hv] with u hu hl hv hne
  have hp : max 0 (1 - |4 * (1 / 2 - u.2) - 2|) = 1 - 4 * |u.2| := by
    rw [show 4 * (1 / 2 - u.2) - 2 = -(4 * u.2) by ring, abs_neg, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 4), max_eq_right (by linarith)]
  have hnot : ¬(1 / 2 - u.2 = 1 / 2 ∧ x₀ + u.1 = x₀) := fun h =>
    hne (Prod.ext (by simpa using h.2) (by simpa using h.1))
  simp only [Step.drawing, fanMark]
  erw [if_neg hnot]
  rw [hp]
  rcases lt_trichotomy u.2 0 with h2 | h2 | h2
  · rw [if_neg (show ¬(1 : ℝ) / 2 - u.2 ≤ 1 / 2 by linarith), if_neg h2.not_gt, if_pos h2,
      abs_of_neg h2]
    exact hl.1 (by simpa using h2)
  · rw [if_pos (show (1 : ℝ) / 2 - u.2 ≤ 1 / 2 by linarith), if_neg h2.not_gt, if_neg h2.not_lt,
      h2, abs_zero]
    have := hu.2 h2 fun h1 => hne (Prod.ext h1 h2)
    rwa [h2] at this
  · rw [if_pos (show (1 : ℝ) / 2 - u.2 ≤ 1 / 2 by linarith), if_pos h2, abs_of_pos h2]
    exact hu.1 h2

/-- At the middle of its window, away from the point of its generator, a step is near every point
the fan of a stack of the surfaces beside its blocks. -/
theorem Step.exists_isFanGerm_off (glyph : Glyph A G) {g₁ g₂ : SurfaceWord A.data a b}
    (s : Step G g₁ g₂) {x₁ : ℝ}
    (hx : x₁ ≠ slot (s.left.letters.length + 1 + s.right.letters.length) s.left.letters.length) :
    ∃ s₀ e₀ U Lo, HasFanCentre glyph (s.drawing glyph (1 / 2) x₁) s₀ e₀ U Lo ∧
      IsFanGerm A (fun u => s.drawing glyph (1 / 2 - u.2) (x₁ + u.1)) s₀ e₀ U Lo := by
  obtain ⟨hg₁, hg₂⟩ := s.length_letters
  set K := s.left.letters.length
  set R := s.right.letters.length
  set m₁ := s.src.letters.length
  set m₂ := s.tgt.letters.length
  set N₁ := g₁.letters.length
  set N₂ := g₂.letters.length
  have hx₀ : slot (K + 1 + R) K = spot (K + 1 + R) K := rfl
  rw [hx₀] at hx
  -- the height of a surface beside the blocks
  let height : ℕ → ℕ → ℝ → ℝ := fun i₁ i₂ τ =>
    if τ ≤ 1 / 2 then convergeSpot (meetShare τ) K m₁ N₁ i₁
    else convergeSpot (meetShare τ) K m₂ N₂ i₂
  have hpa : ∀ i₁ i₂, convergeIndex K m₁ i₁ = convergeIndex K m₂ i₂ →
      IsPiecewiseAffine (height i₁ i₂) := fun i₁ i₂ he => by
    refine IsPiecewiseAffine.if_le ?_ ?_ continuous_id continuous_const fun τ hτ => ?_
    · simpa using isPiecewiseAffine_convergeSpot K m₁ N₁ i₁ 0
    · simpa using isPiecewiseAffine_convergeSpot K m₂ N₂ i₂ 0
    · obtain rfl : τ = 1 / 2 := hτ
      rw [meetShare_half]
      simp only [convergeSpot, converge, he, show N₁ - m₁ + 1 = N₂ - m₂ + 1 by omega]
      ring
  have hhalf : ∀ i₁ i₂, height i₁ i₂ (1 / 2) = spot (K + 1 + R) (convergeIndex K m₁ i₁) :=
    fun i₁ i₂ => by
      simp only [height, le_refl, if_true, meetShare_half, convergeSpot, converge]
      rw [show N₁ - m₁ + 1 = K + 1 + R by omega]
      ring
  have hcont : ∀ (m N i : ℕ), Continuous fun u : ℝ × ℝ =>
      convergeSpot (meetShare (1 / 2 - u.2)) K m N i := fun m N i => by
    have h := (isPiecewiseAffine_convergeSpot K m N i 0).continuous
    simp only [sub_zero] at h
    exact h.comp (continuous_const.sub continuous_snd)
  have hlim : ∀ (m N i : ℕ), N - m + 1 = K + 1 + R → Tendsto (fun u : ℝ × ℝ =>
      convergeSpot (meetShare (1 / 2 - u.2)) K m N i - (x₁ + u.1)) (𝓝 0)
      (𝓝 (spot (K + 1 + R) (convergeIndex K m i) - x₁)) := fun m N i hM => by
    refine ((hcont m N i).sub (continuous_const.add continuous_fst)).tendsto' 0 _ ?_
    show convergeSpot (meetShare (1 / 2 - (0 : ℝ))) K m N i - (x₁ + 0) = _
    simp only [sub_zero, add_zero, meetShare_half, convergeSpot, converge, hM]
    ring
  have hl₁ : g₁.letters = s.left.letters ++ (s.src.letters ++ s.right.letters) :=
    congrArg SurfaceWord.letters s.src_eq
  have hl₂ : g₂.letters = s.left.letters ++ (s.tgt.letters ++ s.right.letters) :=
    congrArg SurfaceWord.letters s.tgt_eq
  have hne : ∀ᶠ u : ℝ × ℝ in 𝓝 0, x₁ + u.1 ≠ spot (K + 1 + R) K :=
    ((continuous_const.add continuous_fst).tendsto' (0 : ℝ × ℝ) x₁ (by simp)).eventually_ne hx
  rcases hx.lt_or_gt with hlt | hgt
  · -- below the generator only the surfaces after the blocks are seen
    let h : ℕ → ℝ → ℝ := fun j => height (K + m₁ + j) (K + m₂ + j)
    have hidx : ∀ (m j : ℕ), convergeIndex K m (K + m + j) = K + 1 + j := fun m j => by
      simp only [convergeIndex, if_neg (show ¬K + m + j < K by omega),
        if_neg (show ¬K + m + j < K + m by omega)]
      omega
    have habove : ∀ (m N : ℕ), N - m + 1 = K + 1 + R → ∀ᶠ u : ℝ × ℝ in 𝓝 0,
        ∀ i < K + m, x₁ + u.1 < convergeSpot (meetShare (1 / 2 - u.2)) K m N i := fun m N hM =>
      (eventually_all_finite (finite_Iio (K + m))).2 fun i (hi : i < K + m) =>
        ((hlim m N i hM).eventually (eventually_gt_nhds (sub_pos.2 (hlt.trans_le (spot_le_spot _
          (Nat.cast_le.2 (show convergeIndex K m i ≤ K by
            simp only [convergeIndex]; split_ifs <;> omega))))))).mono fun u hu => sub_pos.1 hu
    have cut : ∀ (w : List (D.Label 2 × ℤˣ)) (B : SurfaceWord A.data s.start s.finish)
        (H : ℕ → ℝ) (x : ℝ), w = s.left.letters ++ (B.letters ++ s.right.letters) →
        (∀ i < K + B.letters.length, x < H i) →
        stackMark A.source A.target a (placed w H) x = stackMark A.source A.target s.finish
          (placed s.right.letters fun j => H (K + B.letters.length + j)) x := by
      intro w B H x hw hH
      rw [hw, ← List.append_assoc]
      erw [placed_append]
      rw [stackMark_append_right a _ _ fun p hp => ?_]
      · erw [map_fst_placed, length_placed,
          IsChainFrom.bulkAfter_length (s.left.isChain.append B.isChain), List.length_append]
        rfl
      · obtain ⟨i, hi, e⟩ := exists_index_of_mem_placed hp
        exact e ▸ hH i (lt_of_lt_of_eq hi List.length_append)
    have hdraw : ∀ᶠ u : ℝ × ℝ in 𝓝 0, s.drawing glyph (1 / 2 - u.2) (x₁ + u.1) =
        stackMark A.source A.target s.finish
          (placed s.right.letters fun j => h j (1 / 2 - u.2)) (x₁ + u.1) := by
      filter_upwards [habove m₁ N₁ (by omega), habove m₂ N₂ (by omega), hne] with u h1 h2 hu
      simp only [Step.drawing, slot_eq_spot, K, R] at hu ⊢
      erw [if_neg (show ¬(1 / 2 - u.2 = 1 / 2 ∧ x₁ + u.1 = _) from fun e => hu e.2)]
      split_ifs with ht
      · erw [converging_eq]
        erw [cut _ s.src _ _ hl₁ h1]
        exact congrArg (stackMark _ _ _ · _) (placed_congr fun j _ => (if_pos ht).symm)
      · erw [converging_eq]
        erw [cut _ s.tgt _ _ hl₂ h2]
        exact congrArg (stackMark _ _ _ · _) (placed_congr fun j _ => (if_neg ht).symm)
    obtain ⟨s₀, e₀, U, Lo, hC, k, m, hU, hLo, hk, hm, hg⟩ := exists_isFanGerm_stack glyph
      s.right.isChain (h := h) (fun j => hpa _ _ (by rw [hidx, hidx])) (τ := 1 / 2) (x₀ := x₁)
      fun p _ q _ hpq => by
        simp only [h, hhalf, hidx]
        exact spot_lt_spot _ (Nat.cast_lt.2 (by omega))
    refine ⟨s₀, e₀, U, Lo, ?_, k, m, hU, hLo, hk, hm, ?_⟩
    · have := hdraw.self_of_nhds
      simp only [Prod.snd_zero, Prod.fst_zero, sub_zero, add_zero] at this
      rw [this]
      exact hC
    · filter_upwards [hdraw, hg] with u hu hg hne
      exact hu.trans (hg hne)
  · -- above the generator only the surfaces before the blocks are seen
    let h : ℕ → ℝ → ℝ := fun j => height j j
    have hbelow : ∀ (m N : ℕ), N - m + 1 = K + 1 + R → ∀ᶠ u : ℝ × ℝ in 𝓝 0,
        ∀ i ∈ Ico K N, convergeSpot (meetShare (1 / 2 - u.2)) K m N i < x₁ + u.1 := fun m N hM =>
      (eventually_all_finite (finite_Ico K N)).2 fun i (hi : i ∈ Ico K N) =>
        ((hlim m N i hM).eventually (eventually_lt_nhds (sub_neg.2 ((spot_le_spot _
          (Nat.cast_le.2 (show K ≤ convergeIndex K m i by
            have := hi.1
            simp only [convergeIndex]; split_ifs <;> omega))).trans_lt hgt)))).mono
          fun u hu => sub_neg.1 hu
    have cut : ∀ (w : List (D.Label 2 × ℤˣ)) (B : SurfaceWord A.data s.start s.finish)
        (H : ℕ → ℝ) (x : ℝ), w = s.left.letters ++ (B.letters ++ s.right.letters) →
        (∀ i ∈ Ico K w.length, H i < x) →
        stackMark A.source A.target a (placed w H) x =
          stackMark A.source A.target a (placed s.left.letters H) x := by
      intro w B H x hw hH
      rw [hw]
      erw [placed_append]
      rw [stackMark_append_left a _ _ fun p hp => ?_]
      obtain ⟨i, hi, e⟩ := exists_index_of_mem_placed hp
      refine e ▸ hH _ ⟨Nat.le_add_right _ _, ?_⟩
      have hlen : w.length = K + (B.letters ++ s.right.letters).length := by
        rw [hw]
        exact List.length_append
      exact (Nat.add_lt_add_left hi K).trans_eq hlen.symm
    have hdraw : ∀ᶠ u : ℝ × ℝ in 𝓝 0, s.drawing glyph (1 / 2 - u.2) (x₁ + u.1) =
        stackMark A.source A.target a
          (placed s.left.letters fun j => h j (1 / 2 - u.2)) (x₁ + u.1) := by
      filter_upwards [hbelow m₁ N₁ (by omega), hbelow m₂ N₂ (by omega), hne] with u h1 h2 hu
      simp only [Step.drawing, slot_eq_spot, K, R] at hu ⊢
      erw [if_neg (show ¬(1 / 2 - u.2 = 1 / 2 ∧ x₁ + u.1 = _) from fun e => hu e.2)]
      split_ifs with ht
      · erw [converging_eq]
        erw [cut _ s.src _ _ hl₁ h1]
        exact congrArg (stackMark _ _ _ · _) (placed_congr fun j _ => (if_pos ht).symm)
      · erw [converging_eq]
        erw [cut _ s.tgt _ _ hl₂ h2]
        exact congrArg (stackMark _ _ _ · _) (placed_congr fun j _ => (if_neg ht).symm)
    have hidx : ∀ j < K, convergeIndex K m₁ j = j ∧ convergeIndex K m₂ j = j := fun j hj => by
      simp [convergeIndex, hj]
    let h' : ℕ → ℝ → ℝ := fun j => if j < K then h j else fun _ => 0
    have hh' : ∀ τ, placed s.left.letters (fun j => h' j τ) =
        placed s.left.letters fun j => h j τ := fun τ =>
      placed_congr fun j (hj : j < K) => by simp [h', hj]
    obtain ⟨s₀, e₀, U, Lo, hC, k, m, hU, hLo, hk, hm, hg⟩ := exists_isFanGerm_stack glyph
      s.left.isChain (h := h') (fun j => by
        by_cases hj : j < K
        · simp only [h', hj, if_true]
          exact hpa _ _ ((hidx j hj).1.trans (hidx j hj).2.symm)
        · simp only [h', hj, if_false]
          exact IsPiecewiseAffine.const _) (τ := 1 / 2) (x₀ := x₁)
      fun p (hp : p < K) q (hq : q < K) hpq => by
        simp only [h', hp, hq, if_true, h, hhalf, (hidx _ hp).1, (hidx _ hq).1]
        exact spot_lt_spot _ (Nat.cast_lt.2 hpq)
    refine ⟨s₀, e₀, U, Lo, ?_, k, m, hU, hLo, hk, hm, ?_⟩
    · have := hdraw.self_of_nhds
      simp only [Prod.snd_zero, Prod.fst_zero, sub_zero, add_zero] at this
      rw [this]
      exact hh' (1 / 2) ▸ hC
    · filter_upwards [hdraw, hg] with u hu hg hne
      exact hu.trans ((congrArg (stackMark _ _ _ · _) (hh' _)).symm.trans (hg hne))

namespace StepSequence

variable (glyph : Glyph A G) {f g : SurfaceWord A.data a b}

/-- Near every point a drawing is a fan. -/
theorem exists_isFanGerm_drawingAt (X : StepSequence G f g) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) X.gens.length) (x₀ : ℝ) :
    ∃ s₀ e₀ U Lo, HasFanCentre glyph (X.drawingAt glyph τ x₀) s₀ e₀ U Lo ∧
      IsFanGerm A (fun u => X.drawingAt glyph (τ - u.2) (x₀ + u.1)) s₀ e₀ U Lo := by
  by_cases hmid : ∃ i < X.gens.length, τ = i + 1 / 2
  · obtain ⟨i, hi, rfl⟩ := hmid
    obtain ⟨g₁, g₂, s, hs⟩ := X.exists_step glyph hi
    set K := s.left.letters.length
    set R := s.right.letters.length
    have hnear : ∀ᶠ u : ℝ × ℝ in 𝓝 0, ∀ x, X.drawingAt glyph (i + 1 / 2 - u.2) x =
        s.drawing glyph (1 / 2 - u.2) x := by
      have hv : ∀ᶠ u : ℝ × ℝ in 𝓝 0, |u.2| < 1 / 4 :=
        ((continuous_snd.abs).tendsto' (0 : ℝ × ℝ) 0 (by simp)).eventually
          (eventually_lt_nhds (by norm_num))
      filter_upwards [hv] with u hu x
      rw [abs_lt] at hu
      rw [hs _ ⟨by linarith, by linarith⟩ x]
      congr 1
      ring
    have hc : ∀ x, X.drawingAt glyph (i + 1 / 2) x = s.drawing glyph (1 / 2) x := fun x => by
      simpa using hnear.self_of_nhds x
    obtain ⟨k, m, hU, hLo, hk, hm, hgerm⟩ := s.exists_isFanGerm glyph
    by_cases hx : x₀ = slot (K + 1 + R) K
    · subst hx
      refine ⟨s.start, s.finish, s.src.letters, s.tgt.letters,
        .inr (.inr ⟨s.src, s.tgt, s.gen, ?_, rfl, rfl⟩), k, m, hU, hLo, hk, hm, ?_⟩
      · rw [hc]
        simp [Step.drawing, K, R]
      · filter_upwards [hnear, hgerm] with u hu hg hne
        rw [hu]
        exact hg hne
    · obtain ⟨s₀, e₀, U, Lo, hC, k', m', hU', hLo', hk', hm', hg⟩ := s.exists_isFanGerm_off glyph hx
      refine ⟨s₀, e₀, U, Lo, by rw [hc]; exact hC, k', m', hU', hLo', hk', hm', ?_⟩
      filter_upwards [hnear, hg] with u hu hg hne
      rw [hu]
      exact hg hne
  · obtain ⟨l, h, -, -, hchain, hpa, -, -, hstr, -⟩ := X.exists_stacks glyph
    set i := ⌊τ + 1 / 2⌋₊
    have h1 : (i : ℝ) ≤ τ + 1 / 2 := Nat.floor_le (by linarith [hτ.1])
    have h2 : τ + 1 / 2 < i + 1 := Nat.lt_floor_add_one _
    have hi : i ≤ X.gens.length := by
      have : (i : ℝ) < X.gens.length + 1 := by linarith [hτ.2]
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    have hin : τ ∈ Ioo ((i : ℝ) - 1 / 2) (i + 1 / 2) := by
      refine ⟨lt_of_le_of_ne (by linarith) fun he => hmid ?_, by linarith⟩
      obtain ⟨i', hi'⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · rw [h0] at he; push_cast at he; linarith [hτ.1]
        · omega⟩
      exact ⟨i', by omega, by rw [← he, hi']; push_cast; ring⟩
    obtain ⟨hanti, hdraw⟩ := hstr i hi τ hin
    obtain ⟨s₀, e₀, U, Lo, hC, k, m, hU, hLo, hk, hm, hg⟩ :=
      exists_isFanGerm_stack glyph (hchain i hi) (hpa i hi) (τ := τ) (x₀ := x₀)
        fun p _ q _ hpq => hanti p q hpq
    refine ⟨s₀, e₀, U, Lo, by rw [hdraw]; exact hC, k, m, hU, hLo, hk, hm, ?_⟩
    have hτ' : Continuous fun u : ℝ × ℝ => τ - u.2 := by fun_prop
    filter_upwards [hg, (hτ'.tendsto' 0 τ (by simp)).eventually (isOpen_Ioo.eventually_mem hin)]
      with u hu hin' hne
    rw [(hstr i hi _ hin').2]
    exact hu hne

end StepSequence

end DefectTQFT

end
