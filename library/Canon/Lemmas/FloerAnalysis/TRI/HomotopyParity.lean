/-
The ends of the space of triangles of a path of families.
-/
import Canon.Lemmas.FloerAnalysis.TRI.ParameterEnds
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationModuli

/-!
# The ends of the triangles of a path

Let a path of families over the triangle be `K` up to `τ = 0` and `K'` from `τ = 1` on.  The pairs
of a `τ` and a triangle of a class at `τ` are then, beyond these times, the products of the
triangles of `K` and of `K'` with half lines.  When this space is a one-manifold, discs glue at
vertices at finitely many times inside the interval and every sequence of bounded times without
limit approaches one of these configurations, they and the triangles of `K` and `K'` are evenly
many (Ozsváth and Szabó, Proposition 8.13).

## Main definitions and results

* `FloerAnalysis.pathModuli`: the pairs.
* `FloerAnalysis.natCast_card_path_ends_eq_zero`: the parity.
-/

open Set Filter Topology Metric
open scoped Manifold

noncomputable section

namespace FloerAnalysis

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type v} [MetricSpace X]
  [ChartedSpace E X] {Tα Tβ Tγ : Set X} {x y v : X}

/-- The pairs of a `τ` and a triangle of the class `k` of the family `H τ`. -/
def pathModuli {X : Type v} [TopologicalSpace X] [ChartedSpace E X] {Tα Tβ Tγ : Set X}
    {x y v : X} (H : ℝ → EndomorphismFamily 𝓘(ℝ, E) X) (k : TriangleClass Tα Tβ Tγ x y v) :
    Set (ℝ × C(closedBall (0 : ℂ) 1, X)) :=
  {p | p.2 ∈ triangleModuli 𝓘(ℝ, E) (H p.1) k}

variable {H : ℝ → EndomorphismFamily 𝓘(ℝ, E) X} {K K' : EndomorphismFamily 𝓘(ℝ, E) X}
  {k : TriangleClass Tα Tβ Tγ x y v}

/-- Up to the time at which the path is `K` its triangles are those of `K`. -/
theorem mem_pathModuli_iff (h : ∀ τ ≤ 0, EqOn (H τ) K (ball 0 1)) {τ : ℝ} (hτ : τ ≤ 0)
    (u : C(closedBall (0 : ℂ) 1, X)) :
    (τ, u) ∈ pathModuli H k ↔ u ∈ triangleModuli 𝓘(ℝ, E) K k :=
  iff_of_eq (congrArg (u ∈ ·) (triangleModuli_congr (h τ hτ) k))

/-- **Parity of the ends of the triangles of a path.**  See the introduction of the file: `P i`
is the vertex, `U i` the triangle and `f i` the disc of the configuration at the time `τ₀ i`. -/
theorem natCast_card_path_ends_eq_zero [CompactSpace X] [SecondCountableTopology X]
    (hH₀ : ∀ τ ≤ 0, EqOn (H τ) K (ball 0 1)) (hH₁ : ∀ τ, 1 ≤ τ → EqOn (H τ) K' (ball 0 1))
    [Finite (triangleModuli 𝓘(ℝ, E) K k)] [Finite (triangleModuli 𝓘(ℝ, E) K' k)]
    (hA : ∀ a : pathModuli H k, ∃ Φ : OpenPartialHomeomorph (pathModuli H k) ℝ, a ∈ Φ.source)
    {ι : Type v} [Finite ι] {τ₀ : ι → ℝ} (hτ₀ : ∀ i, τ₀ i ∈ Ioo (0 : ℝ) 1) {P : ι → Fin 3}
    {U : ι → C(closedBall (0 : ℂ) 1, X)} {f : ι → Icc (0 : ℝ) 1 → ℝ → X} {z : ι → X}
    (hbot : ∀ i (a : pathModuli H k),
      a.1.2 (vertexPoint (P i - 1)) = U i (vertexPoint (P i - 1)))
    (htop : ∀ i (a : pathModuli H k), a.1.2 (vertexPoint (P i)) = z i)
    (hne₁ : ∀ i, ∃ s t, U i (vertexReading (P i) s t) ≠ U i (vertexPoint (P i - 1)))
    (hf : ∀ i, GLUB.HasLimits (f i) (U i (vertexPoint (P i))) (z i))
    (hfc : ∀ i, Continuous fun q : Icc (0 : ℝ) 1 × ℝ => f i q.1 q.2)
    (hne₂ : ∀ i, ∃ s t, f i s t ≠ z i) {Φ : ι → pathModuli H k → ℝ → ℝ}
    (hΦ : ∀ i, GLUB.IsCentre (fun (a : pathModuli H k) s t => a.1.2 (vertexReading (P i) s t))
      (fun s t => U i (vertexReading (P i) s t)) (f i) (fun _ b => b) (Φ i))
    (hex : ∀ i, ∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ a : pathModuli H k, |a.1.1 - τ₀ i| ≤ ε ∧
      GLUB.IsSplicedAt (fun s t => U i (vertexReading (P i) s t)) (f i) ε 0 T
        (fun s t => a.1.2 (vertexReading (P i) s t)) ∧ Φ i a T = 0)
    (huniq : ∀ i, ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ a a' : pathModuli H k,
      |a.1.1 - τ₀ i| ≤ ε → |a'.1.1 - τ₀ i| ≤ ε →
      GLUB.IsSplicedAt (fun s t => U i (vertexReading (P i) s t)) (f i) ε 0 T
        (fun s t => a.1.2 (vertexReading (P i) s t)) → Φ i a T = 0 →
      GLUB.IsSplicedAt (fun s t => U i (vertexReading (P i) s t)) (f i) ε 0 T
        (fun s t => a'.1.2 (vertexReading (P i) s t)) → Φ i a' T = 0 → a = a')
    (hdiff : ∀ i j, i ≠ j → ∃ ε > 0, ∀ a : pathModuli H k, |a.1.1 - τ₀ i| ≤ ε →
      |a.1.1 - τ₀ j| ≤ ε →
      ¬ (IsNearVertex (fun s t => U i (vertexReading (P i) s t)) (f i) ε
          (fun s t => a.1.2 (vertexReading (P i) s t)) ∧
        IsNearVertex (fun s t => U j (vertexReading (P j) s t)) (f j) ε
          fun s t => a.1.2 (vertexReading (P j) s t)))
    (hbreak : ∀ (w : ℕ → pathModuli H k) (s : ℝ), Tendsto (fun n => (w n).1.1) atTop (𝓝 s) →
      (∃ p, ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (w ∘ φ) atTop (𝓝 p)) ∨
      ∃ i, τ₀ i = s ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ ε > 0, ∀ᶠ n in atTop,
        IsNearVertex (fun s t => U i (vertexReading (P i) s t)) (f i) ε
          fun s t => (w (φ n)).1.2 (vertexReading (P i) s t)) :
    (Nat.card ι : ZMod 2) + (Nat.card (triangleModuli 𝓘(ℝ, E) K k) +
      Nat.card (triangleModuli 𝓘(ℝ, E) K' k)) = 0 := by
  rw [← Nat.cast_add, ← Nat.card_sum]
  -- the two families of rays, by the times beyond the interval
  let ℓ : triangleModuli 𝓘(ℝ, E) K k ⊕ triangleModuli 𝓘(ℝ, E) K' k → pathModuli H k → ℝ :=
    fun q a => q.elim (fun _ => 1 - a.1.1) fun _ => a.1.1
  let γ : triangleModuli 𝓘(ℝ, E) K k ⊕ triangleModuli 𝓘(ℝ, E) K' k → ℝ → pathModuli H k :=
    fun q g => q.elim
      (fun u => ⟨(min (1 - g) 0, u.1), (mem_pathModuli_iff hH₀ (min_le_right _ _) u.1).2 u.2⟩)
      fun u => ⟨(max g 1, u.1), (iff_of_eq (congrArg (u.1 ∈ ·)
        (triangleModuli_congr (hH₁ _ (le_max_right g 1)) k))).2 u.2⟩
  refine natCast_card_add_eq_zero_of_parametrised_gluing (ev := fun a : pathModuli H k => a.1.2)
    (τ := fun a => a.1.1) (τ₀ := τ₀) (π := fun i => vertexReading (P i)) (f₂ := f)
    (x := fun i => U i (vertexPoint (P i - 1))) (y := fun i => U i (vertexPoint (P i))) (z := z)
    (ℓ := ℓ) (γ := γ) hA (continuous_snd.comp continuous_subtype_val)
    (continuous_fst.comp continuous_subtype_val)
    (fun i => hasLimits_vertexReading (U i) (P i)) hf
    (fun i a => by
      have h := hasLimits_vertexReading a.1.2 (P i)
      rwa [hbot i a, htop i a] at h)
    hne₁ hne₂ (fun i => (U i).continuous.comp (continuous_vertexReading (P i))) hfc hΦ hex huniq
    hdiff ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (u | u)
    exacts [continuous_const.sub (continuous_fst.comp continuous_subtype_val),
      continuous_fst.comp continuous_subtype_val]
  · rintro (u | u)
    · exact (Continuous.subtype_mk (((continuous_const.sub continuous_id).min
        continuous_const).prodMk continuous_const) _).continuousOn
    · exact (Continuous.subtype_mk ((continuous_id.max continuous_const).prodMk
        continuous_const) _).continuousOn
  · rintro (u | u) g hg
    · show 1 - min (1 - g) 0 = g
      rw [min_eq_left (by linarith)]
      ring
    · exact max_eq_left hg.le
  · rintro q q' hne
    refine disjoint_left.2 fun a ⟨h₁, e₁⟩ ⟨h₂, e₂⟩ => hne ?_
    have h := congrArg (fun p : pathModuli H k => p.1.2) (e₁.trans e₂.symm)
    rcases q with u | u <;> rcases q' with u' | u'
    · exact congrArg Sum.inl (Subtype.ext h)
    · change (1 : ℝ) < 1 - a.1.1 at h₁
      change (1 : ℝ) < a.1.1 at h₂
      linarith
    · change (1 : ℝ) < a.1.1 at h₁
      change (1 : ℝ) < 1 - a.1.1 at h₂
      linarith
    · exact congrArg Sum.inr (Subtype.ext h)
  · rintro (u | u) a ha
    · change (1 : ℝ) < 1 - a.1.1 at ha
      refine ⟨.inl ⟨a.1.2, (mem_pathModuli_iff hH₀ (τ := a.1.1) (by linarith) a.1.2).1 a.2⟩, rfl,
        ha, Subtype.ext (Prod.ext ?_ rfl)⟩
      show min (1 - (1 - a.1.1)) 0 = a.1.1
      rw [min_eq_left (by linarith)]
      ring
    · change (1 : ℝ) < a.1.1 at ha
      exact ⟨.inr ⟨a.1.2, (iff_of_eq (congrArg (a.1.2 ∈ ·)
        (triangleModuli_congr (hH₁ _ ha.le) k))).1 a.2⟩, rfl, ha,
        Subtype.ext (Prod.ext (max_eq_left ha.le) rfl)⟩
  · rintro i (u | u)
    · refine ⟨τ₀ i, (hτ₀ i).1, fun a ha => ?_⟩
      show 1 - a.1.1 ≤ 1
      linarith [(abs_le.1 ha).1]
    · refine ⟨1 - τ₀ i, sub_pos.2 (hτ₀ i).2, fun a ha => ?_⟩
      show a.1.1 ≤ 1
      linarith [(abs_le.1 ha).2]
  · intro w
    by_cases hlow : ∀ C : ℝ, ∃ᶠ n in atTop, (w n).1.1 < C
    · obtain ⟨φ, hφ, hφs⟩ := extraction_forall_of_frequently fun m : ℕ => hlow (-(m : ℝ))
      have hτ : (w (φ 0)).1.1 ≤ 0 := by simpa using (hφs 0).le
      refine .inr (.inr ⟨.inl ⟨(w (φ 0)).1.2,
        (mem_pathModuli_iff hH₀ hτ _).1 (w (φ 0)).2⟩, φ, hφ, ?_⟩)
      refine tendsto_atTop_mono (fun m => ?_) tendsto_natCast_atTop_atTop
      show (m : ℝ) ≤ 1 - (w (φ m)).1.1
      linarith [hφs m]
    by_cases hhigh : ∀ C : ℝ, ∃ᶠ n in atTop, C < (w n).1.1
    · obtain ⟨φ, hφ, hφs⟩ := extraction_forall_of_frequently fun m : ℕ => hhigh ((m : ℝ) + 1)
      have hτ : 1 ≤ (w (φ 0)).1.1 := by simpa using (hφs 0).le
      refine .inr (.inr ⟨.inr ⟨(w (φ 0)).1.2, (iff_of_eq (congrArg ((w (φ 0)).1.2 ∈ ·)
        (triangleModuli_congr (hH₁ _ hτ) k))).1 (w (φ 0)).2⟩, φ, hφ, ?_⟩)
      refine tendsto_atTop_mono (fun m => ?_) tendsto_natCast_atTop_atTop
      show (m : ℝ) ≤ (w (φ m)).1.1
      linarith [hφs m]
    push Not at hlow hhigh
    obtain ⟨C₁, h₁⟩ := hlow
    obtain ⟨C₂, h₂⟩ := hhigh
    obtain ⟨s, -, φ, hφ, hs⟩ := isCompact_Icc.tendsto_subseq' (x := fun n => (w n).1.1)
      (h₁.and h₂).frequently
    rcases hbreak (w ∘ φ) s hs with ⟨p, ψ, hψ, hp⟩ | ⟨i, hi, ψ, hψ, hnear⟩
    · exact .inl ⟨p, φ ∘ ψ, hφ.comp hψ, hp⟩
    refine .inr (.inl ⟨i, φ ∘ ψ, hφ.comp hψ, fun ε hε => ?_⟩)
    filter_upwards [hnear ε hε, (hs.comp hψ.tendsto_atTop).eventually
      (Metric.closedBall_mem_nhds s hε)] with n hn hns
    refine ⟨?_, hn⟩
    rw [hi]
    exact hns

end FloerAnalysis
