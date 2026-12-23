/-
Values of solutions stay nonnegative under small changes of the frames.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.FrameLimits
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.HomotopyBubbleIndex

/-!
# Values stay nonnegative

Let no solution of the data at one parameter have negative value.  Solutions at nearby parameters
with negative value have, up to integers, one of finitely many drops, so their values stay below a
negative number.  A subsequence converges in the middle to a solution of the data at the parameter
losing a nonnegative number, and the segments outside are ones of trajectories: no value is
negative nearby.

* `FarTopology.InstantonClosed.eventually_nonneg_pathValue`: nonnegative values nearby.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {f : Form M → ℝ} {R : ℝ}

/-- **Negative values are bounded away from zero** along a sequence between critical points, after
passing to a subsequence with one point at each end. -/
theorem exists_subseq_pathValue_le [Finite (CriticalClass P π)]
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    {p q : ℕ → Form M} (hp : ∀ n, p n ∈ criticalSet P π) (hq : ∀ n, q n ∈ criticalSet P π)
    (hneg : ∀ n, pathValue P π f (p n) (q n) < 0) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a, ∃ ha : a ∈ criticalSet P π, ∃ b, ∃ hb : b ∈ criticalSet P π,
      ∃ N < (0 : ℝ), ∀ n,
        GaugeSpace.point (e := e) (p (φ n)) (hp _).1 = GaugeSpace.point a ha.1 ∧
        GaugeSpace.point (e := e) (q (φ n)) (hq _).1 = GaugeSpace.point b hb.1 ∧
        f a - f b + 8 * (perturbedChernSimons P π (p (φ n)) -
          perturbedChernSimons P π (q (φ n))) ≤ N := by
  let pt := fun n => (GaugeSpace.point (e := e) (p n) (hp n).1,
    GaugeSpace.point (e := e) (q n) (hq n).1)
  have hfin : (range pt).Finite :=
    (finite_criticalPoints.prod (finite_criticalPoints (P := P) (π := π))).subset
      (range_subset_iff.2 fun n => ⟨⟨⟨p n, hp n⟩, rfl⟩, ⟨⟨q n, hq n⟩, rfl⟩⟩)
  obtain ⟨z, hz⟩ : ∃ z, ∃ᶠ n in atTop, pt n = z := by
    by_contra h
    push Not at h
    obtain ⟨n, hn⟩ := ((eventually_all_finite hfin).2 fun z _ => h z).exists
    exact hn (pt n) (mem_range_self n) rfl
  obtain ⟨φ, hφ, hφz⟩ := extraction_of_frequently_atTop hz
  set a := p (φ 0)
  set b := q (φ 0)
  have hpa : ∀ n, GaugeSpace.point (e := e) (p (φ n)) (hp _).1 = GaugeSpace.point a (hp _).1 :=
    fun n => congrArg Prod.fst ((hφz n).trans (hφz 0).symm)
  have hqb : ∀ n, GaugeSpace.point (e := e) (q (φ n)) (hq _).1 = GaugeSpace.point b (hq _).1 :=
    fun n => congrArg Prod.snd ((hφz n).trans (hφz 0).symm)
  set v := pathValue P π f a b with hv
  set c : ℤ := ⌈-v / 8⌉ - 1
  have hfab : ∀ n, f (p (φ n)) = f a ∧ f (q (φ n)) = f b := fun n =>
    ⟨eq_of_point_eq_of_invariant hinv _ _ (hpa n), eq_of_point_eq_of_invariant hinv _ _ (hqb n)⟩
  have hle : ∀ n, pathValue P π f (p (φ n)) (q (φ n)) ≤ v + 8 * c := fun n => by
    obtain ⟨k, hk⟩ := exists_int_of_point_eq (hp (φ 0)) (hp (φ n)) (hpa n).symm
    obtain ⟨l, hl⟩ := exists_int_of_point_eq (hq (φ 0)) (hq (φ n)) (hqb n).symm
    have he : pathValue P π f (p (φ n)) (q (φ n)) = v + 8 * ((k - l : ℤ) : ℝ) := by
      simp only [hv, pathValue, (hfab n).1, (hfab n).2, hk, hl, a, b]
      push_cast
      ring
    have hlt : ((k - l : ℤ) : ℝ) < -v / 8 := by linarith [hneg (φ n)]
    rw [he]
    gcongr
    exact_mod_cast Int.le_sub_one_of_lt (Int.lt_ceil.2 hlt)
  refine ⟨φ, hφ, a, hp _, b, hq _, v + 8 * c, ?_, fun n => ⟨hpa n, hqb n, ?_⟩⟩
  · have := Int.ceil_lt_add_one (-v / 8)
    simp only [c]
    push_cast
    linarith
  · simpa only [pathValue, (hfab n).1, (hfab n).2] using hle n

variable [Finite (CriticalClass P π)]

/-- **Values stay nonnegative nearby**: the hypothesis `hnonneg` of good paths, from nonnegative
values at the parameter and limits with bubbles of solutions of negative value at converging
parameters. -/
theorem eventually_nonneg_pathValue {F : ℝ → ℝ → OrientedFrame o} {G : ℝ → Form M → Form M}
    {s₀ : ℝ} (hFe : ∀ s t, R ≤ |t| → F s t = e) (hGe : ∀ t, R < |t| → G t = P.gradient π)
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hpos : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ w, IsFlowLine P π p q w →
      perturbedChernSimons P π q < perturbedChernSimons P π p → 0 ≤ pathValue P π f p q)
    (hgood : ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ A,
      IsPathSolution e (F s₀) G p q A → 0 ≤ pathValue P π f p q)
    (hends : ∀ (r : ℕ → ℝ) (α β : ℕ → Form M) (B : ℕ → ℝ → Form M) (E : ℝ)
      (hB : ∀ n, IsPathSolution e (F (r n)) G (α n) (β n) (B n)),
      Tendsto r atTop (𝓝 s₀) → (∀ n, IsConnection (α n)) → (∀ n, IsConnection (β n)) →
      (∀ n, perturbedChernSimons P π (α n) - perturbedChernSimons P π (β n) ≤ E) →
      HasBubbleLimits P π B (fun n => (hB n).1) (fun _ => Iic (-R)) ∧
        HasBubbleLimits P π B (fun n => (hB n).1) fun _ => Ici R)
    (hmid : ∀ (r : ℕ → ℝ) (α β : ℕ → Form M) (B : ℕ → ℝ → Form M) (E : ℝ)
      (hB : ∀ n, IsPathSolution e (F (r n)) G (α n) (β n) (B n)),
      Tendsto r atTop (𝓝 s₀) → (∀ n, IsConnection (α n)) → (∀ n, IsConnection (β n)) →
      (∀ n, perturbedChernSimons P π (α n) - perturbedChernSimons P π (β n) ≤ E) →
      ∃ (χ : ℕ → ℕ) (p q : Form M) (w : ℝ → Form M) (hw : IsPathSolution e (F s₀) G p q w)
        (R' L : ℝ), StrictMono χ ∧ 0 ≤ L ∧ p ∈ criticalSet P π ∧ q ∈ criticalSet P π ∧
        IsOuterLimit P π P π (fun n => B (χ n)) (fun n => (hB (χ n)).1) w hw.1 R' L ∧
        (L < 1 → ∀ T : ℝ, ∃ V, ∀ᶠ n in atTop, ∀ t ∈ Icc (-T) T, ∀ i x,
          ‖formVelocity (fixedComponents e (F (r (χ n))) (B (χ n))) t i x‖ ≤ V)) :
    ∀ᶠ s in 𝓝 s₀, ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ A,
      IsPathSolution e (F s) G p q A → 0 ≤ pathValue P π f p q := by
  by_contra h
  obtain ⟨s, hs, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 h)
  push Not at hbad
  choose p hp q hq A hA hneg using hbad
  obtain ⟨φ, hφ, a, ha, b, hb, N, hN0, hN⟩ := exists_subseq_pathValue_le hinv hp hq hneg
  have hdrop : ∀ n, perturbedChernSimons P π (p (φ n)) - perturbedChernSimons P π (q (φ n)) ≤
      (N - f a + f b) / 8 := fun n => by linarith [(hN n).2.2]
  obtain ⟨hbefore, hafter⟩ := hends (fun n => s (φ n)) (fun n => p (φ n)) (fun n => q (φ n))
    (fun n => A (φ n)) _ (fun n => hA _) (hs.comp hφ.tendsto_atTop) (fun n => (hp _).1)
    (fun n => (hq _).1) hdrop
  obtain ⟨χ, p', q', w, hw, R', L, hχ, hL, hp', hq', hl, -⟩ :=
    hmid (fun n => s (φ n)) (fun n => p (φ n)) (fun n => q (φ n)) (fun n => A (φ n)) _
      (fun n => hA _) (hs.comp hφ.tendsto_atTop) (fun n => (hp _).1) (fun n => (hq _).1) hdrop
  have hle := index_ge_of_outerLimit hinv hinv hpos hpos (A := fun k => A (φ (χ k)))
    (fun k => isEndedSolution_of_pathSolution (hFe _) hGe (hA _))
    (hbefore.comp hχ fun _ => subset_rfl) (hafter.comp hχ fun _ => subset_rfl)
    (fun k => (hp _).1) (fun k => (hq _).1) ha hb (fun k => (hN (χ k)).1) (fun k => (hN (χ k)).2.1)
    hp' hq' (isEndedSolution_of_pathSolution (hFe s₀) hGe hw) hl fun k => (hN (χ k)).2.2
  have hgood' := hgood p' hp' q' hq' w hw
  simp only [pathValue] at hgood'
  linarith

end FarTopology.InstantonClosed

end
