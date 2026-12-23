/-
Good data stay good under small changes of the frames, with the same count.
-/
import Canon.InstantonFloer.Closed.Proofs.Gluing.BrokenPieces
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CountPersistence
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GoodPathGauge
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.RigidCount

/-!
# Good paths form an open set with locally constant counts

In a family of paths of frames which are the fixed frame outside a compact interval let the data
at one parameter be good.  Let sequences of solutions of value at most zero at parameters tending
to it come frequently near its rigid solutions, and let each of these have nearby exactly one
rigid solution, with its sign, and only solutions without kernel.  Then the data at nearby
parameters are good and count the same.

* `FarTopology.InstantonClosed.eventually_rigid_of_nearLimits`: nearby solutions of value zero
  between representatives have no kernel.
* `FarTopology.InstantonClosed.eventually_signedSum_rigidSolutions_eq`: the count of two classes.
* `FarTopology.InstantonClosed.eventually_isGoodPath_rigidMap_eq`: openness and the map.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {f : Form M → ℝ} {F : ℝ → ℝ → OrientedFrame o} {G : ℝ → Form M → Form M}
  {d : OrientationData P π} {a b : IrreducibleCriticalClass P π} {s₀ : ℝ}

/-- **Nearby solutions of value zero have no kernel**, when sequences of them come near rigid ones
of the given data and solutions near each rigid one have no kernel. -/
theorem eventually_rigid_of_nearLimits
    (hlim : ∀ (s : ℕ → ℝ) (g : ℕ → M → ℍ[ℝ]) (A : ℕ → ℝ → Form M), Tendsto s atTop (𝓝 s₀) →
      (∀ n, g n ∈ gaugeGroup M) →
      (∀ n, IsPathSolution e (F (s n)) G (d.rep a) (gaugeTransform e (g n) (d.rep b)) (A n)) →
      (∀ n, pathValue P π f (d.rep a) (gaugeTransform e (g n) (d.rep b)) ≤ 0) →
      ∃ u₀ ∈ rigidSolutions (F s₀) G d a b, ∀ ε > 0, ∃ᶠ n in atTop,
        ∀ t i x, ‖A n t i x - u₀ t i x‖ ≤ ε)
    (hrigid : ∀ u₀ ∈ rigidSolutions (F s₀) G d a b, ∃ r > 0, ∀ᶠ s in 𝓝 s₀, ∀ g ∈ gaugeGroup M,
      ∀ u, IsPathSolution e (F s) G (d.rep a) (gaugeTransform e g (d.rep b)) u →
        (∀ t i x, ‖u t i x - u₀ t i x‖ ≤ r) →
          ∀ v ∈ sections e, pathLinearization e (F s) G u v = 0 → v = 0) :
    ∀ᶠ s in 𝓝 s₀, ∀ g ∈ gaugeGroup M, ∀ A,
      IsPathSolution e (F s) G (d.rep a) (gaugeTransform e g (d.rep b)) A →
      pathValue P π f (d.rep a) (gaugeTransform e g (d.rep b)) ≤ 0 →
        ∀ v ∈ sections e, pathLinearization e (F s) G A v = 0 → v = 0 := by
  by_contra h
  obtain ⟨s, hs, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 h)
  push Not at hbad
  choose g hg A hA hv v hvs hker hne using hbad
  obtain ⟨u₀, hu₀, hnear⟩ := hlim s g A hs hg hA hv
  obtain ⟨r, hr, hev⟩ := hrigid u₀ hu₀
  obtain ⟨n, hn, hn'⟩ := ((hnear r hr).and_eventually (hs.eventually hev)).exists
  exact hne n (hn' (g n) (hg n) (A n) (hA n) hn (v n) (hvs n) (hker n))

/-- **The count of two classes is locally constant**, from limits, existence, uniqueness and signs
near each rigid solution. -/
theorem eventually_signedSum_rigidSolutions_eq
    (hvalue : ∀ᶠ s in 𝓝 s₀, ∀ g ∈ gaugeGroup M, ∀ A,
      IsPathSolution e (F s) G (d.rep a) (gaugeTransform e g (d.rep b)) A →
      (∀ v ∈ sections e, pathLinearization e (F s) G A v = 0 → v = 0) →
        pathValue P π f (d.rep a) (gaugeTransform e g (d.rep b)) ≤ 0)
    (hlim : ∀ (s : ℕ → ℝ) (g : ℕ → M → ℍ[ℝ]) (A : ℕ → ℝ → Form M), Tendsto s atTop (𝓝 s₀) →
      (∀ n, g n ∈ gaugeGroup M) →
      (∀ n, IsPathSolution e (F (s n)) G (d.rep a) (gaugeTransform e (g n) (d.rep b)) (A n)) →
      (∀ n, pathValue P π f (d.rep a) (gaugeTransform e (g n) (d.rep b)) ≤ 0) →
      ∃ u₀ ∈ rigidSolutions (F s₀) G d a b, ∀ ε > 0, ∃ᶠ n in atTop,
        ∀ t i x, ‖A n t i x - u₀ t i x‖ ≤ ε)
    (hnear : ∀ u₀ ∈ rigidSolutions (F s₀) G d a b, ∀ ε > 0, ∀ᶠ s in 𝓝 s₀,
      ∃ u ∈ rigidSolutions (F s) G d a b, ∀ t i x, ‖u t i x - u₀ t i x‖ ≤ ε)
    (huniq : ∀ u₀ ∈ rigidSolutions (F s₀) G d a b, ∃ r > 0, ∀ᶠ s in 𝓝 s₀,
      ∀ u ∈ rigidSolutions (F s) G d a b, ∀ u' ∈ rigidSolutions (F s) G d a b,
        (∀ t i x, ‖u t i x - u₀ t i x‖ ≤ r) → (∀ t i x, ‖u' t i x - u₀ t i x‖ ≤ r) → u = u')
    (hone : ∀ u₀ ∈ rigidSolutions (F s₀) G d a b, ∃! σ, IsRigidSign (F s₀) G d a b u₀ σ)
    (hsign : ∀ u₀ ∈ rigidSolutions (F s₀) G d a b, ∃ r > 0, ∀ᶠ s in 𝓝 s₀,
      ∀ u ∈ rigidSolutions (F s) G d a b, (∀ t i x, ‖u t i x - u₀ t i x‖ ≤ r) →
        ∀ σ, IsRigidSign (F s) G d a b u σ ↔ IsRigidSign (F s₀) G d a b u₀ σ) :
    ∀ᶠ s in 𝓝 s₀, signedSum (rigidSolutions (F s) G d a b) (IsRigidSign (F s) G d a b) =
      signedSum (rigidSolutions (F s₀) G d a b) (IsRigidSign (F s₀) G d a b) := by
  classical
  -- limits of solutions without kernel
  have hlim' : ∀ (s : ℕ → ℝ) (u : ℕ → ℝ → Form M), Tendsto s atTop (𝓝 s₀) →
      (∀ n, u n ∈ rigidSolutions (F (s n)) G d a b) →
      ∃ u₀ ∈ rigidSolutions (F s₀) G d a b, ∀ ε > 0, ∃ᶠ n in atTop,
        ∀ t i x, ‖u n t i x - u₀ t i x‖ ≤ ε := fun s u hs hu => by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hs.eventually hvalue)
    choose g hg hsol hker using hu
    obtain ⟨u₀, hu₀, hfr⟩ := hlim (fun n => s (n + N)) (fun n => g (n + N)) (fun n => u (n + N))
      (hs.comp (tendsto_add_atTop_nat N)) (fun n => hg _) (fun n => hsol _)
      fun n => hN _ (Nat.le_add_left N n) _ (hg _) _ (hsol _) (hker _)
    exact ⟨u₀, hu₀, fun ε hε => (tendsto_add_atTop_nat N).frequently (hfr ε hε)⟩
  -- the rigid solutions of the given data are finitely many
  have : Finite (rigidSolutions (F s₀) G d a b) := by
    refine finite_coe_iff.2 (by_contra fun hinf => ?_)
    have hinj := (Set.Infinite.natEmbedding _ hinf).injective
    obtain ⟨u₀, hu₀, hfr⟩ := hlim' (fun _ => s₀)
      (fun n => (Set.Infinite.natEmbedding _ hinf n).1) tendsto_const_nhds
      fun n => (Set.Infinite.natEmbedding _ hinf n).2
    obtain ⟨r, hr, hev⟩ := huniq u₀ hu₀
    obtain ⟨n, hn⟩ := (hfr r hr).exists
    obtain ⟨m, hm, hnm⟩ := ((hfr r hr).and_eventually (eventually_gt_atTop n)).exists
    exact hnm.ne (hinj (Subtype.ext (hev.self_of_nhds _
      (Set.Infinite.natEmbedding _ hinf n).2 _ (Set.Infinite.natEmbedding _ hinf m).2 hn hm)))
  choose s hs hs₁ using hone
  choose r₁ hr₁ hu₁ using huniq
  choose r₂ hr₂ hu₂ using hsign
  have hfar : ∀ p q : rigidSolutions (F s₀) G d a b, p ≠ q →
      ∃ c > 0, ∃ t i x, c ≤ ‖p.1 t i x - q.1 t i x‖ := fun p q hpq => by
    obtain ⟨t, ht⟩ := Function.ne_iff.1 fun h => hpq (Subtype.ext h)
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ht
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hi
    exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 hx), t, i, x, le_rfl⟩
  choose c hc t i x hcle using hfar
  -- one radius
  obtain ⟨ε, ⟨hε₁, hε₂, hεc⟩, hε⟩ := (((eventually_all.2 fun p : rigidSolutions (F s₀) G d a b =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hr₁ p.1 p.2))).and
    ((eventually_all.2 fun p : rigidSolutions (F s₀) G d a b =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hr₂ p.1 p.2))).and
    (eventually_all.2 fun p : rigidSolutions (F s₀) G d a b => eventually_all.2 fun q => show
        ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ hpq : p ≠ q, ε < c p q hpq / 2 by
      by_cases hpq : p = q
      · exact .of_forall fun _ h => absurd hpq h
      · exact (eventually_nhdsWithin_of_eventually_nhds
          (eventually_lt_nhds (half_pos (hc p q hpq)))).mono fun _ h _ => h))).and
    self_mem_nhdsWithin).exists
  have hev := eventually_signedSum_eq (l := 𝓝 s₀) (ι := rigidSolutions (F s₀) G d a b)
    (Sol := fun s => rigidSolutions (F s) G d a b)
    (Near := fun p _ u => ∀ t i x, ‖u t i x - p.1 t i x‖ ≤ ε)
    (R := fun s => IsRigidSign (F s) G d a b) (s := fun p => s p.1 p.2)
    (fun p => hnear p.1 p.2 ε hε) (fun p => ?_) (fun p q hpq => ?_) (fun z u hz hu => ?_)
    fun p => ?_
  · filter_upwards [hev] with z hz
    exact hz.2.trans hev.self_of_nhds.2.symm
  · filter_upwards [hu₁ p.1 p.2] with z hz u hu u' hu' hn hn'
    exact hz u hu u' hu' (fun t i x => (hn t i x).trans (hε₁ p))
      fun t i x => (hn' t i x).trans (hε₁ p)
  · refine .of_forall fun z u _ hn hn' => ?_
    have hle := norm_sub_le (u (t p q hpq) (i p q hpq) (x p q hpq) -
        q.1 (t p q hpq) (i p q hpq) (x p q hpq))
      (u (t p q hpq) (i p q hpq) (x p q hpq) - p.1 (t p q hpq) (i p q hpq) (x p q hpq))
    rw [sub_sub_sub_cancel_left] at hle
    linarith [hcle p q hpq, hn (t p q hpq) (i p q hpq) (x p q hpq),
      hn' (t p q hpq) (i p q hpq) (x p q hpq), hεc p q hpq]
  · obtain ⟨u₀, hu₀, hfr⟩ := hlim' z u hz hu
    exact ⟨⟨u₀, hu₀⟩, hfr ε hε⟩
  · filter_upwards [hu₂ p.1 p.2] with z hz u hu hn σ
    rw [hz u hu (fun t i x => (hn t i x).trans (hε₂ p)) σ]
    exact ⟨hs₁ p.1 p.2 σ, fun h => h ▸ hs p.1 p.2⟩

variable [CompactSpace M] [T2Space M]

/-- **Good data stay good with the same count**: in a family of paths of frames, nearby data are
good and count the same, from nonnegative values nearby and the behaviour near each rigid
solution. -/
theorem eventually_isGoodPath_rigidMap_eq [Finite (IrreducibleCriticalClass P π)] {R : ℝ}
    (hF : ∀ a b, ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : (ℝ × ℝ) × M => e.transition (F p.1.1 p.1.2) p.2 a b)
    (hFe : ∀ s t, R ≤ |t| → F s t = e)
    (hinv : ∀ g ∈ gaugeGroup M, ∀ X, IsConnection X → f (gaugeTransform e g X) = f X)
    (hG : ∀ g ∈ gaugeGroup M, ∀ t B, IsConnection B →
      G t (gaugeTransform e g B) = fun a x => star (g x) * G t B a x * g x)
    (hnonneg : ∀ᶠ s in 𝓝 s₀, ∀ p ∈ criticalSet P π, ∀ q ∈ criticalSet P π, ∀ A,
      IsPathSolution e (F s) G p q A → 0 ≤ pathValue P π f p q)
    (hvalue : ∀ a b, ∀ᶠ s in 𝓝 s₀, ∀ g ∈ gaugeGroup M, ∀ A,
      IsPathSolution e (F s) G (d.rep a) (gaugeTransform e g (d.rep b)) A →
      (∀ v ∈ sections e, pathLinearization e (F s) G A v = 0 → v = 0) →
        pathValue P π f (d.rep a) (gaugeTransform e g (d.rep b)) ≤ 0)
    (hlim : ∀ a b (s : ℕ → ℝ) (g : ℕ → M → ℍ[ℝ]) (A : ℕ → ℝ → Form M),
      Tendsto s atTop (𝓝 s₀) → (∀ n, g n ∈ gaugeGroup M) →
      (∀ n, IsPathSolution e (F (s n)) G (d.rep a) (gaugeTransform e (g n) (d.rep b)) (A n)) →
      (∀ n, pathValue P π f (d.rep a) (gaugeTransform e (g n) (d.rep b)) ≤ 0) →
      ∃ u₀ ∈ rigidSolutions (F s₀) G d a b, ∀ ε > 0, ∃ᶠ n in atTop,
        ∀ t i x, ‖A n t i x - u₀ t i x‖ ≤ ε)
    (hnear : ∀ a b, ∀ u₀ ∈ rigidSolutions (F s₀) G d a b, ∀ ε > 0, ∀ᶠ s in 𝓝 s₀,
      ∃ u ∈ rigidSolutions (F s) G d a b, ∀ t i x, ‖u t i x - u₀ t i x‖ ≤ ε)
    (huniq : ∀ a b, ∀ u₀ ∈ rigidSolutions (F s₀) G d a b, ∃ r > 0, ∀ᶠ s in 𝓝 s₀,
      ∀ u ∈ rigidSolutions (F s) G d a b, ∀ u' ∈ rigidSolutions (F s) G d a b,
        (∀ t i x, ‖u t i x - u₀ t i x‖ ≤ r) → (∀ t i x, ‖u' t i x - u₀ t i x‖ ≤ r) → u = u')
    (hrigid : ∀ a b, ∀ u₀ ∈ rigidSolutions (F s₀) G d a b, ∃ r > 0, ∀ᶠ s in 𝓝 s₀,
      ∀ g ∈ gaugeGroup M, ∀ u,
        IsPathSolution e (F s) G (d.rep a) (gaugeTransform e g (d.rep b)) u →
        (∀ t i x, ‖u t i x - u₀ t i x‖ ≤ r) →
          ∀ v ∈ sections e, pathLinearization e (F s) G u v = 0 → v = 0)
    (hone : ∀ a b, ∀ u₀ ∈ rigidSolutions (F s₀) G d a b,
      ∃! σ, IsRigidSign (F s₀) G d a b u₀ σ)
    (hsign : ∀ a b, ∀ u₀ ∈ rigidSolutions (F s₀) G d a b, ∃ r > 0, ∀ᶠ s in 𝓝 s₀,
      ∀ u ∈ rigidSolutions (F s) G d a b, (∀ t i x, ‖u t i x - u₀ t i x‖ ≤ r) →
        ∀ σ, IsRigidSign (F s) G d a b u σ ↔ IsRigidSign (F s₀) G d a b u₀ σ) :
    ∀ᶠ s in 𝓝 s₀, IsGoodPath P π f (F s) G ∧ rigidMap (F s) G d = rigidMap (F s₀) G d := by
  filter_upwards [hnonneg,
    eventually_all.2 fun a => eventually_all.2 fun b =>
      eventually_rigid_of_nearLimits (hlim a b) (hrigid a b),
    eventually_all.2 fun a => eventually_all.2 fun b =>
      eventually_signedSum_rigidSolutions_eq (hvalue a b) (hlim a b) (hnear a b) (huniq a b)
        (hone a b) (hsign a b)] with s hpos hrig hsum
  refine ⟨⟨hpos, fun p hp hpi q hq hqi A hA h0 => ?_⟩,
    congrArg matrixMap (funext fun a => funext fun b => hsum a b)⟩
  obtain ⟨a, h, hh, rfl⟩ := exists_rep_gauge_eq d hp hpi
  obtain ⟨b, k, hk, rfl⟩ := exists_rep_gauge_eq d hq hqi
  have hFs : ∀ a b, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × M => e.transition (F s p.1) p.2 a b := fun a b => by
    have h' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ × ℝ).prod (𝓡 3)) ∞
        fun p : ℝ × M => ((s, p.1), p.2) :=
      ContMDiff.prodMk (f := fun p : ℝ × M => ((s, p.1) : ℝ × ℝ)) (g := Prod.snd)
        ((contDiff_const.prodMk contDiff_id).comp_contMDiff contMDiff_fst) contMDiff_snd
    have hc := (hF a b).comp h'
    simp only [Function.comp_def] at hc
    exact hc
  have hs := star_mem_gaugeGroup hh
  have hA' := isPathSolution_gaugeTransform hFs (hFe s) hs (hG _ hs) hp.1 hq.1 hA
  have hval := pathValue_gaugeTransform (P := P) (π := π) hinv hs hp.1 hq.1
  rw [gaugeTransform_star_gaugeTransform hh, ← gaugeTransform_mul e hk hs] at hA' hval
  have hker := hrig a b _ (mul_mem_gaugeGroup hk hs) _ hA' (by linarith)
  have hback : (fun t => gaugeTransform (F s t) h (gaugeTransform (F s t) (fun x => star (h x))
      (A t))) = A :=
    funext fun t => by simpa using gaugeTransform_star_gaugeTransform (e := F s t) hs (A t)
  rw [← hback]
  exact kernel_pathLinearization_gaugeTransform_eq_zero hh (hG _ hh) hA'.1 hker

end FarTopology.InstantonClosed

end
