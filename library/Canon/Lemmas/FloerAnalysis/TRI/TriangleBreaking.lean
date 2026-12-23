/-
A bounded sequence of holomorphic triangles breaks into a triangle and discs.
-/
import Canon.Lemmas.FloerAnalysis.CPT.DiscOfStrip
import Canon.Lemmas.FloerAnalysis.TRI.RestrictedPoints
import Canon.Lemmas.FloerAnalysis.TRI.TriangleBoundedCharts
import Canon.Lemmas.FloerAnalysis.TRI.TriangleChainClass

/-!
# Breaking of holomorphic triangles

Along converging families of structures, holomorphic triangles of `w`-free classes with bounded
energy subconverge to a holomorphic triangle for the limit family, with holomorphic discs of the
three paths at the vertices; their classes are eventually that of the limit with the classes of
these discs spliced in, and without discs the convergence is uniform (Ozsváth and Szabó, proof of
Theorem 8.12).

## Main results

* `FloerAnalysis.IsEndLine.exists_disc`, `FloerAnalysis.IsEndLine.mem_moduliSpace`: the lines of
  breaking are holomorphic discs.
* `FloerAnalysis.MultiDiagram.exists_subseq_breaking_of_charts`: breaking of a sequence with three
  bounded charts.
* `FloerAnalysis.MultiAnalyticData.exists_subseq_triangle_breaking`: the compactness theorem.
-/

open Complex Filter Set Metric HeegaardFloer
open scoped Manifold ContDiff Topology Real NNReal ENNReal

noncomputable section

namespace FloerAnalysis

/-! ### Lines are discs -/

section Line

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [MetricSpace X] [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {T₀ T₁ : Set X} {e : X → W}
  {P : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {A : ℝ} {C : ℕ → ℝ}
  {σ : ℝ}

omit [FiniteDimensional ℝ E] [CompactSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- The slices of the standard strip are those of the strip form. -/
theorem endSlice_one_apply (σ : ℝ) (D : C(closedBall (0 : ℂ) 1, X)) (t : ℝ)
    (s : Icc (0 : ℝ) 1) : endSlice 1 σ D t s = stripForm D ((s : ℝ), σ * t) := by
  rw [endSlice_apply]
  simp [cornerForm, discChart, stripForm]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] in
/-- A line of breaking is the path of slices of a Whitney disc between common points. -/
theorem IsEndLine.exists_disc (hT : IsStripTarget (E := E) T₀ T₁ e) {γ : ℝ → C(Icc (0 : ℝ) 1, X)}
    (h : IsEndLine T₀ T₁ e P A C σ γ) :
    ∃ (D : C(closedBall (0 : ℂ) 1, X)) (p p' : X),
      IsWhitneyDisk T₁ T₀ p p' D ∧ endSlice 1 σ D = γ := by
  obtain ⟨w, hw, hγ⟩ := h
  have hec := hT.isClosedEmbedding.continuous
  have hinj := hT.isClosedEmbedding.injective
  have hQ : e '' T₀ ∩ e '' T₁ = e '' (T₀ ∩ T₁) := (image_inter hinj).symm
  obtain ⟨q, hq, q', hq', h1, h2⟩ := exists_ends_of_dirichletIntegral_ne_top
    (hT.isClosed_zero.isCompact.image hec) (hT.isClosed_one.isCompact.image hec)
    (hQ ▸ hT.finite_inter.image e)
    ((hw.contDiffOn hT.contMDiff).of_le (WithTop.coe_le_coe.2 le_top)) (C := C 2)
    (fun z hz => hw.deriv_le 2 z hz) (fun t => mem_image_of_mem e (hw.solution.edge_zero t trivial))
    (fun t => mem_image_of_mem e (hw.solution.edge_one t trivial))
    (hw.dirichlet_le.trans_lt ENNReal.ofReal_lt_top).ne
  rw [hQ] at hq hq'
  obtain ⟨p, hp, rfl⟩ := hq
  obtain ⟨p', hp', rfl⟩ := hq'
  have hcm := hw.solution.contMDiffOn
  rw [univ_inter] at hcm
  obtain ⟨D, hD, hDw⟩ := exists_whitneyDisk_of_strip hT.isClosedEmbedding.isInducing
    ⟨hp.2, hp.1⟩ ⟨hp'.2, hp'.1⟩ hcm.continuousOn (fun t => hw.solution.edge_zero t trivial)
    (fun t => hw.solution.edge_one t trivial) h1 h2
  refine ⟨D, p, p', hD, funext fun t => ContinuousMap.ext fun s => ?_⟩
  rw [endSlice_one_apply, hDw _ ⟨s.2, mem_univ _⟩, hγ]

omit [FiniteDimensional ℝ E] [CompactSpace X] [FiniteDimensional ℝ W] in
/-- A Whitney disc whose slices are a line of breaking is holomorphic. -/
theorem IsEndLine.mem_moduliSpace (hσ : σ = 1 ∨ σ = -1) (hP : IsAlmostComplexPath 𝓘(ℝ, E) P)
    {D : C(closedBall (0 : ℂ) 1, X)} {p p' : X} (hD : IsWhitneyDisk T₁ T₀ p p' D)
    (h : IsEndLine T₀ T₁ e P A C σ (endSlice 1 σ D)) :
    D ∈ moduliSpace 𝓘(ℝ, E) P T₁ T₀ p p' (Quot.mk _ ⟨D, hD⟩) := by
  obtain ⟨w, hw, hγ⟩ := h
  have hcm := hw.solution.contMDiffOn
  rw [univ_inter] at hcm
  have hDw : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm D z = w z := by
    rintro ⟨s, t⟩ ⟨hs, -⟩
    have hσt : σ * (σ * t) = t := by rcases hσ with rfl | rfl <;> ring
    have h' := hγ (σ * t) ⟨s, hs⟩
    rwa [endSlice_one_apply, hσt] at h'
  exact ⟨hP, hD, rfl, isHolomorphicDisk_of_strip hP.1 hDw
    (hcm.mono (prod_mono Ioo_subset_Icc_self subset_rfl))
    fun z hz => hw.solution.equation z ⟨mem_univ _, hz⟩⟩

end Line

/-! ### Breaking in a multi-diagram -/

namespace MultiDiagram

open FamilySpace (Family)

variable {N : ℕ} (D : MultiDiagram N) {i j l : Fin N}

/-- A neighbourhood of the diagonal joins close maps with boundary in the tori of three
families. -/
theorem exists_joinsCloseMaps :
    ∃ Nc : Set (SymmetricProductSpace D.Surface D.d × SymmetricProductSpace D.Surface D.d),
      IsOpen Nc ∧ (∀ p, (p, p) ∈ Nc) ∧ CloseMaps.JoinsCloseMaps
        ![torus (range ∘ D.curve i), torus (range ∘ D.curve j), torus (range ∘ D.curve l)] Nc := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨Nc, hNo, hNd, hNc⟩ := CloseMaps.exists_nhds_torus
    (c := ![D.curve i, D.curve j, D.curve l]) SymmetricProductSpace.mk.continuous
    (fun p p' => (SymmetricProductSpace.mk_eq_mk_iff p p').1)
    (fun a => by fin_cases a <;> exact D.isCurveFamily_curve _)
  refine ⟨Nc, hNo, hNd, ?_⟩
  convert hNc using 1
  funext a
  fin_cases a <;> rfl

/-- The ends of a Whitney disc lie on both tori. -/
theorem mem_of_isWhitneyDisk {a b : Fin N} {p p' : SymmetricProductSpace D.Surface D.d}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (h : IsWhitneyDisk (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)) p p' w) :
    p ∈ torus (range ∘ D.curve a) ∩ torus (range ∘ D.curve b) ∧
      p' ∈ torus (range ∘ D.curve a) ∩ torus (range ∘ D.curve b) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  constructor
  · rw [← h1 ⟨-I, by simp⟩ rfl]
    exact ⟨h3 _ (by simp) (by simp), h4 _ (by simp) (by simp)⟩
  · rw [← h2 ⟨I, by simp⟩ rfl]
    exact ⟨h3 _ (by simp) (by simp), h4 _ (by simp) (by simp)⟩

/-- **Breaking, from the charts.**  A sequence of triangles whose three charts are bounded has a
subsequence that converges away from the vertices to a triangle for the limit family, and its
class is eventually obtained from that of the limit by splicing in non-constant holomorphic discs
at the vertices; with no disc the convergence is uniform. -/
theorem exists_subseq_breaking_of_charts (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {J : ℕ → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {J' : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    {ψ : ℕ → D.TriClass x y v}
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (J n) (ψ n))
    (hsq : ∀ z ∈ ball (0 : ℂ) 1, ∀ (p : SymmetricProductSpace D.Surface D.d)
      (w : TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p), J' z p (J' z p w) = -w)
    (hab : IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) Jab)
    (hbc : IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) Jbc)
    (hac : IsAlmostComplexPath 𝓘(ℝ, Fin D.d → ℂ) Jac)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    {T' A' : ℝ}
    (h₁ : IsBoundedChart (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) e 1 (-1)
      lowerDomain T' A' J J' Jab u)
    (h₂ : IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve j)) e circleNegI (-1)
      cornerDomain T' A' J J' Jbc u)
    (h₃ : IsBoundedChart (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) e 1 1
      upperDomain T' A' J J' Jac u) :
    ∃ (φ : ℕ → ℕ) (x' : D.Generator i j) (y' : D.Generator j l) (v' : D.Generator i l)
      (c₀ : D.TriClass x' y' v') (U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      StrictMono φ ∧ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J' c₀ ∧
      ∀ R : Bool → ∀ (p : D.Generator i j) (q : D.Generator j l) (m : D.Generator i l),
          D.TriClass p q m → Prop,
        R false x' y' v' c₀ →
        (∀ b p p' q m (d : D.DiscClass p p') c,
          (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jab (torus (range ∘ D.curve i))
            (torus (range ∘ D.curve j)) p.1 p'.1 d, ∃ z, w z ≠ p'.1) →
          R b p' q m c → R true p q m (spliceFirst d c)) →
        (∀ b p q q' m (d : D.DiscClass q q') c,
          (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jbc (torus (range ∘ D.curve j))
            (torus (range ∘ D.curve l)) q.1 q'.1 d, ∃ z, w z ≠ q'.1) →
          R b p q' m c → R true p q m (spliceSecond d c)) →
        (∀ b p q m m' (d : D.DiscClass m' m) c,
          (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jac (torus (range ∘ D.curve i))
            (torus (range ∘ D.curve l)) m'.1 m.1 d, ∃ z, w z ≠ m'.1) →
          R b p q m' c → R true p q m (spliceThird c d)) →
        ∃ (b : Bool) (c : D.TriClass x y v), R b x y v c ∧ (∀ᶠ n in atTop, ψ (φ n) = c) ∧
          (b = false → Tendsto (fun n => u (φ n)) atTop (𝓝 U)) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  choose hW hψ _ _ using hu
  obtain ⟨φ, U, p₁, p₂, p₃, b₀, C₁, C₂, C₃, hφ, hb₀, hp₁, hp₂, hp₃, hU, hUsm, hUeq, hloc,
    hch₁, hch₂, hch₃⟩ := exists_subseq_holomorphic_triangle h₁ h₂ h₃ hsq hW
  refine ⟨φ, ⟨p₁, hp₁⟩, ⟨p₂, hp₂⟩, ⟨p₃, hp₃⟩, Quot.mk _ ⟨U, hU⟩, U, hφ,
    ⟨hU, rfl, hUsm.mono fun z hz => mem_puncturedTriangle_of_mem_ball hz, hUeq⟩,
    fun R hR hR₁ hR₂ hR₃ => ?_⟩
  obtain ⟨Nc, hNo, hNd, hN⟩ := D.exists_joinsCloseMaps (i := i) (j := j) (l := l)
  have hlines : ∀ {a b : Fin N} (hab' : a ≠ b) {P : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p} {C : ℕ → ℝ} {σ : ℝ}
      {γ : ℝ → C(Icc (0 : ℝ) 1, SymmetricProductSpace D.Surface D.d)},
      IsEndLine (torus (range ∘ D.curve b)) (torus (range ∘ D.curve a)) e P A' C σ γ →
      ∃ Dd p p', IsWhitneyDisk (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b)) p p' Dd ∧
        endSlice 1 σ Dd = γ := fun hab' _ _ _ _ h => h.exists_disc (he _ _ hab')
  obtain ⟨b, c, hc, hev, huni⟩ := exists_class_of_chains hN hNo hNd (fun n => hW (φ n)) hU
    (fun K hK hd => hloc K hK hd) hb₀ hch₁ hch₂ hch₃
    (fun _ h => hlines hij h) (fun _ h => hlines hjl h) (fun _ h => hlines hil h)
    (fun b p q m c => ∀ hp hq hm, R b ⟨p, hp⟩ ⟨q, hq⟩ ⟨m, hm⟩ c)
    (fun _ _ _ => hR)
    (fun b p p' q m Dd hD c hline hne hc hp hq hm =>
      hR₁ b ⟨p, hp⟩ ⟨p', (D.mem_of_isWhitneyDisk hD).2⟩ ⟨q, hq⟩ ⟨m, hm⟩ _ c
        ⟨Dd, hline.mem_moduliSpace (Or.inr rfl) hab hD, hne⟩ (hc (D.mem_of_isWhitneyDisk hD).2 hq hm))
    (fun b p q q' m Dd hD c hline hne hc hp hq hm =>
      hR₂ b ⟨p, hp⟩ ⟨q, hq⟩ ⟨q', (D.mem_of_isWhitneyDisk hD).2⟩ ⟨m, hm⟩ _ c
        ⟨Dd, hline.mem_moduliSpace (Or.inr rfl) hbc hD, hne⟩ (hc hp (D.mem_of_isWhitneyDisk hD).2 hm))
    (fun b p q m m' Dd hD c hline hne hc hp hq hm =>
      hR₃ b ⟨p, hp⟩ ⟨q, hq⟩ ⟨m, hm⟩ ⟨m', (D.mem_of_isWhitneyDisk hD).1⟩ _ c
        ⟨Dd, hline.mem_moduliSpace (Or.inl rfl) hac hD, hne⟩ (hc hp hq (D.mem_of_isWhitneyDisk hD).1))
  exact ⟨b, c, hc x.2 y.2 v.2, hev.mono fun n hn => (hψ (φ n)).symm.trans hn,
    fun hb => ContinuousMap.tendsto_iff_tendstoUniformly.2 (huni hb)⟩

end MultiDiagram

namespace MultiAnalyticData

open FamilySpace (Family)

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
  {T : ℝ} {J : ℕ → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J' : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
  {ψ : ℕ → D.TriClass x y v}
  {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
    fun p : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p)

include Δ G in
/-- **Compactness of holomorphic triangles.**  A subsequence converges away from the vertices to
a triangle for the limit family, and its class is eventually obtained from that of the limit by
splicing in non-constant holomorphic discs at the vertices; with no disc the convergence is
uniform. -/
theorem exists_subseq_triangle_breaking (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hfam : ∀ n, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T (J n))
    (hfam' : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T J')
    (hJ : Tendsto J atTop (𝓝 J'))
    (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
    (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
    (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
    (hfree : ∀ n, IsWFreeTriangle D.w (ψ n))
    (hu : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (J n) (ψ n))
    {A : ℝ≥0} (hA : ∀ n, energy G (ball 0 1) (diskExtension (u n)) ≤ A) :
    ∃ (φ : ℕ → ℕ) (x' : D.Generator i j) (y' : D.Generator j l) (v' : D.Generator i l)
      (c₀ : D.TriClass x' y' v') (U : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      StrictMono φ ∧ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J' c₀ ∧
      ∀ R : Bool → ∀ (p : D.Generator i j) (q : D.Generator j l) (m : D.Generator i l),
          D.TriClass p q m → Prop,
        R false x' y' v' c₀ →
        (∀ b p p' q m (d : D.DiscClass p p') c,
          (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jab (torus (range ∘ D.curve i))
            (torus (range ∘ D.curve j)) p.1 p'.1 d, ∃ z, w z ≠ p'.1) →
          R b p' q m c → R true p q m (spliceFirst d c)) →
        (∀ b p q q' m (d : D.DiscClass q q') c,
          (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jbc (torus (range ∘ D.curve j))
            (torus (range ∘ D.curve l)) q.1 q'.1 d, ∃ z, w z ≠ q'.1) →
          R b p q' m c → R true p q m (spliceSecond d c)) →
        (∀ b p q m m' (d : D.DiscClass m' m) c,
          (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jac (torus (range ∘ D.curve i))
            (torus (range ∘ D.curve l)) m'.1 m.1 d, ∃ z, w z ≠ m'.1) →
          R b p q m' c → R true p q m (spliceThird c d)) →
        ∃ (b : Bool) (c : D.TriClass x y v), R b x y v c ∧ (∀ᶠ n in atTop, ψ (φ n) = c) ∧
          (b = false → Tendsto (fun n => u (φ n)) atTop (𝓝 U)) := by
  obtain ⟨M, e, he⟩ := Δ.exists_isStripTarget
  obtain ⟨T', A', h₁, h₂, h₃⟩ := Δ.exists_isBoundedChart_triangles hij hjl hil hfam hfam' hJ G
    (fun _ => hab) (fun _ => hbc) (fun _ => hac) hab hbc hac hu hfree he hA
  exact D.exists_subseq_breaking_of_charts hij hjl hil hu (fun z hz =>
    (hfam'.2.1 z (mem_puncturedTriangle_of_mem_ball hz)).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩)
    hab.1 hbc.1 hac.1 he h₁ h₂ h₃

end MultiAnalyticData

end FloerAnalysis
