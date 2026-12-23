/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.GLUB.Reduction
import Canon.Lemmas.FloerApplications.Based.TRI.TriangleBreaking
import Canon.Lemmas.FloerAnalysis.TRI.TriangleSingleBreak

/-!
# One disc at one vertex, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.TRI.TriangleSingleBreak`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open Complex Filter Set Topology HeegaardFloer
open FloerAnalysis.CornerBreaking
open scoped Manifold ContDiff Real

noncomputable section

namespace FarFloer.Based

open FloerAnalysis

namespace MultiDiagram

open FamilySpace (Family)

variable {N : ℕ} (D : MultiDiagram N) {i j l : Fin N}

/-- **One disc at one vertex, from the charts.**  When a bound on classes lets at most one disc
into the class `k`, a sequence of triangles of this class with three bounded charts has a
subsequence that converges uniformly to a triangle of `k` or breaks once: `k` is a splice of the
class of a holomorphic disc at a vertex with that of a triangle of the limit family, and in the
coordinates of this vertex the triangles are near the two. -/
theorem exists_subseq_tendsto_or_breaking_once (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    {J : ℕ → Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {J' : Family (Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {k : D.TriClass x y v}
    {u : ℕ → C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (J n) k)
    (hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, ∀ (p : SymmetricProductSpace D.Surface D.d)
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
      upperDomain T' A' J J' Jac u)
    (B : ℕ → ∀ (p : D.Generator i j) (q : D.Generator j l) (m : D.Generator i l),
      D.TriClass p q m → Prop)
    (hB₀ : ∀ p q m c, (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J' c).Nonempty → B 0 p q m c)
    (hB₁ : ∀ b p p' q m (d : D.DiscClass p p') c,
      (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jab (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) p.1 p'.1 d, ∃ z, w z ≠ p'.1) →
      B b p' q m c → B (b + 1) p q m (spliceFirst d c))
    (hB₂ : ∀ b p q q' m (d : D.DiscClass q q') c,
      (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jbc (torus (range ∘ D.curve j))
        (torus (range ∘ D.curve l)) q.1 q'.1 d, ∃ z, w z ≠ q'.1) →
      B b p q' m c → B (b + 1) p q m (spliceSecond d c))
    (hB₃ : ∀ b p q m m' (d : D.DiscClass m' m) c,
      (∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jac (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve l)) m'.1 m.1 d, ∃ z, w z ≠ m'.1) →
      B b p q m' c → B (b + 1) p q m (spliceThird c d))
    (hB : ∀ b, B b x y v k → b ≤ 1) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
      (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J' k, Tendsto (fun n => u (φ n)) atTop (𝓝 U)) ∨
      (∃ (p : D.Generator i j) (d : D.DiscClass x p) (c : D.TriClass p y v),
        ∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jab (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve j)) x.1 p.1 d,
        ∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J' c, (∃ z, w z ≠ p.1) ∧
          spliceFirst d c = k ∧ ∀ (c' : ℝ), ∀ ε > 0, ∀ᶠ n in atTop,
            IsNearVertex (fun s t => U (vertexReading 2 s t))
              (fun s t => Duality.halfTurn w (GLUB.stripPointIn s (t + c'))) ε
              fun s t => u (φ n) (vertexReading 2 s t)) ∨
      (∃ (p : D.Generator j l) (d : D.DiscClass y p) (c : D.TriClass x p v),
        ∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jbc (torus (range ∘ D.curve j))
          (torus (range ∘ D.curve l)) y.1 p.1 d,
        ∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J' c, (∃ z, w z ≠ p.1) ∧
          spliceSecond d c = k ∧ ∀ (c' : ℝ), ∀ ε > 0, ∀ᶠ n in atTop,
            IsNearVertex (fun s t => U (vertexReading 1 s t))
              (fun s t => Duality.halfTurn w (GLUB.stripPointIn s (t + c'))) ε
              fun s t => u (φ n) (vertexReading 1 s t)) ∨
      ∃ (p : D.Generator i l) (d : D.DiscClass p v) (c : D.TriClass x y p),
        ∃ w ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) Jac (torus (range ∘ D.curve i))
          (torus (range ∘ D.curve l)) p.1 v.1 d,
        ∃ U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J' c, (∃ z, w z ≠ p.1) ∧
          spliceThird c d = k ∧ ∀ (c' : ℝ), ∀ ε > 0, ∀ᶠ n in atTop,
            IsNearVertex (fun s t => U (vertexReading 0 s t))
              (fun s t => w (GLUB.stripPointIn s (t + c'))) ε
              fun s t => u (φ n) (vertexReading 0 s t)) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  choose hW hψ _ _ using hu
  obtain ⟨φ, U, p₁, p₂, p₃, b₀, C₁, C₂, C₃, hφ, hb₀, hp₁, hp₂, hp₃, hU, hUsm, hUeq, hloc,
    hch₁, hch₂, hch₃⟩ := exists_subseq_holomorphic_triangle h₁ h₂ h₃ hsq hW
  have hmem : ∀ {p q m} (h : IsWhitneyTriangle (torus (range ∘ D.curve i)) (torus (range ∘ D.curve
    j))
      (torus (range ∘ D.curve l)) p q m U),
      U ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) J' (Quot.mk _ ⟨U, h⟩) := fun h =>
    ⟨h, rfl, hUsm.mono fun z hz => mem_puncturedTriangle_of_mem_ball hz, hUeq⟩
  obtain ⟨Nc, hNo, hNd, hN⟩ := D.exists_joinsCloseMaps (i := i) (j := j) (l := l)
  rcases exists_disc_of_chains hN hNo hNd (fun n => hW (φ n)) (fun n => hψ (φ n)) hU hloc hb₀
      hch₁ hch₂ hch₃
      (fun _ h => h.exists_disc (he _ _ hij)) (fun _ h => h.exists_disc (he _ _ hjl))
      (fun _ h => h.exists_disc (he _ _ hil))
      (fun b p q m c => ∀ hp hq hm, B b ⟨p, hp⟩ ⟨q, hq⟩ ⟨m, hm⟩ c)
      (fun hp hq hm => hB₀ ⟨p₁, hp⟩ ⟨p₂, hq⟩ ⟨p₃, hm⟩ _ ⟨U, hmem hU⟩)
      (fun b p p' q m w hw c hline hne hc hp hq hm =>
        hB₁ b ⟨p, hp⟩ ⟨p', (D.mem_of_isWhitneyDisk hw).2⟩ ⟨q, hq⟩ ⟨m, hm⟩ _ c
          ⟨w, hline.mem_moduliSpace (Or.inr rfl) hab hw, hne⟩
          (hc (D.mem_of_isWhitneyDisk hw).2 hq hm))
      (fun b p q q' m w hw c hline hne hc hp hq hm =>
        hB₂ b ⟨p, hp⟩ ⟨q, hq⟩ ⟨q', (D.mem_of_isWhitneyDisk hw).2⟩ ⟨m, hm⟩ _ c
          ⟨w, hline.mem_moduliSpace (Or.inr rfl) hbc hw, hne⟩
          (hc hp (D.mem_of_isWhitneyDisk hw).2 hm))
      (fun b p q m m' w hw c hline hne hc hp hq hm =>
        hB₃ b ⟨p, hp⟩ ⟨q, hq⟩ ⟨m, hm⟩ ⟨m', (D.mem_of_isWhitneyDisk hw).1⟩ _ c
          ⟨w, hline.mem_moduliSpace (Or.inl rfl) hac hw, hne⟩
          (hc hp hq (D.mem_of_isWhitneyDisk hw).1))
      (fun b hb => hB b (hb x.2 y.2 v.2)) with
    ⟨huni, h, hk⟩ | ⟨w, p, hw, h, hl, hne, hk, hnear⟩ | ⟨w, p, hw, h, hl, hne, hk, hnear⟩ |
      ⟨w, p, hw, h, hl, hne, hk, hnear⟩
  · exact ⟨φ, hφ, Or.inl ⟨U, ⟨h, hk, (hmem h).2.2⟩,
      ContinuousMap.tendsto_iff_tendstoUniformly.2 huni⟩⟩
  · exact ⟨φ, hφ, Or.inr (Or.inl ⟨⟨p, (D.mem_of_isWhitneyDisk hw).2⟩, _, _, w,
      hl.mem_moduliSpace (Or.inr rfl) hab hw, U, hmem h, hne, hk, hnear⟩)⟩
  · exact ⟨φ, hφ, Or.inr (Or.inr (Or.inl ⟨⟨p, (D.mem_of_isWhitneyDisk hw).2⟩, _, _, w,
      hl.mem_moduliSpace (Or.inr rfl) hbc hw, U, hmem h, hne, hk, hnear⟩))⟩
  · exact ⟨φ, hφ, Or.inr (Or.inr (Or.inr ⟨⟨p, (D.mem_of_isWhitneyDisk hw).1⟩, _, _, w,
      hl.mem_moduliSpace (Or.inl rfl) hac hw, U, hmem h, hne, hk, hnear⟩))⟩

end MultiDiagram

end FarFloer.Based
