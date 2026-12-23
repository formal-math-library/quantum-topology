/-
The hat complexes of the two ends of a regular joining family are equivalent.
-/
import Canon.Lemmas.FloerAnalysis.ALG.HatPartners
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Ends
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Regularity
import Canon.Lemmas.FloerAnalysis.CONT.ContinuationPoints
import Canon.Lemmas.FloerAnalysis.CONT.FixedData
import Canon.Lemmas.FloerAnalysis.CPT.DiagramTarget
import Canon.Lemmas.FloerAnalysis.EN.FiniteEnergy

/-!
# Equivalence of the ends of a joining family

Let a family of nearly symmetric paths join `J₀` to `J₁`, let the discs of the two paths in
classes that avoid the basepoints have index at least one unless constant and the solutions of
the family index at least zero.  With finitely many solutions in index zero and charts,
compactness and gluing in index one, the points of the continuation map have all the properties
that make the two hat complexes equivalent: their domains are not negative, a solution of zero
domain is constant as its energy is finite, and the broken pairs bound compact one-manifolds.

## Main results

* `FloerAnalysis.areEquivalent_of_isPathJoining`: the equivalence.
-/

open Filter Set Topology Metric
open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis

open GLUB (stripCurve IsSplicedAt)
open Continuation (IsPathJoining discs)

variable {D : PointedDiagram}

/-- The classes of Whitney discs between two generators. -/
private abbrev Cls (x y : D.Generator) : Type :=
  WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    (x : SymmetricProductSpace D.Surface D.d) (y : SymmetricProductSpace D.Surface D.d)

/-- The classes of a given index that avoid the basepoints. -/
private abbrev Avoids {x y : D.Generator} (μ : ℤ) (φ : Cls x y) : Prop :=
  IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
    IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ

/-- The discs of a class up to translation. -/
private abbrev Orbits
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    {x y : D.Generator} (φ : Cls x y) :=
  unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) (x : SymmetricProductSpace D.Surface D.d)
    (y : SymmetricProductSpace D.Surface D.d) φ

/-- The solutions of a class. -/
private abbrev Members
    (K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    {x y : D.Generator} (φ : Cls x y) :=
  discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    (x : SymmetricProductSpace D.Surface D.d) (y : SymmetricProductSpace D.Surface D.d) φ

/-- The two ends of a Whitney disc lie in both tori. -/
theorem ends_mem_tori {p q : SymmetricProductSpace D.Surface D.d}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q u) :
    p ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper) ∧
      q ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper) := by
  obtain ⟨hp, hq, hα, hβ⟩ := hu
  constructor
  · let a : closedBall (0 : ℂ) 1 := ⟨-Complex.I, by simp⟩
    exact hp a rfl ▸ ⟨hα a (by simp [a]) (by simp [a]), hβ a (by simp [a]) (by simp [a])⟩
  · let a : closedBall (0 : ℂ) 1 := ⟨Complex.I, by simp⟩
    exact hq a rfl ▸ ⟨hα a (by simp [a]) (by simp [a]), hβ a (by simp [a]) (by simp [a])⟩

/-- Pairs of points over finitely many classes are finite. -/
private theorem finite_pairs {ι : Type*} [Finite ι] {A B : ι → Type*} {P : ∀ i, A i → Prop}
    {Q : ∀ i, B i → Prop} {X Y : Type*} {M : ∀ i, A i → Set X} {N : ∀ i, B i → Set Y}
    (R : ∀ i, A i → B i → Prop)
    (hA : ∀ i, {a | P i a ∧ (M i a).Nonempty}.Finite) (hM : ∀ i a, P i a → (M i a).Finite)
    (hB : ∀ i, {b | Q i b ∧ (N i b).Nonempty}.Finite) (hN : ∀ i b, Q i b → (N i b).Finite) :
    Finite (Σ (i : ι) (a : {a // P i a}) (b : {b // Q i b ∧ R i a.1 b}), M i a.1 × N i b.1) := by
  have hA' : ∀ i, Finite {a | P i a ∧ (M i a).Nonempty} := fun i => (hA i).to_subtype
  have hB' : ∀ i, Finite {b | Q i b ∧ (N i b).Nonempty} := fun i => (hB i).to_subtype
  have hM' : ∀ i (a : {a | P i a ∧ (M i a).Nonempty}), Finite (M i a.1) :=
    fun i a => (hM i a.1 a.2.1).to_subtype
  have hN' : ∀ i (b : {b | Q i b ∧ (N i b).Nonempty}), Finite (N i b.1) :=
    fun i b => (hN i b.1 b.2.1).to_subtype
  refine Finite.of_injective (β := Σ (i : ι), (Σ a : {a | P i a ∧ (M i a).Nonempty}, M i a.1) ×
      Σ b : {b | Q i b ∧ (N i b).Nonempty}, N i b.1)
    (fun t => ⟨t.1, ⟨⟨t.2.1.1, t.2.1.2, _, t.2.2.2.1.2⟩, t.2.2.2.1⟩,
      ⟨⟨t.2.2.1.1, t.2.2.1.2.1, _, t.2.2.2.2.2⟩, t.2.2.2.2⟩⟩) ?_
  rintro ⟨i, ⟨a, ha⟩, ⟨b, hb⟩, u, v⟩ ⟨i', ⟨a', ha'⟩, ⟨b', hb'⟩, u', v'⟩ h
  cases h
  rfl

variable {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- **The ends of a joining family give equivalent hat complexes**, when the index one counts of
both paths are finite and square to zero, the index bounds hold, index zero has finitely many
solutions, and the solutions of index one have charts on the line, subconverge to chains and can
be glued at every pair. -/
theorem areEquivalent_of_isPathJoining (A : AnalyticData D) (hD : D.IsAdmissible)
    (h : IsPathJoining K J₀ J₁ 1) (hK : ∀ t, A.IsPath (K t)) (z : Finset D.Surface)
    (hsq₀ : D.hatDifferential J₀ ∘ₗ D.hatDifferential J₀ = 0)
    (hsq₁ : D.hatDifferential J₁ ∘ₗ D.hatDifferential J₁ = 0)
    (hcls₀ : ∀ x y : D.Generator, {φ : Cls x y | Avoids 1 φ ∧ (Orbits J₀ φ).Nonempty}.Finite)
    (horb₀ : ∀ (x y : D.Generator) (φ : Cls x y), Avoids 1 φ → (Orbits J₀ φ).Finite)
    (hcls₁ : ∀ x y : D.Generator, {φ : Cls x y | Avoids 1 φ ∧ (Orbits J₁ φ).Nonempty}.Finite)
    (horb₁ : ∀ (x y : D.Generator) (φ : Cls x y), Avoids 1 φ → (Orbits J₁ φ).Finite)
    (hge₀ : ∀ (x y : D.Generator) (φ : Cls x y),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ, (∃ c c', u c ≠ u c') →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → 1 ≤ μ)
    (hge₁ : ∀ (x y : D.Generator) (φ : Cls x y),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ, (∃ c c', u c ≠ u c') →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → 1 ≤ μ)
    (hgeK : ∀ (x y : D.Generator) (φ : Cls x y),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ → ∀ u ∈ Members K φ,
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → 0 ≤ μ)
    (hmemcls : ∀ x y : D.Generator, {φ : Cls x y | Avoids 0 φ ∧ (Members K φ).Nonempty}.Finite)
    (hmem : ∀ (x y : D.Generator) (φ : Cls x y), Avoids 0 φ → (Members K φ).Finite)
    {W : Type*} [MetricSpace W] {e : SymmetricProductSpace D.Surface D.d → W} (he : IsEmbedding e)
    (hline : ∀ (x v : D.Generator) (χ : Cls x v), Avoids 1 χ → ∀ u : Members K χ,
      ∃ Φ : OpenPartialHomeomorph (Members K χ) ℝ, u ∈ Φ.source)
    (hchain : ∀ (x v : D.Generator) (χ : Cls x v), Avoids 1 χ → ∀ u : ℕ → Members K χ,
      ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ (m : ℕ)
        (p : Fin (m + 1) → SymmetricProductSpace D.Surface D.d)
        (w : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (c : ℕ → Fin m → ℝ) (i₀ : Fin m),
        (∀ i, p i ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper)) ∧
        p 0 = x.1 ∧ p (Fin.last m) = v.1 ∧ (∀ n, c n i₀ = 0) ∧
        (∀ i < i₀, (∃ ψ, w i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (p i.castSucc) (p i.succ) ψ) ∧ ∃ c c', w i c ≠ w i c') ∧
        (∃ ψ, w i₀ ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
          (p i₀.castSucc) (p i₀.succ) ψ) ∧
        (∀ i, i₀ < i → (∃ ψ, w i ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) (p i.castSucc) (p i.succ) ψ) ∧ ∃ c c', w i c ≠ w i c') ∧
        IsChainLimit (fun n q => e (stripForm (u (j n)).1 q)) m (e ∘ p)
          (fun i q => e (stripForm (w i) q)) c)
    (hglue₀ : ∀ (x y v : D.Generator) (χ : Cls x v) (φ : Cls x y) (ψ : Cls y v),
      Avoids 1 φ → Avoids 0 ψ → juxtapose φ ψ = χ →
      ∀ r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ,
      ∀ q ∈ Members K ψ,
      ∃ Φ : Members K χ → ℝ → ℝ, Continuous (fun z : Members K χ × ℝ => Φ z.1 z.2) ∧
        (∃ δ > 0, ∀ η > 0, ∃ ε > 0, ∀ (u : Members K χ) t,
          IsSplicedAt (stripCurve e r) (stripCurve e q) ε t 0 (stripCurve e u.1) →
            ∃ t', |t' - t| ≤ η ∧ Φ u t' = 0 ∧
              ∀ t'', |t'' - t| ≤ δ → Φ u t'' = 0 → t'' = t') ∧
        (∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ u : Members K χ,
          IsSplicedAt (stripCurve e r) (stripCurve e q) ε (-T) 0 (stripCurve e u.1) ∧
            Φ u (-T) = 0) ∧
        ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ u u' : Members K χ,
          IsSplicedAt (stripCurve e r) (stripCurve e q) ε (-T) 0 (stripCurve e u.1) →
            Φ u (-T) = 0 →
          IsSplicedAt (stripCurve e r) (stripCurve e q) ε (-T) 0 (stripCurve e u'.1) →
            Φ u' (-T) = 0 → u = u')
    (hglue₁ : ∀ (x y v : D.Generator) (χ : Cls x v) (φ : Cls x y) (ψ : Cls y v),
      Avoids 0 φ → Avoids 1 ψ → juxtapose φ ψ = χ →
      ∀ q ∈ Members K φ,
      ∀ r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) y.1 v.1 ψ,
      ∃ Φ : Members K χ → ℝ → ℝ, Continuous (fun z : Members K χ × ℝ => Φ z.1 z.2) ∧
        (∃ δ > 0, ∀ η > 0, ∃ ε > 0, ∀ (u : Members K χ) t,
          IsSplicedAt (stripCurve e q) (stripCurve e r) ε 0 t (stripCurve e u.1) →
            ∃ t', |t' - t| ≤ η ∧ Φ u t' = 0 ∧
              ∀ t'', |t'' - t| ≤ δ → Φ u t'' = 0 → t'' = t') ∧
        (∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ u : Members K χ,
          IsSplicedAt (stripCurve e q) (stripCurve e r) ε 0 T (stripCurve e u.1) ∧
            Φ u T = 0) ∧
        ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ u u' : Members K χ,
          IsSplicedAt (stripCurve e q) (stripCurve e r) ε 0 T (stripCurve e u.1) → Φ u T = 0 →
          IsSplicedAt (stripCurve e q) (stripCurve e r) ε 0 T (stripCurve e u'.1) → Φ u' T = 0 →
            u = u') :
    AreHatEquivalent D J₀ z D J₁ z ∧ HaveIsomorphicClasses D J₀ J₁ := by
  have hJ₀ : A.IsPath J₀ := h.eq_bot (-1) le_rfl ▸ hK (-1)
  have hJ₁ : A.IsPath J₁ := h.eq_top 1 le_rfl ▸ hK 1
  have : Finite D.Generator := D.finite_generator
  have hends : ∀ s t, K t s = K (max (-1) (min 1 t)) s := by
    intro s t
    rcases le_total t (-1) with h1 | h1
    · rw [min_eq_right (by linarith), max_eq_left h1, h.eq_bot t h1, h.eq_bot (-1) le_rfl]
    rcases le_total t 1 with h2 | h2
    · rw [min_eq_right h2, max_eq_right h1]
    · rw [min_eq_left h2, max_eq_right (by norm_num), h.eq_top t h2, h.eq_top 1 le_rfl]
  have hfam := h.isAlmostComplexFamily
  have hpos : ∀ {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      A.IsPath J → ∀ (p q : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) p q ψ,
        ∀ l n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w l) ψ n → 0 ≤ n :=
    fun hJ p q ψ u hu l n hn =>
      GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu (D.w_notMem l) hn
  have hposK : ∀ (p q : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q),
      ∀ u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q ψ,
        ∀ l n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w l) ψ n → 0 ≤ n := by
    intro p q ψ u hu l n hn
    obtain ⟨f, hf, hf0⟩ := exists_nonneg_isDomain_continuation A.toNearlySymmetricData hK hu
    rw [(hf _ (D.w_notMem l) n).1 hn]
    exact hf0 _ (D.w_notMem l)
  have hge : ∀ {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      (∀ (x y : D.Generator) (φ : Cls x y),
        IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
            (torus (range ∘ D.upper)) x.1 y.1 φ, (∃ c c', u c ≠ u c') →
          ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ → 1 ≤ μ) →
      ∀ (p q : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) p q ψ, (∃ c c', u c ≠ u c') →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 1 ≤ μ :=
    fun hJ p q ψ hf u hu hn => by
      obtain ⟨hp, hq⟩ := ends_mem_tori hu.2.choose
      exact hJ ⟨p, hp⟩ ⟨q, hq⟩ ψ hf u hu hn
  have hgeK' : ∀ (p q : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ →
      ∀ u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q ψ,
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 0 ≤ μ :=
    fun p q ψ hf u hu => by
      obtain ⟨hp, hq⟩ := ends_mem_tori hu.2.choose
      exact hgeK ⟨p, hp⟩ ⟨q, hq⟩ ψ hf u hu
  have hfinite : ∀ (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
        fun x : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
      (p q : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q),
      ∀ u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q ψ,
        energy G (ball 0 1) (diskExtension u) ≠ ⊤ := fun G p q ψ u hu => by
    obtain ⟨hp, hq⟩ := ends_mem_tori hu.2.choose
    have hreg := Continuation.isSmoothUpToBoundary_and_hasExponentialEnds
      (x := ⟨p, hp⟩) (y := ⟨q, hq⟩) A h hK hu
    exact EN.energy_ball_ne_top hreg.1 hreg.2
  refine areEquivalent_of_continuation A.toNearlySymmetricData A.toNearlySymmetricData hJ₀ hJ₁ hD z
    hsq₀ hsq₁ (fun x y => ?_) (fun x y φ h1 h2 => horb₀ x y φ ⟨h1, h2⟩) (fun x y => ?_)
    (fun x y φ h1 h2 => horb₁ x y φ ⟨h1, h2⟩) (fun x y φ => Members K φ) hmemcls hmem
    (fun x y φ _ ⟨u, hu⟩ => exists_nonneg_isDomain_continuation A.toNearlySymmetricData hK hu)
    (fun x y φ f _ ⟨u, hu⟩ hf hf0 => ?_) (fun x => ?_) fun x v χ hχ => ?_
  · exact (hcls₀ x y).subset fun φ hφ => ⟨⟨hφ.1, hφ.2.1⟩, hφ.2.2⟩
  · exact (hcls₁ x y).subset fun φ hφ => ⟨⟨hφ.1, hφ.2.1⟩, hφ.2.2⟩
  · have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
      SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
    obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace D.Surface D.d)
      (E := Fin D.d → ℂ)
    exact Subtype.ext (eq_const_of_continuation A.toNearlySymmetricData G hK hends hu
      (hfinite G _ _ φ u hu) hf hf0).2
  · rw [natCard_continuation_self A.toNearlySymmetricData hD hfam hK hends hfinite x, Nat.cast_one]
  · exact Continuation.exists_compactification_of_index_one (hpos hJ₀) (hpos hJ₁) hposK
      (hge hge₀) (hge hge₁) hgeK' he χ hχ (hline x v χ hχ)
      (finite_pairs (fun _ φ ψ => juxtapose φ ψ = χ) (fun y => hcls₀ x y) (fun y => horb₀ x y)
        (fun y => hmemcls y v) fun y => hmem y v)
      (finite_pairs (fun _ φ ψ => juxtapose φ ψ = χ) (fun y => hmemcls x y) (fun y => hmem x y)
        (fun y => hcls₁ y v) fun y => horb₁ y v)
      (hchain x v χ hχ) (fun y φ ψ => hglue₀ x y v χ φ ψ) fun y φ ψ => hglue₁ x y v χ φ ψ

end FloerAnalysis
