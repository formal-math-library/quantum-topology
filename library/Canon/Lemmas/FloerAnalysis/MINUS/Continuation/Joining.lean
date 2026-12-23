/-
The minus complexes of the two ends of a joining family are equivalent.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Ends
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Regularity
import Canon.Lemmas.FloerAnalysis.CONT.ContinuationPoints
import Canon.Lemmas.FloerAnalysis.EN.FiniteEnergy
import Canon.Lemmas.FloerAnalysis.HAT.OneManifoldParity
import Canon.Lemmas.FloerAnalysis.MINUS.Continuation.Equivalence

/-!
# The minus complexes at the ends of a joining family

Let a family of nearly symmetric paths join `J₀` to `J₁` on an admissible doubly pointed diagram.
If the non-constant discs of the two paths have index at least one and the solutions of the family
index at least zero, in all classes, there are finitely many solutions of index zero, and those of
index one have charts on the line, subconverge to chains and can be glued at every pair, then
counting the solutions of index zero with their multiplicities at the basepoint gives a filtered
homotopy equivalence of the two minus complexes, whose squares have the same multiples.

## Main results

* `FloerAnalysis.MinusContinuation.IsRegularJoining`: the hypotheses on the family.
* `FloerAnalysis.MinusContinuation.IsRegularJoining.natCard_broken_pairs`: the parity, for any
  number of basepoints.
* `FloerAnalysis.MinusContinuation.IsRegularJoining.map_comp_differential`: the chain map.
* `FloerAnalysis.MinusContinuation.IsRegularJoining.filteredHomotopyEquivalent`: the equivalence.
-/

open Filter Set Topology Metric
open HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.MinusContinuation

open GLUB (stripCurve IsSplicedAt)
open Continuation (IsPathJoining discs)

variable {D : PointedDiagram}

/-- The classes between two generators of a diagram, whatever its basepoints. -/
abbrev DiagramClass (x y : D.Generator) : Type :=
  WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1

/-- The index of such a class. -/
abbrev DiagramIndex {x y : D.Generator} (φ : DiagramClass x y) (μ : ℤ) : Prop :=
  IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ

/-- The paths of endomorphism fields on the symmetric product of a diagram. -/
abbrev DiagramPath (D : PointedDiagram) : Type :=
  ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x

/-- The solutions of a class. -/
abbrev Members (K : ℝ → DiagramPath D) (x y : D.Generator) (φ : DiagramClass x y) :
    Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
  discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    (x : SymmetricProductSpace D.Surface D.d) (y : SymmetricProductSpace D.Surface D.d) φ

/-- The discs of a class up to translation. -/
abbrev DiagramOrbits (J : DiagramPath D) {x y : D.Generator} (φ : DiagramClass x y) :=
  unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
    x.1 y.1 φ

/-- A family of paths of the data joins `J₀` to `J₁`, with what transversality, compactness and
gluing give for its solutions of index at most one, in all classes. -/
structure IsRegularJoining (A : AnalyticData D) (K : ℝ → DiagramPath D) (J₀ J₁ : DiagramPath D)
    {W : Type*} [MetricSpace W] (e : SymmetricProductSpace D.Surface D.d → W) : Prop where
  /-- It joins the two paths. -/
  joins : IsPathJoining K J₀ J₁ 1
  /-- It consists of paths of the data. -/
  isPath : ∀ t, A.IsPath (K t)
  /-- The first path has finitely many discs of index one. -/
  finite_bot : ∀ x y : D.Generator, Finite (MinusDifferential.IndexOneDiscs
    SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J₀ x.1 y.1)
  /-- The second path has finitely many discs of index one. -/
  finite_top : ∀ x y : D.Generator, Finite (MinusDifferential.IndexOneDiscs
    SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) J₁ x.1 y.1)
  /-- Non-constant discs of the first path have positive index. -/
  index_bot : ∀ (x y : D.Generator) (φ : DiagramClass x y),
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ, (∃ c c', u c ≠ u c') →
          ∀ μ, DiagramIndex φ μ → 1 ≤ μ
  /-- Non-constant discs of the second path have positive index. -/
  index_top : ∀ (x y : D.Generator) (φ : DiagramClass x y),
    ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ, (∃ c c', u c ≠ u c') →
          ∀ μ, DiagramIndex φ μ → 1 ≤ μ
  /-- Solutions have non-negative index. -/
  index_mem : ∀ (x y : D.Generator) (φ : DiagramClass x y),
    ∀ u ∈ Members K x y φ, ∀ μ, DiagramIndex φ μ → 0 ≤ μ
  /-- There are finitely many solutions of index zero. -/
  finite_mem : ∀ x y : D.Generator,
    Finite (Σ φ : {φ : DiagramClass x y // DiagramIndex φ 0}, Members K x y φ.1)
  /-- The solutions of index one have charts on the line. -/
  line : ∀ (x v : D.Generator) (χ : DiagramClass x v), DiagramIndex χ 1 →
    ∀ u : Members K x v χ,
    ∃ Φ : OpenPartialHomeomorph (Members K x v χ) ℝ, u ∈ Φ.source
  /-- The solutions of index one subconverge to chains. -/
  chain : ∀ (x v : D.Generator) (χ : DiagramClass x v), DiagramIndex χ 1 →
    ∀ u : ℕ → Members K x v χ,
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
        (fun i q => e (stripForm (w i) q)) c
  /-- A disc of the first path and a solution can be glued. -/
  glue_bot : ∀ (x y v : D.Generator) (χ : DiagramClass x v) (φ : DiagramClass x y)
      (ψ : DiagramClass y v),
    DiagramIndex φ 1 → DiagramIndex ψ 0 → juxtapose φ ψ = χ →
    ∀ r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ,
    ∀ q ∈ Members K y v ψ,
    ∃ Φ : Members K x v χ → ℝ → ℝ, Continuous (fun z : Members K x v χ × ℝ => Φ z.1 z.2) ∧
      (∃ δ > 0, ∀ η > 0, ∃ ε > 0, ∀ (u : Members K x v χ) t,
        IsSplicedAt (stripCurve e r) (stripCurve e q) ε t 0 (stripCurve e u.1) →
          ∃ t', |t' - t| ≤ η ∧ Φ u t' = 0 ∧
            ∀ t'', |t'' - t| ≤ δ → Φ u t'' = 0 → t'' = t') ∧
      (∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ u : Members K x v χ,
        IsSplicedAt (stripCurve e r) (stripCurve e q) ε (-T) 0 (stripCurve e u.1) ∧
          Φ u (-T) = 0) ∧
      ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ u u' : Members K x v χ,
        IsSplicedAt (stripCurve e r) (stripCurve e q) ε (-T) 0 (stripCurve e u.1) →
          Φ u (-T) = 0 →
        IsSplicedAt (stripCurve e r) (stripCurve e q) ε (-T) 0 (stripCurve e u'.1) →
          Φ u' (-T) = 0 → u = u'
  /-- A solution and a disc of the second path can be glued. -/
  glue_top : ∀ (x y v : D.Generator) (χ : DiagramClass x v) (φ : DiagramClass x y)
      (ψ : DiagramClass y v),
    DiagramIndex φ 0 → DiagramIndex ψ 1 → juxtapose φ ψ = χ →
    ∀ q ∈ Members K x y φ,
    ∀ r ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) y.1 v.1 ψ,
    ∃ Φ : Members K x v χ → ℝ → ℝ, Continuous (fun z : Members K x v χ × ℝ => Φ z.1 z.2) ∧
      (∃ δ > 0, ∀ η > 0, ∃ ε > 0, ∀ (u : Members K x v χ) t,
        IsSplicedAt (stripCurve e q) (stripCurve e r) ε 0 t (stripCurve e u.1) →
          ∃ t', |t' - t| ≤ η ∧ Φ u t' = 0 ∧
            ∀ t'', |t'' - t| ≤ δ → Φ u t'' = 0 → t'' = t') ∧
      (∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∃ u : Members K x v χ,
        IsSplicedAt (stripCurve e q) (stripCurve e r) ε 0 T (stripCurve e u.1) ∧
          Φ u T = 0) ∧
      ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ u u' : Members K x v χ,
        IsSplicedAt (stripCurve e q) (stripCurve e r) ε 0 T (stripCurve e u.1) → Φ u T = 0 →
        IsSplicedAt (stripCurve e q) (stripCurve e r) ε 0 T (stripCurve e u'.1) → Φ u' T = 0 →
          u = u'

/-- The two ends of a Whitney disc lie in both tori. -/
private theorem ends_mem {p q : SymmetricProductSpace D.Surface D.d}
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

namespace IsRegularJoining

variable {A : AnalyticData D} {K : ℝ → DiagramPath D} {J₀ J₁ : DiagramPath D} {W : Type*}
  [MetricSpace W]
  {e : SymmetricProductSpace D.Surface D.d → W} (H : IsRegularJoining A K J₀ J₁ e)
include H

/-- Beyond time one the family is constant. -/
theorem eq_clamp (s t : ℝ) : K t s = K (max (-1) (min 1 t)) s := by
  have h := H.joins
  rcases le_total t (-1) with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_left h1, h.eq_bot t h1, h.eq_bot (-1) le_rfl]
  rcases le_total t 1 with h2 | h2
  · rw [min_eq_right h2, max_eq_right h1]
  · rw [min_eq_left h2, max_eq_right (by norm_num), h.eq_top t h2, h.eq_top 1 le_rfl]

/-- Solutions have finite energy. -/
theorem energy_ne_top
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun x : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    {p q : SymmetricProductSpace D.Surface D.d}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ discs K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q φ) :
    energy G (ball 0 1) (diskExtension u) ≠ ⊤ := by
  obtain ⟨hp, hq⟩ := ends_mem hu.2.choose
  have hreg := Continuation.isSmoothUpToBoundary_and_hasExponentialEnds
    (x := ⟨p, hp⟩) (y := ⟨q, hq⟩) A H.joins H.isPath hu
  exact EN.energy_ball_ne_top hreg.1 hreg.2

/-- Solutions have non-negative domains. -/
theorem exists_nonneg_domain {x y : D.Generator} {φ : DiagramClass x y}
    (h : (Members K x y φ).Nonempty) :
    ∃ f, IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f ∧
      ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), 0 ≤ f p :=
  let ⟨_, hu⟩ := h
  exists_nonneg_isDomain_continuation A.toNearlySymmetricData H.isPath hu

/-- **The broken pairs are even in number** over every class of index one. -/
theorem natCard_broken_pairs (he : IsEmbedding e) (x v : D.Generator) (χ : DiagramClass x v)
    (hχ : DiagramIndex χ 1) :
    (Nat.card ((Σ (y : D.Generator) (φ : {φ : DiagramClass x y // DiagramIndex φ 0})
        (ψ : {ψ : DiagramClass y v // DiagramIndex ψ 1 ∧ juxtapose φ.1 ψ = χ}),
          Members K x y φ.1 × DiagramOrbits J₁ ψ.1) ⊕
      (Σ (y : D.Generator) (φ : {φ : DiagramClass x y // DiagramIndex φ 1})
        (ψ : {ψ : DiagramClass y v // DiagramIndex ψ 0 ∧ juxtapose φ.1 ψ = χ}),
          DiagramOrbits J₀ φ.1 × Members K y v ψ.1)) : ZMod 2) = 0 := by
  classical
  have := D.finite_generator
  have hfin₀ : Finite (Σ (y : D.Generator)
      (φ : {φ : DiagramClass x y // True ∧ DiagramIndex φ 1})
      (ψ : {ψ : DiagramClass y v // (True ∧ DiagramIndex ψ 0) ∧ juxtapose φ.1 ψ = χ}),
        DiagramOrbits J₀ φ.1 × Members K y v ψ.1) := by
    have := fun y => H.finite_mem y v
    have := fun y => H.finite_bot x y
    refine Finite.of_injective (β := Σ y : D.Generator,
      MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) J₀ x.1 y.1 ×
        (Σ φ : {φ : DiagramClass y v // DiagramIndex φ 0}, Members K y v φ.1))
      (fun t => ⟨t.1, ⟨⟨t.2.1.1, t.2.1.2.2⟩, t.2.2.2.1⟩,
        ⟨⟨t.2.2.1.1, t.2.2.1.2.1.2⟩, t.2.2.2.2⟩⟩) ?_
    rintro ⟨y, ⟨φ, hφ⟩, ⟨ψ, hψ⟩, a, b⟩ ⟨y', ⟨φ', hφ'⟩, ⟨ψ', hψ'⟩, a', b'⟩ h
    cases h
    rfl
  have hfin₁ : Finite (Σ (y : D.Generator)
      (φ : {φ : DiagramClass x y // True ∧ DiagramIndex φ 0})
      (ψ : {ψ : DiagramClass y v // (True ∧ DiagramIndex ψ 1) ∧ juxtapose φ.1 ψ = χ}),
        Members K x y φ.1 × DiagramOrbits J₁ ψ.1) := by
    have := fun y => H.finite_mem x y
    have := fun y => H.finite_top y v
    refine Finite.of_injective (β := Σ y : D.Generator,
      (Σ φ : {φ : DiagramClass x y // DiagramIndex φ 0}, Members K x y φ.1) ×
        MinusDifferential.IndexOneDiscs SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) J₁ y.1 v.1)
      (fun t => ⟨t.1, ⟨⟨t.2.1.1, t.2.1.2.2⟩, t.2.2.2.1⟩,
        ⟨⟨t.2.2.1.1, t.2.2.1.2.1.2⟩, t.2.2.2.2⟩⟩) ?_
    rintro ⟨y, ⟨φ, hφ⟩, ⟨ψ, hψ⟩, a, b⟩ ⟨y', ⟨φ', hφ'⟩, ⟨ψ', hψ'⟩, a', b'⟩ h
    cases h
    rfl
  have hgenpos : ∀ {J : DiagramPath D}, (∀ (x y : D.Generator) (φ : DiagramClass x y),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ, (∃ c c', u c ≠ u c') →
            ∀ μ, DiagramIndex φ μ → 1 ≤ μ) →
      ∀ (p q : SymmetricProductSpace D.Surface D.d)
      (ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q), True →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) p q ψ, (∃ c c', u c ≠ u c') →
        ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 1 ≤ μ :=
    fun hJ p q ψ _ u hu hn => by
      obtain ⟨hp, hq⟩ := ends_mem hu.2.choose
      exact hJ ⟨p, hp⟩ ⟨q, hq⟩ ψ u hu hn
  obtain ⟨M, _, _, _, _, ⟨φ⟩⟩ := Continuation.exists_compactification_of_class
    (Q := fun _ _ _ => True) (fun _ _ _ _ => trivial) (hgenpos H.index_bot) (hgenpos H.index_top)
    (fun p q ψ _ u hu => by
      obtain ⟨hp, hq⟩ := ends_mem hu.2.choose
      exact H.index_mem ⟨p, hp⟩ ⟨q, hq⟩ ψ u hu)
    he χ ⟨trivial, hχ⟩ (H.line x v χ hχ) hfin₀ hfin₁ (H.chain x v χ hχ)
    (fun y φ ψ h h' => H.glue_bot x y v χ φ ψ h.2 h'.2)
    (fun y φ ψ h h' => H.glue_top x y v χ φ ψ h.2 h'.2)
  refine (OneManifold.natCast_card_eq_zero_of_boundary_equiv (φ.trans (Equiv.sumCongr ?_ ?_))).2
  · exact Equiv.sigmaCongrRight fun y => Equiv.sigmaCongr
      (Equiv.subtypeEquivRight fun φ => Iff.of_eq (true_and _)) fun φ => Equiv.sigmaCongrLeft'
        (Equiv.subtypeEquivRight fun ψ => and_congr_left' (Iff.of_eq (true_and _)))
  · exact Equiv.sigmaCongrRight fun y => Equiv.sigmaCongr
      (Equiv.subtypeEquivRight fun φ => Iff.of_eq (true_and _)) fun φ => Equiv.sigmaCongrLeft'
        (Equiv.subtypeEquivRight fun ψ => and_congr_left' (Iff.of_eq (true_and _)))

end IsRegularJoining

section DoublyPointed

variable {P : DoublyPointed}

namespace IsRegularJoining

variable {A : AnalyticData P.D} {K : ℝ → P.Path} {J₀ J₁ : P.Path} {W : Type*} [MetricSpace W]
  {e : SymmetricProductSpace P.D.Surface P.D.d → W} (H : IsRegularJoining A K J₀ J₁ e)
include H

/-- Solutions have non-negative multiplicity at the basepoint. -/
theorem nonneg_mult {x y : P.D.Generator} {φ : Cls x y} (h : (Members K x y φ).Nonempty) :
    ∃ n, 0 ≤ n ∧ Mult φ n := by
  obtain ⟨f, hf, hf0⟩ := H.exists_nonneg_domain h
  exact ⟨f (P.D.w P.m), hf0 _ (P.D.w_notMem P.m), (hf _ (P.D.w_notMem P.m) _).2 rfl⟩

/-- **The chain map of a regular joining family**, with all multiplicities at the basepoint. -/
theorem map_comp_differential (he : IsEmbedding e) :
    P.differential J₁ ∘ₗ map (Members K) = map (Members K) ∘ₗ P.differential J₀ := by
  have hJ₀ : A.IsPath J₀ := H.joins.eq_bot (-1) le_rfl ▸ H.isPath (-1)
  have hJ₁ : A.IsPath J₁ := H.joins.eq_top 1 le_rfl ▸ H.isPath 1
  have := P.D.finite_generator
  have horb : ∀ {J : P.Path}, A.IsPath J → ∀ (x y : P.D.Generator) (φ : Cls x y),
      (Orbits J φ).Nonempty → ∃ n, 0 ≤ n ∧ Mult φ n := by
    rintro J hJ x y φ ⟨-, u, hu, -⟩
    obtain ⟨n, hn, -⟩ := existsUnique_mult φ
    exact ⟨n, GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu
      (P.D.w_notMem P.m) hn, hn⟩
  exact MinusContinuation.map_comp_differential H.finite_bot H.finite_top (horb hJ₀) (horb hJ₁)
    H.finite_mem (fun x y φ h => H.nonneg_mult h) (H.natCard_broken_pairs he)

/-- The constant term at a generator of its image is one in an admissible diagram. -/
theorem coeff_zero_map_self (hD : P.D.IsAdmissible) (x : P.D.Generator) :
    MvPolynomial.coeff 0 (map (Members K) (Finsupp.single x 1) x) = 1 := by
  refine MinusContinuation.coeff_zero_map_self H.finite_mem (fun y => ?_) x
  have h := natCard_continuation_self A.toNearlySymmetricData hD
    (J := fun s t => K t s) H.joins.isAlmostComplexFamily H.isPath H.eq_clamp
    (fun G p q φ u hu => H.energy_ne_top G hu) y
  exact (congrArg (Nat.cast (R := ZMod 2)) h).trans Nat.cast_one

/-- **The multiples in the squares agree** at the two ends. -/
theorem scalar_eq (he : IsEmbedding e) (hD : P.D.IsAdmissible)
    {u u' : P.D.Generator → MvPolynomial (Fin 1) (ZMod 2)}
    (hu : ∀ x, P.differential J₀ (P.differential J₀ (Finsupp.single x 1)) = Finsupp.single x (u x))
    (hu' : ∀ x, P.differential J₁ (P.differential J₁ (Finsupp.single x 1)) =
      Finsupp.single x (u' x))
    (x : P.D.Generator) : u x = u' x :=
  MinusContinuation.scalar_eq (H.map_comp_differential he) (H.coeff_zero_map_self hD) hu hu' x

/-- **The equivalence.**  The minus complexes at the ends are filtered homotopy equivalent for
gradings that change along classes as the index and the multiplicities say. -/
theorem filteredHomotopyEquivalent (he : IsEmbedding e) (hD : P.D.IsAdmissible)
    {M : P.D.Generator → ℤ} {L : P.D.Generator → Fin 1 → ℚ}
    (hM : ∀ (x y : P.D.Generator) (φ : Cls x y) (μ n : ℤ), Idx φ μ → Mult φ n →
      M x - M y = μ - 2 * n)
    (hL : ∀ (x y : P.D.Generator) (φ : Cls x y) (n m : ℤ), Mult φ n →
      IsClassMultiplicity (range ∘ P.D.lower) (range ∘ P.D.upper) P.z φ m →
      L x 0 - L y 0 = (m : ℚ) - n)
    (h₀ : Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
      (alexanderLevel id L) (P.differential J₀))
    (h₁ : Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
      (alexanderLevel id L) (P.differential J₁))
    (hz : P.z ∈ offCurves (range ∘ P.D.lower) (range ∘ P.D.upper)) :
    FilteredHomotopyEquivalent (fun i : Fin 1 => Pi.single i (1 : ℚ)) (maslovPiece M)
      (alexanderLevel id L) (P.differential J₀) (maslovPiece M) (alexanderLevel id L)
      (P.differential J₁) := by
  have : CompactSpace (SymmetricProductSpace P.D.Surface P.D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace P.D.Surface P.D.d)
    (E := Fin P.D.d → ℂ)
  exact MinusContinuation.filteredHomotopyEquivalent hD hM hL h₀ h₁ hz H.finite_mem
    (fun x y φ h => H.exists_nonneg_domain h)
    (fun x y φ f ⟨u, hu⟩ hf hf0 => Subtype.ext (eq_const_of_continuation A.toNearlySymmetricData
      (J := fun s t => K t s) G H.isPath H.eq_clamp hu (H.energy_ne_top G hu) hf hf0).2)
    (H.coeff_zero_map_self hD) (H.map_comp_differential he)

end IsRegularJoining

end DoublyPointed

end FloerAnalysis.MinusContinuation

end
