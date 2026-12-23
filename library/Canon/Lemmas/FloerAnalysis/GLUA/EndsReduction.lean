/-
The ends of the moduli spaces of index two for one path, from compactness, charts and gluing.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Domain
import Canon.Lemmas.FloerAnalysis.EN.Domain
import Canon.Lemmas.FloerAnalysis.GLUA.IndexTwoBreaking
import Canon.Lemmas.FloerAnalysis.GLUB.Reduction
import Canon.Lemmas.FloerAnalysis.HAT.DiagramCurves

/-!
# The ends for one path

Fix a nearly symmetric path and a class of index two that avoids the basepoints.  The domains of
the two members of a broken pair are non-negative and add up to that of the class, so when index
one moduli spaces are finite and finitely many classes of bounded domain carry disks, there are
finitely many broken pairs.  With compactness up to breaking, charts of the orbit space and gluing
at every pair, the orbit space is the interior of a compact one-manifold whose boundary points
are the pairs.

## Main results

* `FloerAnalysis.GLUA.exists_ne_of_isMaslovIndex`: disks of non-zero index are not constant.
* `FloerAnalysis.GLUA.finite_brokenPairs`: there are finitely many broken pairs.
* `FloerAnalysis.GLUA.exists_compactification_of_path`: the ends.
-/

open Filter Set Topology Metric
open HeegaardFloer
open scoped Manifold ContDiff

namespace FloerAnalysis.GLUA

open GLUB (BrokenPair IsGluable)

/-- Over finitely many indices there are finitely many pairs of points, sorted by the classes `a`
and `b` of their members, when each member lies in one of finitely many. Stated for abstract types,
where the nested pairs are cheap to check. -/
theorem finite_sigma_pairs {ι : Type*} [Finite ι] {A B : ι → Type*} {P P' : ∀ i, A i → Prop}
    {Q : ∀ i, A i → B i → Prop} {Q' : ∀ i, B i → Prop} {M : ∀ i, A i → Type*}
    {N : ∀ i, B i → Type*} (hA : ∀ i, Finite (Σ a : {a // P' i a}, M i a.1))
    (hB : ∀ i, Finite (Σ b : {b // Q' i b}, N i b.1))
    (h : ∀ i a b, P i a → Q i a b → M i a → N i b → P' i a ∧ Q' i b) :
    Finite (Σ (i : ι) (a : {a // P i a}) (b : {b // Q i a.1 b}), M i a.1 × N i b.1) := by
  refine Finite.of_injective
    (β := Σ i, (Σ a : {a // P' i a}, M i a.1) × Σ b : {b // Q' i b}, N i b.1)
    (fun t => ⟨t.1, ⟨⟨t.2.1.1, (h _ _ _ t.2.1.2 t.2.2.1.2 t.2.2.2.1 t.2.2.2.2).1⟩, t.2.2.2.1⟩,
      ⟨⟨t.2.2.1.1, (h _ _ _ t.2.1.2 t.2.2.1.2 t.2.2.2.1 t.2.2.2.2).2⟩, t.2.2.2.2⟩⟩) ?_
  rintro ⟨i, ⟨a, ha⟩, ⟨b, hb⟩, u, v⟩ ⟨i', ⟨a', ha'⟩, ⟨b', hb'⟩, u', v'⟩ h
  cases h
  rfl

/-- A Whitney disk in a class of non-zero index is not constant. -/
theorem exists_ne_of_isMaslovIndex {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} {a b : Fin d → Circle → S}
    (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hab : CurveFamily.Crosses a b) {x y : SymmetricProductSpace S d}
    (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y} {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ b) φ μ) (h0 : μ ≠ 0)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (h : IsWhitneyDisk (torus (range ∘ a)) (torus (range ∘ b)) x y u)
    (hu : Quot.mk _ ⟨u, h⟩ = φ) : ∃ c c', u c ≠ u c' := by
  by_contra hc
  simp only [not_exists, not_not] at hc
  have hux : ∀ c, u c = x := fun c =>
    (hc c StripPath.bottomPoint).trans (h.1 StripPath.bottomPoint rfl)
  obtain rfl : y = x := (h.2.1 StripPath.topPoint rfl).symm.trans (hux _)
  obtain ⟨r, -, huniq⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ
  have hrefl : WhitneyPath.classEquiv hx hx φ = Path.Homotopic.Quotient.refl _ :=
    hu ▸ CPT.classEquiv_mk_of_forall_eq hx h hux
  have hzero := MaslovSplice.maslovIndex_refl ha hb hab hx
  rw [← hrefl, Equiv.symm_apply_apply] at hzero
  exact h0 ((huniq μ hμ).trans (huniq 0 hzero).symm)

variable {D : PointedDiagram}
  {J : ℝ → ∀ p : SymmetricProductSpace D.Surface D.d,
    TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) p}

/-- The multiplicity of the class of a holomorphic disk is non-negative off the circles. -/
theorem isClassMultiplicity_nonneg (A : NearlySymmetricData D) (hJ : A.IsPath J)
    {x y : SymmetricProductSpace D.Surface D.d}
    {φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x y}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
      x y φ) {p : D.Surface} (hp : p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) {n : ℤ}
    (hn : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p φ n) : 0 ≤ n := by
  obtain ⟨J₀, ⟨-, -, hV, -, hBV, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  rw [offCurves_eq] at hp
  exact hasClassMultiplicity_nonneg (fun i => (D.isClosed_circles i).1)
    (fun i => (D.isClosed_circles i).2) A.meetsEveryRegion hV hBV hJ.2.1 hu hp hn

/-- **There are finitely many broken pairs** in a class: both members have non-negative domains,
so their domains are bounded by that of the class. -/
theorem finite_brokenPairs (A : NearlySymmetricData D) (hJ : A.IsPath J)
    (hbdd : ∀ (x y : D.Generator) (M : ℕ), {φ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 |
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty ∧
        ∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) z φ n → n ≤ (M : ℤ)}.Finite)
    (horb : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).Finite)
    (x z : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1) :
    Finite (BrokenPair D J φ) := by
  obtain ⟨J₀, ⟨hfin, hoff, -⟩, -⟩ := A.exists_isNearlySymmetric
  obtain ⟨M, hM⟩ := exists_natCast_bound hfin hoff φ
  have hmarked : ∀ q ∈ A.marked, q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    fun q hq => by
      rw [offCurves_eq]
      exact Set.disjoint_left.1 hoff hq
  -- the members of a pair have bounded domains
  have hle : ∀ (y : D.Generator)
      (φ₁ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1)
      (φ₂ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) y.1 z.1),
      juxtapose φ₁ φ₂ = φ →
      ∀ u₁ ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ₁,
      ∀ u₂ ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) y.1 z.1 φ₂,
      ∀ q ∈ A.marked,
        (∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) q
          φ₁ n → n ≤ (M : ℤ)) ∧
        ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper) q
          φ₂ n → n ≤ (M : ℤ) := by
    intro y φ₁ φ₂ hj u₁ hu₁ u₂ hu₂ q hq
    have hp := hmarked q hq
    obtain ⟨f₁, hf₁⟩ := exists_isDomain φ₁
    obtain ⟨f₂, hf₂⟩ := exists_isDomain φ₂
    have h₁ := (hf₁ q hp _).2 rfl
    have h₂ := (hf₂ q hp _).2 rfl
    have hsum := hM q hq _ (hj ▸ isClassMultiplicity_juxtapose hp x.2 y.2 z.2 h₁ h₂)
    have p₁ := isClassMultiplicity_nonneg A hJ hu₁ hp h₁
    have p₂ := isClassMultiplicity_nonneg A hJ hu₂ hp h₂
    constructor <;> intro n hn
    · rw [(hf₁ q hp n).1 hn]
      omega
    · rw [(hf₂ q hp n).1 hn]
      omega
  have := D.finite_generator
  have hfin' : ∀ x y : D.Generator, Finite (Σ φ : {φ : WhitneyClass (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 //
    IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty ∧
      ∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) z φ n → n ≤ (M : ℤ)},
    unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ.1) := fun x y =>
    @Finite.instSigma _ _ (hbdd x y M).to_subtype fun ψ =>
      (horb x y ψ.1 ψ.2.1 ψ.2.2.1).to_subtype
  refine finite_sigma_pairs
    (Q := fun y φ₁ φ₂ => IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ₂ ∧
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ₂ 1 ∧ juxtapose φ₁ φ₂ = φ)
    (M := fun y φ => unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ)
    (N := fun y φ => unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) y.1 z.1 φ)
    (hfin' x) (fun y => hfin' y z) fun y a b ha hb O₁ O₂ => ?_
  obtain ⟨u₁, hu₁, -⟩ := O₁.2
  obtain ⟨u₂, hu₂, -⟩ := O₂.2
  have hl := hle y a b hb.2.2 u₁ hu₁ u₂ hu₂
  exact ⟨⟨ha.1, ha.2, ⟨_, O₁.2⟩, fun q hq => (hl q hq).1⟩,
    hb.1, hb.2.1, ⟨_, O₂.2⟩, fun q hq => (hl q hq).2⟩

/-- **The ends for one path.**  If index one moduli spaces are finite, finitely many classes of
bounded domain carry disks, non-constant disks have index at least one, sequences subconverge to
chains, the orbit space of the class has charts on the line and every broken pair can be glued,
the orbit space is the interior of a compact one-manifold with boundary in bijection with the
broken pairs. -/
theorem exists_compactification_of_path (A : AnalyticData D) (hJ : A.IsPath J)
    (hbdd : ∀ (x y : D.Generator) (M : ℕ), {φ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 |
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).Nonempty ∧
        ∀ z ∈ A.marked, ∀ n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.lower)
          (range ∘ D.upper) z φ n → n ≤ (M : ℤ)}.Finite)
    (horb : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
        (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ).Finite)
    (h1 : ∀ p ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper),
      ∀ q ∈ torus (range ∘ D.lower) ∩ torus (range ∘ D.upper),
      ∀ ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) p q,
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) p q ψ,
        (∃ c c', u c ≠ u c') →
          ∀ μ, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → 1 ≤ μ)
    {W : Type*} [MetricSpace W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : IsEmbedding e) (x z : D.Generator)
    (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 z.1)
    (hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ)
    (h2 : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 2)
    (hchain : ∀ u : ℕ → moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 z.1 φ,
      HasChainSubseq (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) e J fun n => (u n).1)
    (hline : ∀ p : UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 z.1 φ,
      ∃ Φ : OpenPartialHomeomorph _ ℝ, p ∈ Φ.source)
    (hglue : ∀ b : BrokenPair D J φ, ∀ u₁ ∈ b.2.2.2.1.1, ∀ u₂ ∈ b.2.2.2.2.1,
      IsGluable 𝓘(ℝ, Fin D.d → ℂ) J φ e u₁ u₂) :
    ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P) (_ : T2Space P)
      (_ : ChartedSpace (EuclideanHalfSpace 1) P),
      Nonempty (UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 z.1 φ ≃ₜ ↥((𝓡∂ 1).interior P)) ∧
        Nonempty (↥((𝓡∂ 1).boundary P) ≃ BrokenPair D J φ) := by
  refine GLUB.exists_compactification_of_gluing_data D J he.continuous he.injective
    (fun u hu => ?_) (fun a b ψ hψ u hu => ?_) hline
    (finite_brokenPairs A.toNearlySymmetricData hJ hbdd horb x z φ) hglue fun u => ?_
  · obtain ⟨-, h, hφ, -⟩ := hu
    exact exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses x.2 h2
      two_ne_zero h hφ
  · obtain ⟨-, h, hφ, -⟩ := hu
    exact exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses a.2 hψ
      one_ne_zero h hφ
  refine (exists_tendsto_or_isNearBroken D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (fun m => D.w_notMem m) hfree h2
    (fun p q ψ v hv l n hn =>
      isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hv (D.w_notMem l) hn)
    h1 he (fun v => (hchain v).exists_discs he (v 0).2.1 fun n =>
      let ⟨h, _⟩ := (v n).2.2
      h) u).imp_right ?_
  rintro ⟨y, hy, ψ₁, ψ₂, hψ₁, hψ₂, u₁, hu₁, u₂, hu₂, j, hj, hnear⟩
  exact ⟨⟨⟨y, hy⟩, ⟨ψ₁, hψ₁⟩, ⟨ψ₂, hψ₂⟩, ⟨_, u₁, hu₁, rfl⟩, ⟨_, u₂, hu₂, rfl⟩⟩,
    u₁, HeegaardFloer.IsTranslate.refl u₁,
    u₂, HeegaardFloer.IsTranslate.refl u₂, j, hj, hnear⟩

end FloerAnalysis.GLUA
