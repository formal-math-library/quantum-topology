/-
Lemmas only: the signs of the broken pairs over a class of index two of a pointed diagram.
-/
import Canon.Lemmas.FloerApplications.Signs.OrbitCoordinates
import Canon.Lemmas.FloerApplications.Signs.OrbitEnds
import Canon.Lemmas.FloerApplications.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.SquareZeroPath
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FloerAnalysis.GLUA.PairGluable
import Canon.Lemmas.FloerAnalysis.GLUA.Proofs.EndsInputs.Basic
import Canon.Lemmas.FloerAnalysis.GLUB.DiagramOrbitChart
import Canon.Lemmas.FloerAnalysis.MINUS.SquareZero

/-!
# The signed count of broken pairs on a pointed diagram

Let every disc of index one and of index two of a path of the data be regular.  Then the orbit
space of a class of index two is oriented by the positive coordinates of a coherent system, and
its ends are the pairs of rigid orbits over the class.  If the half line at a pair runs in the
direction of minus the product of their signs, those products add up to zero: the oriented form of
the parity behind the square of the differential (Ozsváth and Szabó, proof of Theorem 4.1).

## Main results

* `FarFloer.Signs.isOrbitSetting_of_isPath`: the setting of the orientation on a diagram.
* `FarFloer.Signs.isOrientingFamily_positiveCoordinates_of_isRegularDisc`: the orientation.
* `FarFloer.Signs.finsum_diskSign_mul_diskSign_eq_zero`: the sum over the broken pairs.
* `FarFloer.Signs.finsum_diskSign_mul_diskSign_eq_zero_of_isWFree`,
  `FarFloer.Signs.finsum_diskSign_mul_diskSign_eq_zero_of_ne`: away from the basepoints, off the
  diagonal.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter MeasureTheory HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton
open FloerAnalysis FloerAnalysis.TR
open FloerAnalysis.MinusDifferential (BrokenPair sigma_eq_of_mem_moduliSpace)

noncomputable section

namespace FarFloer.Signs

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} {W : Type*}
  {F : Orientation.FramedTori (d := D.d) (lowerTorus D) (upperTorus D)}
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {x z : D.Generator} {χ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 z.1}

/-- A path of the data gives the setting for orienting orbit spaces. -/
theorem isOrbitSetting_of_isPath (hp : 2 < p) (hp' : p ≠ ⊤) (hF : F.ExtendsLocally)
    (hJ : A.IsPath J) : IsOrbitSetting p F J 0 χ where
  two_lt := hp
  ne_top := hp'
  extendsLocally := hF
  straight := isStraightJoining_const A.toNearlySymmetricData hJ 0
  eventually_class _ hu := eventually_class_eq hu
  discs u hu := hasSmoothDiscs A x z ⟨J, hJ⟩ u
    (mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩).1 hu).1

variable [Fact (1 ≤ p)]

/-- A regular disc of a class of index two is a small section of a chart family in which the
equation has derivative onto with kernel of dimension two. -/
theorem exists_small_regular_chart (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : A.IsPath J)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 2)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) x.1 z.1 χ)
    (hreg : IsRegularDisc p J (lowerTorus D) (upperTorus D) x.1 z.1 u) :
    ∃ Φ Ψ V W ρ R r, IsDiscChart (lowerTorus D) (upperTorus D) x.1 z.1 Φ Ψ V W ρ R ∧ 2 * r < ρ ∧
      ∃ ξ : StripSections D.d p, IsSectionOf Φ ρ ξ u ∧ (∀ q, ‖CR.rep ξ q‖ ≤ r) ∧
        Function.Surjective (fderiv ℝ (Continuation.equation (p := p) Φ fun _ => J) ξ) ∧
        Module.finrank ℝ (fderiv ℝ (Continuation.equation (p := p) Φ fun _ => J) ξ).ker = 2 := by
  have hd := (mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩)).1 hu
  obtain ⟨hsm, hends⟩ := hasSmoothDiscs A x z ⟨J, hJ⟩ u hd.1
  obtain ⟨Φ₀, Ψ₀, V₀, W₀, ρ₀, R₀, hD₀, ξ₁, hξ₁, -⟩ := id hreg
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, r, hr, hsmall⟩ :=
    GLUB.exists_small_chart hD₀ hd.1.1 hsm hends hξ₁
  obtain ⟨hsurj, -, hdim⟩ := GLUA.finrank_ker_linearisation_of_isRegularDisc (J := ⟨J, hJ⟩) hp hp'
    (hasDiscIndex_of_smooth hp hp' (hasSmoothDiscs A)) (n := 2) hμ hu hreg hc hξ
  have he : fderiv ℝ (Continuation.equation (p := p) Φ fun _ => J) ξ = linearisation Φ J ξ :=
    (GLUA.hasFDerivAt_stripMap_slice hp hp'
      (isStripCoeff_const hc (EuclideanSpace ℝ (Fin 0)) (⟨J, hJ⟩ : A.PathsOf))
      ⟨mem_univ _, hξ.1⟩).fderiv
  exact ⟨Φ, Ψ, V, W, ρ, R, r, hc, hr, ξ, hξ, hsmall, he ▸ hsurj, he ▸ hdim⟩

/-- Broken pairs whose chosen discs are translates of each other are one pair. -/
theorem eq_brokenPair_of_isTranslate
    {w₁ w₂ : BrokenPair D J χ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw₁ : ∀ b, w₁ b ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) x.1 b.1.1
      b.2.1.1)
    (hw₂ : ∀ b, w₂ b ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) b.1.1 z.1
      b.2.2.1.1)
    (hO₁ : ∀ b, b.2.2.2.1.1 = {v | IsTranslate (w₁ b) v})
    (hO₂ : ∀ b, b.2.2.2.2.1 = {v | IsTranslate (w₂ b) v}) {b c : BrokenPair D J χ}
    (ht : IsTranslate (w₁ b) (w₁ c) ∧ IsTranslate (w₂ b) (w₂ c)) : b = c := by
  obtain ⟨e₁, m₁⟩ := GLUB.eq_setOf_isTranslate b.2.2.2.1.2
    (show w₁ c ∈ b.2.2.2.1.1 from hO₁ b ▸ ht.1)
  obtain ⟨e₂, m₂⟩ := GLUB.eq_setOf_isTranslate b.2.2.2.2.2
    (show w₂ c ∈ b.2.2.2.2.1 from hO₂ b ▸ ht.2)
  have f₁ := sigma_eq_of_mem_moduliSpace m₁ (hw₁ c)
  have n₂ := hw₂ c
  have s₁ := e₁.trans (hO₁ c).symm
  have s₂ := e₂.trans (hO₂ c).symm
  obtain ⟨y, φ₁, φ₂, O₁, O₂⟩ := b
  obtain ⟨y', φ₁', φ₂', O₁', O₂'⟩ := c
  dsimp only at f₁ m₂ n₂ s₁ s₂
  obtain ⟨rfl, hφ⟩ := Sigma.mk.inj_iff.1 f₁
  obtain rfl := Subtype.ext (eq_of_heq hφ)
  obtain ⟨-, hψ⟩ := Sigma.mk.inj_iff.1 (sigma_eq_of_mem_moduliSpace m₂ n₂)
  obtain rfl := Subtype.ext (eq_of_heq hψ)
  obtain rfl := Subtype.ext s₁
  obtain rfl := Subtype.ext s₂
  rfl

/-- With regular discs, a sequence in the orbit space of a class of index two with chain
subsequences subconverges or breaks at one of the chosen pairs. -/
theorem exists_tendsto_or_isNearBroken_of_chains [MetricSpace W]
    {e : SymmetricProductSpace D.Surface D.d → W} (hJ : A.IsPath J) (he : Topology.IsEmbedding e)
    (hp : 2 < p) (hp' : p ≠ ⊤)
    (hreg : ∀ (a b : D.Generator) (u : C(closedBall (0 : ℂ) 1,
        SymmetricProductSpace D.Surface D.d)), IsDisc A ⟨J, hJ⟩ a b u → (∃ q q', u q ≠ u q') →
      IsRegularDisc p J (lowerTorus D) (upperTorus D) a.1 b.1 u)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 2)
    (hchain : ∀ u : ℕ → moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) x.1 z.1 χ,
      HasChainSubseq (lowerTorus D) (upperTorus D) e J fun n => (u n).1)
    {w₁ w₂ : BrokenPair D J χ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw₁ : ∀ b, w₁ b ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) x.1 b.1.1
      b.2.1.1)
    (hw₂ : ∀ b, w₂ b ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) b.1.1 z.1
      b.2.2.1.1)
    (hO₁ : ∀ b, b.2.2.2.1.1 = {v | IsTranslate (w₁ b) v})
    (hO₂ : ∀ b, b.2.2.2.2.1 = {v | IsTranslate (w₂ b) v})
    (v : ℕ → moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) x.1 z.1 χ) :
    (∃ m, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun n => UnparametrizedModuliSpace.mk
        𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) x.1 z.1 χ (v (k n))) atTop (𝓝 m)) ∨
      ∃ b, ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ ε > 0, ∀ᶠ n in atTop,
        GLUB.IsNearBroken (GLUB.stripCurve e (w₁ b)) (GLUB.stripCurve e (w₂ b)) ε
          (GLUB.stripCurve e (v (k n)).1) := by
  have hTR := moduli_of_regular hp hp' (hasDiscIndex_of_smooth hp hp' (hasSmoothDiscs A))
    (hasSmoothDiscs A) (J := ⟨J, hJ⟩) hreg
  refine (GLUA.exists_tendsto_or_isNearBroken (k := 0) (w := Fin.elim0) D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses (fun i => i.elim0) (fun i => i.elim0) hμ
    (fun _ _ _ _ _ i => i.elim0)
    (fun _ hq _ hr _ _ _ hu hne _ hν => GLUA.one_le_index_of_transversality hTR hq hr hu hne hν)
    he (fun u => (hchain u).exists_discs he (u 0).2.1 fun n => (u n).2.2.choose)
    v).imp_right ?_
  rintro ⟨y, hy, ψ₁, ψ₂, ⟨-, hψ₁⟩, ⟨-, hψ₂, hj⟩, u₁, hu₁, u₂, hu₂, k, hk, hnear⟩
  let b : BrokenPair D J χ :=
    ⟨⟨y, hy⟩, ⟨ψ₁, hψ₁⟩, ⟨ψ₂, hψ₂, hj⟩, ⟨_, u₁, hu₁, rfl⟩, ⟨_, u₂, hu₂, rfl⟩⟩
  -- the chosen discs differ from the limits by shifts of the time
  obtain ⟨τ₁, hτ₁⟩ := GLUB.exists_translate_eq
    (show IsTranslate u₁ (w₁ b) from (Set.ext_iff.1 (hO₁ b) _).2 (IsTranslate.refl _))
  obtain ⟨τ₂, hτ₂⟩ := GLUB.exists_translate_eq
    (show IsTranslate u₂ (w₂ b) from (Set.ext_iff.1 (hO₂ b) _).2 (IsTranslate.refl _))
  have hshift : ∀ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) (τ : ℝ),
      GLUB.stripCurve e u = fun s t => GLUB.stripCurve e (translate τ u) s (t + -τ) := fun u τ =>
    funext fun s => funext fun t => congrArg e
      (by rw [GLUB.translate_stripPointIn, neg_add_cancel_right])
  refine ⟨b, k, hk, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hsub⟩ := GLUB.exists_isNearBroken_of_shift
    (GLUB.hasLimits_stripCurve he.continuous (hw₁ b).2.1)
    (GLUB.hasLimits_stripCurve he.continuous (hw₂ b).2.1) (-τ₁) (-τ₂) hε
  refine (hnear δ hδ).mono fun n hn => hsub _ ?_
  rw [← hτ₁, ← hτ₂, ← hshift, ← hshift]
  exact hn

/-- **Orientation of the orbit space.**  Where the discs of a class of index two are regular, the
positive coordinates of every coherent system whose set holds the path orient their orbit space,
and it has charts. -/
theorem isOrientingFamily_positiveCoordinates_of_isRegularDisc
    [MetricSpace W] {e : SymmetricProductSpace D.Surface D.d → W} (he : Topology.IsEmbedding e)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (o : CoherentOrientation 𝒥 (lowerTorus D) (upperTorus D)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : A.IsPath J) (hJm : J ∈ 𝒥)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 2)
    (hreg : ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) x.1 z.1 χ,
      IsRegularDisc p J (lowerTorus D) (upperTorus D) x.1 z.1 u) :
    letI := he.comapMetricSpace e
    GLUB.IsOrientingFamily {c | IsPositiveCoordinate (x := x) (y := z) o J χ c} ∧
      ∀ m, ∃ θ : OpenPartialHomeomorph (UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J
        (lowerTorus D) (upperTorus D) x.1 z.1 χ) ℝ, m ∈ θ.source := by
  let := he.comapMetricSpace e
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori (a := D.lower) (b := D.upper)
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
  refine (isOrbitSetting_of_isPath (F := F) (χ := χ) A hp hp' hF hJ)
    |>.isOrientingFamily_positiveCoordinates (x := x) (y := z) hJm (fun u hu => ?_) fun v =>
      exists_small_regular_chart A hp hp' hJ hμ v.2 (hreg v.1 v.2)
  obtain ⟨-, hw, hφ, -⟩ := id hu
  exact GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    x.2 hμ two_ne_zero hw hφ

/-- Minus the product of the signs at a broken pair of regular orbits is `1` or `-1`. -/
theorem neg_diskSign_mul_diskSign_eq_one_or (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : A.IsPath J)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (lowerTorus D) (upperTorus D))
    (hreg : ∀ {a c : D.Generator} {ψ : WhitneyClass (lowerTorus D) (upperTorus D) a.1 c.1} {μ : ℤ},
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → μ ≠ 0 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) a.1 c.1 ψ,
        IsRegularDisc p J (lowerTorus D) (upperTorus D) a.1 c.1 u)
    (b : BrokenPair D J χ) :
    -(o.diskSign (x := x) (y := b.1) J b.2.1.1 b.2.2.2.1.1 *
        o.diskSign (x := b.1) (y := z) J b.2.2.1.1 b.2.2.2.2.1) = 1 ∨
      -(o.diskSign (x := x) (y := b.1) J b.2.1.1 b.2.2.2.1.1 *
        o.diskSign (x := b.1) (y := z) J b.2.2.1.1 b.2.2.2.2.1) = -1 := by
  have h₁ := diskSign_eq_one_or_of_isRegularDisc A hp hp' h𝒥 o hJ (x := x) (y := b.1) b.2.1.2
    (hreg b.2.1.2 one_ne_zero) b.2.2.2.1.2
  have h₂ := diskSign_eq_one_or_of_isRegularDisc A hp hp' h𝒥 o hJ (x := b.1) (y := z)
    b.2.2.1.2.1 (hreg b.2.2.1.2.1 one_ne_zero) b.2.2.2.2.2
  exact Int.isUnit_iff.1 ((Int.isUnit_iff.2 h₁).mul (Int.isUnit_iff.2 h₂)).neg

/-- **The products of the signs of the broken pairs add up to zero.**  At a path where the discs of
index one and two are regular, over a class of index two with chain subsequences, if far out the
half line at each pair runs in the direction of minus the product of the signs of its orbits, then
these products add up to zero. -/
theorem finsum_diskSign_mul_diskSign_eq_zero
    [MetricSpace W] {e : SymmetricProductSpace D.Surface D.d → W} (he : Topology.IsEmbedding e)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (lowerTorus D) (upperTorus D)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : A.IsPath J)
    (hreg : ∀ (a b : D.Generator) (u : C(closedBall (0 : ℂ) 1,
        SymmetricProductSpace D.Surface D.d)), IsDisc A ⟨J, hJ⟩ a b u → (∃ q q', u q ≠ u q') →
      IsRegularDisc p J (lowerTorus D) (upperTorus D) a.1 b.1 u)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 2)
    [Finite (BrokenPair D J χ)]
    (hchain : ∀ u : ℕ → moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) x.1 z.1 χ,
      HasChainSubseq (lowerTorus D) (upperTorus D) e J fun n => (u n).1)
    (hend : letI := he.comapMetricSpace e
      ∀ (b : BrokenPair D J χ) (w₁ w₂ : C(closedBall (0 : ℂ) 1,
          SymmetricProductSpace D.Surface D.d)), w₁ ∈ b.2.2.2.1.1 → w₂ ∈ b.2.2.2.2.1 →
        ∀ γ : ℝ → UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D)
          x.1 z.1 χ, ContinuousOn γ (Ioi 0) → InjOn γ (Ioi 0) →
        (∀ ε > 0, ∀ᶠ t in atTop, ∃ u : moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D)
            (upperTorus D) x.1 z.1 χ,
          UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D)
            x.1 z.1 χ u = γ t ∧
          GLUB.IsNearBroken (GLUB.stripCurve e w₁) (GLUB.stripCurve e w₂) ε
            (GLUB.stripCurve e u.1)) →
        ∀ᶠ t in atTop, GLUB.IsDirectedAt
          {c | IsPositiveCoordinate (x := x) (y := z) o J χ c} γ
          (-(o.diskSign (x := x) (y := b.1) J b.2.1.1 b.2.2.2.1.1 *
            o.diskSign (x := b.1) (y := z) J b.2.2.1.1 b.2.2.2.2.1)) t) :
    ∑ᶠ b : BrokenPair D J χ, o.diskSign (x := x) (y := b.1) J b.2.1.1 b.2.2.2.1.1 *
      o.diskSign (x := b.1) (y := z) J b.2.2.1.1 b.2.2.2.2.1 = 0 := by
  have := secondCountableTopology_symmetricProduct D
  let := he.comapMetricSpace e
  have hne : ∀ {a c : D.Generator}
      {ψ : WhitneyClass (lowerTorus D) (upperTorus D) a.1 c.1} {μ : ℤ},
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → μ ≠ 0 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) a.1 c.1 ψ,
        ∃ q q', u q ≠ u q' := by
    intro a c ψ μ h h0 u hu
    obtain ⟨-, hw, hψ, -⟩ := hu
    exact GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      a.2 h h0 hw hψ
  have hreg' : ∀ {a c : D.Generator}
      {ψ : WhitneyClass (lowerTorus D) (upperTorus D) a.1 c.1} {μ : ℤ},
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → μ ≠ 0 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) a.1 c.1 ψ,
        IsRegularDisc p J (lowerTorus D) (upperTorus D) a.1 c.1 u := fun {a c _ _} h h0 u hu =>
    hreg a c u (mem_moduliSpace_iff_isDisc.1 hu).1 (hne h h0 u hu)
  obtain ⟨hC, hM⟩ := isOrientingFamily_positiveCoordinates_of_isRegularDisc A he o hp hp' hJ
    (h𝒥 J hJ) hμ (hreg' hμ two_ne_zero)
  choose w₁ hw₁ hO₁ using fun b : BrokenPair D J χ => b.2.2.2.1.2
  choose w₂ hw₂ hO₂ using fun b : BrokenPair D J χ => b.2.2.2.2.2
  have hdiff : Pairwise fun b c =>
      ¬(IsTranslate (w₁ b) (w₁ c) ∧ IsTranslate (w₂ b) (w₂ c)) := fun b c hbc ht => hbc
    (eq_brokenPair_of_isTranslate hw₁ hw₂ hO₁ hO₂ ht)
  have hσ := neg_diskSign_mul_diskSign_eq_one_or (χ := χ) A hp hp' hJ h𝒥 o hreg'
  have hindex : HasDiscIndex A p := hasDiscIndex_of_smooth hp hp' (hasSmoothDiscs A)
  have hsum := finsum_sign_eq_zero_of_gluable_pairs he (hne hμ two_ne_zero) hM
    (y := fun b => b.1.1) (fun b => (hw₁ b).2.1) (fun b => (hw₂ b).2.1)
    (fun b => hne b.2.1.2 one_ne_zero _ (hw₁ b)) (fun b => hne b.2.2.1.2.1 one_ne_zero _ (hw₂ b))
    hdiff
    (fun b => GLUA.isGluable_of_isRegularDisc A (J := ⟨J, hJ⟩) hp hp' hindex
      (fun a c v hv => hasSmoothDiscs A a c ⟨J, hJ⟩ v hv) he b.2.1.2 b.2.2.1.2.1 b.2.2.1.2.2
      (hw₁ b) (hw₂ b) (hreg' b.2.1.2 one_ne_zero _ (hw₁ b))
      (hreg' b.2.2.1.2.1 one_ne_zero _ (hw₂ b)))
    (exists_tendsto_or_isNearBroken_of_chains A hJ he hp hp' hreg hμ hchain hw₁ hw₂ hO₁ hO₂) hC hσ
    (fun b γ hc hi hnear => hend b (w₁ b) (w₂ b) (hO₁ b ▸ IsTranslate.refl _)
      (hO₂ b ▸ IsTranslate.refl _) γ hc hi hnear)
  rwa [finsum_neg_distrib, neg_eq_zero] at hsum

omit [Fact (1 ≤ p)] in
/-- Two classes with discs whose juxtaposition avoids the basepoints avoid them. -/
theorem isWFree_and_of_juxtapose (hJ : A.IsPath J) {y : D.Generator}
    {φ : WhitneyClass (lowerTorus D) (upperTorus D) x.1 y.1}
    {ψ : WhitneyClass (lowerTorus D) (upperTorus D) y.1 z.1}
    {u v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) x.1 y.1 φ)
    (hv : v ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D) y.1 z.1 ψ)
    (hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w (juxtapose φ ψ)) :
    IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w φ ∧
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w ψ := by
  have hboth : ∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ 0 ∧
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) ψ 0 := fun i => by
    have hm := notMem_of_mem_offCurves (D.w_notMem i)
    obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity hm.1 hm.2 φ
    obtain ⟨m, hm'⟩ := CLS.exists_hasClassMultiplicity hm.1 hm.2 ψ
    have hsum : n + m = 0 := DiagramClasses.hasClassMultiplicity_unique hm.1 hm.2
      (isClassMultiplicity_juxtapose (D.w_notMem i) x.2 y.2 z.2 hn hm')
      ((isWFree_iff D.w_notMem).1 hfree i)
    have p₁ : 0 ≤ n :=
      GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu (D.w_notMem i) hn
    have p₂ : 0 ≤ m :=
      GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hv (D.w_notMem i) hm'
    obtain rfl : n = 0 := by omega
    obtain rfl : m = 0 := by omega
    exact ⟨hn, hm'⟩
  exact ⟨(isWFree_iff D.w_notMem).2 fun i => (hboth i).1,
    (isWFree_iff D.w_notMem).2 fun i => (hboth i).2⟩

/-- At a path with regular discs there are finitely many broken pairs over a class that avoids the
basepoints: the multiplicities of their discs are non-negative, so their classes avoid them. -/
theorem finite_brokenPair_of_isWFree (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : A.IsPath J)
    (hreg : ∀ (a b : D.Generator) (u : C(closedBall (0 : ℂ) 1,
        SymmetricProductSpace D.Surface D.d)), IsDisc A ⟨J, hJ⟩ a b u → (∃ q q', u q ≠ u q') →
      IsRegularDisc p J (lowerTorus D) (upperTorus D) a.1 b.1 u)
    (hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w χ) :
    Finite (BrokenPair D J χ) := by
  have := GLUA.finite_brokenPairs_of_transversality (moduli_of_regular hp hp'
    (hasDiscIndex_of_smooth hp hp' (hasSmoothDiscs A)) (hasSmoothDiscs A) (J := ⟨J, hJ⟩) hreg)
    A hJ x z χ
  have hsplit : ∀ t : BrokenPair D J χ, IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w t.2.1.1 ∧
      IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w t.2.2.1.1 := by
    rintro ⟨y, ⟨φ₁, -⟩, ⟨φ₂, -, hj⟩, ⟨O₁, u₁, hu₁, -⟩, O₂, u₂, hu₂, -⟩
    exact isWFree_and_of_juxtapose A hJ hu₁ hu₂ (hj ▸ hfree)
  refine Finite.of_injective (β := GLUB.BrokenPair D J χ) (fun t => ⟨t.1,
    ⟨t.2.1.1, (hsplit t).1, t.2.1.2⟩, ⟨t.2.2.1.1, (hsplit t).2, t.2.2.1.2⟩, t.2.2.2⟩) ?_
  rintro ⟨y, ⟨φ₁, h₁⟩, ⟨φ₂, h₂⟩, O⟩ ⟨y', ⟨φ₁', h₁'⟩, ⟨φ₂', h₂'⟩, O'⟩ h
  cases h
  rfl

/-- **The signed square away from the basepoints.**  At a path with regular discs the products of
the signs of the broken pairs over a class of index two that avoids the basepoints add up to zero,
given the directions of the half lines. -/
theorem finsum_diskSign_mul_diskSign_eq_zero_of_isWFree {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (upperTorus D) (lowerTorus D) e)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (lowerTorus D) (upperTorus D)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : A.IsPath J)
    (hreg : ∀ (a b : D.Generator) (u : C(closedBall (0 : ℂ) 1,
        SymmetricProductSpace D.Surface D.d)), IsDisc A ⟨J, hJ⟩ a b u → (∃ q q', u q ≠ u q') →
      IsRegularDisc p J (lowerTorus D) (upperTorus D) a.1 b.1 u)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 2)
    (hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w χ)
    (hend : letI := T.isClosedEmbedding.isEmbedding.comapMetricSpace e
      ∀ (b : BrokenPair D J χ) (w₁ w₂ : C(closedBall (0 : ℂ) 1,
          SymmetricProductSpace D.Surface D.d)), w₁ ∈ b.2.2.2.1.1 → w₂ ∈ b.2.2.2.2.1 →
        ∀ γ : ℝ → UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D)
          x.1 z.1 χ, ContinuousOn γ (Ioi 0) → InjOn γ (Ioi 0) →
        (∀ ε > 0, ∀ᶠ t in atTop, ∃ u : moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D)
            (upperTorus D) x.1 z.1 χ,
          UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D)
            x.1 z.1 χ u = γ t ∧
          GLUB.IsNearBroken (GLUB.stripCurve e w₁) (GLUB.stripCurve e w₂) ε
            (GLUB.stripCurve e u.1)) →
        ∀ᶠ t in atTop, GLUB.IsDirectedAt
          {c | IsPositiveCoordinate (x := x) (y := z) o J χ c} γ
          (-(o.diskSign (x := x) (y := b.1) J b.2.1.1 b.2.2.2.1.1 *
            o.diskSign (x := b.1) (y := z) J b.2.2.1.1 b.2.2.2.2.1)) t) :
    ∑ᶠ b : BrokenPair D J χ, o.diskSign (x := x) (y := b.1) J b.2.1.1 b.2.2.2.1.1 *
      o.diskSign (x := b.1) (y := z) J b.2.2.1.1 b.2.2.2.2.1 = 0 := by
  have := finite_brokenPair_of_isWFree A hp hp' hJ hreg hfree
  obtain ⟨B, hB⟩ := A.exists_dirichletIntegral_le hJ T.contMDiff x z χ
  exact finsum_diskSign_mul_diskSign_eq_zero A T.isClosedEmbedding.isEmbedding h𝒥 o hp hp' hJ hreg
    hμ (fun u => A.hasChainSubseq hJ T (fun _ => hfree) (fun n => (u n).2) fun n => hB _ (u n).2)
    hend

/-- **The signed square off the diagonal.**  On an admissible diagram with a grading the products
of the signs of the broken pairs over a class of index two between different generators add up to
zero at a path with regular discs, given the directions of the half lines. -/
theorem finsum_diskSign_mul_diskSign_eq_zero_of_ne {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (upperTorus D) (lowerTorus D) e)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (lowerTorus D) (upperTorus D)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : A.IsPath J) (hreg : D.IsMinusRegular p J) (hadm : D.IsAdmissible)
    {M : D.Generator → ℤ}
    (hM : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1) (μ : ℤ)
      (nw : Fin D.k → ℤ), IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
        (∀ i, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w i) φ (nw i)) →
          M x - M y = maslovDifference μ nw)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 2) (hxz : x ≠ z)
    (hend : letI := T.isClosedEmbedding.isEmbedding.comapMetricSpace e
      ∀ (b : BrokenPair D J χ) (w₁ w₂ : C(closedBall (0 : ℂ) 1,
          SymmetricProductSpace D.Surface D.d)), w₁ ∈ b.2.2.2.1.1 → w₂ ∈ b.2.2.2.2.1 →
        ∀ γ : ℝ → UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D)
          x.1 z.1 χ, ContinuousOn γ (Ioi 0) → InjOn γ (Ioi 0) →
        (∀ ε > 0, ∀ᶠ t in atTop, ∃ u : moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D)
            (upperTorus D) x.1 z.1 χ,
          UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin D.d → ℂ) J (lowerTorus D) (upperTorus D)
            x.1 z.1 χ u = γ t ∧
          GLUB.IsNearBroken (GLUB.stripCurve e w₁) (GLUB.stripCurve e w₂) ε
            (GLUB.stripCurve e u.1)) →
        ∀ᶠ t in atTop, GLUB.IsDirectedAt
          {c | IsPositiveCoordinate (x := x) (y := z) o J χ c} γ
          (-(o.diskSign (x := x) (y := b.1) J b.2.1.1 b.2.2.2.1.1 *
            o.diskSign (x := b.1) (y := z) J b.2.2.1.1 b.2.2.2.2.1)) t) :
    ∑ᶠ b : BrokenPair D J χ, o.diskSign (x := x) (y := b.1) J b.2.1.1 b.2.2.2.1.1 *
      o.diskSign (x := b.1) (y := z) J b.2.2.1.1 b.2.2.2.2.1 = 0 := by
  have := MinusDifferential.finite_brokenPair
    (A.finite_indexOneDiscs_of_sum hp hp' hJ hreg hadm hM) χ
  have hreg' := fun a b u hu hne =>
    A.isRegularDisc_of_isMinusRegular (x := a) (y := b) (u := u) hJ hreg hu hne
  have hTR := AnalyticData.moduli_of_isMinusRegular hp hp'
    (hasDiscIndex_of_smooth hp hp' (hasSmoothDiscs A)) hJ hreg
  obtain ⟨B, hB⟩ := A.exists_dirichletIntegral_le hJ T.contMDiff x z χ
  refine finsum_diskSign_mul_diskSign_eq_zero A T.isClosedEmbedding.isEmbedding h𝒥 o hp hp' hJ
    hreg' hμ (fun u => ?_) hend
  exact A.hasChainSubseq_of_index_sum hJ T
    (fun a b _ _ hv hne _ hν => GLUA.one_le_index_of_transversality hTR a.2 b.2 hv hne hν)
    (fun n => (u n).2) (fun _ => hμ) (fun n => hB _ (u n).2) hM (Or.inr ⟨rfl, hxz⟩)

end FarFloer.Signs
