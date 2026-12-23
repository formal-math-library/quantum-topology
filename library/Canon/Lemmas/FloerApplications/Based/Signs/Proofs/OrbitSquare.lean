/-
Lemmas only: the signs of the broken pairs over a class of index two of a based diagram.
-/
import Canon.Lemmas.FloerApplications.Based.CONT.Proofs.HatRegularComplex
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerApplications.Signs.OrbitCoordinates
import Canon.Lemmas.FloerApplications.Signs.OrbitEnds

/-!
# The signed count of broken pairs on a based diagram

The circles of a based diagram need not be `genus + k - 1` in number, as on a capped balanced
diagram.  At a path regular for the hat complex the orbit space of a class of index two that
avoids the basepoints is oriented by the positive coordinates of a coherent system and breaks only
into pairs of rigid orbits of such classes.  If the half line at each pair runs in the direction of
minus the product of their signs, these products add up to zero (Ozsváth and Szabó, proof of
Theorem 4.1).

## Main results

* `FarFloer.Based.finsum_diskSign_mul_diskSign_eq_zero`: the sum over the broken pairs.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter HeegaardFloer HeegaardFloer.PathCoefficients
open FloerAnalysis
open FarFloer.Based.GLUB (BrokenPair)

noncomputable section

namespace FarFloer.Based

variable {D : BasedDiagram}
  {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {x z : D.Generator} {χ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 z.1}

/-- A broken pair is determined by its middle point and its two orbits. -/
theorem brokenPair_ext {b c : BrokenPair D J χ} (hy : b.1.1 = c.1.1)
    (h₁ : b.2.2.2.1.1 = c.2.2.2.1.1) (h₂ : b.2.2.2.2.1 = c.2.2.2.2.1) : b = c := by
  have hcls : ∀ {a a' : SymmetricProductSpace D.Surface D.d}
      {ψ ψ' : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) a a'}
      {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)},
      O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J _ _ a a' ψ →
      O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J _ _ a a' ψ' → ψ = ψ' := by
    intro a a' ψ ψ' O hO hO'
    obtain ⟨v, hv, rfl⟩ := id hO
    obtain ⟨-, hw, hψ, -⟩ := hv
    obtain ⟨-, hw', hψ', -⟩ :=
      (FloerAnalysis.GLUB.eq_setOf_isTranslate hO' (IsTranslate.refl v)).2
    exact hψ.symm.trans hψ'
  obtain ⟨y, ⟨φ₁, a₁⟩, ⟨φ₂, a₂⟩, ⟨O₁, m₁⟩, ⟨O₂, m₂⟩⟩ := b
  obtain ⟨y', ⟨φ₁', a₁'⟩, ⟨φ₂', a₂'⟩, ⟨O₁', m₁'⟩, ⟨O₂', m₂'⟩⟩ := c
  obtain rfl : y = y' := Subtype.ext hy
  dsimp only at h₁ h₂
  subst h₁ h₂
  obtain rfl := hcls m₁ m₁'
  obtain rfl := hcls m₂ m₂'
  rfl

/-- Broken pairs whose chosen discs are translates of each other are one pair. -/
theorem eq_brokenPair_of_isTranslate
    {w₁ w₂ : BrokenPair D J χ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw₁ : ∀ b, w₁ b ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D) (TR.upperTorus D)
      x.1 b.1.1 b.2.1.1)
    (hO₁ : ∀ b, b.2.2.2.1.1 = {v | IsTranslate (w₁ b) v})
    (hO₂ : ∀ b, b.2.2.2.2.1 = {v | IsTranslate (w₂ b) v}) {b c : BrokenPair D J χ}
    (ht : IsTranslate (w₁ b) (w₁ c) ∧ IsTranslate (w₂ b) (w₂ c)) : b = c := by
  obtain ⟨e₁, m₁⟩ := FloerAnalysis.GLUB.eq_setOf_isTranslate b.2.2.2.1.2
    (show w₁ c ∈ b.2.2.2.1.1 from (Set.ext_iff.1 (hO₁ b) _).2 ht.1)
  obtain ⟨e₂, -⟩ := FloerAnalysis.GLUB.eq_setOf_isTranslate b.2.2.2.2.2
    (show w₂ c ∈ b.2.2.2.2.1 from (Set.ext_iff.1 (hO₂ b) _).2 ht.2)
  refine brokenPair_ext ?_ (e₁.trans (hO₁ c).symm) (e₂.trans (hO₂ c).symm)
  obtain ⟨-, hw, -, -⟩ := m₁
  obtain ⟨-, hw', -, -⟩ := hw₁ c
  exact (hw.2.1 ⟨Complex.I, by simp⟩ rfl).symm.trans (hw'.2.1 _ rfl)

variable (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- At a path regular for the hat complex a class of index two that avoids the basepoints has its
orbit space oriented by the positive coordinates, and charts on the line. -/
theorem isOrientingFamily_positiveCoordinates_of_isHatRegular
    {W : Type*} [MetricSpace W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : Topology.IsEmbedding e)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (o : CoherentOrientation 𝒥 (TR.lowerTorus D) (TR.upperTorus D)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : A.IsPath J) (hJm : J ∈ 𝒥) (hreg : D.IsHatRegular p J)
    (hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w χ)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 2) :
    letI := he.comapMetricSpace e
    FloerAnalysis.GLUB.IsOrientingFamily
        {c | Signs.IsPositiveCoordinate (x := x) (y := z) o J χ c} ∧
      ∀ m, ∃ θ : OpenPartialHomeomorph (UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J
        (TR.lowerTorus D) (TR.upperTorus D) x.1 z.1 χ) ℝ, m ∈ θ.source := by
  let := he.comapMetricSpace e
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori (a := D.lower) (b := D.upper)
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    (fun k => (D.lower_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
    (fun k => (D.upper_isSmoothEmbedding k).contMDiff.comp contMDiff_circleExp)
  have hS : Signs.IsOrbitSetting p F J 0 χ :=
    { two_lt := hp
      ne_top := hp'
      extendsLocally := hF
      straight := isStraightJoining_const A.toNearlySymmetricData hJ 0
      eventually_class := fun _ hu => TR.eventually_class_eq hu
      discs := fun u hu => TR.hasSmoothDiscs A x z ⟨J, hJ⟩ u
        ((TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩)).1 hu).1 }
  refine hS.isOrientingFamily_positiveCoordinates (x := x) (y := z) hJm (fun u hu => ?_)
    fun v => ?_
  · obtain ⟨-, hw, hφ, -⟩ := id hu
    exact GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      x.2 hμ two_ne_zero hw hφ
  obtain ⟨u, hu⟩ := v
  have hr := A.isRegularDisc_of_isMaslovIndex hJ hreg hfree hμ two_ne_zero hu
  have hd := (TR.mem_moduliSpace_iff_isDisc (A := A) (J := ⟨J, hJ⟩)).1 hu
  obtain ⟨hsm, hends⟩ := TR.hasSmoothDiscs A x z ⟨J, hJ⟩ u hd.1
  obtain ⟨Φ₀, Ψ₀, V₀, W₀, ρ₀, R₀, hD₀, ξ₁, hξ₁, -⟩ := id hr
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, r, hrρ, hsmall⟩ :=
    FloerAnalysis.GLUB.exists_small_chart hD₀ hd.1.1 hsm hends hξ₁
  obtain ⟨hsurj, -, hdim⟩ := GLUA.finrank_ker_linearisation_of_isRegularDisc (J := ⟨J, hJ⟩) hp hp'
    (A.hasDiscIndex hp hp') (n := 2) hμ hu hr hc hξ
  have he : fderiv ℝ (Continuation.equation (p := p) Φ fun _ => J) ξ =
      FloerAnalysis.TR.linearisation Φ J ξ :=
    (FloerAnalysis.GLUA.hasFDerivAt_stripMap_slice hp hp'
      (TR.isStripCoeff_const hc (EuclideanSpace ℝ (Fin 0)) (⟨J, hJ⟩ : A.PathsOf))
      ⟨mem_univ _, hξ.1⟩).fderiv
  exact ⟨Φ, Ψ, V, W, ρ, R, r, hc, hrρ, ξ, hξ, hsmall, he ▸ hsurj, he ▸ hdim⟩

/-- At a path regular for the hat complex a sequence in the orbit space of a class of index two
that avoids the basepoints subconverges or breaks at one of the chosen pairs. -/
theorem exists_tendsto_or_isNearBroken_of_chains
    {W : Type*} [MetricSpace W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : Topology.IsEmbedding e) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : A.IsPath J) (hreg : D.IsHatRegular p J)
    (hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w χ)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 2)
    (hchain : ∀ u : ℕ → moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D) (TR.upperTorus D)
        x.1 z.1 χ,
      HasChainSubseq (TR.lowerTorus D) (TR.upperTorus D) e J fun n => (u n).1)
    {w₁ w₂ : BrokenPair D J χ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hw₁ : ∀ b, w₁ b ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D) (TR.upperTorus D)
      x.1 b.1.1 b.2.1.1)
    (hw₂ : ∀ b, w₂ b ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D) (TR.upperTorus D)
      b.1.1 z.1 b.2.2.1.1)
    (hO₁ : ∀ b, b.2.2.2.1.1 = {v | IsTranslate (w₁ b) v})
    (hO₂ : ∀ b, b.2.2.2.2.1 = {v | IsTranslate (w₂ b) v})
    (v : ℕ → moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D) (TR.upperTorus D) x.1 z.1 χ) :
    (∃ m, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (fun n => UnparametrizedModuliSpace.mk
        𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D) (TR.upperTorus D) x.1 z.1 χ (v (k n))) atTop
        (𝓝 m)) ∨
      ∃ b, ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ ε > 0, ∀ᶠ n in atTop,
        FloerAnalysis.GLUB.IsNearBroken (FloerAnalysis.GLUB.stripCurve e (w₁ b))
          (FloerAnalysis.GLUB.stripCurve e (w₂ b)) ε
          (FloerAnalysis.GLUB.stripCurve e (v (k n)).1) := by
  refine (FloerAnalysis.GLUA.exists_tendsto_or_isNearBroken D.isCurveFamily_lower
    D.isCurveFamily_upper D.crosses (fun i => D.w_notMem i) hfree hμ
    (fun a b ψ u hu l n hn =>
      GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu (D.w_notMem l) hn)
    (fun q hq r hr ψ hψ u hu hne ν hν =>
      A.one_le_index_of_isHatRegular hp hp' hJ hreg (x := ⟨q, hq⟩) (y := ⟨r, hr⟩) hψ hu hne hν)
    he (fun u => (hchain u).exists_discs he (u 0).2.1 fun n => (u n).2.2.choose)
    v).imp_right ?_
  rintro ⟨y, hy, ψ₁, ψ₂, hψ₁, hψ₂, u₁, hu₁, u₂, hu₂, k, hk, hnear⟩
  let b : BrokenPair D J χ :=
    ⟨⟨y, hy⟩, ⟨ψ₁, hψ₁⟩, ⟨ψ₂, hψ₂⟩, ⟨_, u₁, hu₁, rfl⟩, ⟨_, u₂, hu₂, rfl⟩⟩
  obtain ⟨τ₁, hτ₁⟩ := FloerAnalysis.GLUB.exists_translate_eq
    (show IsTranslate (w₁ b) u₁ from (Set.ext_iff.1 (hO₁ b) u₁).1 (IsTranslate.refl _))
  obtain ⟨τ₂, hτ₂⟩ := FloerAnalysis.GLUB.exists_translate_eq
    (show IsTranslate (w₂ b) u₂ from (Set.ext_iff.1 (hO₂ b) u₂).1 (IsTranslate.refl _))
  have hsh : ∀ (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)) (τ : ℝ),
      FloerAnalysis.GLUB.stripCurve e (translate τ u) =
        fun s t => FloerAnalysis.GLUB.stripCurve e u s (t + τ) := fun u τ =>
    funext fun s => funext fun t =>
      congrArg e (FloerAnalysis.GLUB.translate_stripPointIn τ u s t)
  refine ⟨b, k, hk, fun ε hε => ?_⟩
  obtain ⟨δ, hδ, hsub⟩ := FloerAnalysis.GLUB.exists_isNearBroken_of_shift
    (FloerAnalysis.GLUB.hasLimits_stripCurve he.continuous (hw₁ b).2.1)
    (FloerAnalysis.GLUB.hasLimits_stripCurve he.continuous (hw₂ b).2.1) τ₁ τ₂ hε
  refine (hnear δ hδ).mono fun n hn => hsub _ ?_
  rw [← hsh, ← hsh, hτ₁, hτ₂]
  exact hn

/-- Minus the product of the signs at a broken pair is `1` or `-1`. -/
theorem neg_diskSign_mul_diskSign_eq_one_or (hp : 2 < p) (hp' : p ≠ ⊤)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (TR.lowerTorus D) (TR.upperTorus D))
    (hJ : A.IsPath J) (hreg : D.IsHatRegular p J) (b : BrokenPair D J χ) :
    -(o.diskSign (x := x) (y := b.1) J b.2.1.1 b.2.2.2.1.1 *
        o.diskSign (x := b.1) (y := z) J b.2.2.1.1 b.2.2.2.2.1) = 1 ∨
      -(o.diskSign (x := x) (y := b.1) J b.2.1.1 b.2.2.2.1.1 *
        o.diskSign (x := b.1) (y := z) J b.2.2.1.1 b.2.2.2.2.1) = -1 := by
  have h₁ := diskSign_eq_one_or_of_isRegularDisc A hp hp' h𝒥 o hJ (x := x) (y := b.1) b.2.1.2.2
    (fun u hu => A.isRegularDisc_of_isMaslovIndex hJ hreg b.2.1.2.1 b.2.1.2.2 one_ne_zero hu)
    b.2.2.2.1.2
  have h₂ := diskSign_eq_one_or_of_isRegularDisc A hp hp' h𝒥 o hJ (x := b.1) (y := z)
    b.2.2.1.2.2.1 (fun u hu => A.isRegularDisc_of_isMaslovIndex hJ hreg b.2.2.1.2.1 b.2.2.1.2.2.1
      one_ne_zero hu) b.2.2.2.2.2
  exact Int.isUnit_iff.1 ((Int.isUnit_iff.2 h₁).mul (Int.isUnit_iff.2 h₂)).neg

/-- **The products of the signs of the broken pairs add up to zero.**  At a path regular for the
hat complex, over a class of index two that avoids the basepoints, if far out the half line at each
pair runs in the direction of minus the product of the signs of its orbits, then these products
add up to zero. -/
theorem finsum_diskSign_mul_diskSign_eq_zero
    {W : Type*} [MetricSpace W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : Topology.IsEmbedding e)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    (h𝒥 : ∀ K, A.IsPath K → K ∈ 𝒥)
    (o : CoherentOrientation 𝒥 (TR.lowerTorus D) (TR.upperTorus D)) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hJ : A.IsPath J) (hreg : D.IsHatRegular p J)
    (hfree : IsWFree (range ∘ D.lower) (range ∘ D.upper) D.w χ)
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 2)
    (hchain : ∀ u : ℕ → moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D) (TR.upperTorus D)
        x.1 z.1 χ,
      HasChainSubseq (TR.lowerTorus D) (TR.upperTorus D) e J fun n => (u n).1)
    (hend : letI := he.comapMetricSpace e
      ∀ (b : BrokenPair D J χ) (w₁ w₂ : C(closedBall (0 : ℂ) 1,
          SymmetricProductSpace D.Surface D.d)), w₁ ∈ b.2.2.2.1.1 → w₂ ∈ b.2.2.2.2.1 →
        ∀ γ : ℝ → UnparametrizedModuliSpace 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D)
          (TR.upperTorus D) x.1 z.1 χ, ContinuousOn γ (Ioi 0) → InjOn γ (Ioi 0) →
        (∀ ε > 0, ∀ᶠ t in atTop, ∃ u : moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D)
            (TR.upperTorus D) x.1 z.1 χ,
          UnparametrizedModuliSpace.mk 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D) (TR.upperTorus D)
            x.1 z.1 χ u = γ t ∧
          FloerAnalysis.GLUB.IsNearBroken (FloerAnalysis.GLUB.stripCurve e w₁)
            (FloerAnalysis.GLUB.stripCurve e w₂) ε (FloerAnalysis.GLUB.stripCurve e u.1)) →
        ∀ᶠ t in atTop, FloerAnalysis.GLUB.IsDirectedAt
          {c | Signs.IsPositiveCoordinate (x := x) (y := z) o J χ c} γ
          (-(o.diskSign (x := x) (y := b.1) J b.2.1.1 b.2.2.2.1.1 *
            o.diskSign (x := b.1) (y := z) J b.2.2.1.1 b.2.2.2.2.1)) t) :
    ∑ᶠ b : BrokenPair D J χ, o.diskSign (x := x) (y := b.1) J b.2.1.1 b.2.2.2.1.1 *
      o.diskSign (x := b.1) (y := z) J b.2.2.1.1 b.2.2.2.2.1 = 0 := by
  have := secondCountableTopology_symmetricProduct D
  have : Finite (BrokenPair D J χ) :=
    GLUA.finite_brokenPairs A.toNearlySymmetricData hJ
      (fun a b M => finite_bounded_classes A hJ a b 1 M)
      (fun _ _ _ hf h => A.finite_unparametrizedModuli_of_isHatRegular hp hp' hJ hreg hf h) x z χ
  let := he.comapMetricSpace e
  have hne : ∀ {a c : D.Generator}
      {ψ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) a.1 c.1} {μ : ℤ},
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ → μ ≠ 0 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D) (TR.upperTorus D) a.1 c.1 ψ,
        ∃ q q', u q ≠ u q' := by
    intro a c ψ μ h h0 u hu
    obtain ⟨-, hw, hψ, -⟩ := hu
    exact GLUA.exists_ne_of_isMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      a.2 h h0 hw hψ
  obtain ⟨hC, hM⟩ := isOrientingFamily_positiveCoordinates_of_isHatRegular (x := x) (z := z)
    (χ := χ) A he o hp hp' hJ
    (h𝒥 J hJ) hreg hfree hμ
  choose w₁ hw₁ hO₁ using fun b : BrokenPair D J χ => b.2.2.2.1.2
  choose w₂ hw₂ hO₂ using fun b : BrokenPair D J χ => b.2.2.2.2.2
  have hr₁ := fun b : BrokenPair D J χ =>
    A.isRegularDisc_of_isMaslovIndex hJ hreg b.2.1.2.1 b.2.1.2.2 one_ne_zero (hw₁ b)
  have hr₂ := fun b : BrokenPair D J χ =>
    A.isRegularDisc_of_isMaslovIndex hJ hreg b.2.2.1.2.1 b.2.2.1.2.2.1 one_ne_zero (hw₂ b)
  have hdiff : Pairwise fun b c =>
      ¬(IsTranslate (w₁ b) (w₁ c) ∧ IsTranslate (w₂ b) (w₂ c)) := fun b c hbc ht =>
    hbc (eq_brokenPair_of_isTranslate hw₁ hO₁ hO₂ ht)
  have hσ := neg_diskSign_mul_diskSign_eq_one_or (χ := χ) A hp hp' h𝒥 o hJ hreg
  have hsum := Signs.finsum_sign_eq_zero_of_gluable_pairs he (hne hμ two_ne_zero) hM
    (y := fun b => b.1.1) (fun b => (hw₁ b).2.1) (fun b => (hw₂ b).2.1)
    (fun b => hne b.2.1.2.2 one_ne_zero _ (hw₁ b))
    (fun b => hne b.2.2.1.2.2.1 one_ne_zero _ (hw₂ b)) hdiff
    (fun b => GLUA.isGluable_of_isRegularDisc A (J := ⟨J, hJ⟩) hp hp' (A.hasDiscIndex hp hp')
      (fun a c v hv => TR.hasSmoothDiscs A a c ⟨J, hJ⟩ v hv) he b.2.1.2.2 b.2.2.1.2.2.1
      b.2.2.1.2.2.2 (hw₁ b) (hw₂ b) (hr₁ b) (hr₂ b))
    (exists_tendsto_or_isNearBroken_of_chains A he hp hp' hJ hreg hfree hμ hchain hw₁ hw₂ hO₁
      hO₂) hC hσ
    (fun b γ hc hi hnear => hend b (w₁ b) (w₂ b) ((Set.ext_iff.1 (hO₁ b) _).2 (IsTranslate.refl _))
      ((Set.ext_iff.1 (hO₂ b) _).2 (IsTranslate.refl _)) γ hc hi hnear)
  rwa [finsum_neg_distrib, neg_eq_zero] at hsum

end FarFloer.Based
