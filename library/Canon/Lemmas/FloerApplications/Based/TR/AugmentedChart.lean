/-
Lemmas on holomorphic discs for diagrams without a count of circles.
-/
import Canon.Lemmas.FloerApplications.Based.TR.DiagramSetting
import Canon.Lemmas.FloerAnalysis.TR.AugmentedChart

/-!
# The parametrised equation at a disc, for based diagrams

The results of
`Canon.Lemmas.FloerAnalysis.TR.AugmentedChart`
that concern the diagram, for a
`FarFloer.Based.BasedDiagram`, whose circles need not be `genus + k - 1` in number.
-/

open MeasureTheory Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal
open HeegaardFloer (strip)

noncomputable section

namespace FarFloer.Based.TR

open FloerAnalysis
open FloerAnalysis.TR

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P} {ρ R : ℝ}
  {a : LeadCoeff d P} {b : ZeroCoeff d P} {ξ : StripSections d p}

section Diagram

variable {D : BasedDiagram} {A : AnalyticData D}

open HeegaardFloer.PathCoefficients (coefficients)

/-- At a non-constant disc finitely many directions, zero at the times in a closed set without
`1 / 2`, complete the range of the linearisation. -/
theorem exists_directions_span {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {x y : D.Generator}
    {J : A.PathsOf} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsDisc A J x y u) (hne : ∃ z z', u z ≠ u z')
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (hΦ : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {ξ : StripSections D.d p} (hsec : IsSectionOf Φ ρ ξ u)
    (hfred : (linearisation Φ J.1 ξ).IsFredholm) {S : Set ℝ} (hS : IsClosed S)
    (hhalf : (1 / 2 : ℝ) ∉ S) :
    ∃ (n : ℕ) (Y : Fin n → HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d)),
      (∀ i, A.IsDirection (Y i) ∧ ∀ s ∈ S, ∀ q, Y i s q = 0) ∧
      ∃ hm : ∀ i, MemLp (chartPerturbation Φ J.1 (Y i) (stripForm u) (CR.rep ξ)) p
          (volume.restrict strip),
        ∀ η, ∃ ξ', ∃ c : Fin n → ℝ,
          linearisation Φ J.1 ξ ξ' + ∑ i, c i • (hm i).toLp _ = η := by
  have hs : IsOpenStripSolution J.1 (stripForm u) x.1 y.1 :=
    IsOpenStripSolution.of_isHolomorphicDisk J.2.1 hu.1 hu.2
  have hξ : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip := contDiffOn_rep hΦ hsec hs.smooth
  obtain ⟨r, hr, hb⟩ := hsec.1
  have hρ : ∀ q ∈ openStrip, CR.rep ξ q ∈ ball (0 : Fin D.d → ℂ) ρ := fun q _ =>
    mem_ball_zero_iff.2 ((hb q).trans_lt hr)
  have hV : ∀ q ∈ openStrip, (q, CR.rep ξ q) ∈ V := fun q hq =>
    hΦ.rep_mem_source hsec (openStrip_subset_strip hq)
  have hΦs : ∀ q ∈ openStrip, ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin D.d → ℂ)) 𝓘(ℝ, Fin D.d → ℂ) ∞ Φ
      (q, CR.rep ξ q) := fun q hq =>
    hΦ.contMDiffOn.contMDiffAt (hΦ.isOpen_source.mem_nhds (hV q hq))
  have huq : ∀ q ∈ openStrip, Φ (q, CR.rep ξ q) = stripForm u q := fun q hq =>
    (hsec.2 q (openStrip_subset_strip hq)).symm
  have hnc : ∃ q ∈ openStrip, stripForm u q ≠ x.1 := by
    refine IsOpenStripSolution.exists_ne_of_nonconstant ?_
    obtain ⟨z, z', h⟩ := hne
    by_cases hz : u z = x.1
    · exact ⟨z', fun h' => h (hz.trans h'.symm)⟩
    · exact ⟨z, hz⟩
  set C : Set (SymmetricProductSpace D.Surface D.d) := closure A.nearDiagonal
  have hxC : x.1 ∉ C := fun h => disjoint_left.1 A.disjoint_closure h (Or.inl x.2.1)
  have hoff : ∃ q ∈ openStrip, q.1 ∉ S ∧ stripForm u q ∉ C := by
    obtain ⟨T, hT⟩ := hs.bot Cᶜ (isClosed_closure.isOpen_compl.mem_nhds hxC)
    exact ⟨(1 / 2, -T), ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩, hhalf,
      hT _ ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩ (by simp)⟩
  -- the equation of the path alone
  set P₀ := EuclideanSpace ℝ (Fin 0)
  have hab := isStripCoeff_const hΦ P₀ J
  have hdom : ((0 : P₀), ξ) ∈ stripDomain (d := D.d) (p := p) (univ : Set P₀) ρ :=
    ⟨mem_univ _, r, hr, hb⟩
  obtain ⟨B, hB, hker⟩ := exists_testOperator hp' hab (mem_univ _) hξ hρ
    fun w => fderiv_stripMap_ae hp hp' hab hdom w
  have hlead : ContDiffOn ℝ 1
      (fun q => chartLead Φ (fun _ : P₀ => J.1) q (0, CR.rep ξ q)) openStrip :=
    (hab.contDiffOn_lead.comp (contDiffOn_id.prodMk (contDiffOn_const.prodMk hξ))
      fun q hq => ⟨openStrip_subset_strip hq, mem_univ _, hρ q hq⟩).of_le (by simp)
  obtain ⟨n, Y, hYs, hYC, hm, hspan⟩ := exists_finite_perturbations hs hnc hΦs
    (fun q hq => hΦ.isInvertible _ (hV q hq)) huq hξ.continuousOn isClosed_closure hS hoff
    hfred.isClosed_range hfred.finite_coker fun l hl hpert =>
      eq_zero_of_cokernel hp.le hp' hlead
        (fun q hq v => hab.sq_lead q (openStrip_subset_strip hq) ((0 : P₀), CR.rep ξ q)
          ⟨mem_univ _, hρ q hq⟩ v) hB
        (fun f hf hc hts hm => hl _ (hker f hf hc hts hm)) hpert
  refine ⟨n, Y, fun i => ⟨⟨hYs i, fun s q hq => hYC i s q (.inr (subset_closure hq))⟩,
    fun s hs q => hYC i s q (.inl hs)⟩, hm, fun η => ?_⟩
  obtain ⟨g, ⟨ξ', hξ'⟩, c, hc⟩ := hspan η
  exact ⟨ξ', c, by rw [← hc, ← hξ']; rfl⟩

/-- The parametrised equation of a family of paths is onto when, with the linearisation at the
path, the perturbation terms of some of its directions span. -/
theorem surjective_fderiv_family {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {x y : D.Generator} {J : A.PathsOf}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} (hu : IsDisc A J x y u)
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (hΦ : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {ξ : StripSections D.d p} (hsec : IsSectionOf Φ ρ ξ u) {n m : ℕ}
    {Y : Fin n → HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)}
    {Y' : Fin m → HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)} (hY' : ∀ i, ∃ j, Y' j = Y i)
    (hm : ∀ i, MemLp (chartPerturbation Φ J.1 (Y i) (stripForm u) (CR.rep ξ)) p
      (volume.restrict strip))
    (hspan : ∀ η, ∃ ξ', ∃ c : Fin n → ℝ,
      linearisation Φ J.1 ξ ξ' + ∑ i, c i • (hm i).toLp _ = η)
    {U : Set (EuclideanSpace ℝ (Fin m))} {F : EuclideanSpace ℝ (Fin m) → A.PathsOf} (hU : IsOpen U)
    (h0 : 0 ∈ U) (hF0 : F 0 = J)
    (hsm : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
      (fun b : EuclideanSpace ℝ (Fin m) × (ℝ × (Fin D.d → ℂ)) =>
        coefficients (F b.1).1 x₀ b.2)
      (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)))
    (hder : ∀ (x₀ : SymmetricProductSpace D.Surface D.d) (q : ℝ × (Fin D.d → ℂ)),
      q ∈ Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target →
      ∀ a : EuclideanSpace ℝ (Fin m),
        HasDerivAt (fun r : ℝ => coefficients (F (r • a)).1 x₀ q)
          (∑ i, a i • ((coefficients (Y' i) x₀ q).comp (coefficients J.1 x₀ q) -
            (coefficients J.1 x₀ q).comp (coefficients (Y' i) x₀ q))) 0) :
    Function.Surjective (fderiv ℝ
      (stripMap (p := p) (chartLead Φ fun c => (F c).1) (chartZero Φ fun c => (F c).1))
        (0, ξ)) := by
  have hs : IsOpenStripSolution J.1 (stripForm u) x.1 y.1 :=
    IsOpenStripSolution.of_isHolomorphicDisk J.2.1 hu.1 hu.2
  have hξ : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip := contDiffOn_rep hΦ hsec hs.smooth
  obtain ⟨r, hr, hb⟩ := hsec.1
  have hρ : ∀ q ∈ openStrip, CR.rep ξ q ∈ ball (0 : Fin D.d → ℂ) ρ := fun q _ =>
    mem_ball_zero_iff.2 ((hb q).trans_lt hr)
  have hV : ∀ q ∈ openStrip, (q, CR.rep ξ q) ∈ V := fun q hq =>
    hΦ.rep_mem_source hsec (openStrip_subset_strip hq)
  have hΦs : ∀ q ∈ openStrip, ContMDiffAt 𝓘(ℝ, (ℝ × ℝ) × (Fin D.d → ℂ)) 𝓘(ℝ, Fin D.d → ℂ) ∞ Φ
      (q, CR.rep ξ q) := fun q hq =>
    hΦ.contMDiffOn.contMDiffAt (hΦ.isOpen_source.mem_nhds (hV q hq))
  have huq : ∀ q ∈ openStrip, Φ (q, CR.rep ξ q) = stripForm u q := fun q hq =>
    (hsec.2 q (openStrip_subset_strip hq)).symm
  intro η
  set P₀ := EuclideanSpace ℝ (Fin 0)
  have hab := isStripCoeff_const hΦ P₀ J
  have hdom : ((0 : P₀), ξ) ∈ stripDomain (d := D.d) (p := p) (univ : Set P₀) ρ :=
    ⟨mem_univ _, r, hr, hb⟩
  set Jt : EuclideanSpace ℝ (Fin m) → HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
    (SymmetricProductSpace D.Surface D.d) := fun c => (F c).1
  have habF := isStripCoeff_of_paths hΦ hU F hsm
  have hdomF : ((0 : EuclideanSpace ℝ (Fin m)), ξ) ∈ stripDomain (d := D.d) (p := p) U ρ :=
    ⟨h0, r, hr, hb⟩
  set T := fderiv ℝ (stripMap (p := p) (chartLead Φ Jt) (chartZero Φ Jt)) (0, ξ) with hT
  have hdiffF : DifferentiableAt ℝ (stripMap (p := p) (chartLead Φ Jt) (chartZero Φ Jt)) (0, ξ) :=
    ((contDiffOn_stripMap hp hp' habF).contDiffAt
      ((isOpen_stripDomain hp hp' hU ρ).mem_nhds hdomF)).differentiableAt (by simp)
  have hdiff₀ : DifferentiableAt ℝ (stripMap (p := p) (chartLead Φ fun _ : P₀ => Jt 0)
      (chartZero Φ fun _ : P₀ => Jt 0)) ((0 : P₀), ξ) := by
    rw [show Jt 0 = J.1 from congrArg Subtype.val hF0]
    exact ((contDiffOn_stripMap hp hp' hab).contDiffAt
      ((isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds hdom)).differentiableAt (by simp)
  have hslice := fderiv_slice Φ Jt 0 ξ hdiffF hdiff₀
  rw [show Jt 0 = J.1 from congrArg Subtype.val hF0] at hslice
  choose j hj using hY'
  have hcol : ∀ i, T (EuclideanSpace.single (j i) 1, 0) = (hm i).toLp _ := fun i => by
    refine Lp.ext ((fderiv_stripMap_parameter (J := J.1) (Y := Y') (u := stripForm u) habF h0
      (fun q hq a => hder _ _ ⟨Ioo_subset_Icc_self hq.1, mem_extChartAt_target _⟩ a)
      (fun q hq => (hΦs q hq).mdifferentiableAt (by simp)) hξ hρ huq
      (fun w => fderiv_stripMap_ae hp hp' habF hdomF w) _).trans
        (EventuallyEq.trans (Eventually.of_forall fun q => ?_) (hm i).coeFn_toLp.symm))
    simp [ite_smul, hj i]
  obtain ⟨ξ', c, hc⟩ := hspan η
  refine ⟨(∑ i, c i • EuclideanSpace.single (j i) (1 : ℝ), ξ'), ?_⟩
  have hsplit : ((∑ i, c i • EuclideanSpace.single (j i) (1 : ℝ), ξ') :
      EuclideanSpace ℝ (Fin m) × StripSections D.d p) =
      (0, ξ') + ∑ i, c i • (EuclideanSpace.single (j i) (1 : ℝ), (0 : StripSections D.d p)) := by
    simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  rw [hsplit, map_add, map_sum, ← hc]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun i _ => by rw [map_smul, hcol i])
  exact DFunLike.congr_fun hslice ξ'

/-- At a non-constant disc of a nearly symmetric path, a section of a chart family with Fredholm
linearisation, finitely many directions make the parametrised equation onto: the derivative is
onto for every family whose directions contain them.  They can be taken zero at the times in a
given closed set without `1 / 2`. -/
theorem exists_directions {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {x y : D.Generator}
    {J : A.PathsOf} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : IsDisc A J x y u) (hne : ∃ z z', u z ≠ u z')
    {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
    {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
    {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
    {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}
    (hΦ : IsDiscChart (lowerTorus D) (upperTorus D) x.1 y.1 Φ Ψ V W ρ R)
    {ξ : StripSections D.d p} (hsec : IsSectionOf Φ ρ ξ u)
    (hfred : (linearisation Φ J.1 ξ).IsFredholm) {S : Set ℝ} (hS : IsClosed S)
    (hhalf : (1 / 2 : ℝ) ∉ S) :
    ∃ (n : ℕ) (Y : Fin n → HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d)),
      (∀ i, A.IsDirection (Y i) ∧ ∀ s ∈ S, ∀ q, Y i s q = 0) ∧
      ∀ {m : ℕ} (Y' : Fin m → HeegaardFloer.EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
          (SymmetricProductSpace D.Surface D.d)), (∀ i, ∃ j, Y' j = Y i) →
        ∀ (U : Set (EuclideanSpace ℝ (Fin m))) (F : EuclideanSpace ℝ (Fin m) → A.PathsOf),
          IsOpen U → 0 ∈ U → F 0 = J →
          (∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
            (fun b : EuclideanSpace ℝ (Fin m) × (ℝ × (Fin D.d → ℂ)) =>
              coefficients (F b.1).1 x₀ b.2)
            (U ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target))) →
          (∀ (x₀ : SymmetricProductSpace D.Surface D.d) (q : ℝ × (Fin D.d → ℂ)),
            q ∈ Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target →
            ∀ a : EuclideanSpace ℝ (Fin m),
              HasDerivAt (fun r : ℝ => coefficients (F (r • a)).1 x₀ q)
                (∑ i, a i • ((coefficients (Y' i) x₀ q).comp (coefficients J.1 x₀ q) -
                  (coefficients J.1 x₀ q).comp (coefficients (Y' i) x₀ q))) 0) →
          Function.Surjective (fderiv ℝ
            (stripMap (chartLead Φ fun c => (F c).1) (chartZero Φ fun c => (F c).1)) (0, ξ)) := by
  obtain ⟨n, Y, hY, hm, hspan⟩ := exists_directions_span hp hp' hu hne hΦ hsec hfred hS hhalf
  exact ⟨n, Y, hY, fun {m} Y' hY' U F hU h0 hF0 hsm hder =>
    surjective_fderiv_family hp hp' hu hΦ hsec hY' hm hspan hU h0 hF0 hsm hder⟩

end Diagram

end FarFloer.Based.TR
