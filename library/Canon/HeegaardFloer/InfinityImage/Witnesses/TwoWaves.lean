/-
The signed counts of discs on the diagram of the three-sphere with three generators.
-/
import Canon.HeegaardFloer.InfinityImage.Witnesses.TwoArrows
import Canon.HeegaardFloer.RelativeGrading.Sanity
import Canon.Lemmas.FloerTheory.GenusOneExample.Witnesses.BothLenses
import Canon.Lemmas.FloerTheory.GenusOneExample.Witnesses.Vertex
import Canon.Lemmas.HeegaardFloer.DiagramTower
import Canon.Lemmas.HeegaardFloer.SphereRationalHomology
import Canon.Models.FurtherTheory.FloerCount.DiskSigns

/-!
# Signed counts on the two waves

The diagram of the three-sphere with the three generators `a`, `b`, `c` has a lens from `b` to `c`
off the basepoint and one from `b` to `a` that holds the basepoint.  For the complex structure each
has one holomorphic disc up to translation, so over the integers it counts `1` or `-1`, and nothing
else is counted.

## Main results

* `FloerAnalysis.TwoWaves.path_mem_genericPaths`: the complex structure is generic.
* `FloerAnalysis.TwoWaves.exists_integralCoefficients`: the coefficients over the integers.
* `FloerAnalysis.TwoWaves.nonempty_homology_equiv`: `HF⁺` and `HF^∞` of the three-sphere.
* `FloerAnalysis.TwoWaves.pieces`: their parts of a degree.
* `FloerAnalysis.TwoWaves.isTowerBottom_iff`: the bottom of the tower is zero.
-/

open scoped Manifold ContDiff Topology Real Polynomial LaurentPolynomial ENNReal
open Set Metric Complex Filter HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel
open FurtherTheory FurtherTheory.TrefoilDiagram FloerTheory.GenusOneExample

noncomputable section

namespace FloerAnalysis.TwoWaves

/-- The constant path at the complex structure of the torus. -/
def path : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1) :=
  complexStructurePath (d := 1) (SymmetricProductSpace AngleTorus 1)

/-- Each of the two lenses is an embedded bigon. -/
theorem exists_bigonModel_lens {s : ℝ} (hs : |s| = 1) {j : Fin 3} (hj : lens s I = crossing j) :
    ∃ (f : AngleTorus → ℤ) (M : NICE.BigonModel ((Cells.cellPair diagram).circles false)
        ((Cells.cellPair diagram).circles true) (gen 1).1 (gen j).1),
      IsDomain (range ∘ lowerCurve) (range ∘ upperCurve) (lensClass hs hj) f ∧
      (∀ q ∈ (Cells.cellPair diagram).off, q ∈ M.chart.param '' ball 0 1 → f q = 1) ∧
      ∀ q ∈ (Cells.cellPair diagram).off, q ∉ M.chart.param '' closedBall 0 1 → f q = 0 := by
  obtain ⟨f, hf, hf₁, hf₀⟩ := exists_domain_lens hs hj
  obtain ⟨C, hp, hball⟩ := exists_lensChart hs
  have harc : ∀ {ξ : ℂ}, ‖ξ‖ = 1 → 0 ≤ ξ.re → ξ ∈ NICE.arc (-(π / 2)) (π / 2) := fun {ξ} h h' => by
    obtain ⟨t, ht, he⟩ := SineBigon.exists_circlePt_of_re_nonneg
      (z := ⟨ξ, mem_closedBall_zero_iff.2 h.le⟩) h h'
    exact ⟨t, ht, congrArg Subtype.val he⟩
  have harc' : ∀ {ξ : ℂ}, ‖ξ‖ = 1 → ξ.re ≤ 0 →
      ξ ∈ NICE.arc (π / 2) (-(π / 2) + 2 * π) := fun {ξ} h h' => by
    obtain ⟨t, ht, he⟩ := SineBigon.exists_circlePt_of_re_nonpos
      (z := ⟨ξ, mem_closedBall_zero_iff.2 h.le⟩) h h'
    exact ⟨t, by rw [show -(π / 2) + 2 * π = 3 * π / 2 by ring]; exact ht,
      congrArg Subtype.val he⟩
  obtain ⟨M, hM⟩ := NICE.exists_bigonModel (Cells.cellPair diagram) hp (x := (gen 1).1)
    (y := (gen j).1) (gen 1).2 (gen j).2 hf hf₁ hf₀ (t₀ := -(π / 2)) (t₁ := π / 2)
    (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) (R := 0) (by simp)
    (by rw [coe_gen, ← lens_neg_I s, ← coe_circlePt_neg_pi_div_two]
        simp [SymmetricProductSpace.points_mk]
        rfl)
    (by rw [coe_gen, ← hj, ← coe_circlePt_pi_div_two]
        simp [SymmetricProductSpace.points_mk]
        rfl)
    (i := 0) (j := 0)
    (fun ζ ⟨t, ht, h⟩ => h ▸ lens_mem_lower hs (norm_circlePt t)
      (by rw [re_circlePt]; exact cos_nonneg_of_mem ht) 0)
    (fun ζ ⟨t, ht, h⟩ => h ▸ lens_mem_upper hs (norm_circlePt t)
      (by rw [re_circlePt]
          exact cos_nonpos_of_mem (show t ∈ Icc (π / 2) (3 * π / 2) from
            ⟨ht.1, by linarith [ht.2]⟩)) 0)
    (fun ζ _ => eventually_nhdsWithin_of_forall fun ξ hξ h => by
      obtain ⟨h1, h2⟩ := re_nonneg_of_lens_mem_lower hs (k := 0) (mem_closedBall_zero_iff.1 hξ) h
      exact harc h1 h2)
    (fun ζ _ => eventually_nhdsWithin_of_forall fun ξ hξ h => by
      obtain ⟨h1, h2⟩ := re_nonpos_of_lens_mem_upper hs (k := 0) (mem_closedBall_zero_iff.1 hξ) h
      exact harc' h1 h2)
  exact ⟨f, M, hf, fun q hq h => hf₁ q hq (hball ▸ hM ▸ h),
    fun q hq h => hf₀ q hq (hp.image_closedBall ▸ hM ▸ h)⟩

/-- **The complex structure is generic**: the discs that are not constant are those of the two
lenses, and these are regular. -/
theorem path_mem_genericPaths : path ∈ GenericPaths analyticDiagram := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hd : 0 < analyticDiagram.genus + 1 - 1 := Nat.one_pos
  let A := AnalyticBridge.data analyticDiagram hd
  have hI : A.IsPath path := A.isPath_complexStructurePath
  obtain ⟨J₀, hD, -⟩ := analyticDiagram.exists_isNearlySymmetric
  refine ⟨hI, ⟨_, isNeighbourhoodFor, fun _ _ => ⟨hD,
    ComplexStructurePath.isNearlySymmetricPathFor_smul_I hD.2.2.2.1 _⟩⟩, ?_⟩
  have key : ∀ {s : ℝ} (hs : |s| = 1) {j : Fin 3} (hj : lens s I = crossing j)
      (φ : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve)) (gen 1).1
        (gen j).1), ∀ v ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) path (torus (range ∘ lowerCurve))
        (torus (range ∘ upperCurve)) (gen 1).1 (gen j).1 φ,
      TR.IsRegularDisc 3 path (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve)) (gen 1).1
        (gen j).1 v := fun {s} hs {j} hj φ v hv => by
    obtain ⟨f, M, hf, hf₁, hf₀⟩ := exists_bigonModel_lens hs hj
    have h1 := subsingleton_whitneyClass 1 j
    obtain rfl : φ = lensClass hs hj := h1.elim _ _
    exact (FloerCount.exists_eq_singleton_of_bigonModel A hp hp' (x := gen 1) (y := gen j) hf
      (fun ψ _ => h1.elim ψ _) M hf₁ hf₀).2 v hv
  refine isTransverse_of_smoothDiscs (FloerCount.hasSmoothDiscs A) hp hp' ⟨_, hI⟩
    fun x y u hu hne => ?_
  obtain ⟨hw, hol⟩ := hu
  obtain ⟨i, rfl⟩ := gen_bijective.2 x
  obtain ⟨j, rfl⟩ := gen_bijective.2 y
  let φ : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve)) (gen i).1
    (gen j).1 := Quot.mk _ ⟨u, hw⟩
  have hm : u ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) path (torus (range ∘ lowerCurve))
      (torus (range ∘ upperCurve)) (gen i).1 (gen j).1 φ := ⟨hI.1, hw, rfl, hol⟩
  obtain ⟨G, hG⟩ := FloerCount.exists_metric_forall_domain_nonneg_and_energy_le
    (AnalyticBridge.pointed analyticDiagram hd)
  obtain ⟨g, hg, hg0, hc⟩ := (hG A _ hI (gen i) (gen j) φ).1 u hm
  -- the domain is not negative at the two marked points, which leaves the two lenses
  have hwp := mem_offCurves_of_mem_markedPoints (q := wPoint) (Or.inl rfl)
  have hzp := mem_offCurves_of_mem_markedPoints (q := zPoint) (Or.inr (Or.inl rfl))
  have h1 : 0 ≤ (![1, 0, 0] : Fin 3 → ℤ) j - ![1, 0, 0] i :=
    (multiplicity_wPoint_iff φ _).1 ((hg _ hwp _).2 rfl) ▸ hg0 _ hwp
  have h2 : 0 ≤ (![0, 0, 1] : Fin 3 → ℤ) j - ![0, 0, 1] i :=
    (multiplicity_zPoint_iff φ _).1 ((hg _ hzp _).2 rfl) ▸ hg0 _ hzp
  have hcases : i = j ∨ i = 1 ∧ (j = 2 ∨ j = 0) := by
    revert h1 h2
    fin_cases i <;> fin_cases j <;> simp
  obtain rfl | ⟨rfl, rfl | rfl⟩ := hcases
  · have := subsingleton_whitneyClass i i
    have hgg := isDomain_juxtapose (gen i).2 (gen i).2 (gen i).2 hg hg
    rw [Subsingleton.elim (juxtapose φ φ) φ] at hgg
    obtain ⟨z, z', h⟩ := hne
    have h0 : ∀ q ∈ offCurves (range ∘ lowerCurve) (range ∘ upperCurve), g q = 0 := fun q hq =>
      add_eq_left.1 (hgg.eqOn hg hq)
    exact absurd ((hc h0 z).trans (hc h0 z').symm) h
  · exact key (by norm_num) lens_neg_one_I φ u hm
  · exact key (by norm_num) lens_one_I φ u hm

/-- **The signed count of a lens** at the complex structure is `1` or `-1`. -/
theorem finsum_diskSign_lens (or : analyticDiagram.Orientations) {s : ℝ} (hs : |s| = 1) {j : Fin 3}
    (hj : lens s I = crossing j) (hμ : height 1 - height j = 1) :
    ∃ ε : ℤˣ, ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) path (torus (range ∘ lowerCurve))
        (torus (range ∘ upperCurve)) (gen 1).1 (gen j).1 (lensClass hs hj),
      CoherentOrientation.diskSign or (x := gen 1) (y := gen j) path (lensClass hs hj) O = ε := by
  obtain ⟨f, M, hf, hf₁, hf₀⟩ := exists_bigonModel_lens hs hj
  have := subsingleton_whitneyClass 1 j
  rcases FloerCount.finsum_diskSign_eq_one_or_of_bigonModel analyticData (x := gen 1) (y := gen j)
    hf (fun ψ _ => Subsingleton.elim ψ _) ((isMaslovIndex_iff _ _).2 hμ.symm) M hf₁ hf₀
    (fun K hK => hK) or with h | h
  · exact ⟨1, h⟩
  · exact ⟨-1, h⟩

/-- **The coefficients over the integers** at the complex structure: `1` or `-1` from `b` to `c` at
the multiplicity zero and from `b` to `a` at the multiplicity one, and zero otherwise. -/
theorem exists_integralCoefficients (or : analyticDiagram.Orientations) :
    ∃ ε δ : ℤˣ, ∀ (G : Set analyticDiagram.Generator) (i j : Fin 3) (hi : generator i ∈ G)
      (hj : generator j ∈ G) (n : ℤ),
      integralCoefficients or path G ⟨generator i, hi⟩ ⟨generator j, hj⟩ n =
        if i = 1 ∧ j = 2 ∧ n = 0 then (ε : ℤ)
        else if i = 1 ∧ j = 0 ∧ n = 1 then (δ : ℤ) else 0 := by
  obtain ⟨ε, hε⟩ := finsum_diskSign_lens or (s := -1) (by norm_num) lens_neg_one_I rfl
  obtain ⟨δ, hδ⟩ := finsum_diskSign_lens or (s := 1) (by norm_num) lens_one_I rfl
  refine ⟨ε, δ, fun G i j hi hj n => ?_⟩
  have hcount : ∀ φ : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve))
      (gen i).1 (gen j).1, AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk
        (range ∘ lowerCurve) (range ∘ upperCurve) wPoint φ n ↔
      height i - height j = 1 ∧ (![1, 0, 0] : Fin 3 → ℤ) j - ![1, 0, 0] i = n := fun φ =>
    ⟨fun h => ⟨((isMaslovIndex_iff φ 1).1 ((h.1 1).2 rfl)).symm,
      ((multiplicity_wPoint_iff φ n).1 ((h.2 n).2 rfl)).symm⟩,
      fun h => ⟨fun μ => (isMaslovIndex_iff φ μ).trans (by rw [h.1]),
        fun k => (multiplicity_wPoint_iff φ k).trans (by rw [h.2])⟩⟩
  by_cases h : height i - height j = 1 ∧ (![1, 0, 0] : Fin 3 → ℤ) j - ![1, 0, 0] i = n
  · have key : ∀ φ : WhitneyClass (torus (range ∘ lowerCurve)) (torus (range ∘ upperCurve))
        (gen i).1 (gen j).1, integralCoefficients or path G ⟨generator i, hi⟩ ⟨generator j, hj⟩ n =
        ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) path (torus (range ∘ lowerCurve))
          (torus (range ∘ upperCurve)) (gen i).1 (gen j).1 φ,
        CoherentOrientation.diskSign or (x := gen i) (y := gen j) path φ O := fun φ => by
      have := subsingleton_whitneyClass i j
      have hn : ¬ n < 0 := by
        obtain ⟨h1, rfl⟩ := h
        revert h1
        fin_cases i <;> fin_cases j <;> simp [height]
      refine (if_neg hn).trans ((finsum_eq_single _ φ
        fun ψ hψ => absurd (Subsingleton.elim ψ _) hψ).trans (if_pos ((hcount φ).2 h)))
    obtain ⟨h1, rfl⟩ := h
    obtain ⟨rfl, rfl | rfl⟩ : i = 1 ∧ (j = 2 ∨ j = 0) := by
      revert h1
      fin_cases i <;> fin_cases j <;> simp [height]
    · exact (key _).trans (hε.trans (by simp))
    · exact (key _).trans (hδ.trans (by simp))
  · have h0 : integralCoefficients or path G ⟨generator i, hi⟩ ⟨generator j, hj⟩ n = 0 := by
      unfold integralCoefficients integralCoefficients.model
        AnalyticDiagram.integralHomology.count
      split_ifs
      · rfl
      · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun hφ => h ((hcount φ).1 hφ)
    rw [h0, if_neg, if_neg]
    · rintro ⟨rfl, rfl, rfl⟩
      exact h ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl, rfl⟩
      exact h ⟨rfl, rfl⟩

/-- So over the integers the complex has two arrows out of `b`, both units. -/
theorem exists_isTwoArrows (or : analyticDiagram.Orientations) {G : Set analyticDiagram.Generator}
    (hG : ∀ x, x ∈ G) : ∃ ε δ : ℤˣ, TwoArrows.IsTwoArrows (integralCoefficients or path G)
      (fun i => ⟨generator i, hG _⟩) (ε : ℤ) δ := by
  obtain ⟨ε, δ, h⟩ := exists_integralCoefficients or
  exact ⟨ε, δ, ⟨fun _ _ e => generator_bijective.1 (congrArg Subtype.val e), fun x =>
    (generator_bijective.2 x.1).imp fun _ hi => Subtype.ext hi⟩, fun i j n => h G i j _ _ n⟩

/-- In a relative grading without indeterminacy `a`, `b`, `c` have successive degrees. -/
theorem degree_eq {G : Set analyticDiagram.Generator} (hG : ∀ x, x ∈ G)
    {M : analyticDiagram.Generator → ℤ} (hM : analyticDiagram.IsRelativeGrading G M)
    (h0 : analyticDiagram.gradingIndeterminacy G = 0) :
    M (generator 0) = M (generator 1) + 1 ∧ M (generator 1) = M (generator 2) + 1 := by
  have key : ∀ {j : Fin 3} (φ : WhitneyClass (torus (range ∘ lowerCurve))
      (torus (range ∘ upperCurve)) (gen 1).1 (gen j).1), height 1 - height j = 1 →
      M (generator 1) - M (generator j) + 2 * ((![1, 0, 0] : Fin 3 → ℤ) j - ![1, 0, 0] 1) = 1 :=
    fun {j} φ h => GradedTower.sub_eq_of_isRelativeGrading hM h0 ⟨generator 1, hG _⟩
      ⟨generator j, hG _⟩ φ ((isMaslovIndex_iff φ 1).2 h.symm) ((multiplicity_wPoint_iff φ _).2 rfl)
  have h1 := key pointedClass rfl
  have h2 := key freeClass rfl
  simp at h1 h2
  constructor <;> omega

/-- The degrees `1`, `0`, `-1` of `a`, `b`, `c`. -/
def degree (x : analyticDiagram.Generator) : ℤ :=
  ![1, 0, -1] ((Equiv.ofBijective generator generator_bijective).symm x)

/-- The degree of a generator. -/
theorem degree_generator (i : Fin 3) : degree (generator i) = ![1, 0, -1] i :=
  congrArg _ ((Equiv.ofBijective generator generator_bijective).symm_apply_apply i)

/-- They are a relative grading without indeterminacy. -/
theorem isRelativeGrading_degree (G : Set analyticDiagram.Generator) :
    analyticDiagram.IsRelativeGrading G degree ∧ analyticDiagram.gradingIndeterminacy G = 0 := by
  refine And.symm (RelativeGradingSanity.isRelativeGradingModel_iff_exact.1 ?_)
  intro x _ y _ φ μ n hμ hn
  obtain ⟨i, rfl⟩ := generator_bijective.2 x
  obtain ⟨j, rfl⟩ := generator_bijective.2 y
  rw [degree_generator, degree_generator, (isMaslovIndex_iff φ μ).1 hμ,
    (multiplicity_wPoint_iff φ n).1 hn]
  fin_cases i <;> fin_cases j <;> simp [height]

/-- **Every absolute grading lifts the relative one with `a` in degree zero.** -/
theorem exists_isLiftedGrading {deg : DegreeFamily} (hdeg : IsAbsoluteGrading deg)
    (t : Manifold.VectorFieldClass (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :
    ∃ M a, IsLiftedGrading deg analyticDiagram t M a ∧ M (generator 0) + a = 0 := by
  have hd : 0 < analyticDiagram.genus + 1 - 1 := Nat.one_pos
  have hb : wPoint ∈ connectedComponentIn
      (offCurves (range ∘ lowerCurve) (range ∘ upperCurve)) wPoint :=
    mem_connectedComponentIn (mem_offCurves_of_mem_markedPoints (Or.inl rfl))
  obtain ⟨J, hJ, -, hodd⟩ := AnalyticBridge.exists_of_holdsForGenericPath
    (AnalyticBridge.holdsForGenericPath_and_data hd
      (hdeg.sphere analyticDiagram t Nat.one_pos (isAdmissibleFor Flavour.plus t))
      (holdsForGenericPath_odd_lensClass hb (AnalyticBridge.data analyticDiagram hd)))
  have hG : ∀ x, x ∈ analyticDiagram.spinGenerators t := fun x =>
    (Set.ext_iff.1 (spinGenerators_eq_univ t) x).2 trivial
  have H : TwoArrows.IsTwoArrows (fun x y : analyticDiagram.spinGenerators t =>
      levelCount SymmetricProductSpace.mk (range ∘ analyticDiagram.lower)
        (range ∘ analyticDiagram.upper) analyticDiagram.basepoint J
        (x.1 : analyticDiagram.SymProduct) (y.1 : analyticDiagram.SymProduct))
      (fun i => ⟨generator i, hG _⟩) 1
      (levelCount SymmetricProductSpace.mk (range ∘ analyticDiagram.lower)
        (range ∘ analyticDiagram.upper) analyticDiagram.basepoint J
        ((generator 1).1 : analyticDiagram.SymProduct) (generator 0).1 1) := by
    refine ⟨⟨fun _ _ e => generator_bijective.1 (congrArg Subtype.val e), fun x =>
      (generator_bijective.2 x.1).imp fun _ hi => Subtype.ext hi⟩, fun i j n => ?_⟩
    split_ifs with h h'
    · obtain ⟨rfl, rfl, rfl⟩ := h
      exact levelCount_free hodd
    · obtain ⟨rfl, rfl, rfl⟩ := h'
      rfl
    · refine levelCount_eq_zero J ?_
      by_contra hne
      push Not at hne
      revert h h' hne
      fin_cases i <;> fin_cases j <;> simp [height] <;> omega
  have h0 := (isRelativeGrading_degree (analyticDiagram.spinGenerators t)).2
  have hpiece := fun M => RelativeGradingSanity.homologyDegree_of_indeterminacy_eq_zero
    analyticDiagram h0 J Flavour.plus M
  obtain ⟨⟨h, hne, M, a, k, hM, hk, hq⟩, hlow⟩ := hJ
  rw [hpiece] at hk
  obtain ⟨hM₀, hM₂⟩ := degree_eq hG hM.1 h0
  have hleast := H.isLeast_degree (M := fun x => M x.1) hM₀ hM₂ isUnit_one (Q := fun x => x ≠ 0)
    (fun h => one_ne_zero (H.eq_zero_of_smul_firstClass isUnit_one TwoArrows.add_one_mem_plus
      (r := 1) (by rw [h, smul_zero]))) (fun h => h rfl) a
  obtain ⟨k', x, hx, hne', hq'⟩ := hleast.1
  exact ⟨M, a, hM, le_antisymm (hleast.2 ⟨k, h, hk, hne, hq⟩)
    (hlow ⟨x, hne', M, a, k', hM, by rw [hpiece]; exact hx, hq'⟩)⟩

/-- **The bottom over the integers is the degree of `a`**, in every relative grading. -/
theorem isLevelTowerBottom_iff (or : analyticDiagram.Orientations)
    {G : Set analyticDiagram.Generator} (hG : ∀ x, x ∈ G) {M : analyticDiagram.Generator → ℤ}
    (hM : analyticDiagram.IsRelativeGrading G M) (h0 : analyticDiagram.gradingIndeterminacy G = 0)
    (a d : ℚ) : IsLevelTowerBottom (integralCoefficients or path G) (fun x => M x.1) a d ↔
      d = M (generator 0) + a := by
  obtain ⟨ε, δ, H⟩ := exists_isTwoArrows or hG
  obtain ⟨hM₀, hM₂⟩ := degree_eq hG hM h0
  have h1 := H.isLevelTowerBottom_iff (M := fun x : G => M x.1) hM₀ hM₂
  have h2 := h1 ε.isUnit a d
  exact h2

/-- **The bottom is zero** at the complex structure, for every system of orientations. -/
theorem isTowerBottom_iff (hdeg : ∃ deg : DegreeFamily, IsAbsoluteGrading deg)
    (or : analyticDiagram.Orientations)
    (t : Manifold.VectorFieldClass (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (d : ℚ) :
    IsTowerBottom or path t d ↔ d = 0 := by
  have hG : ∀ x, x ∈ analyticDiagram.spinGenerators t := fun x =>
    (Set.ext_iff.1 (spinGenerators_eq_univ t) x).2 trivial
  constructor
  · rintro ⟨-, ⟨deg, hdeg⟩, h⟩
    obtain ⟨M₀, a₀, hM₀, ha⟩ := exists_isLiftedGrading hdeg t
    obtain ⟨M, a, hM, hb⟩ := h deg hdeg
    have h := (isLevelTowerBottom_iff or hG M.2.1 M.2.2 a d).1 hb
    rw [h, ← ha, ← hM.2 _ (hG _), hM₀.2 _ (hG _)]
  · rintro rfl
    refine ⟨⟨isRationalHomologySphere_of_homeomorph_sphere (Homeomorph.refl _), Nat.one_pos,
      isAdmissibleFor _ t, path_mem_genericPaths⟩, hdeg, fun deg hdeg => ?_⟩
    obtain ⟨M₀, a₀, hM₀, ha⟩ := exists_isLiftedGrading hdeg t
    exact ⟨⟨M₀, hM₀.1, (isRelativeGrading_degree _).2⟩, a₀, hM₀,
      (isLevelTowerBottom_iff or hG hM₀.1 (isRelativeGrading_degree _).2 a₀ 0).2 ha.symm⟩

section Homology

variable (or : analyticDiagram.Orientations) {G : Set analyticDiagram.Generator} (hG : ∀ x, x ∈ G)
include hG

/-- **`HF⁺` is the tower** `ℤ[U, U⁻¹] / U ℤ[U]` **and `HF^∞` is** `ℤ[U, U⁻¹]`. -/
theorem nonempty_homology_equiv :
    Nonempty (plusHomology or path G ≃ₗ[ℤ[X]]
      ℤ[T;T⁻¹] ⧸ Submodule.span ℤ[X] {(LaurentPolynomial.T 1 : ℤ[T;T⁻¹])}) ∧
    Nonempty (infinityHomology or path G ≃ₗ[ℤ[X]] ℤ[T;T⁻¹]) := by
  obtain ⟨ε, δ, H⟩ := exists_isTwoArrows or hG
  exact ⟨H.nonempty_plus_equiv ε.isUnit, H.nonempty_infinity_equiv ε.isUnit⟩

/-- Every class of `HF⁺` is in the image of `π`. -/
theorem infinityImage_eq_top : infinityImage or path G = ⊤ := by
  obtain ⟨ε, δ, H⟩ := exists_isTwoArrows or hG
  obtain ⟨hM₀, hM₂⟩ := degree_eq hG (isRelativeGrading_degree G).1 (isRelativeGrading_degree G).2
  exact H.levelInfinityImage_eq_top (M := fun x => degree x.1) hM₀ hM₂ ε.isUnit

variable (M : {M : analyticDiagram.Generator → ℤ // analyticDiagram.IsRelativeGrading G M ∧
  analyticDiagram.gradingIndeterminacy G = 0})

/-- **The parts of a degree**: in `HF⁺` there is one copy of the integers in each degree
`M a + 2 i` with `i ≥ 0` and in `HF^∞` one for every `i`, and nothing else. -/
theorem pieces :
    ((∀ i : ℕ, Nonempty (plusPiece or path G M (M.1 (generator 0) + 2 * i) ≃+ ℤ)) ∧
      ∀ k, (∀ i : ℕ, k ≠ M.1 (generator 0) + 2 * i) → plusPiece or path G M k = ⊥) ∧
    (∀ i : ℤ, Nonempty (infinityPiece or path G M (M.1 (generator 0) + 2 * i) ≃+ ℤ)) ∧
      ∀ k, (∀ i : ℤ, k ≠ M.1 (generator 0) + 2 * i) → infinityPiece or path G M k = ⊥ := by
  obtain ⟨ε, δ, H⟩ := exists_isTwoArrows or hG
  obtain ⟨h₀, h₂⟩ := degree_eq hG M.2.1 M.2.2
  have h := H.pieces (M := fun x => M.1 x.1) h₀ h₂ ε.isUnit
  beta_reduce at h
  exact h

end Homology

end FloerAnalysis.TwoWaves

end
