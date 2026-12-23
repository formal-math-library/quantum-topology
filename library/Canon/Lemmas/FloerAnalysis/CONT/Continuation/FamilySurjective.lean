/-
Moving finitely many parameters makes the equation of a joining family onto at a disc.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.FamilySpace
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.MemberFreePoints
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Moduli
import Canon.Lemmas.FloerAnalysis.CONT.Continuation.Regularity
import Canon.Lemmas.FloerAnalysis.TR.AugmentedChart

/-!
# Finitely many parameters make the equation onto

At a non-constant disc of a member of a space of perturbations of a joining family, moving the
parameter in the place `(k, j)` changes the equation by the bump `h k` times the perturbation term
of the `j`th field.  Near a point of the strip where the disc moves and lies in the set where the
fields span, combinations of these terms take every value, with support as small as wished.  So
functionals that annihilate the linearised equation and all of them vanish, and when that is
Fredholm finitely many places make the parametrised equation onto.

## Main definitions and results

* `FloerAnalysis.Continuation.fieldPerturbation Y h c q j`: the field `Y j` divided by the
  automorphism of the parameters `c` at the point `q`.
* `FloerAnalysis.Continuation.IsPerturbation.fderiv_stripMap_moved`: the columns.
* `FloerAnalysis.Continuation.IsPerturbation.exists_finset_surjective_fderiv`: the places.
-/

open MeasureTheory Set Filter Metric
open scoped Manifold ContDiff Topology ENNReal
open HeegaardFloer (strip EndomorphismPath WhitneyClass)
open HeegaardFloer.PathCoefficients (coefficients coefficients_comp)
open FloerAnalysis.GLUB (fibreDeriv flatPath flatDeriv)

noncomputable section

namespace FloerAnalysis.Continuation

open TR

variable {D : PointedDiagram} {m : ℕ}

/-- The field `Y j` composed with the inverse of the automorphism of the parameters `c` at the
point `q` of the strip. -/
def fieldPerturbation
    (Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (h : ℕ → ℝ × ℝ → ℝ) (c : ℕ → Fin m → ℝ) (q : ℝ × ℝ) (j : Fin m) :
    EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
  fun _ x => (Y j 0 x).comp (conjugator Y (series h c q) x).inverse

/-- On the open strip the derivative of the expression of the equation in a fixed direction,
along the jet of a smooth section, is continuous. -/
theorem continuousOn_fderiv_jetExpr {d : ℕ} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {U : Set P} {ρ R : ℝ} {a : LeadCoeff d P} {b : ZeroCoeff d P} (h : IsStripCoeff U ρ R a b)
    (h0 : (0 : P) ∈ U) {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ContDiffOn ℝ ∞ ξ openStrip)
    (hρ : ∀ q ∈ openStrip, ξ q ∈ ball 0 ρ) (w : P × Jet d) :
    ContinuousOn (fun q => fderiv ℝ (jetExpr a b q)
      (0, (ξ q, fderiv ℝ ξ q (1, 0), fderiv ℝ ξ q (0, 1))) w) openStrip := by
  set O : Set ((ℝ × ℝ) × (P × Jet d)) := openStrip ×ˢ (U ×ˢ (ball 0 ρ ×ˢ univ))
  have hO : IsOpen O := isOpen_openStrip.prod (h.isOpen.prod (isOpen_ball.prod isOpen_univ))
  set G : (ℝ × ℝ) × (P × Jet d) → Fin d → ℂ := fun z => jetExpr a b z.1 z.2
  have hG : ContDiffOn ℝ ∞ G O := contDiffOn_jetExpr h
  set j : ℝ × ℝ → P × Jet d := fun q => (0, (ξ q, fderiv ℝ ξ q (1, 0), fderiv ℝ ξ q (0, 1)))
  have hj : ∀ q ∈ openStrip, (q, j q) ∈ O := fun q hq => ⟨hq, h0, hρ q hq, mem_univ _⟩
  have hjc : ContinuousOn j openStrip := by
    have hd := hξ.continuousOn_fderiv_of_isOpen isOpen_openStrip (by simp)
    exact continuousOn_const.prodMk (hξ.continuousOn.prodMk
      ((hd.clm_apply continuousOn_const).prodMk (hd.clm_apply continuousOn_const)))
  refine ((((hG.continuousOn_fderiv_of_isOpen hO (by simp)).comp
    (continuousOn_id.prodMk hjc) hj).clm_comp (continuousOn_const
      (c := ContinuousLinearMap.inr ℝ (ℝ × ℝ) (P × Jet d)))).clm_apply
      (continuousOn_const (c := w))).congr fun q hq => ?_
  have h1 := ((hG.contDiffAt (hO.mem_nhds (hj q hq))).differentiableAt (by simp)).hasFDerivAt.comp
    (j q) (hasFDerivAt_prodMk_right q (j q))
  exact DFunLike.congr_fun h1.fderiv w

/-- A combination of coordinate vectors picks the values of a function at their indices. -/
theorem sum_single_smul {ι κ M : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] [AddCommGroup M]
    [Module ℝ M] (w : ι → ℝ) (g : ι → κ) (C : κ → M) :
    ∑ j, (∑ i, w i • (Pi.single (g i) (1 : ℝ) : κ → ℝ)) j • C j = ∑ i, w i • C (g i) := by
  simp only [Finset.sum_apply, Pi.smul_apply, Finset.sum_smul]
  rw [Finset.sum_comm]
  simp [Pi.single_apply]

/-- The perturbation term is linear in the field. -/
theorem chartPerturbation_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*}
    [TopologicalSpace X] [ChartedSpace E X] (Φ : (ℝ × ℝ) × E → X)
    (J Y : EndomorphismPath 𝓘(ℝ, E) X) (r : ℝ) (u : ℝ × ℝ → X) (ξ : ℝ × ℝ → E) (q : ℝ × ℝ) :
    chartPerturbation Φ J (fun s x => r • Y s x) u ξ q = r • chartPerturbation Φ J Y u ξ q := by
  simp only [chartPerturbation,
    show flatPath (fun s x => r • Y s x) q.1 (u q) = r • flatPath Y q.1 (u q) from rfl,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_apply, ← smul_sub, map_smul]

variable {A : AnalyticData D}
  {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {T : ℝ} {Y : Fin m → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {δ : ℝ} {h : ℕ → ℝ × ℝ → ℝ} {O : Set (SymmetricProductSpace D.Surface D.d)}
  {Φ : (ℝ × ℝ) × (Fin D.d → ℂ) → SymmetricProductSpace D.Surface D.d}
  {Ψ : (ℝ × ℝ) × SymmetricProductSpace D.Surface D.d → Fin D.d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin D.d → ℂ))}
  {W : Set ((ℝ × ℝ) × SymmetricProductSpace D.Surface D.d)} {ρ R : ℝ}

namespace IsPerturbation

variable (H : IsPerturbation A.toNearlySymmetricData J T Y δ h O) (c : ℕ → Fin m → ℝ)

include H

/-- In a chart family the moved members give coefficients of the strip equation. -/
theorem isStripCoeff_moved {x₁ x₂ : SymmetricProductSpace D.Surface D.d}
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x₁ x₂ Φ Ψ V W ρ R) {n : ℕ}
    (y : Fin n → ℕ × Fin m) :
    IsStripCoeff univ ρ (max (R + 1) T)
      (familyLead Φ fun a : EuclideanSpace ℝ (Fin n) => member J Y h (moved c y a.ofLp))
      (familyZero Φ fun a : EuclideanSpace ℝ (Fin n) => member J Y h (moved c y a.ofLp)) := by
  have hpos : ∀ (c' : ℕ → Fin m → ℝ) (t : ℝ), T ≤ t → member J Y h c' t = member J Y h c' T :=
    fun c' t ht => ((H.member_eq_self c' fun hm => hm.2.not_ge ht).trans (H.eq_top t ht)).trans
      (H.member_eq_self c' fun hm => lt_irrefl T hm.2).symm
  have hneg : ∀ (c' : ℕ → Fin m → ℝ), ∀ t ≤ -T, member J Y h c' t = member J Y h c' (-T) :=
    fun c' t ht => ((H.member_eq_self c' fun hm => hm.1.not_ge ht).trans (H.eq_bot t ht)).trans
      (H.member_eq_self c' fun hm => lt_irrefl (-T) hm.1).symm
  set K : EuclideanSpace ℝ (Fin n) → ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
    (SymmetricProductSpace D.Surface D.d) := fun a => member J Y h (moved c y a.ofLp) with hKdef
  have hK : ∀ a t, A.IsPath (K a t) := fun a t => H.isPath_member (moved c y a.ofLp) t
  have hf : ContDiff ℝ ∞ fun b : (EuclideanSpace ℝ (Fin n) × ℝ) × (ℝ × (Fin D.d → ℂ)) =>
      ((b.1.1.ofLp, b.1.2), b.2) :=
    (((EuclideanSpace.equiv (Fin n) ℝ).contDiff.comp (contDiff_fst.comp contDiff_fst)).prodMk
      (contDiff_snd.comp contDiff_fst)).prodMk contDiff_snd
  have hsm : ∀ x₀ : SymmetricProductSpace D.Surface D.d, ContDiffOn ℝ ∞
      (fun b : (EuclideanSpace ℝ (Fin n) × ℝ) × (ℝ × (Fin D.d → ℂ)) =>
        coefficients (K b.1.1 b.1.2) x₀ b.2)
      ((univ ×ˢ univ) ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)) :=
    fun x₀ => ((H.contDiffOn_member_moved c y x₀).comp hf.contDiffOn
      fun b (hb : b ∈ (univ ×ˢ univ) ×ˢ _) => ⟨mem_univ _, hb.2⟩ :)
  exact isStripCoeff_family hc isOpen_univ K (fun a _ t => (hK a t).1) hsm
    (fun a _ t ht => hpos (moved c y a.ofLp) t ht) (fun a _ t ht => hneg (moved c y a.ofLp) t ht)
    (fun a _ t z hz =>
      TorusChart.exists_straightening_upper A.toNearlySymmetricData (hK a t) hz)
    fun a _ t z hz => TorusChart.exists_straightening_lower A.toNearlySymmetricData (hK a t) hz

/-- At a point of the strip moving the parameters changes the expression of the equation by
combinations of the perturbation terms of the fields. -/
theorem fderiv_jetExpr_moved {x₁ x₂ : SymmetricProductSpace D.Surface D.d}
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x₁ x₂ Φ Ψ V W ρ R) {n : ℕ}
    (y : Fin n → ℕ × Fin m) {u : ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    {ξ : ℝ × ℝ → Fin D.d → ℂ} {q : ℝ × ℝ} (hq : q ∈ openStrip) (hρ : ξ q ∈ ball 0 ρ)
    (hξ : DifferentiableAt ℝ ξ q) (hu : ∀ᶠ q' in 𝓝 q, Φ (q', ξ q') = u q')
    (a : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (jetExpr
        (familyLead Φ fun a : EuclideanSpace ℝ (Fin n) => member J Y h (moved c y a.ofLp))
        (familyZero Φ fun a : EuclideanSpace ℝ (Fin n) => member J Y h (moved c y a.ofLp)) q)
        (0, (ξ q, fderiv ℝ ξ q (1, 0), fderiv ℝ ξ q (0, 1))) (a, 0) =
      ∑ i, (a i * (h (y i).1 q * (1 / (1 + c (y i).1 (y i).2 ^ 2) / 2))) •
        chartPerturbation Φ (member J Y h c q.2) (fieldPerturbation Y h c q (y i).2) u ξ q := by
  classical
  set κ : Fin n → ℝ := fun i => h (y i).1 q * (1 / (1 + c (y i).1 (y i).2 ^ 2) / 2) with hκ
  set x₀ := u q
  set y₀ := extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀ x₀
  have hy : y₀ ∈ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target := mem_extChartAt_target _
  set Cy : Fin m → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) := fun j =>
    coefficients (Y j) x₀ (0, y₀) with hCy
  set Mi : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) :=
    (coefficients (fun _ => conjugator Y (series h c q)) x₀ (0, y₀)).inverse with hMi
  have hfield : ∀ i, coefficients (fun _ x => κ i • fieldPerturbation Y h c q (y i).2 0 x) x₀
      (q.1, y₀) = κ i • (Cy (y i).2).comp Mi := by
    intro i
    have h1 : coefficients (fieldPerturbation Y h c q (y i).2) x₀ (0, y₀) =
        (Cy (y i).2).comp Mi := by
      rw [hCy, hMi, ← coefficients_inverse (A := fun _ => conjugator Y (series h c q))
        (p := ((0 : ℝ), y₀)) hy (H.isInvertible_series c q _)]
      exact coefficients_comp (fun _ => Y (y i).2 0)
        (fun _ x => (conjugator Y (series h c q) x).inverse) x₀ (p := ((0 : ℝ), y₀)) hy
    rw [← h1]
    exact ContinuousLinearMap.ext fun v => (mfderiv 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, Fin D.d → ℂ)
      (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀)
      ((extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).symm y₀)).map_smul (κ i) _
  have hβ := H.bumps.hasDerivAt_series_moved c y a.ofLp q
  have hder := hasDerivAt_coefficients_perturbed (Y := Y) (J := J q.2 q.1) (x₀ := x₀) hβ hy
    (Eventually.of_forall fun r => H.isInvertible_series _ _ _)
  have h1 := hasDerivAt_jetExpr_conjugate (Φ := Φ) (J := member J Y h c q.2)
    (Y := fun i _ x => κ i • fieldPerturbation Y h c q (y i).2 0 x)
    (Jt := fun b : Fin n → ℝ => member J Y h (moved c y b) q.2) (a := a.ofLp) (u := u) (x := q)
    (ξ := ξ) ?_ ((hc.contMDiffOn.contMDiffAt (hc.isOpen_source.mem_nhds (hc.subset_source
      ⟨openStrip_subset_strip hq, hρ⟩))).mdifferentiableAt (by simp)) hξ hu
  · set z : EuclideanSpace ℝ (Fin n) × Jet D.d :=
      (0, (ξ q, fderiv ℝ ξ q (1, 0), fderiv ℝ ξ q (0, 1))) with hz
    have h2 : HasDerivAt (fun r : ℝ => ((r • a, z.2) : EuclideanSpace ℝ (Fin n) × Jet D.d))
        (a, 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).prodMk (hasDerivAt_const (0 : ℝ) z.2)
    have h3 := (differentiableAt_jetExpr (H.isStripCoeff_moved c hc y) hq (z := z)
      (mem_univ _) hρ).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2 (by simp [z])
    refine (h3.unique (h1.congr_of_eventuallyEq (Eventually.of_forall fun r => ?_))).trans ?_
    · simp only [jetExpr, familyLead, familyZero, chartLead, chartZero, z, Function.comp_apply,
        WithLp.ofLp_smul]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul]
      exact congrArg _ (chartPerturbation_smul _ _ (fieldPerturbation Y h c q (y i).2) (κ i) _ _ _)
  · refine (hder.congr_of_eventuallyEq (Eventually.of_forall fun r => rfl)).congr_deriv ?_
    have hb : series h (moved c y ((0 : ℝ) • a.ofLp)) q = series h c q := by
      rw [zero_smul, moved_zero]
    simp only [hb, ← hMi]
    have hP : coefficients (fun _ => perturbed Y (series h c q) (J q.2 q.1)) x₀ (0, y₀) =
        coefficients (member J Y h c q.2) x₀ (q.1, y₀) := rfl
    rw [hP]
    have hsum : ∑ j, (∑ i, (a i * h (y i).1 q * (1 / (1 + c (y i).1 (y i).2 ^ 2) / 2)) •
        (Pi.single (y i).2 (1 : ℝ) : Fin m → ℝ)) j • Cy j = ∑ i, (a i * κ i) • Cy (y i).2 :=
      (sum_single_smul _ (fun i => (y i).2) Cy).trans
        (Finset.sum_congr rfl fun i _ => by rw [hκ, mul_assoc])
    rw [hsum]
    simp only [ContinuousLinearMap.finsetSum_comp, ContinuousLinearMap.comp_finsetSum,
      ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_sub,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show coefficients (fun _ x => κ i • fieldPerturbation Y h c q (y i).2 0 x) (u q)
      (q.1, extChartAt 𝓘(ℝ, Fin D.d → ℂ) (u q) (u q)) = _ from hfield i]
    simp only [ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul]
    rfl

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The columns of the moved family.** -/
theorem fderiv_stripMap_moved {x₁ x₂ : SymmetricProductSpace D.Surface D.d}
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x₁ x₂ Φ Ψ V W ρ R) (hp : 2 < p) (hp' : p ≠ ⊤)
    {n : ℕ} (y : Fin n → ℕ × Fin m) {u : ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
    {ξ : StripSections D.d p} (hξ : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r)
    (hsm : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip)
    (hu : ∀ q ∈ openStrip, Φ (q, CR.rep ξ q) = u q) (a : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (stripMap (p := p)
        (familyLead Φ fun a : EuclideanSpace ℝ (Fin n) => member J Y h (moved c y a.ofLp))
        (familyZero Φ fun a : EuclideanSpace ℝ (Fin n) => member J Y h (moved c y a.ofLp)))
        (0, ξ) (a, 0) =ᵐ[volume.restrict strip] fun q =>
      ∑ i, (a i * (h (y i).1 q * (1 / (1 + c (y i).1 (y i).2 ^ 2) / 2))) •
        chartPerturbation Φ (member J Y h c q.2) (fieldPerturbation Y h c q (y i).2) u
          (CR.rep ξ) q := by
  obtain ⟨r, hr, hb⟩ := hξ
  refine (fderiv_stripMap_ae hp hp' (H.isStripCoeff_moved c hc y)
    (show ((0 : EuclideanSpace ℝ (Fin n)), ξ) ∈ stripDomain univ ρ from
      ⟨mem_univ _, r, hr, hb⟩) (a, 0)).trans ?_
  filter_upwards [jet_ae_eq_fderiv (hsm.of_le (by simp)),
    Lp.coeFn_zero (Jet D.d) p ((volume : Measure (ℝ × ℝ)).restrict strip), ae_mem_openStrip]
    with q e₁ e₂ hq
  rw [e₁, show (CR.jet (0 : StripSections D.d p)) q = 0 from e₂]
  exact H.fderiv_jetExpr_moved c hc y hq (mem_ball_zero_iff.2 ((hb q).trans_lt hr))
    ((hsm.contDiffAt (isOpen_openStrip.mem_nhds hq)).differentiableAt (by simp))
    (eventually_of_mem (isOpen_openStrip.mem_nhds hq) hu) a

/-- A non-constant disc of a member moves, in the part of the strip where the bumps live and
with values where the fields span, on a non-empty open set. -/
theorem exists_isOpen_moving {x₁ x₂ : D.Generator}
    {φ : WhitneyClass (lowerTorus D) (upperTorus D) x₁.1 x₂.1}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ discs (member J Y h c) (lowerTorus D) (upperTorus D) x₁.1 x₂.1 φ)
    (hne : ∃ z z', u z ≠ u z') :
    ∃ U : Set (ℝ × ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ openStrip ∧ ∀ z ∈ U,
      z ∈ univ ×ˢ Ioo (-T) T ∧ stripForm u z ∈ O ∧
        flatDeriv (E := Fin D.d → ℂ) (stripForm u) z (0, 1) ≠ 0 := by
  have hjoin := H.isPathJoining_member c
  obtain ⟨hw, -, hsm, heq⟩ := (mem_discs_iff hjoin).1 hu
  have hsm' : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, Fin D.d → ℂ) ∞ (stripForm u) openStrip := hsm
  have hnc : ∀ a, ∃ q ∈ openStrip, stripForm u q ≠ a := fun a => by
    obtain ⟨z, z', hzz⟩ := hne
    refine IsOpenStripSolution.exists_ne_of_nonconstant ?_
    by_cases hz : u z = a
    · exact ⟨z', fun h' => hzz (hz.trans h'.symm)⟩
    · exact ⟨z, hz⟩
  set S := openStrip ∩ univ ×ˢ Ioo (-T) T ∩ stripForm u ⁻¹' O with hSdef
  have hSo : IsOpen S := (hsm'.continuousOn.mono inter_subset_left).isOpen_inter_preimage
    (isOpen_openStrip.inter (isOpen_univ.prod isOpen_Ioo)) H.isOpen
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ strip := ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
  have hO : stripForm u (0, 0) ∈ O :=
    H.tori_subset (Or.inr (StripDisc.stripForm_mem_of_zero hw 0))
  have hcl : ((0 : ℝ), (0 : ℝ)) ∈ closure openStrip := by
    rw [openStrip, closure_prod_eq, closure_Ioo zero_ne_one, closure_univ]
    exact ⟨left_mem_Icc.2 zero_le_one, mem_univ _⟩
  have := mem_closure_iff_nhdsWithin_neBot.1 hcl
  have e₁ : ∀ᶠ q in 𝓝[openStrip] ((0 : ℝ), (0 : ℝ)), q ∈ univ ×ˢ Ioo (-T) T :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds
      ((isOpen_univ.prod isOpen_Ioo).eventually_mem
        (show ((0 : ℝ), (0 : ℝ)) ∈ univ ×ˢ Ioo (-T) T from
          ⟨mem_univ _, by linarith [H.time_pos], H.time_pos⟩))
  have e₂ : ∀ᶠ q in 𝓝[openStrip] ((0 : ℝ), (0 : ℝ)), stripForm u q ∈ O :=
    (((StripDisc.continuousOn_stripForm u).continuousWithinAt h00).mono
      openStrip_subset_strip).eventually (H.isOpen.eventually_mem hO)
  obtain ⟨q, hq, hqT, hqO⟩ := (eventually_mem_nhdsWithin.and (e₁.and e₂)).exists
  obtain ⟨U, hUS, hUo, hUne, hUmov⟩ := exists_isOpen_flatDeriv_ne_zero hjoin hsm'
    (fun q hq => heq q hq.1) hnc hSo (fun q hq => hq.1.1) ⟨q, ⟨hq, hqT⟩, hqO⟩
  exact ⟨U, hUo, hUne, fun z hz => (hUS hz).1.1,
    fun z hz => ⟨(hUS hz).1.2, (hUS hz).2, hUmov z hz⟩⟩

/-- A bump times the perturbation term of a field is continuous on the open strip. -/
theorem continuousOn_column {x₁ x₂ : SymmetricProductSpace D.Surface D.d}
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x₁ x₂ Φ Ψ V W ρ R)
    {u : ℝ × ℝ → SymmetricProductSpace D.Surface D.d} {ξ : ℝ × ℝ → Fin D.d → ℂ}
    (hsm : ContDiffOn ℝ ∞ ξ openStrip) (hρ : ∀ q ∈ openStrip, ξ q ∈ ball 0 ρ)
    (hu : ∀ q ∈ openStrip, Φ (q, ξ q) = u q) (i : ℕ × Fin m) :
    ContinuousOn (fun q => (h i.1 q * (1 / (1 + c i.1 i.2 ^ 2) / 2)) •
      chartPerturbation Φ (member J Y h c q.2) (fieldPerturbation Y h c q i.2) u ξ q)
      openStrip := by
  refine (continuousOn_fderiv_jetExpr (H.isStripCoeff_moved c hc ![i]) (mem_univ _) hsm hρ
    (EuclideanSpace.single 0 1, 0)).congr fun q hq => ?_
  refine Eq.symm ((H.fderiv_jetExpr_moved c hc ![i] hq (hρ q hq)
    ((hsm.contDiffAt (isOpen_openStrip.mem_nhds hq)).differentiableAt (by simp))
    (eventually_of_mem (isOpen_openStrip.mem_nhds hq) hu) _).trans ?_)
  simp

/-- Where a bump is positive the perturbation term of a field is continuous. -/
theorem continuousAt_chartPerturbation {x₁ x₂ : SymmetricProductSpace D.Surface D.d}
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x₁ x₂ Φ Ψ V W ρ R)
    {u : ℝ × ℝ → SymmetricProductSpace D.Surface D.d} {ξ : ℝ × ℝ → Fin D.d → ℂ}
    (hsm : ContDiffOn ℝ ∞ ξ openStrip) (hρ : ∀ q ∈ openStrip, ξ q ∈ ball 0 ρ)
    (hu : ∀ q ∈ openStrip, Φ (q, ξ q) = u q) {z : ℝ × ℝ} (hz : z ∈ openStrip)
    (hzT : z ∈ univ ×ˢ Ioo (-T) T) (j : Fin m) :
    ContinuousAt (fun q => chartPerturbation Φ (member J Y h c q.2)
      (fieldPerturbation Y h c q j) u ξ q) z := by
  obtain ⟨k, -, hk⟩ := H.bumps.exists_mem z hzT univ univ_mem
  set κ : ℝ := 1 / (1 + c k j ^ 2) / 2
  have hκ : κ ≠ 0 :=
    (div_pos (div_pos one_pos (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))) two_pos).ne'
  have h1 := (H.continuousOn_column c hc hsm hρ hu (k, j)).continuousAt
    (isOpen_openStrip.mem_nhds hz)
  have hb : ContinuousAt (h k) z := (H.bumps.contDiff k).continuous.continuousAt
  have h2 : ContinuousAt (fun q => (h k q * κ)⁻¹) z :=
    (hb.mul continuousAt_const).inv₀ (mul_ne_zero hk.ne' hκ)
  refine (h2.smul h1).congr ?_
  filter_upwards [hb.eventually_ne hk.ne'] with q hq
  exact inv_smul_smul₀ (mul_ne_zero hq hκ) _

omit H in
/-- Where the fields span and the derivative in the time is not zero, the perturbation terms take
every value. -/
theorem exists_sum_chartPerturbation_eq {z : ℝ × ℝ}
    {u : ℝ × ℝ → SymmetricProductSpace D.Surface D.d} {ξ : ℝ × ℝ → Fin D.d → ℂ}
    (hfib : (fibreDeriv Φ (z, ξ z)).IsInvertible)
    (hK : ∀ w, flatPath (member J Y h c z.2) z.1 (u z)
      (flatPath (member J Y h c z.2) z.1 (u z) w) = -w)
    (hinv : (conjugator Y (series h c z) (u z)).IsInvertible)
    (hspan : ∀ L : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ), ∃ α : Fin m → ℝ,
      ∑ i, α i • (Y i 0 (u z) : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ)) = L)
    (ht : flatDeriv (E := Fin D.d → ℂ) u z (0, 1) ≠ 0) (v : Fin D.d → ℂ) :
    ∃ α : Fin m → ℝ, ∑ j, α j • chartPerturbation Φ (member J Y h c z.2)
      (fieldPerturbation Y h c z j) u ξ z = v := by
  set F : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) := fibreDeriv Φ (z, ξ z)
  set K : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) := flatPath (member J Y h c z.2) z.1 (u z)
  set a : Fin D.d → ℂ := flatDeriv (E := Fin D.d → ℂ) u z (0, 1)
  set M : (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) := conjugator Y (series h c z) (u z) with hM
  set Z : Fin m → (Fin D.d → ℂ) →L[ℝ] (Fin D.d → ℂ) := fun j => Y j 0 (u z) with hZ
  obtain ⟨L, hL⟩ := exists_commutator_eq (j := K) hK ht (F v)
  obtain ⟨α, hα⟩ := hspan (L.comp M)
  refine ⟨α, ?_⟩
  have hMi : ∀ b, M (M.inverse b) = b := fun b => hinv.self_apply_inverse b
  have hsum : ∀ b, ∑ j, α j • Z j (M.inverse b) = L b := fun b => by
    have h' : (∑ j, α j • Z j) (M.inverse b) = L (M (M.inverse b)) :=
      DFunLike.congr_fun hα (M.inverse b)
    rw [hMi] at h'
    simpa using h'
  show ∑ j, α j • F.inverse (Z j (M.inverse (K a)) - K (Z j (M.inverse a))) = v
  rw [Finset.sum_congr rfl fun j _ => (map_smul F.inverse (α j) _).symm, ← map_sum,
    Finset.sum_congr rfl fun j _ => smul_sub (α j) _ _, Finset.sum_sub_distrib,
    Finset.sum_congr rfl fun j _ => (map_smul K (α j) (Z j (M.inverse a))).symm, ← map_sum,
    hsum, hsum, hL, hfib.inverse_apply_self]

variable {x₁ x₂ : D.Generator} {φ : WhitneyClass (lowerTorus D) (upperTorus D) x₁.1 x₂.1}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)} {ξ : StripSections D.d p}

omit H in
/-- Equal expressions give equal values of the equation. -/
theorem stripMap_eq_of_jetExpr_eq {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup P'] [NormedSpace ℝ P'] {a : LeadCoeff D.d P} {b : ZeroCoeff D.d P}
    {a' : LeadCoeff D.d P'} {b' : ZeroCoeff D.d P'} {w : P} {w' : P'} (η : StripSections D.d p)
    (hkey : ∀ q z, jetExpr a b q (w, z) = jetExpr a' b' q (w', z)) :
    stripMap (p := p) a b (w, η) = stripMap (p := p) a' b' (w', η) := by
  have hfun : (fun q => jetExpr a b q (w, CR.jet η q)) =
      fun q => jetExpr a' b' q (w', CR.jet η q) :=
    funext fun q => hkey q _
  simp only [stripMap]
  split_ifs with h₁ h₂ h₂
  · exact MemLp.toLp_congr h₁ h₂ (Eventually.of_forall fun q => hkey q _)
  · exact absurd (hfun ▸ h₁) h₂
  · exact absurd (hfun.symm ▸ h₂) h₁
  · rfl

/-- In the section alone the derivative of a moved family is the linearised equation. -/
theorem fderiv_stripMap_moved_section
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x₁.1 x₂.1 Φ Ψ V W ρ R) (hp : 2 < p)
    (hp' : p ≠ ⊤) (hξ : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r) {n : ℕ} (y : Fin n → ℕ × Fin m) :
    (fderiv ℝ (stripMap (p := p)
        (familyLead Φ fun a : EuclideanSpace ℝ (Fin n) => member J Y h (moved c y a.ofLp))
        (familyZero Φ fun a : EuclideanSpace ℝ (Fin n) => member J Y h (moved c y a.ofLp)))
        (0, ξ)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) (StripSections D.d p)) =
      fderiv ℝ (equation Φ (member J Y h c)) ξ := by
  have hdom : ((0 : EuclideanSpace ℝ (Fin n)), ξ) ∈ stripDomain (d := D.d) (p := p) univ ρ :=
    ⟨mem_univ _, hξ⟩
  have h1 := (((contDiffOn_stripMap hp hp' (H.isStripCoeff_moved c hc y)).contDiffAt
    ((isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds hdom)).differentiableAt
      (by simp)).hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right (0 : EuclideanSpace ℝ (Fin n)) ξ)
  refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun η => ?_)).fderiv.symm
  refine stripMap_eq_of_jetExpr_eq η fun q z => ?_
  simp only [jetExpr, familyLead, familyZero, chartLead, chartZero, WithLp.ofLp_zero, moved_zero]

omit H in
/-- A functional that annihilates the range of the linearised equation of a joining family at a
smooth section and bumps of every value near the points of an open set is zero. -/
theorem eq_zero_of_range_of_bumps {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)} {R' : ℝ} (hp : 2 < p) (hp' : p ≠ ⊤)
    (hab : IsStripCoeff univ ρ R' (familyLead Φ fun _ : EuclideanSpace ℝ (Fin 0) => K)
      (familyZero Φ fun _ : EuclideanSpace ℝ (Fin 0) => K))
    (hξ : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip) (hsec : ∃ r < ρ, ∀ q, ‖CR.rep ξ q‖ ≤ r)
    {l : Lp (Fin D.d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ}
    (hl : ∀ g ∈ (fderiv ℝ (equation (p := p) Φ K) ξ).range, l g = 0)
    (hpert : ∃ U : Set (ℝ × ℝ), IsOpen U ∧ U.Nonempty ∧ U ⊆ openStrip ∧ ∀ z ∈ U,
      ∀ v : Fin D.d → ℂ, ∃ w : ℝ × ℝ → Fin D.d → ℂ, ContinuousAt w z ∧ w z = v ∧ ∀ W ∈ 𝓝 z,
        ∃ ρ : ℝ × ℝ → ℝ, (∀ q, 0 ≤ ρ q) ∧ 0 < ρ z ∧ Continuous (fun q => ρ q • w q) ∧
          HasCompactSupport (fun q => ρ q • w q) ∧ tsupport (fun q => ρ q • w q) ⊆ W ∧
          ∀ hm : MemLp (fun q => ρ q • w q) p (volume.restrict strip), l (hm.toLp _) = 0) :
    l = 0 := by
  obtain ⟨r, hr, hb⟩ := hsec
  have hρ : ∀ q ∈ openStrip, CR.rep ξ q ∈ ball (0 : Fin D.d → ℂ) ρ := fun q _ =>
    mem_ball_zero_iff.2 ((hb q).trans_lt hr)
  have hdom : ((0 : EuclideanSpace ℝ (Fin 0)), ξ) ∈
      stripDomain (d := D.d) (p := p) (univ : Set (EuclideanSpace ℝ (Fin 0))) ρ :=
    ⟨mem_univ _, r, hr, hb⟩
  have hd := (((contDiffOn_stripMap hp hp' hab).contDiffAt
    ((isOpen_stripDomain hp hp' isOpen_univ ρ).mem_nhds hdom)).differentiableAt
      (by simp)).hasFDerivAt.comp ξ (hasFDerivAt_prodMk_right _ ξ)
  have hfd : fderiv ℝ (equation (p := p) Φ K) ξ = _ := hd.fderiv
  obtain ⟨B, hB, hker⟩ := exists_testOperator hp' hab (mem_univ _) hξ hρ
    fun w => fderiv_stripMap_ae hp hp' hab hdom w
  have hlead : ContDiffOn ℝ 1 (fun q => familyLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q
      (0, CR.rep ξ q)) openStrip :=
    (hab.contDiffOn_lead.comp (contDiffOn_id.prodMk (contDiffOn_const.prodMk hξ))
      fun q hq => ⟨openStrip_subset_strip hq, mem_univ _, hρ q hq⟩).of_le (by simp)
  have hker' : ∀ f : ℝ × ℝ → Fin D.d → ℂ, ContDiff ℝ 1 f → HasCompactSupport f →
      tsupport f ⊆ openStrip → ∀ hm : MemLp (fun q => fderiv ℝ f q (1, 0) +
        familyLead Φ (fun _ : EuclideanSpace ℝ (Fin 0) => K) q (0, CR.rep ξ q)
          (fderiv ℝ f q (0, 1)) + B q (f q)) p (volume.restrict strip), l (hm.toLp _) = 0 :=
    fun f hf hfc hts hm => by
      obtain ⟨η, hη⟩ := hker f hf hfc hts hm
      exact hl _ ⟨η, (DFunLike.congr_fun hfd η).trans hη⟩
  exact eq_zero_of_cokernel hp.le hp' hlead
    (fun q hq v => hab.sq_lead q (openStrip_subset_strip hq)
      ((0 : EuclideanSpace ℝ (Fin 0)), CR.rep ξ q) ⟨mem_univ _, hρ q hq⟩ v) hB hker' hpert

/-- A functional that annihilates the range of the linearised equation and all the columns is
zero. -/
theorem eq_zero_of_columns (hp : 2 < p) (hp' : p ≠ ⊤)
    (hu : u ∈ discs (member J Y h c) (lowerTorus D) (upperTorus D) x₁.1 x₂.1 φ)
    (hne : ∃ z z', u z ≠ u z')
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x₁.1 x₂.1 Φ Ψ V W ρ R)
    (hsec : IsSectionOf Φ ρ ξ u) {col : ℕ × Fin m → Lp (Fin D.d → ℂ) p (volume.restrict strip)}
    (hcol : ∀ i : ℕ × Fin m, col i =ᵐ[volume.restrict strip] fun q =>
      (h i.1 q * (1 / (1 + c i.1 i.2 ^ 2) / 2)) • chartPerturbation Φ (member J Y h c q.2)
        (fieldPerturbation Y h c q i.2) (stripForm u) (CR.rep ξ) q)
    {l : Lp (Fin D.d → ℂ) p (volume.restrict strip) →L[ℝ] ℝ}
    (hl : ∀ g ∈ (fderiv ℝ (equation (p := p) Φ (member J Y h c)) ξ).range, l g = 0)
    (hlcol : ∀ i, l (col i) = 0) : l = 0 := by
  have hjoin := H.isPathJoining_member c
  obtain ⟨-, -, hsm, -⟩ := (mem_discs_iff hjoin).1 hu
  have hξ : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip := contDiffOn_rep hc hsec hsm
  obtain ⟨r, hr, hb⟩ := hsec.1
  have hρ : ∀ q ∈ openStrip, CR.rep ξ q ∈ ball (0 : Fin D.d → ℂ) ρ := fun q _ =>
    mem_ball_zero_iff.2 ((hb q).trans_lt hr)
  have huq : ∀ q ∈ openStrip, Φ (q, CR.rep ξ q) = stripForm u q := fun q hq =>
    (hsec.2 q (openStrip_subset_strip hq)).symm
  obtain ⟨U, hUo, hUne, hUs, hU⟩ := H.exists_isOpen_moving c hu hne
  refine eq_zero_of_range_of_bumps hp hp' (isStripCoeff_of_joining hjoin (H.isPath_member c) hc) hξ
    hsec.1 hl ⟨U, hUo, hUne, hUs, fun z hz v => ?_⟩
  obtain ⟨hzT, hzO, hzt⟩ := hU z hz
  obtain ⟨α, hα⟩ := exists_sum_chartPerturbation_eq (ξ := CR.rep ξ) c
    (hc.isInvertible _ (hc.rep_mem_source hsec (openStrip_subset_strip (hUs hz))))
    (fun w => (hjoin.isPath z.2).1 z.1 (Ioo_subset_Icc_self (hUs hz).1) _ w)
    (H.isInvertible_series c z _) (H.span _ hzO) hzt v
  set G : Fin m → ℝ × ℝ → Fin D.d → ℂ := fun j q => chartPerturbation Φ (member J Y h c q.2)
    (fieldPerturbation Y h c q j) (stripForm u) (CR.rep ξ) q with hG
  set w : ℝ × ℝ → Fin D.d → ℂ := fun q => ∑ j, α j • G j q with hwdef
  have hGc : ∀ j, ContinuousAt (G j) z := fun j =>
    H.continuousAt_chartPerturbation c hc hξ hρ huq (hUs hz) hzT j
  refine ⟨w, tendsto_finsetSum _ fun j _ => ((hGc j).const_smul (α j)), hα, fun W₁ hW₁ => ?_⟩
  obtain ⟨k, hksub, hkz⟩ := H.bumps.exists_mem z hzT _
    (inter_mem hW₁ (isOpen_openStrip.mem_nhds (hUs hz)))
  set κ : Fin m → ℝ := fun j => 1 / (1 + c k j ^ 2) / 2
  have hκ : ∀ j, κ j ≠ 0 := fun j =>
    (div_pos (div_pos one_pos (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))) two_pos).ne'
  have hrw : ∀ q, h k q • w q = ∑ j, (α j / κ j) • ((h k q * κ j) • G j q) := fun q => by
    rw [hwdef, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_smul, smul_smul]
    congr 1
    field_simp [hκ j]
  have hts : tsupport (fun q => h k q • w q) ⊆ tsupport (h k) := tsupport_smul_subset_left _ _
  refine ⟨h k, H.bumps.nonneg k, hkz, continuous_of_tsupport fun q hq => ?_,
    (H.bumps.hasCompactSupport k).smul_right, hts.trans (hksub.trans inter_subset_left),
    fun hm => ?_⟩
  · have hq' := (hksub (hts hq)).2
    simp only [hrw]
    exact tendsto_finsetSum _ fun j _ =>
      (((H.continuousOn_column c hc hξ hρ huq (k, j)).continuousAt
        (isOpen_openStrip.mem_nhds hq')).tendsto.const_smul (α j / κ j))
  · have htoLp : hm.toLp _ = ∑ j, (α j / κ j) • col (k, j) := by
      refine Lp.ext (hm.coeFn_toLp.trans ((Lp.coeFn_finsetSum _ _).trans ?_).symm)
      have hae := fun j => (Lp.coeFn_smul (α j / κ j) (col (k, j))).trans
        ((hcol (k, j)).const_smul (α j / κ j))
      filter_upwards [ae_all_iff.2 hae] with q hq
      rw [hrw, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => hq j
    rw [htoLp, map_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [map_smul, hlcol, smul_zero]

/-- **Finitely many parameters make the equation onto.**  At a non-constant disc of a member, a
section of a chart family with Fredholm linearised equation, there are finitely many places such
that the derivative in the parameters and the section of every moved family that moves them is
onto. -/
theorem exists_finset_surjective_fderiv (hp : 2 < p) (hp' : p ≠ ⊤)
    (hu : u ∈ discs (member J Y h c) (lowerTorus D) (upperTorus D) x₁.1 x₂.1 φ)
    (hne : ∃ z z', u z ≠ u z')
    (hc : IsDiscChart (lowerTorus D) (upperTorus D) x₁.1 x₂.1 Φ Ψ V W ρ R)
    (hsec : IsSectionOf Φ ρ ξ u)
    (hfred : (fderiv ℝ (equation (p := p) Φ (member J Y h c)) ξ).IsFredholm) :
    ∃ Ys : Finset (ℕ × Fin m), ∀ (n : ℕ) (y : Fin n → ℕ × Fin m), ↑Ys ⊆ range y →
      Function.Surjective (fderiv ℝ (stripMap (p := p)
        (familyLead Φ fun a : EuclideanSpace ℝ (Fin n) => member J Y h (moved c y a.ofLp))
        (familyZero Φ fun a : EuclideanSpace ℝ (Fin n) => member J Y h (moved c y a.ofLp)))
        (0, ξ)) := by
  classical
  obtain ⟨-, -, hsm, -⟩ := (mem_discs_iff (H.isPathJoining_member c)).1 hu
  have hξ : ContDiffOn ℝ ∞ (CR.rep ξ) openStrip := contDiffOn_rep hc hsec hsm
  have huq : ∀ q ∈ openStrip, Φ (q, CR.rep ξ q) = stripForm u q := fun q hq =>
    (hsec.2 q (openStrip_subset_strip hq)).symm
  set col : ℕ × Fin m → Lp (Fin D.d → ℂ) p (volume.restrict strip) := fun i =>
    fderiv ℝ (stripMap (p := p)
      (familyLead Φ fun a : EuclideanSpace ℝ (Fin 1) => member J Y h (moved c ![i] a.ofLp))
      (familyZero Φ fun a : EuclideanSpace ℝ (Fin 1) => member J Y h (moved c ![i] a.ofLp)))
      (0, ξ) (EuclideanSpace.single 0 1, 0)
  have hcol : ∀ i : ℕ × Fin m, col i =ᵐ[volume.restrict strip] fun q =>
      (h i.1 q * (1 / (1 + c i.1 i.2 ^ 2) / 2)) • chartPerturbation Φ (member J Y h c q.2)
        (fieldPerturbation Y h c q i.2) (stripForm u) (CR.rep ξ) q := fun i =>
    (H.fderiv_stripMap_moved c hc hp hp' ![i] hsec.1 hξ huq _).trans
      (Eventually.of_forall fun q => by simp)
  obtain ⟨k, i, hi⟩ := exists_finite_augmentation hfred.isClosed_range hfred.finite_coker col
    fun l hl hlcol => H.eq_zero_of_columns c hp hp' hu hne hc hsec hcol hl hlcol
  refine ⟨Finset.univ.image i, fun n y hy η => ?_⟩
  have hj : ∀ a, ∃ b, y b = i a := fun a =>
    hy (Finset.mem_coe.2 (Finset.mem_image_of_mem i (Finset.mem_univ a)))
  choose b hbi using hj
  set Ty := fderiv ℝ (stripMap (p := p)
    (familyLead Φ fun a : EuclideanSpace ℝ (Fin n) => member J Y h (moved c y a.ofLp))
    (familyZero Φ fun a : EuclideanSpace ℝ (Fin n) => member J Y h (moved c y a.ofLp))) (0, ξ)
    with hTy
  have hcolumn : ∀ a, Ty (EuclideanSpace.single (b a) 1, 0) = col (i a) := fun a =>
    Lp.ext ((H.fderiv_stripMap_moved c hc hp hp' y hsec.1 hξ huq _).trans
      (EventuallyEq.trans (Eventually.of_forall fun q => by simp [← hbi a]) (hcol (i a)).symm))
  obtain ⟨g, ⟨ξ', hξ'⟩, cs, hcs⟩ := hi η
  refine ⟨(∑ a, cs a • EuclideanSpace.single (b a) (1 : ℝ), ξ'), ?_⟩
  have hsplit : ((∑ a, cs a • EuclideanSpace.single (b a) (1 : ℝ), ξ') :
      EuclideanSpace ℝ (Fin n) × StripSections D.d p) =
      (0, ξ') + ∑ a, cs a • (EuclideanSpace.single (b a) (1 : ℝ), (0 : StripSections D.d p)) := by
    simp [Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  rw [hsplit, map_add, map_sum, ← hcs]
  refine congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun a _ => by rw [map_smul, hcolumn a])
  rw [← hξ']
  exact DFunLike.congr_fun (H.fderiv_stripMap_moved_section c hc hp hp' hsec.1 y) ξ'

end IsPerturbation

end FloerAnalysis.Continuation
