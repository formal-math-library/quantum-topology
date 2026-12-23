/-
Zeros of a model for the structures near that of the reference.
-/
import Canon.Lemmas.BorderedFloer.Strips.Nonlinear.ZeroPerturbation
import Canon.Lemmas.BorderedFloer.Strips.Transversality.LocalPieces
import Canon.Lemmas.BorderedFloer.Strips.Transversality.ModelDirections
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Zeros for all split structures

The split structures run through one smooth family: constant on disjoint balls of a space with a
coordinate for every structure.  The model with this family has as equations those of every
structure, so its zeros near the curve, for structures near that of the reference, are
perturbations of the curve and are curves.

## Main definitions

* `BorderedFloer.Strips.CurveModel.SolvesPathEquations`: the equations of a path hold.

## Main results

* `BorderedFloer.Strips.exists_family_of_structures`: the family.
* `BorderedFloer.Strips.CurveModel.exists_isPerturbation_path`: converging zeros of converging
  structures are perturbations.
* `BorderedFloer.Strips.CurveModel.eventually_isCurve_path`: nearby zeros are curves.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover
open PathCoefficients BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Strips

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}

/-- A smooth family through all structures split over a set. -/
theorem exists_family_of_structures {V : Set H.Surface} (K₀ : H.structuresSplitOver V) :
    ∃ (Q : Type) (_ : NormedAddCommGroup Q) (_ : NormedSpace ℝ Q)
      (Jt : Q → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (U : Set Q) (q₀ : Q),
      IsOpen U ∧ q₀ ∈ U ∧ Jt q₀ = K₀.1 ∧ (∀ q ∈ U, Jt q ∈ H.structuresSplitOver V) ∧
      (∀ x₀, ContDiffOn ℝ ∞ (fun q : Q × (ℝ × ℂ) => coefficients (Jt q.1) x₀ q.2)
        (U ×ˢ PathSpace.chartDomain ℂ x₀)) ∧
      ∀ K : H.structuresSplitOver V, ∃ q ∈ U, Jt q = K.1 := by
  classical
  let Q := lp (fun _ : H.structuresSplitOver V => ℝ) ∞
  let e : H.structuresSplitOver V → Q := fun K => lp.single ∞ K 1
  have happ : ∀ (K : H.structuresSplitOver V) (q : Q), q ∈ ball (e K) (1 / 4) →
      1 / 2 < q K ∧ ∀ K', K' ≠ K → q K' < 1 / 2 := fun K q hq => by
    have h : ∀ K', |q K' - e K K'| < 1 / 4 := fun K' => by
      refine lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 hq)
      simpa using lp.norm_apply_le_norm ENNReal.top_ne_zero (q - e K) K'
    refine ⟨?_, fun K' hne => ?_⟩
    · have := (abs_lt.1 (h K)).1
      simp only [e, lp.single_apply_self] at this
      linarith
    · have := (abs_lt.1 (h K')).2
      simp only [e, lp.single_apply_ne _ _ _ hne] at this
      linarith
  let Jt : Q → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface := fun q =>
    if h : ∃ K, q ∈ ball (e K) (1 / 4) then h.choose.1 else K₀.1
  have hJt : ∀ K, ∀ q ∈ ball (e K) (1 / 4), Jt q = K.1 := fun K q hq => by
    have h : ∃ K, q ∈ ball (e K) (1 / 4) := ⟨K, hq⟩
    have hK : h.choose = K := by_contra fun hne =>
      ((happ K q hq).2 _ hne).not_gt (happ _ q h.choose_spec).1
    simp only [Jt, dif_pos h, hK]
  have hmem : ∀ K, e K ∈ ball (e K) (1 / 4) := fun K => mem_ball_self (by norm_num)
  refine ⟨Q, inferInstance, inferInstance, Jt, ⋃ K, ball (e K) (1 / 4), e K₀,
    isOpen_iUnion fun _ => isOpen_ball, mem_iUnion.2 ⟨K₀, hmem K₀⟩, hJt _ _ (hmem K₀),
    fun q hq => ?_, fun x₀ => contDiffOn_of_locally_contDiffOn fun q hq => ?_,
    fun K => ⟨e K, mem_iUnion.2 ⟨K, hmem K⟩, hJt _ _ (hmem K)⟩⟩
  · obtain ⟨K, hK⟩ := mem_iUnion.1 hq
    exact hJt K q hK ▸ K.2
  · obtain ⟨K, hK⟩ := mem_iUnion.1 hq.1
    refine ⟨ball (e K) (1 / 4) ×ˢ univ, isOpen_ball.prod isOpen_univ, ⟨hK, mem_univ _⟩, ?_⟩
    exact ((contDiffOn_coefficients_structure K x₀).comp contDiffOn_snd fun a ha => ha.1.2).congr
      fun a ha => by rw [hJt K a.1 ha.2.1]; rfl

namespace CurveModel

variable {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ)
  [BorderedRiemannSurface X] [CompactSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))

/-- In every chart the equation of the path `K` holds almost everywhere where the cut-off function
is not zero. -/
def SolvesPathEquations (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface)
    (z : M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p)) : Prop :=
  ∀ i, ∀ᵐ x ∂volume.restrict strip, Complex.equivRealProdCLM.symm x ∈ (M.cover.chart i).target →
    M.cover.psi i (chartPoint (M.cover.chart i) x) ≠ 0 →
    TR.jetExpr (M.pathLead K i) (M.pathZero K i) x
      (z.1, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p z.2 i) x) = 0

/-- The equations of the model are those of its paths. -/
theorem solvesEquations_iff
    (z : (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p)) :
    M.SolvesEquations hv hbd z ↔ M.SolvesPathEquations hv hbd (J z.1.1) (z.1.2, z.2) :=
  forall_congr' fun i => by rw [M.lead_eq_pathLead, M.zero_eq_pathZero]; rfl

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- The coefficients of a path do not see the family, given the path of the reference. -/
theorem pathLead_withFamily {P' : Type} [NormedAddCommGroup P'] [NormedSpace ℝ P']
    {J' : P' → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U' : Set P'} {p' : P'}
    (hJ' : ∀ x₀, ContDiffOn ℝ ∞ (fun q : P' × (ℝ × ℂ) => coefficients (J' q.1) x₀ q.2)
      (U' ×ˢ PathSpace.chartDomain ℂ x₀))
    (hU' : IsOpen U') (hp' : p' ∈ U') (hsplit : ∀ q ∈ U', J' q ∈ H.structuresSplitOver V)
    (h0 : J' p' = J p₀) (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) (i : Fin M.cover.size) :
    (M.withFamily hJ' hU' hp' hsplit).pathLead K i = M.pathLead K i ∧
      (M.withFamily hJ' hU' hp' hsplit).pathZero K i = M.pathZero K i := by
  refine ⟨funext fun x => funext fun z => ?_, rfl⟩
  simp only [pathLead, withFamily, h0]
  rfl

/-- **Converging zeros of converging structures are perturbations** of the curve, near east
infinity the curve times the exponential of something small. -/
theorem exists_isPerturbation_path (hE : E ⊆ (𝓡∂ 2).boundary X) (hdisj : Disjoint (Pm ∪ Pp) E)
    (hV : V ∈ 𝓝 H.puncture) (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ} (hδ : M.IsChangeRadius δ)
    (hc : c < δ) {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) (K : ℕ → H.structuresSplitOver V)
    (z : ℕ → M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p))
    (hK : Tendsto (fun n => (K n).1) atTop (𝓝 (J p₀))) (hz : Tendsto z atTop (𝓝 (0, η₀)))
    (hzero : ∀ n, M.SolvesPathEquations hv hbd (K n).1 (z n)) :
        ∃ N, IsPerturbation H M.data V (J p₀) u Pm Pp (fun _ => E) (fun n => (K (n + N)).1)
            (fun n => (z (n + N)).1) (fun n => M.curve (z (n + N)).2) ∧
          IsExpNear H E u (fun n => M.curve (z (n + N)).2) := by
  obtain ⟨Q, _, _, Jt, U, q₀, hU, hq₀, hJ0, hsplit, hsm, hall⟩ :=
    exists_family_of_structures ⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩
  let M' := M.withFamily hsm hU hq₀ hsplit
  have hδ' : M'.IsChangeRadius δ := ⟨hδ.pos, hδ.le_radius, hδ.point_change⟩
  choose q hqU hqK using fun n => hall (K n)
  obtain ⟨N, hN, hexp⟩ := M'.exists_isPerturbation hv hbd hE hdisj hV hp hp' hδ' hc
    (η₀ := η₀) hη₀ hu (fun n => ((q n, (z n).1), (z n).2))
    (.of_forall hqU) hz (by simpa only [hqK, hJ0] using hK) fun n => by
      refine (M'.solvesEquations_iff hv hbd _).2 fun i => ?_
      obtain ⟨h1, h2⟩ := M.pathLead_withFamily hsm hU hq₀ hsplit hJ0 (K n).1 i
      show ∀ᵐ x ∂volume.restrict strip, _ → _ →
        TR.jetExpr (M'.pathLead (Jt (q n)) i) (M'.pathZero (Jt (q n)) i) x _ = 0
      rw [hqK n, h1, h2]
      exact hzero n i
  simp only [hqK, hJ0] at hN
  exact ⟨N, hN, hexp⟩

include hbd in
/-- **Nearby zeros are curves**, for all structures near that of the reference. -/
theorem eventually_isCurve_path (hV : V ∈ 𝓝 H.puncture)
    {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hR : IsEmbeddedReference H M.data x y ρs Pm Pp E u) (hp : 2 < p) (hp' : p ≠ ⊤) {δ c : ℝ}
    (hδ : M.IsChangeRadius δ) (hc : c < δ) {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u) :
      ∀ᶠ a : H.structuresSplitOver V ×
          (M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p)) in
        𝓝 (⟨J p₀, M.split p₀ M.isOpen_params.2.1⟩, (0, η₀)),
        M.SolvesPathEquations hv hbd a.1.1 a.2 →
        let U := M.curve a.2.2
        let w := M.data.deform a.2.1
        ∀ C : ChartedSpace (EuclideanHalfSpace 2) X, IsAdapted C (cy := cs) w →
          @AnalyticBorderedDiagram.IsEmbeddedCurve k Z H X _ C a.1.1 x y ρs Pm Pp E U w := by
  have := secondCountableTopology_structuresSplitOver (H := H) (V := V)
  by_contra hnot
  obtain ⟨a, ha, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
  simp only [Classical.not_imp] at hbad
  obtain ⟨N, hU, hexp⟩ := M.exists_isPerturbation_path hv hbd
    (fun q hq => hR.punctures.2.1 (.inr hq)) hR.punctures.2.2.2 hV hp hp' hδ hc hη₀ hu
    (fun n => (a n).1) (fun n => (a n).2)
    ((((continuous_subtype_val.comp continuous_fst)).tendsto _).comp ha)
    ((continuous_snd.tendsto _).comp ha) fun n => (hbad n).1
  obtain ⟨n, hn⟩ := (hU.eventually_isCurve_of_isExpNear hR hexp).exists
  exact (hbad (n + N)).2 hn

end CurveModel

end BorderedFloer.Strips
