import Canon.Lemmas.DefectTQFT.Orbifold.SquaredTriangulation
import Canon.Lemmas.Triangulation.Amalgam
import Canon.Lemmas.Triangulation.EdgePoint
import Canon.Lemmas.Triangulation.Linearisation
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# A triangulation of class `C¹` that is not of class `C²`

The tail sums of barycentric coordinates are changed by an increasing function on the interval that
has a continuous positive derivative, but no second derivative in the middle.  Composed with this
map, a triangulation of class `C¹` remains one.  On an edge it runs through the old edge by that
function, so it is not of class `C²`.

## Main definitions

* `DefectTQFT.bend`: the function on the interval.
* `DefectTQFT.bent`: the composed triangulation.

## Main results

* `DefectTQFT.isOfClass_bent`: it is of class `C¹`.
* `DefectTQFT.not_isOfClass_bent`: it is not of class `C²`.
-/

open Set AbstractSimplicialComplex
open scoped Manifold ContDiff Topology

noncomputable section

namespace DefectTQFT

/-- An increasing function on the interval of class `C¹`, but not `C²`. -/
def bend (r : ℝ) : ℝ := 1 / 2 + ((r - 1 / 2) + 2 * (r - 1 / 2) * |r - 1 / 2|) / 2

/-- Its inverse. -/
def unbend (s : ℝ) : ℝ := 1 / 2 + 4 * (s - 1 / 2) / (1 + √(1 + 16 * |s - 1 / 2|))

theorem unbend_bend (r : ℝ) : unbend (bend r) = r := by
  obtain ⟨u, rfl⟩ : ∃ u, r = 1 / 2 + u := ⟨r - 1 / 2, by ring⟩
  have h1 : |(u + 2 * u * |u|) / 2| = (|u| + 2 * |u| ^ 2) / 2 := by
    rw [show (u + 2 * u * |u|) / 2 = u * ((1 + 2 * |u|) / 2) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (1 + 2 * |u|) / 2)]
    ring
  have h2 : √(1 + 16 * ((|u| + 2 * |u| ^ 2) / 2)) = 1 + 4 * |u| := by
    rw [show 1 + 16 * ((|u| + 2 * |u| ^ 2) / 2) = (1 + 4 * |u|) ^ 2 by ring]
    exact Real.sqrt_sq (by positivity)
  have h3 : 1 + (1 + 4 * |u|) ≠ 0 := by positivity
  simp only [bend, unbend, add_sub_cancel_left, h1, h2]
  field_simp
  ring

theorem bend_unbend (s : ℝ) : bend (unbend s) = s := by
  obtain ⟨v, rfl⟩ : ∃ v, s = 1 / 2 + v := ⟨s - 1 / 2, by ring⟩
  have hw : √(1 + 16 * |v|) ^ 2 = 1 + 16 * |v| := Real.sq_sqrt (by positivity)
  set w := √(1 + 16 * |v|) with hwd
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have h1 : |4 * v / (1 + w)| = (w - 1) / 4 := by
    rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4),
      abs_of_pos (by positivity : 0 < 1 + w)]
    field_simp
    linarith
  simp only [bend, unbend, add_sub_cancel_left, ← hwd, h1]
  have : 1 + w ≠ 0 := by positivity
  field_simp
  ring

theorem hasDerivAt_bend (r : ℝ) : HasDerivAt bend ((1 + 4 * |r - 1 / 2|) / 2) r := by
  have h : ∀ u : ℝ, HasDerivAt (fun u : ℝ => u * |u|) (2 * |u|) u := fun u => by
    rcases eq_or_ne u 0 with rfl | hu
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have h0 : Filter.Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 (2 * |0|)) := by
        simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      refine h0.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have : t ≠ 0 := ht
      simp [this]
    · refine ((hasDerivAt_id u).mul (hasDerivAt_abs hu)).congr_deriv ?_
      rw [id_eq, self_mul_sign]
      ring
  have h1 := (h (r - 1 / 2)).comp_sub_const r (1 / 2)
  have h2 := ((((hasDerivAt_id r).sub_const (1 / 2)).add (h1.const_mul 2)).div_const 2).const_add
    (1 / 2)
  refine (h2.congr_deriv (by ring)).congr_of_eventuallyEq (.of_forall fun x => ?_)
  simp [bend]
  ring

theorem continuous_bend : Continuous bend := by
  unfold bend
  fun_prop

theorem continuous_unbend : Continuous unbend := by
  unfold unbend
  have : ∀ s : ℝ, 1 + √(1 + 16 * |s - 1 / 2|) ≠ 0 := fun s => by positivity
  fun_prop (disch := exact this _)


theorem contDiff_bend : ContDiff ℝ 1 bend := by
  refine contDiff_one_iff_deriv.2 ⟨fun r => (hasDerivAt_bend r).differentiableAt, ?_⟩
  rw [show deriv bend = fun r : ℝ => (1 + 4 * |r - 1 / 2|) / 2 from
    funext fun r => (hasDerivAt_bend r).deriv]
  fun_prop

theorem not_contDiffAt_bend : ¬ ContDiffAt ℝ 2 bend (1 / 2) := fun h => by
  have h1 : DifferentiableAt ℝ (fun r => fderiv ℝ bend r 1) (1 / 2) :=
    ((h.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  rw [show (fun r => fderiv ℝ bend r 1) = fun r : ℝ => (1 + 4 * |r - 1 / 2|) / 2 from
    funext fun r => (hasDerivAt_bend r).deriv] at h1
  refine not_differentiableAt_abs_zero ?_
  have h2 : DifferentiableAt ℝ (fun r : ℝ => (1 + 4 * |r - 1 / 2|) / 2) (0 + 1 / 2) := by
    rwa [zero_add]
  have h3 := (((h2.comp (0 : ℝ) (differentiableAt_id.add_const (1 / 2))).mul_const 2).sub_const
    1).div_const 4
  refine h3.congr_of_eventuallyEq (.of_forall fun x => ?_)
  simp

/-- Nor is it of class `C²` after a regular function of that class. -/
theorem not_contDiffAt_comp_bend {h : ℝ → ℝ} (hh : ContDiffAt ℝ 2 h (1 / 2)) {c : ℝ}
    (hc : HasDerivAt h c (1 / 2)) (h0 : c ≠ 0) : ¬ ContDiffAt ℝ 2 (h ∘ bend) (1 / 2) := fun hb => by
  have hbend : bend (1 / 2) = 1 / 2 := by simp [bend]
  have he := hc.hasFDerivAt_equiv h0
  have h1 := hh.to_localInverse he two_ne_zero
  have h2 := (show ContDiffAt ℝ 2 _ ((h ∘ bend) (1 / 2)) by
    rwa [Function.comp_apply, hbend]).comp (1 / 2) hb
  refine not_contDiffAt_bend (h2.congr_of_eventuallyEq ?_)
  have h3 := (hh.hasStrictFDerivAt' he two_ne_zero).eventually_left_inverse
  have h4 := continuous_bend.tendsto (1 / 2)
  rw [hbend] at h4
  exact (h4.eventually h3).mono fun x hx => hx.symm

theorem bend_zero : bend 0 = 0 := by
  norm_num [bend, abs_div]

theorem bend_one : bend 1 = 1 := by
  norm_num [bend, abs_div]

theorem monotone_bend : Monotone bend :=
  monotone_of_deriv_nonneg (fun r => (hasDerivAt_bend r).differentiableAt) fun r => by
    rw [(hasDerivAt_bend r).deriv]
    positivity

theorem monotone_unbend : Monotone unbend := fun s t h => by
  have hs : StrictMono bend := strictMono_of_deriv_pos fun r => by
    rw [(hasDerivAt_bend r).deriv]
    positivity
  rwa [← hs.le_iff_le, bend_unbend, bend_unbend]

/-- Tail sums of differences. -/
theorem tailSum_sub {N : ℕ} {F : ℕ → ℝ} (hF : ∀ k, N ≤ k → F k = 0) (k : ℕ) :
    tailSum (fun i : Fin N => F i - F (i + 1)) k = F k := by
  by_cases h : N ≤ k
  · rw [tailSum_eq_zero_of_le _ h, hF k h]
  · push Not at h
    rw [show k = ((⟨k, h⟩ : Fin N) : ℕ) from rfl, tailSum_eq_add]
    show F k - F (k + 1) + tailSum _ (k + 1) = F k
    rw [tailSum_sub hF (k + 1)]
    ring
termination_by N - k

section Bent

variable {X : Type*} [TopologicalSpace X] (T : TriangulationB X)

/-- The bend of the tail sums, on the realisation. -/
def bendMap : ↥(⋃ s ∈ T.faces, closedFace s) ≃ₜ ↥(⋃ s ∈ T.faces, closedFace s) where
  toFun y := ⟨reweight bend y.1, reweight_mem_union T bend_zero bend_one
    (monotone_bend.monotoneOn _) y.2⟩
  invFun y := ⟨reweight unbend y.1, reweight_mem_union T
    ((congrArg unbend bend_zero).symm.trans (unbend_bend 0))
    ((congrArg unbend bend_one).symm.trans (unbend_bend 1)) (monotone_unbend.monotoneOn _) y.2⟩
  left_inv y := Subtype.ext <| reweight_reweight bend_zero (fun r _ => unbend_bend r) fun j => by
    obtain ⟨s, -, hy⟩ := Set.mem_iUnion₂.1 y.2
    exact hy.1.1 j
  right_inv y := Subtype.ext <| reweight_reweight
    ((congrArg unbend bend_zero).symm.trans (unbend_bend 0)) (fun r _ => bend_unbend r) fun j => by
    obtain ⟨s, -, hy⟩ := Set.mem_iUnion₂.1 y.2
    exact hy.1.1 j
  continuous_toFun := ((continuous_reweight continuous_bend).comp
    continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_reweight continuous_unbend).comp
    continuous_subtype_val).subtype_mk _

/-- The triangulation with bent tail sums. -/
def bent : TriangulationB X where
  numVertices := T.numVertices
  faces := T.faces
  nonempty_of_mem := T.nonempty_of_mem
  down_closed := T.down_closed
  singleton_mem := T.singleton_mem
  toHomeomorph := (bendMap T).trans T.toHomeomorph

variable {T} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [ChartedSpace H X]

/-- The tail sum as a linear form. -/
def tailForm {N : ℕ} (k : ℕ) : (Fin N → ℝ) →L[ℝ] ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin N => k ≤ j), ContinuousLinearMap.proj j

theorem tailForm_apply {N : ℕ} (k : ℕ) (y : Fin N → ℝ) : tailForm k y = tailSum y k := by
  simp [tailForm, tailSum]

theorem contDiff_reweight_bend {N : ℕ} :
    ContDiff ℝ 1 (reweight bend : (Fin N → ℝ) → Fin N → ℝ) := by
  refine contDiff_pi.2 fun i => ?_
  simp only [reweight, ← tailForm_apply]
  exact (contDiff_bend.comp (tailForm _).contDiff).sub (contDiff_bend.comp (tailForm _).contDiff)

/-- **It is of class `C¹` with the triangulation.** -/
theorem isOfClass_bent [IsManifold I 1 X] (hT : T.IsOfClass I 1) : (bent T).IsOfClass I 1 := by
  refine ⟨le_rfl, fun s hs => ?_⟩
  obtain ⟨g, hg, hC, hinj⟩ := hT.2 s hs
  set p : (Fin T.numVertices → ℝ) → Fin T.numVertices → ℝ := reweight bend
  have hmaps : MapsTo p (closedFace s) (closedFace s) := fun y hy =>
    reweight_mem_closedFace bend_zero bend_one (monotone_bend.monotoneOn _) hy
  refine ⟨g ∘ p, fun y hy => hg (bendMap T y) (hmaps hy),
    hC.comp contDiff_reweight_bend.contMDiff.contMDiffOn hmaps,
    fun (y : Fin T.numVertices → ℝ) hy L hL (v : Fin T.numVertices → ℝ) hv hsum h0 => ?_⟩
  have htail : ∀ w : Fin T.numVertices → ℝ, ∀ i : Fin T.numVertices, w i = 0 →
      tailSum w i = tailSum w (i + 1) := fun w i hi => by rw [tailSum_eq_add, hi, zero_add]
  let b : ℕ → ℝ := fun k => (1 + 4 * |tailSum y k - 1 / 2|) / 2
  have hb : ∀ k, b k ≠ 0 := fun k => by positivity
  let P : (Fin T.numVertices → ℝ) →L[ℝ] (Fin T.numVertices → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin T.numVertices =>
      b i • tailForm i - b (i + 1) • tailForm (i + 1)
  have hP : HasFDerivAt p P y := hasFDerivAt_pi.2 fun i => by
    have h : ∀ k, HasFDerivAt (fun y : Fin T.numVertices → ℝ => bend (tailSum y k))
        (b k • tailForm k) y := fun k => by
      simp only [← tailForm_apply, b]
      exact (hasDerivAt_bend _).comp_hasFDerivAt y (tailForm k).hasFDerivAt
    exact (h i).sub (h (i + 1))
  have hPv : P v = fun i : Fin T.numVertices =>
      b i * tailSum v i - b (i + 1) * tailSum v (i + 1) := by
    funext i
    show b i * tailForm i v - b (i + 1) * tailForm (i + 1) v = _
    rw [tailForm_apply, tailForm_apply]
  have hPt : ∀ k, tailSum (P v) k = b k * tailSum v k := fun k => by
    rw [hPv]
    exact tailSum_sub (F := fun k => b k * tailSum v k)
      (fun k hk => by rw [tailSum_eq_zero_of_le _ hk, mul_zero]) k
  have hL' := ((hC (p y) (hmaps hy)).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt.comp y
    (hasMFDerivAt_iff_hasFDerivAt.2 hP).hasMFDerivWithinAt hmaps
  have h1 := hinj (p y) (hmaps hy) _
    ((hC (p y) (hmaps hy)).mdifferentiableWithinAt one_ne_zero).hasMFDerivWithinAt (P v)
    (fun i hi => by
      rw [hPv]
      show b i * tailSum v i - b (i + 1) * tailSum v (i + 1) = 0
      simp only [b, htail y i (hy.2 i hi), htail v i (hv i hi), sub_self])
    (by rw [← tailSum_zero, hPt, tailSum_zero]; exact mul_eq_zero_of_right _ hsum)
    ((TriangulationB.mfderivWithin_eq_on_directions hy hv hsum hL' hL).trans h0)
  have h2 : ∀ k, tailSum v k = 0 := fun k => by
    have h := hPt k
    rw [h1, show tailSum (0 : Fin T.numVertices → ℝ) k = 0 by simp [tailSum]] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (hb k)
  funext i
  have h := tailSum_eq_add v i
  rw [h2, h2, add_zero] at h
  exact h.symm

theorem reweight_edgePoint {N : ℕ} {a b : Fin N} (hab : a < b) (t : ℝ) :
    reweight bend (edgePoint a b t) = edgePoint a b (bend t) := by
  have h : ∀ r : ℝ, ∀ m : ℕ, tailSum (edgePoint a b r) m =
      (if m ≤ (a : ℕ) then 1 - r else 0) + if m ≤ (b : ℕ) then r else 0 := fun r m => by
    simp [tailSum, edgePoint, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hab' : (a : ℕ) < b := hab
  funext i
  rw [reweight, ← add_right_cancel_iff (a := tailSum (edgePoint a b (bend t)) (i + 1)),
    ← tailSum_eq_add, h, h, h, h]
  split_ifs <;> first | omega | simp [bend_zero, bend_one]

/-- **It is not of class `C²`** when the triangulation is and has an edge. -/
theorem not_isOfClass_bent {r : WithTop ℕ∞} (hr : 2 ≤ r) [IsManifold I 1 X] [IsManifold I r X]
    (hT : T.IsOfClass I r) (s : T.Simplex 1) : ¬ (bent T).IsOfClass I r := by
  intro hS
  obtain ⟨g, hg, hC, hinj⟩ := hT.2 s.1 s.2.1
  obtain ⟨g', hg', hC', -⟩ := hS.2 s.1 s.2.1
  have hT1 : T.IsOfClass I 1 := ⟨le_rfl, fun s hs => by
    obtain ⟨g, hg, hC, hinj⟩ := hT.2 s hs
    exact ⟨g, hg, hC.of_le hT.1, hinj⟩⟩
  set a := s.vertex 0
  set b := s.vertex 1
  have hab : a < b := s.vertex.strictMono (show (0 : Fin 2) < 1 by decide)
  let c : ℝ → Fin T.numVertices → ℝ := edgePoint a b
  have hc : ContDiff ℝ r c := by
    unfold c edgePoint
    fun_prop
  have ha : a ∈ s.1 := Finset.orderEmbOfFin_mem s.1 s.2.2 0
  have hb : b ∈ s.1 := Finset.orderEmbOfFin_mem s.1 s.2.2 1
  have hmaps : MapsTo c (Icc 0 1) (closedFace s.1) := fun t ht =>
    closedFace_mono (Finset.insert_subset ha (Finset.singleton_subset_iff.2 hb))
      (edgePoint_mem_closedFace a b ht)
  have hu : ∀ t ∈ Icc (0 : ℝ) 1, c t ∈ ⋃ s ∈ T.faces, closedFace s := fun t ht =>
    Set.mem_iUnion₂.2 ⟨s.1, s.2.1, hmaps ht⟩
  have hI : Icc (0 : ℝ) 1 ∈ 𝓝 (1 / 2 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
  have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := mem_of_mem_nhds hI
  have hbend : bend (1 / 2) = 1 / 2 := by simp [bend]
  have heq : ∀ t ∈ Icc (0 : ℝ) 1, g' (c t) = g (c (bend t)) := fun t ht => by
    refine (hg' ⟨c t, hu t ht⟩ (hmaps ht)).trans ?_
    have h := hg (bendMap T ⟨c t, hu t ht⟩)
      (reweight_mem_closedFace bend_zero bend_one (monotone_bend.monotoneOn _) (hmaps ht))
    exact h.symm.trans (congrArg g (reweight_edgePoint hab t))
  obtain ⟨G, L, -, -, -, hG, -, hL, hLinj⟩ :=
    hT1.exists_chartFun ⟨c (1 / 2), hu _ h2⟩ s.2.1 (hmaps h2)
  have hg0 : g (c (1 / 2)) = T.toHomeomorph ⟨c (1 / 2), hu _ h2⟩ := hg ⟨_, hu _ h2⟩ (hmaps h2)
  set x := T.toHomeomorph ⟨c (1 / 2), hu _ h2⟩
  set v : Fin T.numVertices → ℝ := Pi.single b 1 - Pi.single a 1
  have hLv : L v ≠ 0 := fun h => by
    have hv := congrFun (hLinj v (fun i hi => by
      show (Pi.single b 1 - Pi.single a 1 : Fin T.numVertices → ℝ) i = 0
      rw [Pi.sub_apply, Pi.single_eq_of_ne (fun e : i = b => hi (e ▸ hb)),
        Pi.single_eq_of_ne (fun e : i = a => hi (e ▸ ha)), sub_zero]) (by simp [v]) h) b
    simp [v, Pi.single_eq_of_ne hab.ne'] at hv
  obtain ⟨l, hl⟩ := SeparatingDual.exists_eq_one (R := ℝ) hLv
  have key : ∀ f : (Fin T.numVertices → ℝ) → X, ContMDiffOn 𝓘(ℝ, Fin T.numVertices → ℝ) I r f
      (closedFace s.1) → f (c (1 / 2)) = x →
        ContDiffAt ℝ 2 (fun t => l (extChartAt I x (f (c t)))) (1 / 2) := fun f hf hx => by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) I r (fun t => f (c t)) (1 / 2) :=
      (hf.comp hc.contMDiff.contMDiffOn hmaps).contMDiffAt hI
    have h3 : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) r (fun t => extChartAt I x (f (c t))) (1 / 2) :=
      ContMDiffAt.comp_of_eq (g := extChartAt I x) (f := fun t => f (c t)) contMDiffAt_extChartAt
        h1 hx
    exact (l.contDiff.contDiffAt.comp _ (contMDiffAt_iff_contDiffAt.1 h3)).of_le hr
  have hd : HasDerivAt (fun t => l (extChartAt I x (g (c t)))) 1 (1 / 2) := by
    have h3 : HasDerivAt (fun t => G (c t)) (L v) (1 / 2) :=
      (hL.comp_hasDerivWithinAt (1 / 2) (hasDerivAt_edgePoint a b (1 / 2)).hasDerivWithinAt
        hmaps).hasDerivAt hI
    have h4 := l.hasFDerivAt.comp_hasDerivAt (1 / 2) h3
    rw [hl] at h4
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [hI] with t ht
    rw [hg ⟨_, hu t ht⟩ (hmaps ht), ← hG ⟨_, hu t ht⟩ (hmaps ht)]
    rfl
  refine not_contDiffAt_comp_bend (key g hC hg0) hd one_ne_zero
    ((key g' hC' ?_).congr_of_eventuallyEq ?_)
  · rw [heq _ h2, hbend, hg0]
  · filter_upwards [hI] with t ht
    rw [heq t ht]
    rfl

end Bent

end DefectTQFT

end
