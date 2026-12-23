/-
Moving the puncture of a homotopy of vector fields.
-/
import Canon.Lemmas.EulerStructure.Homologous
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Moving the puncture of a homotopy

The relation `SmoothEulerStructure.Homologous` asks for a homotopy off every point.  On a
manifold without boundary one point is enough: in a chart at a point `a` the map
`y ↦ y + s (1 - ‖y - b‖ / R) d` carries the puncture from any point `b` near `a` to any other one,
and the field is carried along by the trivialisation of the tangent bundle at `a`.

## Main results

* `SmoothEulerStructure.homologous_of_homotopy_off_point`: fields homotopic off one point are
  homologous.
-/

open scoped Manifold Topology ContDiff
open Set Metric Filter

noncomputable section

namespace SmoothEulerStructure

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {u v : ∀ x : M, TangentSpace (𝓡 3) x}

/-- The fields are homotopic without zeros off the point `a`. -/
private def HomotopicOff (u v : ∀ x : M, TangentSpace (𝓡 3) x) (a : M) : Prop :=
  ∃ F : ℝ → ∀ y : M, TangentSpace (𝓡 3) y,
    ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡 3) M))
      (Icc 0 1 ×ˢ {a}ᶜ) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ y ≠ a, F t y ≠ 0) ∧ ∀ y ≠ a, F 0 y = u y ∧ F 1 y = v y

omit [IsManifold (𝓡 3) ∞ M] in
/-- The push of a ball of a chart which moves its centre `b` to `a`. -/
private theorem exists_push [T2Space M] {o a b : M} {R : ℝ}
    (ha : a ∈ (extChartAt (𝓡 3) o).source) (hb : b ∈ (extChartAt (𝓡 3) o).source) (hR : 0 < R)
    (hball : closedBall (extChartAt (𝓡 3) o b) R ⊆ (extChartAt (𝓡 3) o).target)
    (hd : ‖extChartAt (𝓡 3) o a - extChartAt (𝓡 3) o b‖ < R) :
    ∃ (K : Set M) (Q : ℝ → M → M), IsClosed K ∧ K ⊆ (extChartAt (𝓡 3) o).source ∧
      ContinuousOn (fun q : ℝ × M => Q q.1 q.2) (Icc 0 1 ×ˢ univ) ∧ (∀ y, Q 0 y = y) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ (extChartAt (𝓡 3) o).source,
        Q s y ∈ (extChartAt (𝓡 3) o).source) ∧
      (∀ s y, y ∉ K → Q s y = y) ∧ ∀ y, y ≠ b → Q 1 y ≠ a := by
  classical
  set c := extChartAt (𝓡 3) o
  set p : E3 := c b
  set d : E3 := c a - p
  let ρ : E3 → ℝ := fun z => max 0 (1 - ‖z - p‖ / R)
  let push : ℝ → E3 → E3 := fun s z => z + (s * ρ z) • d
  have hρnn : ∀ z, 0 ≤ ρ z := fun z => le_max_left _ _
  have hρ0 : ∀ z, R ≤ ‖z - p‖ → ρ z = 0 := fun z hz =>
    max_eq_left (sub_nonpos.2 ((one_le_div hR).2 hz))
  have hρin : ∀ z, ‖z - p‖ ≤ R → ρ z = 1 - ‖z - p‖ / R := fun z hz =>
    max_eq_right (sub_nonneg.2 ((div_le_one hR).2 hz))
  -- the push keeps the ball and sends only the centre to the end
  have hmap : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall p R, push s z ∈ closedBall p R := by
    intro s hs z hz
    rw [mem_closedBall, dist_eq_norm] at hz ⊢
    have h1 : ‖(s * ρ z) • d‖ ≤ ρ z * R := by
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hs.1 (hρnn z))]
      exact mul_le_mul (mul_le_of_le_one_left (hρnn z) hs.2) hd.le (norm_nonneg _) (hρnn z)
    calc ‖push s z - p‖ = ‖(z - p) + (s * ρ z) • d‖ := by rw [add_sub_right_comm]
      _ ≤ ‖z - p‖ + ‖(s * ρ z) • d‖ := norm_add_le _ _
      _ ≤ ‖z - p‖ + ρ z * R := add_le_add le_rfl h1
      _ = R := by rw [hρin z hz]; field_simp; ring
  have hend : ∀ z, push 1 z = c a → z = p := by
    intro z hz
    have e1 : z - p = (1 - ρ z) • d := by
      rw [sub_smul, one_smul]
      show z - p = c a - p - ρ z • d
      rw [← hz]
      simp only [push, one_mul]
      abel
    by_contra hne
    have hpos : 0 < ‖z - p‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    have e2 := congrArg norm e1
    rw [norm_smul] at e2
    rcases le_or_gt R ‖z - p‖ with h | h
    · rw [hρ0 z h, sub_zero, norm_one, one_mul] at e2
      linarith
    · rw [hρin z h.le, sub_sub_cancel, Real.norm_of_nonneg (by positivity)] at e2
      have h2 : ‖z - p‖ / R * ‖d‖ < ‖z - p‖ / R * R :=
        mul_lt_mul_of_pos_left hd (by positivity)
      rw [div_mul_cancel₀ _ hR.ne', ← e2] at h2
      exact lt_irrefl _ h2
  have hKs : c.symm '' closedBall p R ⊆ c.source :=
    image_subset_iff.2 fun z hz => c.map_target (hball hz)
  have hKc : IsClosed (c.symm '' closedBall p R) :=
    ((isCompact_closedBall p R).image_of_continuousOn
      ((continuousOn_extChartAt_symm o).mono hball)).isClosed
  let Q : ℝ → M → M := fun s y => if y ∈ c.source then c.symm (push s (c y)) else y
  have hQK : ∀ s y, y ∉ c.symm '' closedBall p R → Q s y = y := by
    intro s y hy
    by_cases hys : y ∈ c.source
    · have hρ : ρ (c y) = 0 := hρ0 _ (le_of_lt (not_le.1 fun hle => hy
        ⟨c y, mem_closedBall_iff_norm.2 hle, c.left_inv hys⟩))
      simp only [Q, if_pos hys, push, hρ, mul_zero, zero_smul, add_zero, c.left_inv hys]
    · exact if_neg hys
  have hpt : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ c.source, push s (c y) ∈ c.target := by
    intro s hs y hy
    by_cases hyB : c y ∈ closedBall p R
    · exact hball (hmap s hs _ hyB)
    · rw [mem_closedBall, dist_eq_norm, not_le] at hyB
      simpa only [push, hρ0 _ hyB.le, mul_zero, zero_smul, add_zero] using c.map_source hy
  refine ⟨c.symm '' closedBall p R, Q, hKc, hKs, ?_, fun y => ?_, fun s hs y hy => ?_, hQK,
    fun y hy hQa => ?_⟩
  · have h1 : ContinuousOn (fun q : ℝ × M => Q q.1 q.2) (Icc 0 1 ×ˢ c.source) := by
      refine ((continuousOn_extChartAt_symm o).comp (f := fun q : ℝ × M => push q.1 (c q.2)) ?_
        fun q hq => hpt q.1 hq.1 q.2 hq.2).congr fun q hq => if_pos hq.2
      have hp : Continuous fun q : ℝ × E3 => push q.1 q.2 := by fun_prop
      have hc : ContinuousOn (fun q : ℝ × M => c q.2) (Icc (0 : ℝ) 1 ×ˢ c.source) :=
        (continuousOn_extChartAt o).comp continuousOn_snd fun q hq => hq.2
      exact hp.comp_continuousOn
        (g := fun q : ℝ × E3 => push q.1 q.2) (continuousOn_fst.prodMk hc)
    intro q hq
    by_cases hqK : q.2 ∈ c.symm '' closedBall p R
    · refine (h1 q ⟨hq.1, hKs hqK⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        (((isOpen_extChartAt_source o).preimage continuous_snd).mem_nhds (hKs hqK))] with r hr hr'
      exact ⟨hr.1, hr'⟩
    · exact continuousWithinAt_snd.congr_of_eventuallyEq
        (nhdsWithin_le_nhds (mem_of_superset
          ((hKc.isOpen_compl.preimage continuous_snd).mem_nhds hqK)
            fun (r : ℝ × M) hr => hQK r.1 r.2 hr))
        (hQK q.1 q.2 hqK)
  · by_cases hy : y ∈ c.source
    · simp only [Q, if_pos hy, push, zero_mul, zero_smul, add_zero, c.left_inv hy]
    · exact if_neg hy
  · simp only [Q, if_pos hy]
    exact c.map_target (hpt s hs y hy)
  · by_cases hys : y ∈ c.source
    · simp only [Q, if_pos hys] at hQa
      have h1 := congrArg c hQa
      rw [c.right_inv (hpt 1 ⟨zero_le_one, le_rfl⟩ y hys)] at h1
      exact hy (c.injOn hys hb (hend _ h1))
    · exact hys ((hQK 1 y fun hm => hys (hKs hm)).symm.trans hQa ▸ ha)

/-- Tangent vectors found in a chart are carried to the base points by the trivialisation of the
tangent bundle, continuously and without new zeros. -/
private theorem exists_transport {o : M} {K : Set M} (hK : IsClosed K)
    (hKs : K ⊆ (extChartAt (𝓡 3) o).source) {S : Set (ℝ × M)} {A : ℝ × M → TangentBundle (𝓡 3) M}
    (hA : ContinuousOn A S) (hA0 : ∀ q ∈ S, (A q).snd ≠ 0)
    (hAp : ∀ q ∈ S, q.2 ∈ (extChartAt (𝓡 3) o).source → (A q).proj ∈ (extChartAt (𝓡 3) o).source)
    (hAK : ∀ q : ℝ × M, q.2 ∉ K → (A q).proj = q.2) :
    ∃ G : ℝ → ∀ y : M, TangentSpace (𝓡 3) y,
      ContinuousOn (fun q : ℝ × M => (⟨q.2, G q.1 q.2⟩ : TangentBundle (𝓡 3) M)) S ∧
      (∀ q ∈ S, G q.1 q.2 ≠ 0) ∧ ∀ t y w, A (t, y) = ⟨y, w⟩ → G t y = w := by
  classical
  set e := trivializationAt E3 (TangentSpace (𝓡 3) : M → Type _) o with he
  have hes : (extChartAt (𝓡 3) o).source = e.baseSet := by
    rw [extChartAt_source, he, TangentBundle.trivializationAt_baseSet]
  rw [hes] at hKs hAp
  let G : ℝ → ∀ y : M, TangentSpace (𝓡 3) y := fun t y =>
    if y ∈ e.baseSet then e.symm y (e (A (t, y))).2 else (A (t, y)).snd
  have key : ∀ (t : ℝ) (y : M) (w : TangentSpace (𝓡 3) y), A (t, y) = ⟨y, w⟩ → G t y = w := by
    intro t y w h
    by_cases hys : y ∈ e.baseSet
    · refine (if_pos hys).trans ?_
      rw [h]
      exact e.symm_apply_apply_mk hys w
    · exact (if_neg hys).trans (congrArg (fun P : TangentBundle (𝓡 3) M => (P.snd : E3)) h)
  have hGA : ∀ q : ℝ × M, q.2 ∉ K → (⟨q.2, G q.1 q.2⟩ : TangentBundle (𝓡 3) M) = A q := by
    rintro ⟨t, y⟩ hq
    have h1 := hAK (t, y) hq
    cases hP : A (t, y) with
    | mk y' w =>
      rw [hP] at h1
      dsimp only at h1
      subst h1
      rw [key t _ w hP]
  refine ⟨G, ?_, fun q hq => ?_, key⟩
  · have hs : ContinuousOn (fun q : ℝ × M => (⟨q.2, G q.1 q.2⟩ : TangentBundle (𝓡 3) M))
        (S ∩ {q | q.2 ∈ e.baseSet}) := by
      refine (e.continuousOn_symm.comp
        (f := fun q : ℝ × M => (q.2, (e (A q)).2)) (continuousOn_snd.prodMk
          ((e.continuousOn.comp (hA.mono inter_subset_left)
            fun q hq => e.mem_source.2 (hAp q hq.1 hq.2)).snd))
        fun q hq => e.mem_target.2 hq.2).congr fun q hq => ?_
      have h1 : G q.1 q.2 = e.symm q.2 (e (A q)).2 := if_pos hq.2
      simp only [h1, Function.comp_apply, e.mk_symm hq.2]
    intro q hq
    by_cases hqK : q.2 ∈ K
    · refine (hs q ⟨hq, hKs hqK⟩).mono_of_mem_nhdsWithin ?_
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((e.open_baseSet.preimage continuous_snd).mem_nhds (hKs hqK))] with r hr hr'
      exact ⟨hr, hr'⟩
    · exact (hA q hq).congr_of_eventuallyEq
        (nhdsWithin_le_nhds (mem_of_superset
          ((hK.isOpen_compl.preimage continuous_snd).mem_nhds hqK)
            fun (r : ℝ × M) hr => hGA r hr))
        (hGA q hqK)
  · by_cases hys : q.2 ∈ e.baseSet
    · have hp : (A q).proj ∈ e.baseSet := hAp q hq hys
      show G q.1 q.2 ≠ 0
      rw [show G q.1 q.2 = e.symm q.2 (e (A q)).2 from if_pos hys]
      intro h0
      refine hA0 q hq ?_
      have hzero : ∀ z ∈ e.baseSet, (e ⟨z, (0 : TangentSpace (𝓡 3) z)⟩).2 = 0 := fun z hz =>
        (e.linear ℝ hz).map_zero
      have h1 := e.apply_mk_symm hys (e (A q)).2
      rw [h0] at h1
      have h2 : (e (A q)).2 = 0 := (congrArg Prod.snd h1).symm.trans (hzero _ hys)
      rw [← e.symm_apply_apply_mk hp (A q).snd, ← e.symm_apply_apply_mk hp 0, hzero _ hp]
      exact congrArg _ h2
    · show G q.1 q.2 ≠ 0
      rw [show (G q.1 q.2 : E3) = (A q).snd from if_neg hys]
      exact hA0 q hq

/-- Inside one ball of a chart the puncture can be moved. -/
private theorem HomotopicOff.move [T2Space M] (hu : IsRelativeVectorField (𝓡 3) u)
    (hv : IsRelativeVectorField (𝓡 3) v) {o a b : M} {R : ℝ}
    (ha : a ∈ (extChartAt (𝓡 3) o).source) (hb : b ∈ (extChartAt (𝓡 3) o).source) (hR : 0 < R)
    (hball : closedBall (extChartAt (𝓡 3) o b) R ⊆ (extChartAt (𝓡 3) o).target)
    (hd : ‖extChartAt (𝓡 3) o a - extChartAt (𝓡 3) o b‖ < R) (h : HomotopicOff u v a) :
    HomotopicOff u v b := by
  classical
  obtain ⟨F, hF, hF0, hF01⟩ := h
  obtain ⟨K, Q, hKc, hKs, hQc, hQ0, hQs, hQK, hQ1⟩ := exists_push ha hb hR hball hd
  -- first `u` is pushed, then the homotopy runs, and `v` is pushed back
  let A : ℝ × M → TangentBundle (𝓡 3) M := fun q =>
    if q.1 ≤ 1 / 3 then ⟨Q (3 * q.1) q.2, u (Q (3 * q.1) q.2)⟩
    else if q.1 ≤ 2 / 3 then ⟨Q 1 q.2, F (3 * q.1 - 1) (Q 1 q.2)⟩
    else ⟨Q (3 - 3 * q.1) q.2, v (Q (3 - 3 * q.1) q.2)⟩
  have hne1 : ∀ y ∈ ({b}ᶜ : Set M), Q 1 y ∈ ({a}ᶜ : Set M) := fun y hy => hQ1 y hy
  have hQcomp : ∀ (f : ℝ → ℝ) (J : Set ℝ), Continuous f → MapsTo f J (Icc 0 1) →
      ContinuousOn (fun q : ℝ × M => Q (f q.1) q.2) (J ×ˢ {b}ᶜ) := fun f J hf hJ =>
    hQc.comp (f := fun q : ℝ × M => (f q.1, q.2))
      ((hf.comp continuous_fst).prodMk continuous_snd).continuousOn
      fun q hq => ⟨hJ hq.1, mem_univ _⟩
  have hA : ContinuousOn A (Icc 0 1 ×ˢ {b}ᶜ) := by
    have hge : ∀ (r : ℝ) (q : ℝ × M), q ∈ closure {q : ℝ × M | ¬ q.1 ≤ r} → r ≤ q.1 :=
      fun r q hq => (isClosed_le continuous_const continuous_fst).closure_subset
        (closure_mono (fun z hz => (not_le.1 hz).le) hq : q ∈ closure {q : ℝ × M | r ≤ q.1})
    refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
    · have h1 : q.1 = 1 / 3 := frontier_le_subset_eq (f := fun q : ℝ × M => q.1)
        (g := fun _ => (1 / 3 : ℝ)) continuous_fst continuous_const hq.2
      rw [if_pos (by linarith), show 3 * q.1 = 1 by linarith, show (1 : ℝ) - 1 = 0 by ring,
        (hF01 _ (hne1 _ hq.1.2)).1]
    · exact (hu.1.comp_continuousOn (hQcomp (fun t => 3 * t) (Icc 0 (1 / 3)) (by fun_prop)
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)).mono fun q hq => ⟨⟨hq.1.1.1,
          (isClosed_le continuous_fst continuous_const).closure_subset hq.2⟩, hq.1.2⟩
    · refine ContinuousOn.if (fun q hq => ?_) ?_ ?_
      · have h1 : q.1 = 2 / 3 := frontier_le_subset_eq (f := fun q : ℝ × M => q.1)
          (g := fun _ => (2 / 3 : ℝ)) continuous_fst continuous_const hq.2
        rw [show 3 * q.1 - 1 = 1 by linarith, show 3 - 3 * q.1 = 1 by linarith,
          (hF01 _ (hne1 _ hq.1.1.2)).2]
      · exact (hF.comp (s := Icc (1 / 3) (2 / 3) ×ˢ {b}ᶜ)
          (f := fun q : ℝ × M => (3 * q.1 - 1, Q 1 q.2))
          ((Continuous.continuousOn (by fun_prop)).prodMk
            (hQcomp (fun _ => 1) _ continuous_const fun _ _ => ⟨zero_le_one, le_rfl⟩))
          fun q hq => ⟨⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩, hne1 _ hq.2⟩).mono
            fun q hq => ⟨⟨hge _ q hq.1.2,
              (isClosed_le continuous_fst continuous_const).closure_subset hq.2⟩, hq.1.1.2⟩
      · exact (hv.1.comp_continuousOn (hQcomp (fun t => 3 - 3 * t) (Icc (2 / 3) 1) (by fun_prop)
          fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)).mono
            fun q hq => ⟨⟨hge _ q hq.2, hq.1.1.1.2⟩, hq.1.1.2⟩
  -- a property of the vectors of the three stages is one of `A`
  have hcases : ∀ (C : TangentBundle (𝓡 3) M → Prop) (q : ℝ × M),
      (q.1 ≤ 1 / 3 → C ⟨Q (3 * q.1) q.2, u (Q (3 * q.1) q.2)⟩) →
      (1 / 3 < q.1 → q.1 ≤ 2 / 3 → C ⟨Q 1 q.2, F (3 * q.1 - 1) (Q 1 q.2)⟩) →
      (2 / 3 < q.1 → C ⟨Q (3 - 3 * q.1) q.2, v (Q (3 - 3 * q.1) q.2)⟩) → C (A q) := by
    intro C q h1 h2 h3
    show C (if _ then _ else if _ then _ else _)
    split_ifs with e1 e2
    exacts [h1 e1, h2 (not_le.1 e1) e2, h3 (not_le.1 e2)]
  obtain ⟨G, hG, hG0, hGe⟩ := exists_transport hKc hKs hA
    (fun q hq => hcases (fun P => P.snd ≠ 0) q (fun _ => hu.2.1 _)
      (fun h1 h2 => hF0 _ ⟨by linarith, by linarith⟩ _ (hne1 q.2 hq.2)) fun _ => hv.2.1 _)
    (fun q hq hy => hcases (fun P => P.proj ∈ (extChartAt (𝓡 3) o).source) q
      (fun h => hQs _ ⟨by linarith [hq.1.1], by linarith⟩ _ hy)
      (fun _ _ => hQs 1 ⟨zero_le_one, le_rfl⟩ _ hy)
      fun h => hQs _ ⟨by linarith [hq.1.2], by linarith⟩ _ hy)
    (fun q hq => hcases (fun P => P.proj = q.2) q (fun _ => hQK _ _ hq) (fun _ _ => hQK _ _ hq)
      fun _ => hQK _ _ hq)
  refine ⟨G, hG, fun t ht y hy => hG0 (t, y) ⟨ht, hy⟩,
    fun y _ => ⟨hGe 0 y _ ?_, hGe 1 y _ ?_⟩⟩
  · refine (if_pos (by norm_num : (0 : ℝ) ≤ 1 / 3)).trans ?_
    dsimp only
    rw [mul_zero, hQ0]
  · refine (if_neg (by norm_num : ¬ (1 : ℝ) ≤ 1 / 3)).trans
      ((if_neg (by norm_num : ¬ (1 : ℝ) ≤ 2 / 3)).trans ?_)
    dsimp only
    rw [mul_one, sub_self, hQ0]

/-- **One puncture is enough.**  On a three-manifold without boundary two fields without zeros
which are homotopic, through fields without zeros, off one point are homologous: homotopic off
every point of every component. -/
theorem homologous_of_homotopy_off_point [T2Space M] (hu : IsRelativeVectorField (𝓡 3) u)
    (hv : IsRelativeVectorField (𝓡 3) v) (x₀ : M) {F : ℝ → ∀ y : M, TangentSpace (𝓡 3) y}
    (hF : ContinuousOn (fun p : ℝ × M => (⟨p.2, F p.1 p.2⟩ : TangentBundle (𝓡 3) M))
      (Icc 0 1 ×ˢ {x₀}ᶜ))
    (hF0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ≠ x₀, F t y ≠ 0)
    (hF01 : ∀ y ≠ x₀, F 0 y = u y ∧ F 1 y = v y) :
    Homologous (𝓡 3) u v := by
  have hbd : ∀ y : M, y ∉ (𝓡 3).boundary M := fun y hy => by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hy
    exact notMem_empty y hy
  -- the points off which the fields are homotopic form an open and closed set
  have hloc : ∀ a : M, ∀ᶠ b in 𝓝 a, (HomotopicOff u v b ↔ HomotopicOff u v a) := by
    intro a
    set c := extChartAt (𝓡 3) a
    obtain ⟨r, hr, hrt⟩ : ∃ r > 0, closedBall (c a) r ⊆ c.target :=
      Metric.nhds_basis_closedBall.mem_iff.1
        ((isOpen_extChartAt_target a).mem_nhds (mem_extChartAt_target a))
    filter_upwards [extChartAt_source_mem_nhds (I := 𝓡 3) a, (continuousAt_extChartAt a).preimage_mem_nhds
      (ball_mem_nhds (c a) (show 0 < r / 2 by linarith))] with b hb hbn
    rw [mem_preimage, mem_ball, dist_eq_norm] at hbn
    have hsub : closedBall (c b) (r / 2) ⊆ c.target := fun z hz => hrt (by
      rw [mem_closedBall, dist_eq_norm] at hz ⊢
      calc ‖z - c a‖ ≤ ‖z - c b‖ + ‖c b - c a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ r := by linarith)
    have hsub' : closedBall (c a) (r / 2) ⊆ c.target :=
      (closedBall_subset_closedBall (by linarith)).trans hrt
    exact ⟨fun h => h.move hu hv hb (mem_extChartAt_source a) (by linarith) hsub' hbn,
      fun h => h.move hu hv (mem_extChartAt_source a) hb (by linarith) hsub
        (by rwa [norm_sub_rev])⟩
  have hclopen : IsClopen {a : M | HomotopicOff u v a} := by
    refine ⟨⟨isOpen_iff_mem_nhds.2 fun a ha => ?_⟩, isOpen_iff_mem_nhds.2 fun a ha => ?_⟩
    · filter_upwards [hloc a] with b hb hbm using ha (hb.1 hbm)
    · filter_upwards [hloc a] with b hb using hb.2 ha
  intro x
  by_cases hx : x₀ ∈ connectedComponent x
  · have h0 : x₀ ∈ {a : M | HomotopicOff u v a} := ⟨F, hF, hF0, hF01⟩
    obtain ⟨G, hG, hG0, hG01⟩ : HomotopicOff u v x :=
      hclopen.connectedComponent_subset h0 (by
        rw [← connectedComponent_eq hx]
        exact mem_connectedComponent)
    exact ⟨G, hG.mono (prod_mono subset_rfl fun y hy => hy.2),
      fun t ht y hy => ⟨hG0 t ht y hy.2, fun hb => absurd hb (hbd y)⟩,
      fun y hy => hG01 y hy.2⟩
  · have hne : ∀ y ∈ connectedComponent x \ {x}, y ≠ x₀ := fun y hy e => hx (e ▸ hy.1)
    exact ⟨F, hF.mono (prod_mono subset_rfl fun y hy => hne y hy),
      fun t ht y hy => ⟨hF0 t ht y (hne y hy), fun hb => absurd hb (hbd y)⟩,
      fun y hy => hF01 y (hne y hy)⟩

end SmoothEulerStructure
