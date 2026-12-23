/-
Smooth triangulations in the sense of Munkres.
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Canon.Lemmas.Triangulation.Linearisation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Smooth triangulations are the smooth triangulations of Munkres

A triangulation of a smooth manifold is smooth, for Munkres, when its homeomorphism restricted to
each closed simplex extends to a smooth map near every point, and when at every point `x` the
differentials of these restrictions together are injective on the star of `x`.  The class `∞` of
`TriangulationB.IsOfClass` asks for smoothness within the closed simplices and for injective
differentials on single simplices.  On a manifold without boundary the two agree.

A smooth function on a closed simplex extends by Seeley's theorem, one coordinate after another.
The simplices around a point form a complete fan modulo the directions of the smallest simplex
through the point, so differentials that are injective on the simplices are injective on the star.

## Main definitions

* `Checks.IsSmoothImmersion I T`: Munkres' condition.

## Main results

* `Checks.exists_contDiff_extension_closedFace`: smooth extension from a closed simplex.
* `Checks.eq_of_differential_eq`: injectivity on the star of a point.
* `Checks.isOfClass_iff_isSmoothImmersion`: the two notions agree.
-/

open Set Filter Topology AbstractSimplicialComplex Module
open scoped Manifold ContDiff

namespace Checks

/-- A function that is smooth on the part of `ι → ℝ` where the coordinates in `B` are not
negative agrees there with a smooth function on the whole space. -/
theorem exists_contDiff_extension_orthant {ι V : Type} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] (B : Finset ι) :
    ∀ f : (ι → ℝ) → V, ContDiffOn ℝ ∞ f {c | ∀ i ∈ B, 0 ≤ c i} →
      ∃ g : (ι → ℝ) → V, ContDiff ℝ ∞ g ∧ ∀ c, (∀ i ∈ B, 0 ≤ c i) → g c = f c := by
  induction B using Finset.induction_on with
  | empty =>
    intro f hf
    exact ⟨f, contDiffOn_univ.1 (hf.mono fun c _ i hi => absurd hi (Finset.notMem_empty i)),
      fun _ _ => rfl⟩
  | insert a B ha ih =>
    intro f hf
    let P := {i : ι // i ≠ a} → ℝ
    let S : Set P := {p | ∀ i : {i : ι // i ≠ a}, i.1 ∈ B → 0 ≤ p i}
    let glue : P × ℝ →L[ℝ] ι → ℝ := ContinuousLinearMap.pi fun i =>
      if h : i = a then ContinuousLinearMap.snd ℝ P ℝ
      else (ContinuousLinearMap.proj ⟨i, h⟩).comp (ContinuousLinearMap.fst ℝ P ℝ)
    have hga : ∀ q, glue q a = q.2 := fun q => by simp [glue]
    have hgi : ∀ q (i : ι) (h : i ≠ a), glue q i = q.1 ⟨i, h⟩ := fun q i h => by simp [glue, h]
    let cut : (ι → ℝ) →L[ℝ] P × ℝ :=
      (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.1).prod
        (ContinuousLinearMap.proj a)
    have hcut : ∀ c, glue (cut c) = c := fun c => funext fun i => by
      by_cases h : i = a
      · subst h; rw [hga]; rfl
      · rw [hgi _ i h]; rfl
    have hSc : Convex ℝ S := fun p hp q hq s t hs ht _ i hi =>
      add_nonneg (mul_nonneg hs (hp i hi)) (mul_nonneg ht (hq i hi))
    have hSi : (interior S).Nonempty := by
      refine ⟨fun _ => 1, mem_interior_iff_mem_nhds.2 ?_⟩
      have h : ∀ᶠ p in 𝓝 (fun _ => 1 : P), ∀ i, 0 < p i := eventually_all.2 fun i =>
        ((continuous_apply i).tendsto _).eventually_const_lt one_pos
      exact h.mono fun p hp i _ => (hp i).le
    have hScl : IsClosed S := by
      have : S = ⋂ i : {i : ι // i ≠ a}, {p | i.1 ∈ B → 0 ≤ p i} := by ext; simp [S]
      rw [this]
      refine isClosed_iInter fun i => ?_
      by_cases hi : i.1 ∈ B
      · simpa [hi] using isClosed_le continuous_const (continuous_apply i)
      · simp [hi]
    obtain ⟨g, hg, hgf⟩ := SeeleyExtension.exists_contDiffOn_extension_Ici hSc hSi hScl 0
      (f := fun q => f (glue q)) (hf.comp glue.contDiff.contDiffOn fun q hq i hi => by
        rcases Finset.mem_insert.1 hi with rfl | hi
        · rw [hga]; exact hq.2
        · have h : i ≠ a := fun e => ha (e ▸ hi)
          rw [hgi q i h]; exact hq.1 ⟨i, h⟩ hi)
    obtain ⟨k, hk, hkf⟩ := ih (fun c => g (cut c)) (hg.comp cut.contDiff.contDiffOn
      fun c hc => ⟨fun i hi => hc i hi, mem_univ _⟩)
    refine ⟨k, hk, fun c hc => ?_⟩
    rw [hkf c fun i hi => hc i (Finset.mem_insert_of_mem hi)]
    have := hgf (cut c).1 (fun i hi => hc i (Finset.mem_insert_of_mem hi)) (cut c).2
      (hc a (Finset.mem_insert_self a B))
    rw [Prod.mk.eta, hcut] at this
    exact this

/-- Near a point of a closed simplex, a function that is smooth within the simplex agrees on the
simplex with a smooth function on the whole space. -/
theorem exists_contDiff_extension_closedFace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {n : ℕ} {s : Finset (Fin n)} {x : Fin n → ℝ} (hx : x ∈ closedFace s)
    {G : (Fin n → ℝ) → E} {U : Set (Fin n → ℝ)} (hU : U ∈ 𝓝 x)
    (hG : ContDiffOn ℝ ∞ G (closedFace s ∩ U)) :
    ∃ g : (Fin n → ℝ) → E, ContDiff ℝ ∞ g ∧ ∀ᶠ y in 𝓝 x, y ∈ closedFace s → g y = G y := by
  classical
  obtain ⟨b, hb, hxb⟩ : ∃ b ∈ s, 0 < x b := by
    by_contra! h
    have h0 : ∑ i, x i = 0 := Finset.sum_eq_zero fun i _ => by
      by_cases hi : i ∈ s
      · exact le_antisymm (h i hi) (hx.1.1 i)
      · exact hx.2 i hi
    rw [hx.1.2] at h0
    exact one_ne_zero h0
  obtain ⟨j, hj1, hjs, hjv⟩ := TriangulationB.exists_edgeParametrisation hb
  let e := ContinuousLinearEquiv.ofFinrankEq (𝕜 := ℝ) (E := E)
    (F := Fin (Module.finrank ℝ E) → ℝ) (by simp)
  let q : (Fin n → ℝ) →L[ℝ] s.erase b → ℝ :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.1
  let v : Fin n → ℝ := Pi.single b 1
  have hqv : q v = 0 := funext fun i =>
    Pi.single_eq_of_ne (Finset.ne_of_mem_erase i.2) 1
  have hback : ∀ y ∈ closedFace s, v + j (q y) = y := fun y hy => by
    have h := hjv (y - v) (fun i hi => by
      simp [hy.2 i hi, v, Pi.single_eq_of_ne (show i ≠ b from fun h => hi (h ▸ hb))])
      (by simp [Finset.sum_sub_distrib, hy.1.2, v])
    have h' : (fun i : s.erase b => (y - v) i) = q y := by
      change q (y - v) = q y
      rw [map_sub, hqv, sub_zero]
    rw [h'] at h
    rw [h]; abel
  -- near `q x` the orthant lies in the simplex
  have hnear : ∀ᶠ c in 𝓝 (q x), (∀ i ∈ (Finset.univ : Finset (s.erase b)), 0 ≤ c i) →
      v + j c ∈ closedFace s ∩ U := by
    have hcont : Tendsto (fun c => v + j c) (𝓝 (q x)) (𝓝 x) := by
      have h := (continuous_const.add j.continuous).tendsto (q x) (f := fun c => v + j c)
      rwa [hback x hx] at h
    filter_upwards [hcont.eventually hU, (((continuous_apply b).tendsto x).comp
      hcont).eventually_const_lt hxb] with c hcU hcb hc
    refine ⟨TriangulationB.add_mem_closedFace (single_mem_closedFace hb) (hjs c).1 (hjs c).2
      fun i hi => ?_, hcU⟩
    rcases eq_or_ne i b with rfl | hib
    · exact hcb.le
    · have h := hj1 c ⟨i, Finset.mem_erase.2 ⟨hib, hi⟩⟩
      simp only at h
      rw [h, show v i = 0 from Pi.single_eq_of_ne hib 1, zero_add]
      exact hc _ (Finset.mem_univ _)
  obtain ⟨r, hr, hrN⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hnear
  let χ : ContDiffBump (q x) := ⟨r / 4, r / 2, by linarith, by linarith⟩
  obtain ⟨g, hg, hgf⟩ := exists_contDiff_extension_orthant (Finset.univ : Finset (s.erase b))
    (fun c => χ c • e (G (v + j c))) (fun c hc => by
      by_cases hcr : c ∈ Metric.ball (q x) r
      · have h1 : ContDiffOn ℝ ∞ (fun c => G (v + j c))
            ({c | ∀ i ∈ Finset.univ, 0 ≤ c i} ∩ Metric.ball (q x) r) :=
          hG.comp (contDiff_const.add j.contDiff).contDiffOn fun c hc =>
            hrN (Metric.ball_subset_closedBall hc.2) hc.1
        exact (χ.contDiff.contDiffAt.contDiffWithinAt).smul
          (e.contDiff.contDiffAt.comp_contDiffWithinAt c
            ((h1 c ⟨hc, hcr⟩).mono_of_mem_nhdsWithin
              (inter_mem_nhdsWithin _ (Metric.isOpen_ball.mem_nhds hcr))))
      · have h0 : (fun c => χ c • e (G (v + j c))) =ᶠ[𝓝 c] fun _ => 0 := by
          have h : c ∉ tsupport χ := fun h => hcr (by
            rw [χ.tsupport_eq] at h
            exact Metric.closedBall_subset_ball (by simp [χ]; linarith) h)
          filter_upwards [notMem_tsupport_iff_eventuallyEq.1 h] with y hy
          simp [hy]
        exact (contDiffAt_const.congr_of_eventuallyEq h0).contDiffWithinAt)
  refine ⟨fun y => e.symm (g (q y)), e.symm.contDiff.comp (hg.comp q.contDiff), ?_⟩
  filter_upwards [(q.continuous.tendsto x).eventually χ.eventuallyEq_one] with y hy hys
  rw [hgf (q y) fun i _ => hys.1.1 i, hy, hback y hys]
  simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A map with an injective differential on the directions of a closed simplex, of the dimension
of the target, takes points inside the simplex to the points of the ray in any direction that
leads inside. -/
theorem exists_mem_closedFace_of_direction {n : ℕ} {s : Finset (Fin n)} {x : Fin n → ℝ}
    (hx : x ∈ closedFace s) (hcard : s.card = finrank ℝ E + 1) {F : (Fin n → ℝ) → E}
    {L : (Fin n → ℝ) →L[ℝ] E} (hF : HasStrictFDerivAt F L x)
    (hinj : ∀ v : Fin n → ℝ, (∀ i, i ∉ s → v i = 0) → ∑ i, v i = 0 → L v = 0 → v = 0)
    {u : Fin n → ℝ} (hu : ∀ i, i ∉ s → u i = 0) (hu0 : ∑ i, u i = 0)
    (hpos : ∀ i ∈ s, x i = 0 → 0 < u i) {U : Set (Fin n → ℝ)} (hU : U ∈ 𝓝 x) :
    ∀ᶠ c in 𝓝[>] (0 : ℝ), ∃ y ∈ closedFace s ∩ U, (∀ i, i ∈ s ↔ 0 < y i) ∧
      F y = F x + c • L u := by
  classical
  obtain ⟨b, hb⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨j, hj1, hjs, hjv⟩ := TriangulationB.exists_edgeParametrisation hb
  have hA : Function.Injective (L.comp j) := by
    refine (injective_iff_map_eq_zero _).2 fun c hc => funext fun i => ?_
    have h0 := hinj (j c) (hjs c).1 (hjs c).2 hc
    simpa [hj1] using congrFun h0 i
  let e : (s.erase b → ℝ) ≃L[ℝ] E :=
    (LinearEquiv.ofInjectiveOfFinrankEq (L.comp j).toLinearMap hA
      (by rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Finset.card_erase_of_mem hb,
        hcard]; rfl)).toContinuousLinearEquiv
  have he : ∀ c, e c = L (j c) := fun c => rfl
  have hΦ : HasStrictFDerivAt (fun c => F (x + j c)) (e : (s.erase b → ℝ) →L[ℝ] E) 0 := by
    have h1 : HasStrictFDerivAt (fun c => x + j c) j 0 := j.hasStrictFDerivAt.const_add x
    have h2 : HasStrictFDerivAt F L (x + j 0) := by simpa using hF
    exact h2.comp (0 : s.erase b → ℝ) h1
  have h0 : F (x + j 0) = F x := by simp
  let γ : ℝ → (s.erase b → ℝ) := fun c => hΦ.localInverse _ e 0 (F x + c • L u)
  have hγ0 : γ 0 = 0 := by
    have := hΦ.localInverse_apply_image
    simp only [γ, zero_smul, add_zero]
    rwa [h0] at this
  have hγ : HasDerivAt γ (e.symm (L u)) 0 := by
    have h1 : HasDerivAt (fun c : ℝ => F x + c • L u) (L u) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (L u)).const_add (F x)
    have h2 := hΦ.to_localInverse.hasFDerivAt
    rw [h0] at h2
    exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h2 h1 (by simp)
  have hu' : j (e.symm (L u)) = u := by
    have : e.symm (L u) = fun i : s.erase b => u i := by
      rw [ContinuousLinearEquiv.symm_apply_eq, he, hjv u hu hu0]
    rw [this, hjv u hu hu0]
  have hδ : HasDerivAt (fun c => x + j (γ c)) u 0 := by
    have := (j.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ).const_add x
    rwa [hu'] at this
  have hcont : Tendsto (fun c => x + j (γ c)) (𝓝 0) (𝓝 x) := by
    have := hδ.continuousAt.tendsto
    simpa [hγ0] using this
  have hline : Tendsto (fun c : ℝ => F x + c • L u) (𝓝 0) (𝓝 (F (x + j 0))) := by
    rw [h0]
    simpa using (continuous_const.add (continuous_id.smul continuous_const)).tendsto (0 : ℝ)
      (f := fun c : ℝ => F x + c • L u)
  have hposc : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i ∈ s, 0 < (x + j (γ c)) i :=
    (eventually_all_finset s).2 fun i hi => by
      rcases (hx.1.1 i).eq_or_lt with h | h
      · have h1 := (hasDerivAt_pi.1 hδ i).tendsto_slope.mono_left
          (nhdsWithin_mono 0 fun c (hc : 0 < c) => hc.ne')
        filter_upwards [h1.eventually_const_lt (hpos i hi h.symm), self_mem_nhdsWithin]
          with c hc (hc0 : 0 < c)
        rw [slope_def_field] at hc
        have h2 := (div_pos_iff_of_pos_right (by simpa using hc0)).1 hc
        simpa [hγ0, ← h] using h2
      · exact eventually_nhdsWithin_of_eventually_nhds
          (((continuous_apply i).tendsto x |>.comp hcont).eventually_const_lt h)
  filter_upwards [hposc, eventually_nhdsWithin_of_eventually_nhds (hcont.eventually hU),
    eventually_nhdsWithin_of_eventually_nhds (hline.eventually hΦ.eventually_right_inverse)]
    with c hc hcU hcF
  refine ⟨x + j (γ c), ⟨TriangulationB.add_mem_closedFace hx (hjs _).1 (hjs _).2
    fun i hi => (hc i hi).le, hcU⟩, fun i => ⟨hc i, fun hi => by_contra fun his => ?_⟩, hcF⟩
  simp [hx.2 i his, (hjs (γ c)).1 i his] at hi

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] {T : TriangulationB M}

/-- Near each of its points a closed simplex of a smooth triangulation of a manifold without
boundary is the restriction of a smooth map of a neighbourhood, whose differential is injective
on the directions of the simplex. -/
theorem exists_contMDiffAt_extension [IsManifold I ∞ M] (hT : T.IsOfClass I ∞)
    (hint : ∀ p : M, I.IsInteriorPoint p)
    (x : T.complex.stdRealization) {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces)
    (hx : (x : Fin T.numVertices → ℝ) ∈ closedFace s) :
    ∃ g : (Fin T.numVertices → ℝ) → M,
      ContMDiffAt 𝓘(ℝ, Fin T.numVertices → ℝ) I ∞ g x ∧
      (∀ᶠ y : T.complex.stdRealization in 𝓝 x, (y : Fin T.numVertices → ℝ) ∈ closedFace s →
        g y = T.toHomeomorph y) ∧
      ∀ v : Fin T.numVertices → ℝ, (∀ i, i ∉ s → v i = 0) → ∑ i, v i = 0 →
        mfderiv 𝓘(ℝ, Fin T.numVertices → ℝ) I g x v = 0 → v = 0 := by
  obtain ⟨k, hk, hksm, hkinj⟩ := hT.2 s hs
  set p := k x with hp
  obtain ⟨U, hU, hUeq⟩ := continuousOn_iff'.1 hksm.continuousOn _ (chartAt H p).open_source
  have hxU : (x : Fin T.numVertices → ℝ) ∈ U :=
    (hUeq.subset ⟨by simp [mem_preimage, hp], hx⟩).1
  have hG : ContDiffOn ℝ ∞ (extChartAt I p ∘ k) (closedFace s ∩ U) :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_extChartAt (n := ∞)).comp
      (hksm.mono inter_subset_left) fun y hy => (hUeq.symm.subset ⟨hy.2, hy.1⟩).1)
  obtain ⟨h, hh, hhk⟩ := exists_contDiff_extension_closedFace hx (hU.mem_nhds hxU) hG
  have hhx : h x = extChartAt I p p := hhk.self_of_nhds hx
  have htarget : (extChartAt I p).target ∈ 𝓝 (h x) := by
    have := extChartAt_target_mem_nhdsWithin (I := I) p
    rwa [nhdsWithin_eq_nhds.2 (range_mem_nhds_isInteriorPoint (hint p)), ← hhx] at this
  let g : (Fin T.numVertices → ℝ) → M := (extChartAt I p).symm ∘ h
  have hgk : ∀ᶠ y in 𝓝 (x : Fin T.numVertices → ℝ), y ∈ closedFace s → g y = k y := by
    filter_upwards [hhk, hU.mem_nhds hxU] with y hy hyU hys
    simp only [g, Function.comp_apply, hy hys]
    exact (extChartAt I p).left_inv (by
      simpa using (hUeq.symm.subset ⟨hyU, hys⟩).1)
  have hgsm : ContMDiffAt 𝓘(ℝ, Fin T.numVertices → ℝ) I ∞ g x := by
    refine ContMDiffAt.comp (x : Fin T.numVertices → ℝ) ?_ hh.contMDiff.contMDiffAt
    exact (contMDiffOn_extChartAt_symm p).contMDiffAt htarget
  refine ⟨g, hgsm, ?_, fun v hv hv0 h0 => hkinj x hx _ ?_ v hv hv0 h0⟩
  · exact ((continuous_subtype_val.tendsto x).eventually hgk).mono fun y hy hys =>
      (hy hys).trans (hk y hys)
  · refine (hgsm.mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt.congr_of_eventuallyEq
      ?_ (hgk.self_of_nhds hx).symm
    exact eventually_nhdsWithin_iff.2 (hgk.mono fun y hy hys => (hy hys).symm)

/-- **Injectivity on the star.**  The differentials at a point `x` of the simplices of a
triangulation, each injective on the directions of its simplex, form one injective map on the
star of `x`, in a manifold without boundary. -/
theorem eq_of_differential_eq [IsManifold I 1 M] (hT : T.IsOfClass I 1)
    (hint : ∀ p : M, I.IsInteriorPoint p)
    (x : T.complex.stdRealization)
    (L : Finset (Fin T.numVertices) → (Fin T.numVertices → ℝ) →L[ℝ] E)
    (hinj : ∀ s ∈ T.complex.faces, (x : Fin T.numVertices → ℝ) ∈ closedFace s →
      ∀ v, (∀ i, i ∉ s → v i = 0) → ∑ i, v i = 0 → L s v = 0 → v = 0)
    (hcompat : ∀ s ∈ T.complex.faces, ∀ t ∈ T.complex.faces,
      (x : Fin T.numVertices → ℝ) ∈ closedFace s → (x : Fin T.numVertices → ℝ) ∈ closedFace t →
        ∀ d, (x : Fin T.numVertices → ℝ) + d ∈ closedFace s →
          (x : Fin T.numVertices → ℝ) + d ∈ closedFace t → L s d = L t d)
    (hdisj : ∀ s ∈ T.complex.faces, ∀ t ∈ T.complex.faces, s.card = finrank ℝ E + 1 →
      t.card = finrank ℝ E + 1 → (x : Fin T.numVertices → ℝ) ∈ closedFace s →
      (x : Fin T.numVertices → ℝ) ∈ closedFace t →
      ∀ u v, (∀ i, i ∉ s → u i = 0) → ∑ i, u i = 0 →
        (∀ i ∈ s, (x : Fin T.numVertices → ℝ) i = 0 → 0 < u i) →
        (∀ i, i ∉ t → v i = 0) → ∑ i, v i = 0 →
        (∀ i ∈ t, (x : Fin T.numVertices → ℝ) i = 0 → 0 < v i) → L s u = L t v → s = t)
    {s t : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces) (ht : t ∈ T.complex.faces)
    (hxs : (x : Fin T.numVertices → ℝ) ∈ closedFace s)
    (hxt : (x : Fin T.numVertices → ℝ) ∈ closedFace t) {y z : Fin T.numVertices → ℝ}
    (hy : y ∈ closedFace s) (hz : z ∈ closedFace t)
    (h : L s (y - (x : Fin T.numVertices → ℝ)) = L t (z - (x : Fin T.numVertices → ℝ))) :
    y = z := by
  classical
  set X : Fin T.numVertices → ℝ := (x : Fin T.numVertices → ℝ) with hX
  let σ : Finset (Fin T.numVertices) := Finset.univ.filter fun i => X i ≠ 0
  have hσ : ∀ {i}, i ∈ σ ↔ X i ≠ 0 := by simp [σ]
  have hσ0 : ∀ {i}, i ∉ σ → X i = 0 := fun hi => not_not.1 (mt hσ.2 hi)
  have hthr : ∀ {r : Finset (Fin T.numVertices)}, X ∈ closedFace r ↔ σ ⊆ r := fun {r} =>
    ⟨fun hr i hi => by_contra fun hir => hσ.1 hi (hr.2 i hir),
      fun hr => ⟨hxs.1, fun i hi => hσ0 fun h => hi (hr h)⟩⟩
  have hXpos : ∀ i ∈ σ, 0 < X i := fun i hi => lt_of_le_of_ne (hxs.1.1 i) (hσ.1 hi).symm
  obtain ⟨b, hb⟩ : σ.Nonempty := by
    by_contra hne
    have h0 : ∑ i, X i = 0 := Finset.sum_eq_zero fun i _ => hσ0 fun hi => hne ⟨i, hi⟩
    rw [hxs.1.2] at h0
    exact one_ne_zero h0
  -- on the directions of the carrier all differentials agree
  have hdir : ∀ {r r' : Finset (Fin T.numVertices)}, r ∈ T.complex.faces → r' ∈ T.complex.faces →
      σ ⊆ r → σ ⊆ r' → ∀ d : Fin T.numVertices → ℝ, (∀ i, i ∉ σ → d i = 0) → ∑ i, d i = 0 →
        L r d = L r' d := by
    intro r r' hr hr' hσr hσr' d hd hd0
    have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i ∈ σ, 0 ≤ X i + (c • d) i :=
      (eventually_all_finset σ).2 fun i hi => eventually_nhdsWithin_of_eventually_nhds
        (((continuous_const.add (continuous_id.mul continuous_const)).tendsto (0 : ℝ)
          |>.eventually_const_lt (by simpa using hXpos i hi)).mono fun c hc => le_of_lt hc)
    obtain ⟨c, hc, hc0⟩ := (hev.and self_mem_nhdsWithin).exists
    have hmem : X + c • d ∈ closedFace σ := TriangulationB.add_mem_closedFace
      (hthr.2 subset_rfl) (fun i hi => by simp [hd i hi]) (by simp [← Finset.mul_sum, hd0]) hc
    have h1 := hcompat r hr r' hr' (hthr.2 hσr) (hthr.2 hσr') (c • d)
      (closedFace_mono hσr hmem) (closedFace_mono hσr' hmem)
    rw [map_smul, map_smul] at h1
    exact smul_right_injective E (ne_of_gt hc0) h1
  obtain ⟨t₀, ht₀, hc₀, hst₀⟩ := hT.exists_top_superset hint hs
  have hσt₀ : σ ⊆ t₀ := (hthr.1 hxs).trans hst₀
  obtain ⟨j, hj1, hjs, hjv⟩ := TriangulationB.exists_edgeParametrisation hb
  let V : Submodule ℝ E := LinearMap.range ((L t₀).comp j).toLinearMap
  have hVcl : IsClosed (V : Set E) := V.closed_of_finiteDimensional
  have hV : ∀ {r : Finset (Fin T.numVertices)}, r ∈ T.complex.faces → σ ⊆ r →
      ∀ d : Fin T.numVertices → ℝ, (∀ i, i ∉ σ → d i = 0) → ∑ i, d i = 0 → L r d ∈ V :=
    fun hr hσr d hd hd0 => ⟨fun i => d i, by
      rw [hdir hr ht₀ hσr hσt₀ d hd hd0]
      exact congrArg (L t₀) (hjv d hd hd0)⟩
  have hVd : ∀ w ∈ V, ∀ r ∈ T.complex.faces, σ ⊆ r →
      ∃ d : Fin T.numVertices → ℝ, (∀ i, i ∉ σ → d i = 0) ∧ ∑ i, d i = 0 ∧ L r d = w := by
    rintro _ ⟨c, rfl⟩ r hr hσr
    exact ⟨j c, (hjs c).1, (hjs c).2, hdir hr ht₀ hσr hσt₀ _ (hjs c).1 (hjs c).2⟩
  have hVrank : finrank ℝ V + 1 = σ.card := by
    have hA : Function.Injective ((L t₀).comp j).toLinearMap :=
      (injective_iff_map_eq_zero _).2 fun c hc => funext fun i => by
        simpa [hj1] using congrFun (hinj t₀ ht₀ (hthr.2 hσt₀) (j c)
          (fun i hi => (hjs c).1 i fun h => hi (hσt₀ h)) (hjs c).2 hc) i
    rw [LinearMap.finrank_range_of_inj hA, Module.finrank_fintype_fun_eq_card, Fintype.card_coe,
      Finset.card_erase_add_one hb]
  let comb : (Fin T.numVertices → ℝ) → Fin T.numVertices → ℝ := fun z => z - (∑ i, z i) • X
  have hcomb : ∀ {r : Finset (Fin T.numVertices)}, σ ⊆ r → ∀ z : Fin T.numVertices → ℝ,
      (∀ i, i ∉ r → z i = 0) → (∀ i, i ∉ r → comb z i = 0) ∧ ∑ i, comb z i = 0 :=
    fun hσr z hz => ⟨fun i hi => by simp [comb, hz i hi, hσ0 fun h => hi (hσr h)], by
      simp [comb, Finset.sum_sub_distrib, ← Finset.mul_sum, hxs.1.2]⟩
  have hcomb0 : ∀ (z : Fin T.numVertices → ℝ) (i : Fin T.numVertices), i ∉ σ → comb z i = z i :=
    fun z i hi => by simp [comb, hσ0 hi]
  let a : Fin T.numVertices → E ⧸ V := fun w => V.mkQ (L (insert w σ) (Pi.single w 1 - X))
  have hlin : ∀ {r : Finset (Fin T.numVertices)}, r ∈ T.complex.faces → σ ⊆ r →
      ∀ z : Fin T.numVertices → ℝ, (∀ i, i ∉ r → z i = 0) →
        ∑ i, z i • a i = V.mkQ (L r (comb z)) := by
    intro r hr hσr z hz
    have h1 : comb z = ∑ i, z i • (Pi.single i 1 - X) := by
      funext l
      simp [comb, Finset.sum_apply, mul_sub, Finset.sum_sub_distrib, Pi.single_apply,
        Finset.sum_mul]
    rw [h1, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i ∈ r
    · rw [map_smul, map_smul]
      have hins : insert i σ ⊆ r := Finset.insert_subset hi hσr
      refine congrArg (fun w => z i • V.mkQ w) (hcompat _ ((T.complex.isRelLowerSet_faces hr).2 hins
        (Finset.insert_nonempty _ _)) r hr (hthr.2 (Finset.subset_insert i σ)) (hthr.2 hσr) _ ?_ ?_)
      all_goals rw [add_sub_cancel]
      exacts [single_mem_closedFace (Finset.mem_insert_self i σ), single_mem_closedFace hi]
    · simp [hz i hi]
  let S : Finset (Finset (Fin T.numVertices)) :=
    (Finset.univ.filter fun r => r ∈ T.complex.faces ∧ r.card = finrank ℝ E + 1 ∧ σ ⊆ r).image
      (· \ σ)
  have hS : ∀ {q}, q ∈ S → ∃ r ∈ T.complex.faces, r.card = finrank ℝ E + 1 ∧ σ ⊆ r ∧
      r \ σ = q := fun hq => by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨r, (Finset.mem_filter.1 hr).2.1, (Finset.mem_filter.1 hr).2.2.1,
      (Finset.mem_filter.1 hr).2.2.2, rfl⟩
  have hS' : ∀ {r}, r ∈ T.complex.faces → r.card = finrank ℝ E + 1 → σ ⊆ r → r \ σ ∈ S :=
    fun hr hc hσr => Finset.mem_image_of_mem _ (Finset.mem_filter.2
      ⟨Finset.mem_univ _, hr, hc, hσr⟩)
  have hoff : ∀ {r : Finset (Fin T.numVertices)} {z : Fin T.numVertices → ℝ},
      (∀ i ∉ r \ σ, z i = 0) → ∀ i, i ∉ r → z i = 0 := fun hz i hi =>
    hz i fun h => hi (Finset.mem_sdiff.1 h).1
  have hfan := (Fan.injOn_and_surjOn_of_ridges a S ⟨_, hS' ht₀ hc₀ hσt₀⟩ (fun q hq => ?_)
    (fun q hq z hz h0 => ?_) (fun q hq q' hq' y z hy hy0 hz hz0 hyz => ?_)
    (fun q hq i hi => ?_)).1
  · -- the coefficients off the carrier agree, so both points lie in the closed simplex `s`
    have hcut : ∀ {r : Finset (Fin T.numVertices)}, r ∈ T.complex.faces → σ ⊆ r →
        ∀ w ∈ closedFace r, ((fun i => if i ∈ σ then 0 else w i) ∈
          {z : Fin T.numVertices → ℝ | (∀ i, 0 ≤ z i) ∧ ∃ q ∈ S, ∀ i ∉ q, z i = 0}) ∧
        ∑ i, (if i ∈ σ then 0 else w i) • a i = V.mkQ (L r (w - X)) := by
      intro r hr hσr w hw
      obtain ⟨r', hr', hc', hrr'⟩ := hT.exists_top_superset hint hr
      have h0 : ∀ i, i ∉ r → (if i ∈ σ then 0 else w i) = 0 := fun i hi => by
        simp [hw.2 i hi]
      refine ⟨⟨fun i => ?_, _, hS' hr' hc' (hσr.trans hrr'), fun i hi => ?_⟩, ?_⟩
      · dsimp only
        split_ifs
        exacts [le_rfl, hw.1.1 i]
      · by_cases hiσ : i ∈ σ
        · exact if_pos hiσ
        · exact h0 i fun h => hi (Finset.mem_sdiff.2 ⟨hrr' h, hiσ⟩)
      · rw [hlin hr hσr _ h0, ← sub_eq_zero, ← map_sub, ← map_sub, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        obtain ⟨-, k2⟩ := hcomb hσr _ h0
        refine hV hr hσr _ (fun i hi => ?_) ?_
        · simp only [Pi.sub_apply]
          rw [hcomb0 _ i hi, if_neg hi, hσ0 hi]
          ring
        · simp only [Pi.sub_apply, Finset.sum_sub_distrib, k2, hw.1.2, hxs.1.2]
          ring
    obtain ⟨hy1, hy2⟩ := hcut hs (hthr.1 hxs) y hy
    obtain ⟨hz1, hz2⟩ := hcut ht (hthr.1 hxt) z hz
    have heq := hfan hy1 hz1 (hy2.trans ((congrArg V.mkQ h).trans hz2.symm))
    have hoffσ : ∀ i, i ∉ σ → y i = z i := fun i hi => by
      simpa [hi] using congrFun heq i
    have hzs : z ∈ closedFace s := ⟨hz.1, fun i hi => by
      rw [← hoffσ i fun h => hi (hthr.1 hxs h), hy.2 i hi]⟩
    rw [← hcompat s hs t ht hxs hxt (z - X) (by rwa [add_sub_cancel]) (by rwa [add_sub_cancel]),
      ← sub_eq_zero, ← map_sub, sub_sub_sub_cancel_right] at h
    exact sub_eq_zero.1 (hinj s hs hxs (y - z) (fun i hi => by simp [hy.2 i hi, hzs.2 i hi])
      (by simp [Finset.sum_sub_distrib, hy.1.2, hz.1.2]) h)
  · obtain ⟨r, -, hc, hσr, rfl⟩ := hS hq
    have h1 := V.finrank_quotient_add_finrank
    have h2 := Finset.card_sdiff_of_subset hσr
    have h3 := Finset.card_le_card hσr
    omega
  · obtain ⟨r, hr, -, hσr, rfl⟩ := hS hq
    rw [hlin hr hσr z (hoff hz), Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨d, hd, hd0, hLd⟩ := hVd _ h0 r hr hσr
    obtain ⟨k1, k2⟩ := hcomb hσr z (hoff hz)
    have h4 := hinj r hr (hthr.2 hσr) (comb z - d) (fun i hi => by
      simp [k1 i hi, hd i fun h => hi (hσr h)]) (by simp [Finset.sum_sub_distrib, k2, hd0])
      (by rw [map_sub, hLd, sub_self])
    funext i
    by_cases hi : i ∈ σ
    · exact hz i fun h => (Finset.mem_sdiff.1 h).2 hi
    · have := congrFun h4 i
      simpa [hcomb0 z i hi, hd i hi] using this
  · obtain ⟨r, hr, hcr, hσr, rfl⟩ := hS hq
    obtain ⟨r', hr', hcr', hσr', rfl⟩ := hS hq'
    rw [hlin hr hσr y (hoff hy0), hlin hr' hσr' z (hoff hz0), ← sub_eq_zero, ← map_sub,
      Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hyz
    obtain ⟨d, hd, hd0, hLd⟩ := hVd _ hyz r hr hσr
    obtain ⟨k1, k2⟩ := hcomb hσr y (hoff hy0)
    obtain ⟨k3, k4⟩ := hcomb hσr' z (hoff hz0)
    refine congrArg (· \ σ) (hdisj r hr r' hr' hcr hcr' (hthr.2 hσr) (hthr.2 hσr') (comb y - d)
      (comb z) (fun i hi => by simp [k1 i hi, hd i fun h => hi (hσr h)])
      (by simp [Finset.sum_sub_distrib, k2, hd0]) (fun i hi hXi => ?_) k3 k4
      (fun i hi hXi => ?_) (by rw [map_sub, hLd, sub_sub_cancel]))
    · have hiσ : i ∉ σ := fun h => hσ.1 h hXi
      simpa [hcomb0 y i hiσ, hd i hiσ] using hy i (Finset.mem_sdiff.2 ⟨hi, hiσ⟩)
    · have hiσ : i ∉ σ := fun h => hσ.1 h hXi
      simpa [hcomb0 z i hiσ] using hz i (Finset.mem_sdiff.2 ⟨hi, hiσ⟩)
  · obtain ⟨r, hr, hcr, hσr, rfl⟩ := hS hq
    obtain ⟨hir, hiσ⟩ := Finset.mem_sdiff.1 hi
    have hσe : σ ⊆ r.erase i := fun l hl => Finset.mem_erase.2 ⟨fun e => hiσ (e ▸ hl), hσr hl⟩
    obtain ⟨τ, hτ, hτc, hne, hsub⟩ := hT.exists_ridge_mate hint hr hir ⟨b, hσe hb⟩
    refine ⟨τ \ σ, hS' hτ hτc (hσe.trans hsub), fun he => hne ?_, fun l hl => ?_⟩
    · rw [← Finset.sdiff_union_of_subset (hσe.trans hsub), he, Finset.sdiff_union_of_subset hσr]
    · obtain ⟨hli, hl⟩ := Finset.mem_erase.1 hl
      obtain ⟨hlr, hlσ⟩ := Finset.mem_sdiff.1 hl
      exact Finset.mem_sdiff.2 ⟨hsub (Finset.mem_erase.2 ⟨hli, hlr⟩), hlσ⟩

variable (I T) in
/-- **Munkres' condition.**  The homeomorphism of the triangulation `T` is a smooth immersion of
the complex.  At every point `x` there are maps `g s` into `M`, one for each simplex `s` through
`x`, which are smooth near `x` and extend the restriction of the homeomorphism to the closed
simplex `s`; and their differentials at `x` together are injective on the star of `x`: if the
differential of `g s` at `y - x` is that of `g t` at `z - x`, for points `y` and `z` of the closed
simplices `s` and `t` through `x`, then `y = z`. -/
def IsSmoothImmersion : Prop :=
  ∀ x : T.complex.stdRealization,
    ∃ g : Finset (Fin T.numVertices) → (Fin T.numVertices → ℝ) → M,
      (∀ s ∈ T.complex.faces, (x : Fin T.numVertices → ℝ) ∈ closedFace s →
        ContMDiffAt 𝓘(ℝ, Fin T.numVertices → ℝ) I ∞ (g s) x ∧
        ∀ᶠ y : T.complex.stdRealization in 𝓝 x, (y : Fin T.numVertices → ℝ) ∈ closedFace s →
          g s y = T.toHomeomorph y) ∧
      ∀ s ∈ T.complex.faces, ∀ t ∈ T.complex.faces,
        (x : Fin T.numVertices → ℝ) ∈ closedFace s → (x : Fin T.numVertices → ℝ) ∈ closedFace t →
        ∀ y ∈ closedFace s, ∀ z ∈ closedFace t,
          (mfderiv 𝓘(ℝ, Fin T.numVertices → ℝ) I (g s) x (y - (x : Fin T.numVertices → ℝ)) : E) =
            mfderiv 𝓘(ℝ, Fin T.numVertices → ℝ) I (g t) x (z - (x : Fin T.numVertices → ℝ)) →
              y = z

/-- A smooth triangulation of a manifold without boundary satisfies Munkres' condition. -/
theorem isSmoothImmersion_of_isOfClass [IsManifold I ∞ M] (hint : ∀ p : M, I.IsInteriorPoint p)
    (hT : T.IsOfClass I ∞) : IsSmoothImmersion I T := by
  classical
  intro x
  have hex : ∀ s : Finset (Fin T.numVertices), ∃ g : (Fin T.numVertices → ℝ) → M,
      s ∈ T.complex.faces → (x : Fin T.numVertices → ℝ) ∈ closedFace s →
      ContMDiffAt 𝓘(ℝ, Fin T.numVertices → ℝ) I ∞ g x ∧
      (∀ᶠ y : T.complex.stdRealization in 𝓝 x, (y : Fin T.numVertices → ℝ) ∈ closedFace s →
        g y = T.toHomeomorph y) ∧
      ∀ v : Fin T.numVertices → ℝ, (∀ i, i ∉ s → v i = 0) → ∑ i, v i = 0 →
        mfderiv 𝓘(ℝ, Fin T.numVertices → ℝ) I g x v = 0 → v = 0 := fun s => by
    by_cases h : s ∈ T.complex.faces ∧ (x : Fin T.numVertices → ℝ) ∈ closedFace s
    · obtain ⟨g, hg⟩ := exists_contMDiffAt_extension hT hint x h.1 h.2
      exact ⟨g, fun _ _ => hg⟩
    · exact ⟨fun _ => T.toHomeomorph x, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose g hg using hex
  refine ⟨g, fun s hs hx => ⟨(hg s hs hx).1, (hg s hs hx).2.1⟩, ?_⟩
  have hT1 : T.IsOfClass I 1 := ⟨le_rfl, fun s hs => by
    obtain ⟨g, h1, h2, h3⟩ := hT.2 s hs
    exact ⟨g, h1, h2.of_le (by simp), h3⟩⟩
  set p := T.toHomeomorph x with hp
  have hgx : ∀ s ∈ T.complex.faces, (x : Fin T.numVertices → ℝ) ∈ closedFace s → g s x = p :=
    fun s hs hx => (hg s hs hx).2.1.self_of_nhds hx
  let L : Finset (Fin T.numVertices) → (Fin T.numVertices → ℝ) →L[ℝ] E := fun s =>
    mfderiv 𝓘(ℝ, Fin T.numVertices → ℝ) I (g s) x
  have hL : ∀ s ∈ T.complex.faces, (x : Fin T.numVertices → ℝ) ∈ closedFace s →
      HasStrictFDerivAt (extChartAt I p ∘ g s) (L s) x := fun s hs hx => by
    have h1 : HasFDerivAt (extChartAt I (g s x) ∘ g s) (L s) x := by
      have h0 := ((hg s hs hx).1.mdifferentiableAt (by simp)).hasMFDerivAt.2
      simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
        PartialEquiv.refl_coe, Function.comp_id, id_eq, modelWithCornersSelf_coe, range_id] at h0
      exact hasFDerivWithinAt_univ.1 h0
    rw [hgx s hs hx] at h1
    have h2 : ContMDiffAt I 𝓘(ℝ, E) ∞ (extChartAt I p) (g s x) :=
      contMDiffAt_extChartAt' (by rw [hgx s hs hx]; exact mem_chart_source H p)
    exact ((h2.comp (x : Fin T.numVertices → ℝ) (hg s hs hx).1).contDiffAt).hasStrictFDerivAt' h1
      (by simp)
  -- near `x` the maps `g s` are the triangulation on the closed simplices
  have hnear : ∀ s ∈ T.complex.faces, (x : Fin T.numVertices → ℝ) ∈ closedFace s →
      ∀ᶠ b in 𝓝 (x : Fin T.numVertices → ℝ), ∀ y : T.complex.stdRealization,
        (y : Fin T.numVertices → ℝ) = b → (y : Fin T.numVertices → ℝ) ∈ closedFace s →
          g s y = T.toHomeomorph y ∧ T.toHomeomorph y ∈ (chartAt H p).source := fun s hs hx => by
    rw [← eventually_comap, ← nhds_subtype_eq_comap (h := x.2)]
    filter_upwards [(hg s hs hx).2.1, (T.toHomeomorph.continuous.tendsto x).eventually
      ((chartAt H p).open_source.mem_nhds (mem_chart_source H p))] with y h1 h2 h3
    exact ⟨h1 h3, h2⟩
  intro s hs t ht hxs hxt y hy z hz h
  refine eq_of_differential_eq hT1 hint x L (fun s hs hx => (hg s hs hx).2.2) ?_ ?_ hs ht hxs hxt
    hy hz h
  · intro s hs t ht hxs hxt d hds hdt
    let G : (Fin T.numVertices → ℝ) → E := fun y =>
      if h : y ∈ T.complex.stdRealization then extChartAt I p (T.toHomeomorph ⟨y, h⟩) else 0
    have hG : ∀ s ∈ T.complex.faces, (x : Fin T.numVertices → ℝ) ∈ closedFace s →
        HasFDerivWithinAt G (L s) (closedFace s) x := fun s hs hx => by
      have hev : ∀ᶠ y in 𝓝 (x : Fin T.numVertices → ℝ), y ∈ closedFace s →
          G y = (extChartAt I p ∘ g s) y := by
        filter_upwards [hnear s hs hx] with y hy hys
        have hmem := closedFace_subset_realization T.complex hs hys
        simp only [G, dif_pos hmem, Function.comp_apply]
        exact congrArg _ (hy ⟨y, hmem⟩ rfl hys).1.symm
      exact (hL s hs hx).hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq
        (eventually_nhdsWithin_iff.2 hev) (hev.self_of_nhds hx)
    exact TriangulationB.fderiv_eq_on_common (hG s hs hxs) (hG t ht hxt) (fun _ _ => rfl) hxs hxt
      hds hdt
  · intro s hs t ht hcs hct hxs hxt u v hu hu0 hup hv hv0 hvp huv
    obtain ⟨c, ⟨y, ⟨hys, hyU⟩, hysup, hyF⟩, ⟨z, ⟨hzt, hzU⟩, hzsup, hzF⟩⟩ :=
      ((exists_mem_closedFace_of_direction hxs hcs (hL s hs hxs) (hg s hs hxs).2.2 hu hu0 hup
        (hnear s hs hxs)).and (exists_mem_closedFace_of_direction hxt hct (hL t ht hxt)
          (hg t ht hxt).2.2 hv hv0 hvp (hnear t ht hxt))).exists
    have hmy := closedFace_subset_realization T.complex hs hys
    have hmz := closedFace_subset_realization T.complex ht hzt
    obtain ⟨hy1, hy2⟩ := hyU ⟨y, hmy⟩ rfl hys
    obtain ⟨hz1, hz2⟩ := hzU ⟨z, hmz⟩ rfl hzt
    simp only [Function.comp_apply, hgx s hs hxs, hgx t ht hxt] at hyF hzF
    have heq : T.toHomeomorph ⟨y, hmy⟩ = T.toHomeomorph ⟨z, hmz⟩ :=
      (extChartAt I p).injOn (by simpa using hy2) (by simpa using hz2) (by
        rw [← hy1, ← hz1, hyF, hzF, huv])
    have hyz : y = z := congrArg Subtype.val (T.toHomeomorph.injective heq)
    ext i
    rw [hysup, hzsup, hyz]

omit [FiniteDimensional ℝ E] in
/-- A triangulation with Munkres' condition is smooth. -/
theorem isOfClass_of_isSmoothImmersion [IsManifold I ∞ M] (h : IsSmoothImmersion I T) :
    T.IsOfClass I ∞ := by
  classical
  refine ⟨by simp, fun s hs => ?_⟩
  obtain ⟨m, hm, hmpos, -⟩ := TriangulationB.exists_barycentre hs
  let g₀ : (Fin T.numVertices → ℝ) → M := fun y =>
    if hy : y ∈ T.complex.stdRealization then T.toHomeomorph ⟨y, hy⟩ else T.toHomeomorph m
  have hg₀ : ∀ y : T.complex.stdRealization, g₀ y = T.toHomeomorph y := fun y => dif_pos y.2
  have key : ∀ y (hy : y ∈ closedFace s), ∃ g : (Fin T.numVertices → ℝ) → M,
      ContMDiffAt 𝓘(ℝ, Fin T.numVertices → ℝ) I ∞ g y ∧ g₀ =ᶠ[𝓝[closedFace s] y] g ∧
      ∀ z ∈ closedFace s, ∀ z' ∈ closedFace s,
        (mfderiv 𝓘(ℝ, Fin T.numVertices → ℝ) I g y (z - y) : E) =
          mfderiv 𝓘(ℝ, Fin T.numVertices → ℝ) I g y (z' - y) → z = z' := by
    intro y hy
    have hmem := closedFace_subset_realization T.complex hs hy
    obtain ⟨g, hg, hinj⟩ := h ⟨y, hmem⟩
    obtain ⟨hgs, hgT⟩ := hg s hs hy
    rw [nhds_subtype_eq_comap, eventually_comap] at hgT
    refine ⟨g s, hgs, eventually_nhdsWithin_iff.2 (hgT.mono fun b hb hbs => ?_), fun z hz z' hz' =>
      hinj s hs s hs hy hy z hz z' hz'⟩
    exact (hg₀ ⟨b, closedFace_subset_realization T.complex hs hbs⟩).trans (hb _ rfl hbs).symm
  refine ⟨g₀, fun y _ => hg₀ y, fun y hy => ?_, fun y hy L hL v hv hv0 hLv => ?_⟩
  · obtain ⟨g, hg, heq, -⟩ := key y hy
    exact hg.contMDiffWithinAt.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hy)
  · obtain ⟨g, hg, heq, hinj⟩ := key y hy
    have hD : HasMFDerivWithinAt 𝓘(ℝ, Fin T.numVertices → ℝ) I g₀ (closedFace s) y
        (mfderiv 𝓘(ℝ, Fin T.numVertices → ℝ) I g y) :=
      (hg.mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt.congr_of_eventuallyEq heq
        (heq.self_of_nhdsWithin hy)
    let L₁ : (Fin T.numVertices → ℝ) →L[ℝ] E := L
    let D₁ : (Fin T.numVertices → ℝ) →L[ℝ] E := mfderiv 𝓘(ℝ, Fin T.numVertices → ℝ) I g y
    have hL' := hL.2
    have hD' := hD.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, Function.comp_id, id_eq, modelWithCornersSelf_coe, range_id,
      preimage_id, inter_univ] at hL' hD'
    have hLD : ∀ d, y + d ∈ closedFace s → L₁ d = D₁ d := fun d hd =>
      TriangulationB.fderiv_eq_on_common (L := L₁) (L' := D₁) hL' hD' (fun _ _ => rfl) hy hy hd hd
    obtain ⟨c, hc, hc0⟩ : ∃ c : ℝ, (m : Fin T.numVertices → ℝ) + c • v ∈ closedFace s ∧ 0 < c := by
      have hev : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i ∈ s, 0 ≤ (m : Fin T.numVertices → ℝ) i + (c • v) i :=
        (eventually_all_finset s).2 fun i hi => eventually_nhdsWithin_of_eventually_nhds
          (((continuous_const.add (continuous_id.mul continuous_const)).tendsto (0 : ℝ)
            |>.eventually_const_lt (by simpa using hmpos i hi)).mono fun c hc => le_of_lt hc)
      obtain ⟨c, hc, hc0⟩ := (hev.and self_mem_nhdsWithin).exists
      exact ⟨c, TriangulationB.add_mem_closedFace hm (fun i hi => by simp [hv i hi])
        (by simp [← Finset.mul_sum, hv0]) hc, hc0⟩
    have h0 : D₁ (m + c • v - y) = D₁ (m - y) := by
      rw [← hLD _ (by rwa [add_sub_cancel]), ← hLD _ (by rwa [add_sub_cancel]), ← sub_eq_zero,
        ← map_sub, sub_sub_sub_cancel_right, add_sub_cancel_left, map_smul,
        show L₁ v = 0 from hLv, smul_zero]
    have h1 := hinj _ hc _ hm h0
    have h2 : c • v = 0 := by simpa using h1
    exact (smul_eq_zero.1 h2).resolve_left hc0.ne'

/-- **The smooth triangulations are those of Munkres**, on a manifold without boundary. -/
theorem isOfClass_iff_isSmoothImmersion [IsManifold I ∞ M] [BoundarylessManifold I M] :
    T.IsOfClass I ∞ ↔ IsSmoothImmersion I T :=
  ⟨isSmoothImmersion_of_isOfClass fun _ => BoundarylessManifold.isInteriorPoint,
    isOfClass_of_isSmoothImmersion⟩

end Checks
