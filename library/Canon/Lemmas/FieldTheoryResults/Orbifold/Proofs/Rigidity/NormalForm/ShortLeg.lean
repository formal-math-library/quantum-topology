/-
Short legs of spread squares.
-/
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.NormalForm.LegVectors
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.NormalForm.Moved
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Rigidity.NormalForm.Profiles

/-!
# Short legs

The short legs of scale `e` of a spread square run straight out of the ports, turn their framing
away from the front, descend, and join the legs of the model near the faces.  They depend on
nothing but the square and horizontal vectors that turn away from the outward directions, so a
path of spread squares with such vectors carries the short legs of its start to those of its end.

## Main definitions

* `FieldTheoryResults.Orbifold.Rigidity.portPath`: a leg near its port in coordinates along it.
* `FieldTheoryResults.Orbifold.Rigidity.shortLeg`, `FieldTheoryResults.Orbifold.Rigidity.shortFraming`: short legs.

## Main results

* `FieldTheoryResults.Orbifold.Rigidity.eventually_isMovedTo_shortLegs`: paths of squares move short legs.
-/

open Set Filter Function Metric RibbonGraphB DefectTQFT DefectTQFT.DualModel
open scoped ContDiff Topology

noncomputable section

namespace FieldTheoryResults.Orbifold.Rigidity

/-- The horizontal part of a vector. -/
def horizontal : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))

/-- The horizontal part in coordinates. -/
theorem horizontal_apply (v : ℝ × ℝ × ℝ) : horizontal v = (v.1, v.2.1) :=
  rfl

/-- A leg near its port, in coordinates along it. -/
def portPath (j : Fin 4) (β : ℝ × ℝ → ℝ × ℝ × ℝ) (t : ℝ) : ℝ × ℝ × ℝ :=
  legCoord j (prism β (portLine j t))

/-- The place of the leg of the model, in coordinates along it. -/
def tailPlace (j : Fin 4) (u : ℝ) : ℝ × ℝ :=
  horizontal (legCoord j (leg j u))

/-- The place of a short leg. -/
def shortPlace (e : ℝ) (j : Fin 4) (β : ℝ × ℝ → ℝ × ℝ × ℝ) (u : ℝ) : ℝ × ℝ :=
  (1 - tailShare e u) • horizontal (portPath j β (advance e u)) + tailShare e u • tailPlace j u

/-- The depth of a short leg. -/
def shortDepth (e : ℝ) (j : Fin 4) (β : ℝ × ℝ → ℝ × ℝ × ℝ) (u : ℝ) : ℝ :=
  (1 - descent e u) * ((portPath j β (advance e u)).2.2 - 17 / 40 * e) + landing e u

/-- The short leg of scale `e`. -/
def shortLeg (e : ℝ) (j : Fin 4) (β : ℝ × ℝ → ℝ × ℝ × ℝ) (u : ℝ) : ℝ × ℝ × ℝ :=
  legPoint j ((shortPlace e j β u).1, (shortPlace e j β u).2, shortDepth e j β u)

/-- The horizontal framing of a short leg: from `G` over `(1, 0)` to that at the face. -/
def turning (e : ℝ) (j : Fin 4) (G : ℝ × ℝ) (u : ℝ) : ℝ × ℝ :=
  G + Real.smoothTransition ((u - 2 * e) / e) • (((1 : ℝ), (0 : ℝ)) - G) +
    Real.smoothTransition ((u - 3 * e) / e) • (faceDir j - ((1 : ℝ), (0 : ℝ)))

/-- The framing of a short leg. -/
def shortFraming (e : ℝ) (j : Fin 4) (G : ℝ × ℝ) (u : ℝ) : ℝ × ℝ × ℝ :=
  frameVector j (turning e j G u) (frontShare e u)

/-- The leg of the model near its face, in coordinates along it. -/
theorem legCoord_leg (j : Fin 4) {u : ℝ} (hu : 4 / 5 ≤ u) :
    legCoord j (leg j u) =
      ((3 / 20 + 17 / 20 * u) / 3, (3 / 20 + 17 / 20 * u) / 3, 17 / 80 * (1 - u)) := by
  have h1 : legCoord j (leg j 1) = (1 / 3, 1 / 3, 0) := by
    rw [← legPoint_barycentre, legCoord_legPoint]
  rw [leg_eq_smul hu]
  generalize leg j 1 = p at h1 ⊢
  obtain ⟨x, y, z⟩ := p
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> fin_cases j <;>
    simp [legCoord, bary, side, isUpper, outward] at h1 ⊢ <;>
    obtain ⟨a, b, c⟩ := h1 <;>
    first
      | linear_combination (3 * (1 / 20 + 17 / 60 * u)) * a
      | linear_combination (3 * (1 / 20 + 17 / 60 * u)) * b
      | linear_combination (3 * (1 / 20 + 17 / 60 * u)) * c

/-- Places near the face are positive and at most a third. -/
theorem tailPlace_mem (j : Fin 4) {u : ℝ} (hu : u ∈ Icc (4 / 5 : ℝ) 1) :
    (0 < (tailPlace j u).1 ∧ (tailPlace j u).1 ≤ 1 / 3) ∧
      0 < (tailPlace j u).2 ∧ (tailPlace j u).2 ≤ 1 / 3 := by
  rw [tailPlace, legCoord_leg j hu.1]
  simp only [horizontal_apply]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hu.1, hu.2]

variable {e : ℝ} {j : Fin 4} {β : ℝ × ℝ → ℝ × ℝ × ℝ} {G : ℝ × ℝ} {u : ℝ}

/-- Landing is positive before the face and at most its constant. -/
theorem landing_mem (he : 0 < e) (hu : u < 1) :
    0 < landing e u ∧ landing e u ≤ 17 / 40 * e := by
  have h0 : 0 < (1 - u) / e := div_pos (by linarith) he
  have h1 : 0 < saturate ((1 - u) / e) := by
    refine lt_of_lt_of_le (lt_min h0 one_pos)
      (le_trans (saturate_of_le_one (min_le_right _ 1)).ge (monotone_saturate (min_le_left _ _)))
  have h2 : saturate ((1 - u) / e) ≤ 2 := by
    rcases lt_or_ge ((1 - u) / e) 2 with h | h
    · exact (saturate_lt_two h).le
    · exact (saturate_of_two_le h).le
  rw [landing]
  refine ⟨by positivity, ?_⟩
  nlinarith

/-- Up to `e` a short leg is the line of the prism, framed by the front. -/
theorem shortLeg_start (he : 0 < e) (he' : e < 1 / 20) (hu : u ≤ e) :
    shortLeg e j β u = prism β (portLine j u) ∧ shortFraming e j G u = front 0 := by
  constructor
  · rw [shortLeg, shortPlace, shortDepth, advance_of_le he hu,
      tailShare_of_le he (by linarith), descent_of_le (by linarith) (by linarith),
      landing_of_le he (by linarith)]
    simp only [sub_zero, one_smul, zero_smul, add_zero, one_mul, sub_add_cancel,
      horizontal_apply]
    exact legPoint_legCoord j _
  · rw [shortFraming, frontShare_of_le he hu, frameVector_one]

/-- From `1 - e` on a short leg is the leg of the model. -/
theorem shortLeg_finish (he : 0 < e) (he' : e < 1 / 20) (hu : 1 - e ≤ u) :
    shortLeg e j β u = leg j u ∧
      shortFraming e j G u = legVector j (faceFraming j) := by
  constructor
  · rw [shortLeg, shortPlace, shortDepth, tailShare_of_ge he hu,
      descent_of_ge (by linarith) hu, landing_of_ge he hu, tailPlace,
      legCoord_leg j (by linarith)]
    simp only [sub_self, zero_smul, one_smul, zero_add, zero_mul, horizontal_apply]
    rw [← legCoord_leg j (by linarith), legPoint_legCoord]
  · rw [shortFraming, frontShare_of_ge he (by linarith), turning,
      Real.smoothTransition.one_of_one_le ((one_le_div he).2 (by linarith)),
      Real.smoothTransition.one_of_one_le ((one_le_div he).2 (by linarith)), ← frameVector_faceDir]
    congr 1
    module

/-- The front is seen as a point. -/
theorem frontView_front : frontView (front 0) = 0 := by
  have h : angle 0 = -(Real.pi / 4) := angle_eq_middle (by norm_num)
  simp [frontView_apply, front, h]

/-- The horizontal coordinates along a leg are the front view. -/
theorem horizontal_legCoord_inj (j : Fin 4) {p p' : ℝ × ℝ × ℝ}
    (h : horizontal (legCoord j p) = horizontal (legCoord j p')) :
    frontView p = frontView p' := by
  simp only [horizontal_apply, legCoord, Prod.mk.injEq] at h
  have h1 : side j ≠ 0 := by fin_cases j <;> norm_num [side]
  have h2 : outward (isUpper j) ≠ 0 := by fin_cases j <;> norm_num [isUpper, outward]
  rw [frontView_apply, frontView_apply, mul_left_cancel₀ h1 h.1, mul_left_cancel₀ h2 h.2]

/-- A prism on the plane of its square is seen as the square. -/
theorem frontView_prism (β : ℝ × ℝ → ℝ × ℝ × ℝ) (w : ℝ × ℝ × ℝ) :
    frontView (prism β w) = frontView (β (w.1, w.2.1)) := by
  rw [prism, map_add, map_smul, frontView_front, smul_zero, add_zero]

/-- Front views of a spread square have bijective differentials. -/
theorem IsSpread.bijective_frontView (hβ : IsSpread β) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    Bijective (frontView.comp (fderiv ℝ β q)) := by
  have hu := LinearMap.isUnit_iff_isUnit_det _ |>.2 (isUnit_iff_ne_zero.2 (hβ.det_pos q hq).ne')
  exact (Module.End.isUnit_iff _).1 hu

/-- The prism over a spread square is a chart at the square. -/
theorem IsSpread.bijective_prism (hβ : IsSpread β) {q : ℝ × ℝ} (hq : q ∈ unitSquare) :
    Bijective (fderiv ℝ (prism β) (q.1, q.2, 0)) := by
  have h1 : HasFDerivAt (fun w : ℝ × ℝ × ℝ => (w.1, w.2.1)) horizontal (q.1, q.2, 0) :=
    horizontal.hasFDerivAt
  have h2 : HasFDerivAt β (fderiv ℝ β q)
      (((q.1, q.2, (0 : ℝ)) : ℝ × ℝ × ℝ).1, ((q.1, q.2, (0 : ℝ)) : ℝ × ℝ × ℝ).2.1) :=
    (hβ.contDiff.differentiable (by simp) q).hasFDerivAt
  have h3 : HasFDerivAt (fun w : ℝ × ℝ × ℝ => w.2.2 • front 0)
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (front 0)) (q.1, q.2, 0) :=
    (hasFDerivAt_snd.comp _ hasFDerivAt_snd).smul_const _
  have h4 : HasFDerivAt (prism β) _ (q.1, q.2, 0) := (h2.comp (q.1, q.2, (0 : ℝ)) h1).add h3
  rw [h4.fderiv]
  set L := (fderiv ℝ β q).comp horizontal + ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).smulRight (front 0)
  have hinj : Injective L := (injective_iff_map_eq_zero _).2 fun a ha => by
    have h := congrArg frontView ha
    simp [L, frontView_front] at h
    have h0 : horizontal a = 0 := (hβ.bijective_frontView hq).1 (by simpa using h)
    have h5 : (a.2.2 : ℝ) • front 0 = 0 := by simpa [L, h0] using ha
    have hf : front 0 ≠ 0 := fun e => by
      have := congrArg Prod.fst e
      simp [front, angle_eq_middle (show |(0 : ℝ)| ≤ 1 / 10 by norm_num)] at this
    simp only [horizontal_apply, Prod.mk_eq_zero] at h0
    exact Prod.ext h0.1 (Prod.ext h0.2 ((smul_eq_zero.1 h5).resolve_right hf))
  exact ⟨hinj, (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ).injective_iff_surjective.1 hinj⟩

/-- A property of all small parameters holds on all short intervals. -/
theorem eventually_forall_short {P : ℝ → Prop} (h : ∀ᶠ t in 𝓝 (0 : ℝ), P t) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ t ∈ Icc 0 (2 * e), P t := by
  obtain ⟨r, hr, hP⟩ := Metric.eventually_nhds_iff.1 h
  filter_upwards [Ioo_mem_nhdsGT (half_pos hr)] with e he t ht
  refine hP ?_
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
  linarith [he.2, ht.2]

/-- Beside a path of spread squares the lines of the prisms at the ports are seen outside the
squares, each point once. -/
theorem exists_injOn_frontView {B : ℝ × (ℝ × ℝ) → ℝ × ℝ × ℝ} (hB : ContDiff ℝ ∞ B)
    (hspread : ∀ s ∈ Icc (0 : ℝ) 1, IsSpread fun q => B (s, q)) :
    ∃ N ∈ 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ unitSquare), InjOn (fun z => (z.1, frontView (B z))) N := by
  have hΨ : ContDiff ℝ ∞ fun z : ℝ × (ℝ × ℝ) => (z.1, frontView (B z)) :=
    contDiff_fst.prodMk (frontView.contDiff.comp hB)
  refine InjOn.exists_mem_nhdsSet ?_ (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
    (fun z _ => hΨ.continuous.continuousAt) fun z hz => ?_
  · rintro ⟨s, q⟩ ⟨hs, hq⟩ ⟨s', q'⟩ ⟨-, hq'⟩ h
    obtain ⟨rfl, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext rfl ((hspread s hs).injOn hq hq' h2)
  · obtain ⟨hs, hq⟩ := hz
    set L := fderiv ℝ (fun w : ℝ × (ℝ × ℝ) => (w.1, frontView (B w))) z
    have hd := hΨ.contDiffAt.hasStrictFDerivAt (x := z) (by simp)
    have hL : L = (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (frontView.comp (fderiv ℝ B z)) :=
      (hasFDerivAt_fst.prodMk (frontView.hasFDerivAt.comp z
        (hB.differentiable (by simp) z).hasFDerivAt)).fderiv
    have hinj : Injective L := (injective_iff_map_eq_zero _).2 fun a ha => by
      rw [hL] at ha
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 ha
      have h1' : a.1 = 0 := h1
      have h3 : HasFDerivAt (fun q => B (z.1, q))
          ((fderiv ℝ B z).comp (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ))) z.2 := by
        refine (hB.differentiable (by simp) (z.1, z.2)).hasFDerivAt.comp z.2 ?_
        exact (hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2)
      have h4 : frontView.comp (fderiv ℝ (fun q => B (z.1, q)) z.2) a.2 = 0 := by
        rw [h3.fderiv]
        have : (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)) a.2 = a := Prod.ext h1'.symm rfl
        simpa [this] using h2
      exact Prod.ext h1' (((hspread z.1 hs).bijective_frontView hq).1 (by simpa using h4))
    let Le : (ℝ × (ℝ × ℝ)) ≃L[ℝ] ℝ × (ℝ × ℝ) :=
      (LinearEquiv.ofInjectiveEndo (L : (ℝ × (ℝ × ℝ)) →ₗ[ℝ] ℝ × (ℝ × ℝ))
        hinj).toContinuousLinearEquiv
    have hd' : HasStrictFDerivAt (fun w : ℝ × (ℝ × ℝ) => (w.1, frontView (B w)))
        (Le : (ℝ × (ℝ × ℝ)) →L[ℝ] ℝ × (ℝ × ℝ)) z := hd
    exact ⟨_, (hd'.toOpenPartialHomeomorph _).open_source.mem_nhds
      hd'.mem_toOpenPartialHomeomorph_source, (hd'.toOpenPartialHomeomorph _).injOn⟩

section Paths

variable {B : ℝ × (ℝ × ℝ) → ℝ × ℝ × ℝ}

/-- The lines at the ports of a path of squares depend smoothly on time and parameter. -/
theorem contDiff_portPath (hB : ContDiff ℝ ∞ B) (j : Fin 4) :
    ContDiff ℝ ∞ fun z : ℝ × ℝ => portPath j (fun q => B (z.1, q)) z.2 := by
  refine (contDiff_legCoord j).comp ?_
  show ContDiff ℝ ∞ fun z : ℝ × ℝ =>
    B (z.1, (portLine j z.2).1, (portLine j z.2).2.1) + (portLine j z.2).2.2 • front 0
  unfold portLine
  fun_prop

/-- Uniformly in time, the lines at the ports lie in their quarters and in the tetrahedron, at
depths bounded below, and turn away from the given vectors. -/
theorem eventually_portPath (hB : ContDiff ℝ ∞ B)
    (hspread : ∀ s ∈ Icc (0 : ℝ) 1, IsSpread fun q => B (s, q)) {G : ℝ → Fin 4 → ℝ × ℝ}
    (hG : ∀ j, ContDiff ℝ ∞ fun s => G s j)
    (hturn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j,
      turnFrom (horizontal (deriv (portPath j fun q => B (s, q)) 0)) (G s j) ≠ 0) :
    ∃ m > 0, ∀ j, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
      let p := portPath j (fun q => B (s, q)) t
      0 < p.1 ∧ 0 < p.2.1 ∧ p.1 < 1 - 2 * p.2.2 ∧ p.2.1 < 1 - 2 * p.2.2 ∧ m < p.2.2 ∧
        turnFrom (horizontal (deriv (portPath j fun q => B (s, q)) t)) (G s j) ≠ 0 := by
  set P : Fin 4 → ℝ × ℝ → ℝ × ℝ × ℝ := fun j z => portPath j (fun q => B (z.1, q)) z.2
  have hP : ∀ j, ContDiff ℝ ∞ (P j) := contDiff_portPath hB
  have h0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, 0 < (P j (s, 0)).1 ∧ 0 < (P j (s, 0)).2.1 ∧
      0 < (P j (s, 0)).2.2 ∧ (P j (s, 0)).1 < 1 - 2 * (P j (s, 0)).2.2 ∧
      (P j (s, 0)).2.1 < 1 - 2 * (P j (s, 0)).2.2 := by
    intro s hs j
    have e : P j (s, 0) = legCoord j (B (s, portPoint j)) := by
      simp [P, portPath, prism, portLine, portPoint]
    obtain ⟨ha, hb⟩ := (hspread s hs).port_mem j
    have hm := (hspread s hs).mem _ (portPoint_mem j)
    rw [e]
    rw [← legPoint_legCoord j (B (s, portPoint j)),
      legPoint_mem_openTetrahedron_iff j ha hb] at hm
    exact ⟨ha, hb, hm⟩
  have hpos : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, (0 : ℝ) < (P j (s, 0)).2.2 := fun j s hs =>
    (h0 s hs j).2.2.1
  choose m hm hmle using fun j => isCompact_Icc.exists_forall_le' (f := fun s => (P j (s, 0)).2.2)
    (((hP j).continuous.comp (continuous_id.prodMk continuous_const)).snd.snd.continuousOn)
    (hpos j)
  obtain ⟨m₀, hm₀, hm₀le⟩ : ∃ m₀ > 0, ∀ j, m₀ < m j :=
    ⟨min (min (m 0) (m 1)) (min (m 2) (m 3)) / 2, by
      have := hm 0; have := hm 1; have := hm 2; have := hm 3
      positivity, fun j => by
      have h0' := hm 0; have h1' := hm 1; have h2' := hm 2; have h3' := hm 3
      have hpos : 0 < min (min (m 0) (m 1)) (min (m 2) (m 3)) :=
        lt_min (lt_min h0' h1') (lt_min h2' h3')
      fin_cases j <;> simp <;>
        linarith [min_le_left (min (m 0) (m 1)) (min (m 2) (m 3)),
          min_le_right (min (m 0) (m 1)) (min (m 2) (m 3)), min_le_left (m 0) (m 1),
          min_le_right (m 0) (m 1), min_le_left (m 2) (m 3), min_le_right (m 2) (m 3)]⟩
  refine ⟨m₀, hm₀, fun j => isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_⟩
  have hd : ∀ z : ℝ × ℝ, deriv (portPath j fun q => B (z.1, q)) z.2 =
      fderiv ℝ (P j) z (0, 1) := fun z => by
    have h1 : HasDerivAt (fun t : ℝ => ((z.1, t) : ℝ × ℝ)) (0, 1) z.2 :=
      (hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2)
    exact ((((hP j).differentiable (by simp) (z.1, z.2)).hasFDerivAt.comp_hasDerivAt z.2
      h1)).deriv
  obtain ⟨a1, a2, -, a4, a5⟩ := h0 s hs j
  have c1 : Continuous fun z : ℝ × ℝ => P j (z.2, z.1) :=
    (hP j).continuous.comp continuous_swap
  have c2 : Continuous fun z : ℝ × ℝ => turnFrom
      (horizontal (fderiv ℝ (P j) (z.2, z.1) (0, 1))) (G z.2 j) := by
    have c3 : Continuous fun z : ℝ × ℝ => horizontal (fderiv ℝ (P j) (z.2, z.1) (0, 1)) :=
      horizontal.continuous.comp ((((hP j).continuous_fderiv (by simp)).comp
        continuous_swap).clm_apply continuous_const)
    have c4 : Continuous fun z : ℝ × ℝ => G z.2 j := (hG j).continuous.comp continuous_snd
    unfold turnFrom
    exact (c3.fst.mul c4.snd).sub (c3.snd.mul c4.fst)
  have ht : turnFrom (horizontal (fderiv ℝ (P j) (s, 0) (0, 1))) (G s j) ≠ 0 := by
    rw [← hd (s, 0)]
    exact hturn s hs j
  filter_upwards [c1.fst.continuousAt.eventually (Ioi_mem_nhds (show 0 < (P j (s, 0)).1 from a1)),
    c1.snd.fst.continuousAt.eventually (Ioi_mem_nhds (show 0 < (P j (s, 0)).2.1 from a2)),
    (c1.fst.add (c1.snd.snd.const_mul 2)).continuousAt.eventually
      (Iio_mem_nhds (show (P j (s, 0)).1 + 2 * (P j (s, 0)).2.2 < 1 by linarith)),
    (c1.snd.fst.add (c1.snd.snd.const_mul 2)).continuousAt.eventually
      (Iio_mem_nhds (show (P j (s, 0)).2.1 + 2 * (P j (s, 0)).2.2 < 1 by linarith)),
    c1.snd.snd.continuousAt.eventually (Ioi_mem_nhds (show m₀ < (P j (s, 0)).2.2 from
      (hm₀le j).trans_le (hmle j s hs))),
    c2.continuousAt.eventually (isOpen_ne.mem_nhds (show (fun z : ℝ × ℝ => turnFrom
      (horizontal (fderiv ℝ (P j) (z.2, z.1) (0, 1))) (G z.2 j)) (0, s) ≠ 0 from ht))]
    with z b1 b2 b3 b4 b5 b6
  simp only [Pi.add_apply] at b3 b4
  exact ⟨b1, b2, by linarith [b3], by linarith [b4], b5, by rw [hd (z.2, z.1)]; exact b6⟩

/-- The depths of the squares of a path are bounded below. -/
theorem exists_square_depth (hB : ContDiff ℝ ∞ B)
    (hspread : ∀ s ∈ Icc (0 : ℝ) 1, IsSpread fun q => B (s, q)) :
    ∃ c > 0, ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, c ≤ (legCoord j (B (s, q))).2.2 := by
  have hpos : ∀ z ∈ (univ : Set (Fin 4)) ×ˢ (Icc (0 : ℝ) 1 ×ˢ unitSquare),
      (0 : ℝ) < bary (B z.2) z.1 := fun z hz => (hspread z.2.1 hz.2.1).mem _ hz.2.2 z.1
  have hc : Continuous fun z : Fin 4 × ℝ × ℝ × ℝ => bary (B z.2) z.1 :=
    continuous_prod_of_discrete_left.2 fun i =>
      ((contDiff_legCoord i).continuous.comp hB.continuous).snd.snd
  obtain ⟨c, hc0, hle⟩ := (isCompact_univ.prod (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc))).exists_forall_le' hc.continuousOn hpos
  exact ⟨c, hc0, fun j s hs q hq => hle (j, s, q) ⟨trivial, hs, hq⟩⟩

/-- Uniformly in time, the short lines at the ports lie in a neighbourhood of the squares. -/
theorem eventually_portLine_mem {N : Set (ℝ × (ℝ × ℝ))}
    (hN : N ∈ 𝓝ˢ (Icc (0 : ℝ) 1 ×ˢ unitSquare)) :
    ∀ j, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ s ∈ Icc (0 : ℝ) 1,
      ((s, (portLine j t).1, (portLine j t).2.1) : ℝ × (ℝ × ℝ)) ∈ N := by
  intro j
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun s hs => ?_
  have h : N ∈ 𝓝 (s, portPoint j) := nhds_le_nhdsSet (mk_mem_prod hs (portPoint_mem j)) hN
  have hc : Continuous fun z : ℝ × ℝ =>
      ((z.2, (portLine j z.1).1, (portLine j z.1).2.1) : ℝ × (ℝ × ℝ)) := by
    unfold portLine
    fun_prop
  exact hc.continuousAt.preimage_mem_nhds (by simpa [portLine, portPoint] using h)

/-- Below the middle the descent has left a share. -/
theorem descent_le_of_le (he : e < 1 / 20) (hu : u ≤ 2 * e) :
    descent e u ≤ Real.smoothTransition (1 / 4) := by
  refine Real.smoothTransition.monotone ?_
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Late in its course the descent is nearly over. -/
theorem eventually_depth_small (M : ℝ) {τ₁ : ℝ} (hτ₁ : 0 < τ₁) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ u, 1 - 2 * e ≤ u → ∀ x ≤ M,
      (1 - descent e u) * x + 17 / 40 * e < τ₁ := by
  have hc : ContinuousAt (fun e : ℝ => (1 - Real.smoothTransition
      ((1 - 7 * e / 2) / (1 - 5 * e / 2))) * max M 0 + 17 / 40 * e) 0 := by
    refine ((continuousAt_const.sub (Real.smoothTransition.continuousAt.comp ?_)).mul
      continuousAt_const).add (by fun_prop)
    exact ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
  filter_upwards [(hc.eventually (Iio_mem_nhds (show _ < τ₁ by simpa using hτ₁))).filter_mono
    nhdsWithin_le_nhds, Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 20 by norm_num)] with e h he u hu x hx
  refine lt_of_le_of_lt (add_le_add ?_ le_rfl) (mem_Iio.1 h)
  calc (1 - descent e u) * x ≤ (1 - descent e u) * max M 0 :=
        mul_le_mul_of_nonneg_left (hx.trans (le_max_left _ _)) (sub_nonneg.2 (descent_mem e u).2)
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (sub_le_sub_left (Real.smoothTransition.monotone ?_) 1)
          (le_max_right _ _)
        exact div_le_div_of_nonneg_right (by linarith) (by linarith [he.2])

/-- From `2 e` on the depth of a short leg falls. -/
theorem deriv_shortDepth_neg (hβ : ContDiff ℝ ∞ β) (he : 0 < e) (he' : e < 1 / 20)
    (hdepth : 17 / 40 * e < (portPath j β (2 * e)).2.2) (hu : u ∈ Icc (2 * e) 1) :
    deriv (shortDepth e j β) u < 0 := by
  have hp : DifferentiableAt ℝ (fun t => (portPath j β t).2.2) (advance e u) := by
    refine ((ContDiff.differentiable (n := ∞) ?_ (by simp)) _)
    exact ((contDiff_legCoord j).comp ((contDiff_prism hβ).comp
      (by unfold portLine; fun_prop))).snd.snd
  have hadv : deriv (advance e) u = 0 := by
    have h1 : derivWithin (advance e) (Ici (2 * e)) u = 0 := by
      rw [derivWithin_congr (f := fun _ => 2 * e) (s := Ici (2 * e))
        (fun v hv => advance_of_ge he hv) (advance_of_ge he hu.1)]
      simp
    rw [← h1, ((contDiff_advance e).differentiable (by simp) u).derivWithin
      (uniqueDiffOn_Ici _ _ hu.1)]
  have hd : HasDerivAt (shortDepth e j β)
      (-deriv (descent e) u * ((portPath j β (advance e u)).2.2 - 17 / 40 * e) +
        (1 - descent e u) * 0 + deriv (landing e) u) u := by
    have h2 : HasDerivAt (fun v => (portPath j β (advance e v)).2.2 - 17 / 40 * e) 0 u := by
      have := (hp.hasDerivAt.comp u
        ((contDiff_advance e).differentiable (by simp) u).hasDerivAt).sub_const (17 / 40 * e)
      rwa [hadv, mul_zero] at this
    exact ((((contDiff_descent e).differentiable (by simp) u).hasDerivAt.const_sub 1).mul h2).add
      ((contDiff_landing e).differentiable (by simp) u).hasDerivAt
  rw [hd.deriv, advance_of_ge he hu.1, mul_zero, add_zero, neg_mul]
  have h3 := deriv_landing_nonpos he u
  rcases lt_or_ge u (1 - e) with h | h
  · nlinarith [deriv_descent_pos (show 3 * e / 2 < u by linarith [hu.1]) h]
  · have h4 : deriv (landing e) u = -(17 / 80) := by
      have h5 : derivWithin (landing e) (Ici (1 - e)) u = -(17 / 80) := by
        rw [derivWithin_congr (f := fun v => 17 / 80 * (1 - v)) (s := Ici (1 - e))
          (fun v hv => landing_of_ge he hv) (landing_of_ge he h),
          ((((hasDerivAt_id' u).const_sub 1).const_mul (17 / 80 : ℝ)).hasDerivWithinAt).derivWithin
            (uniqueDiffOn_Ici _ _ h)]
        norm_num
      rw [← h5, ((contDiff_landing e).differentiable (by simp) u).derivWithin
        (uniqueDiffOn_Ici _ _ h)]
    nlinarith [deriv_descent_nonneg (show e < 2 / 5 by linarith) u]

end Paths

end FieldTheoryResults.Orbifold.Rigidity

end
