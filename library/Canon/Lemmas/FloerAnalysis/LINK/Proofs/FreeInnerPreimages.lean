/-
The preimages of a point near the centre under a disc of a small free pair, read on the quadrant.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Representative
import Canon.Lemmas.FloerAnalysis.LINK.FreeQuadrant
import Canon.Lemmas.FloerAnalysis.LINK.Proofs.FreeBands

/-!
# Preimages inside the pair

Where a point of a disc of a small free pair is inside `‖ζ‖ < t ^ 33` the path is the complex
structure or that point is a single component.  So a point there off the two circles is met at
interior times only, at most as often as its multiplicity; in the scale of the pair this holds
with one bound about the centre of the coordinate and about the centres of the two circles.

## Main results

* `FloerAnalysis.Link.IsFreeNeckModel.preimages_of_mem_coordDisc`: the count at a point.
* `FloerAnalysis.Link.IsFreeNeckModel.eventually_preimages_freePoint`: the count near a point.
* `FloerAnalysis.Link.IsFreeNeckModel.notMem_points_of_multiplicity_zero`: no multiplicity, no
  preimage.
* `FloerAnalysis.Link.IsFreeNeckModel.centre_notMem_points`: the case of the centre.
* `FloerAnalysis.Link.forms_ne_zero_centres`: the three centres are off the circles.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.Link

/-- The centre and the centres of the two circles are on neither circle. -/
theorem forms_ne_zero_centres {τ : ℝ} (hτ : 0 < τ) :
    ∀ k ∈ ({0, -Complex.I / (τ : ℂ), (τ : ℂ) * Complex.I} : Set ℂ),
      lowerFn τ k ≠ 0 ∧ upperFn τ k ≠ 0 := by
  have hy : ∀ y : ℝ, τ * (y * y - 1) + 2 * y ≠ 0 → y * y - 1 - 2 * τ * y ≠ 0 →
      lowerFn τ ((y : ℂ) * Complex.I) ≠ 0 ∧ upperFn τ ((y : ℂ) * Complex.I) ≠ 0 :=
    fun y h1 h2 => ⟨by simpa [lowerFn, Complex.normSq_apply] using h1,
      by simpa [upperFn, Complex.normSq_apply] using h2⟩
  rintro k (rfl | rfl | rfl)
  · simp [lowerFn, upperFn, hτ.ne']
  · rw [show -Complex.I / (τ : ℂ) = ((-τ⁻¹ : ℝ) : ℂ) * Complex.I by
      push_cast; rw [div_eq_mul_inv]; ring]
    have hi := inv_pos.2 hτ
    refine hy _ (fun h => ?_) (fun h => ?_)
    · rw [show τ * (-τ⁻¹ * -τ⁻¹ - 1) + 2 * -τ⁻¹ = -(τ + τ⁻¹) by field_simp; ring] at h
      linarith
    · rw [show -τ⁻¹ * -τ⁻¹ - 1 - 2 * τ * -τ⁻¹ = τ⁻¹ ^ 2 + 1 by field_simp; ring] at h
      nlinarith
  · exact hy τ (by nlinarith) (by nlinarith)

open Classical

variable {k : ℕ} {P : LinkPointed k} {A : AnalyticData P.D} {J : P.Path} {j₀ : Fin k}
  {S : FreeSetup P A J j₀} {τ η : ℝ}
  {O O' : Set (SymmetricProductSpace P.D.Surface P.D.d)} {t : ℝ}
  {h : IsFreeScale τ (t ^ 40)} {χ : P.D.Surface → ℝ} {β : ℝ → ℝ}
  {A' : AnalyticData (freePairData S.target S.disjoint h).addPair}
  {J' : EndomorphismPath 𝓘(ℝ, Fin (P.D.d + 1) → ℂ)
    (SymmetricProductSpace P.D.Surface (P.D.d + 1))}
  {x y : (freePairData S.target S.disjoint h).addPair.Generator}
  {φ : WhitneyClass (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
    (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper)) x.1 y.1}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.D.Surface (P.D.d + 1))}
  (hM : IsFreeNeckModel S τ η O O' t h χ β A' J') (hτ : τ ∈ Ioc (0 : ℝ) 1)
  (hO' : ∀ x ∈ O', (points x).Nodup ∧ (points x).countP (· ∈ coordDisc S.coord 3) = 1)
  (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (P.D.d + 1) → ℂ) J'
    (torus (range ∘ (freePairData S.target S.disjoint h).addPair.lower))
    (torus (range ∘ (freePairData S.target S.disjoint h).addPair.upper)) x.1 y.1 φ)
include hM hτ hO' hu

/-- **The preimages of a point**: inside `‖ζ‖ < t ^ 33` and off the circles they are interior, and
at most as many as the multiplicity. -/
theorem IsFreeNeckModel.preimages_of_mem_coordDisc {p : P.D.Surface}
    (hp : p ∈ coordDisc S.coord (t ^ 33))
    (hne : ∀ e : ℂ, S.coord.coord 0 p = (t ^ 40 : ℝ) * e → lowerFn τ e ≠ 0 ∧ upperFn τ e ≠ 0)
    {n : ℤ} (hn : IsClassMultiplicity (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
      (range ∘ (freePairData S.target S.disjoint h).addPair.upper) p φ n) :
    {z ∈ closedQuadrant | p ∈ points (diskExtension u (quadrantDisc z))} ⊆ quadrant ∧
      {z ∈ closedQuadrant | p ∈ points (diskExtension u (quadrantDisc z))}.Finite ∧
      ({z ∈ closedQuadrant | p ∈ points (diskExtension u (quadrantDisc z))}.ncard : ℤ) ≤ n := by
  have ht := hM.pos
  have ht1 : t < 1 := hM.lt_half.trans (by norm_num)
  have : Nonempty P.D.Surface := ⟨S.coord.point 0⟩
  set U := coordDisc S.coord (t ^ 33) with hUdef
  have hpl : ∀ {a b : ℕ}, a < b → t ^ b < t ^ a := fun hab =>
    pow_lt_pow_right_of_lt_one₀ ht ht1 hab
  have hUD : U ⊆ coordDisc S.coord (t ^ 6) := coordDisc_mono _ (hpl (by norm_num)).le
  have hUz : ∀ a ∈ U, ‖S.coord.coord 0 a‖ ∉ Icc (t ^ 10) (2 * t ^ 10) ∪ Icc (t ^ 32) (t ^ 28) := by
    intro a ha hm
    have := mem_ball_zero_iff.1 ha.2
    rcases hm with hm | hm
    · linarith [hm.1, hpl (show 10 < 33 by norm_num)]
    · linarith [hm.1, hpl (show 32 < 33 by norm_num)]
  have hoff := notMem_curves_of_forms_ne_zero (h := h) hτ hp.1 hne
  obtain ⟨hv, -, -⟩ :=
    Stab.exists_strip_facts (D := (freePairData S.target S.disjoint h).addPair) A' hM.isPath hu
  obtain ⟨hwd, hcls, -⟩ := hu.2
  obtain ⟨hfin, hle⟩ := finite_and_ncard_preimage_le_of_component
    (V := freeInnerOpen S U t) (C := φ) (isOpen_freeInnerOpen S (isOpen_coordDisc _ _) t)
    (S.coord.coord_mem 0) (isOpen_coordDisc _ _) inter_subset_left hp (fun j => (hoff j).1)
    (fun j => (hoff j).2) hn hwd hcls
    (Bubble.IsHolomorphicIn.of_mem_moduliSpace
      (fun s hs y' hy' => hM.eq_I_inner hO' hUD hUz hs hy') hu)
    fun z hz hpz => hM.mem_or_isSingleComponent hUD (isOpen_coordDisc _ _) (S.coord.coord_mem 0)
      inter_subset_left hv hz ⟨p, hpz, hp⟩
  set T := {z ∈ closedQuadrant | p ∈ points (diskExtension u (quadrantDisc z))}
  obtain ⟨hlow, hup, -⟩ := diskExtension_quadrantDisc_mem hwd
  have hedge : ∀ (s : Fin (P.D.d + 1) → Set P.D.Surface), (∀ j, p ∉ s j) →
      ∀ y' ∈ torus s, p ∉ points y' := by
    rintro s hs _ ⟨q, hq, rfl⟩ hpq
    obtain ⟨j, rfl⟩ := mem_points_mk.1 hpq
    exact hs j (hq j)
  have hTq : T ⊆ quadrant := fun z hz => by
    refine ⟨hz.1.1.lt_of_ne fun h0 => ?_, hz.1.2.lt_of_ne fun h0 => ?_⟩
    · exact hedge _ (fun j => (hoff j).2) _ (hup z hz.1 h0.symm) hz.2
    · exact hedge _ (fun j => (hoff j).1) _ (hlow z hz.1 h0.symm) hz.2
  have hmaps : MapsTo stripTime T
      {q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | p ∈ points (stripForm u q)} := fun z hz => by
    have hzq := hTq hz
    have h0 : z ≠ 0 := fun h0 => by simp [h0, quadrant] at hzq
    refine ⟨?_, diskExtension_quadrantDisc_eq u hz.1 h0 ▸ hz.2⟩
    have := stripTime_mem_interior hzq
    rwa [strip, interior_prod_eq, interior_Icc, interior_univ] at this
  have hinj : InjOn stripTime T := fun z hz w hw heq => by
    have h0 : ∀ {z}, z ∈ T → z ≠ 0 := fun {z} hz h0 => by simpa [h0, quadrant] using hTq hz
    rw [← (quadrantTime_stripTime hz.1 (h0 hz)).2, heq, (quadrantTime_stripTime hw.1 (h0 hw)).2]
  exact ⟨hTq, Set.Finite.of_injOn hmaps hinj hfin,
    (by exact_mod_cast ncard_le_ncard_of_injOn stripTime hmaps hinj hfin :
      (T.ncard : ℤ) ≤ _).trans hle⟩

/-- **Without multiplicity there are no preimages.** -/
theorem IsFreeNeckModel.notMem_points_of_multiplicity_zero {p : P.D.Surface}
    (hp : p ∈ coordDisc S.coord (t ^ 33))
    (hne : ∀ e : ℂ, S.coord.coord 0 p = (t ^ 40 : ℝ) * e → lowerFn τ e ≠ 0 ∧ upperFn τ e ≠ 0)
    (hn : IsClassMultiplicity (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
      (range ∘ (freePairData S.target S.disjoint h).addPair.upper) p φ 0)
    {z : ℂ} (hz : z ∈ closedQuadrant) : p ∉ points (diskExtension u (quadrantDisc z)) := by
  intro hpz
  obtain ⟨-, hfin, hle⟩ := hM.preimages_of_mem_coordDisc hτ hO' hu hp hne hn
  have h0 : {z ∈ closedQuadrant | p ∈ points (diskExtension u (quadrantDisc z))}.ncard = 0 := by
    omega
  exact eq_empty_iff_forall_notMem.1 ((ncard_eq_zero hfin).1 h0) z ⟨hz, hpz⟩

/-- Without multiplicity at the centre of the coordinate it is never a point. -/
theorem IsFreeNeckModel.centre_notMem_points
    (hn : IsClassMultiplicity (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
      (range ∘ (freePairData S.target S.disjoint h).addPair.upper) (S.coord.point 0) φ 0)
    {z : ℂ} (hz : z ∈ closedQuadrant) :
    S.coord.point 0 ∉ points (diskExtension u (quadrantDisc z)) := by
  refine hM.notMem_points_of_multiplicity_zero hτ hO' hu ⟨S.coord.point_mem 0, ?_⟩ (fun e he => ?_)
    hn hz
  · simp [S.coord.coord_point 0, pow_pos hM.pos 33]
  · rw [S.coord.coord_point 0, eq_comm, mul_eq_zero, Complex.ofReal_eq_zero] at he
    rw [he.resolve_left (pow_ne_zero 40 hM.pos.ne')]
    exact forms_ne_zero_centres hτ.1 0 (Or.inl rfl)

/-- **The preimages near a point** of the plane off the two circles, in the scale of the pair. -/
theorem IsFreeNeckModel.eventually_preimages_freePoint {k₀ : ℂ}
    (hk : lowerFn τ k₀ ≠ 0 ∧ upperFn τ k₀ ≠ 0) (hkt : ‖k₀‖ * t ^ 7 < 1) {n : ℤ}
    (hn : IsClassMultiplicity (range ∘ (freePairData S.target S.disjoint h).addPair.lower)
      (range ∘ (freePairData S.target S.disjoint h).addPair.upper)
      (freePoint S.coord (t ^ 40) k₀) φ n) :
    ∀ᶠ w in 𝓝 k₀,
      {z ∈ closedQuadrant | freePoint S.coord (t ^ 40) w ∈
          points (diskExtension u (quadrantDisc z))} ⊆ quadrant ∧
        {z ∈ closedQuadrant | freePoint S.coord (t ^ 40) w ∈
          points (diskExtension u (quadrantDisc z))}.Finite ∧
        ({z ∈ closedQuadrant | freePoint S.coord (t ^ 40) w ∈
          points (diskExtension u (quadrantDisc z))}.ncard : ℤ) ≤ n := by
  have ht := hM.pos
  have ht1 : t < 1 := hM.lt_half.trans (by norm_num)
  have hmem : ∀ w : ℂ, ‖w‖ * t ^ 7 < 1 →
      ((t ^ 40 : ℝ) : ℂ) * w ∈ (S.coord.coord 0).target ∧
        ‖((t ^ 40 : ℝ) : ℂ) * w‖ < t ^ 33 := fun w hw => by
    have hn : ‖((t ^ 40 : ℝ) : ℂ) * w‖ < t ^ 33 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_pos ht 40).le]
      calc t ^ 40 * ‖w‖ = t ^ 33 * (‖w‖ * t ^ 7) := by ring
        _ < t ^ 33 := mul_lt_of_lt_one_right (pow_pos ht 33) hw
    refine ⟨?_, hn⟩
    rw [S.target, mem_ball_zero_iff]
    exact hn.trans_le ((pow_le_one₀ ht.le ht1.le).trans (by norm_num))
  have hcoord : ∀ w : ℂ, ‖w‖ * t ^ 7 < 1 → lowerFn τ w ≠ 0 ∧ upperFn τ w ≠ 0 →
      freePoint S.coord (t ^ 40) w ∈ coordDisc S.coord (t ^ 33) ∧
        ∀ e : ℂ, S.coord.coord 0 (freePoint S.coord (t ^ 40) w) = (t ^ 40 : ℝ) * e →
          lowerFn τ e ≠ 0 ∧ upperFn τ e ≠ 0 := fun w hw hne => by
    obtain ⟨hs, hc⟩ := coord_freePoint (hmem w hw).1
    refine ⟨⟨hs, ?_⟩, fun e he => ?_⟩
    · rw [mem_preimage, hc, mem_ball_zero_iff]
      exact (hmem w hw).2
    · rw [hc] at he
      rwa [← mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (pow_ne_zero 40 ht.ne')) he]
  have hcl : ∀ {a : Fin (P.D.d + 1) → Circle → P.D.Surface},
      CurveFamily.IsCurveFamily a → ∀ j, IsClosed ((range ∘ a) j) :=
    fun ha j => (isCompact_range (ha.continuous j)).isClosed
  obtain ⟨hp₀, hne₀⟩ := hcoord k₀ hkt hk
  have hoff := notMem_curves_of_forms_ne_zero (h := h) hτ hp₀.1 hne₀
  have hev := CLS.eventually_hasClassMultiplicity
    (hcl (freePairData S.target S.disjoint h).addPair.isCurveFamily_lower)
    (hcl (freePairData S.target S.disjoint h).addPair.isCurveFamily_upper)
    (fun j => (hoff j).1) (fun j => (hoff j).2) hn
  have hcont : ContinuousAt (freePoint S.coord (t ^ 40)) k₀ :=
    ((S.coord.coord 0).continuousAt_symm (hmem k₀ hkt).1).comp
      (f := fun w : ℂ => ((t ^ 40 : ℝ) : ℂ) * w) (by fun_prop)
  filter_upwards [hcont.eventually hev,
    (continuous_lowerFn.continuousAt (x := k₀)).eventually_ne hk.1,
    (continuous_upperFn.continuousAt (x := k₀)).eventually_ne hk.2,
    (show Continuous fun w : ℂ => ‖w‖ * t ^ 7 by fun_prop).continuousAt.eventually_lt_const hkt]
    with w hw hwl hwu hwt
  obtain ⟨hp, hne⟩ := hcoord w hwt ⟨hwl, hwu⟩
  exact hM.preimages_of_mem_coordDisc hτ hO' hu hp hne hw

end FloerAnalysis.Link

end
