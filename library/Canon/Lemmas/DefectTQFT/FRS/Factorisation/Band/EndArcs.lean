/-
The boundary line at the two ends of a cut interval.
-/
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.Band.StripPieces
import Canon.Lemmas.DefectTQFT.FRS.Factorisation.IntervalPieces
import Canon.Lemmas.Jordan.Arc

/-!
# The boundary at the ends of an interval

Near an end of the interval the boundary is an arc of the circle, read by the angle from the end.
A curve in it moves along the arc as its angle does, and the collar of the interval moves the arc
onto a straight line, on which the slots of a piece at the end stand at two opposite angles.

## Main definitions

* `DefectTQFT.FRS.seamAngle b`: the angle of the slots for the width `b`.
* `DefectTQFT.FRS.StripPieces.foot S right upper`: the slot of an end on the side `upper`.

## Main results

* `DefectTQFT.FRS.exists_lift_of_cover`: an arc covered by disjoint curves runs in one of them.
* `DefectTQFT.FRS.IsIntervalCollar.exists_velocity_endArc`: velocities along the arc.
* `DefectTQFT.FRS.StripPieces.exists_footRay`: the rays at the ends which follow the arc.
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Manifold ContDiff Topology Real

noncomputable section

universe w v u

namespace DefectTQFT.FRS

/-- An arc covered by finitely many curves which share none of its inner points runs in one of
them. -/
theorem exists_lift_of_cover {α : Type*} [TopologicalSpace α] [T2Space α] {ι : Type*} [Finite ι]
    {μ : ℝ → α} {lo hi : ℝ} (hlt : lo < hi) (hμ : ContinuousOn μ (Icc lo hi))
    (hinj : InjOn μ (Icc lo hi)) {g : ι → ℝ → α} {p q : ι → ℝ}
    (hg : ∀ i, ContinuousOn (g i) (Icc (p i) (q i))) (hgi : ∀ i, InjOn (g i) (Icc (p i) (q i)))
    (hcov : ∀ t ∈ Ioo lo hi, ∃ i, μ t ∈ g i '' Icc (p i) (q i))
    (hdis : ∀ t ∈ Ioo lo hi, ∀ i i', μ t ∈ g i '' Icc (p i) (q i) →
      μ t ∈ g i' '' Icc (p i') (q i') → i = i') :
    ∃ i, ∃ h : ℝ → ℝ, ContinuousOn h (Icc lo hi) ∧ InjOn h (Icc lo hi) ∧
      ∀ t ∈ Icc lo hi, h t ∈ Icc (p i) (q i) ∧ g i (h t) = μ t := by
  classical
  set T : ι → Set ℝ := fun i => Icc lo hi ∩ μ ⁻¹' (g i '' Icc (p i) (q i)) with hT
  have hTc : ∀ i, IsClosed (T i) := fun i => hμ.preimage_isClosed_of_isClosed isClosed_Icc
    (isCompact_Icc.image_of_continuousOn (hg i)).isClosed
  obtain ⟨t₀, ht₀⟩ := nonempty_Ioo.2 hlt
  obtain ⟨i, hi₀⟩ := hcov t₀ ht₀
  set V := ⋃ i' ∈ {i' | i' ≠ i}, T i' with hV
  have hVc : IsClosed V := (toFinite _).isClosed_biUnion fun i' _ => hTc i'
  have hdisj : Ioo lo hi ∩ (T i ∩ V) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro t ⟨ht, h1, h2⟩
    obtain ⟨i', hne, h3⟩ := mem_iUnion₂.1 h2
    exact hne (hdis t ht i' i h3.2 h1.2)
  have hcover : Ioo lo hi ⊆ T i ∪ V := fun t ht => by
    obtain ⟨i', h'⟩ := hcov t ht
    by_cases h : i' = i
    · exact .inl ⟨Ioo_subset_Icc_self ht, h ▸ h'⟩
    · exact .inr (mem_iUnion₂.2 ⟨i', h, Ioo_subset_Icc_self ht, h'⟩)
  have hsub : Ioo lo hi ⊆ T i := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_Ioo _ _ (hTc i) hVc
      hcover hdisj with h | h
    · exact h
    · exact absurd (show t₀ ∈ Ioo lo hi ∩ (T i ∩ V) from
        ⟨ht₀, ⟨Ioo_subset_Icc_self ht₀, hi₀⟩, h ht₀⟩) (by rw [hdisj]; exact notMem_empty t₀)
  have hall : Icc lo hi ⊆ T i := closure_Ioo hlt.ne ▸ closure_minimal hsub (hTc i)
  have hto : MapsTo μ (Icc lo hi) (g i '' Icc (p i) (q i)) := fun t ht => (hall ht).2
  refine ⟨i, Function.invFunOn (g i) (Icc (p i) (q i)) ∘ μ,
    (Jordan.continuousOn_invFunOn isCompact_Icc (hg i) (hgi i)).comp hμ hto,
    fun t ht t' ht' e => hinj ht ht' ?_, fun t ht =>
      ⟨Function.invFunOn_mem (hto ht), Function.invFunOn_eq (hto ht)⟩⟩
  rw [← Function.invFunOn_eq (hto ht), ← Function.invFunOn_eq (hto ht')]
  exact congrArg (g i) e

/-- An injective continuous function takes an interval onto that between the values at its
ends. -/
theorem image_Icc_eq_uIcc {h : ℝ → ℝ} {lo hi : ℝ} (hle : lo ≤ hi)
    (hc : ContinuousOn h (Icc lo hi)) (hinj : InjOn h (Icc lo hi)) :
    h '' Icc lo hi = uIcc (h lo) (h hi) := by
  refine Subset.antisymm ?_ ((uIcc_of_le hle).symm ▸ intermediate_value_uIcc
    ((uIcc_of_le hle).symm ▸ hc))
  rintro _ ⟨t, ht, rfl⟩
  rcases hc.strictMonoOn_of_injOn_Icc' hle hinj with hm | hm
  · exact mem_uIcc.2 (.inl ⟨hm.monotoneOn (left_mem_Icc.2 hle) ht ht.1,
      hm.monotoneOn ht (right_mem_Icc.2 hle) ht.2⟩)
  · exact mem_uIcc.2 (.inr ⟨hm.antitoneOn ht (right_mem_Icc.2 hle) ht.2,
      hm.antitoneOn (left_mem_Icc.2 hle) ht ht.1⟩)

/-- The angle of the slots at the ends of the interval, for the width `b`. -/
def seamAngle (b : ℝ) : ℝ :=
  Real.arctan (b / 16)

theorem seamAngle_pos {b : ℝ} (hb : 0 < b) : 0 < seamAngle b :=
  Real.arctan_pos.2 (by positivity)

theorem seamAngle_le {b : ℝ} (hb : 0 ≤ b) : seamAngle b ≤ b / 16 := by
  rcases hb.eq_or_lt with rfl | h
  · simp [seamAngle]
  have h1 := seamAngle_pos h
  have h2 := Real.le_tan h1.le (Real.arctan_lt_pi_div_two _)
  rwa [seamAngle, Real.tan_arctan] at h2

theorem tan_side_mul_seamAngle (upper : Bool) (b : ℝ) :
    Real.tan (side upper * -seamAngle b) = -(side upper * b) / 16 := by
  cases upper <;> simp [side, seamAngle, Real.tan_neg, Real.tan_arctan, neg_div]

/-- A point of the circle is the polar point of the arcsine of its height from the nearer end. -/
theorem eq_endPolar_arcsin {p : ℝ × ℝ} (hp : p.1 ^ 2 + p.2 ^ 2 = 1) :
    p = endPolar (decide (0 ≤ p.1)) 1 (Real.arcsin p.2) := by
  have h2 : |p.2| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg p.1])
  obtain ⟨hl, hu⟩ := abs_le.1 h2
  refine Prod.ext ?_ ?_
  · show p.1 = side _ * (1 * Real.cos (Real.arcsin p.2))
    rw [one_mul, Real.cos_arcsin, show 1 - p.2 ^ 2 = p.1 ^ 2 by linarith, Real.sqrt_sq_eq_abs]
    rcases le_or_gt 0 p.1 with h0 | h0
    · simp [side, h0, abs_of_nonneg h0]
    · simp [side, not_le.2 h0, abs_of_neg h0]
  · show p.2 = 1 * Real.sin (Real.arcsin p.2)
    rw [Real.sin_arcsin hl hu, one_mul]

/-- Polar points of radius `1` are on the circle. -/
theorem endPolar_one_sq (s : Bool) (φ : ℝ) :
    (endPolar s 1 φ).1 ^ 2 + (endPolar s 1 φ).2 ^ 2 = 1 := by
  cases s <;> simp [endPolar, side]

theorem endPolar_one_injOn {s s' : Bool} {φ φ' : ℝ} (hφ : |φ| < π / 2) (hφ' : |φ'| < π / 2)
    (h : endPolar s 1 φ = endPolar s' 1 φ') : s = s' ∧ φ = φ' := by
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  simp only [one_mul] at h1 h2
  obtain rfl := Real.injOn_sin (Ioo_subset_Icc_self (abs_lt.1 hφ))
    (Ioo_subset_Icc_self (abs_lt.1 hφ')) h2
  have hc := Real.cos_pos_of_mem_Ioo (abs_lt.1 hφ)
  refine ⟨?_, rfl⟩
  cases s <;> cases s' <;> simp [side] at h1 ⊢ <;> linarith

variable {k : Type w} [Semiring k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [BraidedCategory C]
  {A : C} [MonObj A] {X : WorldSheet k A} {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A}

/-- Polar points of small angles are in the strip. -/
theorem endPolar_mem_discStrip (s : Bool) {ε φ : ℝ} (hφ : |φ| < ε) :
    endPolar s 1 φ ∈ discStrip ε :=
  ⟨endPolar_mem_disc s φ ⟨zero_le_one, le_rfl⟩,
    (abs_endPolar_snd_le s φ ⟨zero_le_one, le_rfl⟩).trans_lt hφ⟩

namespace IsIntervalCollar


theorem lt_pi_div_two (hf : IsIntervalCollar X f ε M N) {φ : ℝ} (hφ : |φ| < ε) : |φ| < π / 2 := by
  linarith [hf.width.2, Real.two_le_pi]

theorem endArc_injective (hf : IsIntervalCollar X f ε M N) {s s' : Bool} {φ φ' : ℝ}
    (hφ : |φ| < ε) (hφ' : |φ'| < ε) (h : f (endPolar s 1 φ) = f (endPolar s' 1 φ')) :
    s = s' ∧ φ = φ' :=
  endPolar_one_injOn (hf.lt_pi_div_two hφ) (hf.lt_pi_div_two hφ')
    (hf.injOn (endPolar_mem_discStrip s hφ) (endPolar_mem_discStrip s' hφ') h)

theorem endArc_mem_boundary (hf : IsIntervalCollar X f ε M N) (s : Bool) {φ : ℝ} (hφ : |φ| < ε) :
    f (endPolar s 1 φ) ∈ (𝓡∂ 2).boundary X.carrier :=
  (hf.boundary _ (endPolar_mem_discStrip s hφ)).2 (endPolar_one_sq s φ)

theorem contMDiffOn_endArc (hf : IsIntervalCollar X f ε M N) (s : Bool) :
    ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun φ => f (endPolar s 1 φ)) (Ioo (-ε) ε) :=
  hf.contMDiffOn.comp (show ContDiff ℝ ∞ fun φ => endPolar s 1 φ by
    unfold endPolar; fun_prop).contMDiff.contMDiffOn fun _ hφ =>
      endPolar_mem_discStrip s (abs_lt.2 hφ)

theorem continuousOn_endArc (hf : IsIntervalCollar X f ε M N) (s : Bool) {lo hi : ℝ}
    (hlo : -ε < lo) (hhi : hi < ε) :
    ContinuousOn (fun φ => f (endPolar s 1 φ)) (Icc lo hi) :=
  (hf.contMDiffOn_endArc s).continuousOn.mono (Icc_subset_Ioo hlo hhi)

/-- The height of a point of the strip is a differentiable function on the sheet. -/
theorem mdifferentiableAt_height (hf : IsIntervalCollar X f ε M N) {z : ℝ × ℝ}
    (hz : z ∈ discStrip ε) : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℝ)
      (fun x => (Function.invFunOn f (discStrip ε) x).2) (f z) := by
  have hd : FlatDisc.flatCoord (FlatDisc.flatPt z) = z := FlatDisc.flatCoord_flatPt hz.1
  have hF := (hf.spec (x := FlatDisc.flatPt z) (by rw [hd]; exact hz.2)).1
  have hFz : (f ∘ FlatDisc.flatCoord) (FlatDisc.flatPt z) = f z := congrArg f hd
  have hsrc : f z ∈ hF.localInverse.source := hFz ▸ hF.localInverse_mem_source
  have hinv : hF.localInverse (f z) = FlatDisc.flatPt z := by
    rw [← hFz]
    exact hF.localInverse_left_inv hF.localInverse_mem_target
  have hcont : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ hF.localInverse (f z) :=
    hFz ▸ hF.localInverse_contMDiffAt
  have hco : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞
      (fun x => (FlatDisc.flatCoord (hF.localInverse x)).2) (f z) :=
    (contDiff_snd.contMDiff.comp FlatDisc.contMDiff_flatCoord).contMDiffAt.comp _ hcont
  refine (hco.congr_of_eventuallyEq ?_).mdifferentiableAt (by simp)
  have hev : ∀ᶠ x in 𝓝 (f z), |(FlatDisc.flatCoord (hF.localInverse x)).2| < ε :=
    (hco.continuousAt.abs).eventually_lt_const (by
      show |(FlatDisc.flatCoord (hF.localInverse (f z))).2| < ε
      rw [hinv, hd]
      exact hz.2)
  filter_upwards [hF.localInverse.open_source.mem_nhds hsrc, hev] with x hx hxε
  show (Function.invFunOn f (discStrip ε) x).2 = _
  conv_lhs => rw [← hF.localInverse_right_inv hx]
  exact congrArg Prod.snd (hf.injOn.leftInvOn_invFunOn ⟨FlatDisc.flatCoord_mem _, hxε⟩)

/-- **Velocities along the arc at an end.**  A curve which runs along it has a multiple of the
velocity of the arc, of the sign with which its angle grows. -/
theorem exists_velocity_endArc (hf : IsIntervalCollar X f ε M N) {g : ℝ → X.carrier} {s : Bool}
    {φ : ℝ → ℝ} {l m p q t : ℝ} (hpq : p < q) (ht : t ∈ Icc p q)
    (hsub : Icc p q ⊆ Icc l m)
    (hg : MDifferentiableWithinAt 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc l m) t)
    (hreg : mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc l m) t 1 ≠ 0)
    (hφ : ∀ u ∈ Icc p q, |φ u| < ε ∧ g u = f (endPolar s 1 (φ u))) :
    ∃ d : ℝ, (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc l m) t 1 : EuclideanSpace ℝ (Fin 2)) =
        d • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun ψ => f (endPolar s 1 ψ)) (φ t) (1 : ℝ) :
          EuclideanSpace ℝ (Fin 2)) ∧
      (StrictMonoOn φ (Icc p q) → 0 < d) ∧ (StrictAntiOn φ (Icc p q) → d < 0) := by
  obtain ⟨htε, hgt⟩ := hφ t ht
  set Q : ℝ → ℝ := fun u => (Function.invFunOn f (discStrip ε) (g u)).2 with hQ
  have hQ' : ∀ u ∈ Icc p q, Q u = Real.sin (φ u) := fun u hu => by
    rw [hQ]
    show (Function.invFunOn f (discStrip ε) (g u)).2 = _
    rw [(hφ u hu).2, hf.injOn.leftInvOn_invFunOn (endPolar_mem_discStrip s (hφ u hu).1)]
    exact one_mul _
  have hφQ : ∀ u ∈ Icc p q, φ u = Real.arcsin (Q u) := fun u hu => by
    obtain ⟨h1, h2⟩ := abs_lt.1 (hf.lt_pi_div_two (hφ u hu).1)
    rw [hQ' u hu, Real.arcsin_sin h1.le h2.le]
  have hQd : DifferentiableWithinAt ℝ Q (Icc p q) t := by
    have h := (hgt ▸ hf.mdifferentiableAt_height
      (endPolar_mem_discStrip s htε)).comp_mdifferentiableWithinAt
      t (hg.mono hsub)
    exact mdifferentiableWithinAt_iff_differentiableWithinAt.1 h
  have hQt : Q t ∈ Ioo (-1 : ℝ) 1 := by
    have h1 := hQ' t ht
    have h2 := (Real.abs_sin_le_abs (x := φ t)).trans_lt (htε.trans hf.width.2)
    rw [h1]
    exact abs_lt.1 h2
  have hd : DifferentiableWithinAt ℝ φ (Icc p q) t :=
    ((Real.differentiableAt_arcsin.2 ⟨hQt.1.ne', hQt.2.ne⟩).comp_differentiableWithinAt t
      hQd).congr hφQ (hφQ t ht)
  have harc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun ψ => f (endPolar s 1 ψ)) (φ t) :=
    ((hf.contMDiffOn_endArc s).contMDiffAt (isOpen_Ioo.mem_nhds (abs_lt.1 htε))).mdifferentiableAt
      (by simp)
  have hu : UniqueDiffWithinAt ℝ (Icc p q) t := uniqueDiffOn_Icc hpq t ht
  have hvel : (mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) g (Icc l m) t 1 : EuclideanSpace ℝ (Fin 2)) =
      derivWithin φ (Icc p q) t • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun ψ => f (endPolar s 1 ψ)) (φ t)
        (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := by
    have h1 := (hg.hasMFDerivWithinAt.mono hsub).mfderivWithin hu.uniqueMDiffWithinAt
    rw [← h1, mfderivWithin_congr (fun u hu => (hφ u hu).2) hgt, ← mfderivWithin_univ]
    exact Net.mfderivWithin_comp_apply_one (μ := fun ψ => f (endPolar s 1 ψ))
      harc.mdifferentiableWithinAt hd.hasDerivWithinAt univ_mem hu
  have hne : derivWithin φ (Icc p q) t ≠ 0 := fun h0 => by
    rw [h0, zero_smul] at hvel
    exact hreg hvel
  exact ⟨_, hvel, fun hm => hne.lt_or_gt.resolve_left hm.monotoneOn.derivWithin_nonneg.not_gt,
    fun hm => hne.lt_or_gt.resolve_right hm.antitoneOn.derivWithin_nonpos.not_gt⟩

end IsIntervalCollar

namespace IsChordCollar

variable {c : BoundaryCollar X.carrier} {r : ℝ → ℝ} {a φ₁ : ℝ}

open BandProfile (radiusAt radiusAt_of_le)

/-- The collar moves the arc at an end onto a straight line. -/
theorem push_endArc (hc : IsChordCollar f c r a φ₁) (hf : IsIntervalCollar X f ε M N)
    (hr : IsLineRadius r) (hφ₁ : φ₁ ∈ Ioo 0 ε) (s : Bool) {φ : ℝ} (hφ : φ ∈ Icc (-φ₁) φ₁) :
    c.push (f (endPolar s 1 φ)) = f (side s * (2 / 5), 2 / 5 * Real.tan φ) := by
  obtain ⟨bottom, hb, -⟩ := hc.lines
  have h4 := hc.depth.1.1
  have h0 := hb s 0 ⟨le_rfl, by linarith⟩ φ hφ
  have hL := radius_mem hr φ
  rw [radiusAt_of_le hL zero_le_one, zero_mul, sub_zero] at h0
  rw [← h0, c.push_point_of_le le_rfl zero_le_one, zero_add,
    hb s 1 ⟨zero_le_one, by linarith⟩ φ hφ, radiusAt_of_le hL le_rfl, one_mul, sub_sub_cancel]
  have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo (abs_lt.1 (hf.lt_pi_div_two
    ((abs_le.2 hφ).trans_lt hφ₁.2)))
  have hst : r φ * Real.cos φ = 2 / 5 := by
    have h := hr.straight φ (half_le_abs_cos hf hφ₁ hφ)
    rwa [abs_of_pos hcos] at h
  refine congrArg f (Prod.ext ?_ ?_)
  · show side s * (r φ * Real.cos φ) = side s * (2 / 5)
    rw [hst]
  · show r φ * Real.sin φ = 2 / 5 * Real.tan φ
    rw [Real.tan_eq_sin_div_cos, ← hst]
    field_simp

/-- The edge meets the boundary only at the ends of the interval. -/
theorem eq_end_of_edgeArc (hc : IsChordCollar f c r a φ₁) (hf : IsIntervalCollar X f ε M N)
    (hr : IsLineRadius r) (hφ₁ : φ₁ ∈ Ioo 0 ε) {b : ℝ} (hb : b ∈ Ioc 0 (φ₁ / 100)) {e : ℝ → ℝ}
    (he : IsEdgeHeight e) {x : X.carrier} (hx : x ∈ (𝓡∂ 2).boundary X.carrier)
    (hxe : x ∈ edgeArc f c b e) : ∃ s, x = f (side s, 0) := by
  obtain ⟨u, hu, h⟩ := hxe
  have hε := hf.width
  have hz2 : |(stripPoint b (u, e u)).2| ≤ b / 2 := abs_le.2
    ⟨show -(b / 2) ≤ b * (20 - e u) / 40 by nlinarith [(he.mem u).2, hb.1],
      show b * (20 - e u) / 40 ≤ b / 2 by nlinarith [(he.mem u).1, hb.1]⟩
  have hz : stripPoint b (u, e u) ∈ unitDisc := by
    show ((u - 20) / 25) ^ 2 + (stripPoint b (u, e u)).2 ^ 2 ≤ 1
    have h2 : (stripPoint b (u, e u)).2 ^ 2 ≤ (1 / 4) ^ 2 :=
      sq_le_sq' (by linarith [(abs_le.1 hz2).1, hb.2, hφ₁.2, hε.2])
        (by linarith [(abs_le.1 hz2).2, hb.2, hφ₁.2, hε.2])
    nlinarith [hu.1, hu.2]
  have habs := hc.abs_fst_of_push_boundary hf hr hφ₁ hx hz
    (hz2.trans (by linarith [hb.2, hb.1])) h.symm
  have hu' : u = 10 ∨ u = 30 := by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 2 / 5)).1 habs with h' | h' <;>
      change (u - 20) / 25 = _ at h'
    · exact .inr (by linarith)
    · exact .inl (by linarith)
  refine ⟨decide (u = 30), c.injective_push (h.symm.trans ?_)⟩
  have hp : (side (decide (u = 30)), (0 : ℝ)) = endPolar (decide (u = 30)) 1 0 := by
    simp [endPolar]
  rw [hp, hc.push_endArc hf hr hφ₁ _ ⟨by linarith [hφ₁.1], hφ₁.1.le⟩, Real.tan_zero, mul_zero]
  refine congrArg f (Prod.ext ?_ ?_)
  · show (u - 20) / 25 = _
    rcases hu' with rfl | rfl <;> norm_num [side]
  · show b * (20 - e u) / 40 = _
    rcases hu' with rfl | rfl <;> simp [he.ends.1, he.ends.2]

end IsChordCollar

namespace StripPieces

section

variable [RightRigidCategory C] {A : C} [FrobeniusObj A] {X : WorldSheet k A}
  {f : ℝ × ℝ → X.carrier} {ε : ℝ} {M N : Mod C A} {c : BoundaryCollar X.carrier} {r : ℝ → ℝ}
  {a φ₁ b : ℝ} {e : ℝ → ℝ} {G : Set X.carrier} (S : StripPieces f c b φ₁ e G)

/-- The slot of an end of the interval on the side `upper` of the boundary line. -/
def foot (right upper : Bool) : Fin (S.size (some right)) :=
  if upper then S.up right else S.down right

omit [RightRigidCategory C] in
theorem push_foot (right upper : Bool) : c.push ((S.disc (some right)).rayCurve (S.angle _)
    (S.foot right upper) ((S.piece (some right)).a (S.foot right upper))) =
      f (stripPoint b (if right then 30 else 10, if upper then 21 else 19)) := by
  cases upper
  exacts [S.push_down right, S.push_up right]

theorem stripPoint_foot (right upper : Bool) :
    stripPoint b (if right then 30 else 10, if upper then 21 else 19) =
      (side right * (2 / 5), 2 / 5 * Real.tan (side upper * -seamAngle b)) := by
  rw [tan_side_mul_seamAngle]
  cases right <;> cases upper <;> refine Prod.ext ?_ ?_ <;> simp [stripPoint, side] <;> ring

theorem abs_side_mul (upper : Bool) (x : ℝ) : |side upper * x| = |x| := by
  cases upper <;> simp [side]

theorem side_mul_side_mul (upper : Bool) (x : ℝ) : side upper * (side upper * x) = x := by
  cases upper <;> simp [side]

theorem seamAngle_lt (hb : b ∈ Ioc 0 (φ₁ / 100)) : seamAngle b < φ₁ :=
  (seamAngle_le hb.1.le).trans_lt (by linarith [hb.1, hb.2])

omit [RightRigidCategory C] in
theorem side_mul_seamAngle_mem (hb : b ∈ Ioc 0 (φ₁ / 100)) (upper : Bool) :
    side upper * -seamAngle b ∈ Icc (-φ₁) φ₁ :=
  abs_le.1 (by
    rw [abs_side_mul, abs_neg, abs_of_pos (seamAngle_pos hb.1)]
    exact (seamAngle_lt hb).le)

omit [RightRigidCategory C] in
/-- The slots at the ends stand at the angle of the slots. -/
theorem foot_point (hc : IsChordCollar f c r a φ₁) (hf : IsIntervalCollar X f ε M N)
    (hr : IsLineRadius r) (hφ₁ : φ₁ ∈ Ioo 0 ε) (hb : b ∈ Ioc 0 (φ₁ / 100))
    (right upper : Bool) : (S.disc (some right)).rayCurve (S.angle _) (S.foot right upper)
        ((S.piece (some right)).a (S.foot right upper)) =
      f (endPolar right 1 (side upper * -seamAngle b)) := by
  refine c.injective_push ?_
  rw [S.push_foot, hc.push_endArc hf hr hφ₁ right (side_mul_seamAngle_mem hb upper),
    stripPoint_foot]

omit [RightRigidCategory C] in
theorem foot_injective (hc : IsChordCollar f c r a φ₁) (hf : IsIntervalCollar X f ε M N)
    (hr : IsLineRadius r) (hφ₁ : φ₁ ∈ Ioo 0 ε) (hb : b ∈ Ioc 0 (φ₁ / 100)) (right : Bool) :
    Function.Injective (S.foot right) := fun u u' h => by
  have h' := (S.foot_point hc hf hr hφ₁ hb right u).symm.trans
    ((congrArg (fun j => (S.disc (some right)).rayCurve (S.angle _) j
      ((S.piece (some right)).a j)) h).trans (S.foot_point hc hf hr hφ₁ hb right u'))
  have hlt : ∀ v, |side v * -seamAngle b| < ε := fun v =>
    (abs_le.2 (side_mul_seamAngle_mem hb v)).trans_lt hφ₁.2
  have h2 := (hf.endArc_injective (hlt u) (hlt u') h').2
  have h0 := seamAngle_pos hb.1
  cases u <;> cases u' <;> simp [side] at h2 ⊢ <;> linarith

omit [RightRigidCategory C] in
/-- A ray at an end leads into the upper or the lower boundary line or to the middle. -/
theorem eq_foot_or_arm (hc : IsChordCollar f c r a φ₁) (hf : IsIntervalCollar X f ε M N)
    (hr : IsLineRadius r) (hφ₁ : φ₁ ∈ Ioo 0 ε) (hb : b ∈ Ioc 0 (φ₁ / 100)) (right : Bool)
    (j : Fin (S.size (some right))) : (∃ upper, j = S.foot right upper) ∨ j = S.arm right := by
  classical
  have hne : ∀ upper, S.foot right upper ≠ S.arm right := fun upper h => by
    have h' := (S.push_foot right upper).symm.trans ((congrArg (fun i => c.push
      ((S.disc (some right)).rayCurve (S.angle _) i ((S.piece (some right)).a i))) h).trans
      (S.push_arm right))
    have hb' : b ≤ 1 / 100 := by linarith [hb.2, hφ₁.2, hf.width.2]
    have hmem : ∀ u v : ℝ, u ∈ Icc (10 : ℝ) 30 → v ∈ Icc (19 : ℝ) 21 →
        stripPoint b (u, v) ∈ discStrip ε := fun u v hu hv => by
      have h2 : |b * (20 - v) / 40| ≤ b / 40 := by
        rw [abs_le]
        constructor <;> nlinarith [hv.1, hv.2, hb.1]
      refine ⟨?_, h2.trans_lt (by linarith [hb.1, hb.2, hφ₁.2])⟩
      show ((u - 20) / 25) ^ 2 + (b * (20 - v) / 40) ^ 2 ≤ 1
      have h3 : (b * (20 - v) / 40) ^ 2 ≤ (1 / 4) ^ 2 :=
        sq_le_sq' (by linarith [(abs_le.1 h2).1]) (by linarith [(abs_le.1 h2).2])
      nlinarith [hu.1, hu.2]
    have h3 : stripPoint b (if right then 30 else 10, if upper then 21 else 19) =
        stripPoint b (if right then (28, 21) else (11, 19)) := by
      refine hf.injOn ?_ ?_ h'
      · exact hmem _ _ (by cases right <;> norm_num) (by cases upper <;> norm_num)
      · cases right <;> exact hmem _ _ (by norm_num) (by norm_num)
    have h4 := congrArg Prod.fst h3
    cases right <;> norm_num [stripPoint] at h4
  have hcard : ({S.foot right true, S.foot right false, S.arm right} :
      Finset (Fin (S.size (some right)))).card = 3 := by
    refine Finset.card_eq_three.2 ⟨_, _, _, fun h => ?_, hne true, hne false, rfl⟩
    exact Bool.noConfusion (S.foot_injective hc hf hr hφ₁ hb right h)
  have huniv := Finset.eq_univ_of_card _
    (hcard.trans ((Fintype.card_fin _).trans (S.size_end right)).symm)
  have hj := huniv.ge (Finset.mem_univ j)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with h | h | h
  exacts [.inl ⟨true, h⟩, .inl ⟨false, h⟩, .inr h]

omit [RightRigidCategory C] in
/-- The points of the rays are near the interval, and the boundary there is the arcs at its
ends. -/
theorem exists_eq_endPolar (hf : IsIntervalCollar X f ε M N) (hφ₁ : φ₁ ∈ Ioo 0 ε) {x : X.carrier}
    {i : Option Bool} (hx : x ∈ (S.disc i).carrier) (hxb : x ∈ (𝓡∂ 2).boundary X.carrier) :
    ∃ s φ, φ ∈ Icc (-φ₁) φ₁ ∧ x = f (endPolar s 1 φ) := by
  obtain ⟨z, ⟨hz, hz2⟩, rfl⟩ := S.region_subset i (S.disc_subset i hx)
  have hsq := (hf.boundary z ⟨hz, hz2.trans_lt (by linarith [hφ₁.1, hφ₁.2])⟩).1 hxb
  refine ⟨_, Real.arcsin z.2, abs_le.1 ?_, congrArg f (eq_endPolar_arcsin hsq)⟩
  have hπ : φ₁ ≤ π / 2 := by linarith [hφ₁.2, hf.width.2, Real.two_le_pi]
  have hsin : φ₁ / 8 ≤ Real.sin φ₁ := by
    refine le_trans ?_ (Real.mul_le_sin hφ₁.1.le hπ)
    refine (le_of_eq (by ring : φ₁ / 8 = 1 / 8 * φ₁)).trans
      (mul_le_mul_of_nonneg_right ?_ hφ₁.1.le)
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_le_four]
  obtain ⟨h1, h2⟩ := abs_le.1 (hz2.trans hsin)
  rw [abs_le, ← Real.arcsin_sin (x := φ₁) (by linarith [hφ₁.1]) hπ,
    ← Real.arcsin_neg]
  exact ⟨Real.monotone_arcsin h1, Real.monotone_arcsin h2⟩

omit [RightRigidCategory C] in
include S in
theorem ray_subset_boundary (hc : IsChordCollar f c r a φ₁) (hf : IsIntervalCollar X f ε M N)
    (hr : IsLineRadius r) (hφ₁ : φ₁ ∈ Ioo 0 ε) (hb : b ∈ Ioc 0 (φ₁ / 100)) (he : IsEdgeHeight e)
    (hG : ∀ z ∈ unitDisc, |z.2| ≤ φ₁ / 8 → (f z ∈ G ↔ f z ∈ (𝓡∂ 2).boundary X.carrier ∨
      f z ∈ edgeArc f c b e)) (right : Bool) (j : Fin (S.size (some right))) {ρ : ℝ}
    (hρ : ρ ∈ Ioc 0 (S.disc (some right)).radius)
    (hx : (S.disc (some right)).rayCurve (S.angle _) j ρ ∈ (𝓡∂ 2).boundary X.carrier) :
    ∀ ρ ∈ Icc 0 (S.disc (some right)).radius,
      (S.disc (some right)).rayCurve (S.angle _) j ρ ∈ (𝓡∂ 2).boundary X.carrier := by
  set W := S.disc (some right) with hW
  set R := W.radius
  set γ := W.rayCurve (S.angle (some right)) j with hγ
  have hcont := (S.star (some right)).continuousOn_rayCurve j
  have hE : IsClosed (edgeArc f c b e) := by
    refine (IsCompact.image_of_continuousOn isCompact_Icc ?_).isClosed.preimage
      c.contMDiff_push.continuous
    refine hf.contMDiffOn.continuousOn.comp (Continuous.continuousOn ?_) fun u hu => ?_
    · have := he.smooth.continuous
      unfold stripPoint
      fun_prop
    · have h2 : |b * (20 - e u) / 40| ≤ b / 2 := by
        rw [abs_le]
        constructor <;> nlinarith [(he.mem u).1, (he.mem u).2, hb.1]
      refine ⟨?_, h2.trans_lt (by linarith [hb.1, hb.2, hφ₁.2])⟩
      show ((u - 20) / 25) ^ 2 + (b * (20 - e u) / 40) ^ 2 ≤ 1
      have h3 : (b * (20 - e u) / 40) ^ 2 ≤ (1 / 4) ^ 2 :=
        sq_le_sq' (by linarith [(abs_le.1 h2).1, hb.2, hφ₁.2, hf.width.2])
          (by linarith [(abs_le.1 h2).2, hb.2, hφ₁.2, hf.width.2])
      nlinarith [hu.1, hu.2]
  have hB : IsClosed ((𝓡∂ 2).boundary X.carrier) :=
    ModelWithCorners.isClosed_boundary (I := 𝓡∂ 2) (n := ∞) (by simp)
  have hcover : γ '' Ioc 0 R ⊆ (𝓡∂ 2).boundary X.carrier ∪ edgeArc f c b e := by
    rintro _ ⟨u, hu, rfl⟩
    obtain ⟨hmG, hmd⟩ := (S.star (some right)).rayCurve_mem (j := j) (Ioc_subset_Icc_self hu)
    obtain ⟨z, ⟨hz, hz2⟩, e'⟩ := S.region_subset _ (S.disc_subset _ hmd)
    rw [show γ u = f z from e'.symm]
    exact (hG z hz hz2).1 (e'.symm ▸ hmG)
  have hdisj : γ '' Ioc 0 R ∩ ((𝓡∂ 2).boundary X.carrier ∩ edgeArc f c b e) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 ?_
    rintro _ ⟨⟨u, hu, rfl⟩, h1, h2⟩
    obtain ⟨s, hs⟩ := hc.eq_end_of_edgeArc hf hr hφ₁ hb he h1 h2
    rw [← S.point_end, ← S.centre] at hs
    have hd : γ u ∈ W.carrier := ((S.star _).rayCurve_mem (Ioc_subset_Icc_self hu)).2
    obtain rfl : s = right := by
      by_contra hne
      refine disjoint_left.1 (S.apart (Option.some_injective _ |>.ne hne)) (S.disc_subset _
        ((S.disc (some s)).openPart_subset_carrier (S.disc (some s)).centrePt_mem_openPart))
        (S.disc_subset _ ?_)
      exact hs ▸ hd
    exact (S.star _).rayCurve_ne_centrePt hu hs
  have hsub : γ '' Ioc 0 R ⊆ (𝓡∂ 2).boundary X.carrier := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_Ioc.image _ (hcont.mono Ioc_subset_Icc_self)) _ _ hB hE hcover hdisj with
      h | h
    · exact h
    · exact absurd (show γ ρ ∈ γ '' Ioc 0 R ∩ ((𝓡∂ 2).boundary X.carrier ∩ edgeArc f c b e) from
        ⟨mem_image_of_mem _ hρ, hx, h (mem_image_of_mem _ hρ)⟩)
          (by rw [hdisj]; exact notMem_empty _)
  intro u hu
  have h1 := (hcont.mono (closure_Ioc W.radius_pos.ne).le).image_closure
  rw [closure_Ioc W.radius_pos.ne] at h1
  exact closure_minimal hsub hB (h1 (mem_image_of_mem _ hu))

omit [RightRigidCategory C] in
/-- A ray at an end which meets the boundary ends at a slot on the boundary line. -/
theorem exists_eq_foot (hc : IsChordCollar f c r a φ₁) (hf : IsIntervalCollar X f ε M N)
    (hr : IsLineRadius r) (hφ₁ : φ₁ ∈ Ioo 0 ε) (hb : b ∈ Ioc 0 (φ₁ / 100)) (he : IsEdgeHeight e)
    (hG : ∀ z ∈ unitDisc, |z.2| ≤ φ₁ / 8 → (f z ∈ G ↔ f z ∈ (𝓡∂ 2).boundary X.carrier ∨
      f z ∈ edgeArc f c b e)) (right : Bool) (j : Fin (S.size (some right))) {ρ : ℝ}
    (hρ : ρ ∈ Ioc 0 (S.disc (some right)).radius)
    (hx : (S.disc (some right)).rayCurve (S.angle _) j ρ ∈ (𝓡∂ 2).boundary X.carrier) :
    ∃ upper, j = S.foot right upper := by
  refine (S.eq_foot_or_arm hc hf hr hφ₁ hb right j).resolve_right ?_
  rintro rfl
  have hbd := S.ray_subset_boundary hc hf hr hφ₁ hb he hG right _ hρ hx _
    (Ioo_subset_Icc_self ((S.piece (some right)).a_mem (S.arm right)))
  have hb1 : b ≤ 1 / 100 := by linarith [hb.2, hφ₁.2, hf.width.2]
  have h := hc.abs_fst_of_push_boundary hf hr hφ₁ hbd ?_ ?_ (S.push_arm right)
  · cases right <;> norm_num [stripPoint] at h
  · show ((_ - 20) / 25) ^ 2 + (b * (20 - _) / 40) ^ 2 ≤ 1
    have h3 : b ^ 2 ≤ (1 / 100) ^ 2 := by nlinarith [hb.1]
    cases right <;> norm_num <;> nlinarith
  · show |b * (20 - _) / 40| ≤ _
    cases right <;> norm_num <;> rw [abs_le] <;> constructor <;> linarith [hb.1, hb.2]

omit [RightRigidCategory C] in
/-- **The rays at the ends along the boundary line**: with the growing radius they run away from
the end, on their side, through the slot. -/
theorem exists_footRay (hc : IsChordCollar f c r a φ₁) (hf : IsIntervalCollar X f ε M N)
    (hr : IsLineRadius r) (hφ₁ : φ₁ ∈ Ioo 0 ε) (hb : b ∈ Ioc 0 (φ₁ / 100)) (he : IsEdgeHeight e)
    (hG : ∀ z ∈ unitDisc, |z.2| ≤ φ₁ / 8 → (f z ∈ G ↔ f z ∈ (𝓡∂ 2).boundary X.carrier ∨
      f z ∈ edgeArc f c b e)) (right upper : Bool) :
    ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Icc 0 (S.disc (some right)).radius) ∧
      StrictAntiOn ψ (Icc 0 (S.disc (some right)).radius) ∧ ψ 0 = 0 ∧
      ψ ((S.piece (some right)).a (S.foot right upper)) = -seamAngle b ∧
      ∀ ρ ∈ Icc 0 (S.disc (some right)).radius, ψ ρ ∈ Icc (-φ₁) 0 ∧
        (S.disc (some right)).rayCurve (S.angle _) (S.foot right upper) ρ =
          f (endPolar right 1 (side upper * ψ ρ)) := by
  set W := S.disc (some right) with hW
  set j := S.foot right upper with hj
  set γ := W.rayCurve (S.angle (some right)) j with hγ
  have hR : (0 : ℝ) < W.radius := W.radius_pos
  have hstar := S.star (some right)
  have ha := (S.piece (some right)).a_mem j
  have hβ : γ ((S.piece (some right)).a j) = f (endPolar right 1 (side upper * -seamAngle b)) :=
    S.foot_point hc hf hr hφ₁ hb right upper
  have hlt : ∀ {φ : ℝ}, φ ∈ Icc (-φ₁) φ₁ → |φ| < ε := fun {φ} h =>
    (abs_le.2 h).trans_lt hφ₁.2
  have hbd : ∀ ρ ∈ Icc 0 W.radius, γ ρ ∈ (𝓡∂ 2).boundary X.carrier :=
    S.ray_subset_boundary hc hf hr hφ₁ hb he hG right j ⟨ha.1, ha.2.le⟩
      (mem_of_eq_of_mem hβ (hf.endArc_mem_boundary right (hlt (side_mul_seamAngle_mem hb upper))))
  have hinj : InjOn γ (Icc 0 W.radius) := fun u hu v hv e => by
    rcases hu.1.eq_or_lt with rfl | hu0
    · rcases hv.1.eq_or_lt with rfl | hv0
      · rfl
      · exact (hstar.rayCurve_injective ⟨hv0, hv.2⟩ hu e.symm).2.symm
    · exact (hstar.rayCurve_injective ⟨hu0, hu.2⟩ hv e).2
  obtain ⟨s, h, hcont, hhi, hspec⟩ := exists_lift_of_cover (μ := γ)
    (g := fun s φ => f (endPolar s 1 φ)) (p := fun _ : Bool => -φ₁) (q := fun _ => φ₁) hR
    (hstar.continuousOn_rayCurve j) hinj
    (fun s => hf.continuousOn_endArc s (by linarith [hφ₁.2]) hφ₁.2)
    (fun s φ hφ φ' hφ' e => (hf.endArc_injective (hlt hφ) (hlt hφ') e).2)
    (fun ρ hρ => by
      obtain ⟨s, φ, hφ, e'⟩ := S.exists_eq_endPolar hf hφ₁
        (hstar.rayCurve_mem (j := j) (Ioo_subset_Icc_self hρ)).2 (hbd ρ (Ioo_subset_Icc_self hρ))
      exact ⟨s, φ, hφ, e'.symm⟩)
    (fun ρ _ s s' ⟨φ, hφ, e1⟩ ⟨φ', hφ', e2⟩ =>
      (hf.endArc_injective (hlt hφ) (hlt hφ') (e1.trans e2.symm)).1)
  have h0 := hspec 0 (left_mem_Icc.2 hR.le)
  have hzero : γ 0 = f (endPolar right 1 0) := by
    rw [show γ 0 = W.centrePt by simp [hγ, Net.Disc.rayCurve, Net.polar, Net.Disc.centrePt],
      S.centre, S.point_end]
    simp [endPolar]
  obtain ⟨rfl, hh0⟩ := hf.endArc_injective (hlt h0.1)
    (by rw [abs_zero]; linarith [hφ₁.1, hφ₁.2]) (h0.2.trans hzero)
  have hha : h ((S.piece (some s)).a j) = side upper * -seamAngle b :=
    (hf.endArc_injective (hlt (hspec _ (Ioo_subset_Icc_self ha)).1)
      (hlt (side_mul_seamAngle_mem hb upper))
      ((hspec _ (Ioo_subset_Icc_self ha)).2.trans hβ)).2
  have hψ0 : side upper * h 0 = 0 := by rw [hh0, mul_zero]
  have hψa : side upper * h ((S.piece (some s)).a j) = -seamAngle b := by
    rw [hha, side_mul_side_mul]
  have hψc : ContinuousOn (fun ρ => side upper * h ρ) (Icc 0 W.radius) :=
    continuousOn_const.mul hcont
  have hψi : InjOn (fun ρ => side upper * h ρ) (Icc 0 W.radius) :=
    (show Function.Injective fun x => side upper * x from fun x y e => by
      rw [← side_mul_side_mul upper x, ← side_mul_side_mul upper y]
      exact congrArg (side upper * ·) e).comp_injOn hhi
  have hanti : StrictAntiOn (fun ρ => side upper * h ρ) (Icc 0 W.radius) := by
    rcases hψc.strictMonoOn_of_injOn_Icc' hR.le hψi with hm | hm
    · have := hm (left_mem_Icc.2 hR.le) (Ioo_subset_Icc_self ha) ha.1
      simp only at this
      linarith [seamAngle_pos hb.1]
    · exact hm
  refine ⟨_, hψc, hanti, hψ0, hψa, fun ρ hρ => ⟨⟨?_, ?_⟩, ?_⟩⟩
  · have h1 := (abs_side_mul upper (h ρ)).le.trans (abs_le.2 (hspec ρ hρ).1)
    exact (abs_le.1 h1).1
  · exact (hanti.antitoneOn (left_mem_Icc.2 hR.le) hρ hρ.1).trans_eq hψ0
  · rw [side_mul_side_mul]
    exact (hspec ρ hρ).2.symm

end

end StripPieces

end DefectTQFT.FRS

end
