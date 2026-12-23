/-
The two sheets of the surface over the equator cut along the upper arcs.
-/
import Canon.Lemmas.BranchedCover.BridgeModel.Proofs.Curves

/-!
# The upper sheets

The radii from the centre of the upper hemisphere to the equator miss the upper bridges unless
they end on the upper arcs, so over the equator off these arcs the cover has two sections.  Around
an end of an arc the cover is the squaring map, in which the two sides of the positive axis lie
under opposite half planes: a lift continued across an arc changes the section.

## Main results

* `BranchedCover.BridgeModel.BridgeData.exists_upperSheets`: the sections.
* `BranchedCover.BridgeModel.BridgeData.upperSheets_change`: their change across an arc.
-/

open Set Metric Manifold Manifold3 Topology Filter
open scoped unitInterval

noncomputable section

namespace BranchedCover.BridgeModel.BridgeData

variable {g : ℕ} (D : BridgeData (g + 1))

/-- The equator without the upper arcs. -/
def upperOff : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  equator \ equatorPoint '' ⋃ i, D.upper i

variable {Y : Type*} [TopologicalSpace Y] {π : Y → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- **The sections.**  Over the equator off the upper arcs there are two continuous sections with
different values, which take all values there. -/
theorem exists_upperSheets (hπ : IsDoubleBranchedCover π D.carrier) :
    ∃ s : Fin 2 → C(D.upperOff, Y), (∀ i x, π (s i x) = (x : sphere _ _)) ∧
      (∀ x, s 0 x ≠ s 1 x) ∧ ∀ y, ∀ hy : π y ∈ D.upperOff, ∃ i, s i ⟨π y, hy⟩ = y := by
  let e := (ClosedBall.isClosedEmbedding_hemisphere (n := 3) 1).isEmbedding.toHomeomorph
  let ξ : D.upperOff → ClosedBall 3 := fun a => e.symm ⟨a, a.2.1.1⟩
  have hξc : Continuous ξ := e.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hξ : ∀ a, ClosedBall.hemisphere 1 (ξ a) = (a : sphere _ _) := fun a =>
    congrArg Subtype.val (e.apply_symm_apply ⟨a, a.2.1.1⟩)
  have hξn : ∀ a, ‖(ξ a).val‖ = 1 := fun a => by
    obtain ⟨x, hx, hxa⟩ := mem_equator_iff.1 a.2.1
    rw [← ClosedBall.hemisphere_injective 1 (hxa.trans (hξ a).symm)]
    exact hx
  -- the radii
  have hnorm : ∀ p : I × D.upperOff, ‖(p.1 : ℝ) • (ξ p.2).val‖ ≤ 1 := fun p => by
    rw [norm_smul, hξn, mul_one, Real.norm_of_nonneg p.1.2.1]
    exact p.1.2.2
  let R : I × D.upperOff → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 := fun p =>
    ClosedBall.hemisphere 1 (ClosedBall.mk ((p.1 : ℝ) • (ξ p.2).val) (hnorm p))
  have hR : Continuous R := (ClosedBall.continuous_hemisphere 1).comp (continuous_induced_rng.2
    ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_induced_dom.comp (hξc.comp continuous_snd))))
  have hRB : ∀ p, R p ∈ (D.carrier)ᶜ := by
    rintro ⟨t, a⟩ h
    obtain ⟨_, ⟨z, hz, rfl⟩, e'⟩ : (t : ℝ) • (ξ a).val ∈ D.bridges D.upper :=
      (D.hemisphere_one_mem_carrier_iff _).1 h
    change (1 - bridgeHeight D.points (dir z)) • dir z = _ at e'
    have hlt : 0 < 1 - bridgeHeight D.points (dir z) :=
      sub_pos.2 (bridgeHeight_mem_Ico _ _).2
    have hn := congrArg norm e'
    rw [norm_smul, norm_smul, hξn, norm_dir, mul_one, mul_one, Real.norm_of_nonneg hlt.le,
      Real.norm_of_nonneg t.2.1] at hn
    rw [hn, smul_right_inj (hn ▸ hlt).ne'] at e'
    refine a.2.2 ⟨z, hz, ?_⟩
    rw [← hξ a]
    exact (hemisphere_eq_equatorPoint 1 e'.symm).symm
  have cov := isCoveringMap_restrictPreimage hπ
  let c₀ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    ClosedBall.hemisphere 1 (ClosedBall.mk 0 (by simp))
  have hR0 : ∀ a, R (0, a) = c₀ := fun a => by
    simp only [R, c₀]
    congr 1
    exact ClosedBall.ext (by simp [ClosedBall.val_mk])
  have hR1 : ∀ a, R (1, a) = (a : sphere _ _) := fun a => by
    rw [← hξ a]
    simp only [R]
    congr 1
    exact ClosedBall.ext (by simp [ClosedBall.val_mk])
  by_cases hE : Nonempty D.upperOff
  swap
  · rw [not_nonempty_iff] at hE
    exact ⟨fun _ => ⟨isEmptyElim, by fun_prop⟩, fun _ x => isEmptyElim x, fun x => isEmptyElim x,
      fun y hy => isEmptyElim (⟨π y, hy⟩ : D.upperOff)⟩
  obtain ⟨a₀⟩ := hE
  have hc₀ : c₀ ∉ D.carrier := hR0 a₀ ▸ hRB (0, a₀)
  have h2 : Nat.card (π ⁻¹' {c₀}) = 2 := by simpa using (hπ.1 _ hc₀).natCard_fiber
  obtain ⟨y₀, y₁, hy, -⟩ := Nat.card_eq_two_iff.1 h2
  let H : C(I × D.upperOff, ↥(D.carrier)ᶜ) := ⟨fun p => ⟨R p, hRB p⟩, hR.subtype_mk _⟩
  let start : Fin 2 → C(D.upperOff, π ⁻¹' (D.carrier)ᶜ) := fun i => .const _
    ⟨![y₀.1, y₁.1] i, by
      have : π (![y₀.1, y₁.1] i) = c₀ := by fin_cases i <;> [exact y₀.2; exact y₁.2]
      rw [mem_preimage, this]
      exact hc₀⟩
  have hstart : ∀ i a, H (0, a) = (D.carrier)ᶜ.restrictPreimage π (start i a) := fun i a => by
    refine Subtype.ext ((hR0 a).trans ?_)
    show c₀ = π (![y₀.1, y₁.1] i)
    fin_cases i <;> [exact y₀.2.symm; exact y₁.2.symm]
  let L : Fin 2 → C(I × D.upperOff, π ⁻¹' (D.carrier)ᶜ) := fun i =>
    cov.liftHomotopy H (start i) (hstart i)
  have hL : ∀ i p, π (L i p).1 = R p := fun i p =>
    congrArg Subtype.val (congrFun (cov.liftHomotopy_lifts H (start i) (hstart i)) p)
  let s : Fin 2 → C(D.upperOff, Y) := fun i =>
    ⟨fun a => (L i (1, a)).1, by fun_prop⟩
  have hs : ∀ i x, π (s i x) = (x : sphere _ _) := fun i x => (hL i _).trans (hR1 x)
  have hne : ∀ x, s 0 x ≠ s 1 x := fun x hx => by
    have h := cov.eq_of_comp_eq (g₁ := fun t => L 0 (t, x)) (g₂ := fun t => L 1 (t, x))
      (by fun_prop) (by fun_prop)
      (funext fun t => Subtype.ext ((hL 0 _).trans (hL 1 _).symm)) 1 (Subtype.ext hx)
    have h' := congrFun h 0
    simp only [L, IsCoveringMap.liftHomotopy_zero] at h'
    exact hy (Subtype.ext (by simpa [start] using congrArg Subtype.val h'))
  refine ⟨s, hs, hne, fun y hy' => ?_⟩
  have hB : π y ∉ D.carrier := fun h => hRB (1, ⟨π y, hy'⟩) ((hR1 ⟨π y, hy'⟩).symm ▸ h)
  have h2' : Nat.card (π ⁻¹' {π y}) = 2 := by simpa using (hπ.1 _ hB).natCard_fiber
  obtain ⟨a, b, -, hab⟩ := Nat.card_eq_two_iff.1 h2'
  have hall := fun q : π ⁻¹' {π y} => (hab.ge (mem_univ q) : q = a ∨ q = b)
  rcases hall ⟨y, rfl⟩ with ey | ey <;> rcases hall ⟨_, hs 0 ⟨π y, hy'⟩⟩ with e0 | e0 <;>
    rcases hall ⟨_, hs 1 ⟨π y, hy'⟩⟩ with e1 | e1
  all_goals first
    | exact ⟨0, congrArg Subtype.val (e0.trans ey.symm)⟩
    | exact ⟨1, congrArg Subtype.val (e1.trans ey.symm)⟩
    | exact absurd (congrArg Subtype.val (e0.trans e1.symm)) (hne _)

/-- **The change of the sections.**  Near an end from which an upper arc leaves along the positive
axis, a lift over a disc centred on that axis takes the values of one section above it and of the
other below. -/
theorem upperSheets_change [T2Space Y] (hπ : IsDoubleBranchedCover π D.carrier)
    {s : Fin 2 → C(D.upperOff, Y)} (hs : ∀ i x, π (s i x) = (x : sphere _ _))
    (hne : ∀ x, s 0 x ≠ s 1 x) (hall : ∀ y, ∀ hy : π y ∈ D.upperOff, ∃ i, s i ⟨π y, hy⟩ = y)
    {φ : ℂ → ℂ} (hφ : IsEmbedding φ) {ε : ℝ} (hε : 0 < ε) (h0 : dir (φ 0) ∈ D.points)
    (hB : ∀ w ∈ ball (0 : ℂ) ε, w ≠ 0 → dir (φ w) ∉ D.points)
    (hU : ∀ w ∈ ball (0 : ℂ) ε, φ w ∈ (⋃ i, D.upper i) ↔ w.im = 0 ∧ 0 ≤ w.re)
    {x δ : ℝ} (hδ : 0 < δ) (hδx : δ ≤ x) (hxε : x + δ ≤ ε) {τ : ℂ → Y}
    (hτ : ContinuousOn τ (ball (x : ℂ) δ))
    (hτp : ∀ w ∈ ball (x : ℂ) δ, π (τ w) = equatorPoint (φ w)) :
    ∃ j, ∀ w ∈ ball (x : ℂ) δ, ∀ hw : equatorPoint (φ w) ∈ D.upperOff,
      (0 < w.im → τ w = s j ⟨_, hw⟩) ∧ (w.im < 0 → τ w = s (1 - j) ⟨_, hw⟩) := by
  classical
  -- the chart of the disc about the end and the squaring map over it
  let u : ℂ → ℂ := fun z => ε • (Homeomorph.unitBall z : ℂ)
  let k : ℂ → ℝ := fun z => ε * (√(1 + ‖z‖ ^ 2))⁻¹
  have hk : ∀ z, u z = k z • z ∧ 0 < k z := fun z => by
    refine ⟨?_, mul_pos hε (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))⟩
    rw [mul_smul]
    rfl
  have hue : IsEmbedding u := (Homeomorph.smulOfNeZero ε hε.ne').isEmbedding.comp
    (IsEmbedding.subtypeVal.comp Homeomorph.unitBall.isEmbedding)
  have hub : ∀ z, u z ∈ ball (0 : ℂ) ε := fun z => by
    rw [mem_ball_zero_iff]
    show ‖ε • (Homeomorph.unitBall z : ℂ)‖ < ε
    rw [norm_smul, Real.norm_of_nonneg hε.le]
    exact mul_lt_of_lt_one_right hε (mem_ball_zero_iff.1 (Homeomorph.unitBall z).2)
  let q : ℂ → ℂ := fun w =>
    if h : ε⁻¹ • w ∈ ball (0 : ℂ) 1 then Homeomorph.unitBall.symm ⟨ε⁻¹ • w, h⟩ else 0
  have hmem : ∀ w ∈ ball (0 : ℂ) ε, ε⁻¹ • w ∈ ball (0 : ℂ) 1 := fun w hw => by
    rw [mem_ball_zero_iff] at hw ⊢
    rwa [norm_smul, Real.norm_of_nonneg (inv_pos.2 hε).le, inv_mul_lt_one₀ hε]
  have hq : ∀ w ∈ ball (0 : ℂ) ε, u (q w) = w := fun w hw => by
    simp only [u, q, dif_pos (hmem w hw), Homeomorph.apply_symm_apply]
    exact smul_inv_smul₀ hε.ne' w
  have hqc : ContinuousOn q (ball (0 : ℂ) ε) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine Continuous.congr (Homeomorph.unitBall.symm.continuous.comp
      (?_ : Continuous fun w : ball (0 : ℂ) ε => (⟨ε⁻¹ • (w : ℂ), hmem _ w.2⟩ : ball (0 : ℂ) 1)))
      fun w => by
        show _ = q (w : ℂ)
        simp only [q, dif_pos (hmem _ w.2), Function.comp_apply]
    exact (continuous_subtype_val.const_smul ε⁻¹).subtype_mk _
  obtain ⟨G, hG, hGp, -⟩ := D.exists_branchChart hπ (c := φ ∘ u) (hφ.comp hue)
    (by simpa [u] using h0) (fun z hz => hB _ (hub z) (by
      rw [(hk z).1]
      exact smul_ne_zero (hk z).2.ne' hz))
  -- off the positive axis the points lie off the arcs
  have hoff : ∀ v : ℂ, v.im ≠ 0 → equatorPoint (φ (u (v ^ 2))) ∈ D.upperOff := fun v hv => by
    refine ⟨equatorPoint_mem_equator _, ?_⟩
    rintro ⟨z, hz, e⟩
    rw [equatorPoint_injective e, hU _ (hub _), (hk _).1] at hz
    simp only [Complex.smul_im, Complex.smul_re, smul_eq_mul, mul_eq_zero, pow_two, Complex.mul_im, Complex.mul_re, mul_nonneg_iff_of_pos_left (hk _).2] at hz
    have hz1 := hz.1.resolve_left (hk _).2.ne'
    rcases mul_eq_zero.1 (show v.re * v.im = 0 by linarith) with e' | e'
    · exact hv (by have := hz.2; rw [e'] at this; nlinarith)
    · exact hv e'
  have hnB : ∀ w, w ∈ D.upperOff → w ∉ D.carrier := fun w hw hwB => by
    obtain ⟨y, hy, huniq⟩ := existsUnique_of_mem hπ hwB
    exact hne ⟨w, hw⟩ ((huniq _ (hs 0 _)).trans (huniq _ (hs 1 _)).symm)
  -- on the upper half plane the chart follows one section
  have hIim : (Complex.I).im ≠ 0 := by simp
  obtain ⟨j, hj⟩ := hall (G Complex.I) (by rw [hGp]; exact hoff _ hIim)
  have hjtop : ∀ v : ℂ, ∀ hv : 0 < v.im,
      G v = s j ⟨_, hoff v hv.ne'⟩ := by
    let f : ℂ → Y := fun v => if h : v.im ≠ 0 then s j ⟨_, hoff v h⟩ else G v
    have hf : ∀ v, ∀ h : v.im ≠ 0, f v = s j ⟨_, hoff v h⟩ := fun v h => dif_pos h
    have hfc : ContinuousOn f {v | 0 < v.im} := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine Continuous.congr ((s j).continuous.comp (?_ : Continuous fun v : {v : ℂ | 0 < v.im} =>
        (⟨_, hoff v v.2.ne'⟩ : D.upperOff))) fun v => (hf _ v.2.ne').symm
      exact ((continuous_equatorPoint.comp (hφ.continuous.comp hue.continuous)).comp
        (continuous_subtype_val.pow 2)).subtype_mk _
    have heq := lifts_eqOn hπ (convex_halfSpace_im_gt 0).isPreconnected
      hG.continuous.continuousOn hfc
      (fun v hv => by rw [hGp, hf v (ne_of_gt hv), hs]; rfl)
      (fun v hv => by rw [hGp]; exact hnB _ (hoff v (ne_of_gt hv)))
      (show Complex.I ∈ {v : ℂ | 0 < v.im} by simp) (by
        rw [hf _ hIim]
        convert hj.symm using 3
        exact (hGp _).symm)
    exact fun v hv => (heq hv).trans (hf v hv.ne')
  have hjbot : ∀ v : ℂ, ∀ hv : v.im < 0, G v = s (1 - j) ⟨_, hoff v hv.ne⟩ := fun v hv => by
    obtain ⟨i, hi⟩ := hall (G v) (by rw [hGp]; exact hoff v hv.ne)
    have hi' : s i ⟨_, hoff v hv.ne⟩ = G v := by
      convert hi using 3
      exact (hGp _).symm
    have hneg : G (-v) = s j ⟨_, hoff v hv.ne⟩ := by
      rw [hjtop (-v) (by simpa using hv)]
      simp only [neg_sq]
    have hvne : G v ≠ G (-v) := fun e => by
      have := congrArg Complex.im (hG.injective e)
      simp only [Complex.neg_im] at this
      linarith
    rw [← hi', show i = 1 - j by
      by_contra hij
      have : i = j := by fin_cases i <;> fin_cases j <;> simp_all
      exact hvne (hi'.symm.trans (this ▸ hneg.symm))]
  -- the square root near the disc
  let rt : ℂ → ℂ := fun z => ⟨√((‖z‖ + z.re) / 2), z.im / (2 * √((‖z‖ + z.re) / 2))⟩
  have hrt : ∀ z : ℂ, 0 < z.re → rt z ^ 2 = z ∧ 0 < √((‖z‖ + z.re) / 2) := fun z hz => by
    have h1 : 0 < (‖z‖ + z.re) / 2 := by linarith [norm_nonneg z]
    refine ⟨?_, Real.sqrt_pos.2 h1⟩
    have h3 : (0 : ℝ) < √((‖z‖ + z.re) / 2) := Real.sqrt_pos.2 h1
    have h4 : ‖z‖ * ‖z‖ = z.re * z.re + z.im * z.im := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, pow_two]
    refine Complex.ext ?_ ?_
    · simp only [rt, pow_two, Complex.mul_re]
      field_simp
      rw [show √((‖z‖ + z.re) / 2) ^ 4 = (√((‖z‖ + z.re) / 2) ^ 2) ^ 2 by ring,
        Real.sq_sqrt h1.le]
      nlinarith
    · simp only [rt, pow_two, Complex.mul_im]
      field_simp
      ring
  have hre : ∀ w ∈ ball (x : ℂ) δ, w ∈ ball (0 : ℂ) ε ∧ 0 < w.re := fun w hw => by
    rw [mem_ball, dist_eq_norm] at hw
    have h1 := (abs_lt.1 ((Complex.abs_re_le_norm (w - x)).trans_lt hw)).1
    simp only [Complex.sub_re, Complex.ofReal_re] at h1
    refine ⟨mem_ball_zero_iff.2 ?_, by linarith⟩
    have h2 := norm_le_norm_add_norm_sub' w (x : ℂ)
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ x)] at h2
    linarith
  have hqw : ∀ w ∈ ball (x : ℂ) δ,
      0 < (q w).re ∧ (0 < (q w).im ↔ 0 < w.im) ∧ ((q w).im < 0 ↔ w.im < 0) := fun w hw => by
    have h := hq w (hre w hw).1
    rw [(hk _).1] at h
    have hk0 := (hk (q w)).2
    have h1 := (hre w hw).2
    have e1 : w.re = k (q w) * (q w).re := by conv_lhs => rw [← h]; simp
    have e2 : w.im = k (q w) * (q w).im := by conv_lhs => rw [← h]; simp
    rw [e1] at h1
    rw [e2]
    exact ⟨(mul_pos_iff_of_pos_left hk0).1 h1, (mul_pos_iff_of_pos_left hk0).symm,
      ⟨fun h => mul_neg_of_pos_of_neg hk0 h, fun h => by nlinarith⟩⟩
  let ρ : ℂ → ℂ := fun w => rt (q w)
  have hρc : ContinuousOn ρ (ball (x : ℂ) δ) := by
    have hrtc : ContinuousOn rt {z | 0 < z.re} := by
      refine Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
        (f := fun z : ℂ => (√((‖z‖ + z.re) / 2), z.im / (2 * √((‖z‖ + z.re) / 2)))) ?_
      refine ContinuousOn.prodMk (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
      exact fun z hz => (mul_pos two_pos (hrt z hz).2).ne'
    exact hrtc.comp (hqc.mono fun w hw => (hre w hw).1) fun w hw => (hqw w hw).1
  have hρ : ∀ w ∈ ball (x : ℂ) δ, φ (u (ρ w ^ 2)) = φ w := fun w hw => by
    rw [(hrt _ (hqw w hw).1).1, hq w (hre w hw).1]
  have hτB : ∀ w ∈ ball (x : ℂ) δ, π (τ w) ∉ D.carrier := fun w hw h => by
    rw [hτp w hw, D.equatorPoint_mem_carrier_iff g.succ_pos] at h
    exact hB w (hre w hw).1 (fun e => by simpa [e] using (hre w hw).2) h
  have hxmem : (x : ℂ) ∈ ball (x : ℂ) δ := mem_ball_self hδ
  have hlift : ∀ sg : ℂ, sg ^ 2 = 1 → τ x = G (sg * ρ x) →
      ∀ w ∈ ball (x : ℂ) δ, τ w = G (sg * ρ w) := fun sg hσ he =>
    lifts_eqOn hπ (convex_ball _ _).isPreconnected hτ
      (hG.continuous.comp_continuousOn (continuousOn_const.mul hρc))
      (fun w hw => by
        rw [hτp w hw, hGp, Function.comp_apply, mul_pow, hσ, one_mul]
        exact congrArg equatorPoint (hρ w hw).symm) hτB hxmem he
  -- one of the two roots is followed
  have hcases : τ x = G (1 * ρ x) ∨ τ x = G (-1 * ρ x) := by
    have hxB := hτB _ hxmem
    have h2 : Nat.card (π ⁻¹' {π (τ x)}) = 2 := by simpa using (hπ.1 _ hxB).natCard_fiber
    obtain ⟨a, b, -, hab⟩ := Nat.card_eq_two_iff.1 h2
    have hall' := fun q : π ⁻¹' {π (τ x)} => (hab.ge (mem_univ q) : q = a ∨ q = b)
    have hm : ∀ sg : ℂ, sg ^ 2 = 1 → π (G (sg * ρ x)) = π (τ x) := fun sg hσ => by
      rw [hGp, mul_pow, hσ, one_mul, hτp _ hxmem]
      exact congrArg equatorPoint (hρ _ hxmem)
    have hne' : G (1 * ρ x) ≠ G (-1 * ρ x) := fun e => by
      have h := congrArg Complex.re (hG.injective e)
      have := (hrt _ (hqw _ hxmem).1).2
      simp only [ρ, rt, one_mul, neg_mul, Complex.neg_re] at h
      linarith
    rcases hall' ⟨τ x, rfl⟩ with e0 | e0 <;>
      rcases hall' ⟨_, hm 1 (one_pow 2)⟩ with e1 | e1 <;>
      rcases hall' ⟨_, hm (-1) (by norm_num)⟩ with e2 | e2
    all_goals first
      | exact Or.inl (congrArg Subtype.val (e0.trans e1.symm))
      | exact Or.inr (congrArg Subtype.val (e0.trans e2.symm))
      | exact absurd (congrArg Subtype.val (e1.trans e2.symm)) hne'
  have himρ : ∀ w ∈ ball (x : ℂ) δ,
      (0 < w.im → 0 < (ρ w).im) ∧ (w.im < 0 → (ρ w).im < 0) := fun w hw =>
    ⟨fun h => div_pos ((hqw w hw).2.1.2 h) (mul_pos two_pos (hrt _ (hqw w hw).1).2),
      fun h => div_neg_of_neg_of_pos ((hqw w hw).2.2.2 h) (mul_pos two_pos (hrt _ (hqw w hw).1).2)⟩
  have hkey : ∀ w ∈ ball (x : ℂ) δ, ∀ hw' : equatorPoint (φ w) ∈ D.upperOff, ∀ v : ℂ,
      v ^ 2 = ρ w ^ 2 → τ w = G v →
      (0 < v.im → τ w = s j ⟨_, hw'⟩) ∧ (v.im < 0 → τ w = s (1 - j) ⟨_, hw'⟩) := by
    intro w hw hw' v hv he
    constructor <;> intro hv'
    · rw [he, hjtop v hv']
      simp only [hv, hρ w hw]
    · rw [he, hjbot v hv']
      simp only [hv, hρ w hw]
  rcases hcases with h | h
  · refine ⟨j, fun w hw hw' => ?_⟩
    have hk' := hkey w hw hw' (ρ w) rfl (by simpa using hlift 1 (one_pow 2) h w hw)
    exact ⟨fun hi => hk'.1 ((himρ w hw).1 hi), fun hi => hk'.2 ((himρ w hw).2 hi)⟩
  · refine ⟨1 - j, fun w hw hw' => ?_⟩
    have hk' := hkey w hw hw' (-ρ w) (neg_sq _)
      (by simpa using hlift (-1) (by norm_num) h w hw)
    refine ⟨fun hi => hk'.2 ?_, fun hi => ?_⟩
    · simpa using (himρ w hw).1 hi
    · rw [sub_sub_cancel]
      exact hk'.1 (by simpa using (himρ w hw).2 hi)

end BranchedCover.BridgeModel.BridgeData
