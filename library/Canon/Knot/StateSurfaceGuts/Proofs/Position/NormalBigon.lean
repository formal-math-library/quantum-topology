/-
Pushing a bigon across the rim of a disc.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalBigonMap
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalPush
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscNeighbourhood

/-!
# Bigons are pushed across the rims

When a set straight at the rims holds, on the boundary in one ball, an arc of `P` with both ends
on one side of a disc over one edge, and nothing else near it, an isotopy that keeps `P` pushes
what lies over the part of the edge between the ends across the rim: rim crossings vanish and the
set stays straight at the rims.

## Main results

* `SkeinStructure.Guts.exists_openEmbedding_extending`: a rectangle in a surface lies in a chart.
* `SkeinStructure.Guts.DiscSystem.exists_push_bigon`: the push.
-/

open Set Topology Metric Complex Filter
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- An embedded convex body in a surface without boundary extends to an open plane in it. -/
theorem exists_openEmbedding_extending {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [SecondCountableTopology Y] (hY : Canon.HasPlaneCharts Y) {R : Set ℂ} (hRc : IsCompact R)
    (hR : Convex ℝ R) (hRi : (interior R).Nonempty) {G : ℂ → Y} (hG : ContinuousOn G R)
    (hGi : InjOn G R) : ∃ Φ : ℂ → Y, IsOpenEmbedding Φ ∧ EqOn Φ G R := by
  obtain ⟨φ, -, hφ, -⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hR hRi hRc.isBounded
  rw [hRc.isClosed.closure_eq] at hφ
  have hm : ∀ z ∈ closedBall (0 : ℂ) 1, φ.symm z ∈ R := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hφ.superset hz
    rwa [φ.symm_apply_apply]
  have hg : Canon.IsDiscMap (G ∘ φ.symm) :=
    ⟨hG.comp φ.symm.continuous.continuousOn hm, hGi.comp φ.symm.injective.injOn hm⟩
  obtain ⟨Ψ, hΨ, hsub, -⟩ := hg.exists_isOpenEmbedding_plane hY isOpen_univ (subset_univ _)
  have hGr : ∀ w ∈ R, G w ∈ range Ψ := fun w hw =>
    hsub ⟨φ w, hφ ▸ mem_image_of_mem φ hw, by simp⟩
  let e := hΨ.isEmbedding.toHomeomorph
  classical
  let g : ℂ → ℂ := fun w => if hw : w ∈ R then e.symm ⟨G w, hGr w hw⟩ else 0
  have hgΨ : ∀ w ∈ R, Ψ (g w) = G w := fun w hw => by
    simp only [g, dif_pos hw]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨G w, hGr w hw⟩)
  obtain ⟨Φ₀, hΦ₀, hΦg⟩ := Canon.exists_isOpenEmbedding_eqOn_convex hR hRc hRi (g := g) (by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (e.symm.continuous.comp ((continuousOn_iff_continuous_domRestrict.1 hG).subtype_mk
      fun w : R => hGr w w.2)).congr fun w => ?_
    show _ = g w
    simp [g, w.2, Set.domRestrict_apply])
    fun a ha c hc h => hGi ha hc (by rw [← hgΨ a ha, ← hgΨ c hc, h])
  exact ⟨Ψ ∘ Φ₀, hΨ.comp hΦ₀, fun w hw => (congrArg Ψ (hΦg hw)).trans (hgΨ w hw)⟩

namespace DiscSystem

variable {X : Type*} [TopologicalSpace X] {P : Set X} {m : ℕ} {D : DiscSystem P m}

/-- Near a rim crossing there is no other at the same height. -/
theorem eventually_rimPoint_eq [T2Space X] {T : Set X} (hR : D.IsRimStraight T) (i : Fin m)
    (θ₀ : ℝ) : ∀ᶠ θ in 𝓝 θ₀, D.slab i (rimPoint θ, 0) ∈ T → θ = θ₀ := by
  set Z : Set (closedBall (0 : ℂ) 1) :=
    (fun z => D.slab i (z, (0 : ℝ))) ⁻¹' D.rimCrossings T \ {rimPoint θ₀}
  have hZ : IsClosed Z :=
    ((hR.finite.preimage fun a _ c _ h =>
      (Prod.mk.inj ((D.isOpenEmbedding_slab i).injective h)).1).sdiff).isClosed
  have h1 : ∀ᶠ θ in 𝓝 θ₀, rimPoint θ ∉ Z :=
    continuous_rimPoint.continuousAt.eventually (hZ.isOpen_compl.mem_nhds fun h => h.2 rfl)
  filter_upwards [h1, Metric.ball_mem_nhds θ₀ Real.pi_pos] with θ hθ hd hT
  rw [mem_ball, Real.dist_eq] at hd
  obtain ⟨hd1, hd2⟩ := abs_lt.1 hd
  have he : rimPoint θ = rimPoint θ₀ := by_contra fun hne => hθ
    ⟨⟨⟨hT, mem_iUnion.2 ⟨i, _, rfl, rfl⟩⟩, (D.slab_mem_boundary_iff i _).2 (Circle.norm_coe _)⟩,
      hne⟩
  refine eq_of_rimPoint_eq (a := min θ θ₀) (b := max θ θ₀) ?_ ⟨min_le_left _ _, le_max_left _ _⟩
    ⟨min_le_right _ _, le_max_right _ _⟩ he
  rcases le_total θ θ₀ with h | h <;> simp [h] <;> linarith [Real.pi_pos]

/-- The widening of the rectangle above height one half. -/
private def widen (η y : ℝ) : ℝ :=
  η * max 0 (min 1 (y - 1 / 2))

/-- The homeomorphism of the plane that widens it. -/
private def widening {η : ℝ} (hη : 0 ≤ η) : ℂ ≃ₜ ℂ where
  toFun w := ⟨w.re * (1 + 2 * widen η w.im) - widen η w.im, w.im⟩
  invFun w := ⟨(w.re + widen η w.im) / (1 + 2 * widen η w.im), w.im⟩
  left_inv w := by
    have : 0 ≤ widen η w.im := mul_nonneg hη (le_max_left _ _)
    refine Complex.ext ?_ rfl
    show (w.re * (1 + 2 * widen η w.im) - widen η w.im + widen η w.im) /
      (1 + 2 * widen η w.im) = w.re
    field_simp
    ring
  right_inv w := by
    have : 0 ≤ widen η w.im := mul_nonneg hη (le_max_left _ _)
    refine Complex.ext ?_ rfl
    show (w.re + widen η w.im) / (1 + 2 * widen η w.im) * (1 + 2 * widen η w.im) -
      widen η w.im = w.re
    field_simp
    ring
  continuous_toFun := by
    show Continuous fun w : ℂ => Complex.equivRealProdCLM.symm
      (w.re * (1 + 2 * widen η w.im) - widen η w.im, w.im)
    unfold widen
    fun_prop
  continuous_invFun := by
    show Continuous fun w : ℂ => Complex.equivRealProdCLM.symm
      ((w.re + widen η w.im) / (1 + 2 * widen η w.im), w.im)
    refine Complex.equivRealProdCLM.symm.continuous.comp
      (((Continuous.div ?_ ?_ fun w => ?_)).prodMk Complex.continuous_im)
    · unfold widen; fun_prop
    · unfold widen; fun_prop
    · have : 0 ≤ widen η w.im := mul_nonneg hη (le_max_left _ _)
      positivity

/-- The coordinate of an end of the bigon in the strip. -/
private theorem exists_bigonAngle_eq {θ₀ θ₁ δ : ℝ} (hθ : θ₀ < θ₁) (hδ : 0 < δ) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) {θ : ℝ} (hθm : θ ∈ Icc θ₀ θ₁) :
    ∃ x ∈ Icc (0 : ℝ) 1, bigonAngle θ₀ θ₁ δ ⟨x, y⟩ = θ := by
  set c : ℝ := δ * (1 - max y 0) with hc
  have hc0 : 0 ≤ c := mul_nonneg hδ.le (by rw [max_eq_left hy.1]; linarith [hy.2])
  have hden : 0 < θ₁ - θ₀ + 2 * c := by linarith
  refine ⟨(θ - θ₀ + c) / (θ₁ - θ₀ + 2 * c), ⟨div_nonneg (by linarith [hθm.1]) hden.le,
    (div_le_one hden).2 (by linarith [hθm.2])⟩, ?_⟩
  show θ₀ - δ * (1 - max y 0) + (θ - θ₀ + c) / (θ₁ - θ₀ + 2 * c) *
    (θ₁ - θ₀ + 2 * (δ * (1 - max y 0))) = θ
  rw [← hc, div_mul_cancel₀ _ hden.ne']
  ring

/-- **A bigon is pushed across the rim.** -/
theorem exists_push_bigon (hX : IsPared P) (hk : ∀ i, D.sides i ≠ 0) {T : Set X}
    (hT : IsClosed T) (hR : D.IsRimStraight T)
    (hwid : ∀ (i : Fin m) (z : closedBall (0 : ℂ) 1) (t : ℝ), ‖(z : ℂ)‖ = 1 → |t| ≤ 1 →
      (D.slab i (z, t) ∈ T ↔ D.slab i (z, 0) ∈ T))
    {i : Fin m} {b : Bool} {θ₀ θ₁ : ℝ} (hθ : θ₀ < θ₁) (hθ' : θ₁ < θ₀ + 2 * Real.pi)
    (hedge : ∀ θ ∈ Icc θ₀ θ₁, 0 ≤ Real.sin (D.sides i * θ))
    (hend₀ : D.slab i (rimPoint θ₀, 0) ∈ T) (hend₁ : D.slab i (rimPoint θ₁, 0) ∈ T) {β : ℝ → X}
    (hβc : ContinuousOn β (Icc 0 1)) (hβi : InjOn β (Icc 0 1))
    (hβ0 : β 0 = D.side i b (rimPoint θ₀)) (hβ1 : β 1 = D.side i b (rimPoint θ₁))
    (hβP : MapsTo β (Icc 0 1) (P \ parabolic P)) (hβcut : MapsTo β (Icc 0 1) D.cut)
    (hβside : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ l c z, β s ≠ D.side l c z)
    {N : Set X} (hN : IsOpen N) (hβN : β '' Icc 0 1 ⊆ N)
    (hnear : T ∩ N ∩ TopManifold.boundary 3 X ⊆ β '' Icc 0 1 ∪ D.slab i ''
      {p | (p.1 = rimPoint θ₀ ∨ p.1 = rimPoint θ₁) ∧ height b * p.2 ∈ Icc (0 : ℝ) 1}) :
    ∃ h : I → X ≃ₜ X, KeepsSet P h ∧ D.IsRimStraight (h 1 '' T) ∧
      D.rimCrossings (h 1 '' T) ⊂ D.rimCrossings T := by
  classical
  have := hX.t2Space
  have := hX.compactSpace
  have : SecondCountableTopology X := hX.isManifold.1
  set Y := TopManifold.boundary 3 X with hYdef
  have hYc : IsClosed Y := TopManifold.isClosed_boundary_of_forall_exists_chart
    fun x => hX.isManifold.exists_halfSpace_chart x
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hYc.isCompact
  -- a longer part of the edge
  have hne : ∀ θ, D.slab i (rimPoint θ, 0) ∈ T → Real.sin (D.sides i * θ) ≠ 0 := fun θ h e =>
    hR.notMem_corner i _ (Circle.norm_coe _) (by rw [im_pow_rimPoint]; exact e) h
  have hp0 := (hedge _ (left_mem_Icc.2 hθ.le)).lt_of_ne' (hne _ hend₀)
  have hp1 := (hedge _ (right_mem_Icc.2 hθ.le)).lt_of_ne' (hne _ hend₁)
  obtain ⟨δ, hδ, hpos, hspan, hfree⟩ : ∃ δ > (0 : ℝ),
      (∀ θ ∈ Icc (θ₀ - δ) (θ₁ + δ), 0 < Real.sin (D.sides i * θ)) ∧
      θ₁ + δ < θ₀ - δ + 2 * Real.pi ∧
      ∀ θ, |θ - θ₀| ≤ δ ∨ |θ - θ₁| ≤ δ → D.slab i (rimPoint θ, 0) ∈ T → θ = θ₀ ∨ θ = θ₁ := by
    have hs : Continuous fun θ => Real.sin (D.sides i * θ) := by fun_prop
    have e0 := (eventually_rimPoint_eq hR i θ₀).and
      (hs.continuousAt.eventually (eventually_gt_nhds hp0))
    have e1 := (eventually_rimPoint_eq hR i θ₁).and
      (hs.continuousAt.eventually (eventually_gt_nhds hp1))
    obtain ⟨r₀, hr₀, H₀⟩ := Metric.eventually_nhds_iff.1 e0
    obtain ⟨r₁, hr₁, H₁⟩ := Metric.eventually_nhds_iff.1 e1
    set δ := min (min r₀ r₁ / 2) ((θ₀ + 2 * Real.pi - θ₁) / 4) with hδdef
    have hδ0 : 0 < δ := lt_min (half_pos (lt_min hr₀ hr₁)) (by linarith)
    have hδr : δ < r₀ ∧ δ < r₁ := by
      have := min_le_left (min r₀ r₁ / 2) ((θ₀ + 2 * Real.pi - θ₁) / 4)
      constructor <;> linarith [min_le_left r₀ r₁, min_le_right r₀ r₁, lt_min hr₀ hr₁]
    refine ⟨δ, hδ0, fun θ hθm => ?_, ?_, fun θ h hm => ?_⟩
    · by_cases h : θ ∈ Icc θ₀ θ₁
      · exact sin_pos_of_mem_Icc (hk i) hedge hp0 hp1 h
      · rcases not_and_or.1 h with h | h
        · refine (H₀ (y := θ) ?_).2
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hθm.1, hδr.1, not_le.1 h]
        · refine (H₁ (y := θ) ?_).2
          rw [Real.dist_eq, abs_lt]
          constructor <;> linarith [hθm.2, hδr.2, not_le.1 h]
    · linarith [min_le_right (min r₀ r₁ / 2) ((θ₀ + 2 * Real.pi - θ₁) / 4)]
    · exact h.imp (fun h => (H₀ (y := θ) (by rw [Real.dist_eq]; linarith [hδr.1])).1 hm)
        fun h => (H₁ (y := θ) (by rw [Real.dist_eq]; linarith [hδr.2])).1 hm
  obtain ⟨G, hGc, hGi, hGP, hGcut, hGs, hβG, hGβ⟩ :=
    exists_bigon_map hX hk hθ hδ hspan hpos hβc hβi hβ0 hβ1 hβP hβcut hβside
  set R₀ : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc (-1) 2
  have hR₀ : IsCompact R₀ := isCompact_Icc.reProdIm isCompact_Icc
  -- the chart
  let GY : ℂ → Y := fun w => if hw : w ∈ R₀ then ⟨G w, hX.subset_boundary (hGP hw).1⟩
    else ⟨β 0, hX.subset_boundary (hβP (left_mem_Icc.2 zero_le_one)).1⟩
  have hGY : ∀ w ∈ R₀, (GY w : X) = G w := fun w hw => by simp only [GY, dif_pos hw]
  obtain ⟨Φ₁, hΦ₁, hΦG⟩ := exists_openEmbedding_extending hasPlaneCharts_boundary hR₀
    (((convex_Icc (0 : ℝ) 1).linear_preimage Complex.reLm).inter
      ((convex_Icc (-1 : ℝ) 2).linear_preimage Complex.imLm))
    ⟨⟨1 / 2, 0⟩, by
      rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
      constructor <;> constructor <;> norm_num⟩
    (IsInducing.subtypeVal.continuousOn_iff.2 (hGc.congr hGY))
    fun a ha c hc h => hGi ha hc (by rw [← hGY a ha, ← hGY c hc, h])
  have hΦv : ∀ w ∈ R₀, (Φ₁ w : X) = G w := fun w hw => by rw [hΦG hw, hGY w hw]
  have hΦc : Continuous fun w => (Φ₁ w : X) := continuous_subtype_val.comp hΦ₁.continuous
  have hmidG : ∀ w ∈ R₀, G w ∈ D.middle → w.im = 0 := fun w hw hm => by
    obtain ⟨l, p, hp, hpe⟩ := mem_iUnion.1 hm
    rcases le_or_gt w.im 1 with h1 | h1
    · rw [hGs w ⟨hw.1, hw.2.1, h1⟩] at hpe
      obtain rfl : l = i := by
        by_contra hne
        exact disjoint_left.1 (D.disjoint_range hne) ⟨p, hpe⟩ ⟨_, rfl⟩
      have := congrArg Prod.snd ((D.isOpenEmbedding_slab l).injective hpe)
      rw [show p.2 = 0 from hp] at this
      refine strictMono_bigonHeight.injective ((mul_left_cancel₀ ?_ (this.symm.trans
        (mul_zero _).symm)).trans bigonHeight_zero.symm)
      cases b <;> simp [height]
    · have hc := hpe ▸ hGcut w hw h1.le
      exact absurd (show p.2 ∈ Ioo (-1 : ℝ) 1 by rw [show p.2 = 0 from hp]; norm_num)
        ((slab_mem_cut_iff l p).1 hc)
  -- the room above
  set top : Set ℂ :=
    {w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (1 / 2 : ℝ) 2 | w.re = 0 ∨ w.re = 1 ∨ w.im = 2}
  have htopR : ∀ w ∈ top, w ∈ R₀ := fun w hw => ⟨hw.1.1, by linarith [hw.1.2.1], hw.1.2.2⟩
  have htop : IsCompact top := (isCompact_Icc.reProdIm isCompact_Icc).inter_right
    ((isClosed_eq Complex.continuous_re continuous_const).union
      ((isClosed_eq Complex.continuous_re continuous_const).union
        (isClosed_eq Complex.continuous_im continuous_const)))
  set V : Set ℂ := {w | (Φ₁ w : X) ∉ D.middle ∧ (Φ₁ w : X) ∉ parabolic P ∧
    ((Φ₁ w : X) ∈ N ∨ (Φ₁ w : X) ∉ T)}
  have hV : IsOpen V := (D.isClosed_middle.isOpen_compl.preimage hΦc).inter
    ((isClosed_closure.isOpen_compl.preimage hΦc).inter
      ((hN.preimage hΦc).union (hT.isOpen_compl.preimage hΦc)))
  have htopV : top ⊆ V := by
    intro w hw
    have hwR := htopR w hw
    show _ ∉ _ ∧ _ ∉ _ ∧ _
    rw [hΦv w hwR]
    refine ⟨fun h => ?_, (hGP hwR).2, ?_⟩
    · linarith [hmidG w hwR h, hw.1.2.1]
    rcases lt_or_ge w.im 1 with h1 | h1
    · refine Or.inr fun h => ?_
      have hwR' : w ∈ Icc (0 : ℝ) 1 ×ℂ Icc (-1) 1 := ⟨hw.1.1, by linarith [hw.1.2.1], h1.le⟩
      rw [hGs w hwR', hwid _ _ _ (Circle.norm_coe _) ?_] at h
      swap
      · rw [bigonHeight, max_eq_left (by linarith [hw.1.2.1]), abs_mul,
          abs_of_nonneg (by linarith [hw.1.2.1] : (0 : ℝ) ≤ w.im)]
        cases b <;> simp [height] <;> linarith
      have hc : 0 < δ * (1 - max w.im 0) ∧ δ * (1 - max w.im 0) ≤ δ := by
        rw [max_eq_left (by linarith [hw.1.2.1])]
        constructor <;> nlinarith [hw.1.2.1]
      rcases hw.2 with e | e | e
      · have hb : bigonAngle θ₀ θ₁ δ w = θ₀ - δ * (1 - max w.im 0) := by
          rw [bigonAngle, e]; ring
        rcases hfree _ (Or.inl (by rw [hb, abs_of_nonpos] <;> linarith)) h with e' | e' <;>
          linarith
      · have hb : bigonAngle θ₀ θ₁ δ w = θ₁ + δ * (1 - max w.im 0) := by
          rw [bigonAngle, e]; ring
        rcases hfree _ (Or.inr (by rw [hb, abs_of_nonneg] <;> linarith)) h with e' | e' <;>
          linarith
      · linarith
    · exact Or.inl (hβN (hGβ w ⟨hw.1.1, h1, hw.1.2.2⟩ hw.2))
  obtain ⟨ρ, hρ, hρV⟩ := htop.exists_thickening_subset_open hV htopV
  set η : ℝ := ρ / 4 with hηdef
  have hη : 0 < η := by positivity
  set Φ : ℂ → Y := Φ₁ ∘ widening hη.le
  have hΦ : IsOpenEmbedding Φ := hΦ₁.comp (widening hη.le).isOpenEmbedding
  set R : Set ℂ := Icc (0 : ℝ) 1 ×ℂ Icc (-1) (2 + η)
  have hm : ∀ y, 0 ≤ widen η y ∧ widen η y ≤ η := fun y =>
    ⟨mul_nonneg hη.le (le_max_left _ _),
      mul_le_of_le_one_right hη.le (max_le zero_le_one (min_le_left _ _))⟩
  have hWre : ∀ w, (widening hη.le w).re = w.re * (1 + 2 * widen η w.im) - widen η w.im ∧
      (widening hη.le w).im = w.im := fun w => ⟨rfl, rfl⟩
  -- the image of the rectangle
  have hWR : ∀ w ∈ R, widening hη.le w ∈ R₀ ∨ widening hη.le w ∈ V ∧ 1 / 2 < w.im := by
    rintro w ⟨⟨h0, h1⟩, h2, h3⟩
    obtain ⟨hre, him⟩ := hWre w
    by_cases hin : widening hη.le w ∈ R₀
    · exact Or.inl hin
    have hy : 1 / 2 < w.im := by
      by_contra! hle
      have hz : widen η w.im = 0 := by
        rw [widen, max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]
      refine hin ⟨?_, ?_⟩
      · show _ ∈ Icc _ _
        rw [hre, hz]; constructor <;> linarith
      · show _ ∈ Icc _ _
        rw [him]; constructor <;> linarith
    refine Or.inr ⟨hρV (Metric.mem_thickening_iff.2 ?_), hy⟩
    obtain ⟨hm0, hm1⟩ := hm w.im
    set W := widening hη.le w
    refine ⟨⟨max 0 (min 1 W.re), min 2 W.im⟩, ⟨⟨⟨le_max_left _ _, max_le zero_le_one
      (min_le_left _ _)⟩, le_min (by norm_num) (by linarith), min_le_left _ _⟩, ?_⟩, ?_⟩
    · by_cases hyy : 2 ≤ W.im
      · exact Or.inr (Or.inr (min_eq_left hyy))
      · by_cases hxx : W.re ≤ 0
        · exact Or.inl (max_eq_left ((min_le_right _ _).trans hxx))
        · refine Or.inr (Or.inl ?_)
          have : 1 ≤ W.re := by
            by_contra! hlt
            exact hin ⟨⟨(not_le.1 hxx).le, hlt.le⟩, by linarith, (not_le.1 hyy).le⟩
          show max 0 (min 1 W.re) = 1
          rw [min_eq_left this, max_eq_right zero_le_one]
    · refine lt_of_le_of_lt (Complex.dist_eq _ _ ▸ Complex.norm_le_abs_re_add_abs_im _) ?_
      have hlo : -η ≤ W.re := by rw [hre]; nlinarith
      have hhi : W.re ≤ 1 + η := by rw [hre]; nlinarith
      have hx : |(W - ⟨max 0 (min 1 W.re), min 2 W.im⟩ : ℂ).re| ≤ η := by
        simp only [Complex.sub_re, abs_le]
        constructor <;> rcases le_total 1 W.re with h | h <;> rcases le_total 0 W.re with h' | h' <;>
          simp [h, h'] <;> linarith
      have hy' : |(W - ⟨max 0 (min 1 W.re), min 2 W.im⟩ : ℂ).im| ≤ η := by
        simp only [Complex.sub_im, abs_le]
        constructor <;> rcases le_total 2 W.im with h | h <;> simp [h] <;> linarith
      rw [hηdef] at hx hy'
      linarith
  have hRP : ∀ w ∈ R, (Φ w : X) ∈ P \ parabolic P := fun w hw => by
    rcases hWR w hw with h | ⟨h, -⟩
    · show (Φ₁ _ : X) ∈ _
      rw [hΦv _ h]; exact hGP h
    · exact ⟨by_contra fun hP => h.2.1 (subset_closure ⟨(Φ w).2, hP⟩), h.2.1⟩
  -- the push
  obtain ⟨bY, hbc, hb0, hbfix, hbimg⟩ := exists_push_rect hΦ (d := 2 + η) (by linarith)
    (M := Subtype.val ⁻¹' D.middle) (K := Subtype.val ⁻¹' T) (hT.preimage continuous_subtype_val)
    (fun w hw hm' => by
      rcases hWR w hw with h | ⟨h, -⟩
      · refine (hWre w).2.symm.trans (hmidG _ h ?_)
        rw [← hΦv _ h]
        exact hm'
      · exact absurd hm' h.1)
    (fun w hw hy hT' => by
      obtain ⟨hre, him⟩ := hWre w
      obtain ⟨hm0, hm1⟩ := hm w.im
      have hin : widening hη.le w ∈ R₀ := by
        rcases hWR w hw with h | ⟨h, -⟩
        · exact h
        rcases h.2.2 with hNw | hNw
        swap
        · exact absurd hT' hNw
        rcases hnear ⟨⟨hT', hNw⟩, (Φ w).2⟩ with hβ' | ⟨p, ⟨hp1, hp2⟩, hpe⟩
        · obtain ⟨u, hu, hue⟩ := hβG hβ'
          have huR : u ∈ R₀ := ⟨hu.1, by linarith [hu.2.1], hu.2.2⟩
          exact hΦ₁.injective (Subtype.ext ((hΦv u huR).trans hue)) ▸ huR
        · obtain ⟨θ, hθm, hθe⟩ : ∃ θ ∈ Icc θ₀ θ₁, p.1 = rimPoint θ :=
            hp1.elim (fun e => ⟨θ₀, left_mem_Icc.2 hθ.le, e⟩)
              fun e => ⟨θ₁, right_mem_Icc.2 hθ.le, e⟩
          obtain ⟨x, hx, hxe⟩ := exists_bigonAngle_eq hθ hδ hp2 hθm
          have huR : (⟨x, height b * p.2⟩ : ℂ) ∈ R₀ :=
            ⟨hx, by linarith [hp2.1], by linarith [hp2.2]⟩
          have hval : (Φ₁ ⟨x, height b * p.2⟩ : X) = Φ₁ (widening hη.le w) := by
            refine (hΦv _ huR).trans ?_
            refine (hGs _ ⟨hx, by linarith [hp2.1], hp2.2⟩).trans (Eq.trans ?_ hpe)
            rw [hxe, ← hθe, bigonHeight, max_eq_left (by linarith [hp2.1]), ← mul_assoc,
              show height b * height b = 1 by cases b <;> simp [height], one_mul]
          exact hΦ₁.injective (Subtype.ext hval) ▸ huR
      refine ⟨?_, by linarith [him ▸ hin.2.2]⟩
      by_cases hy2 : 1 / 2 < w.im
      · have hpos' : 0 < widen η w.im :=
          mul_pos hη (lt_max_of_lt_right (lt_min zero_lt_one (by linarith)))
        have h01 : (widening hη.le w).re ∈ Icc (0 : ℝ) 1 := hin.1
        rw [mem_Icc, hre] at h01
        constructor <;> nlinarith [h01.1, h01.2]
      · have hz : widen η w.im = 0 := by
          rw [widen, max_eq_left ((min_le_right _ _).trans (by linarith)), mul_zero]
        have heq : widening hη.le w = w := Complex.ext (by rw [hre, hz]; ring) him
        have hT'' : G w ∈ T := by
          have := hΦv w (heq ▸ hin)
          rw [← this, ← heq]; exact hT'
        rw [hGs w ⟨hw.1, hw.2.1, by linarith⟩, hwid _ _ _ (Circle.norm_coe _) ?_] at hT''
        swap
        · rw [bigonHeight, max_eq_left (by linarith), abs_mul, abs_of_nonneg hy]
          cases b <;> simp [height] <;> linarith
        have hc : 0 < δ * (1 - max w.im 0) ∧ δ * (1 - max w.im 0) ≤ δ := by
          rw [max_eq_left hy]
          constructor <;> nlinarith
        refine ⟨hw.1.1.lt_of_ne fun e => ?_, hw.1.2.lt_of_ne fun e => ?_⟩
        · have hb : bigonAngle θ₀ θ₁ δ w = θ₀ - δ * (1 - max w.im 0) := by
            rw [bigonAngle, ← e]; ring
          rcases hfree _ (Or.inl (by rw [hb, abs_of_nonpos] <;> linarith)) hT'' with e' | e' <;>
            linarith
        · have hb : bigonAngle θ₀ θ₁ δ w = θ₁ + δ * (1 - max w.im 0) := by
            rw [bigonAngle, e]; ring
          rcases hfree _ (Or.inr (by rw [hb, abs_of_nonneg] <;> linarith)) hT'' with e' | e' <;>
            linarith)
  have hmove : ∀ t (y : Y), (y : X) ∉ P \ parabolic P → bY t y = y := fun t y hy =>
    hbfix t y fun ⟨w, hw, hwy⟩ => hy (hwy ▸ hRP w hw)
  have hbP : ∀ t, bY t '' (Subtype.val ⁻¹' P) = Subtype.val ⁻¹' P := fun t => by
    have key : ∀ y, (bY t y : X) ∈ P ↔ (y : X) ∈ P := fun y => by
      by_cases h : (y : X) ∈ P \ parabolic P
      · refine iff_of_true (by_contra fun hne => ?_) h.1
        have := (bY t).injective (hmove t (bY t y) fun h' => hne h'.1)
        exact hne (this.symm ▸ h.1)
      · rw [hmove t y h]
    ext y
    exact ⟨fun ⟨x, hx, e⟩ => e ▸ (key x).2 hx, fun hy =>
      ⟨(bY t).symm y, (key _).1 (by rwa [(bY t).apply_symm_apply]), (bY t).apply_symm_apply y⟩⟩
  obtain ⟨h, hh, hhY⟩ := exists_keepsSet_of_boundary_isotopy hX.isManifold hX.subset_boundary bY
    hbc hb0 hbP
  set Z : Set X := (fun w => (Φ w : X)) '' R
  have hZ : IsClosed Z := ((isCompact_Icc.reProdIm isCompact_Icc).image
    (continuous_subtype_val.comp hΦ.continuous)).isClosed
  have hfix : ∀ x ∈ Y, x ∉ Z → h 1 x = x := fun x hx hxZ => by
    rw [hhY 1 ⟨x, hx⟩, hbfix 1 ⟨x, hx⟩ fun ⟨w, hw, e⟩ => hxZ ⟨w, hw, congrArg Subtype.val e⟩]
  have himgY : ∀ y : Y, (y : X) ∈ h 1 '' T ↔ y ∈ bY 1 '' (Subtype.val ⁻¹' T) := fun y => by
    constructor
    · rintro ⟨x, hx, e⟩
      have hxY : x ∈ Y := by
        have : h 1 x ∈ h 1 '' Y := by rw [TopManifold.image_boundary, e]; exact y.2
        exact (h 1).injective.mem_set_image.1 this
      exact ⟨⟨x, hxY⟩, hx, Subtype.ext ((hhY 1 ⟨x, hxY⟩).symm.trans e)⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hhY 1 x⟩
  have hcross : D.rimCrossings (h 1 '' T) = D.rimCrossings T \ Z := by
    ext x
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · obtain ⟨⟨hT1, hT2⟩, hT3⟩ := hbimg.subset
        (show (⟨x, hx.2⟩ : Y) ∈ _ ∩ Subtype.val ⁻¹' D.middle from
          ⟨(himgY ⟨x, hx.2⟩).1 hx.1.1, hx.1.2⟩)
      exact ⟨⟨⟨hT1, hT2⟩, hx.2⟩, fun ⟨w, hw, e⟩ => hT3 ⟨w, hw, Subtype.ext e⟩⟩
    · obtain ⟨⟨⟨hxT, hxM⟩, hxY⟩, hxZ⟩ := hx
      exact ⟨⟨⟨x, hxT, hfix x hxY hxZ⟩, hxM⟩, hxY⟩
  refine ⟨h, hh, ?_, ?_⟩
  · refine isRimStraight_of_eqOn hR ((h 1).isClosed_image.2 hT) (fun l z hz h0 hmem => ?_)
      hZ.isOpen_compl (hcross.subset.trans fun x hx => hx.2) fun x hx => ?_
    · obtain ⟨θ, rfl⟩ := exists_eq_rimPoint hz
      have hxY : D.slab l (rimPoint θ, 0) ∈ Y := (D.slab_mem_boundary_iff l _).2 hz
      have hxZ : D.slab l (rimPoint θ, 0) ∉ Z := by
        rintro ⟨w, hw, e⟩
        have hpos' := (slab_rimPoint_mem_iff (hk l) θ 0).1
          (show D.slab l (rimPoint θ, 0) ∈ P \ parabolic P from e ▸ hRP w hw)
        rw [im_pow_rimPoint] at h0
        exact hpos'.ne' h0
      rw [← hfix _ hxY hxZ] at hmem
      exact hR.notMem_corner l _ hz h0 ((h 1).injective.mem_set_image.1 hmem)
    · rw [← (h 1).injective.mem_set_image (s := T), hfix x hx.2 hx.1]
  · rw [hcross]
    refine ⟨sdiff_subset, fun hs => ?_⟩
    obtain ⟨x, hx, hxe⟩ := exists_bigonAngle_eq hθ hδ (left_mem_Icc.2 (zero_le_one' ℝ))
      (left_mem_Icc.2 hθ.le)
    have hmem : D.slab i (rimPoint θ₀, 0) ∈ D.rimCrossings T :=
      ⟨⟨hend₀, mem_iUnion.2 ⟨i, _, rfl, rfl⟩⟩, (D.slab_mem_boundary_iff i _).2 (Circle.norm_coe _)⟩
    refine (hs hmem).2 ⟨⟨x, 0⟩, ⟨hx, by norm_num, by linarith⟩, ?_⟩
    have hWx : widening hη.le ⟨x, 0⟩ = ⟨x, 0⟩ := by
      have hz : widen η 0 = 0 := by
        rw [widen, max_eq_left ((min_le_right _ _).trans (by norm_num)), mul_zero]
      exact Complex.ext (by rw [(hWre _).1]; simp [hz]) rfl
    show (Φ₁ (widening hη.le ⟨x, 0⟩) : X) = _
    rw [hWx, hΦv _ ⟨hx, by norm_num, by norm_num⟩,
      hGs _ ⟨hx, by norm_num, by norm_num⟩, hxe]
    simp [bigonHeight_zero]

end DiscSystem

end SkeinStructure.Guts

end
