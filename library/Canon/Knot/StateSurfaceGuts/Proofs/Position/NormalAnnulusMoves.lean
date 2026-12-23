/-
Motions of a parabolic annulus along its angle.
-/
import Canon.Knot.StateSurfaceGuts.Proofs.Position.NormalBigon

/-!
# Motions of a parabolic annulus

An annulus of the parabolic part, with its circles in `P`, may be moved by any family of
homeomorphisms of the angle at each height with support in one interval shorter than a turn: the
rectangle over the interval extends to a chart of the boundary, in which the motion dies away
above and below the annulus, along `P`.

## Main definitions

* `SkeinStructure.Guts.IsParabolicAnnulus`: annuli of the parabolic part.

## Main results

* `SkeinStructure.Guts.IsParabolicAnnulus.exists_keepsSet_move`: the motion.
-/

open Set Topology Metric
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

variable {X : Type*} [TopologicalSpace X] {P : Set X}

/-- An annulus which is an open piece of the parabolic part and has just its two circles in
`P`. -/
structure IsParabolicAnnulus (P : Set X) (α : C(Circle × I, X)) : Prop where
  isEmbedding : IsEmbedding α
  mem_iff : ∀ p, α p ∈ P ↔ p.2 = 0 ∨ p.2 = 1
  exists_isOpen : ∃ O, IsOpen O ∧ O ∩ parabolic P = range α

/-- A change of coordinates that keeps the circles keeps parabolic annuli. -/
theorem IsParabolicAnnulus.comp {α : C(Circle × I, X)} (hα : IsParabolicAnnulus P α)
    (e : Circle × I ≃ₜ Circle × I) (h0 : ∀ p, (e p).2 = 0 ↔ p.2 = 0)
    (h1 : ∀ p, (e p).2 = 1 ↔ p.2 = 1) :
    IsParabolicAnnulus P (α.comp (e : C(Circle × I, Circle × I))) where
  isEmbedding := hα.isEmbedding.comp e.isEmbedding
  mem_iff p := (hα.mem_iff _).trans (or_congr (h0 p) (h1 p))
  exists_isOpen := by
    obtain ⟨O, hO, hOe⟩ := hα.exists_isOpen
    refine ⟨O, hO, hOe.trans ?_⟩
    show range α = range (α ∘ e)
    rw [e.surjective.range_comp]

/-- Each annulus of a pared manifold is a parabolic annulus. -/
theorem isParabolicAnnulus_of_disjoint [T2Space X] {k : ℕ} {A : Fin k → C(Circle × I, X)}
    (hA : ∀ i, IsEmbedding (A i))
    (hdisj : Pairwise fun i j => Disjoint (range (A i)) (range (A j)))
    (hcov : parabolic P = ⋃ i, range (A i)) (hP : ∀ i p, A i p ∈ P ↔ p.2 = 0 ∨ p.2 = 1)
    (i : Fin k) : IsParabolicAnnulus P (A i) where
  isEmbedding := hA i
  mem_iff := hP i
  exists_isOpen := by
    refine ⟨(⋃ j ∈ {j | j ≠ i}, range (A j))ᶜ, ((toFinite {j | j ≠ i}).isClosed_biUnion
      fun j _ => (isCompact_range (A j).continuous).isClosed).isOpen_compl, ?_⟩
    rw [hcov]
    ext x
    simp only [mem_inter_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq, not_exists]
    refine ⟨fun ⟨hn, j, hj⟩ => ?_, fun hx => ⟨fun j hji hj => ?_, i, hx⟩⟩
    · by_cases hji : j = i
      · exact hji ▸ hj
      · exact absurd hj (hn j hji)
    · exact disjoint_left.1 (hdisj hji) hj hx

/-- The damping of a motion outside the heights of the annulus. -/
private def damp (η : ℝ) (t : I) (y : ℝ) : I :=
  projIcc 0 1 zero_le_one ((t : ℝ) * max 0 (1 - max 0 (max (-y) (y - 1)) / η))

variable [T2Space X]

/-- **Motions of a parabolic annulus.** A family of motions of the angle at each height, all with
support in one interval shorter than a turn, is the restriction of an isotopy that keeps `P` and
fixes the rest of the parabolic part. -/
theorem IsParabolicAnnulus.exists_keepsSet_move (hX : IsPared P) {α : C(Circle × I, X)}
    (hα : IsParabolicAnnulus P α) {a b : ℝ} (hab : a ≤ b) (hx : b < a + 2 * Real.pi)
    (F : I → I → ℝ ≃ₜ ℝ) (hF : Continuous fun p : I × I × ℝ => F p.1 p.2.1 p.2.2)
    (hF0 : ∀ s, F 0 s = Homeomorph.refl ℝ)
    (hsupp : ∀ t s, ∀ x ∉ Icc a b, F t s x = x) :
    ∃ H : I → X ≃ₜ X, KeepsSet P H ∧
      (∀ t, ∀ x ∈ Icc a b, ∀ s, H t (α (Circle.exp x, s)) = α (Circle.exp (F t s x), s)) ∧
      (∀ t, ∀ z ∉ Circle.exp '' Icc a b, ∀ s, H t (α (z, s)) = α (z, s)) ∧
      ∀ t, ∀ y ∈ parabolic P, y ∉ range α → H t y = y := by
  classical
  have := hX.compactSpace
  have : SecondCountableTopology X := hX.isManifold.1
  set Y := TopManifold.boundary 3 X 
  have hYc : IsClosed Y := TopManifold.isClosed_boundary_of_forall_exists_chart
    fun x => hX.isManifold.exists_halfSpace_chart x
  have : CompactSpace Y := isCompact_iff_compactSpace.1 hYc.isCompact
  have hparY : parabolic P ⊆ Y := closure_minimal sdiff_subset hYc
  obtain ⟨O, hO, hOe⟩ := hα.exists_isOpen
  have hαpar : ∀ p, α p ∈ parabolic P := fun p => (hOe.symm.subset (mem_range_self p)).2
  -- a wider interval, still shorter than a turn
  obtain ⟨ε, hε, hwide⟩ : ∃ ε : ℝ, 0 < ε ∧ b + 2 * ε < a - 2 * ε + 2 * Real.pi :=
    ⟨(a + 2 * Real.pi - b) / 8, by linarith, by linarith⟩
  set R : Set ℂ := Icc (a - 2 * ε) (b + 2 * ε) ×ℂ Icc 0 1
  have hR : IsCompact R := isCompact_Icc.reProdIm isCompact_Icc
  have hinj : ∀ x ∈ Icc (a - 2 * ε) (b + 2 * ε), ∀ y ∈ Icc (a - 2 * ε) (b + 2 * ε),
      Circle.exp x = Circle.exp y → x = y := fun x hx y hy h => by
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 h
    rcases lt_trichotomy n 0 with hn0 | rfl | hn0
    · have : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      nlinarith [hx.1, hy.2, Real.pi_pos]
    · simpa using hn
    · have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : (1 : ℤ) ≤ n)
      nlinarith [hx.2, hy.1, Real.pi_pos]
  obtain ⟨Φ, hΦ, hΦG⟩ := exists_openEmbedding_extending (hasPlaneCharts_boundary (X := X)) hR
    (((convex_Icc (a - 2 * ε) (b + 2 * ε)).linear_preimage Complex.reLm).inter
      ((convex_Icc (0 : ℝ) 1).linear_preimage Complex.imLm))
    ⟨⟨a, 1 / 2⟩, by
      rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
      exact ⟨⟨by linarith, by linarith⟩, by norm_num, by norm_num⟩⟩
    (((α.continuous.comp ((Circle.exp.continuous.comp Complex.continuous_re).prodMk
      ((continuous_projIcc (h := zero_le_one)).comp Complex.continuous_im))).subtype_mk fun w =>
        hparY (hαpar _)).continuousOn)
    fun u hu v hv h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj (hα.isEmbedding.injective (congrArg Subtype.val h))
      refine Complex.ext (hinj _ hu.1 _ hv.1 h1) ?_
      have := congrArg Subtype.val h2
      simp only [Function.comp_apply] at this
      rwa [projIcc_of_mem _ hu.2, projIcc_of_mem _ hv.2] at this
  have hΦR : ∀ w ∈ R, (Φ w : X) = α (Circle.exp w.re, projIcc 0 1 zero_le_one w.im) := fun w hw =>
    congrArg Subtype.val (hΦG hw)
  have hΦc : Continuous fun w => (Φ w : X) := continuous_subtype_val.comp hΦ.continuous
  -- near the rectangle the chart meets the parabolic part in the rectangle alone
  set U : Set Circle := Circle.exp '' Ioo (a - 2 * ε) (b + 2 * ε)
  have hU : IsOpen U := Circle.isCoveringMap_exp.isOpenMap _ isOpen_Ioo
  set Ω : Set X := O ∩ (α '' (Uᶜ ×ˢ univ))ᶜ
  have hΩ : IsOpen Ω := hO.inter
    ((hU.isClosed_compl.prod isClosed_univ).isCompact.image α.continuous).isClosed.isOpen_compl
  set K : Set ℂ := Icc (a - ε) (b + ε) ×ℂ Icc 0 1
  have hKΩ : K ⊆ {w | (Φ w : X) ∈ Ω} := fun w hw => by
    have hwR : w ∈ R := ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, hw.2⟩
    show (Φ w : X) ∈ Ω
    rw [hΦR w hwR]
    refine ⟨(hOe.symm.subset (mem_range_self _)).1, fun ⟨p, hp, he⟩ => hp.1 ?_⟩
    rw [hα.isEmbedding.injective he]
    exact ⟨w.re, ⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, rfl⟩
  obtain ⟨ρ, hρ, hρΩ⟩ := (isCompact_Icc.reProdIm isCompact_Icc).exists_thickening_subset_open
    (hΩ.preimage hΦc) hKΩ
  set η : ℝ := ρ / 2
  have hη : 0 < η := half_pos hρ
  set B : Set ℂ := Icc a b ×ℂ Icc (-η) (1 + η)
  have hBpar : ∀ w ∈ B, (Φ w : X) ∈ parabolic P → w.im ∈ Icc (0 : ℝ) 1 := by
    intro w hw hpar
    have hΩw : (Φ w : X) ∈ Ω := by
      refine hρΩ (Metric.mem_thickening_iff.2 ⟨⟨w.re, max 0 (min 1 w.im)⟩,
        ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, le_max_left _ _,
          max_le zero_le_one (min_le_left _ _)⟩, ?_⟩)
      rw [Complex.dist_of_re_eq (by rfl), Real.dist_eq]
      refine (abs_le.2 (⟨?_, ?_⟩ : -η ≤ _ ∧ _ ≤ η)).trans_lt (half_lt_self hρ)
      all_goals
        show _ ≤ _
        rcases le_total w.im 0 with h | h
        · rw [max_eq_left ((min_le_right _ _).trans h)]
          linarith [hw.2.1, hw.2.2]
        · rcases le_total w.im 1 with h' | h'
          · rw [min_eq_right h', max_eq_right h]
            linarith [hw.2.1, hw.2.2]
          · rw [min_eq_left h', max_eq_right zero_le_one]
            linarith [hw.2.1, hw.2.2]
    obtain ⟨p, hp⟩ := hOe.subset ⟨hΩw.1, hpar⟩
    obtain ⟨y, hy, hye⟩ : p.1 ∈ U := by
      by_contra hn
      exact hΩw.2 ⟨p, ⟨hn, mem_univ _⟩, hp⟩
    have hv : (⟨y, p.2⟩ : ℂ) ∈ R := ⟨Ioo_subset_Icc_self hy, p.2.2⟩
    have he : Φ w = Φ ⟨y, p.2⟩ := Subtype.ext (by
      rw [hΦR _ hv, ← hp, hye, projIcc_val])
    rw [hΦ.injective he]
    exact p.2.2
  -- the motion of the plane, damped beside the annulus
  have hdampc : Continuous fun q : I × ℝ => damp η q.1 q.2 :=
    continuous_projIcc.comp ((continuous_subtype_val.comp continuous_fst).mul
      (by fun_prop))
  have hdamp0 : ∀ y, damp η 0 y = 0 := fun y => by simp [damp]
  have hdampout : ∀ t y, y ≤ -η ∨ 1 + η ≤ y → damp η t y = 0 := fun t y hy => by
    have : 1 ≤ max 0 (max (-y) (y - 1)) / η := by
      rw [one_le_div hη]
      rcases hy with h | h
      · exact le_max_of_le_right (le_max_of_le_left (by linarith))
      · exact le_max_of_le_right (le_max_of_le_right (by linarith))
    simp [damp, max_eq_left (show 1 - max 0 (max (-y) (y - 1)) / η ≤ 0 by linarith)]
  have hdampin : ∀ t y, y ∈ Icc (0 : ℝ) 1 → damp η t y = t := fun t y hy => by
    rw [damp, max_eq_left (max_le (by linarith [hy.1]) (by linarith [hy.2]) :
      max (-y) (y - 1) ≤ 0)]
    simp [projIcc_val]
  let f : I → ℂ → ℂ := fun t w =>
    ⟨F (damp η t w.im) (projIcc 0 1 zero_le_one w.im) w.re, w.im⟩
  have hfc : Continuous fun q : I × ℂ => f q.1 q.2 := by
    have h1 : Continuous fun q : I × ℂ =>
        F (damp η q.1 q.2.im) (projIcc 0 1 zero_le_one q.2.im) q.2.re :=
      hF.comp ((hdampc.comp (continuous_fst.prodMk
        (Complex.continuous_im.comp continuous_snd))).prodMk
        (((continuous_projIcc (h := zero_le_one)).comp
          (Complex.continuous_im.comp continuous_snd)).prodMk
          (Complex.continuous_re.comp continuous_snd)))
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (h1.prodMk (Complex.continuous_im.comp continuous_snd))
  have hfb : ∀ t, Function.Bijective (f t) := fun t => by
    refine ⟨fun u v h => ?_, fun v => ⟨⟨(F (damp η t v.im)
      (projIcc 0 1 zero_le_one v.im)).symm v.re, v.im⟩, Complex.ext (by simp [f]) rfl⟩⟩
    have h2 : u.im = v.im := (congrArg Complex.im h :)
    have h1 : F (damp η t u.im) (projIcc 0 1 zero_le_one u.im) u.re =
        F (damp η t v.im) (projIcc 0 1 zero_le_one v.im) v.re := (congrArg Complex.re h :)
    rw [← h2] at h1
    exact Complex.ext ((F _ _).injective h1) h2
  choose E hE using fun t => Jordan.exists_homeomorph_of_bijective
    (hfc.comp (continuous_const.prodMk continuous_id)) (hfb t)
  have hEf : ∀ t w, E t w = f t w := fun t w => hE t w
  have hEfix : ∀ t, ∀ w ∉ B, E t w = w := fun t w hw => by
    rw [hEf]
    refine Complex.ext ?_ rfl
    show F _ _ w.re = w.re
    by_cases hre : w.re ∈ Icc a b
    · rw [hdampout t w.im ?_, hF0]
      · rfl
      by_contra! h
      exact hw ⟨hre, h.1.le, h.2.le⟩
    · exact hsupp _ _ _ hre
  obtain ⟨bY, hbc, hb0, hbΦ, hbfix⟩ := exists_family_openEmbedding hΦ E
    (hfc.congr fun q => (hEf q.1 q.2).symm)
    (Homeomorph.ext fun w => by
      rw [hEf]
      exact Complex.ext (by simp [f, hdamp0, hF0]) rfl)
    (isCompact_Icc.reProdIm isCompact_Icc) hEfix
  -- `P` is the part of the box at heights outside the open interval
  have hBP : ∀ w ∈ B, (Φ w : X) ∈ P ↔ w.im ∉ Ioo (0 : ℝ) 1 := fun w hw => by
    by_cases hI : w.im ∈ Icc (0 : ℝ) 1
    · rw [hΦR w ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, hI⟩, hα.mem_iff,
        projIcc_of_mem _ hI]
      simp only [← Subtype.coe_inj, Icc.coe_zero, Icc.coe_one, mem_Ioo, not_and, not_lt]
      exact ⟨fun h _ => by rcases h with h | h <;> linarith,
        fun h => hI.1.eq_or_lt.imp Eq.symm fun h' => le_antisymm hI.2 (h h')⟩
    · refine iff_of_true ?_ fun h => hI (Ioo_subset_Icc_self h)
      by_contra hP
      exact hI (hBpar w hw (subset_closure ⟨(Φ w).2, hP⟩))
  have hEB : ∀ t, ∀ w ∈ B, E t w ∈ B := fun t w hw => by
    by_contra h
    exact h (((E t).injective (hEfix t _ h)).symm ▸ hw)
  have hbP : ∀ t, bY t '' (Subtype.val ⁻¹' P) = Subtype.val ⁻¹' P := fun t => by
    have key : ∀ y : Y, (bY t y : X) ∈ P ↔ (y : X) ∈ P := fun y => by
      by_cases hy : y ∈ Φ '' B
      · obtain ⟨w, hw, rfl⟩ := hy
        rw [hbΦ, hBP _ (hEB t w hw), hBP w hw, hEf]
      · rw [hbfix t y hy]
    refine subset_antisymm (image_subset_iff.2 fun y hy => (key y).2 hy) fun y hy => ?_
    exact ⟨(bY t).symm y, (key _).1 (by simpa using hy), (bY t).apply_symm_apply y⟩
  obtain ⟨H, hH, hHY⟩ := exists_keepsSet_of_boundary_isotopy hX.isManifold hX.subset_boundary bY
    hbc hb0 hbP
  refine ⟨H, hH, fun t x hx' s => ?_, fun t z hz s => ?_, fun t y hy hyα => ?_⟩
  · have hw : (⟨x, s⟩ : ℂ) ∈ R := ⟨⟨by linarith [hx'.1], by linarith [hx'.2]⟩, s.2⟩
    have hFx : F t s x ∈ Icc a b := by
      by_contra h
      exact h (((F t s).injective (hsupp t s _ h)).symm ▸ hx')
    have hFw : (⟨F t s x, s⟩ : ℂ) ∈ R := ⟨⟨by linarith [hFx.1], by linarith [hFx.2]⟩, s.2⟩
    rw [show α (Circle.exp x, s) = (Φ ⟨x, s⟩ : X) by rw [hΦR _ hw, projIcc_val], hHY, hbΦ, hEf]
    simp only [f, hdampin t _ s.2, projIcc_val]
    rw [hΦR _ hFw, projIcc_val]
  · rw [hHY t ⟨_, hparY (hαpar (z, s))⟩, hbfix t]
    rintro ⟨w, hw, hwe⟩
    have hwe' : (Φ w : X) = α (z, s) := congrArg Subtype.val hwe
    have hwI : w.im ∈ Icc (0 : ℝ) 1 := hBpar w hw (hwe' ▸ hαpar _)
    rw [hΦR w ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, hwI⟩] at hwe'
    exact hz ⟨w.re, hw.1, (Prod.mk.inj (hα.isEmbedding.injective hwe')).1⟩
  · rw [hHY t ⟨y, hparY hy⟩, hbfix t]
    rintro ⟨w, hw, hwe⟩
    have hwe' : (Φ w : X) = y := congrArg Subtype.val hwe
    have hwI : w.im ∈ Icc (0 : ℝ) 1 := hBpar w hw (hwe' ▸ hy)
    rw [hΦR w ⟨⟨by linarith [hw.1.1], by linarith [hw.1.2]⟩, hwI⟩] at hwe'
    exact hyα ⟨_, hwe'⟩

end SkeinStructure.Guts

end
