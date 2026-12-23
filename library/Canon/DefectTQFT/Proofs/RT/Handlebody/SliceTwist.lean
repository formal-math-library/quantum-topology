/-
A turn in round slices restricts to a Dehn twist of the surface.
-/
import Canon.DefectTQFT.Proofs.RT.Handlebody.SliceTurn
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.Manifold.CircleInclusion
import Canon.Lemmas.Manifold.IccCurve
import Canon.Lemmas.Surface.AnnulusExtension
import Canon.Surface.DehnTwist

/-!
# Turns in round slices as Dehn twists

The boundary circles of the slices between two places form an annulus of the surface.  If the
angle of a turn on them rises by one whole turn as the profile of the twist of the annulus, the
turn restricted to the surface is the Dehn twist about the middle circle.

## Main definitions

* `DefectTQFT.HandlebodyModel.SliceTurn.annulus`: the annulus.

## Main results

* `DefectTQFT.HandlebodyModel.SliceTurn.exists_isDehnTwist`: the restriction is a Dehn twist.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open DGGPR.StateSpace.Handlebody (toSpace solid openSolid)
open Canon.HandlebodyProfile (rounded)

noncomputable section

namespace DefectTQFT.HandlebodyModel.SliceTurn

variable {g : ℕ} (S : SliceTurn g)

/-- The squared radius of the boundary circles. -/
def rimSq : ℝ :=
  (S.edge - Canon.StandardCollar.level (g + 1) / 2) / S.coeff

/-- The round coordinates of a point of the annulus over the places from `a` to `b`. -/
def rim (a b : ℝ) (p : Circle × Icc (0 : ℝ) 1) : ℝ × ℂ :=
  (a + (b - a) * (p.2 : ℝ), √S.rimSq • (p.1 : ℂ))

/-- The annulus of the boundary circles over the places from `a` to `b`. -/
def annulus (a b : ℝ) (p : Circle × Icc (0 : ℝ) 1) :
    (DGGPR.StateSpace.Handlebody.surface g).carrier :=
  (collarCoord g (S.place (S.unround (S.rim a b p)))).1

theorem rimSq_pos : 0 < S.rimSq := by
  have := S.middle_lt_low
  exact div_pos (by linarith [S.low_lt_top, S.top_lt_edge]) S.coeff_pos

theorem normSq_rim (a b : ℝ) (p : Circle × Icc (0 : ℝ) 1) :
    Complex.normSq (S.rim a b p).2 = S.rimSq := by
  simp [rim, Complex.real_smul, Complex.normSq_ofReal, Real.mul_self_sqrt S.rimSq_pos.le]

theorem contMDiff_rim (a b : ℝ) :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℂ) ∞ (S.rim a b) := by
  have := finrank_real_complex_fact'
  have h : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℂ) ∞
      fun p : Circle × Icc (0 : ℝ) 1 => ((p.2 : ℝ), (p.1 : ℂ)) := by
    exact (contMDiff_subtypeVal_Icc.comp contMDiff_snd).prodMk_space
      (contMDiff_coe_sphere.comp contMDiff_fst)
  exact (show ContDiff ℝ ∞ fun q : ℝ × ℂ => (a + (b - a) * q.1, √S.rimSq • q.2) by
    fun_prop).contMDiff.comp h

theorem injective_mfderiv_rim {a b : ℝ} (hab : a < b) (p : Circle × Icc (0 : ℝ) 1) :
    Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ × ℂ) (S.rim a b) p) := by
  have := finrank_real_complex_fact'
  have hR := Real.sqrt_pos.2 S.rimSq_pos
  have h1 : MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℂ) (fun z : Circle => (z : ℂ)) p.1 :=
    (contMDiff_coe_sphere (m := ∞) (n := 1) (E := ℂ)).mdifferentiable (by simp) _
  have h2 : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) p.2 :=
    (contMDiff_subtypeVal_Icc (n := ∞)).mdifferentiable (by simp) _
  have hd := ((h2.hasMFDerivAt.comp p (hasMFDerivAt_snd p)).prodMk
    (h1.hasMFDerivAt.comp p (hasMFDerivAt_fst p)))
  have hA : HasFDerivAt (fun q : ℝ × ℂ => (a + (b - a) * q.1, √S.rimSq • q.2))
      (((b - a) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (√S.rimSq • ContinuousLinearMap.snd ℝ ℝ ℂ))
      ((p.2 : ℝ), (p.1 : ℂ)) :=
    (((hasFDerivAt_fst (p := ((p.2 : ℝ), (p.1 : ℂ)))).const_mul (b - a)).const_add a).prodMk
      (hasFDerivAt_snd.const_smul √S.rimSq)
  have hc := hA.hasMFDerivAt.comp p hd
  intro v w hvw
  rw [show S.rim a b = (fun q : ℝ × ℂ => (a + (b - a) * q.1, √S.rimSq • q.2)) ∘
    fun p : Circle × Icc (0 : ℝ) 1 => ((p.2 : ℝ), (p.1 : ℂ)) from rfl] at hvw
  have e := (congrArg (fun L => L v) hc.mfderiv).symm.trans
    (hvw.trans (congrArg (fun L => L w) hc.mfderiv))
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  refine Prod.ext (HigherBord.injective_mfderiv_circle_coe p.1 ?_)
    (Manifold.injective_mfderiv_subtypeVal_Icc p.2 ?_)
  · exact smul_right_injective ℂ hR.ne' e2
  · exact mul_right_injective₀ (M₀ := ℝ) (sub_pos.2 hab).ne' e1

variable {a b : ℝ}
  (hann : ∀ t ∈ Icc a b, ∀ w, Complex.normSq w = S.rimSq → (t, w) ∈ S.discs)

include hann

theorem rim_mem_discs (hab : a ≤ b) (p : Circle × Icc (0 : ℝ) 1) : S.rim a b p ∈ S.discs := by
  refine hann _ ⟨?_, ?_⟩ _ (S.normSq_rim a b p)
  · nlinarith [p.2.2.1]
  · nlinarith [p.2.2.2]

theorem rounded_place_rim (hab : a ≤ b) (p : Circle × Icc (0 : ℝ) 1) :
    rounded (g + 1) (Skein.ofCoords3 (S.place (S.unround (S.rim a b p)))) =
      Canon.StandardCollar.level (g + 1) / 2 := by
  obtain ⟨e1, e2⟩ := S.unround_mem (S.rim_mem_discs hann hab p)
  rw [← S.field_eq _ e2]
  refine (SliceField.level_le_iff (S := S.toSliceField) S.middle_lt_low e2).2.1 ?_
  rw [e1, normSq_rim]
  rfl

theorem toSpace_annulus (hab : a ≤ b) (p : Circle × Icc (0 : ℝ) 1) :
    toSpace g ((DGGPR.StateSpace.Handlebody.bordism g).outEnd (S.annulus a b p)) =
      S.place (S.unround (S.rim a b p)) :=
  (toSpace_outEnd_collarCoord (S.rounded_place_rim hann hab p)).2

theorem contMDiff_annulus (hab : a ≤ b) :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) ∞ (S.annulus a b) := by
  intro p
  have hL := (Canon.StandardCollar.level_spec (g + 1)).1
  obtain ⟨-, e2⟩ := S.unround_mem (S.rim_mem_discs hann hab p)
  have e := S.rounded_place_rim hann hab p
  exact (contMDiffAt_fst.comp _ (contMDiffAt_collarCoord
    (by rw [e]; linarith) (by rw [e]; linarith))).comp p
    (((S.contDiffOn_place.contDiffAt (S.isOpen_domain.mem_nhds e2)).contMDiffAt.comp p
      ((SliceField.contDiffOn_unround.contDiffAt (SliceField.isOpen_image.mem_nhds
        (S.discs_subset (S.rim_mem_discs hann hab p)))).contMDiffAt.comp p
          (S.contMDiff_rim a b p))))

/-- Reading the annulus back. -/
theorem roundCoord_annulus (hab : a ≤ b) (p : Circle × Icc (0 : ℝ) 1) :
    S.roundCoord (S.coord (toSpace g ((DGGPR.StateSpace.Handlebody.bordism g).outEnd
      (S.annulus a b p)))) = S.rim a b p := by
  obtain ⟨e1, e2⟩ := S.unround_mem (S.rim_mem_discs hann hab p)
  rw [S.toSpace_annulus hann hab, S.coord_place _ e2, e1]

theorem injective_annulus (hab : a < b) : Injective (S.annulus a b) := fun p q h => by
  have e := congrArg (fun y => S.roundCoord (S.coord (toSpace g
    ((DGGPR.StateSpace.Handlebody.bordism g).outEnd y)))) h
  simp only [S.roundCoord_annulus hann hab.le] at e
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  simp only [rim, add_right_inj, mul_eq_mul_left_iff, (sub_pos.2 hab).ne', or_false] at e1
  exact Prod.ext (Subtype.ext (smul_right_injective ℂ (Real.sqrt_pos.2 S.rimSq_pos).ne' e2))
    (Subtype.ext e1)

theorem injective_mfderiv_annulus (hab : a < b) (p : Circle × Icc (0 : ℝ) 1) :
    Injective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) (S.annulus a b) p) := by
  let B := DGGPR.StateSpace.Handlebody.bordism g
  let L := fun y : (DGGPR.StateSpace.Handlebody.surface g).carrier =>
    S.roundCoord (S.coord (toSpace g (B.outEnd y)))
  obtain ⟨-, e2⟩ := S.unround_mem (S.rim_mem_discs hann hab.le p)
  have hT := S.toSpace_annulus hann hab.le p
  have hL : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℝ × ℂ) L (S.annulus a b p) := by
    have h0 : ContMDiffAt (𝓡 2) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (fun y => toSpace g (B.outEnd y))
        (S.annulus a b p) :=
      ((DGGPR.StateSpace.Handlebody.contMDiff_toSpace g).comp B.contMDiff_outEnd).contMDiffAt
    have h1 : ContDiffAt ℝ ∞ (fun q => S.roundCoord (S.coord q))
        (toSpace g (B.outEnd (S.annulus a b p))) := by
      rw [hT]
      refine ContDiffAt.comp (g := S.roundCoord) _ ?_
        (S.contDiffOn_coord.contDiffAt (S.isOpen_region.mem_nhds (S.place_mem e2)))
      rw [S.coord_place _ e2]
      exact SliceField.contDiffOn_roundCoord.contDiffAt (S.isOpen_domain.mem_nhds e2)
    exact (h1.contMDiffAt.comp (f := fun y => toSpace g (B.outEnd y)) _ h0).mdifferentiableAt
      (by simp)
  have he : L ∘ S.annulus a b = S.rim a b := funext (S.roundCoord_annulus hann hab.le)
  have hc := mfderiv_comp p hL ((S.contMDiff_annulus hann hab.le).mdifferentiable (by simp) p)
  rw [he] at hc
  have hi := S.injective_mfderiv_rim hab p
  rw [hc] at hi
  exact Injective.of_comp (hi : Injective (_ ∘ _))

variable {A : ℝ × ℝ → ℝ}

/-- **A turn in round slices restricts to a Dehn twist.** -/
theorem exists_isDehnTwist (hab : a < b)
    (hA : ∀ t ∈ Icc a b, A (t, S.rimSq) =
      2 * Real.pi * Surface.AnnulusTwist.profile ((t - a) / (b - a)))
    (hAout : ∀ p ∈ S.discs, Complex.normSq p.2 = S.rimSq → p.1 ∉ Icc a b →
      ∃ n : ℤ, A (p.1, Complex.normSq p.2) = n * (2 * Real.pi))
    {Φ : HandlebodyDiffeo g}
    {f : (DGGPR.StateSpace.Handlebody.surface g).carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯
      (DGGPR.StateSpace.Handlebody.surface g).carrier}
    (hΦ : ∀ w, toSpace g (Φ w) = S.turn A (toSpace g w))
    (hbd : ∀ y, Φ ((DGGPR.StateSpace.Handlebody.bordism g).outEnd y) =
      (DGGPR.StateSpace.Handlebody.bordism g).outEnd (f y))
    {p₀ : Circle × Icc (0 : ℝ) 1}
    (hor : (Surface.circleOrientation.prod (Manifold.Orientation.icc 0 1)).PreservesAt
      (DGGPR.StateSpace.Handlebody.surface g).orientation (S.annulus a b) p₀)
    {y₀ : (DGGPR.StateSpace.Handlebody.surface g).carrier} (hy₀ : y₀ ∉ range (S.annulus a b)) :
    ∃ F : Surface.diffeoGroup (DGGPR.StateSpace.Handlebody.surface g).orientation
        (∅ : Set (DGGPR.StateSpace.Handlebody.surface g).carrier),
      (F : _ ≃ₜ _) = f.toHomeomorph ∧
      Surface.IsDehnTwist (DGGPR.StateSpace.Handlebody.surface g).orientation ∅
        (S.annulus a b '' {p | (p.2 : ℝ) = 1 / 2}) (QuotientGroup.mk F) := by
  set B := DGGPR.StateSpace.Handlebody.bordism g with hB
  have hT : ∀ y, toSpace g (B.outEnd (f y)) = S.turn A (toSpace g (B.outEnd y)) := fun y => by
    rw [← hbd, hΦ]
  have hinj : Injective fun y => toSpace g (B.outEnd y) :=
    (DGGPR.StateSpace.Handlebody.injective_toSpace g).comp fun x y h =>
      congrArg Prod.snd (B.isOpenEmbedding_outCollar.injective h :
        ((Manifold.halfLineMk 0, x) : EuclideanHalfSpace 1 × _) = (Manifold.halfLineMk 0, y))
  have hrimA : ∀ p, rotateSlices A (S.rim a b p) =
      S.rim a b (Surface.AnnulusTwist.twist 1 p) := by
    intro p
    have ht : a + (b - a) * (p.2 : ℝ) ∈ Icc a b :=
      ⟨by nlinarith [p.2.2.1], by nlinarith [p.2.2.2]⟩
    refine Prod.ext rfl ?_
    show (Circle.exp (A (a + (b - a) * (p.2 : ℝ), Complex.normSq (S.rim a b p).2)) : ℂ) *
      (√S.rimSq • (p.1 : ℂ)) = √S.rimSq •
        ((p.1 * Circle.exp (2 * Real.pi * 1 * Surface.AnnulusTwist.profile p.2) : Circle) : ℂ)
    rw [normSq_rim, hA _ ht, add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_pos.2 hab).ne']
    simp only [Complex.real_smul, Circle.coe_mul, mul_one]
    ring
  have hin : ∀ p, f (S.annulus a b p) = S.annulus a b (Surface.AnnulusTwist.twist 1 p) := by
    intro p
    apply hinj
    dsimp only
    rw [hT, S.toSpace_annulus hann hab.le, S.toSpace_annulus hann hab.le,
      S.turn_place_of_mem_discs (S.rim_mem_discs hann hab.le p), hrimA]
  have hout : ∀ y ∉ range (S.annulus a b), f y = y := by
    intro y hy
    apply hinj
    dsimp only
    rw [hT]
    by_cases h : toSpace g (B.outEnd y) ∈ S.turned
    · obtain ⟨_, ⟨x, hx, rfl⟩, e⟩ := h
      obtain ⟨e1, e2⟩ := S.unround_mem hx
      have hb : S.place (S.unround x) ∉ openSolid g := by
        rw [e]
        show ¬ _ < rounded (g + 1) (Skein.ofCoords3 (toSpace g
          (B.outCollar (Manifold.halfLineMk 0, y))))
        rw [DGGPR.StateSpace.Handlebody.toSpace_outCollar, Skein.ofCoords3_coords3,
          Canon.DoubleModel.rounded_spaceCollar]
        have e3 : (Manifold.halfLineMk (0 : ℝ)).1 0 = 0 :=
          Manifold.halfLineCoord_mk_of_nonneg le_rfl
        rw [e3, Canon.DoubleModel.collarLevel_zero]
        exact lt_irrefl _
      have hr : Complex.normSq x.2 = S.rimSq := by
        rw [(S.mem_solid_iff e2).2, e1] at hb
        exact le_antisymm (S.discs_le x hx) (not_lt.1 hb)
      have hxt : x.1 ∉ Icc a b := fun ht => by
        refine hy ⟨(⟨x.2 / √S.rimSq, ?_⟩, ⟨(x.1 - a) / (b - a), ?_, ?_⟩), ?_⟩
        · show x.2 / (√S.rimSq : ℂ) ∈ Metric.sphere 0 1
          rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_def, hr,
            Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
            div_self (Real.sqrt_pos.2 S.rimSq_pos).ne']
        · exact div_nonneg (by linarith [ht.1]) (by linarith)
        · rw [div_le_one (sub_pos.2 hab)]; linarith [ht.2]
        · apply hinj
          dsimp only
          rw [S.toSpace_annulus hann hab.le, ← e]
          congr 2
          refine Prod.ext ?_ ?_
          · show a + (b - a) * ((x.1 - a) / (b - a)) = x.1
            rw [mul_div_cancel₀ _ (sub_pos.2 hab).ne', add_sub_cancel]
          · show √S.rimSq • (x.2 / (√S.rimSq : ℂ)) = x.2
            rw [Complex.real_smul, mul_div_cancel₀ _
              (Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 S.rimSq_pos).ne')]
      obtain ⟨n, hn⟩ := hAout x hx hr hxt
      rw [← e, S.turn_place_of_mem_discs hx, rotateSlices_of_int hn]
    · rw [turn, if_neg h]
  have hcont := (S.contMDiff_annulus hann hab.le).continuous
  have hclosed : IsClosed (range (S.annulus a b)) := (isCompact_range hcont).isClosed
  have hf : (DGGPR.StateSpace.Handlebody.surface g).orientation.Preserves
      (DGGPR.StateSpace.Handlebody.surface g).orientation f := fun y => by
    refine Manifold.Orientation.PreservesAt.of_isPreconnected_of_isLocalDiffeomorphAt
      (n := (∞ : WithTop ℕ∞)) (by simp) isPreconnected_univ (fun v _ => f.isLocalDiffeomorph v)
      (mem_univ y₀) ?_ (mem_univ y)
    refine (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq ?_
    filter_upwards [hclosed.isOpen_compl.mem_nhds hy₀] with v hv
    exact (hout v hv).symm
  refine ⟨⟨f.toHomeomorph, ⟨⟨f.contMDiff, f.symm.contMDiff, hf⟩, fun y hy => ?_⟩, image_empty _⟩,
    rfl, S.annulus a b, _, (hcont.isClosedEmbedding (S.injective_annulus hann hab)).isEmbedding,
    S.contMDiff_annulus hann hab.le, fun p => ?_, disjoint_empty _, rfl, hin, hout, rfl⟩
  · exact absurd hy ((ModelWithCorners.Boundaryless.boundary_eq_empty (I := 𝓡 2)
      (M := (DGGPR.StateSpace.Handlebody.surface g).carrier)).symm ▸ notMem_empty y)
  · refine hor.of_isPreconnected isPreconnected_univ
      (fun q _ => ((S.contMDiff_annulus hann hab.le).of_le (by simp)) q) (fun q _ => ?_)
      (mem_univ _) (mem_univ p)
    have hi := S.injective_mfderiv_annulus hann hab q
    let L : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) := mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡 2) (S.annulus a b) q
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) (by simp)).1 hi⟩

end DefectTQFT.HandlebodyModel.SliceTurn

end
