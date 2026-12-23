/-
The twist about a circle parallel to the outer circle changes the class of the standard seams.
-/
import Canon.Surface.LegoGraph.Witnesses.TwistMove
import Canon.Lemmas.BordismPresentation.GenusZero.Equivariance
import Canon.Lemmas.BordismPresentation.GenusZero.TwistShift
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# A twist which changes the class

The twist in the band of radii from `9/5` to `19/10` rotates the circle of radius `x` by an angle
falling from `2π` to `0`.  Seen from the centre of the left hole the angle of a point changes by a
continuous function that is `2π` on the left circle and `0` on the outer one.  An isotopy fixing
the boundary keeps both values, and a homeomorphism carrying the seam between these circles to
itself has equal values at its ends.

* `BordismPresentation.TwistEdge.exists_twist_changing_class`: a twist move between standard
  markings of different classes.
-/

open scoped Manifold ContDiff
open Metric Set Surface Surface.Planar Surface.PantsModel Surface.TwistMoveWitness
  Surface.MarkingSanity

noncomputable section

namespace BordismPresentation.TwistEdge

/-- The angle by which the twist turns the circle of radius `x`. -/
def angle (x : ℝ) : ℝ :=
  2 * Real.pi * AnnulusTwist.profile (19 - 10 * x)

theorem continuous_angle : Continuous angle := by
  have := AnnulusTwist.contDiff_profile.continuous
  unfold angle
  fun_prop

theorem angle_of_le {x : ℝ} (h : x ≤ 9 / 5) : angle x = 2 * Real.pi := by
  rw [angle, AnnulusTwist.profile_of_ge (by linarith), mul_one]

theorem angle_of_ge {x : ℝ} (h : 19 / 10 ≤ x) : angle x = 0 := by
  rw [angle, AnnulusTwist.profile_of_le (by linarith), mul_zero]

/-- A twist of the band, in the formula and as a class: it or its inverse is left-handed. -/
theorem exists_twist_formula :
    ∃ f g : homeoGroup eSurface.orientation (∅ : Set Pants), (g = f ∨ g = f⁻¹) ∧
      IsLeftDehnTwist eSurface.orientation core (HomeoMod.mk g) ∧
      ∀ x : Pants, (((f : Pants ≃ₜ Pants) x : Pants) : ℂ) =
        Complex.exp ((angle ‖(x : ℂ)‖ : ℝ) * Complex.I) * x := by
  let o := eSurface.orientation
  obtain ⟨f, hfe, hfo⟩ := AnnulusExtension.exists_twist o injective_band contMDiff_band
    bijective_mfderiv_band (disjoint_empty (range band))
  obtain ⟨g, hge, hgo⟩ := AnnulusExtension.exists_twist (-o) injective_band contMDiff_band
    bijective_mfderiv_band (disjoint_empty (range band))
  have hfg : (g : Pants ≃ₜ Pants) = f := Homeomorph.ext fun x => by
    by_cases hx : x ∈ range band
    · obtain ⟨q, rfl⟩ := hx
      rw [hfe, hge]
    · rw [hfo x hx, hgo x hx]
  let i := Subgroup.inclusion (diffeoGroup_le_homeoGroup (o := o) (∅ : Set Pants))
  have hform : ∀ x : Pants, (((i f : Pants ≃ₜ Pants) x : Pants) : ℂ) =
      Complex.exp ((angle ‖(x : ℂ)‖ : ℝ) * Complex.I) * x := by
    intro x
    change (((f : Pants ≃ₜ Pants) x : Pants) : ℂ) = _
    by_cases hx : x ∈ range band
    · obtain ⟨⟨z, s⟩, rfl⟩ := hx
      rw [hfe, AnnulusTwist.twist_apply, val_band, val_band, norm_band, Circle.coe_mul,
        Circle.coe_exp, angle,
        show 19 - 10 * (19 / 10 - (s : ℝ) / 10) = (s : ℝ) by ring]
      simp only [Complex.real_smul, mul_one]
      ring
    · rw [hfo x hx]
      have hout : ‖(x : ℂ)‖ < 9 / 5 ∨ 19 / 10 < ‖(x : ℂ)‖ := by
        by_contra hn
        rw [not_or, not_lt, not_lt] at hn
        refine hx ⟨(⟨‖(x : ℂ)‖⁻¹ • (x : ℂ), ?_⟩,
          ⟨19 - 10 * ‖(x : ℂ)‖, by linarith [hn.2], by linarith [hn.1]⟩), Subtype.ext ?_⟩
        · refine mem_sphere_zero_iff_norm.2 ?_
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by linarith [hn.1])]
        · rw [val_band]
          simp only [smul_smul]
          rw [show (19 / 10 - (19 - 10 * ‖(x : ℂ)‖) / 10) * ‖(x : ℂ)‖⁻¹ = 1 by
            rw [show (19 / 10 - (19 - 10 * ‖(x : ℂ)‖) / 10) = ‖(x : ℂ)‖ by ring,
              mul_inv_cancel₀ (by linarith [hn.1])], one_smul]
      rcases hout with h | h
      · rw [angle_of_le h.le]
        push_cast
        rw [Complex.exp_two_pi_mul_I, one_mul]
      · simp [angle_of_ge h.le]
  have : Nonempty (Circle × Icc (0 : ℝ) 1) := ⟨(1, ⊥)⟩
  let q₀ : Circle × Icc (0 : ℝ) 1 := (1, ⊥)
  have key : ∀ o' : Manifold.Orientation (𝓡∂ 2) Pants,
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).PreservesAt o' band q₀ →
      (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves o' band := fun o' h x =>
    Manifold.Orientation.PreservesAt.of_isPreconnected isPreconnected_univ
      (fun y _ => contMDiff_band.contMDiffAt.of_le (by simp))
      (fun y _ => bijective_mfderiv_band y) (mem_univ q₀) h (mem_univ x)
  rcases Manifold.Orientation.preservesAt_or_neg
    (circleOrientation.prod (Manifold.Orientation.icc 0 1)) o
    (bijective_mfderiv_band q₀) with h | h
  · have hd : IsDehnTwist o ∅ core (QuotientGroup.mk f) :=
      ⟨band, f, isEmbedding_band, contMDiff_band, key o h, disjoint_empty _, rfl, hfe, hfo, rfl⟩
    refine ⟨i f, (i f)⁻¹, Or.inr rfl, ?_, hform⟩
    have hp : IsPositiveDehnTwist o ∅ core (QuotientGroup.mk f⁻¹) := by
      change IsDehnTwist o ∅ core (QuotientGroup.mk f⁻¹)⁻¹
      rwa [QuotientGroup.mk_inv, inv_inv]
    refine ⟨1, (i f)⁻¹, f⁻¹, core, rfl, hp, image_id core, ?_⟩
    rw [one_mul, inv_one, mul_one]
  · refine ⟨i f, i f, Or.inl rfl, ?_, hform⟩
    have hp : IsPositiveDehnTwist o ∅ core (QuotientGroup.mk f) :=
      PositiveDehnTwistSanity.isPositiveDehnTwist_of_reversed_band f.2
        (by rw [← hfg]; exact g.2) isEmbedding_band contMDiff_band (key (-o) h)
        (disjoint_empty _) hfe hfo
    refine ⟨1, i f, f, core, rfl, hp, image_id core, ?_⟩
    rw [one_mul, inv_one, mul_one]

/-- A continuous logarithm of the turning of a map seen from the centre of the left hole. -/
def HasShift (g : Pants ≃ₜ Pants) (F : C(Pants, ℂ)) : Prop :=
  ∀ x, Complex.exp (F x) = ((g x : ℂ) + 1) / ((x : ℂ) + 1)

/-- The inverse has the opposite shift. -/
theorem HasShift.inv {g : Pants ≃ₜ Pants} {F : C(Pants, ℂ)} (h : HasShift g F) :
    HasShift g⁻¹ (-(F.comp (g.symm : C(Pants, Pants)))) := by
  intro x
  simp only [ContinuousMap.neg_apply, ContinuousMap.comp_apply, ContinuousMap.coe_coe,
    Complex.exp_neg, h _, Homeomorph.apply_symm_apply, inv_div]
  rfl

/-- The twist has a shift which is `2πi` on the left circle and `0` on the outer one. -/
theorem exists_shift {f : Pants ≃ₜ Pants}
    (hf : ∀ x : Pants, (f x : ℂ) = Complex.exp ((angle ‖(x : ℂ)‖ : ℝ) * Complex.I) * x) :
    ∃ F : C(Pants, ℂ), HasShift f F ∧ F (lift leftPoint) = 2 * Real.pi * Complex.I ∧
      F (lift outerPoint) = 0 := by
  let v : ℂ → ℂ := fun z => starRingEnd ℂ z / ((max ‖z‖ (3 / 2) ^ 2 : ℝ) : ℂ)
  let e : ℂ → ℂ := fun z => Complex.exp ((angle ‖z‖ : ℝ) * Complex.I)
  have hmax : ∀ z : ℂ, 0 < max ‖z‖ (3 / 2) := fun z => lt_max_of_lt_right (by norm_num)
  have hv : ∀ z, ‖v z‖ < 1 := by
    intro z
    rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      div_lt_one (pow_pos (hmax z) 2)]
    nlinarith [le_max_left ‖z‖ (3 / 2), le_max_right ‖z‖ (3 / 2)]
  have he : ∀ z, ‖e z‖ = 1 := fun z => Complex.norm_exp_ofReal_mul_I _
  have hslit : ∀ {u : ℂ}, ‖u‖ < 1 → 1 + u ∈ Complex.slitPlane := fun {u} hu =>
    Complex.mem_slitPlane_iff.2 (Or.inl (by
      have := Complex.abs_re_le_norm u
      simp only [Complex.add_re, Complex.one_re]
      linarith [neg_abs_le u.re]))
  have hw : ∀ z, ‖v z / e z‖ < 1 := fun z => by rw [norm_div, he, div_one]; exact hv z
  have hvc : Continuous v := Complex.continuous_conj.div (by fun_prop) fun z =>
    Complex.ofReal_ne_zero.2 (pow_pos (hmax z) 2).ne'
  have hec : Continuous e := by
    have := continuous_angle
    fun_prop
  let G : ℂ → ℂ := fun z => ((angle ‖z‖ : ℝ) : ℂ) * Complex.I +
    (Complex.log (1 + v z / e z) - Complex.log (1 + v z))
  have hG : Continuous G := by
    have := continuous_angle
    refine (by fun_prop : Continuous fun z : ℂ => ((angle ‖z‖ : ℝ) : ℂ) * Complex.I).add ?_
    exact ((continuous_const.add (hvc.div hec fun z => Complex.exp_ne_zero _)).clog
      fun z => hslit (hw z)).sub ((continuous_const.add hvc).clog fun z => hslit (hv z))
  refine ⟨⟨fun x => G x, hG.comp continuous_subtype_val⟩, fun x => ?_, ?_, ?_⟩
  · simp only [ContinuousMap.coe_mk, G, Complex.exp_add, Complex.exp_sub,
      Complex.exp_log (Complex.slitPlane_ne_zero (hslit (hw _))),
      Complex.exp_log (Complex.slitPlane_ne_zero (hslit (hv _))), hf]
    change e x * ((1 + v x / e x) / (1 + v x)) = (e x * x + 1) / ((x : ℂ) + 1)
    have he0 : e x ≠ 0 := Complex.exp_ne_zero _
    rcases le_or_gt ‖(x : ℂ)‖ (3 / 2) with h | h
    · have h1 : e x = 1 := by
        simp only [e, angle_of_le (h.trans (by norm_num))]
        push_cast
        exact Complex.exp_two_pi_mul_I
      simp [h1, Complex.slitPlane_ne_zero (hslit (hv x)), TwistShift.add_one_ne_zero x]
    · have hx : (x : ℂ) ≠ 0 := norm_pos_iff.1 (by linarith)
      have h1 : v x = (x : ℂ)⁻¹ := by
        simp only [v, max_eq_left h.le]
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, div_eq_mul_inv, Complex.ofReal_inv]
      rw [h1]
      have hx1 : (1 : ℂ) + (x : ℂ)⁻¹ ≠ 0 := h1 ▸ Complex.slitPlane_ne_zero (hslit (hv x))
      have hx2 := TwistShift.add_one_ne_zero x
      field_simp
  · have hl : (leftPoint : ℂ) ∈ pants.carrier :=
      (vertices_subset (by simp [vertices_eq])).1
    have h : ‖leftPoint‖ ≤ 9 / 5 :=
      (Complex.norm_le_abs_re_add_abs_im _).trans (by simp [leftPoint]; norm_num)
    have h1 : e leftPoint = 1 := by
      simp only [e, angle_of_le h]
      push_cast
      exact Complex.exp_two_pi_mul_I
    simp only [ContinuousMap.coe_mk, G, val_lift hl, h1, div_one, sub_self, add_zero,
      angle_of_le h]
    push_cast
    rfl
  · have ho : (outerPoint : ℂ) ∈ pants.carrier :=
      (vertices_subset (by simp [vertices_eq])).1
    have h : (19 : ℝ) / 10 ≤ ‖outerPoint‖ := by simp [outerPoint]; norm_num
    have h1 : e outerPoint = 1 := by simp [e, angle_of_ge h]
    simp [G, val_lift ho, h1, angle_of_ge h]

/-- If an isotopy carries the image of the seam from the left circle to the outer one back to
itself, the shift agrees at its two ends. -/
theorem shift_eq_of_isotopic {g : Pants ≃ₜ Pants}
    (hg : g ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants)) {F : C(Pants, ℂ)} (hF : HasShift g F)
    {k : Homeomorph.fixing ((𝓡∂ 2).boundary Pants)}
    (hk : k ∈ Homeomorph.isotopicToOne (Homeomorph.fixing ((𝓡∂ 2).boundary Pants)))
    (hseam : MapsTo (fun x => (k : Pants ≃ₜ Pants) (g x)) (lift '' segment ℝ leftPoint outerPoint)
      (lift '' segment ℝ leftPoint outerPoint)) :
    F (lift leftPoint) = F (lift outerPoint) := by
  obtain ⟨P, hP0, hP1, hP⟩ := Homeomorph.isotopicThrough_iff.1
    (Homeomorph.mem_isotopicToOne.1 hk).symm
  let H : C(unitInterval × Pants, {z : ℂ // z ≠ 0}) :=
    ⟨fun p => ⟨((P (p.1, g p.2) : ℂ) + 1) / ((p.2 : ℂ) + 1),
      div_ne_zero (TwistShift.add_one_ne_zero _) (TwistShift.add_one_ne_zero _)⟩,
      (((continuous_subtype_val.comp (P.continuous.comp
        (continuous_fst.prodMk (g.continuous.comp continuous_snd)))).add continuous_const).div
          ((continuous_subtype_val.comp continuous_snd).add continuous_const)
            fun p => TwistShift.add_one_ne_zero _).subtype_mk _⟩
  have H0 : ∀ x, H (0, x) = (⟨_, Complex.exp_ne_zero (F x)⟩ : {z : ℂ // z ≠ 0}) := fun x =>
    Subtype.ext (by
      change ((P (0, g x) : ℂ) + 1) / ((x : ℂ) + 1) = _
      rw [hP0]
      exact (hF x).symm)
  let L := Complex.isCoveringMap_exp.liftHomotopy H F H0
  have hL : ∀ p, Complex.exp (L p) = H p := fun p =>
    congrArg Subtype.val (congrFun (Complex.isCoveringMap_exp.liftHomotopy_lifts H F H0) p)
  have hend : ∀ v ∈ vertices 2 pantsHoles, L (1, lift v) = F (lift v) := by
    intro v hv
    have hb := lift_endpoint hv
    have hc : Continuous fun t => L (t, lift v) := L.continuous.comp (by fun_prop)
    refine (Complex.isCoveringMap_exp.const_of_comp (g := fun t => L (t, lift v)) hc
      (fun t t' => Subtype.ext ?_) 1 0).trans
        (Complex.isCoveringMap_exp.liftHomotopy_zero H F H0 _)
    change Complex.exp (L (t, lift v)) = Complex.exp (L (t', lift v))
    rw [hL, hL]
    have key : ∀ s, P (s, g (lift v)) = lift v := fun s => by
      obtain ⟨j, hj, hjP⟩ := hP s
      rw [hg _ hb, ← hjP, hj _ hb]
    simp [H, key]
  let A : Set Pants := lift '' segment ℝ leftPoint outerPoint
  have hsub : segment ℝ leftPoint outerPoint ⊆ pants.carrier :=
    (seams_subset isPantsSeams_standardSeams (by simp [standardSeams])).1
  have hA : IsPreconnected A :=
    (convex_segment leftPoint outerPoint).isPreconnected.image lift (continuousOn_lift.mono hsub)
  have hlow : ∀ x ∈ A, ((x : ℂ) + 1).im < 0 := by
    rintro _ ⟨z, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    rw [val_lift (hsub ⟨a, b, ha, hb, hab, rfl⟩)]
    simp [leftPoint, outerPoint]
    linarith
  let kg : Pants → Pants := fun x => (k : Pants ≃ₜ Pants) (g x)
  have hkg : Continuous kg := (k : Pants ≃ₜ Pants).continuous.comp g.continuous
  let D : Pants → ℂ := fun x =>
    Complex.log ((kg x : ℂ) + 1) - Complex.log ((x : ℂ) + 1)
  have hD : ContinuousOn D A :=
    (((continuous_subtype_val.comp hkg).add continuous_const).continuousOn.clog fun x hx =>
      Complex.mem_slitPlane_iff.2 (Or.inr (hlow _ (hseam hx)).ne)).sub
      ((continuous_subtype_val.add continuous_const).continuousOn.clog fun x hx =>
        Complex.mem_slitPlane_iff.2 (Or.inr (hlow _ hx).ne))
  let M : Pants → ℂ := fun x => L (1, x) - D x
  have hM : ∀ x ∈ A, Complex.exp (M x) = 1 := by
    intro x hx
    rw [Complex.exp_sub, hL, Complex.exp_sub, Complex.exp_log (TwistShift.add_one_ne_zero _),
      Complex.exp_log (TwistShift.add_one_ne_zero _)]
    simp only [H, ContinuousMap.coe_mk, hP1]
    exact div_self (div_ne_zero (TwistShift.add_one_ne_zero _) (TwistShift.add_one_ne_zero _))
  have hMc : ContinuousOn M A :=
    (L.continuous.comp (by fun_prop : Continuous fun x : Pants => ((1 : unitInterval), x))).continuousOn.sub hD
  have : PreconnectedSpace A := Subtype.preconnectedSpace hA
  have hl : lift leftPoint ∈ A := mem_image_of_mem _ (left_mem_segment ℝ _ _)
  have ho : lift outerPoint ∈ A := mem_image_of_mem _ (right_mem_segment ℝ _ _)
  have he := Complex.isCoveringMap_exp.const_of_comp (A := A)
    (g := fun x : A => M x) (continuousOn_iff_continuous_domRestrict.1 hMc)
    (fun x y => Subtype.ext ((hM x x.2).trans (hM y y.2).symm)) ⟨_, hl⟩ ⟨_, ho⟩
  have hvl : leftPoint ∈ vertices 2 pantsHoles := by simp [vertices_eq]
  have hvo : outerPoint ∈ vertices 2 pantsHoles := by simp [vertices_eq]
  have hkv : ∀ v ∈ vertices 2 pantsHoles, kg (lift v) = lift v := fun v hv => by
    change (k : Pants ≃ₜ Pants) (g (lift v)) = _
    rw [hg _ (lift_endpoint hv), k.2 _ (lift_endpoint hv)]
  simpa [M, D, hend _ hvl, hend _ hvo, hkv _ hvl, hkv _ hvo] using he

/-- A twist leads from the standard marking to a standard marking of another class, which is its
image under a homeomorphism fixing the boundary. -/
theorem exists_twist_changing_class :
    ∃ N : Marking eSurface, standardMarking.IsTwistMove N ∧ N.IsStandard ∧
      N.curves = ∅ ∧ standardMarking.toClass ≠ N.toClass ∧
      ∃ g ∈ Homeomorph.fixing ((𝓡∂ 2).boundary Pants), Marking.IsImage g standardMarking N := by
  obtain ⟨f, g, hgf, hg, hf⟩ := exists_twist_formula
  obtain ⟨F, hF, hFl, hFo⟩ := exists_shift hf
  obtain ⟨G, hG, hne⟩ : ∃ G : C(Pants, ℂ), HasShift (g : Pants ≃ₜ Pants) G ∧
      G (lift leftPoint) ≠ G (lift outerPoint) := by
    have h2 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp
    rcases hgf with rfl | rfl
    · exact ⟨F, hF, by rw [hFl, hFo]; exact h2⟩
    · have hfix : ∀ v ∈ vertices 2 pantsHoles,
          (f : Pants ≃ₜ Pants).symm (lift v) = lift v := fun v hv => by
        rw [Homeomorph.symm_apply_eq, f.2.2.1 _ (lift_endpoint hv)]
      refine ⟨_, hF.inv, ?_⟩
      simp [hfix leftPoint (by simp [vertices_eq]), hfix outerPoint (by simp [vertices_eq]),
        hFl, hFo, h2]
  have hi := isImage_imageMarking g standardMarking
  refine ⟨imageMarking g standardMarking, ⟨core, g, Or.inr ⟨lift '' sphere 0 2,
    isBoundaryCircle_lift (mem_insert _ _), coboundAnnulus_core⟩, hg, hi⟩,
    isStandard_imageMarking g isStandard_standardMarking, ?_, fun e => ?_, g, g.2.2.1, hi⟩
  · rw [hi.1]
    exact image_empty _
  obtain ⟨k, hk, -, -, hs⟩ := Quotient.exact e.symm
  rw [hi.2.2, image_image] at hs
  refine hne (shift_eq_of_isotopic g.2.2.1 hG hk ?_)
  let A : Set Pants := lift '' segment ℝ leftPoint outerPoint
  have hmem : (k : Pants ≃ₜ Pants) '' ((g : Pants ≃ₜ Pants) '' A) ∈ standardMarking.seams := by
    rw [hs]
    exact mem_image_of_mem _ (mem_image_of_mem _ (by simp [standardSeams]))
  obtain ⟨s, hsm, he⟩ := hmem
  beta_reduce at he
  have hends : ∀ v ∈ vertices 2 pantsHoles, v ∈ segment ℝ leftPoint outerPoint → v ∈ s := by
    intro v hv hvs
    have h : lift v ∈ lift '' s := by
      rw [he]
      refine ⟨lift v, ⟨lift v, mem_image_of_mem _ hvs, g.2.2.1 _ (lift_endpoint hv)⟩,
        k.2 _ (lift_endpoint hv)⟩
    obtain ⟨z, hz, hzv⟩ := h
    rwa [← injOn_lift ((seams_subset isPantsSeams_standardSeams hsm).1 hz)
      (vertices_subset hv).1 hzv]
  have hse : s = segment ℝ leftPoint outerPoint := by
    have hl := hends leftPoint (by simp [vertices_eq]) (left_mem_segment ℝ _ _)
    have ho := hends outerPoint (by simp [vertices_eq]) (right_mem_segment ℝ _ _)
    simp only [standardSeams, mem_insert_iff, mem_singleton_iff] at hsm
    rcases hsm with rfl | rfl | rfl
    · obtain ⟨a, b, ha, hb, hab, e'⟩ := ho
      have := congrArg Complex.im e'
      simp [leftPoint, rightPoint, outerPoint] at this
      linarith
    · rfl
    · obtain ⟨a, b, ha, hb, hab, e'⟩ := hl
      have := congrArg Complex.re e'
      simp [leftPoint, rightPoint, outerPoint] at this
      linarith
  intro x hx
  have h : (k : Pants ≃ₜ Pants) ((g : Pants ≃ₜ Pants) x) ∈ lift '' s := by
    rw [he]
    exact mem_image_of_mem _ (mem_image_of_mem _ hx)
  rwa [hse] at h

end BordismPresentation.TwistEdge
