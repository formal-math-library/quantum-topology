import Canon.Bridge.Proofs.Skein.Union
import Canon.Bridge.Proofs.Skein.UnionMap
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutLoops
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutPosition
import Canon.Other.Proofs.Lemmas.TQFT.Handlebody.Push

/-!
# Vertical bands along the longitudes of the standard handlebodies

A link of the other part of the library with a longitude above it thickens to the union of a vertical band
round the hole and a thickening of the link below the band.

## Main results

* `Export.exists_linkClass_eq_longitude_union`
-/

open scoped Manifold ContDiff Topology
open Set Function Skein Skein.OtherBridge Canon.BHMVPlanar Canon.Skein.Closure

noncomputable section

namespace Export

variable {genera : List ℕ}

/-- The point of a band round a hole: the horizontal circle of the longitude at a height moving
with the second parameter within a margin. -/
def longitudePoint (q : Hole genera) (h m : ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  pt (holeX q.1 q.2 + 5 / 4 * cn p.1 - 5 / 4 * sn p.1)
    (holeX q.1 q.2 + 5 / 4 * cn p.1 + 5 / 4 * sn p.1) (h + m * Real.sin (p.2 / m))

/-- A band round a hole stays in the handlebodies when the margin fits. -/
theorem longitudePoint_mem (q : Hole genera) {h m : ℝ} (hm : 0 < m)
    (hl : 2 * ((q.1 : ℕ) : ℝ) < h - m) (hu : h + m < 2 * ((q.1 : ℕ) : ℝ) + 1) (p : ℝ × ℝ) :
    longitudePoint q h m p ∈ Canon.standardHandlebodyUnion genera := by
  have h1 := mul_le_mul_of_nonneg_left (Real.sin_le_one (p.2 / m)) hm.le
  have h2 := mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (p.2 / m)) hm.le
  refine (longitudeKind (genera := genera) q.1 q.2).image_subset
    (S := circleShape q.1 q.2 (h + m * Real.sin (p.2 / m))) ⟨_, ?_, rfl⟩
    ⟨_, (circleShape q.1 q.2 (h + m * Real.sin (p.2 / m))).proj_band_mem_curve p.1, rfl⟩
  constructor <;> linarith

/-- The band round a hole as a map into the handlebodies. -/
def longitudeGerm (q : Hole genera) {h m : ℝ} (hm : 0 < m)
    (hl : 2 * ((q.1 : ℕ) : ℝ) < h - m) (hu : h + m < 2 * ((q.1 : ℕ) : ℝ) + 1) :
    Fin 1 → ℝ × ℝ → Canon.standardHandlebodyUnion genera :=
  fun _ p => ⟨longitudePoint q h m p, longitudePoint_mem q hm hl hu p⟩

/-- The smoothness of a band round a hole. -/
theorem contDiff_longitudePoint (q : Hole genera) (h m : ℝ) :
    ContDiff ℝ ∞ (longitudePoint q h m) := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [longitudePoint, cn, sn] <;> fun_prop

/-- A band round a hole is smooth into the handlebodies. -/
theorem contMDiff_longitudeGerm (q : Hole genera) {h m : ℝ} (hm : 0 < m)
    (hl : 2 * ((q.1 : ℕ) : ℝ) < h - m) (hu : h + m < 2 * ((q.1 : ℕ) : ℝ) + 1) (i : Fin 1) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (longitudeGerm q hm hl hu i) := fun p => by
  have hL := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞)
    (Canon.standardHandlebodyUnion genera) (longitudeGerm q hm hl hu i p)
  refine (hL.localInverse_contMDiffAt.comp p
    ((contDiff_longitudePoint q h m).contMDiff p)).congr_of_eventuallyEq ?_
  have hc : Continuous (longitudeGerm q hm hl hu i) :=
    (contDiff_longitudePoint q h m).continuous.subtype_mk _
  exact (hc.continuousAt.eventually hL.localInverse_eventuallyEq_left).mono fun y hy => hy.symm

/-- The derivative of a band round a hole on its core. -/
theorem mfderiv_longitudeGerm (q : Hole genera) {h m : ℝ} (hm : 0 < m)
    (hl : 2 * ((q.1 : ℕ) : ℝ) < h - m) (hu : h + m < 2 * ((q.1 : ℕ) : ℝ) + 1) (i : Fin 1) (s : ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin 3), v 2 = 0 ∧ v ≠ 0 ∧
      ∀ w : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (Subtype.val ∘ longitudeGerm q hm hl hu i) (s, 0) w =
        w.1 • v + w.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  refine ⟨!₂[-(5 / 4) * (2 * Real.pi * sn s), 5 / 4 * (2 * Real.pi * cn s), 0], rfl, ?_, ?_⟩
  · intro e
    have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) e
    have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) e
    simp [Real.pi_pos.ne'] at e0 e1
    have := sn_sq_add_cn_sq s
    rw [e0, e1] at this
    norm_num at this
  intro w
  rw [mfderiv_eq_fderiv]
  have hd : DifferentiableAt ℝ (longitudePoint q h m) (s, 0) :=
    (contDiff_longitudePoint q h m).differentiable (by simp) _
  have hc : HasDerivAt (fun t => cn t) (-(2 * Real.pi * sn s)) s := by
    have := ((hasDerivAt_id s).const_mul (2 * Real.pi)).cos
    refine this.congr_deriv ?_
    simp [sn]
    ring
  have hs : HasDerivAt (fun t => sn t) (2 * Real.pi * cn s) s := by
    have := ((hasDerivAt_id s).const_mul (2 * Real.pi)).sin
    refine this.congr_deriv ?_
    simp [cn]
    ring
  have ht : HasDerivAt (fun t => h + m * Real.sin (t / m)) 1 (0 : ℝ) := by
    refine (((hasDerivAt_id (0 : ℝ)).div_const m).sin.const_mul m |>.const_add h).congr_deriv ?_
    simp [hm.ne']
  show fderiv ℝ (longitudePoint q h m) (s, 0) w = _
  ext j
  rw [show fderiv ℝ (longitudePoint q h m) (s, 0) w j =
      fderiv ℝ (fun p => longitudePoint q h m p j) (s, 0) w from
    (congrArg (· w) (((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp _
      hd.hasFDerivAt).fderiv)).symm]
  fin_cases j
  · have : HasFDerivAt (fun p : ℝ × ℝ => longitudePoint q h m p 0) _ (s, 0) :=
      (((hc.const_mul (5 / 4)).const_add (holeX q.1 q.2)).hasFDerivAt.comp
        ((s, 0) : ℝ × ℝ) (hasFDerivAt_fst (𝕜 := ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p => by simp [longitudePoint])
    simp [this.fderiv]
  · have : HasFDerivAt (fun p : ℝ × ℝ => longitudePoint q h m p 1) _ (s, 0) :=
      ((hs.const_mul (5 / 4)).hasFDerivAt.comp
        ((s, 0) : ℝ × ℝ) (hasFDerivAt_fst (𝕜 := ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p => by simp [longitudePoint])
    simp [this.fderiv]
  · have : HasFDerivAt (fun p : ℝ × ℝ => longitudePoint q h m p 2) _ (s, 0) :=
      (ht.hasFDerivAt.comp
        ((s, 0) : ℝ × ℝ) (hasFDerivAt_snd (𝕜 := ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun p => by simp [longitudePoint])
    simp [this.fderiv]

/-- A band round a hole is a germ of bands. -/
theorem isBandGerm_longitudeGerm (q : Hole genera) {h m : ℝ} (hm : 0 < m)
    (hl : 2 * ((q.1 : ℕ) : ℝ) < h - m) (hu : h + m < 2 * ((q.1 : ℕ) : ℝ) + 1) :
    IsBandGerm (𝓡 3) (longitudeGerm q hm hl hu) := by
  refine ⟨contMDiff_longitudeGerm q hm hl hu, fun i s t => Subtype.ext ?_, fun i s => ?_,
    fun i j s s' e => ⟨Subsingleton.elim _ _, ?_⟩,
    fun _ _ => BoundarylessManifold.isInteriorPoint⟩
  · simp [longitudeGerm, longitudePoint, sn_add_one, cn_add_one]
  · obtain ⟨v, hv2, hv, hd⟩ := mfderiv_longitudeGerm q hm hl hu i s
    have hcomp := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓡 3) (I'' := 𝓡 3) (s, (0 : ℝ))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      ((contMDiff_longitudeGerm q hm hl hu i).mdifferentiableAt (by simp))
    refine Injective.of_comp (f := mfderiv (𝓡 3) (𝓡 3)
      (Subtype.val : Canon.standardHandlebodyUnion genera → EuclideanSpace ℝ (Fin 3)) _) ?_
    rw [← ContinuousLinearMap.coe_comp, ← hcomp]
    refine (injective_iff_map_eq_zero _).2 fun (w : ℝ × ℝ) hw => ?_
    rw [hd] at hw
    replace hw : w.1 • v + w.2 • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) =
      (0 : EuclideanSpace ℝ (Fin 3)) := hw
    have h2 : w.2 = 0 := by
      simpa [hv2] using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hw
    rw [h2, zero_smul, add_zero, smul_eq_zero] at hw
    exact Prod.ext (hw.resolve_right hv) h2
  · have h' := pt_eq_iff.1 (congrArg Subtype.val e)
    exact exists_eq_add_int (by linarith [h'.1, h'.2.1]) (by linarith [h'.1, h'.2.1])

/-- **A longitude above a link**: the link with the longitude added thickens to the union of a
vertical band on the circle of the longitude and a thickening of the link below that band. -/
theorem exists_linkClass_eq_longitude_union (q : Hole genera)
    (K : Canon.FramedLink (𝓡 3) (Canon.standardHandlebodyUnion genera)) {h : ℝ}
    (hh : h - 2 * ((q.1 : ℕ) : ℝ) ∈ Ioo (0 : ℝ) 1)
    (hav : (longitudeKind (genera := genera) q.1 q.2).Avoids (circleShape q.1 q.2 h)
      (inSpace K).image) :
    ∃ w : ℝ, 0 < w ∧ 2 * ((q.1 : ℕ) : ℝ) < h - w ∧ h + w < 2 * ((q.1 : ℕ) : ℝ) + 1 ∧
      ∃ (V C W : FramedLink (𝓡 3) (Canon.standardHandlebodyUnion genera))
        (L : Canon.FramedLink (𝓡 3) (Canon.standardHandlebodyUnion genera)),
        linkClass K = Quotient.mk (FramedLink.isotopySetoid (𝓡 3) _) V ∧
        (C : Set (Canon.standardHandlebodyUnion genera)) =
          {x | (x.1 0 - holeX q.1 q.2) ^ 2 + x.1 1 ^ 2 = (5 / 4) ^ 2 ∧
            x.1 2 ∈ Icc (h - w) (h + w)} ∧
        (∀ x ∈ (V : Set (Canon.standardHandlebodyUnion genera)),
          x.1 2 - 2 * ((q.1 : ℕ) : ℝ) ∈ Ioo (0 : ℝ) 1 → x.1 2 < h - w) ∧
        (W : Set (Canon.standardHandlebodyUnion genera)) =
          (C : Set (Canon.standardHandlebodyUnion genera)) ∪
            (V : Set (Canon.standardHandlebodyUnion genera)) ∧
        (inSpace L).support = (longitudeKind (genera := genera) q.1 q.2).support
          (circleShape q.1 q.2 h) ∪ (inSpace K).support ∧
        linkClass L = Quotient.mk (FramedLink.isotopySetoid (𝓡 3) _) W := by
  have hdisj : ∀ x ∈ K.image, x.1 2 - 2 * ((q.1 : ℕ) : ℝ) ∈ Ioo (0 : ℝ) 1 → x.1 2 < h :=
    fun x hx => hav x.1 (by rw [Canon.FramedLink.image_map]; exact mem_image_of_mem _ hx)
  -- a margin below the height
  have hc2 : Continuous fun y : Canon.standardHandlebodyUnion genera => y.1 2 :=
    (PiLp.continuous_apply 2 _ 2).comp continuous_subtype_val
  obtain ⟨δ, hδ, hδK⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K.image,
      δ ≤ max (h - x.1 2) (x.1 2 - (2 * ((q.1 : ℕ) : ℝ) + 1)) := by
    rcases K.image.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    have hcont : Continuous fun y : Canon.standardHandlebodyUnion genera =>
        max (h - y.1 2) (y.1 2 - (2 * ((q.1 : ℕ) : ℝ) + 1)) :=
      (continuous_const.sub hc2).max (hc2.sub continuous_const)
    obtain ⟨x₀, hx₀, hmin⟩ := K.isCompact_image.exists_isMinOn hne hcont.continuousOn
    refine ⟨_, ?_, fun x hx => hmin hx⟩
    rw [lt_max_iff]
    obtain ⟨k, -, -, hz⟩ := Canon.mem_standardHandlebodyUnion.1 x₀.2
    rcases lt_trichotomy (k : ℕ) (q.1 : ℕ) with hk | hk | hk
    · have : ((k : ℕ) : ℝ) + 1 ≤ (q.1 : ℕ) := mod_cast hk
      exact .inl (by linarith [hz.2, hh.1])
    · exact .inl (sub_pos.2 (hdisj x₀ hx₀ (hk ▸ hz)))
    · have : ((q.1 : ℕ) : ℝ) + 1 ≤ (k : ℕ) := mod_cast hk
      exact .inr (by linarith [hz.1])
  set m := min (δ / 2) (min ((h - 2 * ((q.1 : ℕ) : ℝ)) / 2)
    ((2 * ((q.1 : ℕ) : ℝ) + 1 - h) / 2)) with hmdef
  have hm : 0 < m := lt_min (by linarith) (lt_min (by linarith [hh.1]) (by linarith [hh.2]))
  have hmδ : m ≤ δ / 2 := min_le_left _ _
  have hm1 : m ≤ (h - 2 * ((q.1 : ℕ) : ℝ)) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hm2 : m ≤ (2 * ((q.1 : ℕ) : ℝ) + 1 - h) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hl : 2 * ((q.1 : ℕ) : ℝ) < h - m := by linarith [hh.1]
  have hu : h + m < 2 * ((q.1 : ℕ) : ℝ) + 1 := by linarith [hh.2]
  let U₂ : Set (Canon.standardHandlebodyUnion genera) :=
    {y | y.1 2 < h - m ∨ 2 * ((q.1 : ℕ) : ℝ) + 1 < y.1 2}
  have hU₂ : IsOpen U₂ := (isOpen_lt hc2 continuous_const).union (isOpen_lt continuous_const hc2)
  have hKU : K.image ⊆ U₂ := fun y hy => by
    rcases le_max_iff.1 (hδK y hy) with hy' | hy'
    · exact .inl (by linarith)
    · exact .inr (by linarith)
  set b₀ := longitudeGerm q hm hl hu
  have hb₀ := isBandGerm_longitudeGerm q hm hl hu
  obtain ⟨hband, hg₀⟩ := exists_isGermOf_of_isBandGerm hb₀
  set L₁ : Canon.FramedLink (𝓡 3) (Canon.standardHandlebodyUnion genera) := ⟨1, _, hband⟩
  obtain ⟨b, hb⟩ := exists_isGermOf (L := K) fun _ _ => BoundarylessManifold.isInteriorPoint
  obtain ⟨δ₂, hδ₂, hs₂⟩ := exists_pos_forall_bandSet_thinBand_subset
    (fun i => (hb.1.1 i).continuous) hb.1.2.1 hU₂
    (fun i s => hKU (by rw [hb.core]; exact K.proj_band_mem_image i s))
  have hcore : ∀ (i : Fin 1) (s : ℝ), (b₀ i (s, 0)).1 2 = h := fun i s => by
    simp [b₀, longitudeGerm, longitudePoint]
  have hd : Disjoint L₁.image K.image := disjoint_left.2 fun x hx hxK => by
    obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_image.1 hx
    have e : (L₁.band i t).proj = b₀ i (t, 0) := (hg₀.core i t).symm
    rcases hKU hxK with hz | hz <;> rw [e, hcore] at hz <;> linarith
  obtain ⟨ε, hε, hfamu⟩ := exists_pos_forall_isBandFamily (hg₀.union hb hd).1
  obtain ⟨εC, hεC, hfamc⟩ := exists_pos_forall_isBandFamily hb₀
  obtain ⟨εV, hεV, hfamv⟩ := exists_pos_forall_isBandFamily hb.1
  set η := min (min (min ε δ₂) (min εC εV)) m with hη
  have hη0 : 0 < η := lt_min (lt_min (lt_min hε hδ₂) (lt_min hεC hεV)) hm
  have hη1 : η ≤ min ε δ₂ := (min_le_left _ _).trans (min_le_left _ _)
  have hη2 : η ≤ min εC εV := (min_le_left _ _).trans (min_le_right _ _)
  have hfam : IsBandFamily (𝓡 3) (Fin.append (thinBand η b₀) (thinBand η b)) :=
    thinBand_append η b₀ b ▸ hfamu η hη0 (hη1.trans (min_le_left _ _))
  have hfamC : IsBandFamily (𝓡 3) (thinBand η b₀) := hfamc η hη0 (hη2.trans (min_le_left _ _))
  have hfamV : IsBandFamily (𝓡 3) (thinBand η b) := hfamv η hη0 (hη2.trans (min_le_right _ _))
  have hr : η / m ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
    have : η / m ≤ 1 := (div_le_one hm).2 (min_le_right _ _)
    constructor <;> linarith [div_pos hη0 hm, Real.two_le_pi]
  set w := m * Real.sin (η / m) with hw
  have hwm : w ≤ m := by simpa using mul_le_mul_of_nonneg_left (Real.sin_le_one _) hm.le
  have hw0 : 0 < w := mul_pos hm (Real.sin_pos_of_pos_of_lt_pi (div_pos hη0 hm) (by
    linarith [hr.2, Real.pi_pos]))
  refine ⟨w, hw0, by linarith, by linarith, ⟨bandSet (thinBand η b), _, _, hfamV, rfl⟩,
    ⟨bandSet (thinBand η b₀), _, _, hfamC, rfl⟩,
    ⟨bandSet (Fin.append (thinBand η b₀) (thinBand η b)), _, _, hfam, rfl⟩,
    L₁.union K hd, ?_, ?_, ?_, bandSet_append _ _, ?_, ?_⟩
  · exact (linkClass_eq_germClass hb).trans (germClass_eq hb.1 hη0 hfamV _ rfl)
  · ext x
    constructor
    · rintro ⟨i, s, t, ht, rfl⟩
      have hsin : |Real.sin (η * t / m)| ≤ Real.sin (η / m) := by
        have hle : |η * t / m| ≤ η / m := by
          rw [abs_div, abs_mul, abs_of_pos hη0, abs_of_pos hm]
          exact div_le_div_of_nonneg_right (mul_le_of_le_one_right hη0.le ht) hm.le
        obtain ⟨l1, l2⟩ := abs_le.1 hle
        refine abs_le.2 ⟨?_, ?_⟩
        · rw [← Real.sin_neg]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hr.2]) (by linarith [hr.2]) l1
        · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [hr.2]) hr.2 l2
      obtain ⟨l1, l2⟩ := abs_le.1 hsin
      have := sn_sq_add_cn_sq s
      refine ⟨?_, ?_⟩
      · simp [thinBand_apply, b₀, longitudeGerm, longitudePoint]
        linear_combination (25 / 16 : ℝ) * this
      · simp only [thinBand_apply, b₀, longitudeGerm, longitudePoint, pt_two, hw, mem_Icc]
        constructor <;> nlinarith
    · rintro ⟨hc, hz1, hz2⟩
      obtain ⟨s, hs, hcs⟩ := exists_sn_cn (S := x.1 1 / (5 / 4))
        (C := (x.1 0 - holeX q.1 q.2) / (5 / 4)) (by field_simp; linarith)
      set r := (x.1 2 - h) / m with hrdef
      have hz : |r| ≤ Real.sin (η / m) := by
        rw [abs_div, abs_of_pos hm, div_le_iff₀ hm]
        exact abs_le.2 ⟨by linarith, by linarith⟩
      have hz' := abs_le.1 hz
      have ha : Real.sin (η / m) ≤ 1 := Real.sin_le_one _
      refine ⟨0, s, Real.arcsin r * m / η, ?_, Subtype.ext (PiLp.ext fun j => ?_)⟩
      · rw [abs_div, abs_mul, abs_of_pos hm, abs_of_pos hη0, div_le_one hη0, ← le_div_iff₀ hm]
        rw [abs_le]
        constructor
        · rw [Real.le_arcsin_iff_sin_le ⟨by linarith [hr.2], by linarith [hr.1]⟩
            ⟨by linarith, by linarith⟩, Real.sin_neg]
          exact hz'.1
        · exact (Real.arcsin_le_iff_le_sin ⟨by linarith, by linarith⟩ hr).2 hz'.2
      · have e : η * (Real.arcsin r * m / η) / m = Real.arcsin r := by field_simp
        fin_cases j
        · simp [thinBand_apply, b₀, longitudeGerm, longitudePoint, hcs, hs]; ring
        · simp [thinBand_apply, b₀, longitudeGerm, longitudePoint, hcs, hs]; ring
        · have hsr : Real.sin (Real.arcsin r) = r :=
            Real.sin_arcsin (by linarith) (by linarith)
          simp [thinBand_apply, b₀, longitudeGerm, longitudePoint, e, hsr]
          rw [hrdef]
          field_simp
          ring
  · intro x hx hxz
    rcases hs₂ η hη0 (hη1.trans (min_le_right _ _)) hx with hz | hz
    · linarith
    · linarith [hxz.2]
  · rw [Canon.FramedLink.support_map, Canon.FramedLink.support_union, image_union,
      Canon.FramedLink.support_map]
    congr 1
    rw [LoopKind.support]
    have hv : ∀ t, tangentMap (𝓡 3) (𝓡 3) (Subtype.val : Canon.standardHandlebodyUnion genera → _)
        (L₁.band 0 t) = (circleShape q.1 q.2 h).band t := fun t => by
      rw [← hg₀.2, ← tangentMap_comp_at _
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
        ((hb₀.1 0).mdifferentiableAt (by simp))]
      obtain ⟨v, -, -, hd'⟩ := mfderiv_longitudeGerm q hm hl hu 0 t
      refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
      · simp [longitudeGerm, longitudePoint, Canon.Skein.LoopShape.band, circleShape, vband,
          Canon.Skein.Closure.lift, tangentMap]
      · show mfderiv _ _ _ _ ((0 : ℝ), (1 : ℝ)) = _
        rw [hd']
        simp [Canon.Skein.LoopShape.band, vband, Canon.Skein.Closure.lift]
        rfl
    ext v
    simp only [Canon.FramedLink.support, mem_iUnion, longitudeKind, tangentMap_id, image_id,
      ← Canon.Skein.LoopShape.range_band, mem_range, mem_image]
    constructor
    · rintro ⟨_, ⟨i, t, rfl⟩, rfl⟩
      obtain rfl : i = (0 : Fin 1) := Subsingleton.elim _ _
      exact ⟨t, (hv t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨_, ⟨(0 : Fin 1), t, rfl⟩, hv t⟩
  · rw [linkClass_eq_germClass (hg₀.union hb hd)]
    refine germClass_eq (hg₀.union hb hd).1 hη0 (thinBand_append η b₀ b ▸ hfam) _ ?_
    exact (congrArg bandSet (thinBand_append η b₀ b)).symm

end Export

end
