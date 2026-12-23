import Canon.CobordismSingularities.Structured.Proofs.Extend.Flatten.Correction.Corner
import Canon.CobordismSingularities.Structured.Proofs.Extend.Reidentify.Automorphism

/-!
# The corrected strata

The correction keeps points and times and is, at every point, a linear bijection of the vectors,
continuous on the stratum; so the values read after it give a stratum on the same doubles, with
the same labels.

## Main results

* `CobordismSingularities.Extend.isFibreAut_correctVec`: the correction is an automorphism.
* `CobordismSingularities.Extend.isBundleStratum_correctedStrata`: the corrected strata.
* `CobordismSingularities.Extend.correctVec_bandVector_of_le_half`: near a deeper wall.
-/

open Bundle Filter Function HigherBord Set Topology

noncomputable section

namespace CobordismSingularities.Extend

variable {n k m l : ℕ} {K : Fin n → ℕ} {X : SingularityShape n k}
  {p : X.toStructured.Tuple m K l} {i₀ : Fin k} {A W : ℝ} {d : ExtSimplex l → ℝ}
  {j : Fin ((i₀ : ℕ) + 1)} {β : Fin m}

variable (p) in
/-- The vectors of a stratum that is corrected. -/
abbrev cornerVectors (j : Fin ((i₀ : ℕ) + 1)) (β : Fin m) : Set (FamilyVector n l) :=
  Prod.fst '' p.strata (j.castLE (Nat.succ_le_succ i₀.isLt.le)) β

/-- Away from the bands the correction is the identity. -/
theorem correctVec_of_not_exists {v : FamilyVector n l}
    (h : ¬∃ i, i₀ < i ∧ v.1.1 (radialCoord k i) < A) : correctVec p i₀ A W d j β v = v :=
  dif_neg h

/-- **A vector in the band of a deeper wall and its correction.** -/
theorem exists_reading (h : IsCorrectable p i₀ A W d) {y : FamilyVector n l}
    (hy : y ∈ cornerVectors p j β) {i : Fin k} (hi : i₀ < i)
    (hlt : y.1.1 (radialCoord k i) < A) :
    ∃ q ∈ wallSource p i (j.castLE (Nat.succ_le_succ hi.le)) β, ∃ a b s : ℝ,
      0 ≤ a ∧ a < A ∧ a = y.1.1 (radialCoord k i) ∧ q.1.1.2 = y.1.2 ∧ 0 < s ∧
      s = correctScale i₀ A W (d y.1.2.2) y.1.1 (q.2.1 (radialCoord i i₀)) ∧
      y = bandVector p i (j.castLE (Nat.succ_le_succ hi.le)) β q a b ∧
      (q.1, correctLink (radialCoord i i₀) s q.2) ∈
        wallSource p i (j.castLE (Nat.succ_le_succ hi.le)) β ∧
      correctVec p i₀ A W d j β y = bandVector p i (j.castLE (Nat.succ_le_succ hi.le)) β
        (q.1, correctLink (radialCoord i i₀) s q.2) a b := by
  obtain ⟨z, hz, rfl⟩ := hy
  obtain ⟨zS, -, zE, -, a, b, hq, ha, hra, -, -, he⟩ := exists_bandVector
    (j := j.castLE (Nat.succ_le_succ hi.le)) (h.flat.collared i hi _ β) hz hlt
  have ht : zS.1.1.2 = z.1.1.2 := by rw [he]; rfl
  refine ⟨_, hq, a, b, _, ha, hra.trans_lt hlt, hra, ht, ?_, rfl, he, ?_, ?_⟩
  · exact correctScale_pos h.depth.pos (h.depth.mem _).1
  · exact correct_mem_wallSource h hi hq fun h4 => h.scale_eq_one _ _ _ h4
  · conv_lhs => rw [he]
    rw [correctVec_bandVector h hi hq ha (hra.trans_lt hlt) b, ← he,
      show zS.1.1.2.2 = z.1.1.2.2 from congrArg Prod.snd ht]

/-- The correction keeps the point, the time and the component in the times. -/
theorem correctVec_fst (h : IsCorrectable p i₀ A W d) {y : FamilyVector n l}
    (hy : y ∈ cornerVectors p j β) :
    (correctVec p i₀ A W d j β y).1 = y.1 ∧ (correctVec p i₀ A W d j β y).2.2 = y.2.2 := by
  by_cases hex : ∃ i, i₀ < i ∧ y.1.1 (radialCoord k i) < A
  · obtain ⟨i, hi, hlt⟩ := hex
    obtain ⟨q, hq, a, b, s, -, -, -, -, -, -, he, hq', hC⟩ := exists_reading h hy hi hlt
    rw [hC, he]
    exact ⟨bandVector_fst_eq hq' hq rfl rfl, rfl⟩
  · rw [correctVec_of_not_exists hex]
    exact ⟨rfl, rfl⟩

/-- The corrected vectors are vectors of the stratum. -/
theorem correctVec_mem (h : IsCorrectable p i₀ A W d) {y : FamilyVector n l}
    (hy : y ∈ cornerVectors p j β) : correctVec p i₀ A W d j β y ∈ cornerVectors p j β := by
  by_cases hex : ∃ i, i₀ < i ∧ y.1.1 (radialCoord k i) < A
  · obtain ⟨i, hi, hlt⟩ := hex
    obtain ⟨q, hq, a, b, s, ha, ha1, -, -, -, -, -, hq', hC⟩ := exists_reading h hy hi hlt
    obtain ⟨v, hv⟩ := exists_mem_strata_bandVector (h.regular i _)
      (h.flat.collared i hi (j.castLE (Nat.succ_le_succ hi.le)) β) hq' ha ha1 b
    rw [hC]
    exact ⟨_, hv, rfl⟩
  · rwa [correctVec_of_not_exists hex]

/-- The correction is linear at every point. -/
theorem correctVec_smul_add (h : IsCorrectable p i₀ A W d) {y y' : FamilyVector n l}
    (hy : y ∈ cornerVectors p j β) (hy' : y' ∈ cornerVectors p j β) (he : y.1 = y'.1)
    (c c' : ℝ) :
    (correctVec p i₀ A W d j β (y.1, c • y.2 + c' • y'.2)).2 =
      c • (correctVec p i₀ A W d j β y).2 + c' • (correctVec p i₀ A W d j β y').2 := by
  by_cases hex : ∃ i, i₀ < i ∧ y.1.1 (radialCoord k i) < A
  · obtain ⟨i, hi, hlt⟩ := hex
    obtain ⟨q, hq, a, b, s, ha, ha1, hra, hqt, -, hs, hyq, hq', hC⟩ := exists_reading h hy hi hlt
    obtain ⟨q₂, hq₂, a₂, b₂, s₂, -, -, hra₂, -, -, hs₂, hyq₂, hq₂', hC₂⟩ :=
      exists_reading h hy' hi (he ▸ hlt)
    have hreg := h.regular i (j.castLE (Nat.succ_le_succ hi.le))
    obtain rfl : a₂ = a := by rw [hra, hra₂, he]
    obtain ⟨h1, h2⟩ := eq_of_bandVector_fst_eq hreg hq hq₂ (by rw [← hyq, ← hyq₂]; exact he)
    obtain rfl : s₂ = s := by rw [hs, hs₂, he, h2]
    obtain ⟨hq₃, he₃⟩ := bandVector_smul_add (a := a₂) (b := b) (b' := b₂) hreg hq hq₂ h1 h2 c c'
    rw [← hyq, ← hyq₂] at he₃
    have he₃' := bandVector_smul_add (a := a₂) (b := b) (b' := b₂) hreg hq' hq₂' h1
      (show _ = _ from h2) c c'
    rw [hC, hC₂, ← he₃, correctVec_bandVector h hi hq₃ ha ha1, he₃]
    refine Eq.trans ?_ (congrArg Prod.snd he₃'.2)
    refine congrArg (fun e : PointVector => (bandVector p i (j.castLE (Nat.succ_le_succ hi.le)) β
      ((q.1.1, c • q.1.2 + c' • q₂.1.2), e) a₂ (c * b + c' * b₂)).2) (Prod.ext rfl ?_)
    have hd : d q.1.1.2.2 = d y.1.2.2 := by rw [hqt]
    dsimp only
    rw [hd, ← hs, correctLink_smul_add]
    rw [show (q.2.1, q₂.2.2) = q₂.2 from Prod.ext h2 rfl]
  · rw [correctVec_of_not_exists (v := (y.1, c • y.2 + c' • y'.2)) hex,
      correctVec_of_not_exists hex, correctVec_of_not_exists (v := y') (he ▸ hex)]

/-- The correction permutes the vectors of the stratum. -/
theorem bijOn_correctVec (h : IsCorrectable p i₀ A W d) :
    BijOn (correctVec p i₀ A W d j β) (cornerVectors p j β) (cornerVectors p j β) := by
  refine ⟨fun y hy => correctVec_mem h hy, fun y hy y' hy' he => ?_, fun y hy => ?_⟩
  · have hpt : y.1 = y'.1 :=
      (correctVec_fst h hy).1.symm.trans ((congrArg Prod.fst he).trans (correctVec_fst h hy').1)
    by_cases hex : ∃ i, i₀ < i ∧ y.1.1 (radialCoord k i) < A
    · obtain ⟨i, hi, hlt⟩ := hex
      obtain ⟨q, hq, a, b, s, -, -, -, -, hs0, hs, hyq, hq', hC⟩ := exists_reading h hy hi hlt
      obtain ⟨q₂, hq₂, a₂, b₂, s₂, -, -, -, -, -, hs₂, hyq₂, hq₂', hC₂⟩ :=
        exists_reading h hy' hi (hpt ▸ hlt)
      obtain ⟨-, h2⟩ := eq_of_bandVector_fst_eq (h.regular i _) hq hq₂
        (by rw [← hyq, ← hyq₂]; exact hpt)
      obtain rfl : s₂ = s := by rw [hs, hs₂, hpt, h2]
      rw [hC, hC₂] at he
      have hb : b = b₂ := (bandVector_radial _ _ _).2.symm.trans
        ((congrArg (fun v : FamilyVector n l => v.2.1 _) he).trans (bandVector_radial _ _ _).2)
      have ha : a = a₂ := (bandVector_radial _ _ _).1.symm.trans
        ((congrArg (fun v : FamilyVector n l => v.1.1 _) he).trans (bandVector_radial _ _ _).1)
      have hsrc := congrArg (bandSource p i (j.castLE (Nat.succ_le_succ hi.le)) β) he
      rw [bandSource_bandVector hq', bandSource_bandVector hq₂', Prod.mk.injEq] at hsrc
      have h3 := congrArg (correctLink (radialCoord i i₀) s₂⁻¹) hsrc.2
      rw [correctLink_correctLink, correctLink_correctLink, inv_mul_cancel₀ hs0.ne',
        correctLink_one, correctLink_one] at h3
      rw [hyq, hyq₂, ha, hb, show q = q₂ from Prod.ext hsrc.1 h3]
    · rwa [correctVec_of_not_exists hex, correctVec_of_not_exists (v := y') (hpt ▸ hex)] at he
  · by_cases hex : ∃ i, i₀ < i ∧ y.1.1 (radialCoord k i) < A
    · obtain ⟨i, hi, hlt⟩ := hex
      obtain ⟨q, hq, a, b, s, ha, ha1, -, hqt, hs0, hs, hyq, -, -⟩ := exists_reading h hy hi hlt
      have hq' : (q.1, correctLink (radialCoord i i₀) s⁻¹ q.2) ∈
          wallSource p i (j.castLE (Nat.succ_le_succ hi.le)) β :=
        correct_mem_wallSource h hi hq fun h4 => by rw [hs, h.scale_eq_one _ _ _ h4, inv_one]
      obtain ⟨v, hv⟩ := exists_mem_strata_bandVector (h.regular i _)
        (h.flat.collared i hi (j.castLE (Nat.succ_le_succ hi.le)) β) hq' ha ha1 b
      refine ⟨_, ⟨_, hv, rfl⟩, ?_⟩
      rw [correctVec_bandVector h hi hq' ha ha1 b]
      have hpt : (bandVector p i (j.castLE (Nat.succ_le_succ hi.le)) β
          (q.1, correctLink (radialCoord i i₀) s⁻¹ q.2) a b).1 = y.1 := by
        rw [hyq]
        exact bandVector_fst_eq hq' hq rfl rfl
      have hd : d q.1.1.2.2 = d y.1.2.2 := by rw [hqt]
      dsimp only at hpt ⊢
      rw [show (correctLink (radialCoord i i₀) s⁻¹ q.2).1 = q.2.1 from rfl, hd, hpt, ← hs,
        correctLink_correctLink, mul_inv_cancel₀ hs0.ne', correctLink_one, hyq]
    · exact ⟨y, hy, correctVec_of_not_exists hex⟩

/-- A depth is continuous. -/
theorem IsPushDepth.continuous (hd : IsPushDepth W d) : Continuous d := by
  obtain ⟨τ, hτ, hdτ⟩ := hd.exists_smooth
  exact (hτ.continuous.comp continuous_subtype_val).congr fun s => (hdτ s).symm

/-- Where all deeper radial coordinates are three quarters of the width or more the correction
is the identity. -/
theorem correctVec_eq_self_of_ge (h : IsCorrectable p i₀ A W d) {y : FamilyVector n l}
    (hy : y ∈ cornerVectors p j β)
    (hge : ∀ i, i₀ < i → 3 * A / 4 ≤ y.1.1 (radialCoord k i)) :
    correctVec p i₀ A W d j β y = y := by
  by_cases hex : ∃ i, i₀ < i ∧ y.1.1 (radialCoord k i) < A
  · obtain ⟨i, hi, hlt⟩ := hex
    obtain ⟨q, hq, a, b, s, -, -, -, -, -, hs, he, -, hC⟩ := exists_reading h hy hi hlt
    rw [hC, hs, correctScale_of_ge h.flat.pos hge, correctLink_one, ← he]
  · exact correctVec_of_not_exists hex

/-- Setting a coordinate is continuous. -/
theorem continuous_setCoord (r : ℕ) :
    Continuous fun x : (ℝ × ℝ) × FamilyVector n l => setCoord r x.1.1 x.1.2 x.2 := by
  unfold setCoord
  fun_prop

/-- Setting a coordinate of the wall vectors of sources is continuous. -/
theorem continuousOn_bandVector {Y : StructuredShape n k} {t : Y.Tuple m K l} {i : Fin k}
    {jj : Fin ((i : ℕ) + 1)} {S : Set (FamilyVector n l)}
    {e : FamilyVector n l → FamilyVector n l × PointVector} (he : ContinuousOn e S)
    (hS : MapsTo e S (wallSource t i jj β)) :
    ContinuousOn (fun y => bandVector t i jj β (e y) (y.1.1 (radialCoord k i))
      (y.2.1 (radialCoord k i))) S := by
  have hw : ContinuousOn (fun y => wallFun t i jj β (e y)) S := continuousOn_wallFun.comp he hS
  have himg : ContinuousOn (fun y => wallImage t i jj β (e y)) S :=
    (hw.fst.prodMk he.fst.fst.snd).prodMk (hw.snd.prodMk he.fst.snd.snd)
  have hr : Continuous fun y : FamilyVector n l =>
      (y.1.1 (radialCoord k i), y.2.1 (radialCoord k i)) :=
    ((continuous_apply _).comp (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_apply _).comp (continuous_fst.comp continuous_snd))
  exact (continuous_setCoord (radialCoord k i)).comp_continuousOn
    (hr.continuousOn.prodMk himg)

/-- In the band of a deeper wall the correction is continuous. -/
theorem continuousOn_correctVec_band (h : IsCorrectable p i₀ A W d) {i : Fin k} (hi : i₀ < i) :
    ContinuousOn (correctVec p i₀ A W d j β)
      (cornerVectors p j β ∩ {y | y.1.1 (radialCoord k i) < A}) := by
  have : DiscreteTopology (X.toStructured.bundle i.succ).Base :=
    inferInstanceAs (DiscreteTopology (WithDiscreteTopology _))
  obtain ⟨g, hg, hgq⟩ := exists_continuousOn_leftInverse (p := p) (β := β)
    (h.regular i (j.castLE (Nat.succ_le_succ hi.le)))
  let G : FamilyVector n l → FamilyVector n l × PointVector := fun y =>
    g (setCoord (radialCoord k i) 0 0 y)
  have hread : ∀ y ∈ cornerVectors p j β ∩ {y | y.1.1 (radialCoord k i) < A},
      setCoord (radialCoord k i) 0 0 y ∈
        wallVectors p i (j.castLE (Nat.succ_le_succ hi.le)) β ∧
      ((G y).1, correctLink (radialCoord i i₀)
          (correctScale i₀ A W (d y.1.2.2) y.1.1 ((G y).2.1 (radialCoord i i₀))) (G y).2) ∈
        wallSource p i (j.castLE (Nat.succ_le_succ hi.le)) β ∧
      correctVec p i₀ A W d j β y = bandVector p i (j.castLE (Nat.succ_le_succ hi.le)) β
        ((G y).1, correctLink (radialCoord i i₀)
          (correctScale i₀ A W (d y.1.2.2) y.1.1 ((G y).2.1 (radialCoord i i₀))) (G y).2)
        (y.1.1 (radialCoord k i)) (y.2.1 (radialCoord k i)) := by
    intro y hy
    obtain ⟨q, hq, a, b, s', -, -, hra, -, -, hs', hyq, hq', hC⟩ := exists_reading h hy.1 hi hy.2
    have hset : setCoord (radialCoord k i) 0 0 y =
        wallImage p i (j.castLE (Nat.succ_le_succ hi.le)) β q := by
      rw [hyq]
      exact (setCoord_bandVector ..).trans (bandVector_zero hq)
    have hrb : b = y.2.1 (radialCoord k i) := by rw [hyq]; exact (bandVector_radial _ _ _).2.symm
    have hGy : G y = q := (congrArg g hset).trans (hgq q hq)
    rw [hGy, ← hs', ← hra, ← hrb, hset, ← wallImage_image (h.regular i _)]
    exact ⟨mem_image_of_mem _ hq, hq', hC⟩
  have hG : ContinuousOn G (cornerVectors p j β ∩ {y | y.1.1 (radialCoord k i) < A}) :=
    hg.comp ((continuous_setCoord (radialCoord k i)).comp
      (Continuous.prodMk_right ((0 : ℝ), (0 : ℝ)))).continuousOn fun y hy => (hread y hy).1
  have hlink : Continuous fun x : ℝ × PointVector =>
      correctLink (radialCoord i i₀) x.1 x.2 := by
    unfold correctLink
    fun_prop
  have hs := (continuousOn_correctScale i₀ A h.depth.pos).comp
    ((h.depth.continuous.comp (continuous_snd.comp (continuous_snd.comp
      continuous_fst))).continuousOn.prodMk
      ((continuous_fst.comp continuous_fst).continuousOn.prodMk
        ((continuous_apply (radialCoord i i₀)).comp_continuousOn hG.snd.fst)))
    fun y _ => (h.depth.mem y.1.2.2).1
  refine (continuousOn_bandVector (hG.fst.prodMk (hlink.comp_continuousOn (hs.prodMk hG.snd)))
    fun y hy => (hread y hy).2.1).congr fun y hy => (hread y hy).2.2

/-- The correction is continuous on the stratum. -/
theorem continuousOn_correctVec (h : IsCorrectable p i₀ A W d) :
    ContinuousOn (correctVec p i₀ A W d j β) (cornerVectors p j β) := by
  intro y₀ hy₀
  have hco : ∀ r : ℕ, Continuous fun y : FamilyVector n l => y.1.1 r := fun r =>
    (continuous_apply r).comp (continuous_fst.comp continuous_fst)
  by_cases hex : ∃ i, i₀ < i ∧ y₀.1.1 (radialCoord k i) < A
  · obtain ⟨i, hi, hlt⟩ := hex
    exact (continuousWithinAt_inter
      ((isOpen_lt (hco _) continuous_const).mem_nhds hlt)).1
        (continuousOn_correctVec_band h hi y₀ ⟨hy₀, hlt⟩)
  · simp only [not_exists, not_and, not_lt] at hex
    have hA := h.flat.pos
    have hev : ∀ᶠ y in 𝓝[cornerVectors p j β] y₀,
        correctVec p i₀ A W d j β y = id y := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds
        ((isOpen_iInter_of_finite fun i : {i : Fin k // i₀ < i} =>
          isOpen_lt continuous_const (hco (radialCoord k i))).mem_nhds
            (show y₀ ∈ ⋂ i : {i : Fin k // i₀ < i}, {y | 3 * A / 4 < y.1.1 (radialCoord k i)} from
              mem_iInter.2 fun i => lt_of_lt_of_le (by linarith) (hex i i.2)))] with y hy hy'
      exact correctVec_eq_self_of_ge h hy fun i hi => (mem_iInter.1 hy' ⟨i, hi⟩).le
    exact continuousWithinAt_id.congr_of_eventuallyEq hev
      (correctVec_eq_self_of_ge h hy₀ fun i hi => le_trans (by linarith) (hex i hi))

/-- **The correction is an automorphism of the vectors of the stratum.** -/
theorem isFibreAut_correctVec (h : IsCorrectable p i₀ A W d) :
    IsFibreAut (cornerVectors p j β) (correctVec p i₀ A W d j β) where
  bijOn := bijOn_correctVec h
  time y hy := ⟨congrArg Prod.snd (correctVec_fst h hy).1, (correctVec_fst h hy).2⟩
  fst_eq y hy y' hy' he := by rw [(correctVec_fst h hy).1, (correctVec_fst h hy').1, he]
  linear y hy y' hy' he := correctVec_smul_add h hy hy' he
  continuousOn := continuousOn_correctVec h

/-- **The corrected strata are strata.** -/
theorem isBundleStratum_correctedStrata (h : IsCorrectable p i₀ A W d)
    (j : Fin ((i₀ : ℕ) + 1)) :
    IsBundleStratum (k - (j : ℕ)) p.intervals fun β => correctedStrata p i₀ A W d j β :=
  IsFibreAut.isBundleStratum (p.2.1 (j.castLE (Nat.succ_le_succ i₀.isLt.le)))
    (fun _ => isFibreAut_correctVec h) fun _ _ => Iff.rfl

/-- The corrected stratum has the vectors of the stratum. -/
theorem image_fst_correctedStrata (h : IsCorrectable p i₀ A W d) :
    Prod.fst '' correctedStrata p i₀ A W d j β = cornerVectors p j β := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact hz.1
  · intro hy
    obtain ⟨z, hz, he⟩ := correctVec_mem h hy
    exact ⟨(y, z.2), ⟨hy, show (correctVec p i₀ A W d j β y, z.2) ∈ _ by rw [← he]; exact hz⟩,
      rfl⟩

/-- The correction keeps the labels. -/
theorem proj_eq_of_mem_correctedStrata (h : IsCorrectable p i₀ A W d)
    {z z' : X.toStructured.Graph (j.castLE (Nat.succ_le_succ i₀.isLt.le)) l}
    (hz : z ∈ correctedStrata p i₀ A W d j β)
    (hz' : z' ∈ p.strata (j.castLE (Nat.succ_le_succ i₀.isLt.le)) β) (he : z.1.1 = z'.1.1) :
    z.2.proj = z'.2.proj :=
  (proj_eq (p.2.1 _) β (z := (correctVec p i₀ A W d j β z.1, z.2)) hz.2 hz'
    ((correctVec_fst h hz.1).1.trans he) :)

/-- **Near a deeper wall the correction divides by the rate.** -/
theorem correctVec_bandVector_of_le_half (h : IsCorrectable p i₀ A W d) {i : Fin k} (hi : i₀ < i)
    {q : FamilyVector n l × PointVector}
    (hq : q ∈ wallSource p i (j.castLE (Nat.succ_le_succ hi.le)) β) {a : ℝ} (ha : 0 ≤ a)
    (ha1 : a ≤ A / 2) (b : ℝ) :
    correctVec p i₀ A W d j β (bandVector p i (j.castLE (Nat.succ_le_succ hi.le)) β q a b) =
      bandVector p i (j.castLE (Nat.succ_le_succ hi.le)) β
        (q.1, correctLink (radialCoord i i₀)
          (pushRate W (d q.1.1.2.2) (pushInv W (d q.1.1.2.2) (q.2.1 (radialCoord i i₀))))⁻¹ q.2)
        a b := by
  have := h.flat.pos
  rw [correctVec_bandVector h hi hq ha (by linarith) b,
    correctScale_of_le_half h.flat.pos hi ((bandVector_radial _ _ _).1.trans_le ha1)]

/-- At depth zero the correction is the identity. -/
theorem correctVec_of_depth_eq_zero (h : IsCorrectable p i₀ A W d) (hd : ∀ s, d s = 0)
    {y : FamilyVector n l} (hy : y ∈ cornerVectors p j β) :
    correctVec p i₀ A W d j β y = y := by
  by_cases hex : ∃ i, i₀ < i ∧ y.1.1 (radialCoord k i) < A
  · obtain ⟨i, hi, hlt⟩ := hex
    obtain ⟨q, hq, a, b, s, -, -, -, -, -, hs, he, -, hC⟩ := exists_reading h hy hi hlt
    rw [hC, hs, hd, correctScale_of_depth_eq_zero, correctLink_one, ← he]
  · exact correctVec_of_not_exists hex

/-- At depth zero nothing changes. -/
theorem correctedStrata_of_depth_eq_zero (h : IsCorrectable p i₀ A W d) (hd : ∀ s, d s = 0) :
    correctedStrata p i₀ A W d j β = p.strata (j.castLE (Nat.succ_le_succ i₀.isLt.le)) β := by
  ext z
  refine ⟨fun hz => ?_, fun hz => ⟨⟨z, hz, rfl⟩, ?_⟩⟩
  · simpa only [correctVec_of_depth_eq_zero h hd hz.1] using hz.2
  · rw [correctVec_of_depth_eq_zero h hd ⟨z, hz, rfl⟩]
    exact hz

end CobordismSingularities.Extend
