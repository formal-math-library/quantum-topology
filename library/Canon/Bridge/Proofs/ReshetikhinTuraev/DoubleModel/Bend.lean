/-
The standard double as a set of pairs of complex numbers.
-/
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.BendProfile
import Canon.Bridge.Proofs.ReshetikhinTuraev.DoubleModel.ModelTube

/-!
# The standard double is the set where the profile is the square of the height

The first copy of the handlebody goes to the points of positive height and the second to those of
negative height; along the seam the height is bent smoothly.  The map has a smooth inverse.

## Main definitions

* `Canon.DoubleModel.bendMap`, `Canon.DoubleModel.unbend`.

## Main results

* `Canon.DoubleModel.bendMap_mem`, `Canon.DoubleModel.unbend_bendMap`,
  `Canon.DoubleModel.bendMap_unbend`;
* `Canon.DoubleModel.contMDiff_bendMap`, `Canon.DoubleModel.contMDiffWithinAt_unbend`.
-/

noncomputable section

open Set Function Filter Topology Complex
open scoped Manifold ContDiff

namespace Canon.DoubleModel

open Canon.Manifold HandlebodyProfile RegularFunction StandardCollar

variable {g : ℕ}

/-- A point of space and a height as a pair of complex numbers. -/
def pairPoint (p : EuclideanSpace ℝ (Fin 3) × ℝ) : ℂ × ℂ := (⟨p.1 0, p.1 1⟩, ⟨p.1 2, p.2⟩)

/-- The point of space under a pair of complex numbers. -/
def pairSpace (p : ℂ × ℂ) : EuclideanSpace ℝ (Fin 3) := !₂[p.1.re, p.1.im, p.2.re]

theorem pairSpace_pairPoint (p : EuclideanSpace ℝ (Fin 3) × ℝ) : pairSpace (pairPoint p) = p.1 := by
  ext i; fin_cases i <;> rfl

theorem pairPoint_pairSpace (p : ℂ × ℂ) : pairPoint (pairSpace p, p.2.im) = p :=
  Prod.ext (Complex.ext rfl rfl) (Complex.ext rfl rfl)

theorem conj_pairPoint (q : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    ((pairPoint (q, t)).1, (starRingEnd ℂ) (pairPoint (q, t)).2) = pairPoint (q, -t) :=
  Prod.ext rfl (Complex.ext (by simp [pairPoint]) (by simp [pairPoint]))

theorem contDiff_pairPoint : ContDiff ℝ ∞ pairPoint := by
  have h : ∀ i : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) × ℝ => p.1 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_fst
  have e : pairPoint = fun p : EuclideanSpace ℝ (Fin 3) × ℝ =>
      (((p.1 0 : ℝ) : ℂ) + ((p.1 1 : ℝ) : ℂ) * I, ((p.1 2 : ℝ) : ℂ) + (p.2 : ℂ) * I) :=
    funext fun p => Prod.ext (Complex.ext (by simp [pairPoint]) (by simp [pairPoint]))
      (Complex.ext (by simp [pairPoint]) (by simp [pairPoint]))
  rw [e]
  exact ((ofRealCLM.contDiff.comp (h 0)).add ((ofRealCLM.contDiff.comp (h 1)).mul
    contDiff_const)).prodMk ((ofRealCLM.contDiff.comp (h 2)).add
      ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const))

theorem contDiff_pairSpace : ContDiff ℝ ∞ pairSpace := by
  refine contDiff_euclidean.2 fun i => ?_
  fin_cases i <;> simp [pairSpace]
  exacts [reCLM.contDiff.comp contDiff_fst, imCLM.contDiff.comp contDiff_fst,
    reCLM.contDiff.comp contDiff_snd]

/-- The double is where the rounded profile is the square of the height. -/
theorem mem_modelSet_iff {p : ℂ × ℂ} :
    p ∈ modelSet g ↔ rounded g (pairSpace p) = p.2.im ^ 2 := by
  show planeProfile g p.1 = normSq p.2 ↔ _
  rw [rounded, profile_eq_planeProfile, normSq_apply,
    show (⟨pairSpace p 0, pairSpace p 1⟩ : ℂ) = p.1 from rfl,
    show pairSpace p 2 = p.2.re from rfl]
  constructor <;> intro h <;> linarith

theorem pairPoint_mem_modelSet {q : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (h : rounded g q = t ^ 2) : pairPoint (q, t) ∈ modelSet g := by
  rw [mem_modelSet_iff, pairSpace_pairPoint]
  exact h

variable (g)

/-- The point of space and the height over a point of the seam. -/
def bendPoint (p : Surface g × ℝ) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  (normalMap g (sink g (p.1, bendHeight g p.2 ^ 2)), bendHeight g p.2)

theorem rounded_bendPoint (p : Surface g × ℝ) :
    rounded g (bendPoint g p).1 = bendHeight g p.2 ^ 2 :=
  congrArg Prod.snd (sink_spec_of_mem_Ico (p := (p.1, _)) (sq_bendHeight_mem g p.2)).2

theorem contMDiff_bendPoint :
    ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) ∞ (bendPoint g) := fun p => by
  have hv : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ fun p : Surface g × ℝ => bendHeight g p.2 :=
    (contDiff_bendHeight g).contMDiff.comp contMDiff_snd
  have h2 : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞
      fun p : Surface g × ℝ => (p.1, bendHeight g p.2 ^ 2) :=
    contMDiff_fst.prodMk (((contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2).contMDiff.comp hv)
  exact ((contMDiff_normalMap g _).comp p
    ((contMDiffAt_sink_of_mem_Ico (p := (p.1, bendHeight g p.2 ^ 2))
      (sq_bendHeight_mem g p.2)).comp p (h2 p))).prodMk_space (hv p)

theorem bendPoint_of_two_le {p : Surface g × ℝ} (h : 2 ≤ p.2) :
    bendPoint g p = (spaceCollar g p, √(rounded g (spaceCollar g p))) := by
  rw [rounded_spaceCollar, bendPoint, bendHeight_of_two_le g h,
    Real.sq_sqrt (collarLevel_mem g p.2).1.le]
  rfl

open Classical in
/-- The point of space and the height of a point of the upper copy. -/
def upperPoint (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) × ℝ :=
  if rounded g q < StandardCollar.level g then bendPoint g (invFun (spaceCollar g) q)
  else (q, √(rounded g q))

theorem upperPoint_spaceCollar (p : Surface g × ℝ) :
    upperPoint g (spaceCollar g p) = bendPoint g p := by
  rw [upperPoint, if_pos (by rw [rounded_spaceCollar]; exact (collarLevel_mem g p.2).2),
    leftInverse_invFun (injective_spaceCollar g) p]

theorem upperPoint_of_lt {q : EuclideanSpace ℝ (Fin 3)} (h : collarLevel g 2 < rounded g q) :
    upperPoint g q = (q, √(rounded g q)) := by
  rw [upperPoint]
  split_ifs with h'
  · obtain ⟨p, rfl⟩ := exists_spaceCollar_eq g ((collarLevel_mem g 2).1.trans h) h'
    rw [leftInverse_invFun (injective_spaceCollar g) p]
    rw [rounded_spaceCollar] at h
    exact bendPoint_of_two_le g ((strictMono_collarLevel g).lt_iff_lt.1 h).le
  · rfl

theorem contMDiffAt_upperPoint {q : EuclideanSpace ℝ (Fin 3)} (h : 0 < rounded g q) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) ∞ (upperPoint g) q := by
  rcases lt_or_ge (rounded g q) (StandardCollar.level g) with hlt | hge
  · obtain ⟨p, rfl⟩ := exists_spaceCollar_eq g h hlt
    have hl := isLocalDiffeomorph_spaceCollar g p
    refine ((contMDiff_bendPoint g _).comp (spaceCollar g p)
      hl.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source] with y hy
    conv_lhs => rw [← hl.localInverse_right_inv hy]
    exact upperPoint_spaceCollar g _
  · have hs : ContMDiffAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ) ∞
        (fun q => (q, √(rounded g q))) q :=
      (contDiffAt_id.prodMk ((contDiff_rounded g).contDiffAt.sqrt h.ne')).contMDiffAt
    refine hs.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const (contDiff_rounded g).continuous).mem_nhds
      (show collarLevel g 2 < rounded g q from (collarLevel_mem g 2).2.trans_le hge)] with y hy
    exact upperPoint_of_lt g hy

/-- The gluing datum of the standard double. -/
abbrev doubleGluing := (standardFilling g).gluing (standardFilling g).reverse

/-- The first copy of the handlebody in the double. -/
abbrev upperCopy (z : (handlebodyDomain g).Space) : (doubleGluing g).Space :=
  (doubleGluing g).inl z

/-- The second copy of the handlebody in the double. -/
abbrev lowerCopy (z : (handlebodyDomain g).Space) : (doubleGluing g).Space :=
  (doubleGluing g).inr z

/-- The double in pairs of complex numbers. -/
def bendMap : (doubleGluing g).Space → ℂ × ℂ :=
  (doubleGluing g).desc
    (fun z => pairPoint (upperPoint g ((handlebodyDomain g).val z)))
    (fun z => ((pairPoint (upperPoint g ((handlebodyDomain g).val z))).1,
      (starRingEnd ℂ) (pairPoint (upperPoint g ((handlebodyDomain g).val z))).2))
    fun y => by
      show pairPoint (upperPoint g (spaceCollar g (y, halfLineCoord 0))) =
        ((pairPoint (upperPoint g (spaceCollar g (y, halfLineCoord 0)))).1,
          (starRingEnd ℂ) (pairPoint (upperPoint g (spaceCollar g (y, halfLineCoord 0)))).2)
      rw [halfLineCoord_eq_zero.2 rfl, upperPoint_spaceCollar, bendPoint, conj_pairPoint,
        bendHeight_zero, neg_zero]

theorem bendMap_upperCopy (z : (handlebodyDomain g).Space) :
    bendMap g (upperCopy g z) = pairPoint (upperPoint g ((handlebodyDomain g).val z)) :=
  rfl

theorem bendMap_lowerCopy (z : (handlebodyDomain g).Space) :
    bendMap g (lowerCopy g z) = pairPoint ((upperPoint g ((handlebodyDomain g).val z)).1,
      -(upperPoint g ((handlebodyDomain g).val z)).2) :=
  conj_pairPoint _ _

theorem bendMap_seam (p : (boundarySurface g).carrier × ℝ) :
    bendMap g ((doubleGluing g).seam p) = pairPoint (bendPoint g (p.1, -p.2)) := by
  rcases le_total p.2 0 with h | h
  · rw [CollarGluing.seam_of_nonpos _ h]
    show pairPoint (upperPoint g (spaceCollar g (p.1, halfLineCoord (halfLineMk (-p.2))))) = _
    rw [halfLineCoord_mk, max_eq_left (neg_nonneg.2 h), upperPoint_spaceCollar]
  · rw [CollarGluing.seam_of_nonneg _ h]
    show ((pairPoint (upperPoint g (spaceCollar g (p.1, halfLineCoord (halfLineMk p.2))))).1,
      (starRingEnd ℂ)
        (pairPoint (upperPoint g (spaceCollar g (p.1, halfLineCoord (halfLineMk p.2))))).2) = _
    rw [halfLineCoord_mk, max_eq_left h, upperPoint_spaceCollar]
    simp only [bendPoint, conj_pairPoint, bendHeight_neg, neg_sq]

theorem level_half_le_rounded (z : (handlebodyDomain g).Space) :
    StandardCollar.level g / 2 ≤ rounded g ((handlebodyDomain g).val z) :=
  (handlebodyDomain g).val_mem z

theorem rounded_val_pos (z : (handlebodyDomain g).Space) :
    0 < rounded g ((handlebodyDomain g).val z) :=
  (half_pos (level_spec g).1).trans_le (level_half_le_rounded g z)

theorem contMDiff_bendMap : ContMDiff (collarModel 2) 𝓘(ℝ, ℂ × ℂ) ∞ (bendMap g) := by
  refine (doubleGluing g).contMDiff_iff.2 ⟨fun z _ => ?_, fun z _ => ?_, ?_⟩
  · exact (contDiff_pairPoint.contMDiff _).comp z
      ((contMDiffAt_upperPoint g (rounded_val_pos g z)).comp z
        ((handlebodyDomain g).contMDiff_val z))
  · have hc : ContDiff ℝ ∞ fun p : ℂ × ℂ => (p.1, (starRingEnd ℂ) p.2) :=
      contDiff_fst.prodMk (conjCLE.contDiff.comp contDiff_snd)
    exact ((hc.comp contDiff_pairPoint).contMDiff _).comp z
      ((contMDiffAt_upperPoint g (rounded_val_pos g z)).comp z
        ((handlebodyDomain g).contMDiff_val z))
  · intro p
    refine ((contDiff_pairPoint.contMDiff _).comp p ((contMDiff_bendPoint g _).comp p
      ((contMDiff_fst.prodMk (contDiff_neg.contMDiff.comp contMDiff_snd)) p))).congr_of_eventuallyEq
      (.of_forall fun r => ?_)
    exact bendMap_seam g r

/-- A point of the double is on the seam or deep in one of the two copies. -/
theorem exists_seam_or (p : (doubleGluing g).Space) :
    (∃ r, (doubleGluing g).seam r = p) ∨
      ∃ z, StandardCollar.level g ≤ rounded g ((handlebodyDomain g).val z) ∧
        (upperCopy g z = p ∨ lowerCopy g z = p) := by
  have key : ∀ z : (handlebodyDomain g).Space,
      rounded g ((handlebodyDomain g).val z) < StandardCollar.level g →
      ∃ x h, (handlebodyDomain g).collar (x, h) = z := by
    intro z h
    obtain ⟨⟨x, s⟩, hs⟩ := exists_spaceCollar_eq g (rounded_val_pos g z) h
    have h0 : 0 ≤ s := by
      refine ((handlebodyDomain g).mem_carrier_iff (x, s)).1 ?_
      show spaceCollar g (x, s) ∈ (handlebodyDomain g).carrier
      rw [hs]
      exact (handlebodyDomain g).val_mem z
    refine ⟨x, halfLineMk s, (handlebodyDomain g).val_injective ?_⟩
    show spaceCollar g (x, halfLineCoord (halfLineMk s)) = _
    rw [halfLineCoord_mk, max_eq_left h0, hs]
  rcases (doubleGluing g).exists_inl_or_inr p with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · rcases lt_or_ge (rounded g ((handlebodyDomain g).val z)) (StandardCollar.level g) with h | h
    · obtain ⟨x, s, rfl⟩ := key z h
      exact .inl ⟨_, ((doubleGluing g).inl_collar₁ x s).symm⟩
    · exact .inr ⟨z, h, .inl rfl⟩
  · rcases lt_or_ge (rounded g ((handlebodyDomain g).val z)) (StandardCollar.level g) with h | h
    · obtain ⟨x, s, rfl⟩ := key z h
      exact .inl ⟨_, ((doubleGluing g).inr_collar₂ x s).symm⟩
    · exact .inr ⟨z, h, .inr rfl⟩

theorem bendMap_mem (p : (doubleGluing g).Space) : bendMap g p ∈ modelSet g := by
  rcases exists_seam_or g p with ⟨r, rfl⟩ | ⟨z, hz, rfl | rfl⟩
  · rw [bendMap_seam]
    exact pairPoint_mem_modelSet (rounded_bendPoint g _)
  · rw [bendMap_upperCopy, upperPoint_of_lt g ((collarLevel_mem g 2).2.trans_le hz)]
    exact pairPoint_mem_modelSet (Real.sq_sqrt (rounded_val_pos g z).le).symm
  · rw [bendMap_lowerCopy, upperPoint_of_lt g ((collarLevel_mem g 2).2.trans_le hz)]
    exact pairPoint_mem_modelSet (by rw [neg_sq, Real.sq_sqrt (rounded_val_pos g z).le])

/-- The foot of a point near the surface. -/
def foot (q : EuclideanSpace ℝ (Fin 3)) : Surface g := (invFunOn (normalMap g) (band g) q).1

theorem contMDiffAt_foot {q : EuclideanSpace ℝ (Fin 3)} (h : q ∈ normalMap g '' band g) :
    ContMDiffAt (𝓡 3) (𝓡 2) ∞ (foot g) q := by
  obtain ⟨y, hy, rfl⟩ := h
  exact contMDiffAt_fst.comp _ (map_nhds_and_contMDiffAt_invFunOn (isOpen_band g)
    (contMDiff_normalMap g).contMDiffOn (width_spec g).2.1 hy ((width_spec g).2.2.1 y hy)).2

open Classical in
/-- The inverse of bending. -/
def unbend (p : ℂ × ℂ) : (doubleGluing g).Space :=
  if p.2.im ^ 2 < StandardCollar.level g then
    (doubleGluing g).seam (foot g (pairSpace p), -bendInv g p.2.im)
  else if 0 < p.2.im then upperCopy g ((handlebodyDomain g).retract (pairSpace p))
  else lowerCopy g ((handlebodyDomain g).retract (pairSpace p))

theorem unbend_bendPoint (p : Surface g × ℝ) :
    unbend g (pairPoint (bendPoint g p)) = (doubleGluing g).seam (p.1, -p.2) := by
  have h : (pairPoint (bendPoint g p)).2.im ^ 2 < StandardCollar.level g := sq_bendHeight_lt g p.2
  unfold unbend
  rw [if_pos h, pairSpace_pairPoint]
  refine congrArg _ (Prod.ext ?_ ?_)
  · obtain ⟨hm, he⟩ := sink_spec_of_mem_Ico (p := (p.1, bendHeight g p.2 ^ 2))
      (sq_bendHeight_mem g p.2)
    show (invFunOn (normalMap g) (band g) (normalMap g (sink g _))).1 = p.1
    rw [(width_spec g).2.1.leftInvOn_invFunOn hm]
    exact (congrArg Prod.fst he :)
  · show -bendInv g (bendHeight g p.2) = -p.2
    rw [bendInv_bendHeight]

theorem unbend_pairPoint_of_pos {q : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hL : StandardCollar.level g ≤ t ^ 2) (h : 0 < t) :
    unbend g (pairPoint (q, t)) = upperCopy g ((handlebodyDomain g).retract q) := by
  have h1 : ¬(pairPoint (q, t)).2.im ^ 2 < StandardCollar.level g := hL.not_gt
  have h2 : 0 < (pairPoint (q, t)).2.im := h
  unfold unbend
  rw [if_neg h1, if_pos h2, pairSpace_pairPoint]

theorem unbend_pairPoint_of_neg {q : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hL : StandardCollar.level g ≤ t ^ 2) (h : t < 0) :
    unbend g (pairPoint (q, t)) = lowerCopy g ((handlebodyDomain g).retract q) := by
  have h1 : ¬(pairPoint (q, t)).2.im ^ 2 < StandardCollar.level g := hL.not_gt
  have h2 : ¬0 < (pairPoint (q, t)).2.im := fun h' => lt_asymm h h'
  unfold unbend
  rw [if_neg h1, if_neg h2, pairSpace_pairPoint]

theorem unbend_bendMap (p : (doubleGluing g).Space) : unbend g (bendMap g p) = p := by
  rcases exists_seam_or g p with ⟨r, rfl⟩ | ⟨z, hz, rfl | rfl⟩
  · exact (congrArg (unbend g) (bendMap_seam g r)).trans ((unbend_bendPoint g (r.1, -r.2)).trans
      (congrArg _ (Prod.ext rfl (neg_neg r.2))))
  · rw [bendMap_upperCopy, upperPoint_of_lt g ((collarLevel_mem g 2).2.trans_le hz),
      unbend_pairPoint_of_pos g (by rwa [Real.sq_sqrt (rounded_val_pos g z).le])
        (Real.sqrt_pos.2 (rounded_val_pos g z))]
    exact congrArg _ ((handlebodyDomain g).retract_val z)
  · rw [bendMap_lowerCopy, upperPoint_of_lt g ((collarLevel_mem g 2).2.trans_le hz),
      unbend_pairPoint_of_neg g (by rwa [neg_sq, Real.sq_sqrt (rounded_val_pos g z).le])
        (neg_lt_zero.2 (Real.sqrt_pos.2 (rounded_val_pos g z)))]
    exact congrArg _ ((handlebodyDomain g).retract_val z)

variable {g}

theorem pairSpace_mem_band {p : ℂ × ℂ} (hp : p ∈ modelSet g)
    (h : p.2.im ^ 2 < StandardCollar.level g) : pairSpace p ∈ normalMap g '' band g := by
  have e := mem_modelSet_iff.1 hp
  exact exists_normalMap_eq (by rw [e]; exact sq_nonneg _) (by rw [e]; exact h)

theorem bendMap_upperCopy_retract {p : ℂ × ℂ} (hp : p ∈ modelSet g)
    (hd : collarLevel g 2 < rounded g (pairSpace p)) (hq : pairSpace p ∈ (handlebodyDomain g).carrier)
    (h : 0 < p.2.im) :
    bendMap g (upperCopy g ((handlebodyDomain g).retract (pairSpace p))) = p := by
  rw [bendMap_upperCopy, (handlebodyDomain g).val_retract hq, upperPoint_of_lt g hd,
    mem_modelSet_iff.1 hp, Real.sqrt_sq h.le, pairPoint_pairSpace]

theorem bendMap_lowerCopy_retract {p : ℂ × ℂ} (hp : p ∈ modelSet g)
    (hd : collarLevel g 2 < rounded g (pairSpace p)) (hq : pairSpace p ∈ (handlebodyDomain g).carrier)
    (h : p.2.im < 0) :
    bendMap g (lowerCopy g ((handlebodyDomain g).retract (pairSpace p))) = p := by
  rw [bendMap_lowerCopy, (handlebodyDomain g).val_retract hq, upperPoint_of_lt g hd,
    mem_modelSet_iff.1 hp, Real.sqrt_sq_eq_abs, abs_of_neg h, neg_neg, pairPoint_pairSpace]

theorem level_half_lt_collarLevel_two : StandardCollar.level g / 2 < collarLevel g 2 :=
  collarLevel_zero g ▸ strictMono_collarLevel g two_pos

theorem bendMap_unbend {p : ℂ × ℂ} (hp : p ∈ modelSet g) : bendMap g (unbend g p) = p := by
  have e := mem_modelSet_iff.1 hp
  rw [unbend]
  split_ifs with h h'
  · obtain ⟨y, hy, hye⟩ := pairSpace_mem_band hp h
    rw [bendMap_seam, neg_neg, bendPoint, bendHeight_bendInv g h]
    have hs : sink g (foot g (pairSpace p), p.2.im ^ 2) = y := by
      rw [show ((foot g (pairSpace p), p.2.im ^ 2) : Surface g × ℝ) = climb g y from Prod.ext
        (by rw [foot, ← hye, (width_spec g).2.1.leftInvOn_invFunOn hy]; rfl)
        (by show _ = rounded g (normalMap g y); rw [hye, e])]
      exact (injOn_climb g).leftInvOn_invFunOn hy
    rw [show ((foot g (pairSpace p), bendInv g p.2.im) : Surface g × ℝ).1 = foot g (pairSpace p)
      from rfl, hs, hye, pairPoint_pairSpace]
  · have hd : collarLevel g 2 < rounded g (pairSpace p) :=
      (collarLevel_mem g 2).2.trans_le (by rw [e]; exact not_lt.1 h)
    exact bendMap_upperCopy_retract hp hd (level_half_lt_collarLevel_two.trans hd).le h'
  · have hd : collarLevel g 2 < rounded g (pairSpace p) :=
      (collarLevel_mem g 2).2.trans_le (by rw [e]; exact not_lt.1 h)
    have h0 : p.2.im < 0 := (not_lt.1 h').lt_of_ne fun h0 => by
      rw [h0] at h
      exact h (by simpa using (level_spec g).1)
    exact bendMap_lowerCopy_retract hp hd (level_half_lt_collarLevel_two.trans hd).le h0

theorem eventually_retract {q : EuclideanSpace ℝ (Fin 3)}
    (h : StandardCollar.level g / 2 < rounded g q) :
    ContMDiffAt (𝓡 3) (collarModel 2) ∞ (handlebodyDomain g).retract q :=
  (handlebodyDomain g).contMDiffOn_retract.contMDiffAt (mem_of_superset
    ((isOpen_lt continuous_const (contDiff_rounded g).continuous).mem_nhds h)
    fun x (hq : StandardCollar.level g / 2 < rounded g x) => hq.le)

theorem mem_away_of_lt {z : (handlebodyDomain g).Space}
    (h : StandardCollar.level g / 2 < rounded g ((handlebodyDomain g).val z)) :
    z ∈ (doubleGluing g).away₁ ∧ z ∈ (doubleGluing g).away₂ := by
  have key : z ∉ range fun y => (handlebodyDomain g).collar (y, (0 : EuclideanHalfSpace 1)) := by
    rintro ⟨y, rfl⟩
    have e : rounded g ((handlebodyDomain g).val ((handlebodyDomain g).collar (y, 0))) =
        StandardCollar.level g / 2 := by
      show rounded g (spaceCollar g (y, halfLineCoord 0)) = _
      rw [halfLineCoord_eq_zero.2 rfl, rounded_spaceCollar, collarLevel_zero]
    exact h.ne' e
  exact ⟨key, key⟩

theorem eq_unbend_upper {r : ℂ × ℂ} (hr : r ∈ modelSet g)
    (hd : collarLevel g 2 < rounded g (pairSpace r)) (h : 0 < r.2.im) :
    unbend g r = upperCopy g ((handlebodyDomain g).retract (pairSpace r)) := by
  conv_lhs => rw [← bendMap_upperCopy_retract hr hd
    (level_half_lt_collarLevel_two.trans hd).le h]
  exact unbend_bendMap g _

theorem eq_unbend_lower {r : ℂ × ℂ} (hr : r ∈ modelSet g)
    (hd : collarLevel g 2 < rounded g (pairSpace r)) (h : r.2.im < 0) :
    unbend g r = lowerCopy g ((handlebodyDomain g).retract (pairSpace r)) := by
  conv_lhs => rw [← bendMap_lowerCopy_retract hr hd
    (level_half_lt_collarLevel_two.trans hd).le h]
  exact unbend_bendMap g _

theorem contMDiffWithinAt_unbend {p : ℂ × ℂ} (hp : p ∈ modelSet g) :
    ContMDiffWithinAt 𝓘(ℝ, ℂ × ℂ) (collarModel 2) ∞ (unbend g) (modelSet g) p := by
  have e := mem_modelSet_iff.1 hp
  have him : Continuous fun r : ℂ × ℂ => r.2.im := continuous_im.comp continuous_snd
  by_cases h : p.2.im ^ 2 < StandardCollar.level g
  · have hs : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (collarModel 2) ∞
        (fun r : ℂ × ℂ => (doubleGluing g).seam (foot g (pairSpace r), -bendInv g r.2.im)) p :=
      ((doubleGluing g).isLocalDiffeomorph_seam.contMDiff _).comp p
        (((contMDiffAt_foot g (pairSpace_mem_band hp h)).comp p
          (contDiff_pairSpace.contMDiff p)).prodMk
          (((contDiffAt_bendInv g h).comp p (imCLM.contDiff.comp contDiff_snd).contDiffAt).neg
            |>.contMDiffAt))
    refine (hs.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [(isOpen_lt (him.pow 2) continuous_const).mem_nhds h] with r hr
    exact if_pos hr
  · have hd : collarLevel g 2 < rounded g (pairSpace p) :=
      (collarLevel_mem g 2).2.trans_le (by rw [e]; exact not_lt.1 h)
    have hhalf := level_half_lt_collarLevel_two.trans hd
    have hev : ∀ᶠ r in 𝓝[modelSet g] p,
        r ∈ modelSet g ∧ collarLevel g 2 < rounded g (pairSpace r) :=
      eventually_mem_nhdsWithin.and (mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const ((contDiff_rounded g).continuous.comp
          contDiff_pairSpace.continuous)).mem_nhds hd))
    have hne : p.2.im ≠ 0 := fun h0 => by
      rw [h0] at h
      exact h (by simpa using (level_spec g).1)
    have hin : (handlebodyDomain g).val ((handlebodyDomain g).retract (pairSpace p)) = pairSpace p :=
      (handlebodyDomain g).val_retract hhalf.le
    have hz := mem_away_of_lt (z := (handlebodyDomain g).retract (pairSpace p))
      (by rw [hin]; exact hhalf)
    have hr : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (collarModel 2) ∞
        (fun r => (handlebodyDomain g).retract (pairSpace r)) p :=
      (eventually_retract hhalf).comp p (contDiff_pairSpace.contMDiff p)
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have hs : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (collarModel 2) ∞
          (fun r => lowerCopy g ((handlebodyDomain g).retract (pairSpace r))) p :=
        ContMDiffAt.comp (g := lowerCopy g) p
          ((doubleGluing g).isLocalDiffeomorphAt_inr hz.2).contMDiffAt hr
      refine hs.contMDiffWithinAt.congr_of_eventuallyEq ?_
        (eq_unbend_lower hp hd hneg)
      filter_upwards [hev, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt him continuous_const).mem_nhds hneg)] with r hr hr'
      exact eq_unbend_lower hr.1 hr.2 hr'
    · have hs : ContMDiffAt 𝓘(ℝ, ℂ × ℂ) (collarModel 2) ∞
          (fun r => upperCopy g ((handlebodyDomain g).retract (pairSpace r))) p :=
        ContMDiffAt.comp (g := upperCopy g) p
          ((doubleGluing g).isLocalDiffeomorphAt_inl hz.1).contMDiffAt hr
      refine hs.contMDiffWithinAt.congr_of_eventuallyEq ?_
        (eq_unbend_upper hp hd hpos)
      filter_upwards [hev, mem_nhdsWithin_of_mem_nhds
        ((isOpen_lt continuous_const him).mem_nhds hpos)] with r hr hr'
      exact eq_unbend_upper hr.1 hr.2 hr'
end Canon.DoubleModel

end
