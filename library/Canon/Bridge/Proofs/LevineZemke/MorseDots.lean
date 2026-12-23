/-
Dots past relabellings, births, deaths and saddles, and what a saddle and back gives.
-/
import Canon.Bridge.Proofs.LevineZemke.PointMatrix
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.MorseChains

/-!
# Morse moves and dots

Relabellings, births, deaths and saddles carry dots along their maps of points.  Without dots a
birth followed by a death is zero, with a dot on the new circle it is the identity, and a saddle
followed by a map that undoes it as the reverse saddle does is the sum of the dots at the two ends
of the band.

## Main results

* `Canon.LinkHomology.relabelChains_comp_pointDot`, `birthChains_comp_pointDot`,
  `deathChains_comp_pointDot`, `saddleChains_comp_pointDot`: dots are carried;
* `Canon.LinkHomology.relabelChains_onesChain`, `saddleChains_onesChain`: values on the `1`s;
* `Canon.LinkHomology.deathChains_comp_birthChains`,
  `Canon.LinkHomology.deathChains_comp_pointDot_comp_birthChains`: a birth and a death;
* `Canon.LinkHomology.saddleChains_roundTrip`: a saddle and back.
-/

noncomputable section

open Sum Function

namespace Canon.LinkHomology

open UnorientedVirtualTangleDiagram KhovanovGenerator

/-- A dot slides from a point to its image when circles through images agree as those through the
points do. -/
theorem slide_iff {P Q C C' : Type*} [DecidableEq C] [DecidableEq C'] (σ : P → Q) (m : P → C)
    (m' : Q → C') {p : P} (h : ∀ q, m' (σ q) = m' (σ p) ↔ m q = m p) (x : C → KhovanovLabel)
    (y : C' → KhovanovLabel) :
    (x (m p) = .one ∧ ∀ q, y (m' (σ q)) = update x (m p) .x (m q)) ↔
      (y (m' (σ p)) = .x ∧ ∀ q, update y (m' (σ p)) .one (m' (σ q)) = x (m q)) := by
  constructor <;> rintro ⟨h₀, hall⟩
  · refine ⟨(hall p).trans (update_self _ _ _), fun q => ?_⟩
    by_cases hq : m q = m p
    · rw [(h q).2 hq, update_self, hq, h₀]
    · rw [update_of_ne (mt (h q).1 hq), hall q, update_of_ne hq]
  · refine ⟨((hall p).symm.trans (update_self _ _ _)), fun q => ?_⟩
    by_cases hq : m q = m p
    · rw [(h q).2 hq, h₀, hq, update_self]
    · rw [update_of_ne hq, ← hall q, update_of_ne (mt (h q).1 hq)]

variable {R : Type*} [CommRing R] {D D' : LinkDiagram}

/-- A relabelling carries a dot to the dot at the image of its point. -/
theorem relabelChains_comp_pointDot (M : D.Relabelling D')
    (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
    (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
    (p : MarkedPoint D.toUnorientedDiagram) :
    relabelChains R M ∘ₗ pointDot R D p = pointDot R D' (M.point p) ∘ₗ relabelChains R M := by
  classical
  refine comp_pointDot_of_single _ fun g g' => ?_
  obtain ⟨B, x⟩ := g
  obtain ⟨B', y⟩ := g'
  simp only [relabelChains_single, transferChains, Matrix.mulVecLin_apply,
    Matrix.mulVec_single_one, Matrix.col_apply, Matrix.of_apply, Finset.inter_empty,
    Finset.sdiff_empty, true_and, mul_ite, mul_one, mul_zero, ← ite_and]
  by_cases hB : B' = B.image M.crossing
  swap
  · simp [hB]
  subst hB
  simp only [true_and]
  have hm : ∀ q, markedCircle (M.point q) (B.image M.crossing) =
      markedCircle (M.point p) (B.image M.crossing) ↔ markedCircle q B = markedCircle p B :=
    fun q => by
      have h₁ := relabelCircle_closedCircleOf hD hD' M B q
      have h₂ := relabelCircle_closedCircleOf hD hD' M B p
      refine (closedCircleOf_eq_iff_markedCircle hD' _ _).symm.trans
        (Iff.trans ?_ (closedCircleOf_eq_iff_markedCircle hD _ _))
      exact ⟨fun e => (relabelCircle hD hD' M B).injective (h₁.trans (e.trans h₂.symm)),
        fun e => h₁.symm.trans ((congrArg _ e).trans h₂)⟩
  refine if_congr ?_ rfl rfl
  exact slide_iff M.point (fun q => markedCircle q B)
    (fun q => markedCircle q (B.image M.crossing)) hm x y

/-- A relabelling takes the `1`s of a state to those of its image, with its sign. -/
theorem relabelChains_onesChain (M : D.Relabelling D') (B : Finset (Fin D.numCrossings)) :
    relabelChains R M (onesChain R D B) =
      (-1 : R) ^ inversionsOn M.crossing B • onesChain R D' (B.image M.crossing) := by
  classical
  funext g'
  obtain ⟨B', y⟩ := g'
  rw [Pi.smul_apply, smul_eq_mul, onesChain, onesChain, relabelChains_single, Pi.single_apply]
  congr 1
  simp only [transferChains, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    Matrix.of_apply, Finset.inter_empty, Finset.sdiff_empty, true_and]
  by_cases hB : B' = B.image M.crossing
  swap
  · simp [hB]
  subst hB
  refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
  · simp only [KhovanovGenerator.mk.injEq, heq_eq_eq, true_and]
    funext c
    obtain ⟨q, rfl⟩ := D'.toUnorientedDiagram.circleOf_surjective (B.image M.crossing) c
    obtain ⟨p, rfl⟩ := M.slotMatch.point.surjective q
    have := h.2 p
    rw [← slotMatch_point] at this
    exact this
  · simp only [KhovanovGenerator.mk.injEq, heq_eq_eq, true_and] at h
    subst h
    exact ⟨rfl, fun p => rfl⟩

/-- A birth carries a dot to the dot at the same point. -/
theorem birthChains_comp_pointDot (D : LinkDiagram) (p : MarkedPoint D.toUnorientedDiagram) :
    birthChains R D ∘ₗ pointDot R D p =
      pointDot R D.addCircle (keptPoint D p) ∘ₗ birthChains R D := by
  classical
  refine comp_pointDot_of_single _ fun g g' => ?_
  obtain ⟨B, x⟩ := g
  obtain ⟨B', y⟩ := g'
  simp only [birthChains, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    Matrix.of_apply, AgreeOffNewCircle]
  by_cases hB : @Eq (Finset (Fin D.numCrossings)) B' B
  swap
  · simp [hB]
  subst B'
  have hnew : markedCircle (keptPoint D p) B ≠ (.inr (Fin.last D.numFreeCircles)) := by
    rw [← keptCircle_markedCircle]
    exact (forall_ne_keptCircle_iff B _).2 rfl _
  have hm : ∀ q, markedCircle (keptPoint D q) B = markedCircle (keptPoint D p) B ↔
      markedCircle q B = markedCircle p B := fun q => by
    rw [← keptCircle_markedCircle, ← keptCircle_markedCircle]
    exact (keptCircle_injective B).eq_iff
  simp only [true_and, update_of_ne hnew.symm]
  rw [← ite_and, ← ite_and]
  refine if_congr ?_ rfl rfl
  exact slide_iff (keptPoint D) (fun q => markedCircle q B) (fun q => markedCircle q B) hm x y

/-- A death carries a dot to the dot at the same point. -/
theorem deathChains_comp_pointDot (D : LinkDiagram) (p : MarkedPoint D.toUnorientedDiagram) :
    deathChains R D ∘ₗ pointDot R D.addCircle (keptPoint D p) =
      pointDot R D p ∘ₗ deathChains R D := by
  classical
  refine comp_pointDot_of_single _ fun g g' => ?_
  obtain ⟨B', y⟩ := g
  obtain ⟨B, x⟩ := g'
  simp only [deathChains, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    Matrix.of_apply, AgreeOffNewCircle]
  by_cases hB : @Eq (Finset (Fin D.numCrossings)) B' B
  swap
  · simp [hB]
  subst B'
  have hnew : markedCircle (keptPoint D p) B ≠ (.inr (Fin.last D.numFreeCircles)) := by
    rw [← keptCircle_markedCircle]
    exact (forall_ne_keptCircle_iff B _).2 rfl _
  simp only [true_and, update_of_ne hnew.symm]
  rw [← ite_and, ← ite_and]
  refine if_congr ?_ rfl rfl
  constructor <;> rintro ⟨h₀, hall⟩
  · refine ⟨(hall p).symm.trans (update_self _ _ _), fun q => ?_⟩
    have hq := hall q
    by_cases e : markedCircle q B = markedCircle p B
    · have e' : markedCircle (keptPoint D q) B = markedCircle (keptPoint D p) B := by
        rw [← keptCircle_markedCircle, ← keptCircle_markedCircle, e]
      rw [e', h₀, e, update_self]
    · rw [update_of_ne e, ← hq, update_of_ne]
      rw [← keptCircle_markedCircle, ← keptCircle_markedCircle]
      exact mt (fun h => keptCircle_injective B h) e
  · refine ⟨(hall p).trans (update_self _ _ _), fun q => ?_⟩
    by_cases e : markedCircle q B = markedCircle p B
    · have e' : markedCircle (keptPoint D q) B = markedCircle (keptPoint D p) B := by
        rw [← keptCircle_markedCircle, ← keptCircle_markedCircle, e]
      rw [e', update_self, e, h₀]
    · rw [update_of_ne, hall q, update_of_ne e]
      rw [← keptCircle_markedCircle, ← keptCircle_markedCircle]
      exact mt (fun h => keptCircle_injective B h) e

variable (R) in
/-- The value of a birth on the `1`s. -/
theorem birthChains_onesChain (D : LinkDiagram) (B : Finset (Fin D.numCrossings)) :
    birthChains R D (onesChain R D B) = onesChain R D.addCircle B := by
  classical
  funext g'
  obtain ⟨B', y⟩ := g'
  unfold onesChain
  rw [Pi.single_apply]
  simp only [birthChains, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    Matrix.of_apply]
  by_cases hB : @Eq (Finset (Fin D.numCrossings)) B' B
  swap
  · rw [if_neg fun h => hB h.1, if_neg fun h => hB (congrArg KhovanovGenerator.state h :)]
  subst B'
  by_cases hA : ∀ c, y (keptCircle B c) = .one
  · rw [if_pos ((agreeOffNewCircle_iff B _ y).2 hA)]
    cases hl : y (.inr (Fin.last D.numFreeCircles))
    · refine (if_pos ?_).symm
      refine congrArg (KhovanovGenerator.mk (D := D.addCircle.toUnorientedDiagram) B)
        (funext fun c => ?_)
      by_cases hc : ∀ c', keptCircle B c' ≠ c
      · rw [(forall_ne_keptCircle_iff B c).1 hc]
        exact hl
      · push Not at hc
        obtain ⟨c', rfl⟩ := hc
        exact hA c'
    · refine (if_neg fun h => ?_).symm
      have h' : y = fun _ => .one := eq_of_heq (KhovanovGenerator.mk.inj h).2
      rw [h'] at hl
      cases hl
  · rw [if_neg (mt (agreeOffNewCircle_iff B _ y).1 hA), if_neg]
    intro h
    exact hA fun c => congrFun (eq_of_heq (KhovanovGenerator.mk.inj h).2) _

/-- The last free circle of a diagram with one more circle. -/
def newPoint (D : LinkDiagram) : MarkedPoint D.addCircle.toUnorientedDiagram :=
  .inr (Fin.last D.numFreeCircles)

variable (R) in
/-- The death of the circle with all labels `1` is zero. -/
theorem deathChains_onesChain (D : LinkDiagram) (B : Finset (Fin D.numCrossings)) :
    deathChains R D (onesChain R D.addCircle B) = 0 := by
  classical
  funext g'
  simp only [deathChains, onesChain, Matrix.mulVecLin_apply, Matrix.mulVec_single_one,
    Matrix.col_apply, Matrix.of_apply, Pi.zero_apply]
  exact ite_eq_right_iff.2 fun _ => rfl

variable (R) in
/-- The death of the circle with a dot on the `1`s gives the `1`s. -/
theorem deathChains_pointDot_onesChain (D : LinkDiagram) (B : Finset (Fin D.numCrossings)) :
    deathChains R D (pointDot R D.addCircle (newPoint D) (onesChain R D.addCircle B)) =
      onesChain R D B := by
  classical
  funext g'
  obtain ⟨B', x⟩ := g'
  have h : pointDot R D.addCircle (newPoint D) (onesChain R D.addCircle B) = _ :=
    (pointDot_single R D.addCircle (newPoint D) _).trans (if_pos rfl)
  rw [h]
  unfold onesChain
  rw [Pi.single_apply]
  simp only [deathChains, Matrix.mulVecLin_apply, Matrix.mulVec_single_one, Matrix.col_apply,
    Matrix.of_apply]
  rw [show markedCircle (newPoint D) B = .inr (Fin.last D.numFreeCircles) from rfl, update_self]
  by_cases hB : B' = B
  swap
  · rw [if_neg fun h => hB h.1.symm, if_neg fun h => hB (congrArg KhovanovGenerator.state h :)]
  subst B'
  refine if_congr ((agreeOffNewCircle_iff B x _).trans ?_) rfl rfl
  simp only [KhovanovGenerator.mk.injEq, heq_eq_eq, true_and]
  exact ⟨fun h => funext fun c => by
      rw [← h c, update_of_ne ((forall_ne_keptCircle_iff B _).2 rfl c)],
    fun h c => by rw [h, update_of_ne ((forall_ne_keptCircle_iff B _).2 rfl c)]⟩

variable (R) in
/-- **A birth and a death are zero.** -/
theorem deathChains_comp_birthChains (D : LinkDiagram) :
    deathChains R D ∘ₗ birthChains R D = 0 := by
  refine linearMap_ext_pointDot (fun p => pointDot R D p) (fun p => ?_) (fun p => ?_) fun B => ?_
  · rw [LinearMap.comp_assoc, birthChains_comp_pointDot, ← LinearMap.comp_assoc,
      deathChains_comp_pointDot, LinearMap.comp_assoc]
  · simp
  · rw [LinearMap.comp_apply, birthChains_onesChain, deathChains_onesChain, LinearMap.zero_apply]

variable (R) in
/-- **A birth, a dot on the new circle and a death are the identity.** -/
theorem deathChains_comp_pointDot_comp_birthChains (D : LinkDiagram) :
    deathChains R D ∘ₗ pointDot R D.addCircle (newPoint D) ∘ₗ birthChains R D = LinearMap.id := by
  refine linearMap_ext_pointDot (fun p => pointDot R D p) (fun p => ?_) (fun p => by simp)
    fun B => ?_
  · have hcomm := pointDot_comm R D.addCircle (newPoint D) (keptPoint D p)
    simp only [Module.End.mul_eq_comp] at hcomm
    rw [LinearMap.comp_assoc, LinearMap.comp_assoc, birthChains_comp_pointDot,
      ← LinearMap.comp_assoc (birthChains R D), hcomm, LinearMap.comp_assoc,
      ← LinearMap.comp_assoc, deathChains_comp_pointDot, LinearMap.comp_assoc]
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, birthChains_onesChain,
      deathChains_pointDot_onesChain, LinearMap.id_apply]

section Matrices

variable {E : Type*} [Fintype E] {r r' : Setoid E} {p q : E}

open scoped Classical in
/-- The entries of a saddle let a multiplication by `x` slide through. -/
theorem saddleMatrix_slide (hs : IsSaddle r r' p q) (e : E) (l : Labelling r) (l' : Labelling r') :
    (if l.1 e = .one then saddleMatrix (R := R) 0 0 r r' p q (l.update e .x) l' else 0) =
      if l'.1 e = .x then saddleMatrix (R := R) 0 0 r r' p q l (l'.update e .one) else 0 := by
  have h := congrFun (congrFun (mulX_mul_saddleMatrix (R := R) 0 0 hs e) l) l'
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_mulX_mul, sum_mul_mulX, sum_label, sum_label] at h
  cases hx : l.1 e <;> cases hy : l'.1 e <;> simp [hx, hy, frobeniusMul] at h ⊢ <;> exact h

open scoped Classical in
/-- The multiplication by `x` on the `1`s puts the `x` there. -/
theorem mulX_ones_apply (e : E) (l' : Labelling r) :
    mulX (R := R) 0 0 r e (Labelling.ones r) l' =
      if l' = (Labelling.ones r).update e .x then 1 else 0 := by
  have hiff := (Labelling.ones r).update_eq_iff (e := e) (a := .x) (l' := l')
  unfold mulX
  by_cases hl : l' = (Labelling.ones r).update e .x
  · rw [if_pos hl, if_pos (hiff.1 hl.symm).1, ← (hiff.1 hl.symm).2]
    rfl
  · rw [if_neg hl]
    split_ifs with hall
    · cases hle : l'.1 e
      · rfl
      · exact absurd (hiff.2 ⟨hall, hle.symm⟩).symm hl
    · rfl

open scoped Classical in
/-- The entries of a merge at the `1`s. -/
theorem saddleMatrix_ones_of_isMerge (hm : IsMerge r r' p q) (l' : Labelling r') :
    saddleMatrix (R := R) 0 0 r r' p q (Labelling.ones r) l' =
      if l' = Labelling.ones r' then 1 else 0 := by
  have h := congrFun (ones_saddleMatrix_of_isMerge (R := R) 0 0 hm) l'
  rw [Matrix.single_one_vecMul, Pi.single_apply] at h
  exact h

open scoped Classical in
/-- The entries of a split at the `1`s. -/
theorem saddleMatrix_ones_of_isSplit (hm : IsMerge r' r p q) (l' : Labelling r') :
    saddleMatrix (R := R) 0 0 r r' p q (Labelling.ones r) l' =
      (if l' = (Labelling.ones r').update p .x then 1 else 0) +
        if l' = (Labelling.ones r').update q .x then 1 else 0 := by
  have h := congrFun (ones_saddleMatrix_of_isSplit (R := R) 0 0 hm) l'
  rw [Matrix.single_one_vecMul, Matrix.single_one_vecMul] at h
  rw [← mulX_ones_apply, ← mulX_ones_apply]
  simpa [handleMatrix] using h

end Matrices

section Saddle

variable (b : D.SaddleBand) {B : Finset (Fin D.numCrossings)}

/-- Two ends share a circle before the saddle iff their points there do. -/
theorem circlesBefore_iff (z e : MarkedPoint D.toUnorientedDiagram ⊕ Bool) :
    circlesBefore b B z e ↔
      markedCircle (pointBefore b z) B = markedCircle (pointBefore b e) B :=
  Iff.rfl

/-- Two ends share a circle after the saddle iff their points there do. -/
theorem circlesAfter_iff (z e : MarkedPoint D.toUnorientedDiagram ⊕ Bool) :
    circlesAfter b B z e ↔
      markedCircle (pointAfter b z) B = markedCircle (pointAfter b e) B :=
  Iff.rfl

/-- Reading the labels before the saddle commutes with changing one circle's label. -/
theorem labelsBefore_update (x : D.Circle B → KhovanovLabel)
    (e : MarkedPoint D.toUnorientedDiagram ⊕ Bool) (a : KhovanovLabel) :
    labelsBefore b B (update x (markedCircle (pointBefore b e) B) a) =
      (labelsBefore b B x).update e a := by
  refine Subtype.ext (funext fun z => ?_)
  show update x (markedCircle (pointBefore b e) B) a (markedCircle (pointBefore b z) B) = _
  by_cases hz : circlesBefore b B z e
  · rw [Labelling.update_apply_of_rel _ _ hz, (circlesBefore_iff b z e).1 hz, update_self]
  · rw [Labelling.update_apply_of_not _ _ hz, update_of_ne (mt (circlesBefore_iff b z e).2 hz)]
    rfl

/-- Reading the labels after the saddle commutes with changing one circle's label. -/
theorem labelsAfter_update (y : (D.saddle b).Circle B → KhovanovLabel)
    (e : MarkedPoint D.toUnorientedDiagram ⊕ Bool) (a : KhovanovLabel) :
    labelsAfter b B (update y (markedCircle (pointAfter b e) B) a) =
      (labelsAfter b B y).update e a := by
  refine Subtype.ext (funext fun z => ?_)
  show update y (markedCircle (pointAfter b e) B) a (markedCircle (pointAfter b z) B) = _
  by_cases hz : circlesAfter b B z e
  · rw [Labelling.update_apply_of_rel _ _ hz, (circlesAfter_iff b z e).1 hz, update_self]
  · rw [Labelling.update_apply_of_not _ _ hz, update_of_ne (mt (circlesAfter_iff b z e).2 hz)]
    rfl

/-- A saddle carries a dot to the dot at the image of its point, also at the ends of the band. -/
theorem saddleChains_comp_pointDot (hD : D.IsPlanar) (hD' : (D.saddle b).IsPlanar)
    (e : MarkedPoint D.toUnorientedDiagram ⊕ Bool) :
    saddleChains R 0 0 b ∘ₗ pointDot R D (pointBefore b e) =
      pointDot R (D.saddle b) (pointAfter b e) ∘ₗ saddleChains R 0 0 b := by
  classical
  refine comp_pointDot_of_single _ fun g g' => ?_
  obtain ⟨B, x⟩ := g
  obtain ⟨B', y⟩ := g'
  by_cases hB : @Eq (Finset (Fin D.numCrossings)) B' B
  swap
  · rw [saddleChains_single_of_state_ne b 0 0 hB, saddleChains_single_of_state_ne b 0 0 hB]
    simp
  subst B'
  have hs := isSaddle_band b hD hD' B
  rw [saddleChains_single b 0 0 hs, saddleChains_single b 0 0 hs, labelsBefore_update,
    labelsAfter_update]
  exact saddleMatrix_slide hs e (labelsBefore b B x) (labelsAfter b B y)

/-- The value of a saddle on the `1`s: the dots at the two sides where it splits. -/
theorem saddleChains_onesChain (hD : D.IsPlanar) (hD' : (D.saddle b).IsPlanar)
    (B : Finset (Fin D.numCrossings)) :
    saddleChains R 0 0 b (onesChain R D B) =
      if markedCircle b.ends.1 B = markedCircle b.ends.2 B then
        pointDot R (D.saddle b) b.newEnds.1 (onesChain R (D.saddle b) B) +
          pointDot R (D.saddle b) b.newEnds.2 (onesChain R (D.saddle b) B)
      else onesChain R (D.saddle b) B := by
  classical
  funext g'
  obtain ⟨B', y⟩ := g'
  have hdot : ∀ q : MarkedPoint (D.saddle b).toUnorientedDiagram,
      pointDot R (D.saddle b) q (onesChain R (D.saddle b) B) = Pi.single
        ⟨B, update (fun _ => .one) (markedCircle (D := (D.saddle b).toUnorientedDiagram) q B) .x⟩
          1 := fun q => (pointDot_single R (D.saddle b) q _).trans (if_pos rfl)
  by_cases hB : @Eq (Finset (Fin D.numCrossings)) B' B
  swap
  · rw [onesChain, saddleChains_single_of_state_ne b 0 0 hB]
    split_ifs
    · rw [Pi.add_apply]
      refine (Eq.trans (congrArg₂ (· + ·) (congrFun (hdot _) _) (congrFun (hdot _) _)) ?_).symm
      rw [Pi.single_apply, Pi.single_apply, if_neg, if_neg, add_zero] <;>
        exact fun h => hB (congrArg KhovanovGenerator.state h :)
    · unfold onesChain
      rw [Pi.single_apply, if_neg fun h => hB (congrArg KhovanovGenerator.state h :)]
  subst B'
  have hs := isSaddle_band b hD hD' B
  refine (saddleChains_single b 0 0 hs _ y).trans ?_
  have single : ∀ z : (D.saddle b).Circle B → KhovanovLabel,
      (Pi.single (M := fun _ : KhovanovGenerator (D.saddle b).toUnorientedDiagram => R)
        ⟨B, z⟩ 1) ⟨B, y⟩ = if labelsAfter b B y = labelsAfter b B z then 1 else 0 := fun z => by
    rw [Pi.single_apply]
    refine if_congr ?_ rfl rfl
    exact ⟨fun h => congrArg _ (eq_of_heq (KhovanovGenerator.mk.inj h).2),
      fun h => congrArg _ ((labelsAfter b B).injective h)⟩
  rcases hs with hm | hm
  · have hne : markedCircle b.ends.1 B ≠ markedCircle b.ends.2 B :=
      mt (circlesBefore_iff b (.inr false) (.inr true)).2 hm.not_rel
    rw [if_neg hne]
    refine Eq.trans ?_ (single _).symm
    exact saddleMatrix_ones_of_isMerge hm (labelsAfter b B y)
  · have he : markedCircle b.ends.1 B = markedCircle b.ends.2 B :=
      (circlesBefore_iff b (.inr false) (.inr true)).1 hm.rel
    rw [if_pos he, Pi.add_apply]
    refine Eq.trans ?_ (congrArg₂ (· + ·) ((congrFun (hdot _) _).trans (single _))
      ((congrFun (hdot _) _).trans (single _))).symm
    refine (saddleMatrix_ones_of_isSplit hm (labelsAfter b B y)).trans ?_
    refine congrArg₂ (· + ·) ?_ ?_
    · rw [← show labelsAfter b B (fun _ => .one) = Labelling.ones _ from rfl, ← labelsAfter_update]
      rfl
    · rw [← show labelsAfter b B (fun _ => .one) = Labelling.ones _ from rfl, ← labelsAfter_update]
      rfl

/-- **A saddle and back**: a map that carries the dots back, and on the `1`s splits exactly where
the saddle merges, makes with the saddle the sum of the dots at the ends of the band. -/
theorem saddleChains_roundTrip (hD : D.IsPlanar) (hD' : (D.saddle b).IsPlanar) (c : R)
    (G : Chains R (D.saddle b) →ₗ[R] Chains R D)
    (hG : ∀ e, G ∘ₗ pointDot R (D.saddle b) (pointAfter b e) =
      pointDot R D (pointBefore b e) ∘ₗ G)
    (hones : ∀ B : Finset (Fin D.numCrossings), G (onesChain R (D.saddle b) B) =
      c • if markedCircle (D := (D.saddle b).toUnorientedDiagram) b.newEnds.1 B =
          markedCircle (D := (D.saddle b).toUnorientedDiagram) b.newEnds.2 B then
        pointDot R D b.ends.1 (onesChain R D B) + pointDot R D b.ends.2 (onesChain R D B)
      else onesChain R D B) :
    G ∘ₗ saddleChains R 0 0 b = c • (pointDot R D b.ends.1 + pointDot R D b.ends.2) := by
  refine linearMap_ext_pointDot (fun p => pointDot R D p) (fun p => ?_) (fun p => ?_) fun B => ?_
  · have h := saddleChains_comp_pointDot (R := R) b hD hD' (.inl p)
    have h' := hG (.inl p)
    change saddleChains R 0 0 b ∘ₗ pointDot R D p = _ at h
    change _ = pointDot R D p ∘ₗ G at h'
    rw [LinearMap.comp_assoc, h, ← LinearMap.comp_assoc, h', LinearMap.comp_assoc]
  · have h₁ := pointDot_comm R D b.ends.1 p
    have h₂ := pointDot_comm R D b.ends.2 p
    simp only [Module.End.mul_eq_comp] at h₁ h₂
    rw [LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.add_comp, LinearMap.comp_add, h₁, h₂]
  · rw [LinearMap.comp_apply, saddleChains_onesChain b hD hD' B, LinearMap.smul_apply,
      LinearMap.add_apply]
    have hs := isSaddle_band b hD hD' B
    rcases hs with hm | hm
    · have hne : markedCircle b.ends.1 B ≠ markedCircle b.ends.2 B :=
        mt (circlesBefore_iff b (.inr false) (.inr true)).2 hm.not_rel
      have he : markedCircle (D := (D.saddle b).toUnorientedDiagram) b.newEnds.1 B =
          markedCircle (D := (D.saddle b).toUnorientedDiagram) b.newEnds.2 B :=
        (circlesAfter_iff b (.inr false) (.inr true)).1 hm.rel
      rw [if_neg hne, hones B, if_pos he]
    · have he : markedCircle b.ends.1 B = markedCircle b.ends.2 B :=
        (circlesBefore_iff b (.inr false) (.inr true)).1 hm.rel
      rw [if_pos he, map_add]
      have h₁ : G (pointDot R (D.saddle b) b.newEnds.1 (onesChain R (D.saddle b) B)) =
          pointDot R D b.ends.1 (G (onesChain R (D.saddle b) B)) :=
        LinearMap.congr_fun (hG (.inr false)) _
      have h₂ : G (pointDot R (D.saddle b) b.newEnds.2 (onesChain R (D.saddle b) B)) =
          pointDot R D b.ends.2 (G (onesChain R (D.saddle b) B)) :=
        LinearMap.congr_fun (hG (.inr true)) _
      have hne : markedCircle (D := (D.saddle b).toUnorientedDiagram) b.newEnds.1 B ≠
          markedCircle (D := (D.saddle b).toUnorientedDiagram) b.newEnds.2 B :=
        mt (circlesAfter_iff b (.inr false) (.inr true)).2 hm.not_rel
      rw [h₁, h₂, hones B, if_neg hne, map_smul, map_smul, smul_add]

end Saddle

end Canon.LinkHomology

end
