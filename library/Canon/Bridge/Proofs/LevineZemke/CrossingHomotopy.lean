/-
Dots at points of a diagram and the differential of its cube.
-/
import Canon.Bridge.Proofs.LevineZemke.PointOperator
import Canon.Bridge.Proofs.LevineZemke.SaddleBack
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.EntryValues
import Canon.Other.Proofs.Lemmas.LinkHomology.DifferentialSquared

/-!
# Dots, the differential and the homotopy at a crossing

A dot at a point commutes with the Khovanov differential, and the sum of the dots at two
opposite slots of a crossing is null-homotopic: the homotopy is the edge of the cube at that
crossing read backwards.

## Main definitions and results

* `Canon.LinkHomology.stateBlocks`: the map of chains of matrices between the labellings of pairs
  of states;
* `Canon.LinkHomology.khovanovDifferential_comp_pointDot`: dots are chain maps;
* `Canon.LinkHomology.crossingBack`, `Canon.LinkHomology.crossingBack_homotopy`: the homotopy.
-/

noncomputable section

namespace Canon.LinkHomology

open UnorientedDiagram KhovanovGenerator

variable {R : Type*} [CommRing R] {D : UnorientedDiagram}

/-- Matrices between the labellings of pairs of states, as a map of chains. -/
def stateBlocks
    (A : ∀ B B' : Finset (Fin D.numCrossings),
      Matrix (Labelling (D.circleSetoid B)) (Labelling (D.circleSetoid B')) R) :
    (KhovanovGenerator D → R) →ₗ[R] (KhovanovGenerator D → R) :=
  Matrix.mulVecLin (Matrix.of fun g' g => A g.state g'.state (labellingEquiv g.state g.label)
    (labellingEquiv g'.state g'.label))

open scoped Classical in
/-- The composite of two maps given by blocks is given by the products of the blocks summed over
the middle state. -/
theorem stateBlocks_comp
    (A C : ∀ B B' : Finset (Fin D.numCrossings),
      Matrix (Labelling (D.circleSetoid B)) (Labelling (D.circleSetoid B')) R) :
    stateBlocks C ∘ₗ stateBlocks A = stateBlocks fun B B'' => ∑ B', A B B' * C B' B'' := by
  rw [stateBlocks, stateBlocks, stateBlocks, ← Matrix.mulVecLin_mul]
  congr 1
  ext g'' g
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.sum_apply]
  rw [← (equivSigma D).symm.sum_comp, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun B' _ => ?_
  rw [← (labellingEquiv B').sum_comp]
  exact Finset.sum_congr rfl fun l _ => mul_comm _ _

/-- The sum of two maps given by blocks is given by the sums of the blocks. -/
theorem stateBlocks_add
    (A C : ∀ B B' : Finset (Fin D.numCrossings),
      Matrix (Labelling (D.circleSetoid B)) (Labelling (D.circleSetoid B')) R) :
    stateBlocks A + stateBlocks C = stateBlocks (A + C) := by
  rw [stateBlocks, stateBlocks, stateBlocks, ← Matrix.mulVecLin_add]
  rfl

variable (R) in
/-- The sign of the cube at the crossing `a` in the state `B`. -/
def crossingSign (a : Fin D.numCrossings) (B : Finset (Fin D.numCrossings)) : R :=
  (-1) ^ (B.filter fun c => a < c).card

/-- A crossing sign squares to one. -/
theorem crossingSign_mul_self (a : Fin D.numCrossings) (B : Finset (Fin D.numCrossings)) :
    crossingSign R a B * crossingSign R a B = 1 := by
  rw [crossingSign, ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- The sign at a crossing is unchanged when that crossing is added to the state. -/
theorem crossingSign_insert_self (a : Fin D.numCrossings) (B : Finset (Fin D.numCrossings)) :
    crossingSign R a (insert a B) = crossingSign R a B := by
  rw [crossingSign, crossingSign, Finset.filter_insert, if_neg (lt_irrefl a)]

/-- The sign at a crossing is unchanged when that crossing is taken out of the state. -/
theorem crossingSign_erase_self (a : Fin D.numCrossings) (B : Finset (Fin D.numCrossings)) :
    crossingSign R a (B.erase a) = crossingSign R a B := by
  rw [crossingSign, crossingSign, Finset.filter_erase, Finset.erase_eq_of_notMem]
  simp

/-- An edge and a backwards edge at another crossing anticommute. -/
theorem crossingSign_square {a b : Fin D.numCrossings} {B : Finset (Fin D.numCrossings)}
    (ha : a ∈ B) (hb : b ∉ B) :
    crossingSign R b B * crossingSign R a (insert b B) =
      -(crossingSign R a B * crossingSign R b (B.erase a)) := by
  have hne : a ≠ b := fun h => hb (h ▸ ha)
  simp only [crossingSign, Finset.filter_insert, Finset.filter_erase]
  rcases lt_or_gt_of_ne hne with hab | hab
  · rw [if_pos hab, Finset.card_insert_of_notMem (by simp [hb]),
      Finset.erase_eq_of_notMem (by simp [hab.not_gt]), pow_succ]
    ring
  · rw [if_neg hab.not_gt]
    have h : (B.filter fun c => b < c).card = ((B.filter fun c => b < c).erase a).card + 1 :=
      (Finset.card_erase_add_one (by simp [ha, hab])).symm
    rw [h, pow_succ]
    ring

variable (R) in
open scoped Classical in
/-- The matrices of the Khovanov differential. -/
def edgeBlock (B B' : Finset (Fin D.numCrossings)) :
    Matrix (Labelling (D.circleSetoid B)) (Labelling (D.circleSetoid B')) R :=
  ∑ a, if a ∉ B ∧ B' = insert a B then
    crossingSign R a B •
      saddleMatrix 0 0 (D.circleSetoid B) (D.circleSetoid B') (.inl (a, 0)) (.inl (a, 2))
  else 0

/-- For a planar diagram the bracket differential at parameters zero is given by the edge blocks.
-/
theorem bracketDifferential_eq_stateBlocks (hD : D.IsPlanar) :
    bracketDifferential R D 0 0 = stateBlocks (edgeBlock R) := by
  refine congrArg Matrix.mulVecLin (Matrix.ext fun g' g => ?_)
  obtain ⟨B, l⟩ := g
  obtain ⟨B', l'⟩ := g'
  simp only [Matrix.of_apply, differentialCoeff, edgeBlock, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : a ∉ B ∧ B' = insert a B
  · obtain ⟨ha, rfl⟩ := h
    rw [if_pos ⟨ha, rfl⟩, if_pos ⟨ha, rfl⟩, Matrix.smul_apply, smul_eq_mul, crossingSign,
      edgeCoeff_eq_saddleMatrix 0 0 (hD.isSaddle ha)]
  · rw [if_neg h, if_neg h, Matrix.zero_apply]

variable (R) in
open scoped Classical in
/-- The matrices of multiplication by `x` at a point. -/
def dotBlock (p : MarkedPoint D) (B B' : Finset (Fin D.numCrossings)) :
    Matrix (Labelling (D.circleSetoid B)) (Labelling (D.circleSetoid B')) R :=
  if B = B' then
    Matrix.of fun l l' => if ∀ z, ¬ D.circleSetoid B z p → l.1 z = l'.1 z then
      frobeniusMul 0 0 .x (l.1 p) (l'.1 p) else 0
  else 0

/-- On one state the block of a dot is multiplication by `x` on the circle through the point. -/
theorem dotBlock_self (p : MarkedPoint D) (B : Finset (Fin D.numCrossings)) :
    dotBlock R p B B = mulX 0 0 (D.circleSetoid B) p := by
  rw [dotBlock, if_pos rfl]
  ext l l'
  simp only [mulX, Matrix.of_apply]
  congr

/-- A dot has no block between different states. -/
theorem dotBlock_of_ne (p : MarkedPoint D) {B B' : Finset (Fin D.numCrossings)} (h : B ≠ B') :
    dotBlock R p B B' = 0 :=
  if_neg h

/-- The dot at a point is the map given by its blocks. -/
theorem pointDot_eq_stateBlocks (D : LinkDiagram) (p : MarkedPoint D.toUnorientedDiagram) :
    pointDot R D p = stateBlocks (dotBlock R p) := by
  classical
  refine chains_ext R fun g g' => ?_
  obtain ⟨B, x⟩ := g
  obtain ⟨B', y⟩ := g'
  rw [pointDot_apply, stateBlocks, mulVecLin_single]
  by_cases hB : B = B'
  swap
  · rw [dotBlock_of_ne p hB, Matrix.zero_apply, Pi.single_eq_of_ne, ite_self]
    exact fun h => hB (congrArg KhovanovGenerator.state h).symm
  subst hB
  rw [dotBlock_self]
  have hC : D.circleOf B p = markedCircle p B := rfl
  have hval : ∀ a c, frobeniusMul (0 : R) 0 .x a c =
      if c = .x then if a = .one then 1 else 0 else 0 := fun a c => by
    cases a <;> cases c <;> simp [frobeniusMul]
  have heq : Function.update y (markedCircle p B) .one = x ↔
      (∀ z, ¬ D.circleSetoid B z p → (labellingEquiv B x).1 z = (labellingEquiv B y).1 z) ∧
        x (markedCircle p B) = .one := by
    constructor
    · rintro rfl
      exact ⟨fun z hz => Function.update_of_ne hz _ _, Function.update_self ..⟩
    · rintro ⟨h, h'⟩
      refine Function.update_eq_iff.2 ⟨h'.symm, fun c hc => ?_⟩
      obtain ⟨z, rfl⟩ := D.circleOf_surjective B c
      exact (h z fun hz => hc (hz.trans hC)).symm
  simp only [mulX, hval, labellingEquiv_apply, hC]
  by_cases hy : y (markedCircle p B) = .x
  swap
  · simp [hy]
  rw [if_pos hy, if_pos hy, Pi.single_apply]
  have hgen : (⟨B, Function.update y (markedCircle p B) .one⟩ :
        KhovanovGenerator D.toUnorientedDiagram) = ⟨B, x⟩ ↔
      Function.update y (markedCircle p B) .one = x :=
    ⟨fun h => eq_of_heq (KhovanovGenerator.mk.inj h).2, fun h => h ▸ rfl⟩
  simp only [hgen, heq, labellingEquiv_apply, ite_and]

variable (R) in
/-- A dot commutes with the Khovanov differential. -/
theorem khovanovDifferential_comp_pointDot (D : LinkDiagram) (hD : D.IsPlanar)
    (p : MarkedPoint D.toUnorientedDiagram) :
    khovanovDifferential R D ∘ₗ pointDot R D p = pointDot R D p ∘ₗ khovanovDifferential R D := by
  classical
  rw [khovanovDifferential, bracketDifferential_eq_stateBlocks hD, pointDot_eq_stateBlocks,
    stateBlocks_comp, stateBlocks_comp]
  refine congrArg stateBlocks (funext fun B => funext fun B'' => ?_)
  rw [Finset.sum_eq_single B, Finset.sum_eq_single B'', dotBlock_self, dotBlock_self, edgeBlock,
    Matrix.mul_sum, Matrix.sum_mul]
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : a ∉ B ∧ B'' = insert a B
    · obtain ⟨ha, rfl⟩ := h
      rw [if_pos ⟨ha, rfl⟩, Matrix.mul_smul, Matrix.smul_mul]
      refine congrArg (crossingSign R a B • ·) ?_
      convert mulX_mul_saddleMatrix (0 : R) 0 (hD.isSaddle ha) p
    · rw [if_neg h, Matrix.mul_zero, Matrix.zero_mul]
  · exact fun B' _ h => by rw [dotBlock_of_ne p h, Matrix.mul_zero]
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun B' _ h => by rw [dotBlock_of_ne p h.symm, Matrix.zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

variable (R) in
open scoped Classical in
/-- The matrices of the edges at one crossing read backwards. -/
def backBlock (a : Fin D.numCrossings) (B B' : Finset (Fin D.numCrossings)) :
    Matrix (Labelling (D.circleSetoid B)) (Labelling (D.circleSetoid B')) R :=
  if a ∈ B ∧ B' = B.erase a then
    crossingSign R a B •
      saddleMatrix 0 0 (D.circleSetoid B) (D.circleSetoid B') (.inl (a, 0)) (.inl (a, 2))
  else 0

variable (R) in
/-- The edge of the cube at a crossing read backwards, as a map of chains. -/
def crossingBack (D : LinkDiagram) (a : Fin D.numCrossings) :
    Module.End R (Chains R D) :=
  stateBlocks (backBlock R a)

open scoped Classical in
/-- The backwards edge at a crossing before and after the differential. -/
theorem sum_edgeBlock_mul_backBlock (hD : D.IsPlanar) (a : Fin D.numCrossings)
    (B B'' : Finset (Fin D.numCrossings)) :
    (∑ B', edgeBlock R B B' * backBlock R a B' B'') +
        ∑ B', backBlock R a B B' * edgeBlock R B' B'' =
      dotBlock R (.inl (a, 0)) B B'' + dotBlock R (.inl (a, 2)) B B'' := by
  let S : ∀ (c : Fin D.numCrossings) (B B' : Finset (Fin D.numCrossings)),
      Matrix (Labelling (D.circleSetoid B)) (Labelling (D.circleSetoid B')) R := fun c B B' =>
    saddleMatrix 0 0 (D.circleSetoid B) (D.circleSetoid B') (.inl (c, 0)) (.inl (c, 2))
  let F : Fin D.numCrossings → Matrix (Labelling (D.circleSetoid B))
      (Labelling (D.circleSetoid B'')) R := fun b =>
    if b ∉ B ∧ a ∈ insert b B ∧ B'' = (insert b B).erase a then
      (crossingSign R b B * crossingSign R a (insert b B)) •
        (S b B (insert b B) * S a (insert b B) B'')
    else 0
  let G : Fin D.numCrossings → Matrix (Labelling (D.circleSetoid B))
      (Labelling (D.circleSetoid B'')) R := fun b =>
    if a ∈ B ∧ b ∉ B.erase a ∧ B'' = insert b (B.erase a) then
      (crossingSign R a B * crossingSign R b (B.erase a)) •
        (S a B (B.erase a) * S b (B.erase a) B'')
    else 0
  have hF : (∑ B', edgeBlock R B B' * backBlock R a B' B'') = ∑ b, F b := by
    simp only [edgeBlock, Matrix.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single (insert b B)]
    · by_cases hb : b ∉ B
      swap
      · rw [if_neg fun h => hb h.1, Matrix.zero_mul]
        exact (if_neg fun h => hb h.1).symm
      rw [if_pos ⟨hb, rfl⟩, backBlock]
      by_cases h : a ∈ insert b B ∧ B'' = (insert b B).erase a
      · rw [if_pos h, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        exact (if_pos ⟨hb, h⟩).symm
      · rw [if_neg h, Matrix.mul_zero]
        exact (if_neg fun h' => h h'.2).symm
    · exact fun B' _ h => by rw [if_neg fun h' => h h'.2, Matrix.zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  have hG : (∑ B', backBlock R a B B' * edgeBlock R B' B'') = ∑ b, G b := by
    rw [Finset.sum_eq_single (B.erase a), backBlock, edgeBlock, Matrix.mul_sum]
    · refine Finset.sum_congr rfl fun b _ => ?_
      by_cases ha : a ∈ B
      swap
      · rw [if_neg fun h => ha h.1, Matrix.zero_mul]
        exact (if_neg fun h => ha h.1).symm
      rw [if_pos ⟨ha, rfl⟩]
      by_cases h : b ∉ B.erase a ∧ B'' = insert b (B.erase a)
      · rw [if_pos h, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        exact (if_pos ⟨ha, h⟩).symm
      · rw [if_neg h, Matrix.mul_zero]
        exact (if_neg fun h' => h h'.2).symm
    · exact fun B' _ h => by rw [backBlock, if_neg fun h' => h h'.2, Matrix.zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [hF, hG, ← Finset.sum_add_distrib, Finset.sum_eq_single a]
  · by_cases ha : a ∈ B
    · have hF0 : F a = 0 := if_neg fun h => h.1 ha
      rw [hF0, zero_add]
      by_cases hB : B = B''
      · subst hB
        refine (if_pos ⟨ha, Finset.notMem_erase a B, (Finset.insert_erase ha).symm⟩).trans ?_
        have hs : IsSaddle (D.circleSetoid B) (D.circleSetoid (B.erase a)) (.inl (a, 0))
            (.inl (a, 2)) := by
          refine Or.symm ?_
          have h := hD.isSaddle (Finset.notMem_erase a B)
          rw [Finset.insert_erase ha] at h
          exact h
        rw [crossingSign_erase_self, crossingSign_mul_self, one_smul, dotBlock_self, dotBlock_self]
        have h := saddleMatrix_mul_saddleMatrix_swap (0 : R) 0 hs
        rw [handleMatrix, zero_smul, sub_zero] at h
        convert h
      · refine (if_neg fun h => hB ?_).trans (by rw [dotBlock_of_ne _ hB, dotBlock_of_ne _ hB,
          add_zero])
        rw [h.2.2, Finset.insert_erase ha]
    · have hG0 : G a = 0 := if_neg fun h => ha h.1
      rw [hG0, add_zero]
      by_cases hB : B = B''
      · subst hB
        refine (if_pos ⟨ha, Finset.mem_insert_self a B, (Finset.erase_insert ha).symm⟩).trans ?_
        rw [crossingSign_insert_self, crossingSign_mul_self, one_smul, dotBlock_self, dotBlock_self]
        have h := saddleMatrix_mul_saddleMatrix_swap (0 : R) 0 (hD.isSaddle ha)
        rw [handleMatrix, zero_smul, sub_zero] at h
        convert h
      · refine (if_neg fun h => hB ?_).trans (by rw [dotBlock_of_ne _ hB, dotBlock_of_ne _ hB,
          add_zero])
        rw [h.2.2, Finset.erase_insert ha]
  · intro b _ hba
    by_cases h : b ∉ B ∧ a ∈ B ∧ B'' = insert b (B.erase a)
    · obtain ⟨hb, ha, rfl⟩ := h
      have hb' : b ∉ B.erase a := fun h => hb (Finset.mem_of_mem_erase h)
      have he : (insert b B).erase a = insert b (B.erase a) :=
        Finset.erase_insert_of_ne hba
      have h₂ : IsSaddle (D.circleSetoid (insert b B)) (D.circleSetoid (insert b (B.erase a)))
          (.inl (a, 0)) (.inl (a, 2)) := by
        refine Or.symm ?_
        have hn : a ∉ insert b (B.erase a) := by simp [hba.symm]
        have h := hD.isSaddle hn
        rwa [Finset.insert_comm, Finset.insert_erase ha] at h
      have h₃ : IsSaddle (D.circleSetoid B) (D.circleSetoid (B.erase a))
          (.inl (a, 0)) (.inl (a, 2)) := by
        refine Or.symm ?_
        have h := hD.isSaddle (Finset.notMem_erase a B)
        rw [Finset.insert_erase ha] at h
        exact h
      refine (congrArg₂ (· + ·) (if_pos ⟨hb, Finset.mem_insert_of_mem ha, he.symm⟩)
        (if_pos ⟨ha, hb', rfl⟩)).trans ?_
      rw [crossingSign_square ha hb, neg_smul, neg_add_eq_zero]
      refine congrArg (fun M => _ • M) ?_
      convert saddleMatrix_square (0 : R) 0 (hD.isSaddle hb) h₂ h₃ (hD.isSaddle hb')
    · have hF0 : F b = 0 := if_neg fun h' => h ⟨h'.1,
        (Finset.mem_insert.1 h'.2.1).resolve_left hba.symm,
        h'.2.2.trans (Finset.erase_insert_of_ne hba)⟩
      have hG0 : G b = 0 := if_neg fun h' => h
        ⟨fun hb => h'.2.1 (Finset.mem_erase.2 ⟨hba, hb⟩), h'.1, h'.2.2⟩
      rw [hF0, hG0, add_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

/-- **The dots at two opposite slots of a crossing add up to a null-homotopic map.** -/
theorem crossingBack_homotopy (D : LinkDiagram) (hD : D.IsPlanar) (a : Fin D.numCrossings) :
    khovanovDifferential R D ∘ₗ crossingBack R D a +
        crossingBack R D a ∘ₗ khovanovDifferential R D =
      pointDot R D (.inl (a, 0)) + pointDot R D (.inl (a, 2)) := by
  classical
  rw [khovanovDifferential, bracketDifferential_eq_stateBlocks hD, crossingBack,
    pointDot_eq_stateBlocks, pointDot_eq_stateBlocks, add_comm, stateBlocks_comp,
    stateBlocks_comp, stateBlocks_add, stateBlocks_add]
  exact congrArg stateBlocks (funext fun B => funext fun B'' =>
    sum_edgeBlock_mul_backBlock hD a B B'')

end Canon.LinkHomology

end
