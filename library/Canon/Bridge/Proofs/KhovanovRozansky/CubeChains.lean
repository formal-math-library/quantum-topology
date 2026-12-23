import Canon.Bridge.Proofs.KhovanovRozansky.CrossingSplitting
import Canon.Bridge.Proofs.KhovanovRozansky.Marks
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.MarkedLinkDiagram
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Projection

/-!
# The complex of a link diagram as the cube of chains of the other part of the library

With one mark on each arc and each circle, the tensor product that gives the complex of an
oriented link diagram is split over the resolutions of the translated code, and in coordinates
renamed along the marks the differentials, the gradings and the edges are those of that code's
cube, up to the sign rule of the cube.
-/

noncomputable section

open CategoryTheory MatrixFactorization
open _root_.KhovanovRozansky.complex (Piece piecesWith)

namespace Canon.Bridge.KhovanovRozansky

open Canon.LinkHomology.KhovanovRozansky (ResolutionChain numRows resolutionFirst resolutionSecond
  rowDegree basisDegree resolutionDifferential resolutionPart resolutionShift resolutionHeight
  edgeMap crossingMap localEntry localPart replacePart cornerVariable)
open _root_.KhovanovRozansky (linkOrientation)

variable (n : ℕ) (D : Diagram.PD) (o : D.Orientation)

/-- Whether the complex of a crossing starts with the oriented smoothing. -/
abbrev startsSmooth (c : D.Crossing) : Bool :=
  _root_.KhovanovRozansky.complex.isPositive (TangleB.PD.ofLinkCode D) (linkOrientation D o) c

/-- The parameters of the maps: one at the crossings that start with the oriented smoothing, zero
at the others. -/
def chiParameter (c : D.Crossing) : ℤ :=
  if startsSmooth D o c then 1 else 0

/-- The vertices of the cube are the resolutions, given by their wide edges. -/
def vertexEquiv : (Fin D.numCrossings → Bool) ≃ Finset (Fin D.numCrossings) where
  toFun t := Finset.univ.filter fun c => (startsSmooth D o c == t c) = true
  invFun s c := startsSmooth D o c == decide (c ∈ s)
  left_inv t := by
    funext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.decide_eq_true]
    cases startsSmooth D o c <;> cases t c <;> rfl
  right_inv s := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    cases startsSmooth D o c <;> by_cases h : c ∈ s <;> simp [h]

theorem mem_vertexEquiv {t : Fin D.numCrossings → Bool} {c : Fin D.numCrossings} :
    c ∈ vertexEquiv D o t ↔ (startsSmooth D o c == t c) = true := by
  simp [vertexEquiv]

/-- The coordinates renamed along the marks. -/
def renameChain : (Finset (Fin (numRows (D.toLinkDiagram o))) →
      MvPolynomial ((fullMarking D).Mark (linkOrientation D o)) ℚ) ≃ₗ[ℚ]
    ResolutionChain (D.toLinkDiagram o) :=
  LinearEquiv.piCongrRight fun _ =>
    (MvPolynomial.renameEquiv ℚ (markEquiv D o)).toLinearEquiv

theorem renameChain_apply (f : Finset (Fin (numRows (D.toLinkDiagram o))) →
    MvPolynomial ((fullMarking D).Mark (linkOrientation D o)) ℚ)
    (U : Finset (Fin (numRows (D.toLinkDiagram o)))) :
    renameChain D o f U = MvPolynomial.renameEquiv ℚ (markEquiv D o) (f U) :=
  rfl

/-- Renaming variables keeps the degree. -/
theorem hasDegree_renameEquiv_iff {σ : Type} {τ : Type*} (f : σ ≃ τ) (p : MvPolynomial σ ℚ)
    (d : ℤ) :
    Canon.LinkHomology.KhovanovRozansky.HasDegree (MvPolynomial.renameEquiv ℚ f p) d ↔
      MatrixFactorization.HasDegree p d := by
  have hw : ∀ m : σ →₀ ℕ, Finsupp.weight (fun _ => (2 : ℤ)) m =
      2 * ((m.mapDomain f).degree : ℤ) := fun m => by
    rw [Finsupp.degree_mapDomain, Finsupp.weight_apply, Finsupp.degree_apply]
    simp [Finsupp.sum, Finset.mul_sum, mul_comm]
  have hcoeff : ∀ m : σ →₀ ℕ, (MvPolynomial.renameEquiv ℚ f p).coeff (m.mapDomain f) = p.coeff m :=
    fun m => MvPolynomial.coeff_rename_mapDomain f f.injective p m
  constructor
  · intro h m hm
    rw [hw]
    exact h _ (by rw [hcoeff]; exact hm)
  · intro h m hm
    have e : m = (m.mapDomain f.symm).mapDomain f := by
      rw [← Finsupp.mapDomain_comp, Equiv.self_comp_symm, Finsupp.mapDomain_id]
    rw [e, hcoeff] at hm
    rw [e, ← hw]
    exact h hm

/-- The variables next to a crossing. -/
theorem rename_cornerMarks (c : D.Crossing) (k : Fin 4) :
    MvPolynomial.renameEquiv ℚ (markEquiv D o) (MvPolynomial.X (cornerMarks D o c k)) =
      cornerVariable (D.toLinkDiagram o) c k :=
  (MvPolynomial.rename_X _ _).trans (congrArg MvPolynomial.X (markEquiv_cornerMarks D o c k))

/-- The variable of a circle. -/
theorem rename_loopMark (l : Fin D.loops) :
    MvPolynomial.renameEquiv ℚ (markEquiv D o) (MvPolynomial.X (markMap D o (.inr l))) =
      MvPolynomial.X (.inr l) :=
  (MvPolynomial.rename_X _ _).trans (congrArg MvPolynomial.X
    ((Equiv.symm_apply_eq _).2 rfl))

/-- The first column of the rows of a vertex. -/
theorem rename_first (t : Fin D.numCrossings → Bool) (r : Fin (numRows (D.toLinkDiagram o))) :
    MvPolynomial.renameEquiv ℚ (markEquiv D o)
        (blockVec (fun c => crossingFst n (startsSmooth D o c == t c) (cornerMarks D o c))
          (fun l : Fin D.loops => Canon.LinkHomology.KhovanovRozansky.arcPolynomial n
            (MvPolynomial.X (markMap D o (.inr l))) (MvPolynomial.X (markMap D o (.inr l)))) r) =
      resolutionFirst (D.toLinkDiagram o) n (vertexEquiv D o t) r := by
  refine (apply_blockVec (MvPolynomial.renameEquiv ℚ (markEquiv D o))
    (A' := fun c => if c ∈ vertexEquiv D o t then
        ![Canon.LinkHomology.KhovanovRozansky.wideEdgeFirst n (cornerVariable (D.toLinkDiagram o) c 0)
            (cornerVariable (D.toLinkDiagram o) c 1) (cornerVariable (D.toLinkDiagram o) c 2)
            (cornerVariable (D.toLinkDiagram o) c 3),
          Canon.LinkHomology.KhovanovRozansky.wideEdgeSecond n
            (cornerVariable (D.toLinkDiagram o) c 0) (cornerVariable (D.toLinkDiagram o) c 1)
            (cornerVariable (D.toLinkDiagram o) c 2) (cornerVariable (D.toLinkDiagram o) c 3)]
      else
        ![Canon.LinkHomology.KhovanovRozansky.arcPolynomial n
            (cornerVariable (D.toLinkDiagram o) c 0) (cornerVariable (D.toLinkDiagram o) c 3),
          Canon.LinkHomology.KhovanovRozansky.arcPolynomial n
            (cornerVariable (D.toLinkDiagram o) c 1) (cornerVariable (D.toLinkDiagram o) c 2)])
    (a₀' := fun l => Canon.LinkHomology.KhovanovRozansky.arcPolynomial n
      (MvPolynomial.X (.inr l)) (MvPolynomial.X (.inr l))) (fun c u => ?_) (fun l => ?_) r).trans
    rfl
  · simp only [crossingFst]
    refine (Canon.LinkHomology.KhovanovRozansky.Marking.map_crossingFirst
      (MvPolynomial.renameEquiv ℚ (markEquiv D o)).toRingEquiv.toRingHom n
      (x' := cornerVariable (D.toLinkDiagram o) c) (rename_cornerMarks D o c) u).trans ?_
    simp [mem_vertexEquiv]
  · exact (Canon.LinkHomology.KhovanovRozansky.map_arcPolynomial _ _ _ _).trans
      (congrArg₂ _ (rename_loopMark D o l) (rename_loopMark D o l))

/-- The second column of the rows of a vertex. -/
theorem rename_second (t : Fin D.numCrossings → Bool) (r : Fin (numRows (D.toLinkDiagram o))) :
    MvPolynomial.renameEquiv ℚ (markEquiv D o)
        (blockVec (fun c => crossingSnd (startsSmooth D o c == t c) (cornerMarks D o c))
          (fun l : Fin D.loops => MvPolynomial.X (markMap D o (.inr l)) -
            MvPolynomial.X (markMap D o (.inr l))) r) =
      resolutionSecond (D.toLinkDiagram o) (vertexEquiv D o t) r := by
  refine (apply_blockVec (MvPolynomial.renameEquiv ℚ (markEquiv D o))
    (A' := fun c => if c ∈ vertexEquiv D o t then
        ![cornerVariable (D.toLinkDiagram o) c 0 + cornerVariable (D.toLinkDiagram o) c 1 -
            cornerVariable (D.toLinkDiagram o) c 2 - cornerVariable (D.toLinkDiagram o) c 3,
          cornerVariable (D.toLinkDiagram o) c 0 * cornerVariable (D.toLinkDiagram o) c 1 -
            cornerVariable (D.toLinkDiagram o) c 2 * cornerVariable (D.toLinkDiagram o) c 3]
      else
        ![cornerVariable (D.toLinkDiagram o) c 0 - cornerVariable (D.toLinkDiagram o) c 3,
          cornerVariable (D.toLinkDiagram o) c 1 - cornerVariable (D.toLinkDiagram o) c 2])
    (a₀' := fun _ => 0) (fun c u => ?_) (fun l => ?_) r).trans rfl
  · simp only [crossingSnd]
    refine (Canon.LinkHomology.KhovanovRozansky.Marking.map_crossingSecond
      (MvPolynomial.renameEquiv ℚ (markEquiv D o)).toRingEquiv.toRingHom
      (x' := cornerVariable (D.toLinkDiagram o) c) (rename_cornerMarks D o c) u).trans ?_
    simp [mem_vertexEquiv]
  · rw [sub_self, map_zero]

/-- The degrees of the rows of a vertex. -/
theorem rowDegree_vertex (t : Fin D.numCrossings → Bool) :
    blockVec (fun c => crossingDeg n (startsSmooth D o c == t c))
        (fun _ : Fin D.loops => 1 - (n : ℤ)) =
      rowDegree (D.toLinkDiagram o) n (vertexEquiv D o t) := by
  funext r
  refine (apply_blockVec id
    (A' := fun c u => if c ∈ vertexEquiv D o t ∧ u = 1 then 3 - (n : ℤ) else 1 - (n : ℤ))
    (a₀' := fun _ => 1 - (n : ℤ)) (fun c u => ?_) (fun _ => rfl) r).trans rfl
  simp only [id, crossingDeg, mem_vertexEquiv]

/-- The degree of a vertex is the height of its resolution. -/
theorem height_vertex (t : Fin D.numCrossings → Bool) :
    (∑ c, if startsSmooth D o c == t c then (if startsSmooth D o c then (1 : ℤ) else -1) else 0) =
      resolutionHeight (D.toLinkDiagram o) (vertexEquiv D o t) := by
  refine Eq.trans ?_ (Finset.sum_filter _ _).symm
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [show (D.toLinkDiagram o).isPositive c = !startsSmooth D o c by
    simp [startsSmooth, isPositive_eq]]
  cases startsSmooth D o c <;> rfl

/-- The shift of a vertex is that of its resolution, lowered by one for each wide edge. -/
theorem shift_vertex (t : Fin D.numCrossings → Bool) :
    ∑ c, crossingShift n (startsSmooth D o c) (startsSmooth D o c == t c) =
      resolutionShift n (D.toLinkDiagram o) (vertexEquiv D o t) -
        ((vertexEquiv D o t).card : ℤ) := by
  have hcard : ((vertexEquiv D o t).card : ℤ) =
      ∑ c, if startsSmooth D o c == t c then (1 : ℤ) else 0 := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact (Finset.sum_filter _ _).trans (by simp)
  rw [hcard]
  unfold Canon.LinkHomology.KhovanovRozansky.resolutionShift
  refine Eq.trans (Finset.sum_congr rfl fun c _ => ?_) (Finset.sum_sub_distrib _ _)
  rw [show (D.toLinkDiagram o).isPositive c = !startsSmooth D o c by
    simp [startsSmooth, isPositive_eq]]
  have hm := mem_vertexEquiv D o (t := t) (c := c)
  simp only [crossingShift]
  by_cases h : (startsSmooth D o c == t c) = true
  · rw [if_pos h, if_pos (show (startsSmooth D o c == t c) = true from h)]
    cases startsSmooth D o c <;> simp <;> exact fun h' => absurd (hm.2 h) h'
  · rw [if_neg h, if_neg h]
    cases startsSmooth D o c <;> simp <;> exact mt hm.1 h

/-- The sign of the degrees before a crossing is minus one to the number of wide edges before
it. -/
theorem sign_vertex {α : Type*} (s : Finset α) (p : α → Bool) (d : α → ℤ)
    (hd : ∀ a, (d a = if p a then 1 else 0) ∨ d a = if p a then -1 else 0) :
    ((∑ a ∈ s, d a).negOnePow : ℤ) = (-1) ^ (s.filter fun a => p a = true).card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Int.negOnePow_add, Units.val_mul, ih, Finset.filter_insert]
    rcases hd a with h | h <;> cases hp : p a <;> simp [h, hp, ha, pow_succ, mul_comm]

/-- The matrix at a crossing, renamed. -/
theorem rename_crossingEntry (c : D.Crossing) (L T : Finset (Fin 2)) :
    MvPolynomial.renameEquiv ℚ (markEquiv D o)
        (crossingEntry n (startsSmooth D o c) (cornerMarks D o c) L T) =
      localEntry
        (if (D.toLinkDiagram o).isPositive c then
          Canon.LinkHomology.KhovanovRozansky.chiOne n (cornerVariable (D.toLinkDiagram o) c 0)
            (cornerVariable (D.toLinkDiagram o) c 1) (cornerVariable (D.toLinkDiagram o) c 2)
            (cornerVariable (D.toLinkDiagram o) c 3)
        else
          Canon.LinkHomology.KhovanovRozansky.chiZero n (cornerVariable (D.toLinkDiagram o) c 0)
            (cornerVariable (D.toLinkDiagram o) c 1) (cornerVariable (D.toLinkDiagram o) c 2)
            (cornerVariable (D.toLinkDiagram o) c 3)) L T := by
  have hP : startsSmooth D o c = true ↔ (D.toLinkDiagram o).isPositive c = false := by
    simp [startsSmooth, isPositive_eq]
  have key : ∀ p, ((if startsSmooth D o c = true then
        Canon.LinkHomology.KhovanovRozansky.chiZero n (MvPolynomial.X (cornerMarks D o c 0))
          (MvPolynomial.X (cornerMarks D o c 1)) (MvPolynomial.X (cornerMarks D o c 2))
          (MvPolynomial.X (cornerMarks D o c 3))
      else
        Canon.LinkHomology.KhovanovRozansky.chiOne n (MvPolynomial.X (cornerMarks D o c 0))
          (MvPolynomial.X (cornerMarks D o c 1)) (MvPolynomial.X (cornerMarks D o c 2))
          (MvPolynomial.X (cornerMarks D o c 3))) p).map
        (MvPolynomial.renameEquiv ℚ (markEquiv D o)).toRingEquiv.toRingHom = _ :=
    Canon.LinkHomology.KhovanovRozansky.Marking.map_chi
      (x := fun k => MvPolynomial.X (cornerMarks D o c k)) _ n hP
      (x' := cornerVariable (D.toLinkDiagram o) c) (rename_cornerMarks D o c)
  unfold crossingEntry localEntry
  split
  · rw [← key]
    rfl
  · exact map_zero _

/-- The tensor product of the pieces of a diagram with one mark on each arc and circle is split
over the resolutions of the translated code, and in the renamed coordinates it is its cube. -/
theorem exists_splitting_linkDiagram :
    ∃ (S : Splitting (Piece.tensorList (piecesWith n (TangleB.PD.ofLinkCode D)
        (linkOrientation D o) (fullMarking D) (chiParameter D o))).2
          (Fin D.numCrossings → Bool))
      (Φ : ∀ t, (S.obj t).carrier ≃ₗ[MvPolynomial ((fullMarking D).Mark (linkOrientation D o)) ℚ]
        (Finset (Fin (numRows (D.toLinkDiagram o))) →
          MvPolynomial ((fullMarking D).Mark (linkOrientation D o)) ℚ)),
      (∀ t x, renameChain D o (Φ t ((S.obj t).d x)) =
        resolutionDifferential (D.toLinkDiagram o) n (vertexEquiv D o t)
          (renameChain D o (Φ t x))) ∧
      (∀ t e j x, (S.obj t).IsHomogeneous e j x ↔ renameChain D o (Φ t x) ∈
        resolutionPart (D.toLinkDiagram o) n (vertexEquiv D o t) e
          (j - resolutionShift n (D.toLinkDiagram o) (vertexEquiv D o t))) ∧
      (∀ t, S.deg t = resolutionHeight (D.toLinkDiagram o) (vertexEquiv D o t)) ∧
      (∀ t t', (∀ i, t i = false → t' ≠ Function.update t i true) → S.mat t t' = 0) ∧
      ∀ t i, t i = false → ∀ x,
        renameChain D o (Φ (Function.update t i true)
            ((S.mat t (Function.update t i true)).1 x)) =
          ((-1 : ℚ) ^ ((vertexEquiv D o t).filter fun l => l < i).card) •
            edgeMap n (D.toLinkDiagram o) i (renameChain D o (Φ t x)) := by
  classical
  choose S₀ R₀ hdeg₀ h0₀ hE₀ using fun c : D.Crossing =>
    exists_splitting_crossing (n := n) (startsSmooth D o c) (cornerMarks D o c)
  obtain ⟨S, C, hdeg, h0, hE⟩ := exists_splitting_cube
    (fun l : Fin D.loops => ⟨_, _root_.KhovanovRozansky.arcFactorizationB n
      (markMap D o (.inr l)) (markMap D o (.inr l))⟩)
    (fun l => Canon.LinkHomology.KhovanovRozansky.arcPolynomial n
      (MvPolynomial.X (markMap D o (.inr l))) (MvPolynomial.X (markMap D o (.inr l))))
    (fun l => MvPolynomial.X (markMap D o (.inr l)) - MvPolynomial.X (markMap D o (.inr l)))
    (fun _ => 1 - (n : ℤ)) (fun l => ⟨arcCoord _ _⟩)
    (fun c => ⟨_root_.KhovanovRozansky.complex.crossingPieceWith n (TangleB.PD.ofLinkCode D)
      (linkOrientation D o) (fullMarking D) (chiParameter D o) c, S₀ c⟩)
    (fun c b => crossingFst n (startsSmooth D o c == b) (cornerMarks D o c))
    (fun c b => crossingSnd (startsSmooth D o c == b) (cornerMarks D o c))
    (fun c b => crossingDeg n (startsSmooth D o c == b))
    (fun c b => crossingShift n (startsSmooth D o c) (startsSmooth D o c == b)) R₀
    (fun c => crossingEntry n (startsSmooth D o c) (cornerMarks D o c))
    h0₀ (fun c => localEntry_ne_zero _) hE₀
    (piecesWith n (TangleB.PD.ofLinkCode D) (linkOrientation D o) (fullMarking D)
      (chiParameter D o))
    (by
      rw [piecesWith, marklessLoops_fullMarking, arcs_fullMarking, List.map_nil, List.append_nil,
        List.map_ofFn]
      rfl)
  refine ⟨S, fun t => (C t).toLin, fun t x => ?_, fun t e j x => ?_, fun t => ?_, h0,
    fun t i hi x => ?_⟩
  · funext U
    rw [renameChain_apply]
    erw [KoszulCoord.toLin_d]
    refine (Canon.LinkHomology.KhovanovRozansky.map_koszulDifferential
      (MvPolynomial.renameEquiv ℚ (markEquiv D o)).toRingEquiv.toRingHom _ _ _ U).trans ?_
    exact congrFun (congr (congrArg DFunLike.coe (congr (congrArg _
      (funext fun r => rename_first n D o t r)) (funext fun r => rename_second D o t r))) rfl) U
  · refine ((C t).isHomogeneous_iff e j x).trans (Iff.trans ?_
      Canon.LinkHomology.KhovanovRozansky.mem_resolutionPart.symm)
    refine forall_congr' fun U => and_congr (imp_congr_right fun _ =>
      (map_eq_zero_iff (MvPolynomial.renameEquiv ℚ (markEquiv D o))
        (AlgEquiv.injective _)).symm) ?_
    refine Iff.trans (Iff.of_eq (congrArg (MatrixFactorization.HasDegree ((C t).toLin x U)) ?_))
      (hasDegree_renameEquiv_iff (markEquiv D o) _ _).symm
    refine (congrArg₂ (fun a b : ℤ => j - a - b) (shift_vertex n D o t)
      (Finset.sum_congr rfl fun r _ => congrFun (rowDegree_vertex n D o t) r)).trans ?_
    show _ = _ - (_ - _)
    rw [sub_sub, sub_sub, ← add_sub_assoc]
    exact congrArg _ (sub_add_eq_add_sub _ _ _)
  · rw [hdeg]
    refine Eq.trans ?_ (height_vertex D o t)
    exact Finset.sum_congr rfl fun c _ => hdeg₀ c (t c)
  · funext U
    refine (congrArg (MvPolynomial.renameEquiv ℚ (markEquiv D o)) (hE t i hi x U)).trans ?_
    rw [map_mul, map_sum, map_intCast, sign_vertex _ (fun l => startsSmooth D o l == t l) _ fun l => by
      rw [hdeg₀]
      cases startsSmooth D o l <;> simp]
    have hs : ((Finset.univ.filter (· < i)).filter fun l =>
        (startsSmooth D o l == t l) = true) = (vertexEquiv D o t).filter fun l => l < i := by
      ext l
      simp [mem_vertexEquiv, and_comm]
    rw [hs, Pi.smul_apply, MvPolynomial.smul_eq_C_mul, map_pow, map_neg, map_one]
    push_cast
    refine congrArg (_ * ·) (Finset.sum_congr rfl fun T _ => ?_)
    rw [map_mul, rename_crossingEntry]
    rfl

end Canon.Bridge.KhovanovRozansky
