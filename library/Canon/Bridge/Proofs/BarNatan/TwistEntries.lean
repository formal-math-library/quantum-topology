/-
The entries of relabellings and Morse steps under the twists.
-/
import Canon.Bridge.Proofs.BarNatan.TwistCylinders

/-!
# Entries of relabellings and Morse steps commute with the twists

The formal maps of relabellings, births, deaths and saddles are cylinders on the circles away from
the change.  So their entries commute with the twists by two labellings that agree away from the
change and vanish at it, up to one sign for each step.

## Main results

* `Canon.LinkHomology.commutesWithTwist_relabelEntry`,
  `Canon.LinkHomology.commutesWithTwist_birthEntry`,
  `Canon.LinkHomology.commutesWithTwist_deathEntry`,
  `Canon.LinkHomology.commutesWithTwist_saddleEntry`.
-/

set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory

namespace Canon.LinkHomology

open _root_.Canon.BarNatan UnorientedVirtualTangleDiagram

variable {D D' : LinkDiagram} {δ : MarkedPoint D.toUnorientedDiagram → Bool}
  {δ' : MarkedPoint D'.toUnorientedDiagram → Bool}

/-- A code is matched with itself by keeping every point. -/
theorem mapPoint_id_inr (p : MarkedPoint D.toUnorientedDiagram) :
    mapPoint id Sum.inr p = p := by
  rcases p with x | k <;> rfl

/-- A state matches its image. -/
theorem statesMatch_image {e : Fin D.numCrossings → Fin D'.numCrossings}
    (he : Function.Injective e) (B : Finset (Fin D.numCrossings)) :
    StatesMatch δ e B (B.image e) :=
  fun _ _ => (Finset.mem_image.trans ⟨fun ⟨_, h, hc⟩ => he hc ▸ h, fun h => ⟨_, h, rfl⟩⟩).symm

/-- An unlabelled crossing may be added to a matching state. -/
theorem StatesMatch.insert {e : Fin D.numCrossings → Fin D'.numCrossings}
    {B : Finset (Fin D.numCrossings)} {B' : Finset (Fin D'.numCrossings)}
    (hB : StatesMatch δ e B B') {a : Fin D'.numCrossings}
    (ha : ∀ c, δ (.inl (c, 0)) = true → e c ≠ a) : StatesMatch δ e B (Insert.insert a B') :=
  fun c hc => (hB c hc).trans
    ⟨Finset.mem_insert_of_mem, fun h => (Finset.mem_insert.1 h).resolve_left (ha c hc)⟩

variable (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)

/-- A labelling matches itself with sign one. -/
theorem matchSign_self : matchSign hD hD δ δ = 1 := by
  simp [matchSign]

/-- The labelled pieces of two relabelled codes correspond. -/
theorem labelledMatch_relabel (M : D.Relabelling D') (hc : ∀ p, δ' (M.point p) = δ p) :
    LabelledMatch δ δ' M.crossing fun k => .inr (M.circle k) where
  label p h := by rcases p with x | k <;> exact (hc _).trans h
  cover q h := by
    rcases q with ⟨c, i⟩ | k
    · have e : M.point (.inl (M.crossing.symm c, i)) = .inl (c, i) :=
        congrArg (fun d => Sum.inl (d, i)) (M.crossing.apply_symm_apply c)
      exact ⟨_, (hc _).symm.trans (e ▸ h), e⟩
    · have e : M.point (.inr (M.circle.symm k)) = .inr k :=
        congrArg Sum.inr (M.circle.apply_symm_apply k)
      exact ⟨_, (hc _).symm.trans (e ▸ h), e⟩
  injective _ _ _ _ h := M.crossing.injective h
  edge x _ := (M.edge_eq x).symm
  circle k _ := ⟨_, rfl⟩
  circle_injective _ _ _ _ h := M.circle.injective (Sum.inr_injective h)

/-- The entries of a relabelling commute with the twists. -/
theorem commutesWithTwist_relabelEntry (M : D.Relabelling D') (hδ : D.IsPieceLabelling δ)
    (hδ' : D'.IsPieceLabelling δ') (hc : ∀ p, δ' (M.point p) = δ p)
    (B : Finset (Fin D.numCrossings)) (B' : Finset (Fin D'.numCrossings)) :
    CommutesWithTwist hD hD' (matchSign hD hD' δ δ') δ δ'
      (MovieStep.relabelEntry ℤ hD hD' M B B') := by
  unfold MovieStep.relabelEntry
  split_ifs with h
  · subst h
    refine (congrArg (CommutesWithTwist hD hD' (matchSign hD hD' δ δ') δ δ')
      (int_smul_eq_zsmul _ _ _)).mpr (CommutesWithTwist.zsmul ?_ _)
    have e : ∀ p, mapPoint M.crossing (fun k => .inr (M.circle k)) p = M.point p := fun p => by
      rcases p with x | k <;> rfl
    exact (labelledMatch_relabel M hc).commutesWithTwist_pointSurface hD hD' hδ hδ'
      (statesMatch_image M.crossing.injective B) _ ∅
      (fun p q h => h ▸ (hc p).symm) (fun p q _ h => by rw [h, e p]) (fun p _ => e p) (by simp)
  · exact commutesWithTwist_zero

/-- The labelled pieces of a code correspond to those of the code with one more circle, when that
is not labelled. -/
theorem labelledMatch_addCircle {ε : MarkedPoint D.addCircle.toUnorientedDiagram → Bool}
    (hc : ∀ p, ε (keptPoint D p) = δ p)
    (hlast : ε (.inr (Fin.last D.numFreeCircles)) = false) :
    LabelledMatch (D' := D.addCircle) δ ε id
      fun k : Fin D.numFreeCircles => .inr (k.castSucc : Fin (D.numFreeCircles + 1)) where
  label p h := by rcases p with x | k <;> exact (hc _).trans h
  cover q h := by
    rcases q with x | k
    · exact ⟨.inl x, (hc (.inl x)).symm.trans h, rfl⟩
    · revert h
      revert k
      show ∀ k : Fin (D.numFreeCircles + 1), _
      intro k
      induction k using Fin.lastCases with
      | last => exact fun h => absurd (hlast.symm.trans h) Bool.false_ne_true
      | cast i => exact fun h => ⟨.inr i, (hc (.inr i)).symm.trans h, rfl⟩
  injective _ _ _ _ h := h
  edge _ _ := rfl
  circle k _ := ⟨_, rfl⟩
  circle_injective _ _ _ _ h := Fin.castSucc_injective _ (Sum.inr_injective h)

variable {ε : MarkedPoint D.addCircle.toUnorientedDiagram → Bool}
  (hE : (VirtualTangleDiagram.ofLinkDiagram D.addCircle).IsPlanar)
  (hδ : D.IsPieceLabelling δ) (hε : D.addCircle.IsPieceLabelling ε)
  (hc : ∀ p, ε (keptPoint D p) = δ p) (hlast : ε (.inr (Fin.last D.numFreeCircles)) = false)

include hδ hε hc hlast

/-- The entries of a birth commute with the twists. -/
theorem commutesWithTwist_birthEntry (B B' : Finset (Fin D.numCrossings)) :
    CommutesWithTwist (B := B) (B' := B') hD hE (matchSign hD hE δ ε) δ ε
      (MovieStep.birthEntry ℤ hD hE B B') := by
  unfold MovieStep.birthEntry
  split_ifs with h
  · subst h
    have e : ∀ p, mapPoint (D := D.toUnorientedDiagram) (D' := D.addCircle.toUnorientedDiagram) id
        (fun k : Fin D.numFreeCircles => .inr (k.castSucc : Fin (D.numFreeCircles + 1))) p =
          keptPoint D p := fun p => by rcases p with x | k <;> rfl
    exact (labelledMatch_addCircle hc hlast).commutesWithTwist_pointSurface hD hE hδ hε
      (fun _ _ => Iff.rfl) _ ∅ (fun p q h => h ▸ (hc p).symm)
      (fun p q _ h => by rw [h, e p]) (fun p _ => e p) (by simp)
  · exact commutesWithTwist_zero

/-- The entries of a death commute with the twists. -/
theorem commutesWithTwist_deathEntry (B B' : Finset (Fin D.numCrossings)) :
    CommutesWithTwist (B := B) (B' := B') hE hD (matchSign hE hD ε δ) ε δ
      (MovieStep.deathEntry ℤ hD hE B B') := by
  unfold MovieStep.deathEntry
  split_ifs with h
  · subst h
    have e : ∀ p, mapPoint (D := D.toUnorientedDiagram) (D' := D.addCircle.toUnorientedDiagram) id
        (fun k : Fin D.numFreeCircles => .inr (k.castSucc : Fin (D.numFreeCircles + 1))) p =
          keptPoint D p := fun p => by rcases p with x | k <;> rfl
    exact (labelledMatch_addCircle hc hlast).commutesWithTwist_pointSurface_rev hD hE hδ hε
      (fun _ _ => Iff.rfl) _ ∅ (fun q p h => h ▸ hc p)
      (fun q p _ h => by rw [h, e p]) (fun p _ => e p) (by simp)
  · exact commutesWithTwist_zero

omit hδ hε hc hlast

variable {b : D.SaddleBand} {η : MarkedPoint (D.saddle b).toUnorientedDiagram → Bool}

/-- Every point after a saddle comes from one before it or is the second side of the band. -/
theorem point_or_eq_newEnds (q : MarkedPoint (D.saddle b).toUnorientedDiagram) :
    (∃ p, b.point p = q) ∨ q = b.newEnds.2 := by
  rcases q with y | j
  · exact .inl ⟨.inl y, by cases b <;> rfl⟩
  revert j
  show ∀ j : Fin b.numFreeCircles, _
  cases b with
  | betweenEdges x u hx hu ne inFace => exact fun j => .inl ⟨.inr j, rfl⟩
  | edgeCircle x i =>
    intro j
    refine .inl ⟨.inr ((skipEquiv i).symm j : Fin D.numFreeCircles), ?_⟩
    show (if h : _ then _ else _) = _
    rw [dif_neg ((skipEquiv i).symm j).2]
    exact congrArg Sum.inr ((skipEquiv i).apply_symm_apply j)
  | onEdge x =>
    intro j
    induction j using Fin.lastCases with
    | last => exact .inr rfl
    | cast i => exact .inl ⟨.inr i, rfl⟩
  | betweenCircles i j' ne =>
    intro j
    refine .inl ⟨.inr ((skipEquiv j').symm j : Fin D.numFreeCircles), ?_⟩
    show Sum.inr (if h : _ then _ else _) = _
    rw [dif_neg ((skipEquiv j').symm j).2]
    exact congrArg Sum.inr ((skipEquiv j').apply_symm_apply j)
  | onCircle i =>
    intro j
    induction j using Fin.lastCases with
    | last => exact .inr rfl
    | cast i => exact .inl ⟨.inr i, rfl⟩

/-- The first side of a band lies on its first end. -/
theorem newEnds_eq_point : b.newEnds.1 = b.point b.ends.1 := by
  cases b with
  | betweenCircles i j ne =>
    show _ = Sum.inr (if h : _ then _ else _)
    rw [dif_neg ne]
    rfl
  | _ => rfl

/-- The labelled pieces correspond across a saddle at unlabelled arcs. -/
theorem labelledMatch_saddle (hδ : D.IsPieceLabelling δ) (hc : ∀ p, η (b.point p) = δ p)
    (he : δ b.ends.1 = false ∧ δ b.ends.2 = false) (hn : η b.newEnds.2 = false) :
    LabelledMatch (D' := D.saddle b) δ η id fun k => b.point (.inr k) where
  label p h := by
    rcases p with x | k
    · have e : b.point (.inl x) = .inl x := by cases b <;> rfl
      exact ((congrArg η e).symm.trans (hc _)).trans h
    · exact (hc _).trans h
  cover q h := by
    obtain ⟨p, rfl⟩ := (point_or_eq_newEnds q).resolve_right
      fun e => Bool.false_ne_true ((e ▸ hn).symm.trans h)
    refine ⟨p, (hc p).symm.trans h, ?_⟩
    rcases p with x | k
    · cases b <;> rfl
    · rfl
  injective _ _ _ _ h := h
  edge x hx := by
    refine (?_ : b.rewire (D.edge x) = D.edge x)
    cases b with
    | betweenEdges x₀ u hx₀ hu ne inFace =>
      obtain ⟨h₁, h₂⟩ := he
      have hx' : δ (.inl (D.edge x)) = true := (hδ.edge x).trans hx
      have hn : ∀ y, δ (.inl y) = false → D.edge x ≠ y := fun y hy e =>
        Bool.false_ne_true (hy.symm.trans (e ▸ hx'))
      simp only [LinkDiagram.SaddleBand.rewire, Equiv.Perm.mul_apply]
      rw [Equiv.swap_apply_of_ne_of_ne (hn _ ((hδ.edge x₀).trans h₁))
          (hn _ ((hδ.edge u).trans h₂)), Equiv.swap_apply_of_ne_of_ne (hn _ h₁) (hn _ h₂)]
    | _ => rfl
  circle k hk := by
    cases b with
    | edgeCircle x i =>
      have hki : k ≠ i := fun e => Bool.false_ne_true (he.2.symm.trans (e ▸ hk))
      exact ⟨_, dif_neg hki⟩
    | _ => exact ⟨_, rfl⟩
  circle_injective k k' hk hk' h := by
    cases b with
    | edgeCircle x i =>
      have hki : ∀ {l}, δ (.inr l) = true → l ≠ i := fun hl e =>
        Bool.false_ne_true (he.2.symm.trans (e ▸ hl))
      have h' := Sum.inr_injective ((dif_neg (hki hk)).symm.trans (h.trans (dif_neg (hki hk'))))
      exact congrArg Subtype.val ((skipEquiv i).injective h')
    | betweenCircles i j ne =>
      have hkj : ∀ {l}, δ (.inr l) = true → l ≠ j := fun hl e =>
        Bool.false_ne_true (he.2.symm.trans (e ▸ hl))
      have h' := (dif_neg (hkj hk)).symm.trans ((Sum.inr_injective h).trans (dif_neg (hkj hk')))
      exact congrArg Subtype.val ((skipEquiv j).injective h')
    | betweenEdges x u hx hu ne inFace => exact Sum.inr_injective h
    | _ => exact Fin.castSucc_injective _ (Sum.inr_injective h)

/-- The entries of a saddle commute with the twists. -/
theorem commutesWithTwist_saddleEntry
    (hS : (VirtualTangleDiagram.ofLinkDiagram (D.saddle b)).IsPlanar)
    (hδ : D.IsPieceLabelling δ) (hη : (D.saddle b).IsPieceLabelling η)
    (hc : ∀ p, η (b.point p) = δ p) (he : δ b.ends.1 = δ b.ends.2)
    (hn : η b.newEnds.1 = η b.newEnds.2) (h₀ : δ b.ends.1 = false)
    (B B' : Finset (Fin D.numCrossings)) :
    CommutesWithTwist (B := B) (B' := B') hD hS (matchSign hD hS δ η) δ η
      (MovieStep.saddleEntry ℤ hD b hS B B') := by
  unfold MovieStep.saddleEntry
  split_ifs with h
  · subst h
    have hn₁ : η b.newEnds.1 = false := by rw [newEnds_eq_point, hc, h₀]
    have hends : ∀ p, p = b.ends.1 ∨ p = b.ends.2 → δ p = false := by
      rintro p (rfl | rfl)
      exacts [h₀, he.symm.trans h₀]
    have e : ∀ p, mapPoint (D := D.toUnorientedDiagram) (D' := (D.saddle b).toUnorientedDiagram) id
        (fun k => b.point (.inr k)) p = b.point p := fun p => by
      rcases p with x | k
      · cases b <;> rfl
      · rfl
    refine (labelledMatch_saddle hδ hc ⟨h₀, he.symm.trans h₀⟩
      (hn.symm.trans hn₁)).commutesWithTwist_pointSurface hD hS hδ hη
      (fun _ _ => Iff.rfl) _ ∅ (fun p q h => ?_) (fun p q hp h => ?_)
      (fun p _ => .inl (e p)) (by simp)
    · rcases h with rfl | ⟨hp, rfl | rfl⟩
      exacts [(hc p).symm, (hends p hp).trans hn₁.symm,
        (hends p hp).trans (hn₁.symm.trans hn)]
    · rcases h with rfl | ⟨h', -⟩
      · rw [e p]
      · exact absurd ((hends p h').symm.trans hp) Bool.false_ne_true
  · exact commutesWithTwist_zero

end Canon.LinkHomology

end
