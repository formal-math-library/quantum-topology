/-
The bigon of two antiparallel strands closed up around a ring.
-/
import Canon.BarNatan.Movie.Sanity
import Canon.ClarkMorrisonWalker.MoveOneTwo
import Canon.ClarkMorrisonWalker.StateSurface.Sanity
import Canon.Lemmas.ClarkMorrisonWalker.GlueLabels
import Canon.Lemmas.ClarkMorrisonWalker.SurfaceTransport

/-!
# The closed bigon of opposite directions

Two antiparallel strands closed up to one circle, the same with a bigon, the surfaces that add
the bigon, and the equality of their two composites with the saddles into the state of height one.

## Main results

* `ClarkMorrisonWalker.MoveOneTwoSanity.isHomeomorphic_bigon`.
-/

namespace ClarkMorrisonWalker.MoveOneTwoSanity

open BarNatan CategoryTheory Sum

section bigon

open MovieSanity

/-- Two antiparallel strands closed up around the ring to one circle. -/
noncomputable abbrev flatRing :
    Numbering (ring true) (solo (OrientedTangleDiagram.parallel true false)) :=
  (nonempty_numbering _ _).some

/-- The bigon of two antiparallel strands closed up around the ring: a circle folded over
itself. -/
noncomputable abbrev bigonRing :
    Numbering (ring true) (solo (OrientedTangleDiagram.bigon true false)) :=
  (nonempty_numbering _ _).some

/-- A state of the closed bigon smooths its two crossings differently. -/
abbrev IsMixed (a' : Fin bigonRing.frame.numCrossings → Bool) : Prop :=
  ∀ i, holeState (OrientedTangleDiagram.bigon true false) noPieces a' (Fin.rev i) =
    !holeState (OrientedTangleDiagram.bigon true false) noPieces a' i

/-- The seams of the second move on the closed bigon. -/
noncomputable abbrev bigonMate (a : Fin flatRing.frame.numCrossings → Bool)
    (a' : Fin bigonRing.frame.numCrossings → Bool) :
    RecordMark flatRing.frame a ⊕ RecordMark bigonRing.frame a' →
      RecordMark flatRing.frame a ⊕ RecordMark bigonRing.frame a' :=
  actMate (L := OrientedTangleDiagram.parallel true false)
    (L' := OrientedTangleDiagram.bigon true false) (ring true) noPieces flatRing.region
    flatRing.seam flatRing.isRegionGluing bigonRing.region bigonRing.seam bigonRing.isRegionGluing
    (Sum.map id fun x => (Fin.rev x.1, !x.2))

/-- The marks of a diagram at a state are finitely many. -/
local instance (X : OrientedTangleDiagram []) (a : Fin X.numCrossings → Bool) :
    Fintype (RecordMark X a) :=
  @instFintypeProd _ _ (Subtype.fintype fun c => IsDisoriented X a c) _

set_option synthInstance.maxSize 16384 in
/-- On the closed bigon the seams pair each sink with a source. -/
theorem bigonMate_pairs : ∀ a a', IsMixed a' → ∀ m : RecordMark flatRing.frame a ⊕
    RecordMark bigonRing.frame a', bigonMate a a' (bigonMate a a' m) = m ∧
      Sum.elim (fun x => x.2) (fun x => !x.2) (bigonMate a a' m) =
        !Sum.elim (fun x => x.2) (fun x => !x.2) m := by
  decide +kernel

/-- On the closed bigon the seams of a second move are seams between the smoothings. -/
theorem isSeamPairing_bigonMate (a : Fin flatRing.frame.numCrossings → Bool)
    (a' : Fin bigonRing.frame.numCrossings → Bool) (h : IsMixed a') :
    IsSeamPairing (Diagram.PD.stateMate (bigonMate a a')) := by
  have hk : ∀ {D D' : Diagram.PD} {o : D.Orientation} {o' : D'.Orientation} {s s'}
      (x : D.StateMark o s ⊕ D'.StateMark o' s'),
      EndMark.isEntry (Sum.map (D.markEquiv o s) (D'.markEquiv o' s') x) =
        Sum.elim (fun x => x.2) (fun x => !x.2) x := by
    rintro _ _ _ _ _ _ (⟨c, _ | _⟩ | ⟨c, _ | _⟩) <;> rfl
  refine ⟨fun m => ?_, fun m => ?_⟩
  · unfold Diagram.PD.stateMate
    simp only [Sum.map_map, Equiv.symm_comp_self, Sum.map_id_id, id_eq,
      (bigonMate_pairs a a' h _).1]
    simp only [Equiv.self_comp_symm, Sum.map_id_id, id_eq]
  · unfold Diagram.PD.stateMate
    refine (hk _).trans ((bigonMate_pairs a a' h _).2.trans
      (congrArg not ((hk _).symm.trans ?_)))
    simp only [Sum.map_map, Equiv.self_comp_symm, Sum.map_id_id, id_eq]

/-- The closed bigon has states of both kinds. -/
theorem exists_isMixed : (∃ a', IsMixed a') ∧ ∃ a', ¬ IsMixed a' := by
  decide +kernel

end bigon

section bigonCertificate

open CategoryTheory MovieSanity Diagram.PD

/-- The marks of a state of a code are finitely many. -/
local instance (X : OrientedTangleDiagram []) (a : Fin X.numCrossings → Bool) :
    Fintype (X.toCode.1.StateMark X.toCode.2 a) :=
  @instFintypeProd _ _ (Subtype.fintype fun c => IsDisoriented X a c) _

set_option synthInstance.maxSize 32768

/-- The code of the closed bigon. -/
noncomputable abbrev bigonCode : Diagram.PD := bigonRing.frame.toCode.1

/-- The code of the closed parallel strands. -/
noncomputable abbrev flatCode : Diagram.PD := flatRing.frame.toCode.1

/-- The state of the closed bigon with the given smoothings at its crossings. -/
abbrev bigonState (x y : Bool) : Fin bigonRing.frame.numCrossings → Bool :=
  fun c => if c.val = 0 then x else y

/-- The darts of the closed bigon on the strands through the marked points. -/
abbrev OuterDart (d : bigonCode.Dart) : Prop :=
  (d.1.val = 0 ∧ d.2 = 0) ∨ (d.1.val = 0 ∧ d.2 = 1) ∨ (d.1.val = 1 ∧ d.2 = 2) ∨
    (d.1.val = 1 ∧ d.2 = 3)

/-- The joins of a second move on the closed bigon. -/
abbrev BigonJoin : TwoPoint flatCode bigonCode → TwoPoint flatCode bigonCode → Prop :=
  ActJoin (L := OrientedTangleDiagram.parallel true false)
    (L' := OrientedTangleDiagram.bigon true false) (ring true) noPieces flatRing.region
    flatRing.seam flatRing.isRegionGluing bigonRing.region bigonRing.seam bigonRing.isRegionGluing
    fun _ _ => False

set_option synthInstance.maxSize 16384 in
/-- A second move on the closed bigon joins the closed strands to the outer darts only. -/
theorem bigonJoin_iff (p q : TwoPoint flatCode bigonCode) :
    BigonJoin p q ↔ ∃ u d, OuterDart d ∧ p = inl (inr u) ∧ q = inr (inl d) := by
  have hloop : ∀ a b : (ring true).SeamLoop (solo (OrientedTangleDiagram.parallel true false)),
      a = b := by decide +kernel
  have hnone : IsEmpty (Fin flatRing.frame.numCrossings) ∧
      IsEmpty (Fin bigonRing.frame.arcs.loops) :=
    ⟨⟨fun c => Fin.elim0 (Fin.cast (by decide +kernel) c)⟩,
      ⟨fun c => Fin.elim0 (Fin.cast (by decide +kernel) c)⟩⟩
  have hon : ∀ z (d : Fin (∑ i,
      (pieces (OrientedTangleDiagram.bigon true false) noPieces i).numCrossings) × ZMod 4),
      (ring true).toPlanarArcCode.toArcDiagram.OnStrand
        (pieces (OrientedTangleDiagram.bigon true false) noPieces) false (inl z)
        (ArcDiagram.dartPoint (pieces (OrientedTangleDiagram.bigon true false) noPieces) d) →
      OuterDart d := by decide +kernel
  have hat : ∀ (d : bigonCode.Dart), OuterDart d → ∃ z,
      (ring true).toPlanarArcCode.toArcDiagram.OnStrand
        (pieces (OrientedTangleDiagram.bigon true false) noPieces) false (inl z)
        (ArcDiagram.dartPoint (pieces (OrientedTangleDiagram.bigon true false) noPieces) d) ∧
      Quotient.mk _ (inl z) =
        (seamAt (ring true) (OrientedTangleDiagram.parallel true false) (0 : Fin 4)
          (by decide +kernel)).1 := by decide +kernel
  constructor
  · rintro (⟨u, v, z, rfl, rfl, hu, hv⟩ | ⟨x, -, -⟩ | ⟨x, y, hxy, -, -⟩)
    · rcases u with ⟨c, i⟩ | u
      · exact (hnone.1.false c).elim
      rcases v with d | v
      · exact ⟨u, d, hon z d hv, rfl, rfl⟩
      · exact (hnone.2.false v).elim
    · rcases x with ⟨j, -⟩ | l | ⟨j, -⟩
      · exact j.elim0
      · exact l.elim0
      · exact j.elim0
    · exact hxy.elim
  · rintro ⟨u, d, hd, rfl, rfl⟩
    obtain ⟨z, hz, hz'⟩ := hat d hd
    refine .inl ⟨inr u, inl d, z, rfl, rfl, ?_, hz⟩
    rcases hk : (ring true).loopKind (solo (OrientedTangleDiagram.parallel true false))
        flatRing.seam u with (l | ⟨j, l⟩) | δ
    · exact l.elim0
    · fin_cases j; exact l.elim0
    · exact ⟨δ, hk, hz'.trans (congrArg Subtype.val (hloop _ δ))⟩

/-- A value at each dart of the closed bigon, listed by crossings and positions. -/
def dartValue {n : ℕ} [NeZero n] (l : List (Fin n)) (d : bigonCode.Dart) : Fin n :=
  l.getD (4 * d.1.val + (show Fin 4 from d.2).val) 0

/-- Labels for the surface of a second move into a state of the closed bigon. -/
def moveLabel {n : ℕ} [NeZero n] (l : List (Fin n)) : TwoPoint flatCode bigonCode → Fin n
  | inr (inl d) => dartValue l d
  | _ => 0

/-- Labels for a saddle between two states of the closed bigon. -/
def saddleLabel {n : ℕ} [NeZero n] (l l' : List (Fin n)) :
    TwoPoint bigonCode bigonCode → Fin n
  | inl (inl d) => dartValue l d
  | inr (inl d) => dartValue l' d
  | _ => 0

/-- From the closed strands to a dart of the bigon that they join, and back. -/
noncomputable def moveJump : TwoPoint flatCode bigonCode → TwoPoint flatCode bigonCode
  | inl (inr _) => inr (inl (Fin.cast (by decide +kernel) (0 : Fin 2), 0))
  | inr (inl d) => if OuterDart d then inl (inr (Fin.cast (by decide +kernel) (0 : Fin 1)))
      else inr (inl d)
  | p => p

/-- Every jump is along a join of the second move. -/
theorem moveJump_spec (p : TwoPoint flatCode bigonCode) :
    moveJump p = p ∨ BigonJoin p (moveJump p) ∨ BigonJoin (moveJump p) p := by
  rcases p with (d | u) | (d | v)
  · exact .inl rfl
  · exact .inr (.inl ((bigonJoin_iff _ _).2 ⟨u, _, .inl ⟨rfl, rfl⟩, rfl, rfl⟩))
  · by_cases hd : OuterDart d
    · refine .inr (.inr ?_)
      simp only [moveJump, if_pos hd]
      exact (bigonJoin_iff _ _).2 ⟨_, d, hd, rfl, rfl⟩
    · exact .inl (if_neg hd)
  · exact .inl rfl

/-- A labelling that gives the closed strands and the darts on them zero keeps the joins. -/
theorem moveLabel_join {n : ℕ} [NeZero n] (l : List (Fin n))
    (hl : ∀ d, OuterDart d → dartValue l d = 0) (p q : TwoPoint flatCode bigonCode)
    (h : BigonJoin p q) : moveLabel l p = moveLabel l q := by
  obtain ⟨u, d, hd, rfl, rfl⟩ := (bigonJoin_iff p q).1 h
  exact (hl d hd).symm

/-- The joins of a saddle between two states of the closed bigon. -/
abbrev SaddleJoin (p q : TwoPoint bigonCode bigonCode) : Prop := ∃ x, p = inl x ∧ q = inr x

/-- A saddle joins each point to itself at the other end. -/
theorem saddleJoin_swap (p : TwoPoint bigonCode bigonCode) :
    p.swap = p ∨ SaddleJoin p p.swap ∨ SaddleJoin p.swap p := by
  rcases p with x | x
  exacts [.inr (.inl ⟨x, rfl, rfl⟩), .inr (.inr ⟨x, rfl, rfl⟩)]

/-- The state of the closed strands, which have no crossing. -/
abbrev flatState : Fin flatRing.frame.numCrossings → Bool := fun _ => false

/-- The dart at a position of a crossing of the closed bigon. -/
noncomputable abbrev dartAt (c : Fin 2) (i : ZMod 4) : bigonCode.Dart :=
  (Fin.cast (by decide +kernel) c, i)

/-- The saddles at the edges of the closed bigon into the state of height one. -/
noncomputable abbrev topMate (x y : Bool) :
    bigonCode.StateMark bigonRing.frame.toCode.2 (bigonState x y) ⊕
        bigonCode.StateMark bigonRing.frame.toCode.2 (bigonState true true) →
      bigonCode.StateMark bigonRing.frame.toCode.2 (bigonState x y) ⊕
        bigonCode.StateMark bigonRing.frame.toCode.2 (bigonState true true) :=
  bigonCode.saddleMate bigonRing.frame.toCode.2 (bigonState x y) (bigonState true true)

/-- The circle on the strand and that inside the bigon, of the move into the oriented state. -/
noncomputable def moveRegions₁ : PointLabelling (bigonMate flatState (bigonState true false))
    BigonJoin (Fin 2) :=
  .ofReach (moveLabel [0, 0, 1, 1, 1, 1, 0, 0]) (fun r => inr (inl (![dartAt 1 2, dartAt 0 2] r)))
    moveJump 5 (by decide +kernel) (moveLabel_join _ (by decide +kernel)) moveJump_spec
    (by decide +kernel) (by decide +kernel)

/-- The curves of the move into the oriented state. -/
noncomputable def moveCurves₁ : PointLabelling (bigonMate flatState (bigonState true false))
    (fun _ _ => False) (Fin 4) :=
  .ofReach (moveLabel [1, 1, 2, 2, 2, 2, 3, 3])
    ![inl (inr (Fin.cast (by decide +kernel) (0 : Fin 1))), inr (inl (dartAt 0 0)),
      inr (inl (dartAt 0 2)), inr (inl (dartAt 1 2))]
    id 4 (by decide +kernel) (fun _ _ h => h.elim) (fun _ => .inl rfl) (by decide +kernel)
    (by decide +kernel)

/-- The regions of the move into the state against the directions. -/
noncomputable def moveRegions₂ : PointLabelling (bigonMate flatState (bigonState false true))
    BigonJoin (Fin 3) :=
  .ofReach (moveLabel [0, 0, 1, 2, 2, 1, 0, 0])
    (fun r => inr (inl (![dartAt 1 2, dartAt 0 2, dartAt 0 3] r)))
    moveJump 5 (by decide +kernel) (moveLabel_join _ (by decide +kernel)) moveJump_spec
    (by decide +kernel) (by decide +kernel)

/-- The curves of the move into the state against the directions. -/
noncomputable def moveCurves₂ : PointLabelling (bigonMate flatState (bigonState false true))
    (fun _ _ => False) (Fin 4) :=
  .ofReach (moveLabel [1, 1, 2, 3, 3, 2, 1, 1])
    ![inl (inr (Fin.cast (by decide +kernel) (0 : Fin 1))), inr (inl (dartAt 0 0)),
      inr (inl (dartAt 0 2)), inr (inl (dartAt 0 3))]
    id 4 (by decide +kernel) (fun _ _ h => h.elim) (fun _ => .inl rfl) (by decide +kernel)
    (by decide +kernel)

/-- The regions of the saddle out of the oriented state. -/
noncomputable def saddleRegions₁ : PointLabelling (topMate true false) SaddleJoin (Fin 3) :=
  .ofReach (saddleLabel [0, 0, 1, 1, 1, 1, 2, 2] [0, 0, 1, 1, 1, 1, 2, 2])
    ![inl (inl (dartAt 0 0)), inl (inl (dartAt 0 2)), inl (inl (dartAt 1 2))]
    Sum.swap 6 (by decide +kernel) (by decide +kernel) saddleJoin_swap (by decide +kernel)
    (by decide +kernel)

/-- The curves of the saddle out of the oriented state. -/
noncomputable def saddleCurves₁ : PointLabelling (topMate true false) (fun _ _ => False) (Fin 6) :=
  .ofReach (saddleLabel [0, 0, 1, 1, 1, 1, 2, 2] [3, 3, 4, 4, 4, 4, 5, 5])
    ![inl (inl (dartAt 0 0)), inl (inl (dartAt 0 2)), inl (inl (dartAt 1 2)),
      inr (inl (dartAt 0 0)), inr (inl (dartAt 0 2)), inr (inl (dartAt 1 2))]
    id 6 (by decide +kernel) (fun _ _ h => h.elim) (fun _ => .inl rfl) (by decide +kernel)
    (by decide +kernel)

/-- The regions of the saddle out of the state against the directions. -/
noncomputable def saddleRegions₂ : PointLabelling (topMate false true) SaddleJoin (Fin 3) :=
  .ofReach (saddleLabel [0, 0, 1, 1, 1, 1, 2, 2] [0, 0, 1, 1, 1, 1, 2, 2])
    ![inl (inl (dartAt 0 0)), inl (inl (dartAt 0 2)), inl (inl (dartAt 1 2))]
    Sum.swap 6 (by decide +kernel) (by decide +kernel) saddleJoin_swap (by decide +kernel)
    (by decide +kernel)

/-- The curves of the saddle out of the state against the directions. -/
noncomputable def saddleCurves₂ : PointLabelling (topMate false true) (fun _ _ => False) (Fin 4) :=
  .ofReach (saddleLabel [0, 0, 1, 1, 1, 1, 2, 2] [3, 3, 1, 1, 1, 1, 2, 2])
    ![inl (inl (dartAt 0 0)), inl (inl (dartAt 0 2)), inl (inl (dartAt 1 2)),
      inr (inl (dartAt 0 0))]
    id 6 (by decide +kernel) (fun _ _ h => h.elim) (fun _ => .inl rfl) (by decide +kernel)
    (by decide +kernel)

/-- The glued regions along the oriented state. -/
noncomputable def gluedRegions₁ : GlueLabelling moveRegions₁ saddleRegions₁ (Fin 2) :=
  .ofReach _ _ (Sum.elim id ![0, 1, 0]) ![inr 2, inl 1]
    [Sum.elim (fun r => inr (![0, 1] r)) fun r => inl (![0, 1, 0] r)] 4
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The glued regions along the state against the directions. -/
noncomputable def gluedRegions₂ : GlueLabelling moveRegions₂ saddleRegions₂ (Fin 2) :=
  .ofReach _ _ (Sum.elim ![0, 1, 1] ![0, 1, 0]) ![inr 2, inl 2]
    [Sum.elim (fun r => inr (![0, 1, 1] r)) fun r => inl (![0, 1, 0] r)] 4
    (by decide +kernel)
    (fun f hf a => by
      obtain rfl := List.mem_singleton.1 hf
      refine .inr ⟨inl (Sum.elim ![dartAt 0 0, dartAt 0 2, dartAt 0 3]
        ![dartAt 0 0, dartAt 0 2, dartAt 1 2] a), ?_⟩
      rcases a with a | a <;> fin_cases a
      exacts [.inl ⟨by decide +kernel, by decide +kernel⟩,
        .inl ⟨by decide +kernel, by decide +kernel⟩, .inl ⟨by decide +kernel, by decide +kernel⟩,
        .inr ⟨by decide +kernel, by decide +kernel⟩, .inr ⟨by decide +kernel, by decide +kernel⟩,
        .inr ⟨by decide +kernel, by decide +kernel⟩])
    (by decide +kernel) (by decide +kernel)

/-- The two glued surfaces have the same Euler characteristics. -/
theorem gluedRegions_euler : ∀ g,
    gluedRegions₁.eulerValue ![0, 0, 1, 0] ![0, 1, 2, 0, 1, 2] g =
      gluedRegions₂.eulerValue ![0, 0, 1, 2] ![0, 1, 2, 0] g :=
  Fin.forall_fin_two.2
    ⟨Eq.trans (b := -1) (by decide +kernel) (Eq.symm (by decide +kernel)),
      Eq.trans (b := 1) (by decide +kernel) (Eq.symm (by decide +kernel))⟩

/-- A mark of the state of height one of the closed bigon. -/
noncomputable def topMark :
    bigonCode.StateMark bigonRing.frame.toCode.2 (bigonState true true) :=
  (⟨Fin.cast (by decide +kernel) (1 : Fin 2),
    show IsDisoriented bigonRing.frame (bigonState true true)
    (Fin.cast (by decide +kernel) (1 : Fin 2)) by decide +kernel⟩, false)

/-- The two composites of a second move with the saddles into the state of height one are one
surface. -/
theorem isHomeomorphic_bigon
    (h₁ : IsSeamPairing (stateMate (bigonMate flatState (bigonState true false))))
    (h₂ : IsSeamPairing (stateMate (bigonMate flatState (bigonState false true)))) :
    ((stateSurface h₁ BigonJoin).comp (bigonCode.saddleSurface bigonRing.frame.toCode.2
        (bigonState true false) (bigonState true true))).IsHomeomorphic
      ((stateSurface h₂ BigonJoin).comp (bigonCode.saddleSurface bigonRing.frame.toCode.2
        (bigonState false true) (bigonState true true))) := by
  refine glue_isHomeomorphic (h := h₁) (h' := bigonCode.isSeamPairing_saddleMate _ _ _)
    (h₂ := h₂) (h₂' := bigonCode.isSeamPairing_saddleMate _ _ _) gluedRegions₁ gluedRegions₂
    (by decide +kernel) (by decide +kernel)
    (subsingleton_glueSeam (inr (inr topMark)) 4 (by decide +kernel))
    (subsingleton_glueSeam (inr (inr topMark)) 10 (by decide +kernel))
    (bigonCode.markEquiv _ _ topMark) fun C => ?_
  rw [gluedRegions₂.euler_comp moveCurves₂ saddleCurves₂ (ρ := ![0, 0, 1, 2])
      (ρ' := ![0, 1, 2, 0]) (by decide +kernel) (by decide +kernel),
    gluedRegions₁.euler_comp moveCurves₁ saddleCurves₁ (ρ := ![0, 0, 1, 0])
      (ρ' := ![0, 1, 2, 0, 1, 2]) (by decide +kernel) (by decide +kernel),
    Equiv.apply_symm_apply]
  exact (gluedRegions_euler _).symm

end bigonCertificate

end ClarkMorrisonWalker.MoveOneTwoSanity
