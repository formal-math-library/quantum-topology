/-
The disoriented surfaces that seams and joins between two diagrams give.
-/
import Canon.ClarkMorrisonWalker.Composition.Witnesses.EndPoints
import Canon.Lemmas.ClarkMorrisonWalker.LiesOn
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.RigidSurfaces

/-!
# The surfaces given by seams and joins

A disoriented surface between the smoothings of two diagrams is given by a pairing of the marks and
by joins between points of the diagrams if and only if it has no closed seams, no closed regions, no
handles and no dots.  So all surfaces that are drawn for the saddles and for the moves are of this
form.

## Main results

* `Diagram.PD.exists_stateSurface_isHomeomorphic_iff`
-/

noncomputable section

namespace ClarkMorrisonWalker

open Function Sum

variable {S T : DisorientedSmoothing}

/-- Every region of the surface of a pairing and joins lies along a piece of an end. -/
theorem exists_regionOf_endPiece {mate : EndMark S T → EndMark S T} (h : IsSeamPairing mate)
    (join : Piece S ⊕ Piece T → Piece S ⊕ Piece T → Prop)
    (r : (DisorientedSurface.ofJoins h join).Region) :
    ∃ a, (DisorientedSurface.ofJoins h join).regionOf (endPiece h.seamOf a) = r := by
  obtain ⟨p, rfl⟩ := Quot.mk_surjective r
  rcases p with C | C | ⟨z, b⟩
  · exact ⟨inl (inl C), rfl⟩
  · exact ⟨inr (inl C), rfl⟩
  · obtain ⟨m, rfl⟩ : ∃ m, h.seamOf m = z := ⟨z.1, (h.seamOf_eq_iff _ z).2 (.inl rfl)⟩
    rcases m with (c | c) | (c | c)
    · exact ⟨inl (inr (c, b)), rfl⟩
    · exact ⟨inl (inr (S.interval.symm (c, b))),
        Quot.sound (.inl (.inl ⟨_, rfl, by simp [sidePiece]⟩))⟩
    · exact ⟨inr (inr (c, b)), rfl⟩
    · exact ⟨inr (inr (T.interval.symm (c, b))),
        Quot.sound (.inl (.inr ⟨_, rfl, by simp [sidePiece]⟩))⟩

/-- The marks at the ends of the seams of a surface without closed seams are paired. -/
theorem DisorientedSurface.exists_isSeamPairing {F : DisorientedSurface S T}
    (hF : Surjective F.seamOf) :
    ∃ mate : EndMark S T → EndMark S T, IsSeamPairing mate ∧
      ∀ m, F.seamOf (mate m) = F.seamOf m := by
  have h1 : ∀ z, ∃ a b : EndMark S T, a.isEntry = true ∧ b.isEntry = false ∧
      ∀ m, F.seamOf m = z ↔ m = a ∨ m = b := fun z =>
    (F.seam_ends z).resolve_left fun h => by
      obtain ⟨m, hm⟩ := hF z
      exact h m hm
  choose a b ha hb hab using h1
  have h2 : ∀ z, F.seamOf (a z) = z ∧ F.seamOf (b z) = z := fun z =>
    ⟨(hab z _).2 (.inl rfl), (hab z _).2 (.inr rfl)⟩
  have h3 : ∀ m, m = if m.isEntry = true then a (F.seamOf m) else b (F.seamOf m) := fun m => by
    rcases (hab _ m).1 rfl with h | h
    · rw [if_pos (h ▸ ha _), ← h]
    · rw [if_neg (by rw [h, hb]; exact Bool.false_ne_true), ← h]
  refine ⟨fun m => if m.isEntry = true then b (F.seamOf m) else a (F.seamOf m), ⟨fun m => ?_,
    fun m => ?_⟩, fun m => ?_⟩
  · by_cases hm : m.isEntry = true
    · simp only [if_pos hm, hb, Bool.false_eq_true, if_false, (h2 _).2]
      exact ((h3 m).trans (if_pos hm)).symm
    · simp only [if_neg hm, ha, if_true, (h2 _).1]
      exact ((h3 m).trans (if_neg hm)).symm
  · by_cases hm : m.isEntry = true
    · simp only [if_pos hm, hb]
      rw [hm, Bool.not_true]
    · simp only [if_neg hm, ha]
      rw [Bool.eq_false_of_not_eq_true hm, Bool.not_false]
  · dsimp only
    split_ifs
    exacts [(h2 _).2, (h2 _).1]

end ClarkMorrisonWalker

namespace Diagram.PD

open ClarkMorrisonWalker Function Sum

variable {D D' : PD} {o : D.Orientation} {o' : D'.Orientation} {s : D.State} {s' : D'.State}

/-- **The surfaces given by seams and joins**: up to homeomorphism `Diagram.PD.stateSurface` gives
exactly the disoriented surfaces between the smoothings on which every seam ends at marks and every
region has a boundary, genus zero and no dots. -/
theorem exists_stateSurface_isHomeomorphic_iff
    (F : DisorientedSurface (D.disorientedSmoothing o s) (D'.disorientedSmoothing o' s')) :
    (∃ (mate : _) (h : IsSeamPairing (stateMate mate)) (join : _),
      (stateSurface h join).IsHomeomorphic F) ↔
      Surjective F.seamOf ∧ Surjective F.regionOf ∧
        (∀ r, F.euler r = 2 - Nat.card (F.BoundaryCurve r)) ∧ ∀ r, F.dots r = 0 := by
  constructor
  · rintro ⟨mate, h, join, eZ, eR, hz, hp, he, hd⟩
    refine ⟨fun z => ?_, fun r => ?_, fun r => ?_, fun r => ?_⟩
    · obtain ⟨z, rfl⟩ := eZ.surjective z
      exact ⟨z.1, (hz _).symm.trans (congrArg eZ ((h.seamOf_eq_iff _ z).2 (.inl rfl)))⟩
    · obtain ⟨r, rfl⟩ := eR.surjective r
      obtain ⟨p, rfl⟩ := Quot.mk_surjective r
      exact ⟨_, (hp p).symm⟩
    · obtain ⟨r, rfl⟩ := eR.surjective r
      rw [he]
      exact congrArg (fun n : ℕ => (2 : ℤ) - n)
        (EndPoints.natCard_boundaryCurve_congr eZ eR hz hp r).symm
    · obtain ⟨r, rfl⟩ := eR.surjective r
      exact hd r
  · rintro ⟨hseam, hreg, hgen, hdots⟩
    obtain ⟨mate, hmate, hs⟩ := F.exists_isSeamPairing hseam
    let e := Sum.map (D.markEquiv o s) (D'.markEquiv o' s')
    let mate' : D.StateMark o s ⊕ D'.StateMark o' s' → D.StateMark o s ⊕ D'.StateMark o' s' :=
      fun m => Sum.map (D.markEquiv o s).symm (D'.markEquiv o' s').symm (mate (e m))
    have hm : stateMate mate' = mate := funext fun m => by
      simp [stateMate, mate', e, Sum.map_map]
    have h : IsSeamPairing (stateMate mate') := hm ▸ hmate
    let J := fun a b => F.regionOf (endPiece F.seamOf a) = F.regionOf (endPiece F.seamOf b)
    let L := LiftRel (D.LiesOnPiece o s) (D'.LiesOnPiece o' s')
    have hL : ∀ {p a b}, L p a → L p b → a = b := by
      rintro _ _ _ (⟨ha⟩ | ⟨ha⟩) (⟨hb⟩ | ⟨hb⟩)
      exacts [congrArg inl (liesOn_unique ha hb), congrArg inr (liesOn_unique ha hb)]
    have hL' : ∀ a, ∃ p, L p a := by
      rintro (a | a)
      · exact (exists_liesOn_piece a).imp' inl fun _ => .inl
      · exact (exists_liesOn_piece a).imp' inr fun _ => .inr
    let join := fun p q => ∃ a b, L p a ∧ L q b ∧ J a b
    have hj : ∀ a b, (∃ p q, join p q ∧ L p a ∧ L q b) ↔ J a b := fun a b => by
      constructor
      · rintro ⟨p, q, ⟨a', b', ha', hb', h⟩, ha, hb⟩
        rwa [hL ha ha', hL hb hb']
      · intro h
        obtain ⟨p, hp⟩ := hL' a
        obtain ⟨q, hq⟩ := hL' b
        exact ⟨p, q, ⟨a, b, hp, hq, h⟩, hp, hq⟩
    refine ⟨mate', h, join, ?_⟩
    obtain ⟨φ, hφ, hφ'⟩ := DisorientedSurface.exists_regionMap (g := F) h
      (join := fun a b => ∃ p q, join p q ∧ L p a ∧ L q b) (fun m => by rw [hm, hs])
      fun a b hab => (hj a b).1 hab
    have heZ : Bijective fun z : PairingSeam _ _ => F.seamOf z.1 := by
      refine ⟨DisorientedSurface.injective_seamOf, fun z => ?_⟩
      obtain ⟨m, rfl⟩ := hseam z
      exact ⟨h.seamOf m, h.apply_seamOf (F := F.seamOf) (fun m => by rw [hm, hs]) m⟩
    have hφb : Bijective φ := by
      refine ⟨fun r r' hr => ?_, fun r => ?_⟩
      · obtain ⟨a, rfl⟩ := exists_regionOf_endPiece h _ r
        obtain ⟨b, rfl⟩ := exists_regionOf_endPiece h _ r'
        rw [hφ', hφ'] at hr
        exact Quot.sound (.inr ⟨a, b, (hj a b).2 hr, rfl, rfl⟩)
      · obtain ⟨p, rfl⟩ := hreg r
        rcases p with C | C | ⟨z, b⟩
        · exact ⟨_, hφ (inl C)⟩
        · exact ⟨_, hφ (inr (inl C))⟩
        · obtain ⟨z, rfl⟩ := heZ.2 z
          exact ⟨_, hφ (inr (inr (z, b)))⟩
    have hz : ∀ m, Equiv.ofBijective _ heZ (h.seamOf m) = F.seamOf m :=
      h.apply_seamOf (F := F.seamOf) fun m => by rw [hm, hs]
    refine ⟨.ofBijective _ heZ, .ofBijective φ hφb, hz, hφ, fun r => ?_,
      fun _ => hdots _⟩
    rw [hgen]
    exact congrArg (fun n : ℕ => (2 : ℤ) - n)
      (EndPoints.natCard_boundaryCurve_congr (.ofBijective _ heZ) (.ofBijective φ hφb) hz hφ r)

end Diagram.PD

end
