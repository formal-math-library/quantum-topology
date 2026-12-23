/-
The step between codes of an interaction beside a still record.
-/
import Canon.BarNatan.MovieCode
import Canon.Lemmas.BarNatan.SubstAssoc
import Canon.Lemmas.BarNatan.Union.AddHole
import Canon.Lemmas.Knot.Beside.Tracks

/-!
# The step between codes beside a still record

The step between codes of an interaction in a code with a still record in one more hole is the
step without it beside the code of the still record: what the record adds is kept, and no strand
passes from it to the rest.

## Main results

* `BarNatan.OrientedPlanarArcCode.actLoop_loopKind_iff`,
  `BarNatan.OrientedPlanarArcCode.loopOnStrand_loopKind_iff`: the relations of a step, read on the
  kinds of closed curves.
* `BarNatan.OrientedPlanarArcCode.toKnot_act_addHole`: the step is the step beside.
-/

noncomputable section

namespace BarNatan

open ArcDiagram

namespace OrientedPlanarArcCode

section Read

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) [])
  (L L' : OrientedTangleDiagram s₀) (T : ∀ j, OrientedTangleDiagram (ss j))

/-- Two darts outside the hole `0` are kept when they are one. -/
theorem actDart_succ_succ (j j' : Fin d) (c : Fin (T j).numCrossings)
    (c' : Fin (T j').numCrossings) (p q : ZMod 4) :
    actDart L L' T (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (pieces L T i).numCrossings), p)
        (finSigmaFinEquiv (⟨j'.succ, c'⟩ : Σ i, Fin (pieces L' T i).numCrossings), q) ↔
      (⟨j, c⟩ : Σ j, Fin (T j).numCrossings) = ⟨j', c'⟩ ∧ q = p := by
  constructor
  · rintro (⟨k, e, h₁, h₂, h₃⟩ | ⟨e, -, h₁, -⟩)
    · obtain ⟨hj, hc⟩ := Sigma.mk.inj (finSigmaFinEquiv.injective (Fin.ext h₁))
      obtain rfl := Fin.succ_injective _ hj
      obtain ⟨hj', hc'⟩ := Sigma.mk.inj (finSigmaFinEquiv.injective (Fin.ext h₂))
      obtain rfl := Fin.succ_injective _ hj'
      exact ⟨Sigma.ext rfl (hc.trans hc'.symm), h₃⟩
    · exact absurd (Sigma.mk.inj (finSigmaFinEquiv.injective (Fin.ext h₁))).1 (Fin.succ_ne_zero j)
  · rintro ⟨h, rfl⟩
    cases h
    exact .inl ⟨j, c, rfl, rfl, rfl⟩

/-- Two darts in the hole `0` are kept when they are the same end of a strand. -/
theorem actDart_zero_zero (c : Fin L.numCrossings) (c' : Fin L'.numCrossings) (p q : ZMod 4) :
    actDart L L' T (finSigmaFinEquiv (⟨0, c⟩ : Σ i, Fin (pieces L T i).numCrossings), p)
        (finSigmaFinEquiv (⟨0, c'⟩ : Σ i, Fin (pieces L' T i).numCrossings), q) ↔
      L.toTangleDiagram.SameEnd L'.toTangleDiagram c p c' q := by
  constructor
  · rintro (⟨k, e, h₁, -⟩ | ⟨e, e', h₁, h₂, h₃⟩)
    · exact absurd (Sigma.mk.inj (finSigmaFinEquiv.injective (Fin.ext h₁))).1.symm
        (Fin.succ_ne_zero k)
    · obtain rfl : c = e := eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective (Fin.ext h₁))).2
      obtain rfl : c' = e' :=
        eq_of_heq (Sigma.mk.inj (finSigmaFinEquiv.injective (Fin.ext h₂))).2
      exact h₃
  · exact fun h => .inr ⟨c, c', rfl, rfl, h⟩

theorem not_actDart_zero_succ (c : Fin L.numCrossings) (j : Fin d) (c' : Fin (T j).numCrossings)
    (p q : ZMod 4) :
    ¬ actDart L L' T (finSigmaFinEquiv (⟨0, c⟩ : Σ i, Fin (pieces L T i).numCrossings), p)
        (finSigmaFinEquiv (⟨j.succ, c'⟩ : Σ i, Fin (pieces L' T i).numCrossings), q) := by
  rintro (⟨k, e, h₁, -⟩ | ⟨e, e', -, h₂, -⟩)
  · exact Fin.succ_ne_zero k (Sigma.mk.inj (finSigmaFinEquiv.injective (Fin.ext h₁))).1.symm
  · exact Fin.succ_ne_zero j (Sigma.mk.inj (finSigmaFinEquiv.injective (Fin.ext h₂))).1

theorem not_actDart_succ_zero (j : Fin d) (c : Fin (T j).numCrossings)
    (c' : Fin L'.numCrossings) (p q : ZMod 4) :
    ¬ actDart L L' T (finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (pieces L T i).numCrossings), p)
        (finSigmaFinEquiv (⟨0, c'⟩ : Σ i, Fin (pieces L' T i).numCrossings), q) := by
  rintro (⟨k, e, -, h₂, -⟩ | ⟨e, e', h₁, -⟩)
  · exact Fin.succ_ne_zero k (Sigma.mk.inj (finSigmaFinEquiv.injective (Fin.ext h₂))).1.symm
  · exact Fin.succ_ne_zero j (Sigma.mk.inj (finSigmaFinEquiv.injective (Fin.ext h₁))).1

variable (ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T))
  (ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T))

/-- The closed curves that an interaction keeps, by their kinds. -/
theorem actLoop_loopKind_iff
    (k : (Fin D.toPlanarArcCode.toArcDiagram.loops ⊕ Σ i, Fin (withActive L T i).arcs.loops) ⊕
      D.SeamLoop (withActive L T))
    (k' : (Fin D.toPlanarArcCode.toArcDiagram.loops ⊕ Σ i, Fin (withActive L' T i).arcs.loops) ⊕
      D.SeamLoop (withActive L' T)) :
    actLoop D.toPlanarArcCode.toArcDiagram L L' T ν ν'
        ((D.loopKind (withActive L T) ν).symm k) ((D.loopKind (withActive L' T) ν').symm k') ↔
      (∃ a, k = .inl (.inl a) ∧ k' = .inl (.inl a)) ∨
      (∃ (j : Fin d) (m : Fin (T j).arcs.loops),
        k = .inl (.inr ⟨j.succ, m⟩) ∧ k' = .inl (.inr ⟨j.succ, m⟩)) ∨
      ∃ γ γ' z, k = .inr γ ∧ k' = .inr γ' ∧ Quotient.mk _ (Sum.inl z) = γ.1 ∧
        Quotient.mk _ (Sum.inl z) = γ'.1 ∧
        ∀ p, Quotient.mk _ (Sum.inl (Sum.inr ⟨0, p⟩)) ≠ γ.1 := by
  have hν : ∀ q, ((D.loopKind (withActive L T) ν).symm (.inr (ν q)) : ℕ) =
      D.toPlanarArcCode.toArcDiagram.loops + ∑ i, (withActive L T i).arcs.loops + q :=
    fun q => congrArg (fun x : Fin _ => _ + (x : ℕ)) (ν.symm_apply_apply q)
  have hν' : ∀ q, ((D.loopKind (withActive L' T) ν').symm (.inr (ν' q)) : ℕ) =
      D.toPlanarArcCode.toArcDiagram.loops + ∑ i, (withActive L' T i).arcs.loops + q :=
    fun q => congrArg (fun x : Fin _ => _ + (x : ℕ)) (ν'.symm_apply_apply q)
  constructor
  · rintro (⟨h₁, h₂⟩ | ⟨j, m, h₁, h₂⟩ | ⟨q, q', z, h₁, h₂, h₃, h₄, h₅⟩)
    · exact .inl ⟨⟨_, h₁⟩, (D.loopKind (withActive L T) ν).symm.injective (Fin.ext rfl),
        (D.loopKind (withActive L' T) ν').symm.injective (Fin.ext h₂)⟩
    · exact .inr (.inl ⟨j, m, (D.loopKind (withActive L T) ν).symm.injective (Fin.ext h₁),
        (D.loopKind (withActive L' T) ν').symm.injective (Fin.ext h₂)⟩)
    · exact .inr (.inr ⟨ν q, ν' q', z,
        (D.loopKind (withActive L T) ν).symm.injective (Fin.ext (h₁.trans (hν q).symm)),
        (D.loopKind (withActive L' T) ν').symm.injective (Fin.ext (h₂.trans (hν' q').symm)),
        h₃, h₄, h₅⟩)
  · rintro (⟨a, rfl, rfl⟩ | ⟨j, m, rfl, rfl⟩ | ⟨γ, γ', z, rfl, rfl, h₃, h₄, h₅⟩)
    · exact .inl ⟨a.isLt, rfl⟩
    · exact .inr (.inl ⟨j, m, rfl, rfl⟩)
    · obtain ⟨q, rfl⟩ := ν.surjective γ
      obtain ⟨q', rfl⟩ := ν'.surjective γ'
      exact .inr (.inr ⟨q, q', z, hν q, hν' q', h₃, h₄, h₅⟩)

/-- The closed curves that an interaction ties to darts, by their kinds. -/
theorem loopOnStrand_loopKind_iff (through : Bool)
    (k : (Fin D.toPlanarArcCode.toArcDiagram.loops ⊕ Σ i, Fin (withActive L T i).arcs.loops) ⊕
      D.SeamLoop (withActive L T))
    (y : Fin (∑ i, (pieces L' T i).numCrossings) × ZMod 4) :
    D.toPlanarArcCode.toArcDiagram.LoopOnStrand (pieces L T) (pieces L' T) ν through
        ((D.loopKind (withActive L T) ν).symm k) y ↔
      ∃ γ z, k = .inr γ ∧ Quotient.mk _ (Sum.inl z) = γ.1 ∧
        D.toPlanarArcCode.toArcDiagram.OnStrand (pieces L' T) through (Sum.inl z)
          (dartPoint (pieces L' T) y) := by
  have hν : ∀ q, ((D.loopKind (withActive L T) ν).symm (.inr (ν q)) : ℕ) =
      D.toPlanarArcCode.toArcDiagram.loops + ∑ i, (withActive L T i).arcs.loops + q :=
    fun q => congrArg (fun x : Fin _ => _ + (x : ℕ)) (ν.symm_apply_apply q)
  constructor
  · rintro ⟨q, z, h₁, h₂, h₃⟩
    exact ⟨ν q, z, (D.loopKind (withActive L T) ν).symm.injective (Fin.ext (h₁.trans (hν q).symm)),
      h₂, h₃⟩
  · rintro ⟨γ, z, rfl, h₂, h₃⟩
    obtain ⟨q, rfl⟩ := ν.surjective γ
    exact ⟨q, z, hν q, h₂, h₃⟩

end Read

theorem dartPoint_finSigmaFinEquiv {d : ℕ} {ks : Fin d → ℕ} (P : ∀ i, TangleDiagram (ks i))
    (i : Fin d) (c : Fin (P i).numCrossings) (p : ZMod 4) :
    dartPoint P (finSigmaFinEquiv (⟨i, c⟩ : Σ i, Fin (P i).numCrossings), p) =
      Sum.inr ⟨i, Sum.inr ⟨c, p⟩⟩ :=
  congrArg (fun w : Σ i, Fin (P i).numCrossings =>
    (Sum.inr ⟨w.1, Sum.inr ⟨w.2, p⟩⟩ :
      SubstEnd (Fin d) ks 0 (fun i => Fin (P i).numCrossings) (fun _ _ => 4)))
    (finSigmaFinEquiv.symm_apply_apply _)

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L L' : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {Y : OrientedTangleDiagram []} {m m₂ m' m₂' : ℕ}
  {J : D.PieceRegion (withActive L T) → Fin m}
  {J₂ : D.addHole.PieceRegion (withActive L (withStill Y T)) → Fin m₂}
  {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {J₂' : D.addHole.PieceRegion (withActive L' (withStill Y T)) → Fin m₂'}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {ν₂ : Fin (Fintype.card (D.addHole.SeamLoop (withActive L (withStill Y T)))) ≃
    D.addHole.SeamLoop (withActive L (withStill Y T))}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {ν₂' : Fin (Fintype.card (D.addHole.SeamLoop (withActive L' (withStill Y T)))) ≃
    D.addHole.SeamLoop (withActive L' (withStill Y T))}
  (hJ : D.IsRegionGluing (withActive L T) J)
  (hJ₂ : D.addHole.IsRegionGluing (withActive L (withStill Y T)) J₂)
  (hJ' : D.IsRegionGluing (withActive L' T) J')
  (hJ₂' : D.addHole.IsRegionGluing (withActive L' (withStill Y T)) J₂')

variable (D) in
theorem stillSubstEnd_strandSeam (through : Bool)
    (z : SubstEnd (Fin (d + 1)) (fun i => (withActiveString s₀ ss i).length) 0
      (fun i => Fin (withActive L T i).numCrossings) (fun _ _ => 4)) :
    stillSubstEnd L T Y (.inl (strandSeam (pieces L T) through z)) =
      strandSeam (pieces L (withStill Y T)) through (stillSubstEnd L T Y (.inl z)) := by
  rcases z with (q | ⟨i, p⟩) | ⟨i, p | ⟨c, p⟩⟩
  · rfl
  · cases i using Fin.cases <;> rfl
  · cases i using Fin.cases <;> rfl
  · cases i using Fin.cases <;> rfl

/-- A strand stays on one side of the still record. -/
theorem onStrand_stillSubstEnd_iff (through : Bool)
    (z : SubstEnd (Fin (d + 1)) (fun i => (withActiveString s₀ ss i).length) 0
      (fun i => Fin (withActive L T i).numCrossings) (fun _ _ => 4))
    (w : SubstEnd (Fin (d + 1)) (fun i => (withActiveString s₀ ss i).length) 0
      (fun i => Fin (withActive L T i).numCrossings) (fun _ _ => 4) ⊕
        ArcEnd (Fin Y.numCrossings) (fun _ => 4) 0) :
    D.addHole.toPlanarArcCode.toArcDiagram.OnStrand (pieces L (withStill Y T)) through
        (stillSubstEnd L T Y (.inl z)) (stillSubstEnd L T Y w) ↔
      ∃ w₀, w = .inl w₀ ∧
        D.toPlanarArcCode.toArcDiagram.OnStrand (pieces L T) through z w₀ := by
  have hc := fun y => D.stillSubstEnd_substArc L T Y (.inl y)
  have hs := stillSubstEnd_strandSeam (L := L) (T := T) (Y := Y) through
  constructor
  · intro h
    obtain ⟨y, hy, hzy⟩ := exists_of_curveSetoid_map
      (substArc_involutive D.toPlanarArcCode.toArcDiagram fun i => (pieces L T i).arcs)
      (strandSeam_involutive (pieces L T) through)
      (substArc_involutive D.addHole.toPlanarArcCode.toArcDiagram
        fun i => (pieces L (withStill Y T) i).arcs)
      (strandSeam_involutive (pieces L (withStill Y T)) through)
      (j := fun y => stillSubstEnd L T Y (.inl y)) hc hs h
    exact ⟨y, ((stillSubstEnd L T Y).injective hy).symm, hzy⟩
  · rintro ⟨w₀, rfl, h⟩
    exact curveSetoid_map
      (substArc_involutive D.toPlanarArcCode.toArcDiagram fun i => (pieces L T i).arcs)
      (strandSeam_involutive (pieces L T) through)
      (substArc_involutive D.addHole.toPlanarArcCode.toArcDiagram
        fun i => (pieces L (withStill Y T) i).arcs)
      (strandSeam_involutive (pieces L (withStill Y T)) through)
      (j := fun y => stillSubstEnd L T Y (.inl y)) hc hs h

theorem dartPoint_stillNumber_inl (c : Fin (D.composite (withActive L T) J ν hJ).numCrossings)
    (p : ZMod 4) :
    dartPoint (pieces L (withStill Y T)) (stillNumber ν ν₂ hJ hJ₂ (.inl c), p) =
      stillSubstEnd L T Y (.inl (dartPoint (pieces L T) (c, p))) := by
  obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective c
  rw [stillNumber_inl]
  refine (dartPoint_finSigmaFinEquiv (pieces L (withStill Y T)) _ _ p).trans ?_
  refine Eq.trans ?_ (congrArg (fun z => stillSubstEnd L T Y (.inl z))
    (dartPoint_finSigmaFinEquiv (pieces L T) i c p)).symm
  exact (stillSubstEnd_dart i c p).symm

theorem dartPoint_stillNumber_inr (c : Fin Y.numCrossings) (p : ZMod 4) :
    dartPoint (pieces L (withStill Y T)) (stillNumber ν ν₂ hJ hJ₂ (.inr c), p) =
      stillSubstEnd L T Y (.inr (.inr ⟨c, p⟩)) :=
  dartPoint_finSigmaFinEquiv (pieces L (withStill Y T)) (Fin.succ 0) c p

/-- The darts kept beside a still record. -/
theorem actDart_addHole
    (x : (D.composite (withActive L T) J ν hJ).toCode.1.Dart ⊕ Y.toCode.1.Dart)
    (y : (D.composite (withActive L' T) J' ν' hJ').toCode.1.Dart ⊕ Y.toCode.1.Dart) :
    actDart L L' (withStill Y T) ((addHoleUnion ν ν₂ hJ hJ₂).toCodeUnion.dart x)
        ((addHoleUnion ν' ν₂' hJ' hJ₂').toCodeUnion.dart y) ↔
      Sum.LiftRel (actDart L L' T) Eq x y := by
  rcases x with ⟨c, p⟩ | ⟨c, p⟩ <;> rcases y with ⟨c', q⟩ | ⟨c', q⟩
  · obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective c
    obtain ⟨⟨i', c'⟩, rfl⟩ := finSigmaFinEquiv.surjective c'
    show actDart L L' (withStill Y T) (stillNumber ν ν₂ hJ hJ₂ (.inl (finSigmaFinEquiv ⟨i, c⟩)), p)
      (stillNumber ν' ν₂' hJ' hJ₂' (.inl (finSigmaFinEquiv ⟨i', c'⟩)), q) ↔ _
    refine (Iff.of_eq (congrArg₂ (fun a b => actDart L L' (withStill Y T) (a, p) (b, q))
      (stillNumber_inl (ν := ν) (ν₂ := ν₂) hJ hJ₂ ⟨i, c⟩)
      (stillNumber_inl (ν := ν') (ν₂ := ν₂') hJ' hJ₂' ⟨i', c'⟩))).trans ?_
    refine Iff.trans ?_ Sum.liftRel_inl_inl.symm
    cases i using Fin.cases with
    | zero =>
      cases i' using Fin.cases with
      | zero =>
        exact (actDart_zero_zero L L' (withStill Y T) c c' p q).trans
          (actDart_zero_zero L L' T c c' p q).symm
      | succ j' =>
        exact iff_of_false (not_actDart_zero_succ L L' (withStill Y T) c j'.succ c' p q)
          (not_actDart_zero_succ L L' T c j' c' p q)
    | succ j =>
      cases i' using Fin.cases with
      | zero =>
        exact iff_of_false (not_actDart_succ_zero L L' (withStill Y T) j.succ c c' p q)
          (not_actDart_succ_zero L L' T j c c' p q)
      | succ j' =>
        refine (actDart_succ_succ L L' (withStill Y T) j.succ j'.succ c c' p q).trans
          (Iff.trans ?_ (actDart_succ_succ L L' T j j' c c' p q).symm)
        refine and_congr_left' ⟨fun h => ?_, fun h => by cases h; rfl⟩
        obtain ⟨h₁, h₂⟩ := Sigma.mk.inj h
        exact Sigma.ext (Fin.succ_injective _ h₁) h₂
  · obtain ⟨⟨i, c⟩, rfl⟩ := finSigmaFinEquiv.surjective c
    show actDart L L' (withStill Y T) (stillNumber ν ν₂ hJ hJ₂ (.inl (finSigmaFinEquiv ⟨i, c⟩)), p)
      (stillNumber ν' ν₂' hJ' hJ₂' (.inr c'), q) ↔ _
    refine (Iff.of_eq (congrArg₂ (fun a b => actDart L L' (withStill Y T) (a, p) (b, q))
      (stillNumber_inl (ν := ν) (ν₂ := ν₂) hJ hJ₂ ⟨i, c⟩)
      (stillNumber_inr (ν := ν') (ν₂ := ν₂') hJ' hJ₂' c'))).trans ?_
    refine iff_of_false ?_ fun h => nomatch h
    cases i using Fin.cases with
    | zero => exact not_actDart_zero_succ L L' (withStill Y T) c 0 c' p q
    | succ j =>
      exact fun h => Fin.succ_ne_zero j (Sigma.mk.inj
        ((actDart_succ_succ L L' (withStill Y T) j.succ 0 c c' p q).1 h).1).1
  · obtain ⟨⟨i', c'⟩, rfl⟩ := finSigmaFinEquiv.surjective c'
    show actDart L L' (withStill Y T) (stillNumber ν ν₂ hJ hJ₂ (.inr c), p)
      (stillNumber ν' ν₂' hJ' hJ₂' (.inl (finSigmaFinEquiv ⟨i', c'⟩)), q) ↔ _
    refine (Iff.of_eq (congrArg₂ (fun a b => actDart L L' (withStill Y T) (a, p) (b, q))
      (stillNumber_inr (ν := ν) (ν₂ := ν₂) hJ hJ₂ c)
      (stillNumber_inl (ν := ν') (ν₂ := ν₂') hJ' hJ₂' ⟨i', c'⟩))).trans ?_
    refine iff_of_false ?_ fun h => nomatch h
    cases i' using Fin.cases with
    | zero => exact not_actDart_succ_zero L L' (withStill Y T) 0 c c' p q
    | succ j =>
      exact fun h => Fin.succ_ne_zero j (Sigma.mk.inj
        ((actDart_succ_succ L L' (withStill Y T) 0 j.succ c c' p q).1 h).1).1.symm
  · show actDart L L' (withStill Y T) (stillNumber ν ν₂ hJ hJ₂ (.inr c), p)
      (stillNumber ν' ν₂' hJ' hJ₂' (.inr c'), q) ↔ _
    refine (Iff.of_eq (congrArg₂ (fun a b => actDart L L' (withStill Y T) (a, p) (b, q))
      (stillNumber_inr (ν := ν) (ν₂ := ν₂) hJ hJ₂ c)
      (stillNumber_inr (ν := ν') (ν₂ := ν₂') hJ' hJ₂' c'))).trans ?_
    refine Iff.trans ?_ Sum.liftRel_inr_inr.symm
    refine (actDart_succ_succ L L' (withStill Y T) 0 0 c c' p q).trans ⟨?_, fun h => ?_⟩
    · rintro ⟨h, rfl⟩
      exact Prod.ext (eq_of_heq (Sigma.mk.inj h).2) rfl
    · cases h
      exact ⟨rfl, rfl⟩

/-- The closed curves kept beside a still record. -/
theorem actLoop_addHole
    (x : Fin (D.composite (withActive L T) J ν hJ).arcs.loops ⊕ Fin Y.arcs.loops)
    (y : Fin (D.composite (withActive L' T) J' ν' hJ').arcs.loops ⊕ Fin Y.arcs.loops) :
    actLoop D.addHole.toPlanarArcCode.toArcDiagram L L' (withStill Y T) ν₂ ν₂'
        (stillLoopEquiv ν ν₂ hJ hJ₂ x) (stillLoopEquiv ν' ν₂' hJ' hJ₂' y) ↔
      Sum.LiftRel (actLoop D.toPlanarArcCode.toArcDiagram L L' T ν ν') Eq x y := by
  obtain ⟨v, rfl⟩ := (Equiv.sumCongr (D.loopKind (withActive L T) ν).symm
    (Equiv.refl (Fin Y.arcs.loops))).surjective x
  obtain ⟨v', rfl⟩ := (Equiv.sumCongr (D.loopKind (withActive L' T) ν').symm
    (Equiv.refl (Fin Y.arcs.loops))).surjective y
  have hx : ∀ v, stillLoopEquiv ν ν₂ hJ hJ₂ ((Equiv.sumCongr (D.loopKind (withActive L T) ν).symm
      (Equiv.refl (Fin Y.arcs.loops))) v) =
        (D.addHole.loopKind (withActive L (withStill Y T)) ν₂).symm (D.stillKind L T Y v) := by
    rintro (k | l)
    exacts [stillLoopEquiv_inl hJ hJ₂ k, rfl]
  have hy : ∀ v, stillLoopEquiv ν' ν₂' hJ' hJ₂' ((Equiv.sumCongr
      (D.loopKind (withActive L' T) ν').symm (Equiv.refl (Fin Y.arcs.loops))) v) =
        (D.addHole.loopKind (withActive L' (withStill Y T)) ν₂').symm
          (D.stillKind L' T Y v) := by
    rintro (k | l)
    exacts [stillLoopEquiv_inl hJ' hJ₂' k, rfl]
  rw [hx, hy]
  refine (D.addHole.actLoop_loopKind_iff L L' (withStill Y T) ν₂ ν₂' _ _).trans ⟨?_, ?_⟩
  · rintro (⟨a, ha, ha'⟩ | ⟨j, l, hl, hl'⟩ | ⟨γ, γ', z, hγ, hγ', hz, hz', havoid⟩)
    · obtain rfl := (D.stillKind L T Y).injective
        (ha.trans (rfl : _ = D.stillKind L T Y (.inl (.inl (.inl a)))))
      obtain rfl := (D.stillKind L' T Y).injective
        (ha'.trans (rfl : _ = D.stillKind L' T Y (.inl (.inl (.inl a)))))
      exact .inl ((D.actLoop_loopKind_iff L L' T ν ν' _ _).2 (.inl ⟨a, rfl, rfl⟩))
    · cases j using Fin.cases with
      | zero =>
        obtain rfl := (D.stillKind L T Y).injective
          (hl.trans (rfl : _ = D.stillKind L T Y (.inr l)))
        obtain rfl := (D.stillKind L' T Y).injective
          (hl'.trans (rfl : _ = D.stillKind L' T Y (.inr l)))
        exact .inr rfl
      | succ j =>
        obtain rfl := (D.stillKind L T Y).injective
          (hl.trans (rfl : _ = D.stillKind L T Y (.inl (.inl (.inr ⟨j.succ, l⟩)))))
        obtain rfl := (D.stillKind L' T Y).injective
          (hl'.trans (rfl : _ = D.stillKind L' T Y (.inl (.inl (.inr ⟨j.succ, l⟩)))))
        exact .inl ((D.actLoop_loopKind_iff L L' T ν ν' _ _).2 (.inr (.inl ⟨j, l, rfl, rfl⟩)))
    · obtain ⟨γ, rfl⟩ := (D.seamEquiv L T Y).surjective γ
      obtain ⟨γ', rfl⟩ := (D.seamEquiv L' T Y).surjective γ'
      obtain rfl := (D.stillKind L T Y).injective
        (hγ.trans (rfl : _ = D.stillKind L T Y (.inl (.inr γ))))
      obtain rfl := (D.stillKind L' T Y).injective
        (hγ'.trans (rfl : _ = D.stillKind L' T Y (.inl (.inr γ'))))
      obtain ⟨x, rfl⟩ := (stillEnd s₀ ss).surjective z
      exact .inl ((D.actLoop_loopKind_iff L L' T ν ν' _ _).2 (.inr (.inr ⟨γ, γ', x, rfl, rfl,
        (D.mk_eq_seamEquiv_iff L T Y (.inl x) γ).1 hz,
        (D.mk_eq_seamEquiv_iff L' T Y (.inl x) γ').1 hz',
        fun p h => havoid p ((D.mk_eq_seamEquiv_iff L T Y (.inl (.inr ⟨0, p⟩)) γ).2 h)⟩)))
  · intro h
    rcases v with k | l <;> rcases v' with k' | l'
    · rcases (D.actLoop_loopKind_iff L L' T ν ν' k k').1 (Sum.liftRel_inl_inl.1 h) with
        ⟨a, rfl, rfl⟩ | ⟨j, l, rfl, rfl⟩ | ⟨γ, γ', z, rfl, rfl, hz, hz', havoid⟩
      · exact .inl ⟨a, rfl, rfl⟩
      · exact .inr (.inl ⟨j.succ, l, rfl, rfl⟩)
      · exact .inr (.inr ⟨D.seamEquiv L T Y γ, D.seamEquiv L' T Y γ', stillEnd s₀ ss z, rfl, rfl,
          (D.mk_eq_seamEquiv_iff L T Y (.inl z) γ).2 hz,
          (D.mk_eq_seamEquiv_iff L' T Y (.inl z) γ').2 hz',
          fun p h => havoid p ((D.mk_eq_seamEquiv_iff L T Y (.inl (.inr ⟨0, p⟩)) γ).1 h)⟩)
    · exact nomatch h
    · exact nomatch h
    · obtain rfl : l = l' := Sum.liftRel_inr_inr.1 h
      exact .inr (.inl ⟨0, l, rfl, rfl⟩)

/-- The closed curves tied to darts beside a still record. -/
theorem loopOnStrand_addHole (through : Bool)
    (x : Fin (D.composite (withActive L T) J ν hJ).arcs.loops ⊕ Fin Y.arcs.loops)
    (y : (D.composite (withActive L' T) J' ν' hJ').toCode.1.Dart ⊕ Y.toCode.1.Dart) :
    D.addHole.toPlanarArcCode.toArcDiagram.LoopOnStrand (pieces L (withStill Y T))
        (pieces L' (withStill Y T)) ν₂ through (stillLoopEquiv ν ν₂ hJ hJ₂ x)
        ((addHoleUnion ν' ν₂' hJ' hJ₂').toCodeUnion.dart y) ↔
      ∃ a b, x = .inl a ∧ y = .inl b ∧
        D.toPlanarArcCode.toArcDiagram.LoopOnStrand (pieces L T) (pieces L' T) ν through a b := by
  obtain ⟨v, rfl⟩ := (Equiv.sumCongr (D.loopKind (withActive L T) ν).symm
    (Equiv.refl (Fin Y.arcs.loops))).surjective x
  have hx : stillLoopEquiv ν ν₂ hJ hJ₂ ((Equiv.sumCongr (D.loopKind (withActive L T) ν).symm
      (Equiv.refl (Fin Y.arcs.loops))) v) =
        (D.addHole.loopKind (withActive L (withStill Y T)) ν₂).symm (D.stillKind L T Y v) := by
    rcases v with k | l
    exacts [stillLoopEquiv_inl hJ hJ₂ k, rfl]
  rw [hx]
  refine (D.addHole.loopOnStrand_loopKind_iff L L' (withStill Y T) ν₂ through _ _).trans ⟨?_, ?_⟩
  · rintro ⟨γ, z, hγ, hz, hon⟩
    obtain ⟨γ, rfl⟩ := (D.seamEquiv L T Y).surjective γ
    obtain rfl := (D.stillKind L T Y).injective
      (hγ.trans (rfl : _ = D.stillKind L T Y (.inl (.inr γ))))
    obtain ⟨x, rfl⟩ := (stillEnd s₀ ss).surjective z
    rcases y with ⟨c, p⟩ | ⟨c, p⟩
    · have hon' := hon
      rw [show dartPoint _ ((addHoleUnion ν' ν₂' hJ' hJ₂').toCodeUnion.dart (.inl (c, p))) = _
        from dartPoint_stillNumber_inl (ν := ν') (ν₂ := ν₂') hJ' hJ₂' c p] at hon'
      obtain ⟨w, hw, hxw⟩ :=
        (onStrand_stillSubstEnd_iff (L := L') through (.inl x) (.inl _)).1 hon'
      obtain rfl := Sum.inl_injective hw
      exact ⟨_, _, rfl, rfl, (D.loopOnStrand_loopKind_iff L L' T ν through _ _).2
        ⟨γ, x, rfl, (D.mk_eq_seamEquiv_iff L T Y (.inl x) γ).1 hz, hxw⟩⟩
    · rw [show dartPoint _ ((addHoleUnion ν' ν₂' hJ' hJ₂').toCodeUnion.dart (.inr (c, p))) = _
        from dartPoint_stillNumber_inr (ν := ν') (ν₂ := ν₂') hJ' hJ₂' c p] at hon
      obtain ⟨w, hw, -⟩ :=
        (onStrand_stillSubstEnd_iff (L := L') through (.inl x) (.inr _)).1 hon
      exact nomatch hw
  · rintro ⟨a, b, ha, rfl, h⟩
    rcases v with k | l
    swap
    · exact nomatch ha
    obtain rfl := Sum.inl_injective ha
    obtain ⟨γ, z, rfl, hz, hon⟩ := (D.loopOnStrand_loopKind_iff L L' T ν through k b).1 h
    refine ⟨D.seamEquiv L T Y γ, stillEnd s₀ ss z, rfl,
      (D.mk_eq_seamEquiv_iff L T Y (.inl z) γ).2 hz, ?_⟩
    rw [show dartPoint _ ((addHoleUnion ν' ν₂' hJ' hJ₂').toCodeUnion.dart (.inl b)) = _
      from dartPoint_stillNumber_inl (ν := ν') (ν₂ := ν₂') hJ' hJ₂' b.1 b.2]
    exact (onStrand_stillSubstEnd_iff (L := L') through (.inl z) (.inl _)).2 ⟨_, rfl, hon⟩

/-- **The step between codes beside a still record is the step beside.** -/
theorem toKnot_act_addHole (σ : LocalStep L L') :
    (MovieStep.act D.addHole σ (withStill Y T) J₂ ν₂ hJ₂ J₂' ν₂' hJ₂').toKnot =
      (MovieStep.act D σ T J ν hJ J' ν' hJ').toKnot.beside
        (addHoleUnion ν ν₂ hJ hJ₂).toCodeUnion (addHoleUnion ν' ν₂' hJ' hJ₂').toCodeUnion := by
  refine Prod.ext rfl (Prod.ext (funext₂ fun x y => propext ?_)
    (Prod.ext (funext₂ fun x y => propext ?_) (Prod.ext (funext₂ fun x y => propext ?_)
      (funext₂ fun x y => propext ?_))))
  · obtain ⟨x, rfl⟩ := (addHoleUnion ν ν₂ hJ hJ₂).toCodeUnion.dart.surjective x
    obtain ⟨y, rfl⟩ := (addHoleUnion ν' ν₂' hJ' hJ₂').toCodeUnion.dart.surjective y
    refine (actDart_addHole hJ hJ₂ hJ' hJ₂' x y).trans (Iff.of_eq ?_)
    exact congrArg₂ (Sum.LiftRel _ _) (Equiv.symm_apply_apply _ x).symm
      (Equiv.symm_apply_apply _ y).symm
  · obtain ⟨x, rfl⟩ := (addHoleUnion ν ν₂ hJ hJ₂).toCodeUnion.loop.surjective x
    obtain ⟨y, rfl⟩ := (addHoleUnion ν' ν₂' hJ' hJ₂').toCodeUnion.loop.surjective y
    refine (actLoop_addHole hJ hJ₂ hJ' hJ₂' x y).trans (Iff.of_eq ?_)
    exact congrArg₂ (Sum.LiftRel _ _) (Equiv.symm_apply_apply _ x).symm
      (Equiv.symm_apply_apply _ y).symm
  · obtain ⟨x, rfl⟩ := (addHoleUnion ν ν₂ hJ hJ₂).toCodeUnion.loop.surjective x
    obtain ⟨y, rfl⟩ := (addHoleUnion ν' ν₂' hJ' hJ₂').toCodeUnion.dart.surjective y
    refine (loopOnStrand_addHole hJ hJ₂ hJ' hJ₂' _ x y).trans ⟨?_, ?_⟩
    · rintro ⟨a, b, rfl, rfl, h⟩
      exact ⟨a, b, Equiv.symm_apply_apply _ _, Equiv.symm_apply_apply _ _, h⟩
    · rintro ⟨a, b, ha, hb, h⟩
      exact ⟨a, b, (Equiv.symm_apply_apply _ x).symm.trans ha,
        (Equiv.symm_apply_apply _ y).symm.trans hb, h⟩
  · obtain ⟨x, rfl⟩ := (addHoleUnion ν ν₂ hJ hJ₂).toCodeUnion.dart.surjective x
    obtain ⟨y, rfl⟩ := (addHoleUnion ν' ν₂' hJ' hJ₂').toCodeUnion.loop.surjective y
    refine (loopOnStrand_addHole hJ' hJ₂' hJ hJ₂ _ y x).trans ?_
    constructor
    · rintro ⟨a, b, rfl, rfl, h⟩
      exact ⟨b, a, Equiv.symm_apply_apply _ _, Equiv.symm_apply_apply _ _, h⟩
    · rintro ⟨b, a, hb, ha, h⟩
      exact ⟨a, b, (Equiv.symm_apply_apply _ y).symm.trans ha,
        (Equiv.symm_apply_apply _ x).symm.trans hb, h⟩

end OrientedPlanarArcCode

end BarNatan

end
