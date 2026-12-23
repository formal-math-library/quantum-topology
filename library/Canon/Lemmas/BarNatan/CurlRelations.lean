/-
What the first move in a disk crossed by one strand keeps.
-/
import Canon.BarNatan.MovieCode
import Canon.Lemmas.BarNatan.CurlComposite

/-!
# The relations of a first move in a disk

Between the composite with a strand and the composite with a curl in a disk crossed by one
strand, the crossings and the closed curves outside the disk persist; the closed curve through
the disk, if there is one, is tied to the four darts of the curl, and nothing else to anything.

## Main results

* `BarNatan.OrientedTangleDiagram.actDart_line_curl`,
  `BarNatan.OrientedTangleDiagram.actLoop_line_curl`,
  `BarNatan.OrientedTangleDiagram.loopOnStrand_loop_line`, and their converses.
-/

noncomputable section

namespace BarNatan.OrientedTangleDiagram

open ArcDiagram

variable (R : OrientedTangleDiagram []) {a : Bool}
  (D : OrientedPlanarArcCode (Fin (R.numCrossings + 1)) (R.cutStrings a) []) (b : Bool)

/-- The darts outside persist when the curl is put in. -/
theorem actDart_line_curl (j : Fin R.numCrossings) (p : ZMod 4) (i : Fin (R.numCrossings + 1))
    (q : ZMod 4) :
    actDart (OrientedTangleDiagram.strand a) (OrientedTangleDiagram.kink b a) R.holePieces
        (R.lineCrossing D j, p) (R.curlCrossing D b i, q) ↔ i = j.succ ∧ q = p := by
  constructor
  · rintro (⟨j', c, h1, h2, h3⟩ | ⟨c, -⟩)
    · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : j = j' := (R.lineCrossing D).injective (Fin.ext h1)
      exact ⟨(R.curlCrossing D b).injective (Fin.ext h2), h3⟩
    · exact Fin.elim0 c
  · rintro ⟨rfl, rfl⟩
    exact Or.inl ⟨j, (0 : Fin 1), rfl, rfl, rfl⟩

/-- The darts outside persist when the curl is taken out. -/
theorem actDart_curl_line (j : Fin R.numCrossings) (p : ZMod 4) (i : Fin (R.numCrossings + 1))
    (q : ZMod 4) :
    actDart (OrientedTangleDiagram.kink b a) (OrientedTangleDiagram.strand a) R.holePieces
        (R.curlCrossing D b i, q) (R.lineCrossing D j, p) ↔ i = j.succ ∧ q = p := by
  constructor
  · rintro (⟨j', c, h1, h2, h3⟩ | ⟨-, c, -⟩)
    · obtain rfl : c = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : j = j' := (R.lineCrossing D).injective (Fin.ext h2)
      exact ⟨(R.curlCrossing D b).injective (Fin.ext h1), h3.symm⟩
    · exact Fin.elim0 c
  · rintro ⟨rfl, rfl⟩
    exact Or.inl ⟨j, (0 : Fin 1), rfl, rfl, rfl⟩

/-- The closed curves outside persist when the curl is put in. -/
theorem actLoop_line_curl
    (z : Fin D.toPlanarArcCode.toArcDiagram.loops ⊕ D.SeamLoop (R.lineFill (a := a)))
    (l : Fin D.toPlanarArcCode.toArcDiagram.loops) :
    actLoop D.toPlanarArcCode.toArcDiagram (OrientedTangleDiagram.strand a)
        (OrientedTangleDiagram.kink b a) R.holePieces (R.lineOrder D) (R.curlOrder D b)
        (R.lineLoop D z) (R.curlLoop D b l) ↔ z = Sum.inl l := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨j, m, -⟩ | ⟨q, q', -⟩)
    · rcases z with l' | γ
      · exact congrArg Sum.inl (Fin.ext h2.symm)
      · exact absurd h1 (not_lt.2 (R.le_lineLoop_inr D γ))
    · exact Fin.elim0 m
    · exact isEmptyElim (R.curlOrder D b q')
  · rintro rfl
    exact Or.inl ⟨l.isLt, rfl⟩

/-- The closed curves outside persist when the curl is taken out. -/
theorem actLoop_curl_line
    (z : Fin D.toPlanarArcCode.toArcDiagram.loops ⊕ D.SeamLoop (R.lineFill (a := a)))
    (l : Fin D.toPlanarArcCode.toArcDiagram.loops) :
    actLoop D.toPlanarArcCode.toArcDiagram (OrientedTangleDiagram.kink b a)
        (OrientedTangleDiagram.strand a) R.holePieces (R.curlOrder D b) (R.lineOrder D)
        (R.curlLoop D b l) (R.lineLoop D z) ↔ z = Sum.inl l := by
  constructor
  · rintro (⟨h1, h2⟩ | ⟨j, m, -⟩ | ⟨q, -⟩)
    · rcases z with l' | γ
      · exact congrArg Sum.inl (Fin.ext h2)
      · exact absurd (R.le_lineLoop_inr D γ)
          (not_le.2 (h2.trans_lt l.isLt))
    · exact Fin.elim0 m
    · exact isEmptyElim (R.curlOrder D b q)
  · rintro rfl
    exact Or.inl ⟨l.isLt, rfl⟩

/-- No closed curve of the composite with a curl runs through the disk. -/
theorem not_loopOnStrand_curl (through : Bool) (n : Fin (R.curlRecord D b).arcs.loops)
    (y : Fin (∑ i, (pieces (OrientedTangleDiagram.strand a) R.holePieces i).numCrossings) ×
      ZMod 4) :
    ¬ D.toPlanarArcCode.toArcDiagram.LoopOnStrand
        (pieces (OrientedTangleDiagram.kink b a) R.holePieces)
        (pieces (OrientedTangleDiagram.strand a) R.holePieces) (R.curlOrder D b) through n y :=
  fun ⟨q, _⟩ => isEmptyElim (R.curlOrder D b q)

/-- A closed curve of the composite with a strand that is tied to a dart runs through the disk. -/
theorem not_loopOnStrand_lineLoop_inl (through : Bool)
    (l : Fin D.toPlanarArcCode.toArcDiagram.loops)
    (y : Fin (∑ i, (pieces (OrientedTangleDiagram.kink b a) R.holePieces i).numCrossings) ×
      ZMod 4) :
    ¬ D.toPlanarArcCode.toArcDiagram.LoopOnStrand
        (pieces (OrientedTangleDiagram.strand a) R.holePieces)
        (pieces (OrientedTangleDiagram.kink b a) R.holePieces) (R.lineOrder D) through
        (R.lineLoop D (Sum.inl l)) y := by
  rintro ⟨q, z, hn, -⟩
  rw [R.lineLoop_inl_val D l] at hn
  have := l.isLt
  omega

/-- No closed curve of the composite with a strand on an arc is tied to a dart. -/
theorem not_loopOnStrand_arc (x₀ : ArcEnd (Fin R.numCrossings) (fun _ => 4) 0) (through : Bool)
    (n : Fin (R.lineRecord (R.arcCutCode x₀)).arcs.loops)
    (y : Fin (∑ i, (pieces (OrientedTangleDiagram.kink b (R.start x₀)) R.holePieces
      i).numCrossings) × ZMod 4) :
    ¬ (R.arcCutCode x₀).toPlanarArcCode.toArcDiagram.LoopOnStrand
        (pieces (OrientedTangleDiagram.strand (R.start x₀)) R.holePieces)
        (pieces (OrientedTangleDiagram.kink b (R.start x₀)) R.holePieces)
        (R.lineOrder (R.arcCutCode x₀)) through n y :=
  fun ⟨q, _⟩ => isEmptyElim (R.lineOrder (R.arcCutCode x₀) q)

section Loop

variable (a) (l₀ : Fin R.arcs.loops) {u v : Fin R.regions} (huv : R.sides l₀ = s(u, v))

/-- A marked point of the composite with a curl, before the seams are closed. -/
abbrev CurlPoint : Type :=
  SubstEnd (Fin (R.numCrossings + 1)) (fun i => (R.cutStrings a i).length) 0
    (fun i => Fin (R.curlFill (a := a) b i).numCrossings) fun _ _ => 4

/-- Whether a marked point lies at the extra disk. -/
def AtCurl : R.CurlPoint a b → Prop :=
  Sum.elim (Sum.elim (fun _ => False) fun y => y.1 = 0) fun y => y.1 = 0

/-- The closed curve through the disk is tied to the darts of the curl and to no others. -/
theorem loopOnStrand_loop_line
    (γ : (R.loopCutCode a l₀ u v huv).SeamLoop (R.lineFill (a := a)))
    (i : Fin (R.numCrossings + 1)) (p : ZMod 4) :
    (R.loopCutCode a l₀ u v huv).toPlanarArcCode.toArcDiagram.LoopOnStrand
        (pieces (OrientedTangleDiagram.strand a) R.holePieces)
        (pieces (OrientedTangleDiagram.kink b a) R.holePieces)
        (R.lineOrder (R.loopCutCode a l₀ u v huv)) true
        (R.lineLoop (R.loopCutCode a l₀ u v huv) (Sum.inr γ))
        (R.curlCrossing (R.loopCutCode a l₀ u v huv) b i, p) ↔ i = 0 := by
  have hpt : dartPoint (pieces (OrientedTangleDiagram.kink b a) R.holePieces)
      (R.curlCrossing (R.loopCutCode a l₀ u v huv) b i, p) =
      (Sum.inr ⟨i, Sum.inr ⟨R.curlOnly b i, p⟩⟩ : R.CurlPoint a b) :=
    congrArg (fun w : Σ i, Fin (R.curlFill (a := a) b i).numCrossings =>
      (Sum.inr ⟨w.1, Sum.inr ⟨w.2, p⟩⟩ : R.CurlPoint a b))
        (finSigmaFinEquiv.symm_apply_apply _)
  -- strands do not leave the disk
  have hinv : ∀ {x y : R.CurlPoint a b}, Relation.EqvGen (fun u' v' =>
      v' = substArc (R.loopCutCode a l₀ u v huv).toPlanarArcCode.toArcDiagram
            (fun i => (R.curlFill (a := a) b i).arcs) u' ∨
        v' = strandSeam (pieces (OrientedTangleDiagram.kink b a) R.holePieces) true u') x y →
      (R.AtCurl a b x ↔ R.AtCurl a b y) := fun {x y} h => by
    induction h with
    | rel x y hxy =>
      rcases hxy with rfl | rfl
      · rcases x with z | w
        · obtain ⟨(w | ⟨j, q⟩) | t, rfl⟩ := (R.cutEnd a).surjective z
          · exact w.elim0
          · show _ ↔ R.AtCurl a b (Sum.inl _)
            rw [loopCutCode_pair]
            rcases hx : R.arcs.pair (Sum.inr ⟨j, q⟩) with w | ⟨j', q'⟩
            · exact w.elim0
            show _ ↔ R.AtCurl a b
              (Sum.inl (R.cutEnd a (Sum.inl (R.arcs.pair (Sum.inr ⟨j, q⟩)))))
            rw [hx]
            exact ⟨fun h => absurd h (Fin.succ_ne_zero j),
              fun h => absurd h (Fin.succ_ne_zero j')⟩
          · show _ ↔ R.AtCurl a b (Sum.inl _)
            rw [loopCutCode_pair]
            exact Iff.rfl
        · exact Iff.rfl
      · rcases x with (q | ⟨i, q⟩) | ⟨i, (q | w)⟩ <;> exact Iff.rfl
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  constructor
  · rintro ⟨q, z, hn, hz, hstr⟩
    have hγ : (Quotient.mk _ (Sum.inl z) : Quotient (curveSetoid (substArc_involutive
        (R.loopCutCode a l₀ u v huv).toPlanarArcCode.toArcDiagram
          fun i => (R.lineFill (a := a) i).arcs) substSeam_involutive))
        = Quotient.mk _ (Sum.inl (R.cutEnd a (Sum.inr false))) :=
      hz.trans (congrArg Subtype.val (R.eq_loopSeam a l₀ huv _))
    have h1 : R.AtHole a (Sum.inl z) := (R.atHole_of_eqvGen a l₀ huv
      ((curveSetoid_iff_eqvGen _ _ _ _).1 (Quotient.exact hγ))).2 rfl
    have h2 := (hinv ((curveSetoid_iff_eqvGen _ _ _ _).1 hstr)).1 h1
    rw [hpt] at h2
    exact h2
  · rintro rfl
    refine ⟨(R.lineOrder (R.loopCutCode a l₀ u v huv)).symm γ,
      R.cutEnd a (Sum.inr false), ?_, ?_, ?_⟩
    · rfl
    · rw [Equiv.apply_symm_apply, R.eq_loopSeam a l₀ huv γ]
      rfl
    · refine (curveSetoid_iff_eqvGen _ _ _ _).2 ?_
      rw [hpt]
      -- from the first end to a dart of the curl
      have hend : ∀ t : Bool, Relation.EqvGen (fun u' v' =>
          v' = substArc (R.loopCutCode a l₀ u v huv).toPlanarArcCode.toArcDiagram
            (fun i => (R.curlFill (a := a) b i).arcs) u'
            ∨ v' = strandSeam (pieces (OrientedTangleDiagram.kink b a) R.holePieces) true u')
          (Sum.inl (R.cutEnd a (Sum.inr t)) : R.CurlPoint a b)
          (Sum.inr ⟨0, Sum.inr ⟨(0 : Fin 1), if t then (3 : Fin 4) else (0 : Fin 4)⟩⟩) :=
        fun t =>
        .trans _
          (Sum.inr ⟨0, Sum.inl (if t then (1 : Fin 2) else (0 : Fin 2))⟩ : R.CurlPoint a b) _
          (.rel _ _ (.inr rfl)) (.rel _ _ (.inl (by
            refine Eq.symm ((congrArg (fun w => (Sum.inr ⟨0, w⟩ : R.CurlPoint a b))
              (R.curlFill_pair b 0 (if t then (1 : Fin 2) else (0 : Fin 2)))).trans ?_)
            cases t <;> rfl)))
      have h0 := hend false
      have h3 : Relation.EqvGen _ (Sum.inl (R.cutEnd a (Sum.inr false)) : R.CurlPoint a b) _ :=
        .trans _ _ _ (.rel _ (Sum.inl (R.cutEnd a (Sum.inr true))) (.inl (congrArg Sum.inl
          (R.loopCutCode_pair a l₀ huv (Sum.inr false)).symm))) (hend true)
      rcases (show p = (0 : Fin 4) ∨ p = (1 : Fin 4) ∨ p = (2 : Fin 4) ∨ p = (3 : Fin 4) from
        (by decide : ∀ p : Fin 4, p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3) p)
        with rfl | rfl | rfl | rfl
      · exact h0
      · exact .trans _ _ _ h3 (.rel _ _ (.inr (congrArg (fun c : Fin 4 =>
          (Sum.inr ⟨0, Sum.inr ⟨(0 : Fin 1), c⟩⟩ : R.CurlPoint a b))
          (by decide : (1 : Fin 4) = 3 + 2))))
      · exact .trans _ _ _ h0 (.rel _ _ (.inr (congrArg (fun c : Fin 4 =>
          (Sum.inr ⟨0, Sum.inr ⟨(0 : Fin 1), c⟩⟩ : R.CurlPoint a b))
          (by decide : (2 : Fin 4) = 0 + 2))))
      · exact h3

end Loop

end BarNatan.OrientedTangleDiagram

end
