/-
The parts of a step of a movie that do not see the directions of strands.
-/
import Canon.BarNatan.MovieCode
import Canon.Lemmas.BarNatan.WireActEntry

/-!
# Steps without directions

An elementary string interaction inside a diagram gives records, entries and relations between
darts and closed curves that are determined by the planar arc code, the tangle diagrams in its
holes and the parity of the numbers of negative crossings in the disk.  They are written here
for holes with given numbers of ends, whatever strings of in and out symbols these ends carry.

## Main definitions and results

* `BarNatan.PlanarArcCode.placeSides`: the sides of the closed curves of a composite, with
  `BarNatan.OrientedPlanarArcCode.compositeSides_eq_placeSides`.
* `BarNatan.ArcDiagram.wiredEntry`, `BarNatan.ArcDiagram.keptDart`,
  `BarNatan.ArcDiagram.keptLoop`: the entries and the relations, with
  `BarNatan.wireActEntry_eq_wiredEntry`, `BarNatan.actDart_eq_keptDart`,
  `BarNatan.actLoop_eq_keptLoop`.
-/

open CategoryTheory

namespace BarNatan

namespace PlanarArcCode

variable {d : ℕ} {ks : Fin d → ℕ} (D : PlanarArcCode (Fin d) ks 0)
  (P : ∀ i, TangleDiagram (ks i))

/-- The region of `D` or of a piece at a marked point of one of them. -/
def placeRegion (z : ArcDiagram.SubstEnd (Fin d) ks 0 (fun i => Fin (P i).numCrossings)
    fun _ _ => 4) : Fin D.regions ⊕ Σ i, Fin (P i).regions :=
  Sum.map D.region (Sigma.map id fun i => (P i).region) z

/-- The two regions that a closed curve of a composite separates, the regions being numbered by
`J`. -/
noncomputable def placeSides {m : ℕ} (J : (Fin D.regions ⊕ Σ i, Fin (P i).regions) → Fin m)
    (ν : Fin (Fintype.card (D.toArcDiagram.SubstLoop fun i => (P i).arcs)) ≃
      D.toArcDiagram.SubstLoop fun i => (P i).arcs)
    (l : Fin (D.toArcDiagram.subst fun i => (P i).arcs).loops) : Sym2 (Fin m) :=
  Sum.elim (Sum.elim (fun l₀ => (D.sides l₀).map fun a => J (Sum.inl a))
      fun y => ((P y.1).sides y.2).map fun b => J (Sum.inr ⟨y.1, b⟩))
    (fun c => s(J (D.placeRegion P c.1.out),
      J (D.placeRegion P (ArcDiagram.substArc D.toArcDiagram (fun i => (P i).arcs) c.1.out))))
    (((finSumFinEquiv (m := D.toArcDiagram.loops + ∑ i, (P i).arcs.loops)
      (n := Fintype.card (D.toArcDiagram.SubstLoop fun i => (P i).arcs))).symm.trans
      (Equiv.sumCongr ((finSumFinEquiv (m := D.toArcDiagram.loops)
        (n := ∑ i, (P i).arcs.loops)).symm.trans
        (Equiv.sumCongr (Equiv.refl _) finSigmaFinEquiv.symm)) ν)) l)

end PlanarArcCode

/-- The composite record has the sides that the arcs alone give. -/
theorem OrientedPlanarArcCode.compositeSides_eq_placeSides {d : ℕ} {ss : Fin d → List Bool}
    {D : OrientedPlanarArcCode (Fin d) ss []} {T : ∀ i, OrientedTangleDiagram (ss i)} {m : ℕ}
    {J : D.PieceRegion T → Fin m} (hJ : D.IsRegionGluing T J)
    (ν : Fin (Fintype.card (D.SeamLoop T)) ≃ D.SeamLoop T) :
    compositeSides hJ ν =
      D.toPlanarArcCode.placeSides (fun i => (T i).toTangleDiagram) J ν := by
  funext l
  unfold compositeSides PlanarArcCode.placeSides
  change Sum.elim _ _ _ = Sum.elim _ _ (D.loopKind T ν l)
  rcases D.loopKind T ν l with (l₀ | y) | c
  · rfl
  · rfl
  · have key : ∀ (b : Bool) (v w : Fin m),
        s((if b = true then (v, w) else (w, v)).1, (if b = true then (v, w) else (w, v)).2) =
          s(v, w) := by
      rintro (_ | _) v w
      · exact Sym2.eq_swap
      · rfl
    change s((seamCrossing hJ c).1, (seamCrossing hJ c).2) = _
    have hc : seamCrossing hJ c = D.arcSides T J c.1.out := by
      unfold seamCrossing
      conv_lhs => rw [← Quotient.out_eq c.1]
      rfl
    rw [hc]
    exact key _ _ _

namespace ArcDiagram

variable {d : ℕ} {ks : Fin (d + 1) → ℕ} (D : ArcDiagram (Fin (d + 1)) ks 0)
  (P P' : ∀ j, TangleDiagram (ks j))

/-- A dart before a change in the hole `0` and the dart that it is after it. -/
def keptDart (x : Fin (∑ j, (P j).numCrossings) × ZMod 4)
    (y : Fin (∑ j, (P' j).numCrossings) × ZMod 4) : Prop :=
  (∃ (j : Fin d) (c : Fin (P j.succ).numCrossings) (c' : Fin (P' j.succ).numCrossings),
      (c : ℕ) = c' ∧
      (x.1 : ℕ) = finSigmaFinEquiv (⟨j.succ, c⟩ : Σ i, Fin (P i).numCrossings) ∧
        (y.1 : ℕ) = finSigmaFinEquiv (⟨j.succ, c'⟩ : Σ i, Fin (P' i).numCrossings) ∧
        y.2 = x.2) ∨
    ∃ (c : Fin (P 0).numCrossings) (c' : Fin (P' 0).numCrossings),
      (x.1 : ℕ) = finSigmaFinEquiv (⟨0, c⟩ : Σ i, Fin (P i).numCrossings) ∧
        (y.1 : ℕ) = finSigmaFinEquiv (⟨0, c'⟩ : Σ i, Fin (P' i).numCrossings) ∧
        (P 0).SameEnd (P' 0) c x.2 c' y.2

variable (ν : Fin (Fintype.card (D.SubstLoop fun j => (P j).arcs)) ≃
    D.SubstLoop fun j => (P j).arcs)
  (ν' : Fin (Fintype.card (D.SubstLoop fun j => (P' j).arcs)) ≃
    D.SubstLoop fun j => (P' j).arcs)

/-- A closed curve before a change in the hole `0` and the closed curve that it is after it. -/
def keptLoop (n : Fin (D.subst fun j => (P j).arcs).loops)
    (n' : Fin (D.subst fun j => (P' j).arcs).loops) : Prop :=
  ((n : ℕ) < D.loops ∧ (n' : ℕ) = n) ∨
    (∃ (j : Fin d) (m : Fin (P j.succ).arcs.loops) (m' : Fin (P' j.succ).arcs.loops),
      (m : ℕ) = m' ∧
      (n : ℕ) = D.loops + (finSigmaFinEquiv (⟨j.succ, m⟩ : Σ i, Fin (P i).arcs.loops) : ℕ) ∧
        (n' : ℕ) = D.loops +
          (finSigmaFinEquiv (⟨j.succ, m'⟩ : Σ i, Fin (P' i).arcs.loops) : ℕ)) ∨
    ∃ (q : Fin (Fintype.card (D.SubstLoop fun j => (P j).arcs)))
      (q' : Fin (Fintype.card (D.SubstLoop fun j => (P' j).arcs)))
      (z : ArcEnd (Fin (d + 1)) ks 0),
      (n : ℕ) = D.loops + ∑ i, (P i).arcs.loops + q ∧
        (n' : ℕ) = D.loops + ∑ i, (P' i).arcs.loops + q' ∧
        Quotient.mk _ (Sum.inl z) = (ν q).1 ∧ Quotient.mk _ (Sum.inl z) = (ν' q').1 ∧
        ∀ p, Quotient.mk _ (Sum.inl (Sum.inr ⟨0, p⟩)) ≠ (ν q).1

/-- The entry that a planar arc diagram induces from entries `f` in the hole `0` and `δ` in the
others, `n` giving the parity of the negative crossings in the hole `0`. -/
noncomputable def wiredEntry (hD : D.IsDrawable)
    (f : ∀ (b : (P 0).State) (b' : (P' 0).State),
      Cob3l.of ((P 0).smoothing b) ⟶ Cob3l.of ((P' 0).smoothing b'))
    (δ : ∀ (j : Fin d) (b : (P j.succ).State) (b' : (P' j.succ).State),
      Cob3l.of ((P j.succ).smoothing b) ⟶ Cob3l.of ((P' j.succ).smoothing b')) (n : ℕ)
    (a : (D.wireAct hD P).State) (a' : (D.wireAct hD P').State) :
    Cob3l.of ((D.wireAct hD P).smoothing a) ⟶ Cob3l.of ((D.wireAct hD P').smoothing a') :=
  ((-1 : ℤ) ^ (n * ∑ j : Fin d, cubeHeight (D.pieceState P a j.succ))) •
    (Cob3l.homMk (Cobordism.ofRel (D.SameCurve P ν a)) ≫
      D.coblMap hD (X := fun j => Cob3l.of ((P j).smoothing (D.pieceState P a j)))
        (Y := fun j => Cob3l.of ((P' j).smoothing (D.pieceState P' a' j)))
        (Fin.cases
          (motive := fun j => Cob3l.of ((P j).smoothing (D.pieceState P a j)) ⟶
            Cob3l.of ((P' j).smoothing (D.pieceState P' a' j)))
          (f (D.pieceState P a 0) (D.pieceState P' a' 0))
          (fun j => δ j (D.pieceState P a j.succ) (D.pieceState P' a' j.succ))) ≫
      Cob3l.homMk (Cobordism.ofRel fun y x => D.SameCurve P' ν' a' x y))

/-- Only the parity of the number of negative crossings enters an entry. -/
theorem wiredEntry_parity {hD : D.IsDrawable}
    {f : ∀ (b : (P 0).State) (b' : (P' 0).State),
      Cob3l.of ((P 0).smoothing b) ⟶ Cob3l.of ((P' 0).smoothing b')}
    {δ : ∀ (j : Fin d) (b : (P j.succ).State) (b' : (P' j.succ).State),
      Cob3l.of ((P j.succ).smoothing b) ⟶ Cob3l.of ((P' j.succ).smoothing b')} {n n' : ℕ}
    (h : Even n ↔ Even n') (a : (D.wireAct hD P).State) (a' : (D.wireAct hD P').State) :
    D.wiredEntry P P' ν ν' hD f δ n a a' = D.wiredEntry P P' ν ν' hD f δ n' a a' := by
  unfold wiredEntry
  congr 1
  rw [pow_mul, pow_mul, neg_one_pow_eq_ite, neg_one_pow_eq_ite (n := n')]
  by_cases hn : Even n
  · rw [if_pos hn, if_pos (h.1 hn)]
  · rw [if_neg hn, if_neg fun e => hn (h.2 e)]

end ArcDiagram

section Act

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  (D : ArcDiagram (Fin (d + 1)) (fun j => (withActiveString s₀ ss j).length)
    ([] : List Bool).length)
  (L L' : OrientedTangleDiagram s₀) (T : ∀ j, OrientedTangleDiagram (ss j))
  (ν : Fin (Fintype.card (D.SubstLoop fun j => (pieces L T j).arcs)) ≃
    D.SubstLoop fun j => (pieces L T j).arcs)
  (ν' : Fin (Fintype.card (D.SubstLoop fun j => (pieces L' T j).arcs)) ≃
    D.SubstLoop fun j => (pieces L' T j).arcs)

/-- The entries of an interaction on the wiring diagram are those without directions. -/
theorem wireActEntry_eq_wiredEntry (hD : D.IsDrawable)
    (f : ∀ (b : L.State) (b' : L'.State), Cob3l.of (L.smoothing b) ⟶ Cob3l.of (L'.smoothing b')) :
    wireActEntry D hD f T ν ν' =
      D.wiredEntry (pieces L T) (pieces L' T) ν ν' hD f
        (fun j => cubeDelta fun u => Cob3l.of ((T j).smoothing u))
        (L.numNegative + L'.numNegative) :=
  rfl

/-- The relation between darts is the one without directions. -/
theorem actDart_eq_keptDart :
    actDart L L' T = ArcDiagram.keptDart (pieces L T) (pieces L' T) := by
  funext x y
  refine propext ⟨?_, ?_⟩
  · rintro (⟨j, c, h⟩ | h)
    · exact Or.inl ⟨j, c, c, rfl, h⟩
    · exact Or.inr h
  · rintro (⟨j, c, c', hc, h⟩ | h)
    · obtain rfl : c = c' := Fin.ext hc
      exact Or.inl ⟨j, c, h⟩
    · exact Or.inr h

/-- The relation between closed curves is the one without directions. -/
theorem actLoop_eq_keptLoop :
    actLoop D L L' T ν ν' = D.keptLoop (pieces L T) (pieces L' T) ν ν' := by
  funext n n'
  refine propext ⟨?_, ?_⟩
  · rintro (h | ⟨j, m, h⟩ | h)
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨j, m, m, rfl, h⟩)
    · exact Or.inr (Or.inr h)
  · rintro (h | ⟨j, m, m', hm, h⟩ | h)
    · exact Or.inl h
    · obtain rfl : m = m' := Fin.ext hm
      exact Or.inr (Or.inl ⟨j, m, h⟩)
    · exact Or.inr (Or.inr h)

end Act

end BarNatan
