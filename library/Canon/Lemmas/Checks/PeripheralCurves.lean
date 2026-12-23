/-
The curves of a multicurve on the cusps of an ideal triangulation.
-/
import Canon.Lemmas.ThreeDIndex.Homology.CuspDarts
import Canon.Lemmas.ThreeDIndex.Homology.Splice

/-!
# Normal multicurves are unions of closed curves

Garoufalidis, Hodgson, Rubinstein and Segerman take disjoint unions of oriented simple closed curves
in normal position; the library lists the arcs at the corners.  These arcs join up to oriented
closed curves.

## Main result

* `exists_perm_continues`: every arc is continued by exactly one arc, and the components are the
  cycles of this permutation.
-/

noncomputable section

open Finset Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace Checks.PeripheralCurves

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The arcs of a multicurve: the corner that each cuts off, and its position there. -/
abbrev Arc (γ : T.NormalMulticurve) : Type :=
  {x : T.Tet × Fin 4 × Fin 4 × ℕ // x.2.2.2 < (γ.arcs x.1 x.2.1 x.2.2.1).length}

/-- The arc `y` continues the arc `x`: the crossing at which `x` leaves its triangle, the one at
position `j` on the side opposite to `π 1`, is glued to a crossing of `y`. -/
def Continues (γ : T.NormalMulticurve) (x y : Arc γ) : Prop :=
  ∃ (π : Perm (Fin 4)) (j : ℕ), Perm.sign π = 1 ∧ x.1.2.1 = π 0 ∧
    (γ.crossingArcs x.1.1 π)[j]? = some x.1.2.2 ∧
    (sideCrossings γ.arcs x.1.1 π)[j]? = some true ∧
    y.1.1 = (T.neighbourSide x.1.1 (π 1)).1 ∧ y.1.2.1 = T.gluingPerm x.1.1 (π 1) (π 0) ∧
    (γ.crossingArcs y.1.1 (T.gluingPerm x.1.1 (π 1) * π * swap 2 3)).reverse[j]? = some y.1.2.2

/-- An arc of a multicurve at a wedge. -/
theorem exists_arcTuple_eq (γ : T.NormalMulticurve) (x : Arc γ) :
    ∃ a : T.Wedge × ℕ, NormalMulticurve.arcTuple a = x.1 := by
  obtain ⟨⟨t, a, c, i⟩, hi⟩ := x
  have hac : a ≠ c := by
    rintro rfl
    simp [γ.arcs_self] at hi
  obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a c hac
  exact ⟨((t, ⟨π, hπ⟩), i), rfl⟩

/-- The arc that continues an arc is its successor. -/
theorem continues_iff (h : T.IsOrientedIdeal) (γ : T.NormalMulticurve) {x y : Arc γ}
    {a b : T.Wedge × ℕ} (ha : NormalMulticurve.arcTuple a = x.1)
    (hb : NormalMulticurve.arcTuple b = y.1) :
    Continues γ x y ↔ DartSurface.successor (γ.toCurves h) a = b := by
  have hlen (s : T.Wedge) :
      (γ.crossingArcs s.1 s.2.1).length = (γ.toCurves h).counts.sideLen s := by
    simp [NormalMulticurve.crossingArcs, DartSurface.ArcCounts.sideLen, DartSurface.Curves.counts,
      NormalMulticurve.toCurves, cuspDarts, turnWedge, Perm.mul_apply]
  have hside (s : T.Wedge) : (cuspDarts h).sideList not (γ.toCurves h).arcs s =
      sideCrossings γ.arcs s.1 s.2.1 := by
    simp [DartSurface.sideList, sideCrossings, NormalMulticurve.toCurves, cuspDarts,
      turnWedge, Perm.mul_apply]
  have hcross (s : T.Wedge) (j : ℕ) (c : T.Wedge × ℕ) (hj : j < (γ.toCurves h).counts.sideLen s) :
      DartSurface.crossingArc (γ.toCurves h) s j = c ↔ c.1.1 = s.1 ∧ c.1.2.1 0 = s.2.1 0 ∧
        (γ.crossingArcs s.1 s.2.1)[j]? = some (c.1.2.1 1, c.2) := by
    have e := γ.getElem?_crossingArcs h s j hj
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact hj), Option.map_some,
      Option.some.injEq] at e
    rw [List.getElem?_eq_getElem (by rw [hlen]; exact hj), Option.some.injEq,
      ← (NormalMulticurve.arcTuple_injective (T := T)).eq_iff, ← e]
    simp only [NormalMulticurve.arcTuple, Prod.mk.injEq]
    tauto
  have hdir (s : T.Wedge) (j : ℕ) (hj : j < (γ.toCurves h).counts.sideLen s) :
      (sideCrossings γ.arcs s.1 s.2.1)[j]? = some (DartSurface.crossingDir (γ.toCurves h) s j) := by
    rw [DartSurface.crossingDir, hside, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]
    · rfl
    · rw [← hside, (γ.toCurves h).length_sideList]
      exact hj
  have hrev (s : T.Wedge) (j : ℕ) (hj : j < (γ.toCurves h).counts.sideLen s) :
      (γ.crossingArcs (crossWedge h s).1 (crossWedge h s).2.1).reverse[j]? =
        (γ.crossingArcs (crossWedge h s).1 (crossWedge h s).2.1)[
          (γ.toCurves h).counts.sideLen s - 1 - j]? := by
    have hl : (γ.crossingArcs (crossWedge h s).1 (crossWedge h s).2.1).length =
        (γ.toCurves h).counts.sideLen s := (hlen _).trans ((γ.toCurves h).counts.sideLen_glue s)
    rw [List.getElem?_reverse (by omega), hl]
  have hnext (s : T.Wedge) (j : ℕ) (hj : j < (γ.toCurves h).counts.sideLen s)
      (hs : DartSurface.arcEnd (γ.toCurves h) a true = (s, j)) :
      DartSurface.successor (γ.toCurves h) a = b ↔ b.1.1 = (crossWedge h s).1 ∧
        b.1.2.1 0 = (crossWedge h s).2.1 0 ∧
        (γ.crossingArcs (crossWedge h s).1 (crossWedge h s).2.1).reverse[j]? =
          some (b.1.2.1 1, b.2) := by
    rw [DartSurface.successor, hs, hrev s j hj]
    have hg : (γ.toCurves h).counts.sideLen (crossWedge h s) = (γ.toCurves h).counts.sideLen s :=
      (γ.toCurves h).counts.sideLen_glue s
    refine hcross (crossWedge h s) _ b ?_
    dsimp only
    omega
  have hzero (s : T.Wedge) : (crossWedge h s).2.1 0 = T.gluingPerm s.1 (s.2.1 1) (s.2.1 0) := by
    simp [crossWedge, Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide]
  rw [Continues, ← ha, ← hb]
  simp only [NormalMulticurve.arcTuple]
  constructor
  · rintro ⟨π, j, hπ, h0, h1, h2, h3, h4, h5⟩
    let s : T.Wedge := (a.1.1, ⟨π, hπ⟩)
    have hj : j < (γ.toCurves h).counts.sideLen s := by
      rw [← hlen]
      exact (List.getElem?_eq_some_iff.1 h1).1
    have hc : DartSurface.crossingArc (γ.toCurves h) s j = a := (hcross s j a hj).2 ⟨rfl, h0, h1⟩
    have hd : DartSurface.crossingDir (γ.toCurves h) s j = true :=
      Option.some.inj ((hdir s j hj).symm.trans h2)
    have he := (DartSurface.crossing_eq_arcEnd (γ.toCurves h) hj).2
    rw [hc, hd] at he
    exact (hnext s j hj he).2 ⟨h3, h4.trans (hzero s).symm, h3 ▸ h5⟩
  · intro hab
    have hva : a.2 < ((γ.toCurves h).arcs a.1).length := by
      have := x.2
      rwa [← ha] at this
    obtain ⟨hj, hc, hd⟩ := DartSurface.arcEnd_spec (γ.toCurves h) hva true
    obtain ⟨⟨s, j⟩, hs⟩ : ∃ r, DartSurface.arcEnd (γ.toCurves h) a true = r := ⟨_, rfl⟩
    rw [hs] at hj hc hd
    obtain ⟨c1, c2, c3⟩ := (hcross s j a hj).1 hc
    obtain ⟨n1, n2, n3⟩ := (hnext s j hj hs).1 hab
    refine ⟨s.2.1, j, s.2.2, c2, c1 ▸ c3, ?_, ?_, ?_, ?_⟩
    · rw [c1, hdir s j hj, hd]
    · rw [c1]; exact n1
    · rw [c1]; exact n2.trans (hzero s)
    · rw [c1, n1]; exact n3

/-- **A normal multicurve is a union of oriented closed curves:** each arc is continued by exactly
one arc and continues exactly one, and the components are the cycles of this permutation. -/
theorem exists_perm_continues (h : T.IsOrientedIdeal) (γ : T.NormalMulticurve) :
    ∃ next : Perm (Arc γ), (∀ x y, Continues γ x y ↔ next x = y) ∧
      ∀ x y : Arc γ, γ.SameComponent x.1 y.1 ↔ next.SameCycle x y := by
  classical
  choose w hw using exists_arcTuple_eq γ
  have hlt (x : Arc γ) : (w x).2 < ((γ.toCurves h).arcs (w x).1).length := by
    have := x.2
    rwa [← hw x] at this
  have hfin : Finite (Arc γ) := by
    refine Finite.of_injective (β := Σ s : T.Wedge, Fin ((γ.toCurves h).arcs s).length)
      (fun x => ⟨(w x).1, (w x).2, hlt x⟩) fun x y hxy => Subtype.ext ?_
    rw [← hw x, ← hw y, show w x = w y from Prod.ext (congrArg Sigma.fst hxy)
      (congrArg (fun z : Σ s : T.Wedge, Fin ((γ.toCurves h).arcs s).length => (z.2 : ℕ)) hxy)]
  have hpair (a : T.Wedge × ℕ) (ha : a.2 < ((γ.toCurves h).arcs a.1).length) : ∃ x, w x = a :=
    ⟨⟨NormalMulticurve.arcTuple a, ha⟩, NormalMulticurve.arcTuple_injective (hw _)⟩
  have hinj : Function.Injective w := fun x y e => Subtype.ext (by rw [← hw x, ← hw y, e])
  choose next hnext using fun x => hpair _ (DartSurface.successor_spec (γ.toCurves h) (hlt x)).1
  let P : Perm (Arc γ) := Equiv.ofBijective next <| Finite.injective_iff_bijective.1 fun x y e =>
    hinj (DartSurface.successor_injective _ (hlt x) (hlt y) (by rw [← hnext, ← hnext, e]))
  refine ⟨P, fun x y => ?_, fun x y => ?_⟩
  · rw [continues_iff h γ (hw x) (hw y), ← hnext]
    exact hinj.eq_iff
  rw [← hw x, ← hw y, γ.sameComponent_iff h]
  constructor
  · suffices ∀ a b, Relation.EqvGen (DartSurface.ArcStep (γ.toCurves h)) a b →
        a = b ∨ ∃ x y, w x = a ∧ w y = b ∧ P.SameCycle x y by
      intro hxy
      rcases this _ _ hxy with e | ⟨x', y', hx, hy, e⟩
      · exact hinj e ▸ .refl _ _
      · rwa [hinj hx, hinj hy] at e
    intro a b hab
    induction hab with
    | rel a b hab =>
      obtain ⟨ha, hb, e⟩ := DartSurface.successor_of_arcStep _ hab
      obtain ⟨x, rfl⟩ := hpair a ha
      obtain ⟨y, rfl⟩ := hpair b hb
      refine Or.inr ⟨x, y, rfl, rfl, ?_⟩
      rw [← hnext, ← hnext, hinj.eq_iff, hinj.eq_iff] at e
      exact e.elim (fun e => ⟨1, e⟩) fun e => Perm.SameCycle.symm ⟨1, e⟩
    | refl => exact Or.inl rfl
    | symm _ _ _ ih => exact ih.imp Eq.symm fun ⟨x, y, hx, hy, e⟩ => ⟨y, x, hy, hx, e.symm⟩
    | trans a b c _ _ ih ih' =>
      rcases ih with rfl | ⟨x, y, hx, hy, e⟩
      · exact ih'
      rcases ih' with rfl | ⟨y', z, hy', hz, e'⟩
      · exact Or.inr ⟨x, y, hx, hy, e⟩
      · exact Or.inr ⟨x, z, hx, hz, e.trans (hinj (hy.trans hy'.symm) ▸ e')⟩
  · intro hxy
    obtain ⟨m, -, rfl⟩ := hxy.exists_pow_eq'
    induction m with
    | zero => exact .refl _
    | succ m ih =>
      obtain ⟨h1, h2, -⟩ := DartSurface.arcEnd_spec _ (hlt ((P ^ m) x)) true
      refine (ih ⟨m, by simp⟩).trans _ _ _ (.rel _ _ ⟨_, _, h1, h2, ?_⟩)
      rw [pow_succ', Perm.mul_apply]
      exact (hnext _).symm

end Checks.PeripheralCurves
