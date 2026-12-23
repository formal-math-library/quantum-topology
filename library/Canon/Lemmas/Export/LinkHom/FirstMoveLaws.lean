import Canon.Export.LinkHom.FirstMove
import Canon.Lemmas.BarNatan.MovieDegree
import Canon.Lemmas.BarNatan.StrandPair

/-!
# What a first Reidemeister move keeps

A first move adds one crossing, the curl, and keeps all others with their signs and their over
strands. Both diagrams draw the same oriented tangle, so they have equally many closed components.

## Main results

* `Export.IsFirstMove.exists_crossing`: the crossings before and after the move.
* `Export.IsFirstMove.mk_eq_mk`, `Export.IsFirstMove.numClosed_eq`.
* `Export.IsFirstMove.numPositive_composite_kink`, `Export.IsFirstMove.writhe_eq`: the writhe
  changes by the sign of the curl.
-/

open BarNatan BarNatan.OrientedTangleDiagram

namespace Export.IsFirstMove

variable {X Y : OrientedTangleDiagram []} {σ : MovieStep X Y} {τ : MovieStep Y X}

/-- The two diagrams of a first move are joined by a Reidemeister move. -/
theorem rMove (H : IsFirstMove σ τ) : RMove Y X := by
  obtain ⟨b, a, D, T, J, ν, hJ, J', ν', hJ'⟩ := H
  refine RMove.act D _ _ 0 J' ν' hJ' J ν hJ (RMove.r1 b a) fun j hj => ?_
  obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hj
  rfl

/-- The two diagrams of a first move draw the same oriented tangle. -/
theorem mk_eq_mk (H : IsFirstMove σ τ) : OrientedTangle.mk X = OrientedTangle.mk Y :=
  Eq.symm (Quot.sound (r := fun T T' : OrientedTangleDiagram [] => T.Iso T' ∨ RMove T T')
    (Or.inr H.rMove))

/-- The two diagrams of a first move have equally many closed components. -/
theorem numClosed_eq (H : IsFirstMove σ τ) :
    X.toTangleDiagram.numClosed = Y.toTangleDiagram.numClosed :=
  congrArg OrientedTangle.numClosed H.mk_eq_mk

section Curl

variable {d : ℕ} {ss : Fin d → List Bool} (b a : Bool) (T : ∀ j, OrientedTangleDiagram (ss j))

/-- The crossings outside the disk of the move, before and after it. -/
def keptCrossing : (Σ i, Fin (withActive (strand a) T i).numCrossings) →
    Σ i, Fin (withActive (kink b a) T i).numCrossings :=
  fun x => Fin.cases (motive := fun i => Fin (withActive (strand a) T i).numCrossings →
    Σ i, Fin (withActive (kink b a) T i).numCrossings) (fun c => c.elim0)
    (fun j c => ⟨j.succ, c⟩) x.1 x.2

/-- The crossing of the curl. -/
def curlCrossing : Σ i, Fin (withActive (kink b a) T i).numCrossings := ⟨0, (0 : Fin 1)⟩

/-- Before the move all crossings are outside the disk. -/
theorem forall_crossing {P : (Σ i, Fin (withActive (strand a) T i).numCrossings) → Prop}
    (h : ∀ j (c : Fin (T j).numCrossings), P ⟨j.succ, c⟩) (x) : P x := by
  obtain ⟨i, c⟩ := x
  revert c
  exact Fin.cases (motive := fun i => ∀ c : Fin (withActive (strand a) T i).numCrossings, P ⟨i, c⟩)
    (fun c => c.elim0) (fun j c => h j c) i

/-- Different crossings stay different. -/
theorem keptCrossing_injective : Function.Injective (keptCrossing b a T) := fun x y => by
  revert x y
  refine forall_crossing a T fun j c => forall_crossing a T fun j' c' h => ?_
  have h' : (⟨j.succ, c⟩ : Σ i, Fin (withActive (kink b a) T i).numCrossings) = ⟨j'.succ, c'⟩ := h
  obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h'
  obtain rfl := Fin.succ_injective _ h1
  obtain rfl := eq_of_heq h2
  rfl

/-- After the move the crossings outside the disk are all but the curl. -/
theorem range_keptCrossing : Set.range (keptCrossing b a T) = {curlCrossing b a T}ᶜ := by
  ext ⟨i, c⟩
  rw [Set.mem_compl_singleton_iff]
  revert c
  refine Fin.cases (motive := fun i => ∀ c : Fin (withActive (kink b a) T i).numCrossings,
    Sigma.mk i c ∈ Set.range (keptCrossing b a T) ↔ Sigma.mk i c ≠ curlCrossing b a T)
    (fun c => ⟨fun ⟨x, hx⟩ => ?_, fun h => (h ?_).elim⟩)
    (fun j c => ⟨fun _ h => ?_, fun _ => ⟨⟨j.succ, c⟩, rfl⟩⟩) i
  · revert hx
    revert x
    exact forall_crossing a T fun j c' h => absurd (Sigma.mk.inj_iff.1 h).1 (Fin.succ_ne_zero j)
  · exact congrArg (Sigma.mk 0) (Subsingleton.elim (α := Fin 1) c 0)
  · exact Fin.succ_ne_zero j (Sigma.mk.inj_iff.1 h).1

end Curl

/-- **The crossings of a first move**: there is one new crossing; all others are those of the
diagram before the move, with the same signs and the same over strands. -/
theorem exists_crossing (H : IsFirstMove σ τ) :
    ∃ (e : Fin X.numCrossings ↪ Fin Y.numCrossings) (c : Fin Y.numCrossings),
      Set.range e = {c}ᶜ ∧ (∀ x, Y.sign (e x) = X.sign x) ∧ ∀ x, Y.oddOver (e x) = X.oddOver x := by
  obtain ⟨b, a, D, T, J, ν, hJ, J', ν', hJ'⟩ := H
  let f := finSigmaFinEquiv (n := fun i => (withActive (kink b a) T i).numCrossings)
  let g := finSigmaFinEquiv (n := fun i => (withActive (strand a) T i).numCrossings)
  refine ⟨⟨fun x => f (keptCrossing b a T (g.symm x)), f.injective.comp
    ((keptCrossing_injective b a T).comp g.symm.injective)⟩, f (curlCrossing b a T), ?_,
    fun x => ?_, fun x => ?_⟩
  · change Set.range (f ∘ keptCrossing b a T ∘ g.symm) = _
    rw [Set.range_comp, g.symm.surjective.range_comp, range_keptCrossing,
      Set.image_compl_eq f.bijective, Set.image_singleton]
    rfl
  · obtain ⟨x, rfl⟩ := g.surjective x
    change (withActive (kink b a) T (f.symm (f (keptCrossing b a T (g.symm (g x))))).1).sign
      (f.symm (f (keptCrossing b a T (g.symm (g x))))).2 =
      (withActive (strand a) T (g.symm (g x)).1).sign (g.symm (g x)).2
    rw [f.symm_apply_apply, g.symm_apply_apply]
    revert x
    exact forall_crossing a T fun j c => rfl
  · obtain ⟨x, rfl⟩ := g.surjective x
    change (withActive (kink b a) T (f.symm (f (keptCrossing b a T (g.symm (g x))))).1).oddOver
      (f.symm (f (keptCrossing b a T (g.symm (g x))))).2 =
      (withActive (strand a) T (g.symm (g x)).1).oddOver (g.symm (g x)).2
    rw [f.symm_apply_apply, g.symm_apply_apply]
    revert x
    exact forall_crossing a T fun j c => rfl

/-- **The sign of the curl**: the diagram with the curl has one more crossing of the sign of the
curl, which is negative if the bit `b` is true. -/
theorem numPositive_composite_kink {d : ℕ} {ss : Fin d → List Bool} (b a : Bool)
    (D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString [a, !a] ss) [])
    (T : ∀ j, OrientedTangleDiagram (ss j)) {m : ℕ}
    (J : D.PieceRegion (withActive (strand a) T) → Fin m)
    (ν : Fin (Fintype.card (D.SeamLoop (withActive (strand a) T))) ≃
      D.SeamLoop (withActive (strand a) T))
    (hJ : D.IsRegionGluing (withActive (strand a) T) J) {m' : ℕ}
    (J' : D.PieceRegion (withActive (kink b a) T) → Fin m')
    (ν' : Fin (Fintype.card (D.SeamLoop (withActive (kink b a) T))) ≃
      D.SeamLoop (withActive (kink b a) T))
    (hJ' : D.IsRegionGluing (withActive (kink b a) T) J') :
    (D.composite (withActive (kink b a) T) J' ν' hJ').numPositive =
        (D.composite (withActive (strand a) T) J ν hJ).numPositive + (bif b then 0 else 1) ∧
      (D.composite (withActive (kink b a) T) J' ν' hJ').numNegative =
        (D.composite (withActive (strand a) T) J ν hJ).numNegative + bif b then 1 else 0 := by
  obtain ⟨p, n, p', n'⟩ : (kink b a).numPositive = (bif b then 0 else 1) ∧
      (kink b a).numNegative = (bif b then 1 else 0) ∧
      (strand a).numPositive = 0 ∧ (strand a).numNegative = 0 := by
    cases b <;> cases a <;> decide +kernel
  rw [numPositive_composite_withActive, numPositive_composite_withActive,
    D.numNegative_composite_withActive, D.numNegative_composite_withActive, p, n, p', n', zero_add,
    zero_add]
  exact ⟨add_comm _ _, add_comm _ _⟩

/-- **The writhe** changes by one in a first move, up or down. -/
theorem writhe_eq (H : IsFirstMove σ τ) :
    (Y.numPositive : ℤ) - Y.numNegative = X.numPositive - X.numNegative + 1 ∨
      (Y.numPositive : ℤ) - Y.numNegative = X.numPositive - X.numNegative - 1 := by
  obtain ⟨b, a, D, T, J, ν, hJ, J', ν', hJ'⟩ := H
  obtain ⟨h, h'⟩ := numPositive_composite_kink b a D T J ν hJ J' ν' hJ'
  rw [h, h']
  cases b
  · exact Or.inl (by simp only [cond_false]; push_cast; ring)
  · exact Or.inr (by simp only [cond_true]; push_cast; ring)

end Export.IsFirstMove
