/-
Invariance isomorphisms along positively Markov equivalent braid words exist.
-/
import Canon.Khovanov.TransverseInvariance.Proofs.MoveExistence
import Canon.Lemmas.Braid.ClosureDiagram.Moves
import Canon.Lemmas.Diagram.TriangleWrithe
import Canon.Lemmas.Khovanov.Transverse.CurlConfiguration
import Canon.Lemmas.Khovanov.Transverse.PairConfiguration
import Canon.Lemmas.Khovanov.Transverse.TriangleImage
import Canon.Lemmas.Khovanov.Transverse.TriangleMap
import Canon.Lemmas.Khovanov.Transverse.WordReduction

/-!
# Positive Markov moves are realised by transverse moves

For each elementary move of a braid word there is the isomorphism of a transverse move between
the closure diagrams, so words of positively Markov equivalent braids are joined by an invariance
isomorphism of transverse moves.

## Main results

* `KhovanovB.exists_isTransverseInvarianceMap`: the existence.
-/

open Diagram

namespace KhovanovB

/-- At a bigon with the crossing of the under corner negative the two sides run in the same
direction. -/
theorem out_ne_out_of_sign_eq_neg_one {D : PD} (o : D.Orientation) {a b : D.Dart}
    (hba : D.edge (b.1, b.2 + 1) = a) (hob : D.isOver b = false) (hs : D.sign o b.1 = -1) :
    o.out a ≠ o.out b := by
  intro heq
  have h2 : o.out (b.1, b.2 + 1) = !o.out a := by
    have := o.out_edge (b.1, b.2 + 1)
    rw [hba] at this
    rw [this, Bool.not_not]
  rw [D.sign_eq_ite o b.1 b.2, h2, D.isOver_rot b.1 b.2] at hs
  have hob' : D.isOver (b.1, b.2) = false := hob
  have heq' : o.out a = o.out (b.1, b.2) := heq
  rw [hob', heq'] at hs
  revert hs
  cases o.out (b.1, b.2) <;> simp

variable {n : ℕ}

/-- A cancellation at the end of a word is realised by a second move between parallel
strands. -/
theorem exists_isTransverseStepMap_cancellation (w : List (Fin (n - 1) × Bool))
    (k : Fin (n - 1)) (t : Bool) :
    ∃ Φ : HomologyIso ⟨Braid.closureDiagram w, Braid.closureOrientation w⟩
      ⟨Braid.closureDiagram (w ++ [(k, t), (k, !t)]), Braid.closureOrientation _⟩,
      IsTransverseStepMap Φ := by
  have h0 : (Braid.pairDiagram w k t).numCrossings = w.length + 2 := by
    show (w ++ [(k, t), (k, !t)]).length = _
    simp
  set a' : ((Braid.pairDiagram w k t).resolve (Braid.pairNeg w k t) true).Crossing :=
    ⟨0, by show 0 < (Braid.pairDiagram w k t).numCrossings - 1; omega⟩
  have hres := Braid.resolve_resolve_pairDiagram w k t a' rfl
  have key : ∀ P, P = Braid.closureDiagram w → ∃ o : P.Orientation,
      (∀ c r, o.out (c, r) = decide (r = 0 ∨ r = 3)) ∧
      (⟨P, o⟩ : Σ D : PD, D.Orientation) =
        ⟨Braid.closureDiagram w, Braid.closureOrientation w⟩ := by
    rintro _ rfl
    exact ⟨Braid.closureOrientation w, fun _ _ => rfl, rfl⟩
  obtain ⟨o, ho, heq⟩ := key _ hres
  obtain ⟨ρ, hρ⟩ := exists_isRelabellingMap_of_isoCarrying
    (X := ⟨Braid.closureDiagram w, Braid.closureOrientation w⟩) (Y := ⟨_, o⟩)
    (heq.symm ▸ PD.IsoCarrying.refl _ _)
  have hren : PD.IsoCarrying (Braid.closureDiagram (w ++ [(k, t), (k, !t)]))
      (Braid.pairDiagram w k t) (Braid.closureOrientation _).out
      (Braid.pairOrientation w k t).out := by
    have h := (Braid.closureDiagram (w ++ [(k, t), (k, !t)])).isIsoVia_renumber
      (Braid.pairShift w k t)
    refine ⟨h.1, _, _, h.2.1, h.2.2, fun c r => ?_⟩
    show decide (r + 0 = 0 ∨ r + 0 = 3) = decide (r = 0 ∨ r = 3)
    rw [add_zero]
  obtain ⟨ρ', hρ'⟩ := exists_isRelabellingMap_of_isoCarrying
    (X := ⟨Braid.pairDiagram w k t, Braid.pairOrientation w k t⟩)
    (Y := ⟨Braid.closureDiagram (w ++ [(k, t), (k, !t)]), Braid.closureOrientation _⟩)
    (PD.IsoCarrying.symm hren)
  have hpos : IsParallelBigonPosition (Braid.pairDiagram w k t) (Braid.pairOrientation w k t)
      (Braid.pairOver w k t) (Braid.pairUnder w k t) a' o :=
    ⟨Braid.edge_pairOver w k t, Braid.edge_pairUnder w k t, Braid.isOver_pairOver w k t,
      Braid.isOver_pairUnder w k t, Braid.pairNeg_val w k t, Braid.pairPos_val w k t, rfl,
      fun c c' r _ => ho c r,
      out_ne_out_of_sign_eq_neg_one _ (Braid.edge_pairUnder w k t)
        (Braid.isOver_pairUnder w k t) (Braid.sign_pairNeg w k t)⟩
  have hmove := heq.symm ▸ Braid.isOrientedReidemeisterMove_pairDiagram w k t
  obtain ⟨μ, hμ⟩ := exists_bigonInduced hpos (m := (true, t)) hmove
  exact ⟨ρ.trans (μ.trans ρ'), .inr (.inr (.inl ⟨Braid.pairDiagram w k t,
    Braid.pairOrientation w k t, Braid.pairOver w k t, Braid.pairUnder w k t, a', o, μ,
    ⟨.inr (.inl (true, t)), rfl, hmove⟩, hpos, hμ, ρ, ρ', hρ, hρ', rfl⟩))⟩

/-- A positive stabilisation changes the closure diagram by a transverse first move. -/
theorem isTransverseReidemeisterMove_stabilisation (w : List (Fin (n - 1) × Bool))
    (k : Fin (n + 1 - 1)) (hk : k.val + 1 = n) :
    PD.IsTransverseReidemeisterMove ⟨Braid.closureDiagram w, Braid.closureOrientation w⟩
      ⟨Braid.closureDiagram (Braid.succWord w ++ [(k, true)]), Braid.closureOrientation _⟩ := by
  have hl : (Braid.closureDiagram (Braid.succWord w ++ [(k, true)])).loops ≤
      (Braid.closureDiagram w).loops :=
    (Nat.le_add_right _ _).trans (Braid.Stabilise.loops_eq w k true hk).ge
  exact ⟨.inl (true, false), Bool.false_ne_true, Or.inl ⟨Braid.Stabilise.isOrientedMove w k true hk,
    PD.loopsAmong_of_injective (Fin.castLE hl) (Fin.castLE_injective hl) fun _ => rfl⟩⟩

/-- A positive stabilisation is realised by a positive curl. -/
theorem exists_isTransverseStepMap_stabilisation (w : List (Fin (n - 1) × Bool))
    (k : Fin (n + 1 - 1)) (hk : k.val + 1 = n) :
    ∃ Φ : HomologyIso ⟨Braid.closureDiagram w, Braid.closureOrientation w⟩
      ⟨Braid.closureDiagram (Braid.succWord w ++ [(k, true)]), Braid.closureOrientation _⟩,
      IsTransverseStepMap Φ := by
  have hres := Braid.resolve_last_true w k hk
  have key : ∀ P, P = Braid.closureDiagram w → ∃ o : P.Orientation,
      (∀ c r, o.out (c, r) = decide (r = 0 ∨ r = 3)) ∧
      (⟨P, o⟩ : Σ D : PD, D.Orientation) =
        ⟨Braid.closureDiagram w, Braid.closureOrientation w⟩ := by
    rintro _ rfl
    exact ⟨Braid.closureOrientation w, fun _ _ => rfl, rfl⟩
  obtain ⟨o, ho, heq⟩ := key _ hres
  obtain ⟨ρ, hρ⟩ := exists_isRelabellingMap_of_isoCarrying
    (X := ⟨Braid.closureDiagram w, Braid.closureOrientation w⟩) (Y := ⟨_, o⟩)
    (heq.symm ▸ PD.IsoCarrying.refl _ _)
  obtain ⟨ρ', hρ'⟩ := exists_isRelabellingMap_of_isoCarrying
    (X := ⟨Braid.closureDiagram (Braid.succWord w ++ [(k, true)]), Braid.closureOrientation _⟩)
    (Y := ⟨Braid.closureDiagram (Braid.succWord w ++ [(k, true)]), Braid.closureOrientation _⟩)
    (PD.IsoCarrying.refl _ _)
  have hpos : IsCurlPosition (Braid.closureDiagram (Braid.succWord w ++ [(k, true)]))
      (Braid.closureOrientation _) (Braid.Stabilise.last w k true) o :=
    ⟨Braid.le_last w k true, Braid.addsCurl_resolve_last w k hk,
      PD.sign_eq_one_of_resolve_eq_addLoop (Braid.resolve_last_false w k hk) _, fun c r => ho c r⟩
  have h := Braid.resolve_last_false w k hk
  have hmove : PD.IsTransverseReidemeisterMove
      ⟨(Braid.closureDiagram (Braid.succWord w ++ [(k, true)])).resolve
        (Braid.Stabilise.last w k true) true, o⟩
      ⟨Braid.closureDiagram (Braid.succWord w ++ [(k, true)]), Braid.closureOrientation _⟩ :=
    heq.symm ▸ isTransverseReidemeisterMove_stabilisation w k hk
  obtain ⟨μ, hμ⟩ := exists_curlInduced h hpos
  exact ⟨ρ.trans (μ.trans ρ'),
    .inr (.inl ⟨_, _, _, o, h, μ, hmove, hpos, hμ, ρ, ρ', hρ, hρ', rfl⟩)⟩

/-- **Positive Markov moves are realised by transverse moves.**  Words of positively Markov
equivalent braids are joined by an invariance isomorphism of transverse moves. -/
theorem exists_isTransverseInvarianceMap {m : ℕ} {w : List (Fin (n - 1) × Bool)}
    {w' : List (Fin (m - 1) × Bool)}
    (h : Braid.PositiveMarkovEquiv ⟨n, Braid.BraidGroup.mk n (FreeGroup.mk w)⟩
      ⟨m, Braid.BraidGroup.mk m (FreeGroup.mk w')⟩) :
    ∃ Φ, IsTransverseInvarianceMap w w' Φ := by
  let cl : ∀ l, List (Fin (l - 1) × Bool) → Prop := fun l v =>
    ∃ Φ, IsTransverseInvarianceMap w v Φ
  have step : ∀ {p q : ℕ} {u : List (Fin (p - 1) × Bool)} {v : List (Fin (q - 1) × Bool)},
      (∃ g : HomologyIso ⟨Braid.closureDiagram u, Braid.closureOrientation u⟩
        ⟨Braid.closureDiagram v, Braid.closureOrientation v⟩, IsTransverseStepMap g) →
      cl p u = cl q v := by
    rintro p q u v ⟨g, hg⟩
    exact propext ⟨fun ⟨_, h⟩ => ⟨_, h.step (g := g) (.inl hg)⟩,
      fun ⟨_, h⟩ => ⟨_, h.step (g := g.symm) (.inr hg)⟩⟩
  have iso : ∀ {p : ℕ} {u v : List (Fin (p - 1) × Bool)},
      PD.IsoCarrying (Braid.closureDiagram u) (Braid.closureDiagram v)
        (Braid.closureOrientation u).out (Braid.closureOrientation v).out →
      cl p u = cl p v := fun {p u v} huv => by
    obtain ⟨g, hg⟩ := exists_isRelabellingMap_of_isoCarrying (X := ⟨_, _⟩) (Y := ⟨_, _⟩) huv
    exact step ⟨g, .inl hg⟩
  exact (Braid.eq_of_positiveMarkovEquiv cl
    (fun p x v => iso (Braid.isoCarrying_closureOrientation
      (Braid.closureDiagram_cons_isIsoVia x v)))
    (fun p v k t => (step (exists_isTransverseStepMap_cancellation v k t)).symm)
    (fun p v k l hkl => iso (Braid.isoCarrying_closureOrientation
      (Braid.closureDiagram_swap_isIsoVia v (k, true) (l, true) hkl)))
    (fun p v k l hkl => step (exists_isTransverseStepMap_relation v k l hkl))
    (fun p v k hk => (step (exists_isTransverseStepMap_stabilisation v k hk)).symm)
    h w w' rfl rfl).mp ⟨_, .refl w⟩

end KhovanovB
