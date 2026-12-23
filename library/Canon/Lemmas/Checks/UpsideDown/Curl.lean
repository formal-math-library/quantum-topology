/-
The chain maps of the first Reidemeister move for the two curls.
-/
import Canon.BarNatan.ReidemeisterEntry
import Canon.Lemmas.Checks.UpsideDown.Functor

/-!
# The two curls of the first Reidemeister move

The source draws one of the two curls.  The entries of the chain maps for the other one are those of
the curl of the figure turned upside down, the map that removes the curl and the map that creates it
changing places.

## Main results

* `Checks.UpsideDown.kinkEntry_true`: the map that removes the other curl.
* `Checks.UpsideDown.kinkEntryInv_true`: the map that creates it.
-/

open CategoryTheory BarNatan

noncomputable section

namespace Checks.UpsideDown

variable {k : ℕ} {O O' : Smoothing k}

/-- The circles of two smoothings, turned upside down. -/
theorem circleLabel_turn (x : Port O' O) : O'.circleLabel O x =
    Sum.map id Sum.swap (O.circleLabel O' (turnPort O' O x)) := by
  rcases x with i | l | l
  · refine congrArg Sum.inl (congrArg (List.find? · (List.finRange k)) (funext fun j => ?_))
    exact decide_eq_decide.2 (sameCircle_comm i j)
  · rfl
  · rfl

/-- Disks and punctured surfaces on the circles, turned upside down. -/
theorem turn_disksOfGenus (O O' : Smoothing k) (g : ℕ) :
    turn (Cobordism.disksOfGenus O O' g) = Cobordism.disksOfGenus O' O g := by
  refine Cobordism.ext' (fun x y => ?_) (fun x => ?_) rfl
  · change O.circleLabel O' _ = O.circleLabel O' _ ↔ O'.circleLabel O x = O'.circleLabel O y
    rw [circleLabel_turn x, circleLabel_turn y]
    exact (Sum.map_injective.2 ⟨Function.injective_id,
      (Equiv.sumComm O.Loop O'.Loop).injective⟩).eq_iff.symm
  · rcases x with i | l | l <;> rfl

/-- The curtain with punctured tori on the circles, minus the curtain joined to the circles, turned
upside down. -/
theorem upsideDown_map_handleSubTube (O O' : Smoothing k) :
    (upsideDown k).map (Cob3l.handleSubTube O O') = (Cob3l.handleSubTube O' O).op := by
  unfold Cob3l.handleSubTube
  rw [Functor.map_sub, upsideDown_map_homMk, upsideDown_map_homMk, turn_disksOfGenus]
  rfl

/-- Exchanging the two strands of a crossing exchanges its two smoothings. -/
theorem crossingSmoothing_true (b : Bool) :
    crossingSmoothing true b = crossingSmoothing false !b := by
  have hp : (crossingSmoothing true b).pair = (crossingSmoothing false !b).pair := by
    revert b
    decide
  unfold crossingSmoothing at hp ⊢
  congr 1

/-- The smoothings of the two curls are the same, with the roles of the two smoothings of the
crossing exchanged. -/
theorem smoothing_kink (s : Fin 1 → Bool) :
    (TangleDiagram.kink true).smoothing s = (TangleDiagram.kink false).smoothing fun c => !s c :=
  congrArg (TangleDiagram.kink true).arcs.smoothing
    (funext fun c => crossingSmoothing_true (s c))

/-- The state of the circle of the one curl is the opposite of that of the other. -/
theorem not_eq_false_iff (s : Fin 1 → Bool) : (fun c => !s c) = ![false] ↔ s = ![true] := by
  simp [funext_iff]

/-- **The curl that the source does not draw, `G`.**  The entry of the chain map that removes it is,
upside down, the entry `F` of the chain map that creates the curl of the figure. -/
theorem kinkEntry_true (s : Fin 1 → Bool) (t : TangleDiagram.strand.State) :
    kinkEntry true s t = eqToHom (congrArg Cob3l.of (smoothing_kink s)) ≫
      ((upsideDown 2).map (kinkEntryInv false t fun c => !s c)).unop := by
  have key : ∀ {K K' X : Smoothing 2} (h : K = K'), Cob3l.handleSubTube K X =
      eqToHom (congrArg Cob3l.of h) ≫ Cob3l.handleSubTube K' X := fun {K K' X} h => by
    subst h
    exact (Category.id_comp _).symm
  unfold kinkEntry kinkEntryInv
  by_cases hs : s = ![true]
  · rw [if_pos hs, if_pos ((not_eq_false_iff s).2 hs), if_pos rfl, if_neg Bool.false_ne_true,
      upsideDown_map_handleSubTube]
    exact key (smoothing_kink s)
  · rw [if_neg hs, if_neg (mt (not_eq_false_iff s).1 hs), Functor.map_zero]
    exact Limits.comp_zero.symm

/-- **The curl that the source does not draw, `F`.**  The entry of the chain map that creates it is,
upside down, the entry `G` of the chain map that removes the curl of the figure. -/
theorem kinkEntryInv_true (t : TangleDiagram.strand.State) (s : Fin 1 → Bool) :
    kinkEntryInv true t s = ((upsideDown 2).map (kinkEntry false (fun c => !s c) t)).unop ≫
      eqToHom (congrArg Cob3l.of (smoothing_kink s).symm) := by
  have key : ∀ {K K' X : Smoothing 2} (h : K' = K), Cob3l.homMk (Cobordism.disks X K) =
      Cob3l.homMk (Cobordism.disks X K') ≫ eqToHom (congrArg Cob3l.of h) := fun {K K' X} h => by
    subst h
    exact (Category.comp_id _).symm
  unfold kinkEntry kinkEntryInv
  by_cases hs : s = ![true]
  · rw [if_pos hs, if_pos ((not_eq_false_iff s).2 hs), if_pos rfl, if_neg Bool.false_ne_true,
      upsideDown_map_homMk, turn_disksOfGenus]
    exact key (smoothing_kink s).symm
  · rw [if_neg hs, if_neg (mt (not_eq_false_iff s).1 hs), Functor.map_zero]
    exact Limits.zero_comp.symm

end Checks.UpsideDown
