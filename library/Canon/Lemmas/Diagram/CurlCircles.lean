/-
The circles of the states of a diagram with a curl.
-/
import Canon.Lemmas.Diagram.Erase

/-!
# Circles of states at a curl

A curl of a diagram is a crossing at which an arc joins a dart `d` to the next dart
counterclockwise.  One of the two smoothings of this crossing splits the loop off as a closed
curve; the other one, and passing straight through the crossing, give the same closed curves.
Hence the states of a diagram with a curl added have the circles of the states of the diagram,
and one more when the curl is smoothed so that its loop splits off.

## Main results

* `Diagram.PD.numCircles_smooth_curl`: the closed curves of a state at a curl, compared with
  passing straight through its crossing.
* `Diagram.PD.AddsCurl.exists_numCircles_eq`: the circles of the states of a diagram with a curl
  added.
-/

namespace Diagram

namespace PD

open StateCircles

/-- If the dart `(c, i)` of a crossing is related to the three other darts of the crossing, any
two darts of the crossing are related. -/
theorem rel_of_rel_base {D : PD} (S : Setoid D.Dart) {c : D.Crossing} {i : ZMod 4}
    (h1 : S (c, i) (c, i + 1)) (h2 : S (c, i) (c, i + 2)) (h3 : S (c, i) (c, i + 3))
    {x y : D.Dart} (hx : x.1 = c) (hy : y.1 = c) : S x y := by
  have key : ∀ z : D.Dart, z.1 = c → S (c, i) z := by
    rintro ⟨c', j⟩ hz
    have hz' : c' = c := hz
    subst hz'
    have hj : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by decide
    rcases hj i j with rfl | rfl | rfl | rfl
    · exact S.refl' _
    · exact h1
    · exact h2
    · exact h3
  exact S.trans' (S.symm' (key x hx)) (key y hy)

/-- **Circles at a curl.**  Let an arc of the diagram `D` join the dart `d` to the next dart
counterclockwise at the same crossing.  For every state, the closed curves of the smoothing are
those obtained by passing straight through this crossing instead of smoothing it, and one more,
the loop of the curl, if the state joins `d` to the next dart counterclockwise. -/
theorem numCircles_smooth_curl (D : PD) {d : D.Dart} (hd : D.edge d = D.rot d) (s : D.State) :
    StateCircles.numCircles D.edge (D.smooth s) =
      StateCircles.numCircles D.edge (D.passThrough [d.1] (D.smooth s)) +
        if s d.1 = D.isOver d then 1 else 0 := by
  obtain ⟨c, i⟩ := d
  have hα0 : D.edge (c, i) = (c, i + 1) := hd
  have hα1 : D.edge (c, i + 1) = (c, i) := by rw [← hα0, D.edge_edge]
  -- arithmetic of the labels of the four darts
  have a1 : ∀ j : ZMod 4, j + 1 - 1 = j := by decide
  have a2 : ∀ j : ZMod 4, j + 2 + 1 = j + 3 := by decide
  have a4 : ∀ j : ZMod 4, j - 1 = j + 3 := by decide
  have a5 : ∀ j : ZMod 4, j + 1 + 1 = j + 2 := by decide
  have a8 : ∀ j : ZMod 4, j + 1 + 2 = j + 3 := by decide
  -- the labels of the four darts
  have o1 : D.isOver (c, i + 1) = !D.isOver (c, i) := D.isOver_rot c i
  have o2 : D.isOver (c, i + 2) = D.isOver (c, i) := by
    rw [← a5 i, D.isOver_rot c (i + 1), o1, Bool.not_not]
  have o3 : D.isOver (c, i + 3) = !D.isOver (c, i) := by
    rw [← a2 i, D.isOver_rot c (i + 2), o2]
  -- passing straight through
  have hp : ∀ j : ZMod 4, D.passThrough [c] (D.smooth s) (c, j) = (c, j + 2) := fun j =>
    D.passThrough_of_mem _ (show ((c, j) : D.Dart).1 ∈ [c] from List.mem_singleton.mpr rfl)
  have hp' : ∀ x : D.Dart, x.1 ≠ c → D.passThrough [c] (D.smooth s) x = D.smooth s x :=
    fun x hx => D.passThrough_of_notMem _ (fun h => hx (List.mem_singleton.mp h))
  have hpfst : ∀ x : D.Dart, (D.passThrough [c] (D.smooth s) x).1 = x.1 := by
    intro x
    by_cases hx : x.1 = c
    · obtain ⟨c', j⟩ := x
      have hx' : c' = c := hx
      subst hx'
      rw [hp]
    · rw [hp' x hx, D.smooth_fst]
  -- in the curves passing straight through, the four darts of the crossing lie on one curve
  have hS2 : ∀ x y : D.Dart, x.1 = c → y.1 = c →
      circleSetoid D.edge (D.passThrough [c] (D.smooth s)) x y := by
    intro x y hx hy
    have h01 : circleSetoid D.edge (D.passThrough [c] (D.smooth s)) (c, i) (c, i + 1) := by
      have := circleSetoid_left D.edge (D.passThrough [c] (D.smooth s)) (c, i)
      rwa [hα0] at this
    have h02 : circleSetoid D.edge (D.passThrough [c] (D.smooth s)) (c, i) (c, i + 2) := by
      have := circleSetoid_right D.edge (D.passThrough [c] (D.smooth s)) (c, i)
      rwa [hp] at this
    have h13 : circleSetoid D.edge (D.passThrough [c] (D.smooth s)) (c, i + 1) (c, i + 3) := by
      have := circleSetoid_right D.edge (D.passThrough [c] (D.smooth s)) (c, i + 1)
      rwa [hp, a8] at this
    exact rel_of_rel_base _ h01 h02 (Setoid.trans' _ h01 h13) hx hy
  have hle1 : circleSetoid D.edge (D.smooth s) ≤
      circleSetoid D.edge (D.passThrough [c] (D.smooth s)) := by
    refine circleSetoid_le (fun x => circleSetoid_left _ _ x) (fun x => ?_)
    by_cases hx : x.1 = c
    · exact hS2 x _ hx ((D.smooth_fst s x).trans hx)
    · have := circleSetoid_right D.edge (D.passThrough [c] (D.smooth s)) x
      rwa [hp' x hx] at this
  -- an equivalence relation containing the curves of the smoothing in which the four darts of
  -- the crossing are related contains the curves passing straight through
  have hle2 : ∀ S : Setoid D.Dart, circleSetoid D.edge (D.smooth s) ≤ S →
      (∀ x y : D.Dart, x.1 = c → y.1 = c → S x y) →
      circleSetoid D.edge (D.passThrough [c] (D.smooth s)) ≤ S := by
    intro S hS hall
    refine circleSetoid_le (fun x => hS (circleSetoid_left _ _ x)) (fun x => ?_)
    by_cases hx : x.1 = c
    · exact hall x _ hx ((hpfst x).trans hx)
    · rw [hp' x hx]
      exact hS (circleSetoid_right _ _ x)
  have h01 : circleSetoid D.edge (D.smooth s) (c, i) (c, i + 1) := by
    have := circleSetoid_left D.edge (D.smooth s) (c, i)
    rwa [hα0] at this
  by_cases hu : D.isOver (c, i) = s c
  · -- the smoothing joins `d` to the next dart: the loop splits off
    have t0 : D.smooth s (c, i) = (c, i + 1) := if_pos hu
    have t1 : D.smooth s (c, i + 1) = (c, i) := by
      have h : ¬ D.isOver (c, i + 1) = s c := by
        rw [o1, hu]
        cases s c <;> simp
      exact (if_neg h).trans (Prod.ext rfl (a1 i))
    have t2 : D.smooth s (c, i + 2) = (c, i + 3) := by
      have h : D.isOver (c, i + 2) = s c := by rw [o2, hu]
      exact (if_pos h).trans (Prod.ext rfl (a2 i))
    have h23 : circleSetoid D.edge (D.smooth s) (c, i + 2) (c, i + 3) := by
      have := circleSetoid_right D.edge (D.smooth s) (c, i + 2)
      rwa [t2] at this
    have key : circleSetoid D.edge (D.passThrough [c] (D.smooth s)) =
        circleSetoid D.edge (D.smooth s) ⊔ Setoid.ofPair ((c, i) : D.Dart) (c, i + 2) := by
      have hS : circleSetoid D.edge (D.smooth s) ≤
          circleSetoid D.edge (D.smooth s) ⊔ Setoid.ofPair ((c, i) : D.Dart) (c, i + 2) :=
        le_sup_left
      have hpair : (circleSetoid D.edge (D.smooth s) ⊔
          Setoid.ofPair ((c, i) : D.Dart) (c, i + 2)) (c, i) (c, i + 2) :=
        (le_sup_right : Setoid.ofPair ((c, i) : D.Dart) (c, i + 2) ≤ _) (Setoid.ofPair_rel _ _)
      apply le_antisymm
      · exact hle2 _ hS fun x y hx hy =>
          rel_of_rel_base _ (hS h01) hpair (Setoid.trans' _ hpair (hS h23)) hx hy
      · refine sup_le hle1 (Setoid.eqvGen_le ?_)
        rintro x y ⟨rfl, rfl⟩
        exact hS2 _ _ rfl rfl
    have hsep : ¬ circleSetoid D.edge (D.smooth s) (c, i) (c, i + 2) := by
      intro hrel
      have hinv : circleSetoid D.edge (D.smooth s) ≤
          Setoid.ker fun x : D.Dart => decide (x = (c, i) ∨ x = (c, i + 1)) := by
        refine circleSetoid_le (fun x => ?_) (fun x => ?_)
        · show decide (x = (c, i) ∨ x = (c, i + 1)) =
            decide (D.edge x = (c, i) ∨ D.edge x = (c, i + 1))
          by_cases h1 : x = (c, i)
          · simp [h1, hα0]
          by_cases h2 : x = (c, i + 1)
          · simp [h2, hα1]
          have h3 : D.edge x ≠ (c, i) := fun h' => h2 (by rw [← D.edge_edge x, h', hα0])
          have h4 : D.edge x ≠ (c, i + 1) := fun h' => h1 (by rw [← D.edge_edge x, h', hα1])
          simp [h1, h2, h3, h4]
        · show decide (x = (c, i) ∨ x = (c, i + 1)) =
            decide (D.smooth s x = (c, i) ∨ D.smooth s x = (c, i + 1))
          by_cases h1 : x = (c, i)
          · simp [h1, t0]
          by_cases h2 : x = (c, i + 1)
          · simp [h2, t1]
          have h3 : D.smooth s x ≠ (c, i) := fun h' =>
            h2 (by rw [← D.smooth_involutive s x, h', t0])
          have h4 : D.smooth s x ≠ (c, i + 1) := fun h' =>
            h1 (by rw [← D.smooth_involutive s x, h', t1])
          simp [h1, h2, h3, h4]
      have h5 := hinv hrel
      have n1 : ∀ j : ZMod 4, j + 2 ≠ j := by decide
      have n2 : ∀ j : ZMod 4, j + 2 ≠ j + 1 := by decide
      have h6 : ((c, i + 2) : D.Dart) ≠ (c, i) := fun h => n1 i (congrArg Prod.snd h)
      have h7 : ((c, i + 2) : D.Dart) ≠ (c, i + 1) := fun h => n2 i (congrArg Prod.snd h)
      simp [Setoid.ker_def, h6, h7] at h5
    have hcard := Setoid.card_quotient_sup_ofPair_of_not_rel (circleSetoid D.edge (D.smooth s)) hsep
    have hif : (if s c = D.isOver (c, i) then 1 else 0) = 1 := if_pos hu.symm
    show StateCircles.numCircles D.edge (D.smooth s) =
      StateCircles.numCircles D.edge (D.passThrough [c] (D.smooth s)) +
        if s c = D.isOver (c, i) then 1 else 0
    rw [hif]
    unfold StateCircles.numCircles
    rw [key]
    exact hcard.symm
  · -- the smoothing joins `d` to the previous dart: the same curves
    have t0 : D.smooth s (c, i) = (c, i + 3) := (if_neg hu).trans (Prod.ext rfl (a4 i))
    have t1 : D.smooth s (c, i + 1) = (c, i + 2) := by
      have h : D.isOver (c, i + 1) = s c := by
        rw [o1]
        revert hu
        cases D.isOver (c, i) <;> cases s c <;> simp
      exact (if_pos h).trans (Prod.ext rfl (a5 i))
    have h03 : circleSetoid D.edge (D.smooth s) (c, i) (c, i + 3) := by
      have := circleSetoid_right D.edge (D.smooth s) (c, i)
      rwa [t0] at this
    have h12 : circleSetoid D.edge (D.smooth s) (c, i + 1) (c, i + 2) := by
      have := circleSetoid_right D.edge (D.smooth s) (c, i + 1)
      rwa [t1] at this
    have key : circleSetoid D.edge (D.passThrough [c] (D.smooth s)) =
        circleSetoid D.edge (D.smooth s) :=
      le_antisymm (hle2 _ le_rfl fun x y hx hy =>
        rel_of_rel_base _ h01 (Setoid.trans' _ h01 h12) h03 hx hy) hle1
    have hif : (if s c = D.isOver (c, i) then 1 else 0) = 0 := if_neg fun h => hu h.symm
    show StateCircles.numCircles D.edge (D.smooth s) =
      StateCircles.numCircles D.edge (D.passThrough [c] (D.smooth s)) +
        if s c = D.isOver (c, i) then 1 else 0
    rw [hif, Nat.add_zero]
    unfold StateCircles.numCircles
    rw [key]

/-- **Circles of a diagram with a curl added.**  Let `D'` be the diagram `D` with a curl added.
The crossings of `D` are matched by an injective map `f` with the crossings of `D'` other than
the crossing `x` of the curl, and every state of `D'` has the circles of the corresponding state
of `D`, and one more if it gives the `B`-smoothing to the crossing of a negative curl, or the
`A`-smoothing to the crossing of a positive curl. -/
theorem AddsCurl.exists_numCircles_eq {positive : Bool} {D D' : PD}
    (h : AddsCurl positive D D') :
    ∃ (f : D.Crossing → D'.Crossing) (x : D'.Crossing), Function.Injective f ∧
      (∀ u, f u ≠ x) ∧ (∀ v, v = x ∨ ∃ u, f u = v) ∧
      ∀ s : D'.State, D'.numCircles s =
        D.numCircles (fun u => s (f u)) + if s x = !positive then 1 else 0 := by
  obtain ⟨d, hd, hover, hE⟩ := h
  obtain ⟨f, hf, hrange, hnum⟩ := hE.exists_numCircles_eq (List.nodup_singleton _)
  refine ⟨f, d.1, hf, (hrange d.1).mp (List.mem_singleton.mpr rfl), fun v => ?_, fun s => ?_⟩
  · by_cases hv : ∃ u, f u = v
    · exact Or.inr hv
    · exact Or.inl (List.mem_singleton.mp ((hrange v).mpr fun u hu => hv ⟨u, hu⟩))
  · rw [D'.numCircles_eq s, D'.numCircles_smooth_curl hd s, hnum s, hover]
    omega

end PD

end Diagram
