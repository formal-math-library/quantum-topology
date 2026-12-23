import Canon.Lemmas.Diagram.PlanarityCriterion
import Canon.Lemmas.Diagram.Raw.Flows
import Canon.Lemmas.Diagram.StraightenedPath
import Canon.Lemmas.Diagram.Orientable

/-!
# Erasing a curl or a face with two sides keeps a code planar

When crossings of a diagram `D'` are erased, the strands being pulled straight through them
(`Diagram.PD.Erases`), the arcs that result need not be those of a diagram: the picture may
only fit on a surface of higher genus.  They are the arcs of a diagram when the crossing erased
carries a curl, or when the two crossings erased are the corners of a face with two sides: these
are the erasures of the first and second Reidemeister moves.

The proofs use the flow criterion `Diagram.faceCount_eq_of_flows`.  A flow on the arcs pulled
straight is extended to a flow on `D'`: at a dart of an erased crossing whose arc leaves the
erased crossings it is minus the value at the other end of the arc, and the values on the arcs
between erased crossings are chosen so that the four values at each erased crossing add up to
zero, which is possible because the flow has sum zero over the arcs entering the erased
crossings.  A face potential of the extended flow on `D'` then restricts to a face potential on
the arcs pulled straight; this is checked along the few paths through the erased crossings.

## Main results

* `Diagram.PD.exists_potential_of_straightened_flows`: the flow criterion for the arcs pulled
  straight, stated on the darts of the larger diagram.
* `Diagram.PD.exists_erases`: a list of crossings of a diagram can be erased when the arcs
  pulled straight satisfy that criterion.
* `Diagram.PD.IsPlanar.exists_potential_ne`: on a diagram some face potential separates the two
  sides of every arc.
* `Diagram.PD.IsPlanar.exists_potential_straightened_curl`,
  `Diagram.PD.IsPlanar.exists_erases_curl`: a curl of a diagram can be erased.
* `Diagram.PD.IsPlanar.exists_potential_straightened_bigon`,
  `Diagram.PD.IsPlanar.exists_erases_bigon`: the two corners of a face with two sides of a
  diagram can be erased.
-/

namespace Diagram

namespace PD

variable {D' : PD}

/-- A dart away from the erased crossings whose arc ends away from them keeps its arc when the
strands are pulled straight. -/
theorem straightened_eq_edge_of_notMem {cs : List D'.Crossing} (hcs : cs.Nodup) {d : D'.Dart}
    (hd : d.1 ∉ cs) (hd' : (D'.edge d).1 ∉ cs) : D'.straightened cs d = D'.edge d :=
  straightened_eq_of_exits hcs hd (Exits.done hd')

/-- Pulling strands straight carries the darts at the erased crossings to such darts. -/
theorem straightened_fst_mem {cs : List D'.Crossing} {d : D'.Dart} (hd : d.1 ∈ cs) :
    (D'.straightened cs d).1 ∈ cs := by
  have h := D'.straightened_of_mem hd d.2
  have h' : D'.straightened cs d = (d.1, d.2 + 2) := h
  rw [h']
  exact hd

/-- For a dart away from the erased crossings, the arc of its partner after the strands are
pulled straight ends at an erased crossing exactly if its own arc does. -/
theorem edge_straightened_mem_iff {cs : List D'.Crossing} (hcs : cs.Nodup) {d : D'.Dart}
    (hd : d.1 ∉ cs) :
    (D'.edge (D'.straightened cs d)).1 ∈ cs ↔ (D'.edge d).1 ∈ cs := by
  have key : ∀ d : D'.Dart, d.1 ∉ cs → (D'.edge d).1 ∉ cs →
      (D'.edge (D'.straightened cs d)).1 ∉ cs := by
    intro d hd hd'
    rw [straightened_eq_edge_of_notMem hcs hd hd', D'.edge_edge]
    exact hd
  constructor
  · intro h
    by_contra h'
    exact key d hd h' h
  · intro h
    by_contra h'
    have h'' := key _ (D'.straightened_fst_not_mem hd) h'
    rw [D'.straightened_straightened] at h''
    exact h'' h

/-- A function on the darts that vanishes at the erased crossings and changes sign along the
arcs pulled straight has sum zero over the arcs that enter the erased crossings. -/
theorem sum_edge_of_mem_eq_zero {cs : List D'.Crossing} (hcs : cs.Nodup) (w : D'.Dart → ℤ)
    (h0 : ∀ d, d.1 ∈ cs → w d = 0) (hS : ∀ d, w (D'.straightened cs d) = -w d) :
    ∑ d : D'.Dart, (if d.1 ∈ cs then w (D'.edge d) else 0) = 0 := by
  have h1 : ∑ d : D'.Dart, (if d.1 ∈ cs then w (D'.edge d) else 0) =
      ∑ d : D'.Dart, (if (D'.edge d).1 ∈ cs then w d else 0) := by
    rw [← Equiv.sum_comp D'.edgePerm]
    refine Finset.sum_congr rfl fun d _ => ?_
    change (if (D'.edge d).1 ∈ cs then w (D'.edge (D'.edge d)) else 0) = _
    rw [D'.edge_edge]
  rw [h1]
  refine Finset.sum_involution (fun d _ => D'.straightened cs d) ?_ ?_ ?_ ?_
  · intro d _
    by_cases hd : d.1 ∈ cs
    · rw [h0 d hd, h0 _ (straightened_fst_mem hd)]
      simp
    · rw [if_congr (edge_straightened_mem_iff hcs hd) rfl rfl, hS]
      split_ifs <;> simp
  · intro d _ _
    exact D'.straightened_ne cs d
  · intro d _
    exact Finset.mem_univ _
  · intro d _
    exact D'.straightened_straightened cs d

/-- The sum of a function over the darts at the crossings of a list without repetitions is the
sum, over the list, of its sums around the crossings. -/
theorem sum_ite_mem_eq_sum_map {cs : List D'.Crossing} (hcs : cs.Nodup) (F : D'.Dart → ℤ) :
    ∑ d : D'.Dart, (if d.1 ∈ cs then F d else 0) =
      (cs.map fun c => ∑ i : ZMod 4, F (c, i)).sum := by
  rw [Fintype.sum_prod_type, ← List.sum_toFinset _ hcs]
  have h1 : ∀ c : D'.Crossing, ∑ i : ZMod 4, (if c ∈ cs then F (c, i) else 0) =
      if c ∈ cs then ∑ i : ZMod 4, F (c, i) else 0 := by
    intro c
    by_cases hc : c ∈ cs
    · simp [hc]
    · simp [hc]
  rw [Finset.sum_congr rfl fun c _ => h1 c, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext c
  simp

/-- **Flows on the arcs pulled straight.** Let the arcs `ed` between `m` crossings be the arcs
of `D'` pulled straight through the crossings of a list, by a relabelling `f`, `r` of the
remaining crossings.  Suppose that every integer function on the darts of `D'` that vanishes at
the erased crossings, changes sign along the arcs pulled straight and has sum zero around every
other crossing is the coboundary of a rational function on the darts away from the erased
crossings that is constant along the faces of the arcs pulled straight.  Then every integer flow
on the arcs `ed` has a rational face potential. -/
theorem exists_potential_of_straightened_flows {cs : List D'.Crossing} {m : ℕ}
    {ed : Fin m × ZMod 4 → Fin m × ZMod 4} {f : Fin m → D'.Crossing} {r : Fin m → ZMod 4}
    (hf : Function.Injective f) (hmem : ∀ b, b ∈ cs ↔ ∀ x, f x ≠ b)
    (hedge : ∀ x i, D'.straightened cs (f x, i + r x) =
      (f (ed (x, i)).1, (ed (x, i)).2 + r (ed (x, i)).1))
    (hflow : ∀ w : D'.Dart → ℤ, (∀ d, d.1 ∈ cs → w d = 0) →
      (∀ d, w (D'.straightened cs d) = -w d) → (∀ c, c ∉ cs → ∑ i : ZMod 4, w (c, i) = 0) →
      ∃ g : D'.Dart → ℚ, (∀ d, d.1 ∉ cs → g (D'.rot (D'.straightened cs d)) = g d) ∧
        ∀ d, d.1 ∉ cs → (w d : ℚ) = g d - g (D'.straightened cs d))
    (z : Fin m × ZMod 4 → ℤ) (hz : ∀ d, z (ed d) = -z d)
    (hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0) :
    ∃ g : Fin m × ZMod 4 → ℚ, (∀ d, g ((ed d).1, (ed d).2 + 1) = g d) ∧
      ∀ d, (z d : ℚ) = g d - g (ed d) := by
  obtain ⟨ι, hι⟩ : ∃ ι : Fin m × ZMod 4 → D'.Dart, ∀ y, ι y = (f y.1, y.2 + r y.1) :=
    ⟨_, fun _ => rfl⟩
  have hιinj : Function.Injective ι := by
    rintro ⟨x, i⟩ ⟨y, j⟩ h
    rw [hι, hι] at h
    have h1 : x = y := hf (congrArg Prod.fst h)
    subst h1
    have h2 : i + r x = j + r x := congrArg Prod.snd h
    rw [add_right_cancel h2]
  have hιN : ∀ y, (ι y).1 ∉ cs := fun y hy => by
    rw [hι] at hy
    exact (hmem _).1 hy y.1 rfl
  have hιsurj : ∀ d : D'.Dart, d.1 ∉ cs → ∃ y, ι y = d := by
    intro d hd
    have : ∃ x, f x = d.1 := by
      by_contra hcon
      exact hd ((hmem _).2 fun x hx => hcon ⟨x, hx⟩)
    obtain ⟨x, hx⟩ := this
    exact ⟨(x, d.2 - r x), (hι _).trans (Prod.ext hx (sub_add_cancel _ _))⟩
  have hιedge : ∀ y, ι (ed y) = D'.straightened cs (ι y) := fun y => by
    rw [hι, hι]
    exact (hedge y.1 y.2).symm
  have hιrot : ∀ y : Fin m × ZMod 4, D'.rot (ι y) = ι (y.1, y.2 + 1) := fun y => by
    rw [hι, hι]
    exact Prod.ext rfl (add_right_comm _ _ _)
  have hwι : ∀ y, Function.extend ι z 0 (ι y) = z y := fun y => hιinj.extend_apply z 0 y
  have hw0 : ∀ d : D'.Dart, d.1 ∈ cs → Function.extend ι z 0 d = 0 := by
    intro d hd
    refine Function.extend_apply' _ _ _ ?_
    rintro ⟨y, rfl⟩
    exact hιN y hd
  have hwS : ∀ d : D'.Dart, Function.extend ι z 0 (D'.straightened cs d) =
      -Function.extend ι z 0 d := by
    intro d
    by_cases hd : d.1 ∈ cs
    · rw [hw0 _ hd, hw0 _ (straightened_fst_mem hd), neg_zero]
    · obtain ⟨y, rfl⟩ := hιsurj d hd
      rw [← hιedge, hwι, hwι, hz]
  have hwc : ∀ c, c ∉ cs → ∑ i : ZMod 4, Function.extend ι z 0 (c, i) = 0 := by
    intro c hc'
    obtain ⟨y, hy⟩ := hιsurj (c, 0) hc'
    have hcy : f y.1 = c := by
      rw [hι] at hy
      exact congrArg Prod.fst hy
    have h1 : ∀ i : ZMod 4, Function.extend ι z 0 (c, i) = z (y.1, i - r y.1) := by
      intro i
      rw [← hwι, hι]
      exact congrArg _ (Prod.ext hcy.symm (sub_add_cancel _ _).symm)
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← hc y.1]
    exact (Equiv.subRight (r y.1)).sum_comp fun i => z (y.1, i)
  obtain ⟨g, hg1, hg2⟩ := hflow (Function.extend ι z 0) hw0 hwS hwc
  refine ⟨fun y => g (ι y), fun y => ?_, fun y => ?_⟩
  · change g (ι ((ed y).1, (ed y).2 + 1)) = g (ι y)
    rw [← hιrot, hιedge]
    exact hg1 _ (hιN y)
  · change (z y : ℚ) = g (ι y) - g (ι (ed y))
    rw [hιedge, ← hwι]
    exact hg2 _ (hιN y)

/-- **Erased diagrams exist.** Let the arcs of a diagram, pulled straight through the crossings
of a given list, satisfy the flow criterion.  Then the diagram has a diagram obtained from it by
erasing these crossings, the strands being pulled straight through them. -/
theorem exists_erases (D' : PD) (cs : List D'.Crossing)
    (hflow : ∀ w : D'.Dart → ℤ, (∀ d, d.1 ∈ cs → w d = 0) →
      (∀ d, w (D'.straightened cs d) = -w d) → (∀ c, c ∉ cs → ∑ i : ZMod 4, w (c, i) = 0) →
      ∃ g : D'.Dart → ℚ, (∀ d, d.1 ∉ cs → g (D'.rot (D'.straightened cs d)) = g d) ∧
        ∀ d, d.1 ∉ cs → (w d : ℚ) = g d - g (D'.straightened cs d)) :
    ∃ D : PD, D'.Erases cs D := by
  obtain ⟨m, ⟨φ⟩⟩ : ∃ m, Nonempty (Fin m ≃ {c : D'.Crossing // c ∉ cs}) :=
    ⟨_, ⟨(Fintype.equivFin _).symm⟩⟩
  have hJ : ∀ y y' : Fin m × ZMod 4,
      (((φ y.1).1, y.2) : D'.Dart) = ((φ y'.1).1, y'.2) → y = y' := fun y y' hyy =>
    Prod.ext (φ.injective (Subtype.val_injective (Prod.mk.inj hyy).1)) (Prod.mk.inj hyy).2
  have hex : ∀ y : Fin m × ZMod 4, ∃ y' : Fin m × ZMod 4,
      (((φ y'.1).1, y'.2) : D'.Dart) = D'.straightened cs ((φ y.1).1, y.2) := by
    intro y
    have h := D'.straightened_fst_not_mem (cs := cs) (d := ((φ y.1).1, y.2)) (φ y.1).2
    refine ⟨(φ.symm ⟨_, h⟩, (D'.straightened cs ((φ y.1).1, y.2)).2), ?_⟩
    rw [Equiv.apply_symm_apply]
  choose ed hed using hex
  have hee : ∀ y, ed (ed y) = y := fun y =>
    hJ _ _ (by rw [hed, hed, D'.straightened_straightened])
  have hne : ∀ y, ed y ≠ y := fun y hy => by
    have h1 := hed y
    rw [hy] at h1
    exact D'.straightened_ne cs _ h1.symm
  have hφ : Function.Injective fun x => (φ x).1 := fun x x' hx =>
    φ.injective (Subtype.val_injective hx)
  have hmem : ∀ b, b ∈ cs ↔ ∀ x, (φ x).1 ≠ b := by
    refine fun b => ⟨fun hb x hx => ?_, fun hb => ?_⟩
    · exact (φ x).2 (hx ▸ hb)
    · by_contra hb'
      refine hb (φ.symm ⟨b, hb'⟩) ?_
      rw [Equiv.apply_symm_apply]
  have hedge : ∀ x i, D'.straightened cs ((φ x).1, i + (0 : ZMod 4)) =
      ((φ (ed (x, i)).1).1, (ed (x, i)).2 + (0 : ZMod 4)) := fun x i => by
    rw [add_zero, add_zero]
    exact (hed (x, i)).symm
  refine ⟨{ numCrossings := m
            edge := ed
            edge_edge := hee
            edge_ne := hne
            isOver := fun y => D'.isOver ((φ y.1).1, y.2)
            isOver_rot := fun c i => D'.isOver_rot _ _
            loops := D'.loops + D'.closedStrands cs
            planar := ⟨⟨hee, faceCount_eq_of_flows ed hee hne
              (exists_potential_of_straightened_flows (r := fun _ => 0) hφ hmem hedge hflow)⟩⟩ },
    fun x => (φ x).1, fun _ => 0, rfl, hφ, hmem, hedge, fun x i => ?_⟩
  change D'.isOver ((φ x).1, i + 0) = D'.isOver ((φ x).1, i)
  rw [add_zero]

/-- On a planar code there is a rational function on the darts, constant around every face,
that takes different values at the two ends of every arc: no arc has the same face on both of
its sides. -/
theorem IsPlanar.exists_potential_ne {D : PD} (hD : D.IsPlanar) :
    ∃ g : D.Dart → ℚ, (∀ d, g (D.rot (D.edge d)) = g d) ∧ ∀ d, g d ≠ g (D.edge d) := by
  obtain ⟨o⟩ := D.nonempty_orientation
  have hz : ∀ d, (if o.out (D.edge d) then (1 : ℤ) else -1) = -(if o.out d then 1 else -1) := by
    intro d
    rw [o.out_edge]
    cases o.out d <;> simp
  have hc : ∀ c, ∑ i : ZMod 4, (if o.out (c, i) then (1 : ℤ) else -1) = 0 := by
    intro c
    have h02 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
    have h13 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
    have h4 : ∑ i : ZMod 4, (if o.out (c, i) then (1 : ℤ) else -1) =
        (if o.out (c, 0) then 1 else -1) + (if o.out (c, 1) then 1 else -1) +
          (if o.out (c, 2) then 1 else -1) + (if o.out (c, 3) then 1 else -1) :=
      Fin.sum_univ_four _
    rw [h4, h02, h13]
    cases o.out (c, 0) <;> cases o.out (c, 1) <;> simp
  obtain ⟨g, hg1, hg2⟩ := hD.exists_flow_potential (fun d => if o.out d then 1 else -1) hz hc
  refine ⟨g, hg1, fun d hd => ?_⟩
  have h := hg2 d
  rw [hd, sub_self] at h
  split_ifs at h <;> norm_num at h

/-- The last step of the proofs that erased codes are planar: a rational function on the darts
of `D'` that is constant around the faces and takes the same value at the two partners of every
dart away from the erased crossings, the old one and the new one, is constant around the faces
of the arcs pulled straight and has the same coboundary there. -/
theorem potential_straightened {cs : List D'.Crossing} (g : D'.Dart → ℚ)
    (hg1 : ∀ d, g (D'.rot (D'.edge d)) = g d) (w : D'.Dart → ℤ)
    (hg2 : ∀ d, d.1 ∉ cs → (w d : ℚ) = g d - g (D'.edge d))
    (hC : ∀ d, d.1 ∉ cs → g (D'.straightened cs d) = g (D'.edge d)) :
    (∀ d, d.1 ∉ cs → g (D'.rot (D'.straightened cs d)) = g d) ∧
      ∀ d, d.1 ∉ cs → (w d : ℚ) = g d - g (D'.straightened cs d) := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · have h1 := hg1 (D'.edge (D'.straightened cs d))
    rw [D'.edge_edge] at h1
    rw [h1, ← hC _ (D'.straightened_fst_not_mem hd), D'.straightened_straightened]
  · rw [hC d hd]
    exact hg2 d hd

/-- The next dart counterclockwise is a different dart. -/
theorem rot_ne (D : PD) (d : D.Dart) : D.rot d ≠ d := by
  have h : ∀ i : ZMod 4, i + 1 ≠ i := by decide
  exact fun h' => h d.2 (congrArg Prod.snd h')

/-- The second dart counterclockwise from a dart is a different dart. -/
theorem rot_rot_ne (D : PD) (d : D.Dart) : D.rot (D.rot d) ≠ d := by
  rw [D.rot_rot]
  exact D.opp_ne d

/-- The third dart counterclockwise from a dart is a different dart. -/
theorem rot_rot_rot_ne (D : PD) (d : D.Dart) : D.rot (D.rot (D.rot d)) ≠ d := by
  have h : ∀ i : ZMod 4, i + 1 + 1 + 1 ≠ i := by decide
  exact fun h' => h d.2 (congrArg Prod.snd h')

/-- Four quarter turns return to the same dart. -/
theorem rot_rot_rot_rot (D : PD) (d : D.Dart) : D.rot (D.rot (D.rot (D.rot d))) = d := by
  have h : ∀ i : ZMod 4, i + 1 + 1 + 1 + 1 = i := by decide
  exact Prod.ext rfl (h d.2)

/-- A dart at the crossing of a dart `d` is `d` or one of the three darts after it. -/
theorem eq_or_rot_of_fst_eq (D : PD) {x d : D.Dart} (h : x.1 = d.1) :
    x = d ∨ x = D.rot d ∨ x = D.rot (D.rot d) ∨ x = D.rot (D.rot (D.rot d)) := by
  have key : ∀ i j : ZMod 4, j = i ∨ j = i + 1 ∨ j = i + 1 + 1 ∨ j = i + 1 + 1 + 1 := by decide
  rcases key d.2 x.2 with h' | h' | h' | h'
  · exact Or.inl (Prod.ext h h')
  · exact Or.inr (Or.inl (Prod.ext h h'))
  · exact Or.inr (Or.inr (Or.inl (Prod.ext h h')))
  · exact Or.inr (Or.inr (Or.inr (Prod.ext h h')))

/-- The function that extends a function `w` on the darts away from the erased crossings by
minus its value at the other end of the arc, at the darts of the erased crossings, changes sign
along every arc. -/
theorem ite_edge_eq_neg {cs : List D'.Crossing} (hcs : cs.Nodup) (w : D'.Dart → ℤ)
    (h0 : ∀ d, d.1 ∈ cs → w d = 0) (hS : ∀ d, w (D'.straightened cs d) = -w d) (x : D'.Dart) :
    (if (D'.edge x).1 ∈ cs then -w (D'.edge (D'.edge x)) else w (D'.edge x)) =
      -(if x.1 ∈ cs then -w (D'.edge x) else w x) := by
  rw [D'.edge_edge]
  by_cases hx : x.1 ∈ cs <;> by_cases hx' : (D'.edge x).1 ∈ cs
  · rw [if_pos hx, if_pos hx', h0 x hx, h0 _ hx', neg_zero, neg_zero]
  · rw [if_pos hx, if_neg hx', neg_neg]
  · rw [if_neg hx, if_pos hx']
  · rw [if_neg hx, if_neg hx', ← straightened_eq_edge_of_notMem hcs hx hx', hS]

/-- **Pulling the strand straight through a curl.** If an arc of the diagram `D'` joins a dart
to the next dart counterclockwise at the same crossing, then the arcs of `D'` pulled straight
through this crossing satisfy the flow criterion. -/
theorem IsPlanar.exists_potential_straightened_curl (hD : D'.IsPlanar) {d : D'.Dart}
    (hd : D'.edge d = D'.rot d) (w : D'.Dart → ℤ) (hw0 : ∀ x, x.1 ∈ [d.1] → w x = 0)
    (hwS : ∀ x, w (D'.straightened [d.1] x) = -w x)
    (hwc : ∀ c, c ∉ [d.1] → ∑ i : ZMod 4, w (c, i) = 0) :
    ∃ g : D'.Dart → ℚ, (∀ x, x.1 ∉ [d.1] → g (D'.rot (D'.straightened [d.1] x)) = g x) ∧
      ∀ x, x.1 ∉ [d.1] → (w x : ℚ) = g x - g (D'.straightened [d.1] x) := by
  have hcs : [d.1].Nodup := List.nodup_singleton _
  have hd' : D'.edge (D'.rot d) = d := by rw [← hd, D'.edge_edge]
  have hsum := sum_edge_of_mem_eq_zero hcs w hw0 hwS
  rw [sum_ite_mem_eq_sum_map hcs] at hsum
  have hz := ite_edge_eq_neg hcs w hw0 hwS
  have hc : ∀ c, ∑ i : ZMod 4,
      (if ((c, i) : D'.Dart).1 ∈ [d.1] then -w (D'.edge (c, i)) else w (c, i)) = 0 := by
    intro c
    by_cases hc' : c ∈ [d.1]
    · rw [Finset.sum_congr rfl fun i _ => if_pos hc', Finset.sum_neg_distrib,
        List.mem_singleton.1 hc']
      simpa using hsum
    · rw [Finset.sum_congr rfl fun i _ => if_neg hc']
      exact hwc c hc'
  obtain ⟨g, hg1, hg2⟩ := hD.exists_flow_potential
    (fun x => if x.1 ∈ [d.1] then -w (D'.edge x) else w x) hz hc
  have hg1' : ∀ y, g (D'.rot y) = g (D'.edge y) := by
    intro y
    have h1 := hg1 (D'.edge y)
    rwa [D'.edge_edge] at h1
  refine ⟨g, potential_straightened g hg1 w (fun x hx => ?_) fun x hx => ?_⟩
  · have h1 := hg2 x
    rwa [if_neg hx] at h1
  · by_cases hx' : (D'.edge x).1 ∈ [d.1]
    · have hxe : ∀ y : D'.Dart, y.1 = d.1 → D'.edge x ≠ D'.edge y := by
        intro y hy hxy
        have h1 : x = y := by rw [← D'.edge_edge x, hxy, D'.edge_edge]
        exact hx (List.mem_singleton.2 (h1 ▸ hy))
      have hinv : ∀ {u v : D'.Dart}, D'.edge u = v → u = D'.edge v := fun {u v} huv => by
        rw [← huv, D'.edge_edge]
      rcases D'.eq_or_rot_of_fst_eq (List.mem_singleton.1 hx') with h1 | h1 | h1 | h1
      · exact absurd (h1.trans hd'.symm) (hxe _ rfl)
      · exact absurd (h1.trans hd.symm) (hxe _ rfl)
      · have hnot : (D'.edge (D'.rot (D'.rot (D'.rot d)))).1 ∉ [d.1] := by
          intro hmem
          rcases D'.eq_or_rot_of_fst_eq (List.mem_singleton.1 hmem) with h2 | h2 | h2 | h2
          · exact D'.rot_rot_ne _ ((hinv h2).trans hd)
          · exact D'.rot_rot_rot_ne _ ((hinv h2).trans hd')
          · exact hxe (D'.rot (D'.rot (D'.rot d))) rfl (h1.trans h2.symm)
          · exact D'.edge_ne _ h2
        have hS : D'.straightened [d.1] x = D'.edge (D'.rot (D'.rot (D'.rot d))) := by
          refine straightened_eq_of_exits hcs hx ?_
          rw [h1]
          refine Exits.step List.mem_cons_self ?_
          rw [← D'.rot_rot, D'.rot_rot_rot_rot, hd]
          refine Exits.step List.mem_cons_self ?_
          rw [← D'.rot_rot]
          exact Exits.done hnot
        rw [hS, h1, ← hg1', D'.rot_rot_rot_rot, hg1', hd']
      · have hnot : (D'.edge (D'.rot (D'.rot d))).1 ∉ [d.1] := by
          intro hmem
          rcases D'.eq_or_rot_of_fst_eq (List.mem_singleton.1 hmem) with h2 | h2 | h2 | h2
          · exact D'.rot_ne _ ((hinv h2).trans hd)
          · exact D'.rot_rot_ne _ ((hinv h2).trans hd')
          · exact D'.edge_ne _ h2
          · exact hxe (D'.rot (D'.rot d)) rfl (h1.trans h2.symm)
        have hS : D'.straightened [d.1] x = D'.edge (D'.rot (D'.rot d)) := by
          refine straightened_eq_of_exits hcs hx ?_
          rw [h1]
          refine Exits.step List.mem_cons_self ?_
          rw [← D'.rot_rot, D'.rot_rot_rot_rot, hd']
          refine Exits.step List.mem_cons_self ?_
          rw [← D'.rot_rot]
          exact Exits.done hnot
        rw [hS, h1, ← hg1']
    · rw [straightened_eq_edge_of_notMem hcs hx hx']

/-- A diagram with a curl has a diagram with the crossing of the curl erased. -/
theorem IsPlanar.exists_erases_curl {D' : PD} (hD : D'.IsPlanar) {d : D'.Dart}
    (hd : D'.edge d = D'.rot d) : ∃ D : PD, D'.Erases [d.1] D ∧ D.IsPlanar := by
  obtain ⟨D, h⟩ := D'.exists_erases [d.1] (hD.exists_potential_straightened_curl hd)
  exact ⟨D, h, D.isPlanar⟩

/-- The sum of a function over the four darts of the crossing of a dart `d`, starting from
`d`. -/
theorem sum_crossing_eq_rot (D : PD) (F : D.Dart → ℤ) (d : D.Dart) :
    ∑ i : ZMod 4, F (d.1, i) =
      F d + F (D.rot d) + F (D.rot (D.rot d)) + F (D.rot (D.rot (D.rot d))) := by
  have h0 : ((d.1, 0 + d.2) : D.Dart) = d := Prod.ext rfl (zero_add _)
  have h1 : ((d.1, 1 + d.2) : D.Dart) = D.rot d := Prod.ext rfl (add_comm _ _)
  have k2 : ∀ j : ZMod 4, 2 + j = j + 1 + 1 := by decide
  have k3 : ∀ j : ZMod 4, 3 + j = j + 1 + 1 + 1 := by decide
  have h2 : ((d.1, 2 + d.2) : D.Dart) = D.rot (D.rot d) := Prod.ext rfl (k2 _)
  have h3 : ((d.1, 3 + d.2) : D.Dart) = D.rot (D.rot (D.rot d)) := Prod.ext rfl (k3 _)
  rw [← Equiv.sum_comp (Equiv.addRight d.2)]
  have h4 : ∑ i : ZMod 4, F (d.1, (Equiv.addRight d.2) i) =
      F (d.1, 0 + d.2) + F (d.1, 1 + d.2) + F (d.1, 2 + d.2) + F (d.1, 3 + d.2) :=
    Fin.sum_univ_four _
  rw [h4, h0, h1, h2, h3]

/-- In a planar code with a face with two sides, the arcs that leave the two crossings of the
face at the darts opposite to its two corners do not join these two darts with each other, and
neither do the arcs that leave at the two remaining darts: either would be an arc with the same
face on both of its sides. -/
theorem IsPlanar.bigon_edge_ne (hD : D'.IsPlanar) {a b : D'.Dart}
    (h1 : D'.edge (D'.rot a) = b) (h2 : D'.edge (D'.rot b) = a) :
    D'.edge (D'.rot (D'.rot b)) ≠ D'.rot (D'.rot a) ∧
      D'.edge (D'.rot (D'.rot (D'.rot b))) ≠ D'.rot (D'.rot (D'.rot a)) := by
  obtain ⟨g, hg, hne⟩ := hD.exists_potential_ne
  have hg1 : ∀ y, g (D'.rot y) = g (D'.edge y) := by
    intro y
    have h := hg (D'.edge y)
    rwa [D'.edge_edge] at h
  refine ⟨fun hbad => hne (D'.rot (D'.rot (D'.rot a))) ?_, fun hbad => hne (D'.rot (D'.rot a)) ?_⟩
  · have hbad' : D'.edge (D'.rot (D'.rot a)) = D'.rot (D'.rot b) := by
      rw [← hbad, D'.edge_edge]
    calc g (D'.rot (D'.rot (D'.rot a))) = g (D'.edge (D'.rot (D'.rot a))) := hg1 _
      _ = g (D'.rot (D'.rot b)) := by rw [hbad']
      _ = g (D'.edge (D'.rot b)) := hg1 _
      _ = g (D'.rot (D'.rot (D'.rot (D'.rot a)))) := by rw [h2, D'.rot_rot_rot_rot]
      _ = g (D'.edge (D'.rot (D'.rot (D'.rot a)))) := hg1 _
  · calc g (D'.rot (D'.rot a)) = g (D'.edge (D'.rot a)) := hg1 _
      _ = g (D'.rot (D'.rot (D'.rot (D'.rot b)))) := by rw [h1, D'.rot_rot_rot_rot]
      _ = g (D'.edge (D'.rot (D'.rot (D'.rot b)))) := hg1 _
      _ = g (D'.rot (D'.rot (D'.rot a))) := by rw [hbad]
      _ = g (D'.edge (D'.rot (D'.rot a))) := hg1 _

/-- One half of the comparison of face potentials for a face with two sides: let the two
crossings of the face be erased, let `z` be a flow on the code with a face potential `g` that
changes sign along the arcs pulled straight. For a dart away from the two crossings whose arc
ends at the first of them, the potential takes the same value at its old and at its new
partner. -/
theorem bigon_potential_aux {cs : List D'.Crossing} (hcs : cs.Nodup) {a b : D'.Dart}
    (hab : a.1 ≠ b.1) (hmem : ∀ c, c ∈ cs ↔ c = a.1 ∨ c = b.1)
    (h1 : D'.edge (D'.rot a) = b) (h2 : D'.edge (D'.rot b) = a)
    (hbad2 : D'.edge (D'.rot (D'.rot b)) ≠ D'.rot (D'.rot a))
    (hbad3 : D'.edge (D'.rot (D'.rot (D'.rot b))) ≠ D'.rot (D'.rot (D'.rot a)))
    (z : D'.Dart → ℤ) (g : D'.Dart → ℚ) (hg1 : ∀ y, g (D'.rot y) = g (D'.edge y))
    (hg2 : ∀ y, (z y : ℚ) = g y - g (D'.edge y)) (hze : ∀ y, z (D'.edge y) = -z y)
    (hzS : ∀ y, y.1 ∉ cs → z (D'.straightened cs y) = -z y)
    (hKa : z a + z (D'.rot a) + z (D'.rot (D'.rot a)) + z (D'.rot (D'.rot (D'.rot a))) = 0)
    (hKb : z b + z (D'.rot b) + z (D'.rot (D'.rot b)) + z (D'.rot (D'.rot (D'.rot b))) = 0)
    {x : D'.Dart} (hx : x.1 ∉ cs) (hxa : (D'.edge x).1 = a.1) :
    g (D'.straightened cs x) = g (D'.edge x) := by
  have h1' : D'.edge b = D'.rot a := by rw [← h1, D'.edge_edge]
  have h2' : D'.edge a = D'.rot b := by rw [← h2, D'.edge_edge]
  have hinv : ∀ {u v : D'.Dart}, D'.edge u = v → u = D'.edge v := fun {u v} huv => by
    rw [← huv, D'.edge_edge]
  have hA : ∀ u : D'.Dart, u.1 = a.1 → u.1 ∈ cs := fun u hu => (hmem _).2 (Or.inl hu)
  have hB : ∀ u : D'.Dart, u.1 = b.1 → u.1 ∈ cs := fun u hu => (hmem _).2 (Or.inr hu)
  have hxe : ∀ y : D'.Dart, y.1 ∈ cs → D'.edge x ≠ D'.edge y := by
    intro y hy hxy
    have h3 : x = y := by rw [← D'.edge_edge x, hxy, D'.edge_edge]
    exact hx (h3 ▸ hy)
  rcases D'.eq_or_rot_of_fst_eq hxa with hx0 | hx1 | hx2 | hx3
  · exact absurd (hx0.trans h2.symm) (hxe _ (hB _ rfl))
  · exact absurd (hx1.trans h1'.symm) (hxe _ (hB _ rfl))
  · by_cases hq : (D'.edge (D'.rot (D'.rot (D'.rot b)))).1 ∈ cs
    · rcases (hmem _).1 hq with hqa | hqb
      · rcases D'.eq_or_rot_of_fst_eq hqa with k0 | k1 | k2 | k3
        · exact absurd ((hinv k0).trans h2') (D'.rot_rot_ne _)
        · exact absurd ((hinv k1).trans h1) (D'.rot_rot_rot_ne _)
        · exact absurd (hx2.trans k2.symm) (hxe _ (hB _ rfl))
        · exact absurd k3 hbad3
      · rcases D'.eq_or_rot_of_fst_eq hqb with k0 | k1 | k2 | k3
        · exact absurd (congrArg Prod.fst ((hinv k0).trans h1')) (Ne.symm hab)
        · exact absurd (congrArg Prod.fst ((hinv k1).trans h2)) (Ne.symm hab)
        · have hnot : (D'.edge (D'.rot (D'.rot (D'.rot a)))).1 ∉ cs := by
            intro hm
            rcases (hmem _).1 hm with hma | hmb
            · rcases D'.eq_or_rot_of_fst_eq hma with m0 | m1 | m2 | m3
              · exact absurd (congrArg Prod.fst ((hinv m0).trans h2')) hab
              · exact absurd (congrArg Prod.fst ((hinv m1).trans h1)) hab
              · exact hxe (D'.rot (D'.rot (D'.rot a))) (hA _ rfl) (hx2.trans m2.symm)
              · exact D'.edge_ne _ m3
            · rcases D'.eq_or_rot_of_fst_eq hmb with m0 | m1 | m2 | m3
              · exact D'.rot_rot_ne _ ((hinv m0).trans h1')
              · exact D'.rot_rot_rot_ne _ ((hinv m1).trans h2)
              · exact absurd (congrArg Prod.fst ((hinv m2).trans (hinv k2).symm)) hab
              · exact absurd (congrArg Prod.fst ((hinv m3).trans k2)) hab
          have hS : D'.straightened cs x = D'.edge (D'.rot (D'.rot (D'.rot a))) := by
            refine straightened_eq_of_exits hcs hx ?_
            rw [hx2]
            refine Exits.step (hA _ rfl) ?_
            rw [← D'.rot_rot, D'.rot_rot_rot_rot, h2']
            refine Exits.step (hB _ rfl) ?_
            rw [← D'.rot_rot, k2]
            refine Exits.step (hB _ rfl) ?_
            rw [← D'.rot_rot, D'.rot_rot_rot_rot, h1']
            refine Exits.step (hA _ rfl) ?_
            rw [← D'.rot_rot]
            exact Exits.done hnot
          rw [hS, hx2]
          calc g (D'.edge (D'.rot (D'.rot (D'.rot a))))
              = g (D'.rot (D'.rot (D'.rot (D'.rot a)))) := (hg1 _).symm
            _ = g (D'.edge (D'.rot b)) := by rw [D'.rot_rot_rot_rot, h2]
            _ = g (D'.rot (D'.rot b)) := (hg1 _).symm
            _ = g (D'.edge (D'.rot (D'.rot (D'.rot b)))) := by rw [k2]
            _ = g (D'.rot (D'.rot (D'.rot (D'.rot b)))) := (hg1 _).symm
            _ = g (D'.edge (D'.rot a)) := by rw [D'.rot_rot_rot_rot, h1]
            _ = g (D'.rot (D'.rot a)) := (hg1 _).symm
        · exact absurd k3 (D'.edge_ne _)
    · have hS : D'.straightened cs x = D'.edge (D'.rot (D'.rot (D'.rot b))) := by
        refine straightened_eq_of_exits hcs hx ?_
        rw [hx2]
        refine Exits.step (hA _ rfl) ?_
        rw [← D'.rot_rot, D'.rot_rot_rot_rot, h2']
        refine Exits.step (hB _ rfl) ?_
        rw [← D'.rot_rot]
        exact Exits.done hq
      rw [hS, hx2]
      calc g (D'.edge (D'.rot (D'.rot (D'.rot b))))
          = g (D'.rot (D'.rot (D'.rot (D'.rot b)))) := (hg1 _).symm
        _ = g (D'.edge (D'.rot a)) := by rw [D'.rot_rot_rot_rot, h1]
        _ = g (D'.rot (D'.rot a)) := (hg1 _).symm
  · by_cases hq : (D'.edge (D'.rot (D'.rot b))).1 ∈ cs
    · rcases (hmem _).1 hq with hqa | hqb
      · rcases D'.eq_or_rot_of_fst_eq hqa with k0 | k1 | k2 | k3
        · exact absurd ((hinv k0).trans h2') (D'.rot_ne _)
        · exact absurd ((hinv k1).trans h1) (D'.rot_rot_ne _)
        · exact absurd k2 hbad2
        · exact absurd (hx3.trans k3.symm) (hxe _ (hB _ rfl))
      · rcases D'.eq_or_rot_of_fst_eq hqb with k0 | k1 | k2 | k3
        · exact absurd (congrArg Prod.fst ((hinv k0).trans h1')) (Ne.symm hab)
        · exact absurd (congrArg Prod.fst ((hinv k1).trans h2)) (Ne.symm hab)
        · exact absurd k2 (D'.edge_ne _)
        · have hnot : (D'.edge (D'.rot (D'.rot a))).1 ∉ cs := by
            intro hm
            rcases (hmem _).1 hm with hma | hmb
            · rcases D'.eq_or_rot_of_fst_eq hma with m0 | m1 | m2 | m3
              · exact absurd (congrArg Prod.fst ((hinv m0).trans h2')) hab
              · exact absurd (congrArg Prod.fst ((hinv m1).trans h1)) hab
              · exact D'.edge_ne _ m2
              · exact hxe (D'.rot (D'.rot a)) (hA _ rfl) (hx3.trans m3.symm)
            · rcases D'.eq_or_rot_of_fst_eq hmb with m0 | m1 | m2 | m3
              · exact D'.rot_ne _ ((hinv m0).trans h1')
              · exact D'.rot_rot_ne _ ((hinv m1).trans h2)
              · exact absurd (congrArg Prod.fst ((hinv m2).trans k3)) hab
              · exact absurd (congrArg Prod.fst ((hinv m3).trans (hinv k3).symm)) hab
          have hS : D'.straightened cs x = D'.edge (D'.rot (D'.rot a)) := by
            refine straightened_eq_of_exits hcs hx ?_
            rw [hx3]
            refine Exits.step (hA _ rfl) ?_
            rw [← D'.rot_rot, D'.rot_rot_rot_rot, h1]
            refine Exits.step (hB _ rfl) ?_
            rw [← D'.rot_rot, k3]
            refine Exits.step (hB _ rfl) ?_
            rw [← D'.rot_rot, D'.rot_rot_rot_rot, h2]
            refine Exits.step (hA _ rfl) ?_
            rw [← D'.rot_rot]
            exact Exits.done hnot
          rw [hS, hx3]
          exact (hg1 _).symm
    · have hS : D'.straightened cs x = D'.edge (D'.rot (D'.rot b)) := by
        refine straightened_eq_of_exits hcs hx ?_
        rw [hx3]
        refine Exits.step (hA _ rfl) ?_
        rw [← D'.rot_rot, D'.rot_rot_rot_rot, h1]
        refine Exits.step (hB _ rfl) ?_
        rw [← D'.rot_rot]
        exact Exits.done hq
      have hzx : z (D'.rot (D'.rot (D'.rot a))) = -z x := by rw [← hx3, hze]
      have hzb : z (D'.rot (D'.rot b)) = z x := by
        have h3 := hze (D'.edge (D'.rot (D'.rot b)))
        rw [D'.edge_edge, ← hS, hzS x hx, neg_neg] at h3
        exact h3
      have hza : z a = -z (D'.rot b) := by rw [← h2, hze]
      have hzb' : z b = -z (D'.rot a) := by rw [← h1, hze]
      have h4 : z (D'.rot (D'.rot a)) + z (D'.rot (D'.rot (D'.rot b))) = 0 := by linarith
      have h5 : (z (D'.rot (D'.rot a)) : ℚ) + (z (D'.rot (D'.rot (D'.rot b))) : ℚ) = 0 := by
        exact_mod_cast h4
      rw [hg2, hg2, ← hg1 (D'.rot (D'.rot a)), ← hg1 (D'.rot (D'.rot (D'.rot b))),
        D'.rot_rot_rot_rot, hg1 (D'.rot a), h1] at h5
      rw [hS, hx3, ← hg1]
      linarith

/-- **Pulling the strands straight through a face with two sides.** If two arcs of the
diagram `D'` join two different crossings and bound a face with two sides, then the arcs of `D'`
pulled straight through these two crossings satisfy the flow criterion. -/
theorem IsPlanar.exists_potential_straightened_bigon (hD : D'.IsPlanar) {a b : D'.Dart}
    (hab : a.1 ≠ b.1) (h1 : D'.edge (D'.rot a) = b) (h2 : D'.edge (D'.rot b) = a)
    (w : D'.Dart → ℤ) (hw0 : ∀ x, x.1 ∈ [a.1, b.1] → w x = 0)
    (hwS : ∀ x, w (D'.straightened [a.1, b.1] x) = -w x)
    (hwc : ∀ c, c ∉ [a.1, b.1] → ∑ i : ZMod 4, w (c, i) = 0) :
    ∃ g : D'.Dart → ℚ,
      (∀ x, x.1 ∉ [a.1, b.1] → g (D'.rot (D'.straightened [a.1, b.1] x)) = g x) ∧
      ∀ x, x.1 ∉ [a.1, b.1] → (w x : ℚ) = g x - g (D'.straightened [a.1, b.1] x) := by
  have hcs : [a.1, b.1].Nodup := List.nodup_cons.2 ⟨fun hm => hab (List.mem_singleton.1 hm),
    List.nodup_singleton _⟩
  have hmem : ∀ c, c ∈ [a.1, b.1] ↔ c = a.1 ∨ c = b.1 := fun c => by
    rw [List.mem_cons, List.mem_singleton]
  have hA : ∀ u : D'.Dart, u.1 = a.1 → u.1 ∈ [a.1, b.1] := fun u hu => (hmem _).2 (Or.inl hu)
  have hB : ∀ u : D'.Dart, u.1 = b.1 → u.1 ∈ [a.1, b.1] := fun u hu => (hmem _).2 (Or.inr hu)
  have h1' : D'.edge b = D'.rot a := by rw [← h1, D'.edge_edge]
  have h2' : D'.edge a = D'.rot b := by rw [← h2, D'.edge_edge]
  obtain ⟨hbad2, hbad3⟩ := hD.bigon_edge_ne h1 h2
  have hsum := sum_edge_of_mem_eq_zero hcs w hw0 hwS
  rw [sum_ite_mem_eq_sum_map hcs, List.map_cons, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_cons, List.sum_nil, add_zero, D'.sum_crossing_eq_rot (fun x => w (D'.edge x)) a,
    D'.sum_crossing_eq_rot (fun x => w (D'.edge x)) b, h2', h1, h1', h2,
    hw0 (D'.rot b) (hB _ rfl), hw0 b (hB _ rfl), hw0 (D'.rot a) (hA _ rfl),
    hw0 a (hA _ rfl)] at hsum
  obtain ⟨base, hbase⟩ : ∃ base : D'.Dart → ℤ,
      ∀ x, base x = if x.1 ∈ [a.1, b.1] then -w (D'.edge x) else w x := ⟨_, fun _ => rfl⟩
  have hbase0 : ∀ x, base (D'.edge x) = -base x := fun x => by
    rw [hbase, hbase]
    exact ite_edge_eq_neg hcs w hw0 hwS x
  have hbaseN : ∀ x : D'.Dart, x.1 ∉ [a.1, b.1] → base x = w x := fun x hx => by
    rw [hbase, if_neg hx]
  have hbaseE : ∀ x : D'.Dart, x.1 ∈ [a.1, b.1] → base x = -w (D'.edge x) := fun x hx => by
    rw [hbase, if_pos hx]
  obtain ⟨z, hz⟩ : ∃ z : D'.Dart → ℤ, ∀ x, z x = if x = a then
      -(base (D'.rot (D'.rot a)) + base (D'.rot (D'.rot (D'.rot a)))) else
      if x = D'.rot b then base (D'.rot (D'.rot a)) + base (D'.rot (D'.rot (D'.rot a)))
      else base x := ⟨_, fun _ => rfl⟩
  have hba : D'.rot b ≠ a := fun hh => hab (congrArg Prod.fst hh).symm
  have hza : z a = -(base (D'.rot (D'.rot a)) + base (D'.rot (D'.rot (D'.rot a)))) := by
    rw [hz, if_pos rfl]
  have hzb : z (D'.rot b) = base (D'.rot (D'.rot a)) + base (D'.rot (D'.rot (D'.rot a))) := by
    rw [hz, if_neg hba, if_pos rfl]
  have hzo : ∀ y, y ≠ a → y ≠ D'.rot b → z y = base y := fun y hya hyb => by
    rw [hz, if_neg hya, if_neg hyb]
  have hzA : ∀ y : D'.Dart, y.1 = a.1 → y ≠ a → z y = base y := by
    intro y hy hya
    refine hzo y hya fun hh => ?_
    have h3 : y.1 = (D'.rot b).1 := congrArg Prod.fst hh
    exact hab (hy.symm.trans h3)
  have hzB : ∀ y : D'.Dart, y.1 = b.1 → y ≠ D'.rot b → z y = base y := by
    intro y hy hyb
    refine hzo y (fun hh => ?_) hyb
    have h3 : y.1 = a.1 := congrArg Prod.fst hh
    exact hab (h3.symm.trans hy)
  have hzN : ∀ y : D'.Dart, y.1 ∉ [a.1, b.1] → z y = w y := by
    intro y hy
    have hya : y ≠ a := fun hh => hy (hA y (congrArg Prod.fst hh))
    have hyb : y ≠ D'.rot b := fun hh => by
      have h3 : y.1 = (D'.rot b).1 := congrArg Prod.fst hh
      exact hy (hB y h3)
    rw [hzo y hya hyb, hbaseN y hy]
  have hze : ∀ y, z (D'.edge y) = -z y := by
    intro y
    by_cases hya : y = a
    · rw [hya, h2', hzb, hza, neg_neg]
    · by_cases hyb : y = D'.rot b
      · rw [hyb, h2, hza, hzb]
      · rw [hzo y hya hyb, hzo (D'.edge y) (fun hh => hyb (by rw [← h2', ← hh, D'.edge_edge]))
          (fun hh => hya (by rw [← h2, ← hh, D'.edge_edge])), hbase0]
  have hKa : z a + z (D'.rot a) + z (D'.rot (D'.rot a)) + z (D'.rot (D'.rot (D'.rot a))) = 0 := by
    rw [hza, hzA (D'.rot a) rfl (D'.rot_ne a), hzA (D'.rot (D'.rot a)) rfl (D'.rot_rot_ne a),
      hzA (D'.rot (D'.rot (D'.rot a))) rfl (D'.rot_rot_rot_ne a),
      hbaseE (D'.rot a) (hA (D'.rot a) rfl), h1, hw0 b (hB b rfl)]
    ring
  have hKb : z b + z (D'.rot b) + z (D'.rot (D'.rot b)) + z (D'.rot (D'.rot (D'.rot b))) = 0 := by
    rw [hzb, hzB b rfl (fun hh => D'.rot_ne b hh.symm),
      hzB (D'.rot (D'.rot b)) rfl (D'.rot_ne (D'.rot b)),
      hzB (D'.rot (D'.rot (D'.rot b))) rfl (D'.rot_rot_ne (D'.rot b)), hbaseE b (hB b rfl), h1',
      hw0 (D'.rot a) (hA (D'.rot a) rfl), hbaseE (D'.rot (D'.rot a)) (hA (D'.rot (D'.rot a)) rfl),
      hbaseE (D'.rot (D'.rot (D'.rot a))) (hA (D'.rot (D'.rot (D'.rot a))) rfl),
      hbaseE (D'.rot (D'.rot b)) (hB (D'.rot (D'.rot b)) rfl),
      hbaseE (D'.rot (D'.rot (D'.rot b))) (hB (D'.rot (D'.rot (D'.rot b))) rfl)]
    linarith
  have hc : ∀ c, ∑ i : ZMod 4, z (c, i) = 0 := by
    intro c
    by_cases hc' : c ∈ [a.1, b.1]
    · rcases (hmem c).1 hc' with rfl | rfl
      · rw [D'.sum_crossing_eq_rot z a]
        exact hKa
      · rw [D'.sum_crossing_eq_rot z b]
        exact hKb
    · rw [Finset.sum_congr rfl fun i _ => hzN (c, i) hc']
      exact hwc c hc'
  obtain ⟨g, hg1, hg2⟩ := hD.exists_flow_potential z hze hc
  have hg1' : ∀ y, g (D'.rot y) = g (D'.edge y) := by
    intro y
    have h3 := hg1 (D'.edge y)
    rwa [D'.edge_edge] at h3
  have hzS : ∀ y : D'.Dart, y.1 ∉ [a.1, b.1] → z (D'.straightened [a.1, b.1] y) = -z y :=
    fun y hy => by rw [hzN _ (D'.straightened_fst_not_mem hy), hzN y hy, hwS]
  refine ⟨g, potential_straightened g hg1 w (fun x hx => ?_) fun x hx => ?_⟩
  · rw [← hzN x hx]
    exact hg2 x
  · by_cases hx' : (D'.edge x).1 ∈ [a.1, b.1]
    · rcases (hmem _).1 hx' with hxa | hxb
      · exact bigon_potential_aux hcs hab hmem h1 h2 hbad2 hbad3 z g hg1' hg2 hze hzS hKa hKb
          hx hxa
      · exact bigon_potential_aux hcs hab.symm (fun c => (hmem c).trans or_comm) h2 h1
          (fun hh => hbad2 (by rw [← hh, D'.edge_edge]))
          (fun hh => hbad3 (by rw [← hh, D'.edge_edge])) z g hg1' hg2 hze hzS hKb hKa hx hxb
    · rw [straightened_eq_edge_of_notMem hcs hx hx']

/-- A diagram with a face with two sides has a diagram with the two crossings of the face
erased. -/
theorem IsPlanar.exists_erases_bigon {D' : PD} (hD : D'.IsPlanar) {a b : D'.Dart}
    (hab : a.1 ≠ b.1) (h1 : D'.edge (D'.rot a) = b) (h2 : D'.edge (D'.rot b) = a) :
    ∃ D : PD, D'.Erases [a.1, b.1] D ∧ D.IsPlanar := by
  obtain ⟨D, h⟩ := D'.exists_erases [a.1, b.1]
    (hD.exists_potential_straightened_bigon hab h1 h2)
  exact ⟨D, h, D.isPlanar⟩

end PD

end Diagram
