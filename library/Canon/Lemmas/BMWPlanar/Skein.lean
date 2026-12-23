/-
Kauffman's relation on the diagram codes of networks labelled by `R` and `Q`.
-/
import Canon.Lemmas.BMWPlanar.BridgeMoves
import Canon.Lemmas.BMWPlanar.ReaderCurl

/-!
# The four codes of Kauffman's relation

Relation (v) of the planar algebra BMW compares four networks that differ in one place: a box
labelled `R`, the same box labelled `Q`, two vertical strings, and a cup above a cap.  Read on
diagram codes, the four networks are the four diagrams of Kauffman's relation: the code of the
network with `Q` is the code of the network with `R` with the crossing of the box changed, and
the codes of the other two networks are its two smoothings at this crossing.

* `PlanarAlgebraB.BMW.Model.Presents.skein`: the statement above, for any codes that have the
  arcs of the states read off the four lists of named slices.
* `PlanarAlgebraB.BMW.Model.sim_smoothing_zero`, `PlanarAlgebraB.BMW.Model.sim_smoothing_infty`:
  the state below a box with the darts of the box cut out in the two pairs of a smoothing
  corresponds to the state without the box, and to the state below a cup and a cap.  Both are
  computed in a finite picture of the pairing near the box
  (`Canon.Lemmas.BMWPlanar.BridgeErase`), once when the two strings that enter the box are
  different strings and once when they are the two ends of one string.
* `PlanarAlgebraB.BMW.Model.IsLocal.sim_window`: two readings of a block correspond, also when
  the window shows both ends of one string.
-/

namespace PlanarAlgebraB

namespace BMW

namespace Model

open Diagram

namespace IsLocal

variable {S : St} {h b c : ℕ} {P : Fin h → Pt} {bx : Fin b → ℕ} {cp : Fin c → ℕ}

/-- The points of the picture that hang beside a window are partners of points that hang, and
they do not show in the window. -/
theorem eq_part_of_mem_beside (H : IsLocal S P bx cp) {lrow r : List Pt} {T₀ : List (Loc h b c)}
    (hrow₀ : S.row = lrow ++ T₀.map (Loc.pt P S.e bx cp) ++ r) (hT₀ : ∀ j, Loc.hang j ∈ T₀)
    {x : Loc h b c} (hx : Loc.pt P S.e bx cp x ∈ lrow ++ r) : x ∉ T₀ ∧ ∃ j, x = Loc.part j := by
  have hmem : Loc.pt P S.e bx cp x ∈ S.row := by
    rw [hrow₀]
    rcases List.mem_append.1 hx with h' | h'
    · exact List.mem_append_left _ (List.mem_append_left _ h')
    · exact List.mem_append_right _ h'
  have hxT : x ∉ T₀ := by
    intro hxT
    have hnd := H.wf.nodup
    rw [hrow₀] at hnd
    have h1 : Loc.pt P S.e bx cp x ∈ T₀.map (Loc.pt P S.e bx cp) := List.mem_map_of_mem hxT
    rcases List.mem_append.1 hx with h' | h'
    · exact (List.disjoint_of_nodup_append (List.nodup_append.1 hnd).1) h' h1
    · exact (List.disjoint_of_nodup_append hnd) (List.mem_append_right _ h1) h'
  refine ⟨hxT, ?_⟩
  rcases H.eq_of_mem_row hmem with ⟨j, rfl⟩ | hj
  · exact absurd (hT₀ j) hxT
  · exact hj

/-- **Two readings of a block correspond**, also when partners of points that hang show in the
window.  Two states seen through the same window, whose pictures correspond by a permutation `σ`
of the indices on a set `J` of indices, correspond as states; the partners of points that hang
which do not show in the window at the start must belong to `J` and be fixed by `σ`. -/
theorem sim_window (H : IsLocal S P bx cp) {lrow r : List Pt} {T₀ : List (Loc h b c)}
    (hrow₀ : S.row = lrow ++ T₀.map (Loc.pt P S.e bx cp) ++ r) (hT₀ : ∀ j, Loc.hang j ∈ T₀)
    {n₀ : ℕ} {τ₁ τ₂ : Loc h b c → Loc h b c} {T₁ T₂ : List (Loc h b c)} {n₁ n₂ : ℕ}
    {S₁ S₂ : St} (w₁ : Window (Loc.pt P S.e bx cp) S.e lrow r n₀ τ₁ T₁ n₁ S₁)
    (w₂ : Window (Loc.pt P S.e bx cp) S.e lrow r n₀ τ₂ T₂ n₂ S₂) (W₂ : WF S₂)
    (σ : Equiv.Perm (Loc h b c)) (J : Set (Loc h b c)) (hJ : ∀ j ∈ J, τ₂ j ∈ J)
    (hσ : ∀ j ∈ J, τ₁ (σ j) = σ (τ₂ j)) (hT : T₁ = T₂.map σ) (hTJ : ∀ j ∈ T₂, j ∈ J)
    (hpart : ∀ j, Loc.part j ∉ T₀ → Loc.part j ∈ J ∧ σ (Loc.part j) = Loc.part j) :
    Sim (liftPerm H.injective σ)
      ((Set.range (Loc.pt P S.e bx cp))ᶜ ∪ Loc.pt P S.e bx cp '' J) S₁ S₂ := by
  subst hT
  have hfix : ∀ l' : List Pt, (∀ y ∈ l', y ∈ lrow ++ r) →
      l'.map (liftPerm H.injective σ) = l' := fun l' hl' =>
    map_liftPerm_eq_self H.injective σ l' fun j hj => by
      obtain ⟨hjT, j', rfl⟩ := H.eq_part_of_mem_beside hrow₀ hT₀ (hl' _ hj)
      exact (hpart j' hjT).2
  refine Frame.sim w₁.frame w₂.frame w₁.pairing W₂ σ J hJ hσ ?_ fun j hj => ?_
  · rw [w₁.row, w₂.row, List.map_append, List.map_append,
      hfix lrow fun y hy => List.mem_append_left _ hy,
      hfix r fun y hy => List.mem_append_right _ hy, List.map_map, List.map_map]
    congr 2
    exact List.map_congr_left fun j _ => (liftPerm_apply H.injective σ j).symm
  · rw [w₂.row] at hj
    rcases List.mem_append.1 hj with hj | hj
    · rcases List.mem_append.1 hj with hj | hj
      · obtain ⟨hjT, j', rfl⟩ := H.eq_part_of_mem_beside hrow₀ hT₀ (List.mem_append_left _ hj)
        exact (hpart j' hjT).1
      · obtain ⟨j', hj', hjj⟩ := List.mem_map.1 hj
        rw [← H.injective hjj]
        exact hTJ j' hj'
    · obtain ⟨hjT, j', rfl⟩ := H.eq_part_of_mem_beside hrow₀ hT₀ (List.mem_append_right _ hj)
      exact (hpart j' hjT).1

/-- The darts of the boxes other than those of the block are points of comparison, fixed by
the permutation, also when partners of points that hang show in the window. -/
theorem dart_mem_window (H : IsLocal S P bx cp) {lrow r : List Pt} {T₀ : List (Loc h b c)}
    (hrow₀ : S.row = lrow ++ T₀.map (Loc.pt P S.e bx cp) ++ r)
    (σ : Equiv.Perm (Loc h b c)) (J : Set (Loc h b c))
    (hpart : ∀ j, Loc.part j ∉ T₀ → Loc.part j ∈ J ∧ σ (Loc.part j) = Loc.part j) {c' : ℕ}
    (hc' : ∀ j, bx j ≠ c') (k : ZMod 4) :
    Pt.dart c' k ∈ (Set.range (Loc.pt P S.e bx cp))ᶜ ∪ Loc.pt P S.e bx cp '' J ∧
      liftPerm H.injective σ (Pt.dart c' k) = Pt.dart c' k := by
  by_cases hr : Pt.dart c' k ∈ Set.range (Loc.pt P S.e bx cp)
  · obtain ⟨x, hx⟩ := hr
    obtain ⟨j, rfl⟩ := H.eq_part_of_dart hc' hx
    have hjT : Loc.part j ∉ T₀ := fun hjT =>
      H.wf.marker _ (by rw [hrow₀]; exact List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem hjT))) c' k hx
    rw [← hx]
    exact ⟨Or.inr ⟨_, (hpart j hjT).1, rfl⟩, by rw [liftPerm_apply, (hpart j hjT).2]⟩
  · exact ⟨Or.inl hr, liftPerm_of_notMem _ _ hr⟩

end IsLocal

/-! ### The two smoothings of a box, in a finite picture -/

/-- **The smoothing of a box that joins its left end points and its right end points.**  Below
a box, cut the darts `0`, `1` and the darts `2`, `3` of the box out of the pairing.  The state
so obtained corresponds to the state above the box: the marks of the two lower darts hang in
the place of the two points that hung at the place of the box, and no string closes up.  The
points that carry another fresh name and the darts of the other boxes are points of comparison,
fixed by the permutation. -/
theorem sim_smoothing_zero {S : St} (hS : WF S) {ν i : ℕ} {lab : Label 2}
    (hν : Fresh S (ν, Slice.box i lab)) {lrow r : List Pt} {p q : Pt}
    (hrow : S.row = lrow ++ p :: q :: r) (hl : lrow.length = i) :
    ∃ (π : Equiv.Perm Pt) (L : Set Pt),
      Sim π L (cut (Pt.dart ν 2) (Pt.dart ν 3) (cut (Pt.dart ν 0) (Pt.dart ν 1)
        (boxStep ν i S))) S ∧
      (cut (Pt.dart ν 2) (Pt.dart ν 3) (cut (Pt.dart ν 0) (Pt.dart ν 1)
        (boxStep ν i S))).loops = S.loops ∧
      (∀ ng : ℕ × Slice Label, Fresh S ng → (∀ k, Pt.mark ν k ∉ named ng) →
        ∀ x ∈ named ng, x ∈ L ∧ π x = x) ∧
      ∀ c', ν ≠ c' → ∀ k, Pt.dart c' k ∈ L ∧ π (Pt.dart c' k) = Pt.dart c' k := by
  have hp : p ∈ S.row := by rw [hrow]; simp
  have hq : q ∈ S.row := by rw [hrow]; simp
  have hpq : p ≠ q := by
    have hnd := hS.nodup
    rw [hrow] at hnd
    intro hpq
    have := (List.nodup_append.1 hnd).2.1
    rw [hpq] at this
    exact (List.nodup_cons.1 this).1 (by simp)
  by_cases hpart : S.e p = q
  · -- the two points are partners
    have H : IsLocal S (fun _ : Fin 1 => p) (fun _ : Fin 1 => ν) (Fin.elim0 : Fin 0 → ℕ) :=
      { wf := hS
        mem := fun _ => hp
        inj := fun _ _ _ => Subsingleton.elim _ _
        apart := fun _ _ => hS.pairing.2 p
        bx_inj := fun _ _ _ => Subsingleton.elim _ _
        cp_inj := fun j => j.elim0
        box := fun _ k => hν _ ⟨k, rfl⟩
        cap := fun j => j.elim0 }
    have hrow₀ : S.row = lrow ++ [Loc.hang (0 : Fin 1), Loc.part 0].map
        (Loc.pt (fun _ : Fin 1 => p) S.e (fun _ : Fin 1 => ν) (Fin.elim0 : Fin 0 → ℕ)) ++ r := by
      rw [hrow]; simp [Loc.pt, hpart]
    have w0 : Window
        (Loc.pt (fun _ : Fin 1 => p) S.e (fun _ : Fin 1 => ν) (Fin.elim0 : Fin 0 → ℕ))
        S.e lrow r S.loops Loc.base [Loc.hang 0, Loc.part 0] 0 S :=
      ⟨H.frame, hS.pairing, hrow₀, rfl⟩
    have w1 := w0.boxStep hl [] [] rfl rfl (c := ν) (Loc.mark 0 0) (Loc.mark 0 1)
      (Loc.mark 0 2) (Loc.mark 0 3) rfl rfl rfl rfl
    have w2 := w1.cut (Loc.dart 0 0) (Loc.dart 0 1)
    have w3 := w2.cut (Loc.dart 0 2) (Loc.dart 0 3)
    have hpt : ∀ j : Fin 1, (Loc.part j : Loc 1 1 0) ∉ [Loc.hang (0 : Fin 1), Loc.part 0] →
        (Loc.part j : Loc 1 1 0) ∈ {j : Loc 1 1 0 | j.isHP = true} ∧
        (Equiv.swap (Loc.hang 0 : Loc 1 1 0) (Loc.mark 0 1) *
          Equiv.swap (Loc.part 0 : Loc 1 1 0) (Loc.mark 0 2)) (Loc.part j) = Loc.part j := by
      decide
    have hsim := H.sim_window hrow₀ (by decide) w3 w0 hS
      (Equiv.swap (Loc.hang 0) (Loc.mark 0 1) * Equiv.swap (Loc.part 0) (Loc.mark 0 2))
      {j | j.isHP = true} (by decide) (by decide) (by decide) (by decide) hpt
    refine ⟨_, _, hsim, w3.loops_eq w0 (by decide), fun ng hf hb x hx => ?_,
      fun c' hc' k => ?_⟩
    · exact H.named_mem _ _ hf (fun _ k => hb k) (fun j => j.elim0) hx
    · exact H.dart_mem_window hrow₀ _ _ hpt (fun _ => hc') k
  · -- the two points are not partners
    have H : IsLocal S ![p, q] (fun _ : Fin 1 => ν) (Fin.elim0 : Fin 0 → ℕ) :=
      { wf := hS
        mem := fun j => by fin_cases j <;> simp [hp, hq]
        inj := fun j j' hjj => by
          fin_cases j <;> fin_cases j' <;> simp_all
        apart := fun j j' => by
          have hqp : S.e q ≠ p := fun hh => hpart (by rw [← hh, hS.pairing.1])
          fin_cases j <;> fin_cases j' <;> simp [hS.pairing.2, hpart, hqp]
        bx_inj := fun _ _ _ => Subsingleton.elim _ _
        cp_inj := fun j => j.elim0
        box := fun _ k => hν _ ⟨k, rfl⟩
        cap := fun j => j.elim0 }
    have hrow₀ : S.row = lrow ++ [Loc.hang (0 : Fin 2), Loc.hang 1].map
        (Loc.pt ![p, q] S.e (fun _ : Fin 1 => ν) (Fin.elim0 : Fin 0 → ℕ)) ++ r := by
      rw [hrow]; simp [Loc.pt]
    have w0 : Window (Loc.pt ![p, q] S.e (fun _ : Fin 1 => ν) (Fin.elim0 : Fin 0 → ℕ)) S.e lrow r
        S.loops Loc.base [Loc.hang 0, Loc.hang 1] 0 S :=
      ⟨H.frame, hS.pairing, hrow₀, rfl⟩
    have w1 := w0.boxStep hl [] [] rfl rfl (c := ν) (Loc.mark 0 0) (Loc.mark 0 1)
      (Loc.mark 0 2) (Loc.mark 0 3) rfl rfl rfl rfl
    have w2 := w1.cut (Loc.dart 0 0) (Loc.dart 0 1)
    have w3 := w2.cut (Loc.dart 0 2) (Loc.dart 0 3)
    have hpt : ∀ j : Fin 2, (Loc.part j : Loc 2 1 0) ∉ [Loc.hang (0 : Fin 2), Loc.hang 1] →
        (Loc.part j : Loc 2 1 0) ∈ {j : Loc 2 1 0 | j.isHP = true} ∧
        (Equiv.swap (Loc.hang 0 : Loc 2 1 0) (Loc.mark 0 1) *
          Equiv.swap (Loc.hang 1 : Loc 2 1 0) (Loc.mark 0 2)) (Loc.part j) = Loc.part j := by
      decide
    have hsim := H.sim_window hrow₀ (by decide) w3 w0 hS
      (Equiv.swap (Loc.hang 0) (Loc.mark 0 1) * Equiv.swap (Loc.hang 1) (Loc.mark 0 2))
      {j | j.isHP = true} (by decide) (by decide) (by decide) (by decide) hpt
    refine ⟨_, _, hsim, w3.loops_eq w0 (by decide), fun ng hf hb x hx => ?_,
      fun c' hc' k => ?_⟩
    · exact H.named_mem _ _ hf (fun _ k => hb k) (fun j => j.elim0) hx
    · exact H.dart_mem_window hrow₀ _ _ hpt (fun _ => hc') k

/-- **The smoothing of a box that joins its upper end points and its lower end points.**
Below a box, cut the darts `0`, `3` and the darts `2`, `1` of the box out of the pairing.  The
state so obtained corresponds to the state below a cup and a cap at the place of the box: the
marks of the two lower darts hang in the place of the two legs of the cap, and a string closes
up on both sides exactly when the two points that hung at the place of the box were partners.
The points that carry another fresh name and the darts of the other boxes are points of
comparison, fixed by the permutation. -/
theorem sim_smoothing_infty {S : St} (hS : WF S) {ν μ i : ℕ} {lab : Label 2}
    (hν : Fresh S (ν, Slice.box i lab)) (hμ : Fresh S (μ, Slice.cap i))
    {lrow r : List Pt} {p q : Pt} (hrow : S.row = lrow ++ p :: q :: r) (hl : lrow.length = i) :
    ∃ (π : Equiv.Perm Pt) (L : Set Pt),
      Sim π L (cut (Pt.dart ν 2) (Pt.dart ν 1) (cut (Pt.dart ν 0) (Pt.dart ν 3)
        (boxStep ν i S))) (capStep μ i (cupStep i S)) ∧
      (cut (Pt.dart ν 2) (Pt.dart ν 1) (cut (Pt.dart ν 0) (Pt.dart ν 3)
        (boxStep ν i S))).loops = (capStep μ i (cupStep i S)).loops ∧
      (∀ ng : ℕ × Slice Label, Fresh S ng → (∀ k, Pt.mark ν k ∉ named ng) →
        (∀ s, Pt.leg μ s ∉ named ng) → ∀ x ∈ named ng, x ∈ L ∧ π x = x) ∧
      ∀ c', ν ≠ c' → ∀ k, Pt.dart c' k ∈ L ∧ π (Pt.dart c' k) = Pt.dart c' k := by
  have hp : p ∈ S.row := by rw [hrow]; simp
  have hq : q ∈ S.row := by rw [hrow]; simp
  have hpq : p ≠ q := by
    have hnd := hS.nodup
    rw [hrow] at hnd
    intro hpq
    have := (List.nodup_append.1 hnd).2.1
    rw [hpq] at this
    exact (List.nodup_cons.1 this).1 (by simp)
  have W₁ : WF (Model.step S (0, Slice.cup i)) := hS.step fun x hx => absurd hx id
  have W₂ : WF (capStep μ i (cupStep i S)) :=
    W₁.step (ng := (μ, Slice.cap i)) fun x hx hmem => by
      rcases mem_row_step hmem with h' | h'
      · exact (hμ x hx).2 h'
      · exact h'
  by_cases hpart : S.e p = q
  · -- the two points are partners
    have H : IsLocal S (fun _ : Fin 1 => p) (fun _ : Fin 1 => ν) (fun _ : Fin 1 => μ) :=
      { wf := hS
        mem := fun _ => hp
        inj := fun _ _ _ => Subsingleton.elim _ _
        apart := fun _ _ => hS.pairing.2 p
        bx_inj := fun _ _ _ => Subsingleton.elim _ _
        cp_inj := fun _ _ _ => Subsingleton.elim _ _
        box := fun _ k => hν _ ⟨k, rfl⟩
        cap := fun _ s => hμ _ ⟨s, rfl⟩ }
    have hrow₀ : S.row = lrow ++ [Loc.hang (0 : Fin 1), Loc.part 0].map
        (Loc.pt (fun _ : Fin 1 => p) S.e (fun _ : Fin 1 => ν) (fun _ : Fin 1 => μ)) ++ r := by
      rw [hrow]; simp [Loc.pt, hpart]
    have w0 : Window (Loc.pt (fun _ : Fin 1 => p) S.e (fun _ : Fin 1 => ν) (fun _ : Fin 1 => μ))
        S.e lrow r S.loops Loc.base [Loc.hang 0, Loc.part 0] 0 S :=
      ⟨H.frame, hS.pairing, hrow₀, rfl⟩
    have w1 := w0.boxStep hl [] [] rfl rfl (c := ν) (Loc.mark 0 0) (Loc.mark 0 1)
      (Loc.mark 0 2) (Loc.mark 0 3) rfl rfl rfl rfl
    have w2 := w1.cut (Loc.dart 0 0) (Loc.dart 0 3)
    have w3 := w2.cut (Loc.dart 0 2) (Loc.dart 0 1)
    have v1 := w0.cupStep hl [] [] rfl rfl
    have v2 := v1.capStep hl [] [] rfl rfl (m := μ) (Loc.leg 0 false) (Loc.leg 0 true) rfl rfl
    have hpt : ∀ j : Fin 1, (Loc.part j : Loc 1 1 1) ∉ [Loc.hang (0 : Fin 1), Loc.part 0] →
        (Loc.part j : Loc 1 1 1) ∈
          {j : Loc 1 1 1 | j = Loc.leg 0 false ∨ j = Loc.leg 0 true} ∧
        (Equiv.swap (Loc.leg 0 false : Loc 1 1 1) (Loc.mark 0 1) *
          Equiv.swap (Loc.leg 0 true : Loc 1 1 1) (Loc.mark 0 2)) (Loc.part j) = Loc.part j := by
      decide
    have hsim := H.sim_window hrow₀ (by decide) w3 v2 W₂
      (Equiv.swap (Loc.leg 0 false) (Loc.mark 0 1) * Equiv.swap (Loc.leg 0 true) (Loc.mark 0 2))
      {j | j = Loc.leg 0 false ∨ j = Loc.leg 0 true} (by decide) (by decide) (by decide)
      (by decide) hpt
    refine ⟨_, _, hsim, w3.loops_eq v2 (by decide), fun ng hf hb hc x hx => ?_,
      fun c' hc' k => ?_⟩
    · exact H.named_mem _ _ hf (fun _ k => hb k) (fun _ s => hc s) hx
    · exact H.dart_mem_window hrow₀ _ _ hpt (fun _ => hc') k
  · -- the two points are not partners
    have H : IsLocal S ![p, q] (fun _ : Fin 1 => ν) (fun _ : Fin 1 => μ) :=
      { wf := hS
        mem := fun j => by fin_cases j <;> simp [hp, hq]
        inj := fun j j' hjj => by
          fin_cases j <;> fin_cases j' <;> simp_all
        apart := fun j j' => by
          have hqp : S.e q ≠ p := fun hh => hpart (by rw [← hh, hS.pairing.1])
          fin_cases j <;> fin_cases j' <;> simp [hS.pairing.2, hpart, hqp]
        bx_inj := fun _ _ _ => Subsingleton.elim _ _
        cp_inj := fun _ _ _ => Subsingleton.elim _ _
        box := fun _ k => hν _ ⟨k, rfl⟩
        cap := fun _ s => hμ _ ⟨s, rfl⟩ }
    have hrow₀ : S.row = lrow ++ [Loc.hang (0 : Fin 2), Loc.hang 1].map
        (Loc.pt ![p, q] S.e (fun _ : Fin 1 => ν) (fun _ : Fin 1 => μ)) ++ r := by
      rw [hrow]; simp [Loc.pt]
    have w0 : Window (Loc.pt ![p, q] S.e (fun _ : Fin 1 => ν) (fun _ : Fin 1 => μ)) S.e lrow r
        S.loops Loc.base [Loc.hang 0, Loc.hang 1] 0 S :=
      ⟨H.frame, hS.pairing, hrow₀, rfl⟩
    have w1 := w0.boxStep hl [] [] rfl rfl (c := ν) (Loc.mark 0 0) (Loc.mark 0 1)
      (Loc.mark 0 2) (Loc.mark 0 3) rfl rfl rfl rfl
    have w2 := w1.cut (Loc.dart 0 0) (Loc.dart 0 3)
    have w3 := w2.cut (Loc.dart 0 2) (Loc.dart 0 1)
    have v1 := w0.cupStep hl [] [] rfl rfl
    have v2 := v1.capStep hl [] [] rfl rfl (m := μ) (Loc.leg 0 false) (Loc.leg 0 true) rfl rfl
    have hpt : ∀ j : Fin 2, (Loc.part j : Loc 2 1 1) ∉ [Loc.hang (0 : Fin 2), Loc.hang 1] →
        (Loc.part j : Loc 2 1 1) ∈ {j : Loc 2 1 1 | j = Loc.part 0 ∨ j = Loc.part 1 ∨
          j = Loc.leg 0 false ∨ j = Loc.leg 0 true} ∧
        (Equiv.swap (Loc.leg 0 false : Loc 2 1 1) (Loc.mark 0 1) *
          Equiv.swap (Loc.leg 0 true : Loc 2 1 1) (Loc.mark 0 2)) (Loc.part j) = Loc.part j := by
      decide
    have hsim := H.sim_window hrow₀ (by decide) w3 v2 W₂
      (Equiv.swap (Loc.leg 0 false) (Loc.mark 0 1) * Equiv.swap (Loc.leg 0 true) (Loc.mark 0 2))
      {j | j = Loc.part 0 ∨ j = Loc.part 1 ∨ j = Loc.leg 0 false ∨ j = Loc.leg 0 true}
      (by decide) (by decide) (by decide) (by decide) hpt
    refine ⟨_, _, hsim, w3.loops_eq v2 (by decide), fun ng hf hb hc x hx => ?_,
      fun c' hc' k => ?_⟩
    · exact H.named_mem _ _ hf (fun _ k => hb k) (fun _ s => hc s) hx
    · exact H.dart_mem_window hrow₀ _ _ hpt (fun _ => hc') k


/-! ### Codes of states that correspond -/

/-- Two codes that have the arcs of two states with the same boxes differ by a relabelling when
the states correspond on the darts of the boxes, up to a permutation that fixes these darts. -/
theorem Presents.iso_of_sim_darts {bn : List ℕ} {fl : List Bool} {F F' : St} {D D' : PD}
    (hD : Presents bn fl F D) (hD' : Presents bn fl F' D') (hnd : bn.Nodup)
    {π : Equiv.Perm Pt} {L : Set Pt} (hsim : Sim π L F F')
    (hdart : ∀ c ∈ bn, ∀ k, Pt.dart c k ∈ L ∧ π (Pt.dart c k) = Pt.dart c k)
    (hl : F.loops = F'.loops) : D.Iso D' := by
  refine hD.iso hD' hnd (Equiv.refl _) (fun _ => rfl) (fun _ => rfl) (fun _ => 0)
    (fun _ => Or.inl rfl) (fun c k => ?_) hl
  rw [turn_zero, turn_zero]
  have hfix : ∀ t : ℕ, t < bn.length → ∀ j, Pt.dart (bn.getD t 0) j ∈ L ∧
      π (Pt.dart (bn.getD t 0) j) = Pt.dart (bn.getD t 0) j := fun t ht j => by
    rw [List.getD_eq_getElem _ _ ht]
    exact hdart _ (List.getElem_mem _) j
  have hlt : ∀ x : D'.Crossing, (x : ℕ) < bn.length := fun x => hD'.num ▸ x.2
  have h1 := hsim.agree _ (hfix c c.2 k).1
  have h2 := hD'.edge (finCongr hD'.num.symm c, k)
  simp only [finCongr_apply, Fin.val_cast] at h2
  rw [(hfix c c.2 k).2, h2, (hfix _ (hlt _) _).2] at h1
  rw [h2, h1]

/-- The entries of a list with one entry put in the middle. -/
theorem getD_append_singleton_append {α : Type*} (l₁ l₂ : List α) (x d : α) (t : ℕ) :
    (l₁ ++ [x] ++ l₂).getD t d =
      if t < l₁.length then l₁.getD t d else if t = l₁.length then x
        else l₂.getD (t - l₁.length - 1) d := by
  rw [List.append_assoc]
  by_cases h1 : t < l₁.length
  · rw [if_pos h1, List.getD_append _ _ _ _ h1]
  · rw [if_neg h1, List.getD_append_right _ _ _ _ (by omega)]
    by_cases h2 : t = l₁.length
    · rw [if_pos h2, h2, Nat.sub_self]
      rfl
    · rw [if_neg h2]
      obtain ⟨m, hm⟩ : ∃ m, t - l₁.length = m + 1 := ⟨t - l₁.length - 1, by omega⟩
      rw [hm]
      rfl

/-- Erasing the entry that was put in the middle of a list gives the list back. -/
theorem eraseIdx_append_singleton_append {α : Type*} (l₁ l₂ : List α) (x : α) :
    (l₁ ++ [x] ++ l₂).eraseIdx l₁.length = l₁ ++ l₂ := by
  rw [List.append_assoc, List.eraseIdx_append_of_length_le (le_refl _), Nat.sub_self]
  rfl

/-! ### Kauffman's relation -/

/-- **Relation (v): the four codes of Kauffman's relation.**  Let `D`, `DQ`, `D0` and `Dinf` be
codes that have the arcs of the states read off four lists of named slices which differ in one
place: a box labelled `R`, the same box labelled `Q`, nothing, and a cup above a cap.  Then the
box is a crossing `c` of `D` such that `DQ` is `D` with the crossing `c` changed, `D0` is the
smoothing `D.resolve c false` and `Dinf` is the smoothing `D.resolve c true`, each up to a
relabelling. -/
theorem Presents.skein {nu nv : List (ℕ × Slice Label)} {D DQ D0 Dinf : PD} {ν μ i : ℕ}
    (hadm : Admissible (nu ++ [(ν, Slice.box i Label.R)] ++ nv))
    (hadm' : Admissible (nu ++ [(0, Slice.cup i), (μ, Slice.cap i)] ++ nv))
    (hrow : i + 2 ≤ (runWord nu init).row.length)
    (hD : Presents (boxNames (nu ++ [(ν, Slice.box i Label.R)] ++ nv))
      (boxFlags ((nu ++ [(ν, Slice.box i Label.R)] ++ nv).map Prod.snd))
      (runWord (nu ++ [(ν, Slice.box i Label.R)] ++ nv) init) D)
    (hDQ : Presents (boxNames (nu ++ [(ν, Slice.box i Label.Q)] ++ nv))
      (boxFlags ((nu ++ [(ν, Slice.box i Label.Q)] ++ nv).map Prod.snd))
      (runWord (nu ++ [(ν, Slice.box i Label.Q)] ++ nv) init) DQ)
    (hD0 : Presents (boxNames (nu ++ nv)) (boxFlags ((nu ++ nv).map Prod.snd))
      (runWord (nu ++ nv) init) D0)
    (hDinf : Presents (boxNames (nu ++ [(0, Slice.cup i), (μ, Slice.cap i)] ++ nv))
      (boxFlags ((nu ++ [(0, Slice.cup i), (μ, Slice.cap i)] ++ nv).map Prod.snd))
      (runWord (nu ++ [(0, Slice.cup i), (μ, Slice.cap i)] ++ nv) init) Dinf) :
    ∃ c : D.Crossing, (LinkPoly.KauffmanDescent.switch D c).Iso DQ ∧
      (D.resolve c false).Iso D0 ∧ (D.resolve c true).Iso Dinf := by
  -- names and flags
  have hbn : boxNames (nu ++ [(ν, Slice.box i Label.R)] ++ nv) =
      boxNames nu ++ [ν] ++ boxNames nv := by
    rw [boxNames_append, boxNames_append]; rfl
  have hbnQ : boxNames (nu ++ [(ν, Slice.box i Label.Q)] ++ nv) =
      boxNames nu ++ [ν] ++ boxNames nv := by
    rw [boxNames_append, boxNames_append]; rfl
  have hbn0 : boxNames (nu ++ nv) = boxNames nu ++ boxNames nv := boxNames_append _ _
  have hbni : boxNames (nu ++ [(0, Slice.cup i), (μ, Slice.cap i)] ++ nv) =
      boxNames nu ++ boxNames nv := by
    rw [boxNames_append, boxNames_append]
    exact congrArg (· ++ boxNames nv) (List.append_nil _)
  have hfl : boxFlags ((nu ++ [(ν, Slice.box i Label.R)] ++ nv).map Prod.snd) =
      boxFlags (nu.map Prod.snd) ++ [true] ++ boxFlags (nv.map Prod.snd) := by
    rw [List.map_append, List.map_append, boxFlags_append, boxFlags_append]; rfl
  have hflQ : boxFlags ((nu ++ [(ν, Slice.box i Label.Q)] ++ nv).map Prod.snd) =
      boxFlags (nu.map Prod.snd) ++ [false] ++ boxFlags (nv.map Prod.snd) := by
    rw [List.map_append, List.map_append, boxFlags_append, boxFlags_append]; rfl
  have hfl0 : boxFlags ((nu ++ nv).map Prod.snd) =
      boxFlags (nu.map Prod.snd) ++ boxFlags (nv.map Prod.snd) := by
    rw [List.map_append, boxFlags_append]
  have hfli : boxFlags ((nu ++ [(0, Slice.cup i), (μ, Slice.cap i)] ++ nv).map Prod.snd) =
      boxFlags (nu.map Prod.snd) ++ boxFlags (nv.map Prod.snd) := by
    rw [List.map_append, List.map_append, boxFlags_append, boxFlags_append]
    exact congrArg (· ++ boxFlags (nv.map Prod.snd)) (List.append_nil _)
  have hlen : (boxFlags (nu.map Prod.snd)).length = (boxNames nu).length := length_boxFlags nu
  have hnd : (boxNames nu ++ [ν] ++ boxNames nv).Nodup := hbn ▸ nodup_boxNames hadm
  have hnd0 : (boxNames nu ++ boxNames nv).Nodup := hbni ▸ nodup_boxNames hadm'
  -- the states
  have hF : runWord (nu ++ [(ν, Slice.box i Label.R)] ++ nv) init =
      runWord nv (boxStep ν i (runWord nu init)) := by
    rw [runWord_append, runWord_append]; rfl
  have hFQ : runWord (nu ++ [(ν, Slice.box i Label.Q)] ++ nv) init =
      runWord nv (boxStep ν i (runWord nu init)) := by
    rw [runWord_append, runWord_append]; rfl
  have hF0 : runWord (nu ++ nv) init = runWord nv (runWord nu init) := runWord_append _ _ _
  have hFi : runWord (nu ++ [(0, Slice.cup i), (μ, Slice.cap i)] ++ nv) init =
      runWord nv (capStep μ i (cupStep i (runWord nu init))) := by
    rw [runWord_append, runWord_append]; rfl
  rw [hbn, hfl, hF] at hD
  rw [hbnQ, hflQ, hFQ] at hDQ
  rw [hbn0, hfl0, hF0] at hD0
  rw [hbni, hfli, hFi] at hDinf
  have hnum : D.numCrossings = (boxNames nu).length + 1 + (boxNames nv).length := by
    rw [hD.num]; simp only [List.length_append, List.length_singleton]
  set S₀ := runWord nu init with hS₀
  have W₀ : WF S₀ := wf_runWord_init hadm.left.left
  have W₁ : WF (boxStep ν i S₀) := by
    have := wf_runWord_init hadm.left
    rwa [runWord_append] at this
  have hfν : Fresh S₀ (ν, Slice.box i Label.R) := fresh_runWord_init hadm.left (by simp)
  have hfμ : Fresh S₀ (μ, Slice.cap i) := fresh_runWord_init hadm'.left (by simp)
  have hadm₀ : Admissible (nu ++ nv) :=
    List.Pairwise.sublist (List.Sublist.append (List.sublist_append_left nu _)
      (List.Sublist.refl nv)) hadm
  have hfr₀ : ∀ ng ∈ nv, Fresh S₀ ng := fun ng hng => fresh_runWord_init hadm₀ hng
  have hfr₁ : ∀ ng ∈ nv, Fresh (boxStep ν i S₀) ng := fun ng hng => by
    have := fresh_runWord_init hadm hng
    rwa [runWord_append] at this
  have hfr₂ : ∀ ng ∈ nv, Fresh (capStep μ i (cupStep i S₀)) ng := fun ng hng => by
    have := fresh_runWord_init hadm' hng
    rwa [runWord_append] at this
  have hmk : ∀ ng ∈ nv, ∀ k, Pt.mark ν k ∉ named ng := fun ng hng k hk =>
    Set.disjoint_left.1 (hadm.disjoint (ng := (ν, Slice.box i Label.R))
      (List.mem_append_right _ (by simp)) hng) ⟨k, rfl⟩ hk
  have hlg : ∀ ng ∈ nv, ∀ s, Pt.leg μ s ∉ named ng := fun ng hng s hs =>
    Set.disjoint_left.1 (hadm'.disjoint (ng := (μ, Slice.cap i))
      (List.mem_append_right _ (by simp)) hng) ⟨s, rfl⟩ hs
  have hne : ∀ c' ∈ boxNames nu ++ boxNames nv, ν ≠ c' := fun c' hc' =>
    ne_of_mem_boxNames hadm (show ν ∈ boxNames [(ν, Slice.box i Label.R)] from
      List.mem_singleton_self ν) (hbn0 ▸ hc')
  obtain ⟨lrow, r, p, q, hrow₀, hl⟩ := exists_row_eq hrow
  -- the crossing of the box
  let c : D.Crossing := ⟨(boxNames nu).length, by omega⟩
  have hname : (boxNames nu ++ [ν] ++ boxNames nv).getD (c : ℕ) 0 = ν := by
    rw [getD_append_singleton_append]; simp [c]
  have hflag : (boxFlags (nu.map Prod.snd) ++ [true] ++ boxFlags (nv.map Prod.snd)).getD
      (c : ℕ) false = true := by
    rw [getD_append_singleton_append]; simp [c, hlen]
  have hern : (boxNames nu ++ [ν] ++ boxNames nv).eraseIdx (c : ℕ) =
      boxNames nu ++ boxNames nv := eraseIdx_append_singleton_append _ _ _
  have herf : (boxFlags (nu.map Prod.snd) ++ [true] ++ boxFlags (nv.map Prod.snd)).eraseIdx
      (c : ℕ) = boxFlags (nu.map Prod.snd) ++ boxFlags (nv.map Prod.snd) := by
    show List.eraseIdx _ (boxNames nu).length = _
    rw [← hlen]
    exact eraseIdx_append_singleton_append _ _ _
  -- the cuts of a smoothing commute with reading the slices below the box
  have hcut : ∀ k k' : ZMod 4, (2 : ZMod 4) ≠ k → (0 : ZMod 4) ≠ k' →
      cut (Pt.dart ν 2) (Pt.dart ν k) (cut (Pt.dart ν 0) (Pt.dart ν k')
        (runWord nv (boxStep ν i S₀))) =
      runWord nv (cut (Pt.dart ν 2) (Pt.dart ν k) (cut (Pt.dart ν 0) (Pt.dart ν k')
        (boxStep ν i S₀))) := by
    intro k k' hk hk'
    rw [runWord_cut (W₁.cut _ _) hadm.right
        (fun ng hng => Fresh.cut W₁ (hfr₁ ng hng) (hmk ng hng) (hmk ng hng))
        (by simpa using hk) hmk hmk,
      runWord_cut W₁ hadm.right hfr₁ (by simpa using hk') hmk hmk]
  refine ⟨c, ?_, ?_, ?_⟩
  · -- the crossing changed
    refine (hD.switch c fun t => ?_).iso_of_eq hDQ hnd
    rw [getD_append_singleton_append, getD_append_singleton_append]
    by_cases h1 : t < (boxFlags (nu.map Prod.snd)).length
    · have h2 : t ≠ (c : ℕ) := by simp only [c]; omega
      rw [if_pos h1, if_pos h1, if_neg h2]
    · by_cases h2 : t = (boxFlags (nu.map Prod.snd)).length
      · have h3 : t = (c : ℕ) := by simp only [c]; omega
        rw [if_neg h1, if_pos h2, if_neg h1, if_pos h2, if_pos h3]
        rfl
      · have h3 : t ≠ (c : ℕ) := by simp only [c]; omega
        rw [if_neg h1, if_neg h2, if_neg h1, if_neg h2, if_neg h3]
  · -- the smoothing that joins the left end points and the right end points
    have hres := hD.resolve hnd c false
    rw [hname, hflag, hern, herf] at hres
    simp only [Bool.true_eq_false, if_false] at hres
    rw [hcut 3 1 (by decide) (by decide)] at hres
    obtain ⟨π, L, hsim, hloops, hnamed, hdart⟩ :=
      sim_smoothing_zero W₀ hfν hrow₀ hl
    obtain ⟨L', -, hdart', hsim', hlp⟩ := hsim.runWord hadm.right fun ng hng x hx =>
      ⟨(hnamed ng (hfr₀ ng hng) (hmk ng hng) x hx).1,
        (hnamed ng (hfr₀ ng hng) (hmk ng hng) x hx).2, (hfr₀ ng hng x hx).2⟩
    exact hres.iso_of_sim_darts hD0 hnd0 hsim'
      (fun c' hc' k => ⟨hdart' c' k (hdart c' (hne c' hc') k).1, (hdart c' (hne c' hc') k).2⟩)
      (by omega)
  · -- the smoothing that joins the upper end points and the lower end points
    have hres := hD.resolve hnd c true
    rw [hname, hflag, hern, herf] at hres
    simp only [if_true] at hres
    rw [hcut 1 3 (by decide) (by decide)] at hres
    obtain ⟨π, L, hsim, hloops, hnamed, hdart⟩ :=
      sim_smoothing_infty W₀ hfν hfμ hrow₀ hl
    obtain ⟨L', -, hdart', hsim', hlp⟩ := hsim.runWord hadm.right fun ng hng x hx =>
      ⟨(hnamed ng (hfr₀ ng hng) (hmk ng hng) (hlg ng hng) x hx).1,
        (hnamed ng (hfr₀ ng hng) (hmk ng hng) (hlg ng hng) x hx).2, (hfr₂ ng hng x hx).2⟩
    exact hres.iso_of_sim_darts hDinf hnd0 hsim'
      (fun c' hc' k => ⟨hdart' c' k (hdart c' (hne c' hc') k).1, (hdart c' (hne c' hc') k).2⟩)
      (by omega)

end Model

end BMW

end PlanarAlgebraB
