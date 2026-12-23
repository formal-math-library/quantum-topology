/-
Circles of annular tangles that bound discs, brought to their standard form.
-/
import Canon.Lemmas.FurtherNotions.AnnularLink.Stack

/-!
# Circles in standard form

An annular Temperley–Lieb tangle in generic position may contain closed strings that bound discs.
An isotopy brings one of them to its standard form, a cap directly followed by the cup on the same
two strings, so that it can be removed.  Hence isotopies and such removals carry every tangle to one
without these circles, with the same annular diagram.

## Main results

* `Checks.RoundCircles.exists_isCircleRemoval`: one circle is brought to its standard form.
* `Checks.RoundCircles.exists_circles_eq_zero`: all circles are removed.
-/

namespace Checks.RoundCircles

open AnnularTL PlanarAlgebraB FurtherNotions.AnnularLink Drawing

variable {n N b k : ℕ}

/-- A list of slices up to isotopy that can be drawn with a cap directly followed by its cup. -/
def HasRound (x : Stack N b) : Prop :=
  ∃ (u v : List HSlice) (p : ℕ) (h : Rows N (u ++ ([Slice.cap p, Slice.cup p] ++ v)) b),
    x = Stack.mk _ h

namespace HasRound

/-- One more slice above. -/
theorem cons {g : HSlice} (h : g.pos + g.top ≤ N) {x : Stack (N - g.top + g.bot) b}
    (hx : HasRound x) : HasRound (Stack.cons g h x) := by
  obtain ⟨u, v, p, hw, rfl⟩ := hx
  exact ⟨g :: u, v, p, ⟨h, hw⟩, rfl⟩

/-- One more string on the left. -/
theorem shift {x : Stack N b} (hx : HasRound x) : HasRound x.shift := by
  obtain ⟨u, v, p, hw, rfl⟩ := hx
  have e : (u ++ ([Slice.cap p, Slice.cup p] ++ v)).map (Slice.shift 1) =
      u.map (Slice.shift 1) ++
        ([Slice.cap (1 + p), Slice.cup (1 + p)] ++ v.map (Slice.shift 1)) := by
    simp [Slice.shift, Slice.cap, Slice.cup]
  exact ⟨_, _, 1 + p, e ▸ Drawing.rows_shift hw 1 0, Stack.mk_eq _ e⟩

/-- The last lower point moved to the upper edge. -/
theorem up {x : Stack N (b + 1)} (hx : HasRound x) : HasRound x.up := by
  obtain ⟨u, v, p, hw, rfl⟩ := hx
  have e : u ++ ([Slice.cap p, Slice.cup p] ++ v) ++ [(b, Sum.inl false)] =
      u ++ ([Slice.cap p, Slice.cup p] ++ (v ++ [(b, Sum.inl false)])) := by simp
  exact ⟨u, _, p, e ▸ rows_append (M := b + 2) (rows_succ hw) ⟨le_rfl, rfl⟩, Stack.mk_eq _ e⟩

/-- The last upper point moved to the lower edge. -/
theorem down {x : Stack (N + 1) b} (hx : HasRound x) : HasRound x.down := by
  obtain ⟨u, v, p, hw, rfl⟩ := hx
  exact ⟨(N, Sum.inl true) :: u, v, p, ⟨le_rfl, rows_succ hw⟩, rfl⟩

/-- The outer circle turned. -/
theorem turn {x : Stack N 0} (hx : HasRound x) (c : ℤ) : HasRound ((stackAction.turn ^ c) x) := by
  have h₁ : ∀ {x : Stack N 0}, HasRound x →
      HasRound (stackAction.turn x) ∧ HasRound (stackAction.turn.symm x) := by
    intro x hx
    rcases N with _ | N
    · exact ⟨hx, hx⟩
    · have h : HasRound x.wrap := hx.shift.up
      exact ⟨h.cons (g := (N + 1, Sum.inl true)) le_rfl,
        h.cons (g := (0, Sum.inl true)) (Nat.zero_le _)⟩
  induction c using Int.induction_on with
  | zero => exact hx
  | succ c ih =>
    rw [add_comm, zpow_one_add]
    exact (h₁ ih).1
  | pred c ih =>
    rw [sub_eq_neg_add, zpow_add, zpow_neg_one]
    exact (h₁ ih).2

end HasRound

/-- Points of radial curves are joined without making a circle. -/
theorem circles_eq_zero_of_joined {x₀ : Stack n 0} {z : Drawn (fun N => Stack N 0) n N}
    (hz : (stackAction.drawn n).Joined (radial x₀) z) : z.2.2 = 0 := by
  induction hz with
  | start => rfl
  | turn c _ ih => rwa [circles_turn_zpow]
  | @join N i h x hx ih =>
    have h₁ : (newPair N i h).adjoint.circles x.2.1 = 0 :=
      (circles_eq_zero fun u v w _ hv => by
        have := isLeft_arc_of_joined hx v
        rw [hv] at this
        exact absurd this nofun).1
    show x.2.2 + _ = 0
    rw [ih, h₁]

/-- A new curve makes no circle. -/
theorem circles_add {i : ℕ} (h : i ≤ N) (z : Drawn (fun N => Stack N 0) n N) :
    ((stackAction.drawn n).add i h z).2.2 = z.2.2 :=
  congrArg (z.2.2 + ·) (newPair_comp_circles _ _).1

/-- A circle around the hole does not bound a disc. -/
theorem circles_loop (z : Drawn (fun N => Stack N 0) n 0) :
    ((stackAction.drawn n).loop z).2.2 = z.2.2 := by
  let F := (Diagram.rotation 2 1).comp (newPair 0 0 le_rfl)
  let E := (newPair 0 0 le_rfl).adjoint
  have h : ((stackAction.drawn n).loop z).2 =
      ((glue (E.comp F) z.2).1, (glue (E.comp F) z.2).2 + 0) := by
    show glue E (glue (Diagram.rotation 2 1) (glue (newPair 0 0 le_rfl) z.2)) = _
    rw [glue_glue (Diagram.rotation 2 1), (rotation_comp_circles _ _).1, add_zero, glue_glue E F,
      show E.circles F = 0 by decide]
  have h₁ : Gluing.contractibleCircles (E.comp F) z.2.1 = 0 :=
    Finset.card_eq_zero.2 (Finset.eq_empty_of_isEmpty _)
  rw [h]
  exact congrArg (z.2.2 + ·) h₁

/-- An element whose drawing has a circle that bounds a disc can be drawn with one in standard
form. -/
theorem hasRound_of_made {x₀ : Stack n 0} {z : Drawn (fun N => Stack N 0) n N}
    (hz : (stackAction.drawn n).Made (radial x₀) k z) (h : z.2.2 ≠ 0) : HasRound z.1 := by
  induction k using Nat.strong_induction_on generalizing N z with
  | _ k ih =>
    have turn : ∀ {N : ℕ} {z : Drawn (fun N => Stack N 0) n N} (c : ℤ), HasRound z.1 →
        HasRound (((stackAction.drawn n).turn ^ c) z).1 := by
      intro N z c hz
      rw [drawn_turn_zpow]
      exact hz.turn c
    have add : ∀ {N i j : ℕ} {z : Drawn (fun N => Stack N 0) n N} (hi : i ≤ N), j < k →
        (stackAction.drawn n).Made (radial x₀) j z → z.2.2 ≠ 0 →
          HasRound ((stackAction.drawn n).add i hi z).1 := fun hi hj hz h =>
      (ih _ hj hz h).cons (g := (_, Sum.inl false)) (Nat.add_le_add_right hi 2)
    cases hz with
    | start c => exact absurd (circles_turn_zpow c _) h
    | @add c k _ i hi x hx =>
      rw [circles_turn_zpow, circles_add] at h
      exact turn c (add hi (Nat.lt_succ_self k) hx h)
    | @join c k _ i hi x hx =>
      rw [circles_turn_zpow] at h
      refine turn c ?_
      by_cases h₀ : x.2.2 = 0
      · rcases hx.normal h₀ with ⟨j, hj, hx'⟩ | hx' | ⟨j, -, hx'⟩
        · rcases hx'.join hi with ⟨y, rfl⟩ | hx'' | hx'' | hx''
          · obtain ⟨⟨w, hw⟩, hy⟩ := Quot.exists_rep y.1
            refine ⟨[], w, i, ⟨hi, Nat.add_le_add_right hi 2, hw⟩, ?_⟩
            show Stack.join i hi (Stack.add i hi y.1) = _
            rw [← hy]
            rfl
          · exact ih j (by omega) hx'' h
          · generalize (stackAction.drawn n).join i hi x = w at hx'' h ⊢
            cases hx'' with
            | @add m l hl y hy =>
              rw [circles_add] at h
              exact add (z := y) hl (show j + 1 < _ by omega) hy h
            | @wrap _ y hy =>
              have h₁ := circles_turn_zpow (M := stackAction) 1
                ((stackAction.drawn n).add _ le_rfl y)
              rw [zpow_one, circles_add] at h₁
              exact turn 1 (add (z := y) le_rfl (show j + 1 < _ by omega) hy (h₁ ▸ h))
          · generalize (stackAction.drawn n).join i hi x = w at hx'' h ⊢
            cases hx'' with
            | loop hy =>
              rw [circles_loop] at h
              exact (turn 1 (add (j := j) le_rfl (by omega) hy h)).cons
                (g := (0, Sum.inl true)) le_rfl
        · exact absurd (circles_eq_zero_of_joined (.join hi hx')) h
        · cases hx'
      · exact (ih k (Nat.lt_succ_self k) hx h₀).cons (g := (i, Sum.inl true)) hi

/-- A list of slices around its hole can be drawn with a circle in standard form if its drawing has
a circle that bounds a disc. -/
theorem hasRound_of_isMade {x₀ : Stack n 0} {x : Stack N b} {X : Drawing n}
    (hx : Stack.IsMade x₀ b x X) (h : X.2.2 ≠ 0) : HasRound x := by
  induction b generalizing N with
  | zero =>
    obtain ⟨k, D, rfl, hx⟩ := hx
    exact hasRound_of_made hx h
  | succ b ih => exact Stack.down_up x ▸ (ih hx).down

/-- A list of slices without one of its circles in standard form. -/
theorem rows_remove {u v : List HSlice} {p : ℕ}
    (h : Rows N (u ++ ([Slice.cap p, Slice.cup p] ++ v)) b) : Rows N (u ++ v) b := by
  induction u generalizing N with
  | nil => exact rows_cast h.2.2 (Nat.add_sub_cancel N 2)
  | cons g u ih => exact ⟨h.1, ih h.2⟩

variable {a b : ShadedObj}

/-- Isotopic lists of slices have the same drawing. -/
theorem around_eq_of_mk_eq {T : AnnularTLTangle a b} {w : List HSlice}
    (hw : Rows b.weight w b.weight) (h : Stack.mk _ (rows_word T) = Stack.mk w hw) :
    holes w = [a.weight] ∧ around ⟨a.size, Diagram.id a.size, 0⟩ b.weight w = drawing T := by
  suffices key : ∀ x y : { w : List HSlice // Rows b.weight w b.weight },
      Relation.EqvGen (fun w w' => Step (fun x => x.2.isSome) w.1 w'.1) x y →
        ((holes x.1 = [a.weight] ∧ around ⟨a.size, Diagram.id a.size, 0⟩ _ x.1 = drawing T) ↔
          holes y.1 = [a.weight] ∧ around ⟨a.size, Diagram.id a.size, 0⟩ _ y.1 = drawing T) from
    (key _ _ (Quot.eqvGen_exact h)).1 ⟨holes_word T, rfl⟩
  intro x y h
  induction h with
  | rel x y h =>
    refine ⟨fun ⟨h₁, h₂⟩ => ⟨List.perm_singleton.1 (h₁ ▸ (holes_perm h).symm), ?_⟩,
      fun ⟨h₁, h₂⟩ => ?_⟩
    · rw [← h₂, around_step (two_mul _) x.2 h₁ h]
    · have h₃ : holes x.1 = [a.weight] := List.perm_singleton.1 (h₁ ▸ holes_perm h)
      exact ⟨h₃, by rw [← h₂, around_step (two_mul _) x.2 h₃ h]⟩
  | refl x => exact Iff.rfl
  | symm x y _ ih => exact ih.symm
  | trans x y z _ _ ih ih' => exact ih.trans ih'

/-- **A circle that bounds a disc is brought to its standard form by an isotopy**, a cap directly
followed by its cup, and can then be removed. -/
theorem exists_isCircleRemoval (T : AnnularTLTangle a b) (h : circles T ≠ 0) :
    ∃ T' T'' : AnnularTLTangle a b, T.IsIsotopic T' ∧ T'.IsCircleRemoval T'' := by
  obtain ⟨x₀, hX⟩ := Stack.exists_isMade (Stack.mk _ (rows_hole a.weight 0 0)) (two_mul a.weight)
  obtain ⟨u, v, p, hw, e⟩ := hasRound_of_isMade (hX.around (holes_word T) (rows_word T)) h
  obtain ⟨h₁, h₂⟩ := around_eq_of_mk_eq hw e
  obtain ⟨T', hT'⟩ := exists_word_eq hw h₁ (isShaded_diagram T) (h₂.trans (drawing_eq T))
  have h₃ := around_circle (X := ⟨a.size, Diagram.id a.size, 0⟩) p u v (two_mul _) hw h₁
  rw [h₂, drawing_eq] at h₃
  obtain ⟨T'', hT''⟩ : ∃ T'' : AnnularTLTangle a b, T''.word = u ++ v := by
    refine exists_word_eq (rows_remove hw) ?_ (isShaded_diagram T) (k := circles T - 1) ?_
    · simpa [holes, Slice.hole, Slice.cap, Slice.cup] using h₁
    · generalize around _ _ (u ++ v) = Y, diagram T = D, circles T = k at h₃ ⊢
      obtain ⟨m, D', k'⟩ := Y
      cases h₃
      rfl
  exact ⟨T', T'', isIsotopic_of_mk_eq (e.trans (Stack.mk_eq hw hT'.symm)), u, v, p,
    by rw [hT', List.append_assoc], hT''⟩

/-- **All circles that bound discs are removed** by isotopies and removals of circles in standard
form, which keep the annular diagram. -/
theorem exists_circles_eq_zero (T : AnnularTLTangle a b) :
    ∃ T₀ : AnnularTLTangle a b, circles T₀ = 0 ∧ diagram T₀ = diagram T ∧
      Relation.ReflTransGen (fun S S'' => ∃ S', S.IsIsotopic S' ∧ S'.IsCircleRemoval S'') T T₀ := by
  induction hk : circles T generalizing T with
  | zero => exact ⟨T, hk, rfl, .refl⟩
  | succ k ih =>
    obtain ⟨T', T'', h, h'⟩ := exists_isCircleRemoval T (by omega)
    have h₁ := eq_of_isIsotopic h
    have h₂ := eq_of_isCircleRemoval h'
    obtain ⟨T₀, h₀, hd, hT₀⟩ := ih T'' (by omega)
    exact ⟨T₀, h₀, hd.trans (h₂.1.symm.trans h₁.1.symm), .head ⟨T', h, h'⟩ hT₀⟩

end Checks.RoundCircles
