/-
The reversed movie of plane diagrams.
-/
import Canon.Lemmas.Diagram.PlaneMovie

/-!
# The reversed movie of plane diagrams

A movie of plane diagrams read backwards is a movie: a birth becomes a death, a death becomes a
birth, a saddle stays a saddle and the chains of moves are reversed.  The Euler characteristic
is the same, the relation between the components of two consecutive levels is the converse
relation, and if every choice of components of the levels that is respected by the steps is
constant for a movie, the same holds for the reversed movie.

## Main definitions and results

* `Diagram.PlaneStep.reverse`: a step read backwards.
* `Diagram.PlaneMovie.reverse`: a movie read backwards.
* `Diagram.PlaneMovie.euler_reverse`: the reversed movie has the same Euler characteristic.
* `Diagram.PlaneMovie.exists_reverse`: the reversed movie, with its first and last level, its
  Euler characteristic and the constancy of the respected choices.
* `Diagram.PlaneMovie.isConnected_of_forall_eq`: a movie whose respected choices are constant is
  connected.
-/

namespace Diagram

namespace PlaneStep

/-- A step of a movie of plane diagrams read backwards: the chains of moves are reversed, a birth
becomes a death, a death becomes a birth and a saddle stays a saddle. -/
def reverse : {X Y : PlaneLevel} → PlaneStep X Y → PlaneStep Y X
  | _, _, chain h => chain (Relation.EqvGen.symm _ _ h)
  | _, _, birth j₀ x r h₀ h h₁ =>
      death j₀ x r (Relation.EqvGen.symm _ _ h₁) h (Relation.EqvGen.symm _ _ h₀)
  | _, _, death j₀ x r h₀ h h₁ =>
      birth j₀ x r (Relation.EqvGen.symm _ _ h₁) h (Relation.EqvGen.symm _ _ h₀)
  | _, _, saddle x r h₀ h h₁ =>
      saddle x r (Relation.EqvGen.symm _ _ h₁) h.symm (Relation.EqvGen.symm _ _ h₀)

/-- A step and the step read backwards contribute the same to the Euler characteristic. -/
theorem euler_reverse {X Y : PlaneLevel} (st : PlaneStep X Y) : st.reverse.euler = st.euler := by
  cases st <;> rfl

/-- The relation between the components of the two levels of the step read backwards is the
converse relation. -/
theorem rel_reverse {X Y : PlaneLevel} (st : PlaneStep X Y) (i : Fin Y.1) (j : Fin X.1) :
    st.reverse.Rel i j ↔ st.Rel j i := by
  cases st with
  | chain h => exact eq_comm
  | birth j₀ x r h₀ h h₁ => exact Iff.rfl
  | death j₀ x r h₀ h h₁ => exact Iff.rfl
  | saddle x r h₀ h h₁ =>
    exact ⟨PlaneDiagram.SharesBranchOff.symm, PlaneDiagram.SharesBranchOff.symm⟩

end PlaneStep

namespace PlaneMovie

/-- A step between two levels of a movie, read as a step between the same levels under other
names of their indices. -/
def stepCast (M : PlaneMovie) {a a' b b' : Fin (M.length + 1)} (ha : a = a') (hb : b = b')
    (st : PlaneStep (M.level a) (M.level b)) : PlaneStep (M.level a') (M.level b') :=
  ha ▸ hb ▸ st

/-- Renaming the indices of the levels of a step does not change its contribution to the Euler
characteristic. -/
theorem euler_stepCast (M : PlaneMovie) {a a' b b' : Fin (M.length + 1)} (ha : a = a')
    (hb : b = b') (st : PlaneStep (M.level a) (M.level b)) :
    (M.stepCast ha hb st).euler = st.euler := by
  subst ha hb
  rfl

/-- Renaming the indices of the levels of a step does not change its relation between the
components of the two levels. -/
theorem rel_stepCast (M : PlaneMovie) {a a' b b' : Fin (M.length + 1)} (ha : a = a')
    (hb : b = b') (st : PlaneStep (M.level a) (M.level b)) {i : Fin (M.level a').1}
    {j : Fin (M.level b').1} {i' : Fin (M.level a).1} {j' : Fin (M.level b).1}
    (hi : (i : ℕ) = i') (hj : (j : ℕ) = j') : (M.stepCast ha hb st).Rel i j ↔ st.Rel i' j' := by
  subst ha hb
  obtain rfl : i = i' := Fin.ext hi
  obtain rfl : j = j' := Fin.ext hj
  exact Iff.rfl

/-- The relation of a step of a movie, at two names of the same step. -/
theorem rel_step_congr (M : PlaneMovie) {i i' : Fin M.length} (h : i = i')
    {a : Fin (M.level i.castSucc).1} {b : Fin (M.level i.succ).1}
    {a' : Fin (M.level i'.castSucc).1} {b' : Fin (M.level i'.succ).1} (ha : (a : ℕ) = a')
    (hb : (b : ℕ) = b') : (M.step i).Rel a b ↔ (M.step i').Rel a' b' := by
  subst h
  obtain rfl : a = a' := Fin.ext ha
  obtain rfl : b = b' := Fin.ext hb
  exact Iff.rfl

/-- A movie of plane diagrams read backwards. -/
def reverse (M : PlaneMovie) : PlaneMovie where
  length := M.length
  level i := M.level (Fin.rev i)
  step i := M.stepCast (Fin.rev_castSucc i).symm (Fin.rev_succ i).symm (M.step (Fin.rev i)).reverse

/-- The reversed movie has as many steps as the movie. -/
@[simp]
theorem length_reverse (M : PlaneMovie) : M.reverse.length = M.length := rfl

/-- The levels of the reversed movie are the levels of the movie in the reverse order. -/
theorem level_reverse (M : PlaneMovie) (i : Fin (M.length + 1)) :
    M.reverse.level i = M.level (Fin.rev i) := rfl

/-- The first level of the reversed movie is the last level of the movie. -/
theorem level_reverse_zero (M : PlaneMovie) : M.reverse.level 0 = M.level (Fin.last M.length) := by
  change M.level (Fin.rev 0) = _
  rw [Fin.rev_zero]

/-- The last level of the reversed movie is the first level of the movie. -/
theorem level_reverse_last (M : PlaneMovie) :
    M.reverse.level (Fin.last M.reverse.length) = M.level 0 := by
  change M.level (Fin.rev (Fin.last M.length)) = _
  rw [Fin.rev_last]

/-- The reversed movie has the same Euler characteristic. -/
theorem euler_reverse (M : PlaneMovie) : M.reverse.euler = M.euler := by
  unfold euler
  have h : ∀ i : Fin M.length, (M.reverse.step i).euler = (M.step (Fin.rev i)).euler := fun i =>
    (M.euler_stepCast _ _ _).trans (M.step (Fin.rev i)).euler_reverse
  rw [show (∑ i, (M.reverse.step i).euler) = ∑ i : Fin M.length, (M.step (Fin.rev i)).euler from
    Finset.sum_congr rfl fun i _ => h i]
  exact Equiv.sum_comp Fin.revPerm fun i => (M.step i).euler

/-- The relation of a step of the reversed movie is the converse of the relation of the
corresponding step of the movie. -/
theorem rel_step_reverse (M : PlaneMovie) (i : Fin M.length)
    {a : Fin (M.reverse.level i.castSucc).1} {b : Fin (M.reverse.level i.succ).1}
    {a' : Fin (M.level (Fin.rev i).succ).1} {b' : Fin (M.level (Fin.rev i).castSucc).1}
    (ha : (a : ℕ) = a') (hb : (b : ℕ) = b') :
    (M.reverse.step i).Rel a b ↔ (M.step (Fin.rev i)).Rel b' a' :=
  (M.rel_stepCast _ _ _ ha hb).trans ((M.step (Fin.rev i)).rel_reverse a' b')

/-- If every choice of components of the levels of a movie that is respected by the steps is
constant, the same holds for the reversed movie. -/
theorem forall_eq_reverse (M : PlaneMovie)
    (h : ∀ S : ∀ i, Fin (M.level i).1 → Bool,
      (∀ (i : Fin M.length) a b, (M.step i).Rel a b → S i.castSucc a = S i.succ b) →
      ∀ i a j b, S i a = S j b)
    (S : ∀ i, Fin (M.reverse.level i).1 → Bool)
    (hS : ∀ (i : Fin M.reverse.length) a b, (M.reverse.step i).Rel a b →
      S i.castSucc a = S i.succ b) (i : Fin (M.reverse.length + 1)) (a : Fin (M.reverse.level i).1)
    (j : Fin (M.reverse.length + 1)) (b : Fin (M.reverse.level j).1) : S i a = S j b := by
  -- a choice takes the same value at two names of the same component
  have hcongr : ∀ {u v : Fin (M.length + 1)} (_ : u = v) (x : Fin (M.reverse.level u).1)
      (y : Fin (M.reverse.level v).1), (x : ℕ) = y → S u x = S v y := by
    intro u v huv x y hxy
    subst huv
    obtain rfl : x = y := Fin.ext hxy
    rfl
  -- the choice read on the movie itself
  let T : ∀ i, Fin (M.level i).1 → Bool := fun i x =>
    S (Fin.rev i) (Fin.cast (congrArg (fun c => (M.level c).1) (Fin.rev_rev i).symm) x)
  have hT : ∀ (i : Fin M.length) x y, (M.step i).Rel x y → T i.castSucc x = T i.succ y := by
    intro i x y hxy
    have e1 : Fin.rev (Fin.rev i).castSucc = i.succ := by rw [Fin.rev_castSucc, Fin.rev_rev]
    have e2 : Fin.rev (Fin.rev i).succ = i.castSucc := by rw [Fin.rev_succ, Fin.rev_rev]
    have hrel : (M.reverse.step (Fin.rev i)).Rel
        (Fin.cast (congrArg (fun c => (M.level c).1) e1.symm) y)
        (Fin.cast (congrArg (fun c => (M.level c).1) e2.symm) x) :=
      (M.rel_step_reverse (Fin.rev i)
        (a' := Fin.cast (congrArg (fun c => (M.level c.succ).1) (Fin.rev_rev i).symm) y)
        (b' := Fin.cast (congrArg (fun c => (M.level c.castSucc).1) (Fin.rev_rev i).symm) x)
        rfl rfl).2 ((M.rel_step_congr (Fin.rev_rev i) rfl rfl).2 hxy)
    exact (hcongr (Fin.rev_castSucc i) _ _ rfl).trans
      ((hS (Fin.rev i) _ _ hrel).symm.trans (hcongr (Fin.rev_succ i) _ _ rfl).symm)
  have key := h T hT (Fin.rev i) (Fin.cast (congrArg (fun c => (M.level c).1) rfl) a)
    (Fin.rev j) (Fin.cast (congrArg (fun c => (M.level c).1) rfl) b)
  exact (hcongr (Fin.rev_rev i).symm _ _ rfl).trans (key.trans (hcongr (Fin.rev_rev j) _ _ rfl))

/-- **The reversed movie.**  A movie read backwards is a movie: births and deaths change
places, a saddle stays a saddle, and the chains of moves are reversed.  The Euler characteristic
is the same, and if every choice of components of the levels that is respected by the steps is
constant for the movie, the same holds for the reversed movie. -/
theorem exists_reverse (M : PlaneMovie) :
    ∃ M' : PlaneMovie, M'.level 0 = M.level (Fin.last M.length) ∧
      M'.level (Fin.last M'.length) = M.level 0 ∧ M'.euler = M.euler ∧
      ((∀ S : ∀ i, Fin (M.level i).1 → Bool,
          (∀ (i : Fin M.length) a b, (M.step i).Rel a b → S i.castSucc a = S i.succ b) →
          ∀ i a j b, S i a = S j b) →
        ∀ S : ∀ i, Fin (M'.level i).1 → Bool,
          (∀ (i : Fin M'.length) a b, (M'.step i).Rel a b → S i.castSucc a = S i.succ b) →
          ∀ i a j b, S i a = S j b) :=
  ⟨M.reverse, M.level_reverse_zero, M.level_reverse_last, M.euler_reverse,
    fun h S hS => M.forall_eq_reverse h S hS⟩

/-- A movie all of whose respected choices are constant, with a component at its first level, is
connected. -/
theorem isConnected_of_forall_eq (M : PlaneMovie)
    (h : ∀ S : ∀ i, Fin (M.level i).1 → Bool,
      (∀ (i : Fin M.length) a b, (M.step i).Rel a b → S i.castSucc a = S i.succ b) →
      ∀ i a j b, S i a = S j b) (a₀ : Fin (M.level 0).1) : M.IsConnected :=
  ⟨⟨0, a₀.pos.ne'⟩, h⟩

end PlaneMovie

end Diagram
