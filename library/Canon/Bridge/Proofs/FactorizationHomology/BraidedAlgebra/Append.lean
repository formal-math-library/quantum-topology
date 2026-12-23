/-
A family substituted in the first disc of another, in front of the other discs.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.Value

/-!
# Families in front of bystanders

The discs of a family substituted in the first disc of a family of `m + 1` are numbered first and
the other `m` after them; the numbers and tuples are defined by recursion on the number of the
first discs, so that operations on the first discs do not see the bystanders.

## Main definitions

* `FactorizationHomology.Bridge.HalfPlane.append`: a tuple in front of another, and `appendPerm`.
* `HalfPlane.appendRight`: tuples in front of fixed ones, as a functor.
* `HalfPlane.appendEmb`: a family substituted in the first disc, in front of the bystanders.

## Main results

* `HalfPlane.appendEmb_pair`, `appendEmb_drop`, `appendEmb_relabel`: operations on the first discs.
-/

open CategoryTheory Canon Topology
open scoped unitInterval

noncomputable section

namespace FactorizationHomology.Bridge.HalfPlane

universe v u

variable {α : Type*} {m n : ℕ}

/-- A tuple in front of another. -/
def append : ∀ {n : ℕ}, (Fin n → α) → (Fin m → α) → Fin (m + n) → α
  | 0, _, Y => Y
  | _ + 1, X, Y => Fin.cons (X 0) (append (fun i => X i.succ) Y)

/-- The place of a member of the front. -/
def front : ∀ {n : ℕ}, Fin n → Fin (m + n)
  | 0, i => i.elim0
  | _ + 1, i => Fin.cases 0 (fun j => (front j).succ) i

/-- The place of a bystander. -/
def back : ∀ {n : ℕ}, Fin m → Fin (m + n)
  | 0, j => j
  | _ + 1, j => (back j).succ

theorem append_front : ∀ {n : ℕ} (X : Fin n → α) (Y : Fin m → α) (i : Fin n),
    append X Y (front i) = X i
  | 0, _, _, i => i.elim0
  | _ + 1, X, Y, i => Fin.cases rfl (fun j => append_front (fun i => X i.succ) Y j) i

theorem append_back : ∀ {n : ℕ} (X : Fin n → α) (Y : Fin m → α) (j : Fin m),
    append X Y (back j) = Y j
  | 0, _, _, _ => rfl
  | _ + 1, X, Y, j => append_back (fun i => X i.succ) Y j

/-- Every place is in front or is a bystander. -/
theorem forall_append {P : Fin (m + n) → Prop} (hf : ∀ i, P (front i)) (hb : ∀ j, P (back j))
    (p : Fin (m + n)) : P p := by
  induction n with
  | zero => exact hb p
  | succ n ih =>
    refine Fin.cases (hf 0) (fun q => ?_) p
    exact ih (P := fun q => P q.succ) (fun i => hf i.succ) hb q

/-- The places as a disjoint union. -/
def appendEquiv (m n : ℕ) : Fin n ⊕ Fin m ≃ Fin (m + n) where
  toFun := Sum.elim front back
  invFun := append Sum.inl Sum.inr
  left_inv x := by cases x <;> simp [append_front, append_back]
  right_inv p := forall_append (P := fun p => Sum.elim front back (append Sum.inl Sum.inr p) = p)
    (fun i => by simp [append_front]) (fun j => by simp [append_back]) p

@[simp]
theorem appendEquiv_inl (i : Fin n) : appendEquiv m n (Sum.inl i) = front i :=
  rfl

@[simp]
theorem appendEquiv_inr (j : Fin m) : appendEquiv m n (Sum.inr j) = back j :=
  rfl

theorem injective_front : Function.Injective (front (m := m) (n := n)) :=
  fun _ _ h => Sum.inl_injective ((appendEquiv m n).injective h)

/-- A renumbering of the front. -/
def appendPerm (τ : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (m + n)) :=
  ((appendEquiv m n).symm.trans (Equiv.sumCongr τ (Equiv.refl _))).trans (appendEquiv m n)

@[simp]
theorem appendPerm_front (τ : Equiv.Perm (Fin n)) (i : Fin n) :
    appendPerm (m := m) τ (front i) = front (τ i) := by
  rw [← appendEquiv_inl]
  simp [appendPerm, -appendEquiv_inl]
  rfl

@[simp]
theorem appendPerm_back (τ : Equiv.Perm (Fin n)) (j : Fin m) :
    appendPerm τ (back j) = back j := by
  rw [← appendEquiv_inr]
  simp [appendPerm, -appendEquiv_inr]

theorem appendPerm_one : appendPerm (m := m) (1 : Equiv.Perm (Fin n)) = 1 :=
  Equiv.ext (forall_append (fun i => by simp) fun j => by simp)

theorem appendPerm_mul (τ τ' : Equiv.Perm (Fin n)) :
    appendPerm (m := m) (τ * τ') = appendPerm τ * appendPerm τ' :=
  Equiv.ext (forall_append (fun i => by simp) fun j => by simp)

theorem appendPerm_fixFirst (τ : Equiv.Perm (Fin n)) :
    appendPerm (m := m) (fixFirst τ) = fixFirst (appendPerm τ) := by
  refine Equiv.ext (forall_append (fun i => ?_) fun j => ?_)
  · rw [appendPerm_front]
    induction i using Fin.cases with
    | zero => rfl
    | succ i => exact (congrArg Fin.succ (appendPerm_front (m := m) τ i).symm)
  · rw [appendPerm_back]
    exact congrArg Fin.succ (appendPerm_back τ j).symm

theorem appendPerm_swapFirst (r : ℕ) :
    appendPerm (m := m) (swapFirst r) = swapFirst (m + r) := by
  refine Equiv.ext (forall_append (fun i => ?_) fun j => ?_)
  · rw [appendPerm_front]
    exact Fin.cases rfl (Fin.cases rfl fun _ => rfl) i
  · exact appendPerm_back _ j

theorem appendPerm_swapOuter (r : ℕ) :
    appendPerm (m := m) (swapOuter r) = swapOuter (m + r) := by
  refine Equiv.ext (forall_append (fun i => ?_) fun j => ?_)
  · rw [appendPerm_front]
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)) i
  · exact appendPerm_back _ j

theorem appendPerm_rotateThree (r : ℕ) :
    appendPerm (m := m) (rotateThree r) = rotateThree (m + r) := by
  refine Equiv.ext (forall_append (fun i => ?_) fun j => ?_)
  · rw [appendPerm_front]
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)) i
  · exact appendPerm_back _ j

theorem appendPerm_reverseFour (r : ℕ) :
    appendPerm (m := m) (reverseFour r) = reverseFour (m + r) := by
  refine Equiv.ext (forall_append (fun i => ?_) fun j => ?_)
  · rw [appendPerm_front]
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl))) i
  · exact appendPerm_back _ j

theorem append_comp_appendPerm (X : Fin n → α) (Y : Fin m → α) (τ : Equiv.Perm (Fin n)) :
    append (X ∘ τ) Y = append X Y ∘ appendPerm τ :=
  funext (forall_append (fun i => by simp [append_front]) fun j => by simp [append_back])

section Labels

variable {A : Type u} [Category.{v} A]

/-- Maps of tuples in front of maps of bystanders. -/
def appendMap : ∀ {n : ℕ} {X X' : Fin n → A} {Y Y' : Fin m → A}, (X ⟶ X') → (Y ⟶ Y') →
    (append X Y ⟶ append X' Y')
  | 0, _, _, _, _, _, g => g
  | _ + 1, _, _, _, _, f, g => fun i =>
    Fin.cases (f 0) (fun j => appendMap (fun i => f i.succ) g j) i

theorem appendMap_id : ∀ {n : ℕ} (X : Fin n → A) (Y : Fin m → A),
    appendMap (𝟙 X) (𝟙 Y) = 𝟙 (append X Y)
  | 0, _, _ => rfl
  | n + 1, X, Y => funext fun i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ j => exact congrFun (appendMap_id (fun i => X i.succ) Y) j

theorem appendMap_comp : ∀ {n : ℕ} {X X' X'' : Fin n → A} {Y Y' Y'' : Fin m → A}
    (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y''),
    appendMap (f ≫ f') (g ≫ g') = appendMap f g ≫ appendMap f' g'
  | 0, _, _, _, _, _, _, _, _, _, _ => rfl
  | n + 1, _, _, _, _, _, _, f, f', g, g' => funext fun i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ j =>
      exact congrFun (appendMap_comp (fun i => f i.succ) (fun i => f' i.succ) g g') j

/-- Maps in front read at a place in front. -/
theorem appendMap_front : ∀ {n : ℕ} {X X' : Fin n → A} {Y Y' : Fin m → A} (f : X ⟶ X')
    (g : Y ⟶ Y') (i : Fin n), appendMap f g (front i) ≫ eqToHom (append_front X' Y' i) =
      eqToHom (append_front X Y i) ≫ f i
  | 0, _, _, _, _, _, _, i => i.elim0
  | _ + 1, _, _, _, _, f, g, i => by
    induction i using Fin.cases with
    | zero => exact (Category.comp_id _).trans (Category.id_comp _).symm
    | succ j => exact appendMap_front (fun i => f i.succ) g j

/-- Maps of bystanders read at the place of one. -/
theorem appendMap_back : ∀ {n : ℕ} {X X' : Fin n → A} {Y Y' : Fin m → A} (f : X ⟶ X')
    (g : Y ⟶ Y') (j : Fin m), appendMap f g (back j) ≫ eqToHom (append_back X' Y' j) =
      eqToHom (append_back X Y j) ≫ g j
  | 0, _, _, _, _, _, _, _ => (Category.comp_id _).trans (Category.id_comp _).symm
  | _ + 1, _, _, _, _, f, g, j => appendMap_back (fun i => f i.succ) g j

/-- Tuples in front of fixed bystanders. -/
@[simps]
def appendRight (n : ℕ) (Y : Fin m → A) : (Fin n → A) ⥤ (Fin (m + n) → A) where
  obj X := append X Y
  map f := appendMap f (𝟙 Y)
  map_id X := appendMap_id X Y
  map_comp f f' := by rw [← appendMap_comp, Category.comp_id]

end Labels

/-- The disc containing each disc: the first for the front, one each for the bystanders. -/
abbrev appendTarget (m n : ℕ) : Fin (m + n) → Fin (m + 1) :=
  append (fun _ : Fin n => (0 : Fin (m + 1))) Fin.succ

theorem exists_front {p : Fin (m + n)} (h : appendTarget m n p = 0) : ∃ i, front i = p :=
  forall_append (P := fun p => appendTarget m n p = 0 → ∃ i, front i = p) (fun i _ => ⟨i, rfl⟩)
    (fun j h => absurd ((append_back _ _ j).symm.trans h) (Fin.succ_ne_zero j)) p h

theorem eq_back {p : Fin (m + n)} {j : Fin m} (h : appendTarget m n p = j.succ) : p = back j :=
  forall_append (P := fun p => appendTarget m n p = j.succ → p = back j)
    (fun i h => absurd (h.symm.trans (append_front _ _ i)) (Fin.succ_ne_zero j))
    (fun j' h => congrArg back (Fin.succ_injective _ ((append_back _ _ j').symm.trans h))) p h

/-- The families in the discs: the given one in the first, the whole in the others. -/
def appendFamily : ∀ i : Fin (m + 1), C(Emb (Fin n), Emb {p // appendTarget m n p = i}) :=
  Fin.cases
    (Emb.select (fun p => (exists_front p.2).choose) fun p q h =>
      Subtype.ext ((exists_front p.2).choose_spec.symm.trans
        ((congrArg front h).trans (exists_front q.2).choose_spec)))
    fun j => ContinuousMap.const _ (@Emb.one _ _ _
      { default := ⟨back j, append_back _ _ j⟩
        uniq := fun p => Subtype.ext (eq_back p.2) })

/-- A family substituted in the first disc, in front of the bystanders. -/
def appendEmb (m n : ℕ) : C(Emb (Fin (m + 1)) × Emb (Fin n), Emb (Fin (m + n))) where
  toFun p := Emb.select (fun l => ⟨appendTarget m n l, l, rfl⟩)
    (fun _ _ h => congrArg (fun x : Σ i, {p // appendTarget m n p = i} => x.2.1) h)
    (Emb.substitute (p.1, fun i => appendFamily i p.2))
  continuous_toFun := (map_continuous (Emb.select _ _)).comp (Emb.substitute.continuous.comp
    (continuous_fst.prodMk (continuous_pi fun i => (appendFamily i).continuous.comp continuous_snd)))

/-- The discs substituted in the first. -/
theorem appendEmb_front (e : Emb (Fin (m + 1))) (g : Emb (Fin n)) (i : Fin n) (z : PlaneDisc) :
    (appendEmb m n (e, g)).1 (front i, z) = e.1 (0, toDisc (g.1 (i, z))) := by
  have key : ∀ (a : Fin (m + 1)) (ha : appendTarget m n (front i) = a) (_ : a = 0),
      e.1 (a, toDisc ((appendFamily a g).1 (⟨front i, ha⟩, z))) =
        e.1 (0, toDisc (g.1 (i, z))) := by
    rintro _ ha rfl
    exact congrArg (fun x => e.1 (0, toDisc (g.1 (x, z))))
      (injective_front (exists_front ha).choose_spec)
  exact key _ rfl (append_front _ _ i)

/-- The bystanders stay. -/
theorem appendEmb_back (e : Emb (Fin (m + 1))) (g : Emb (Fin n)) (j : Fin m) (z : PlaneDisc) :
    (appendEmb m n (e, g)).1 (back j, z) = e.1 (j.succ, z) := by
  have key : ∀ (a : Fin (m + 1)) (ha : appendTarget m n (back j) = a) (_ : a = j.succ),
      e.1 (a, toDisc ((appendFamily a g).1 (⟨back j, ha⟩, z))) = e.1 (j.succ, z) := by
    rintro _ ha rfl
    exact congrArg (fun x => e.1 (j.succ, x)) (toDisc.apply_symm_apply z)
  exact key _ rfl (append_back _ _ j)

/-- Families in front of bystanders are equal if they agree in front and behind. -/
theorem appendEmb_ext {x : Emb (Fin (m + n))} {e : Emb (Fin (m + 1))} {g : Emb (Fin n)}
    (hf : ∀ i z, x.1 (front i, z) = e.1 (0, toDisc (g.1 (i, z))))
    (hb : ∀ j z, x.1 (back j, z) = e.1 (j.succ, z)) : x = appendEmb m n (e, g) :=
  Emb.ext' (forall_append (fun i z => (hf i z).trans (appendEmb_front e g i z).symm)
    fun j z => (hb j z).trans (appendEmb_back e g j z).symm)

/-- Renumbering in front. -/
theorem appendEmb_relabel (τ : Equiv.Perm (Fin n)) (e : Emb (Fin (m + 1))) (g : Emb (Fin n)) :
    appendEmb m n (e, (DiscConfiguration.relabel τ).precomp g) =
      (DiscConfiguration.relabel (appendPerm τ)).precomp (appendEmb m n (e, g)) := by
  refine (appendEmb_ext (fun i z => ?_) fun j z => ?_).symm <;>
    rw [relabel_precomp_eq_select, Emb.select_apply]
  · rw [appendPerm_front, appendEmb_front, relabel_precomp_eq_select, Emb.select_apply]
  · rw [appendPerm_back, appendEmb_back]

/-- Whole discs of a configuration are unchanged. -/
theorem apply_whole_disc (e : Emb (Fin n)) (i : Fin n) (z : PlaneDisc)
    (h : (0 : ℂ) + 1 * (z : ℂ) ∈ Metric.ball (0 : ℂ) 1) : e.1 (i, ⟨_, h⟩) = e.1 (i, z) :=
  congrArg e.1 (Prod.ext rfl (Subtype.ext (by simp)))

/-- Splitting in front. -/
theorem appendEmb_pair {r : ℕ} (e : Emb (Fin (m + 1))) (g : Emb (Fin (r + 1))) :
    appendEmb m (r + 2) (e, (DiscConfiguration.pair r).precomp g) =
      (DiscConfiguration.pair (m + r)).precomp (appendEmb m (r + 1) (e, g)) := by
  refine (appendEmb_ext (fun i z => ?_) fun j z => ?_).symm
  · revert i
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
    · exact appendEmb_front e g 0 _
    · exact appendEmb_front e g 0 _
    · refine (apply_whole_disc _ _ z _).trans ((appendEmb_front e g i.succ z).trans ?_)
      exact congrArg (fun x => e.1 (0, toDisc x)) (apply_whole_disc g _ z _).symm
  · exact (apply_whole_disc _ _ z _).trans (appendEmb_back e g j z)

/-- Forgetting in front. -/
theorem appendEmb_drop {r : ℕ} (e : Emb (Fin (m + 1))) (g : Emb (Fin (r + 1))) :
    appendEmb m r (e, (DiscConfiguration.drop r).precomp g) =
      (DiscConfiguration.drop (m + r)).precomp (appendEmb m (r + 1) (e, g)) := by
  refine (appendEmb_ext (fun i z => ?_) fun j z => ?_).symm
  · refine (apply_whole_disc _ _ z _).trans ((appendEmb_front e g i.succ z).trans ?_)
    exact congrArg (fun x => e.1 (0, toDisc x)) (apply_whole_disc g _ z _).symm
  · exact (apply_whole_disc _ _ z _).trans (appendEmb_back e g j z)

/-- The motion of associativity in front. -/
theorem appendEmb_assoc {r : ℕ} (e : Emb (Fin (m + 1))) (g : Emb (Fin (r + 1))) (t : I) :
    appendEmb m (r + 3) (e, ((DiscMotion.assoc r).config t).precomp g) =
      ((DiscMotion.assoc (m + r)).config t).precomp (appendEmb m (r + 1) (e, g)) := by
  refine (appendEmb_ext (fun i z => ?_) fun j z => ?_).symm
  · revert i
    refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ fun i => ?_))
    · exact appendEmb_front e g 0 _
    · exact appendEmb_front e g 0 _
    · exact appendEmb_front e g 0 _
    · refine (apply_whole_disc _ _ z _).trans ((appendEmb_front e g i.succ z).trans ?_)
      exact congrArg (fun x => e.1 (0, toDisc x)) (apply_whole_disc g _ z _).symm
  · exact (apply_whole_disc _ _ z _).trans (appendEmb_back e g j z)

/-- The motion growing a disc in front. -/
theorem appendEmb_grow {r : ℕ} (ε : ℂ) (hε : ‖ε‖ = 1) (e : Emb (Fin (m + 1)))
    (g : Emb (Fin (r + 1))) (t : I) :
    appendEmb m (r + 1) (e, ((DiscMotion.grow r ε hε).config t).precomp g) =
      ((DiscMotion.grow (m + r) ε hε).config t).precomp (appendEmb m (r + 1) (e, g)) := by
  refine (appendEmb_ext (fun i z => ?_) fun j z => ?_).symm
  · revert i
    refine Fin.cases ?_ fun i => ?_
    · exact appendEmb_front e g 0 _
    · refine (apply_whole_disc _ _ z _).trans ((appendEmb_front e g i.succ z).trans ?_)
      exact congrArg (fun x => e.1 (0, toDisc x)) (apply_whole_disc g _ z _).symm
  · exact (apply_whole_disc _ _ z _).trans (appendEmb_back e g j z)

/-- The half turn in front. -/
theorem appendEmb_halfTurn {r : ℕ} (e : Emb (Fin (m + 1))) (g : Emb (Fin (r + 1))) (t : I) :
    appendEmb m (r + 2) (e, ((DiscMotion.halfTurn r).config t).precomp g) =
      ((DiscMotion.halfTurn (m + r)).config t).precomp (appendEmb m (r + 1) (e, g)) := by
  refine (appendEmb_ext (fun i z => ?_) fun j z => ?_).symm
  · revert i
    refine Fin.cases ?_ (Fin.cases ?_ fun i => ?_)
    · exact appendEmb_front e g 0 _
    · exact appendEmb_front e g 0 _
    · refine (apply_whole_disc _ _ z _).trans ((appendEmb_front e g i.succ z).trans ?_)
      exact congrArg (fun x => e.1 (0, toDisc x)) (apply_whole_disc g _ z _).symm
  · exact (apply_whole_disc _ _ z _).trans (appendEmb_back e g j z)

/-- The full turn in front. -/
theorem appendEmb_fullTurn {r : ℕ} (e : Emb (Fin (m + 1))) (g : Emb (Fin (r + 1))) (t : I) :
    appendEmb m (r + 1) (e, ((DiscMotion.fullTurn r).config t).precomp g) =
      ((DiscMotion.fullTurn (m + r)).config t).precomp (appendEmb m (r + 1) (e, g)) := by
  refine (appendEmb_ext (fun i z => ?_) fun j z => ?_).symm
  · revert i
    refine Fin.cases ?_ fun i => ?_
    · exact appendEmb_front e g 0 _
    · refine (apply_whole_disc _ _ z _).trans ((appendEmb_front e g i.succ z).trans ?_)
      exact congrArg (fun x => e.1 (0, toDisc x)) (apply_whole_disc g _ z _).symm
  · exact (apply_whole_disc _ _ z _).trans (appendEmb_back e g j z)

/-- The whole disc in the first changes nothing. -/
theorem appendEmb_whole (e : Emb (Fin (m + 1))) : appendEmb m 1 (e, whole) = e :=
  (appendEmb_ext (fun i z => by
      rw [Fin.fin_one_eq_zero i]
      exact congrArg (fun x => e.1 (0, x)) (toDisc.apply_symm_apply z).symm)
    fun _ _ => rfl).symm

end FactorizationHomology.Bridge.HalfPlane

end
