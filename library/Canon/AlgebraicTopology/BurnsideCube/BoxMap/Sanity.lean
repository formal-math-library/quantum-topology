import Canon.AlgebraicTopology.BurnsideCube.BoxMap
import Mathlib.SetTheory.Cardinal.Finite

namespace CategoryTheory.BurnsideCube.Sanity

open Set CategoryTheory.BurnsideCube
open scoped Classical

theorem boxMap_mk_inl {k : ℕ} {A X Y : Type} [Finite A] [Finite X] [Finite Y] {s : A → X}
    (e : DisjointBoxes k s) (t : A → Y) (x : X) (w : Fin k → unitInterval) :
    boxMap e t (Quot.mk _ (Sum.inl ⟨x, w⟩)) =
      if h : ∃ a, s a = x ∧ ∀ i, (e.1 a).1 i < (w i : ℝ) ∧ (w i : ℝ) < (e.1 a).2 i then
        (Quot.mk _ (Sum.inl ⟨t h.choose, fun i => projIcc (0 : ℝ) 1 zero_le_one
          (((w i : ℝ) - (e.1 h.choose).1 i) / ((e.1 h.choose).2 i - (e.1 h.choose).1 i))⟩) :
          BoxWedge Y k)
      else Quot.mk _ (Sum.inr ()) := rfl

/-- Guard of the choice in `boxMap`: any `a` whose open box contains the point gives the value. -/
theorem boxMap_mk_inl_of_mem {k : ℕ} {A X Y : Type} [Finite A] [Finite X] [Finite Y] {s : A → X}
    (e : DisjointBoxes k s) (t : A → Y) (a : A) (x : X) (hx : s a = x) (w : Fin k → unitInterval)
    (hw : ∀ i, (e.1 a).1 i < (w i : ℝ) ∧ (w i : ℝ) < (e.1 a).2 i) :
    boxMap e t (Quot.mk _ (Sum.inl ⟨x, w⟩)) = Quot.mk _ (Sum.inl ⟨t a, fun i =>
      projIcc (0 : ℝ) 1 zero_le_one (((w i : ℝ) - (e.1 a).1 i) / ((e.1 a).2 i - (e.1 a).1 i))⟩) := by
  have hc : ∃ a, s a = x ∧ ∀ i, (e.1 a).1 i < (w i : ℝ) ∧ (w i : ℝ) < (e.1 a).2 i := ⟨a, hx, hw⟩
  have hch : hc.choose = a := by
    by_contra hne
    obtain ⟨hs, hi⟩ := hc.choose_spec
    exact disjoint_left.1 (e.2.2.2 _ _ hne (hs.trans hx.symm))
      (show (fun i => (w i : ℝ)) ∈ Icc _ _ from ⟨fun i => (hi i).1.le, fun i => (hi i).2.le⟩)
      ⟨fun i => (hw i).1.le, fun i => (hw i).2.le⟩
  rw [boxMap_mk_inl, dif_pos hc]
  simp only [hch]

theorem boxMap_mk_inl_of_not_mem {k : ℕ} {A X Y : Type} [Finite A] [Finite X] [Finite Y]
    {s : A → X} (e : DisjointBoxes k s) (t : A → Y) (x : X) (w : Fin k → unitInterval)
    (h : ¬ ∃ a, s a = x ∧ ∀ i, (e.1 a).1 i < (w i : ℝ) ∧ (w i : ℝ) < (e.1 a).2 i) :
    boxMap e t (Quot.mk _ (Sum.inl ⟨x, w⟩)) = Quot.mk _ (Sum.inr ()) := by
  rw [boxMap_mk_inl, dif_neg h]

/-- `boxMap` is pointed: the basepoint goes to the basepoint. -/
theorem boxMap_base {k : ℕ} {A X Y : Type} [Finite A] [Finite X] [Finite Y] {s : A → X}
    (e : DisjointBoxes k s) (t : A → Y) :
    boxMap e t (Quot.mk _ (Sum.inr ())) = Quot.mk _ (Sum.inr ()) := rfl

theorem mk_inl_eq_base {X : Type} [Finite X] {k : ℕ} (x : X) (w : Fin k → unitInterval)
    (h : ∃ i, (w i : ℝ) = 0 ∨ (w i : ℝ) = 1) :
    (Quot.mk _ (Sum.inl ⟨x, w⟩) : BoxWedge X k) = Quot.mk _ (Sum.inr ()) :=
  Quot.sound ⟨h, trivial⟩

/-- An interior point of a summand is identified with nothing else. -/
theorem eq_of_mk_inl_eq {X : Type} [Finite X] {k : ℕ} {x : X} {w : Fin k → unitInterval}
    (hw : ∀ i, 0 < (w i : ℝ) ∧ (w i : ℝ) < 1) {p : (Σ _ : X, Fin k → unitInterval) ⊕ Unit}
    (h : (Quot.mk _ (Sum.inl ⟨x, w⟩) : BoxWedge X k) = Quot.mk _ p) : p = Sum.inl ⟨x, w⟩ := by
  let f : (Σ _ : X, Fin k → unitInterval) ⊕ Unit → Option (Σ _ : X, Fin k → unitInterval) :=
    Sum.elim (fun z => if ∀ i, 0 < (z.2 i : ℝ) ∧ (z.2 i : ℝ) < 1 then some z else none)
      fun _ => none
  have hf : ∀ q : (Σ _ : X, Fin k → unitInterval) ⊕ Unit, Sum.elim
      (fun z : Σ _ : X, Fin k → unitInterval => ∃ i, (z.2 i : ℝ) = 0 ∨ (z.2 i : ℝ) = 1)
      (fun _ => True) q → f q = none := by
    rintro (⟨y, v⟩ | ⟨⟩) hq
    · obtain ⟨i, hi⟩ := hq
      refine if_neg fun hall => ?_
      have h1 : 0 < (v i : ℝ) := (hall i).1
      have h2 : (v i : ℝ) < 1 := (hall i).2
      rcases hi with hi | hi <;> linarith
    · rfl
  have key : f (Sum.inl ⟨x, w⟩) = f p :=
    congrArg (Quot.lift f fun q q' (hqq : _ ∧ _) => (hf q hqq.1).trans (hf q' hqq.2).symm) h
  rw [show f (Sum.inl ⟨x, w⟩) = some ⟨x, w⟩ from if_pos hw] at key
  rcases p with ⟨y, v⟩ | ⟨⟩
  · by_cases hv : ∀ i, 0 < (v i : ℝ) ∧ (v i : ℝ) < 1
    · rw [show f (Sum.inl ⟨y, v⟩) = some ⟨y, v⟩ from if_pos hv] at key
      rw [Option.some.inj key]
    · rw [show f (Sum.inl ⟨y, v⟩) = none from if_neg hv] at key
      exact absurd key (Option.some_ne_none _)
  · exact absurd key (Option.some_ne_none _)

theorem mk_inl_ne_base {X : Type} [Finite X] {k : ℕ} {x : X} {w : Fin k → unitInterval}
    (hw : ∀ i, 0 < (w i : ℝ) ∧ (w i : ℝ) < 1) :
    (Quot.mk _ (Sum.inl ⟨x, w⟩) : BoxWedge X k) ≠ Quot.mk _ (Sum.inr ()) := fun h =>
  Sum.inl_ne_inr (eq_of_mk_inl_eq hw h).symm

/-- O6: `BoxWedge X 0` has `Nat.card X + 1` points (the basepoint is adjoined disjointly). -/
theorem card_boxWedge_zero (X : Type) [Finite X] : Nat.card (BoxWedge X 0) = Nat.card X + 1 := by
  have hinj : Function.Injective
      (fun p : (Σ _ : X, Fin 0 → unitInterval) ⊕ Unit => (Quot.mk _ p : BoxWedge X 0)) := by
    rintro (⟨x, w⟩ | ⟨⟩) q h
    · exact (eq_of_mk_inl_eq (fun i => i.elim0) h).symm
    · rcases q with ⟨y, v⟩ | ⟨⟩
      · exact absurd h.symm (mk_inl_ne_base fun i => i.elim0)
      · rfl
  rw [← Nat.card_congr (Equiv.ofBijective _ ⟨hinj, fun y => Quot.exists_rep y⟩),
    Nat.card_congr (Equiv.sumCongr ((Equiv.sigmaEquivProd X (Fin 0 → unitInterval)).trans
      (Equiv.prodUnique X _)) (Equiv.refl Unit)), Nat.card_sum]
  simp

/-- O6: `S^0 = BoxWedge Unit 0` has exactly two points (kills M7 at `k = 0`? no: kills M9). -/
theorem card_sphere_zero : Nat.card (BoxWedge Unit 0) = 2 := by
  rw [card_boxWedge_zero]; simp

/-- O6: `DisjointBoxes 0 s` is empty when `s` is not injective. -/
theorem isEmpty_disjointBoxes_zero {A X : Type} [Finite A] [Finite X] (s : A → X)
    (hs : ¬ Function.Injective s) : IsEmpty (DisjointBoxes 0 s) := by
  refine ⟨fun e => hs ?_⟩
  intro a a' h
  by_contra hne
  exact disjoint_left.1 (e.2.2.2 a a' hne h)
    (show (0 : Fin 0 → ℝ) ∈ Icc _ _ from ⟨fun i => i.elim0, fun i => i.elim0⟩)
    ⟨fun i => i.elim0, fun i => i.elim0⟩

/-- O6: `E(B, ℓ)` at `k = 0` is empty for `ℓ ≥ 2`. -/
theorem isEmpty_disjointBoxes_zero_fin {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    IsEmpty (DisjointBoxes 0 (fun _ : Fin ℓ => ())) :=
  isEmpty_disjointBoxes_zero _ fun h => by
    have h' : (⟨0, by omega⟩ : Fin ℓ) = ⟨1, by omega⟩ := h rfl
    exact absurd (congrArg Fin.val h') (zero_ne_one : (0 : ℕ) ≠ 1)

/-- O2 (kills M1): `[0, 1/2]` and `[1/4, 3/4]` with equal `s` are not a `DisjointBoxes` family. -/
theorem not_disjointBoxes_overlap : ¬ ∃ e : DisjointBoxes 1 (fun _ : Fin 2 => ()),
    e.1 = ![(fun _ => 0, fun _ => 1/2), (fun _ => 1/4, fun _ => 3/4)] := by
  rintro ⟨⟨B, -, -, hd⟩, rfl⟩
  exact disjoint_left.1 (hd 0 1 (by decide) rfl)
    (show (fun _ => (1/2 : ℝ)) ∈ Icc _ _ from ⟨fun _ => by norm_num, fun _ => by norm_num⟩)
    ⟨fun _ => by norm_num, fun _ => by norm_num⟩

/-- M10 killer: closed boxes `[0, 1/2]`, `[1/2, 1]` meet, so they are rejected. -/
theorem not_disjointBoxes_touching : ¬ ∃ e : DisjointBoxes 1 (fun _ : Fin 2 => ()),
    e.1 = ![(fun _ => 0, fun _ => 1/2), (fun _ => 1/2, fun _ => 1)] := by
  rintro ⟨⟨B, -, -, hd⟩, rfl⟩
  exact disjoint_left.1 (hd 0 1 (by decide) rfl)
    (show (fun _ => (1/2 : ℝ)) ∈ Icc _ _ from ⟨fun _ => by norm_num, fun _ => by norm_num⟩)
    ⟨fun _ => by norm_num, fun _ => by norm_num⟩

/-- M11 killer: the degenerate box `[1/2, 1/2]` is rejected; the box `[1/4, 3/4]` is accepted,
and its box map sends `3/8` to `(3/8 - 1/4)/(3/4 - 1/4) = 1/4`, off the basepoint (the R9
fallback would give the basepoint). -/
theorem not_disjointBoxes_degenerate :
    (¬ ∃ e : DisjointBoxes 1 (fun _ : Unit => ()),
      e.1 = fun _ => (fun _ => 1/2, fun _ => 1/2)) ∧
    ∃ e : DisjointBoxes 1 (fun _ : Unit => ()), e.1 = (fun _ => (fun _ => 1/4, fun _ => 3/4)) ∧
      boxMap e (fun _ => ()) (Quot.mk _ (Sum.inl ⟨(), fun _ => ⟨3/8, by norm_num, by norm_num⟩⟩)) =
        Quot.mk _ (Sum.inl ⟨(), fun _ => ⟨1/4, by norm_num, by norm_num⟩⟩) := by
  refine ⟨?_, ⟨fun _ => (fun _ => 1/4, fun _ => 3/4),
    fun _ => ⟨fun _ => by norm_num, fun _ => by norm_num⟩, fun _ _ => by norm_num,
    fun a a' hne _ => absurd (Subsingleton.elim a a') hne⟩, rfl, ?_⟩
  · rintro ⟨⟨B, -, hlt, -⟩, rfl⟩
    exact lt_irrefl _ (hlt () 0)
  · rw [boxMap_mk_inl_of_mem _ _ () () rfl (fun _ => ⟨3/8, by norm_num, by norm_num⟩)
      fun _ => ⟨show (1/4 : ℝ) < 3/8 by norm_num, show (3/8 : ℝ) < 3/4 by norm_num⟩]
    refine congrArg (fun w' => (Quot.mk _ (Sum.inl ⟨(), w'⟩) : BoxWedge Unit 1))
      (funext fun _ => ?_)
    show projIcc (0 : ℝ) 1 zero_le_one ((3/8 - 1/4) / (3/4 - 1/4)) = _
    rw [projIcc_of_mem zero_le_one
      (by norm_num : ((3/8 : ℝ) - 1/4) / (3/4 - 1/4) ∈ Icc (0 : ℝ) 1)]
    exact Subtype.ext (by norm_num)

/-- M3 killer: the box `[1/2, 3/2]` is not inside `[0,1]`, so it is rejected. -/
theorem not_disjointBoxes_outside : ¬ ∃ e : DisjointBoxes 1 (fun _ : Unit => ()),
    e.1 = fun _ => (fun _ => 1/2, fun _ => 3/2) := by
  rintro ⟨⟨B, hB, -, -⟩, rfl⟩
  have : (3/2 : ℝ) ≤ 1 := (hB ()).2 0
  norm_num at this

/-- O5: `(e, p) ↦ Φ(e, A) p` is jointly continuous. -/
theorem continuous_boxMap_uncurry {k : ℕ} {A X Y : Type} [Finite A] [Finite X] [Finite Y]
    (s : A → X) (t : A → Y) :
    Continuous fun q : DisjointBoxes k s × BoxWedge X k => boxMap q.1 t q.2 := by
  obtain ⟨G, hG⟩ : ∃ G : C(DisjointBoxes k s × BoxWedge X k, BoxWedge Y k),
      ∀ e, boxMap e t = G.curry e := ⟨_, fun _ => rfl⟩
  have h : (fun q : DisjointBoxes k s × BoxWedge X k => boxMap q.1 t q.2) = ⇑G :=
    funext fun q => by simp only [hG, ContinuousMap.curry_apply, Prod.mk.eta]
  rw [h]; exact G.continuous

/-- For `A` empty, `Φ(e, A)` is constant at the basepoint. -/
theorem boxMap_of_isEmpty {k : ℕ} {A X Y : Type} [Finite A] [Finite X] [Finite Y] [IsEmpty A]
    (s : A → X) (e : DisjointBoxes k s) (t : A → Y) :
    boxMap e t = ContinuousMap.const _ (Quot.mk _ (Sum.inr ())) := by
  ext p
  obtain ⟨q, rfl⟩ := Quot.exists_rep p
  rcases q with ⟨x, w⟩ | ⟨⟩
  · exact boxMap_mk_inl_of_not_mem e t x w fun ⟨a, _⟩ => isEmptyElim a
  · rfl

/-- The full boxes `B_a = B_x = [0,1]^k` (Definition 5.2 allows `B′ ⊂ B` with equality). -/
def fullBoxes (k : ℕ) (X : Type) [Finite X] : DisjointBoxes k (id : X → X) :=
  ⟨fun _ => (0, 1), fun _ => ⟨le_rfl, le_rfl⟩, fun _ _ => zero_lt_one, fun _ _ hne hs => absurd hs hne⟩

/-- O8: for `A = X`, `s = t = id` and the full boxes, `Φ` is the identity. -/
theorem boxMap_fullBoxes (k : ℕ) (X : Type) [Finite X] :
    boxMap (fullBoxes k X) id = ContinuousMap.id _ := by
  ext p
  obtain ⟨q, rfl⟩ := Quot.exists_rep p
  rcases q with ⟨x, w⟩ | ⟨⟩
  · by_cases hw : ∀ i, 0 < (w i : ℝ) ∧ (w i : ℝ) < 1
    · rw [boxMap_mk_inl_of_mem (fullBoxes k X) id x x rfl w hw, ContinuousMap.id_apply]
      refine congrArg (fun w' => (Quot.mk _ (Sum.inl ⟨x, w'⟩) : BoxWedge X k)) (funext fun i => ?_)
      show projIcc (0 : ℝ) 1 zero_le_one (((w i : ℝ) - 0) / (1 - 0)) = w i
      rw [sub_zero, sub_zero, div_one, projIcc_val]
    · have hcol : ∃ i, (w i : ℝ) = 0 ∨ (w i : ℝ) = 1 := by
        by_contra hc
        exact hw fun i => ⟨lt_of_le_of_ne (w i).2.1 fun h => hc ⟨i, Or.inl h.symm⟩,
          lt_of_le_of_ne (w i).2.2 fun h => hc ⟨i, Or.inr h⟩⟩
      have hn : ¬ ∃ a, id a = x ∧
          ∀ i, ((fullBoxes k X).1 a).1 i < (w i : ℝ) ∧ (w i : ℝ) < ((fullBoxes k X).1 a).2 i :=
        fun ⟨_, _, hi⟩ => hw hi
      rw [boxMap_mk_inl_of_not_mem _ id x w hn, ContinuousMap.id_apply, mk_inl_eq_base x w hcol]
  · rfl

/-- O8 as a witness of the predicate. -/
theorem isDisjointBoxMap_fullBoxes (k : ℕ) (X : Type) [Finite X] :
    IsDisjointBoxMap (k := k) (id : X → X) id id :=
  ⟨fullBoxes k X, by rw [boxMap_fullBoxes]; rfl⟩

/-- The single box `[0, 1/2]` in `[0,1]`. -/
noncomputable def halfBox : DisjointBoxes 1 (fun _ : Unit => ()) :=
  ⟨fun _ => (0, fun _ => 1/2), fun _ => ⟨le_rfl, fun _ => by norm_num⟩, fun _ _ => by norm_num,
    fun a a' hne _ => absurd (Subsingleton.elim a a') hne⟩

/-- Value row: at `k = 1`, `B = [0, 1/2]`, the point `1/4` goes to `1/2`. -/
theorem boxMap_value :
    boxMap halfBox (fun _ => ()) (Quot.mk _ (Sum.inl ⟨(), fun _ => ⟨1/4, by norm_num, by norm_num⟩⟩)) =
      Quot.mk _ (Sum.inl ⟨(), fun _ => ⟨1/2, by norm_num, by norm_num⟩⟩) := by
  rw [boxMap_mk_inl_of_mem halfBox _ () () rfl (fun _ => ⟨1/4, by norm_num, by norm_num⟩)
    fun _ => ⟨show (0 : ℝ) < 1/4 by norm_num, show (1/4 : ℝ) < 1/2 by norm_num⟩]
  refine congrArg (fun w' => (Quot.mk _ (Sum.inl ⟨(), w'⟩) : BoxWedge Unit 1)) (funext fun _ => ?_)
  show projIcc (0 : ℝ) 1 zero_le_one ((1/4 - 0) / (1/2 - 0)) = _
  rw [projIcc_of_mem zero_le_one (by norm_num : ((1/4 : ℝ) - 0) / (1/2 - 0) ∈ Icc (0 : ℝ) 1)]
  exact Subtype.ext (by norm_num)

/-- The constant map `boxMap := ContinuousMap.const _ (Quot.mk _ (Sum.inr ()))` is ruled out:
at `k = 1`, `B = [0, 1/2]` (the guard `1/2 - 0 ≠ 0` holds), the point `1/4` does not go to the
basepoint, so `boxMap halfBox` differs from that constant map there. -/
theorem boxMap_value_ne_fallback :
    boxMap halfBox (fun _ => ())
        (Quot.mk _ (Sum.inl ⟨(), fun _ => ⟨1/4, by norm_num, by norm_num⟩⟩)) ≠
      ContinuousMap.const (BoxWedge Unit 1) (Quot.mk _ (Sum.inr ()) : BoxWedge Unit 1)
        (Quot.mk _ (Sum.inl ⟨(), fun _ => ⟨1/4, by norm_num, by norm_num⟩⟩)) := by
  rw [boxMap_value, ContinuousMap.const_apply]
  exact mk_inl_ne_base fun _ => ⟨show (0 : ℝ) < 1/2 by norm_num, show (1/2 : ℝ) < 1 by norm_num⟩

/-- M1 killer: refining `(A, s, t)` pins the target labels `t`. At `k = 1`, `X = A = Unit`,
`Y = Bool`, for every labelled box `e`, `Φ(e, A)` with target labels `false` does not refine the
correspondence with target labels `true`: the centre of `B_()` goes to `(false, 1/2)`, a point
outside the basepoint and the summand `true`. -/
theorem not_isDisjointBoxMap_relabel (e : DisjointBoxes 1 (fun _ : Unit => ())) :
    ¬ IsDisjointBoxMap (fun _ : Unit => ()) (fun _ : Unit => true) ⇑(boxMap e fun _ => false) := by
  rintro ⟨e', h⟩
  have hlu : ∀ i, (e.1 ()).1 i < (e.1 ()).2 i := e.2.2.1 ()
  have h0 : ∀ i, 0 ≤ (e.1 ()).1 i := (e.2.1 ()).1
  have h1 : ∀ i, (e.1 ()).2 i ≤ 1 := (e.2.1 ()).2
  let w : Fin 1 → unitInterval := fun i => ⟨((e.1 ()).1 i + (e.1 ()).2 i) / 2,
    by linarith [h0 i, hlu i], by linarith [h1 i, hlu i]⟩
  have hw : ∀ i, (e.1 ()).1 i < (w i : ℝ) ∧ (w i : ℝ) < (e.1 ()).2 i := fun i =>
    ⟨by show _ < (_ + _) / 2; linarith [hlu i], by show (_ + _) / 2 < _; linarith [hlu i]⟩
  have hc : ∀ i, projIcc (0 : ℝ) 1 zero_le_one
      (((w i : ℝ) - (e.1 ()).1 i) / ((e.1 ()).2 i - (e.1 ()).1 i)) =
        ⟨1/2, by norm_num, by norm_num⟩ := by
    intro i
    have hne : (e.1 ()).2 i - (e.1 ()).1 i ≠ 0 := (sub_pos.2 (hlu i)).ne'
    have hh : ((w i : ℝ) - (e.1 ()).1 i) / ((e.1 ()).2 i - (e.1 ()).1 i) = 1/2 := by
      show (((e.1 ()).1 i + (e.1 ()).2 i) / 2 - (e.1 ()).1 i) / _ = _
      field_simp; ring
    rw [hh, projIcc_of_mem _ (by norm_num : (1/2 : ℝ) ∈ Icc (0 : ℝ) 1)]
  have hW : ∀ _ : Fin 1, (0 : ℝ) < 1/2 ∧ (1/2 : ℝ) < 1 := fun _ => by norm_num
  have hv := congrFun h (Quot.mk _ (Sum.inl ⟨(), w⟩))
  rw [boxMap_mk_inl_of_mem e _ () () rfl w hw] at hv
  simp only [hc] at hv
  by_cases hin : ∃ a, (fun _ : Unit => ()) a = () ∧
      ∀ i, (e'.1 a).1 i < (w i : ℝ) ∧ (w i : ℝ) < (e'.1 a).2 i
  · obtain ⟨a, ha, ha'⟩ := hin
    rw [boxMap_mk_inl_of_mem e' _ a () ha w ha'] at hv
    exact Bool.noConfusion (congrArg Sigma.fst (Sum.inl_injective (eq_of_mk_inl_eq hW hv)))
  · rw [boxMap_mk_inl_of_not_mem e' _ () w hin] at hv
    exact mk_inl_ne_base hW hv

/-- M2 killer: at `k = 1` the box map of the full box refines `(Unit, id, id)`, but not every
labelled box gives that map: the box `[0, 1/2]` sends `3/4` to the basepoint. -/
theorem isDisjointBoxMap_id_one_and_not_every :
    IsDisjointBoxMap (k := 1) (id : Unit → Unit) id id ∧
      ∃ e : DisjointBoxes 1 (id : Unit → Unit), ⇑(boxMap e id) ≠ id := by
  refine ⟨isDisjointBoxMap_fullBoxes 1 Unit, ⟨fun _ => (0, fun _ => 1/2),
    fun _ => ⟨le_rfl, fun _ => by norm_num⟩, fun _ _ => by norm_num,
    fun a a' hne _ => absurd (Subsingleton.elim a a') hne⟩, fun h => ?_⟩
  have hv := congrFun h (Quot.mk _ (Sum.inl ⟨(), fun _ => ⟨3/4, by norm_num, by norm_num⟩⟩))
  rw [boxMap_mk_inl_of_not_mem _ _ () _ ?_, id] at hv
  · exact mk_inl_ne_base (fun _ => ⟨by norm_num, by norm_num⟩) hv.symm
  · rintro ⟨a, -, ha⟩
    have h34 : (3/4 : ℝ) < 1/2 := (ha 0).2
    norm_num at h34

/-- M3 killer: the value `(t a, (v - l)/(u - l))` on the interior of `B_a`, with its orientation:
at `k = 1` with the full box `[0, 1]`, the point `1/4` goes to `1/4` (not to `3/4`). -/
theorem boxMap_fullBox_one_quarter (e : DisjointBoxes 1 (id : Unit → Unit))
    (he : e.1 = fun _ => (0, 1)) :
    boxMap e id (Quot.mk _ (Sum.inl ⟨(), fun _ => ⟨1/4, by norm_num, by norm_num⟩⟩)) =
      Quot.mk _ (Sum.inl ⟨(), fun _ => ⟨1/4, by norm_num, by norm_num⟩⟩) := by
  have hw : ∀ i : Fin 1, (e.1 ()).1 i < (1/4 : ℝ) ∧ (1/4 : ℝ) < (e.1 ()).2 i := by
    rw [he]; exact fun _ => ⟨show (0 : ℝ) < 1/4 by norm_num, show (1/4 : ℝ) < 1 by norm_num⟩
  rw [boxMap_mk_inl_of_mem e id () () rfl _ hw]
  refine congrArg (fun w' => (Quot.mk _ (Sum.inl ⟨(), w'⟩) : BoxWedge Unit 1)) (funext fun _ => ?_)
  rw [he]
  show projIcc (0 : ℝ) 1 zero_le_one ((1/4 - 0) / (1 - 0)) = _
  rw [projIcc_of_mem zero_le_one (by norm_num : ((1/4 : ℝ) - 0) / (1 - 0) ∈ Icc (0 : ℝ) 1)]
  exact Subtype.ext (by norm_num)

/-- M4 killer: at `k = 0` with `X = Y = A = Unit`, `Φ(e, A)` is the identity of the two-point
`S^0`, so it sends the non-base point to the non-base point. -/
theorem boxMap_zero_eq_id (e : DisjointBoxes 0 (id : Unit → Unit)) :
    boxMap e id = ContinuousMap.id _ := by
  ext p
  obtain ⟨q, rfl⟩ := Quot.exists_rep p
  rcases q with ⟨x, w⟩ | ⟨⟩
  · rw [boxMap_mk_inl_of_mem e id x x rfl w fun i => i.elim0, ContinuousMap.id_apply]
    exact congrArg (fun w' => (Quot.mk _ (Sum.inl ⟨x, w'⟩) : BoxWedge Unit 0))
      (funext fun i => i.elim0)
  · rfl

/-- M5 killer: at `k = 1`, `X = Y = Unit`, two disjoint boxes labelled by `Bool` give a disjoint
box map (each point of the sphere off the basepoint is hit twice), which refines no one-label
correspondence: the two box centres would both have to be the centre of the one box. -/
theorem isDisjointBoxMap_double_not_single (e : DisjointBoxes 1 (fun _ : Bool => ())) :
    (∃ (A : Type) (_ : Finite A) (s : A → Unit) (t : A → Unit),
      IsDisjointBoxMap s t ⇑(boxMap e fun _ => ())) ∧
    ¬ IsDisjointBoxMap (fun _ : Unit => ()) (fun _ : Unit => ()) ⇑(boxMap e fun _ => ()) := by
  refine ⟨⟨Bool, inferInstance, _, _, e, rfl⟩, ?_⟩
  rintro ⟨e', h⟩
  have hlu : ∀ b i, (e.1 b).1 i < (e.1 b).2 i := e.2.2.1
  have h0 : ∀ b i, 0 ≤ (e.1 b).1 i := fun b => (e.2.1 b).1
  have h1 : ∀ b i, (e.1 b).2 i ≤ 1 := fun b => (e.2.1 b).2
  let w : Bool → Fin 1 → unitInterval := fun b i => ⟨((e.1 b).1 i + (e.1 b).2 i) / 2,
    by linarith [h0 b i, hlu b i], by linarith [h1 b i, hlu b i]⟩
  have hw : ∀ b i, (e.1 b).1 i < (w b i : ℝ) ∧ (w b i : ℝ) < (e.1 b).2 i := fun b i =>
    ⟨by show _ < (_ + _) / 2; linarith [hlu b i], by show (_ + _) / 2 < _; linarith [hlu b i]⟩
  have hc : ∀ b i, projIcc (0 : ℝ) 1 zero_le_one
      (((w b i : ℝ) - (e.1 b).1 i) / ((e.1 b).2 i - (e.1 b).1 i)) =
        ⟨1/2, by norm_num, by norm_num⟩ := by
    intro b i
    have hne : (e.1 b).2 i - (e.1 b).1 i ≠ 0 := (sub_pos.2 (hlu b i)).ne'
    have hh : ((w b i : ℝ) - (e.1 b).1 i) / ((e.1 b).2 i - (e.1 b).1 i) = 1/2 := by
      show (((e.1 b).1 i + (e.1 b).2 i) / 2 - (e.1 b).1 i) / _ = _
      field_simp; ring
    rw [hh, projIcc_of_mem _ (by norm_num : (1/2 : ℝ) ∈ Icc (0 : ℝ) 1)]
  have hW : ∀ _ : Fin 1, (0 : ℝ) < 1/2 ∧ (1/2 : ℝ) < 1 := fun _ => by norm_num
  have hv : ∀ b, boxMap e' (fun _ => ()) (Quot.mk _ (Sum.inl ⟨(), w b⟩)) =
      Quot.mk _ (Sum.inl ⟨(), fun _ => ⟨1/2, by norm_num, by norm_num⟩⟩) := by
    intro b
    rw [← congrFun h, boxMap_mk_inl_of_mem e _ b () rfl (w b) (hw b)]
    simp only [hc b]
  have hl' : ∀ i, 0 < (e'.1 ()).2 i - (e'.1 ()).1 i := fun i => sub_pos.2 (e'.2.2.1 () i)
  have hx : ∀ b i, ((w b i : ℝ) - (e'.1 ()).1 i) / ((e'.1 ()).2 i - (e'.1 ()).1 i) = 1/2 := by
    intro b i
    by_cases hin : ∃ a, (fun _ : Unit => ()) a = () ∧
        ∀ i, (e'.1 a).1 i < (w b i : ℝ) ∧ (w b i : ℝ) < (e'.1 a).2 i
    · obtain ⟨⟨⟩, ha, ha'⟩ := hin
      have hb := hv b
      rw [boxMap_mk_inl_of_mem e' _ () () ha (w b) ha'] at hb
      have hs := congrFun (eq_of_heq (Sigma.mk.inj (Sum.inl_injective
        (eq_of_mk_inl_eq hW hb.symm))).2) i
      have hm : ((w b i : ℝ) - (e'.1 ()).1 i) / ((e'.1 ()).2 i - (e'.1 ()).1 i) ∈
          Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.2 (ha' i).1.le) (hl' i).le,
          (div_le_one (hl' i)).2 (by linarith [(ha' i).2])⟩
      rw [projIcc_of_mem _ hm] at hs
      exact congrArg Subtype.val hs
    · have hb := hv b
      rw [boxMap_mk_inl_of_not_mem e' _ () (w b) hin] at hb
      exact absurd hb.symm (mk_inl_ne_base hW)
  have hfe : ∀ i, (w false i : ℝ) = (w true i : ℝ) := by
    intro i
    have h2 := (hx false i).trans (hx true i).symm
    rw [div_left_inj' (hl' i).ne', sub_left_inj] at h2
    exact h2
  exact disjoint_left.1 (e.2.2.2 false true (by decide) rfl)
    (show (fun i => (w false i : ℝ)) ∈ Icc _ _ from
      ⟨fun i => (hw false i).1.le, fun i => (hw false i).2.le⟩)
    (show (fun i => (w false i : ℝ)) ∈ Icc _ _ from
      ⟨fun i => (hfe i ▸ (hw true i).1).le, fun i => (hfe i ▸ (hw true i).2).le⟩)

end CategoryTheory.BurnsideCube.Sanity
