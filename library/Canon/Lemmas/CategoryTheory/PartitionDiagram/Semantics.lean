import Canon.RepresentationTheory.Deligne.Symmetric
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Colourings of partition diagrams

A partition diagram `p : PartitionDiagram n m` is a set partition of `n` input points and `m`
output points. A *colouring* of `p` is a pair of maps `x : Fin n → X`, `y : Fin m → X` into a
set of colours that is constant on every block (`PartitionDiagram.Colours`). The colourings
determine the diagram as soon as there are two colours (`PartitionDiagram.ext_colours`), the
colourings of a composite `p.comp q` are the pairs `(x, z)` for which some colouring `y` of the
middle points makes `(x, y)` a colouring of `p` and `(y, z)` a colouring of `q`
(`PartitionDiagram.colours_comp`), and the number of such `y` is the number of colours raised to
the number `p.loops q` of blocks lost in the middle (`PartitionDiagram.card_colours_comp`).

These three facts turn identities between diagrams, and between the numbers of lost blocks, into
statements about maps between finite sets. The colourings of the identity, of a juxtaposition,
of the symmetry and of the diagrams with one more strand are listed, and no block is lost when
the colouring of the middle points is forced (`PartitionDiagram.loops_eq_zero_of_forall`).
-/

namespace Setoid

variable {α β X : Type*}

/-- The classes of `S` that contain no value of `ι`, as a subtype of the quotient. -/
abbrev AvoidingClass (S : Setoid β) (ι : α → β) : Type _ :=
  {c : Quotient S // ∀ u, Quotient.mk S u = c → u ∉ Set.range ι}

open Classical in
/-- Let `S` be an equivalence relation on `β`, `ι : α → β` a map, and `f` a function on `α`
that takes one value on any two points whose images are related. The functions on `β` that are
constant on the classes of `S` and restrict to `f` along `ι` correspond to the arbitrary
functions on the set of classes that contain no value of `ι`. -/
noncomputable def extensionEquiv (S : Setoid β) (ι : α → β) (f : α → X)
    (hf : S.comap ι ≤ Setoid.ker f) :
    {F : β → X // S ≤ Setoid.ker F ∧ F ∘ ι = f} ≃ (AvoidingClass S ι → X) where
  toFun F c := Quotient.lift F.1 (fun _ _ h => F.2.1 h) c.1
  invFun φ :=
    ⟨fun u => if h : ∃ v, S u (ι v) then f h.choose
      else φ ⟨Quotient.mk S u, fun u' hu' hv => h (by
        obtain ⟨v, rfl⟩ := hv
        exact ⟨v, Setoid.symm' S (Quotient.exact hu')⟩)⟩, by
      refine ⟨fun u u' huu' => ?_, ?_⟩
      · rw [Setoid.ker_def]
        by_cases h : ∃ v, S u (ι v)
        · have h' : ∃ v, S u' (ι v) := by
            obtain ⟨v, hv⟩ := h
            exact ⟨v, Setoid.trans' S (Setoid.symm' S huu') hv⟩
          rw [dif_pos h, dif_pos h']
          exact hf (Setoid.trans' S (Setoid.symm' S h.choose_spec)
            (Setoid.trans' S huu' h'.choose_spec))
        · have h' : ¬ ∃ v, S u' (ι v) := by
            rintro ⟨v, hv⟩
            exact h ⟨v, Setoid.trans' S huu' hv⟩
          rw [dif_neg h, dif_neg h']
          congr 2
          exact Quotient.sound huu'
      · funext v
        have h : ∃ w, S (ι v) (ι w) := ⟨v, Setoid.refl' S _⟩
        simp only [Function.comp_apply, dif_pos h]
        exact hf (Setoid.symm' S h.choose_spec)⟩
  left_inv F := by
    apply Subtype.ext
    funext u
    by_cases h : ∃ v, S u (ι v)
    · simp only [dif_pos h]
      exact (congrFun F.2.2 h.choose).symm.trans (F.2.1 h.choose_spec).symm
    · simp only [dif_neg h, Quotient.lift_mk]
  right_inv φ := by
    funext c
    obtain ⟨c, hc⟩ := c
    induction c using Quotient.inductionOn with
    | _ u =>
      have h : ¬ ∃ v, S u (ι v) := by
        rintro ⟨v, hv⟩
        exact hc (ι v) (Quotient.sound (Setoid.symm' S hv)) ⟨v, rfl⟩
      simp only [Quotient.lift_mk, dif_neg h]

end Setoid

namespace CategoryTheory.PartitionDiagram

variable {n m l : ℕ} {X : Type*}

/-- The colourings `x` of the inputs and `y` of the outputs of a partition diagram `p` that are
constant on every block of `p`. -/
def Colours (p : PartitionDiagram n m) (x : Fin n → X) (y : Fin m → X) : Prop :=
  ∀ a b, p a b → Sum.elim x y a = Sum.elim x y b

/-- A colouring is constant on the blocks of `p` exactly when `p` refines the partition of the
points into the fibres of the colouring. -/
theorem colours_iff_le_ker {p : PartitionDiagram n m} {x : Fin n → X} {y : Fin m → X} :
    p.Colours x y ↔ p ≤ Setoid.ker (Sum.elim x y) :=
  ⟨fun h _ _ hab => h _ _ hab, fun h _ _ hab => h hab⟩

/-- A colouring with one colour is constant on the blocks of every diagram. -/
theorem colours_const (p : PartitionDiagram n m) (c : X) :
    p.Colours (fun _ => c) (fun _ => c) := by
  rintro (a | a) (b | b) _ <;> rfl

/-- Finer diagrams have more colourings: if every colouring of `p` with at least two colours is
a colouring of `q`, then the blocks of `q` are contained in blocks of `p`. -/
theorem le_of_colours [Nontrivial X] {p q : PartitionDiagram n m}
    (h : ∀ (x : Fin n → X) (y : Fin m → X), p.Colours x y → q.Colours x y) : q ≤ p := by
  classical
  intro a b hab
  obtain ⟨c, d, hcd⟩ := exists_pair_ne X
  have key := h (fun i => if p a (Sum.inl i) then c else d)
    (fun j => if p a (Sum.inr j) then c else d) (by
      have : ∀ u, Sum.elim (fun i => if p a (Sum.inl i) then c else d)
          (fun j => if p a (Sum.inr j) then c else d) u = if p a u then c else d := by
        rintro (u | u) <;> rfl
      intro u v huv
      rw [this, this]
      have : p a u ↔ p a v := ⟨fun h => Setoid.trans' p h huv,
        fun h => Setoid.trans' p h (Setoid.symm' p huv)⟩
      simp only [this]) a b hab
  have this : ∀ u, Sum.elim (fun i => if p a (Sum.inl i) then c else d)
      (fun j => if p a (Sum.inr j) then c else d) u = if p a u then c else d := by
    rintro (u | u) <;> rfl
  rw [this, this, if_pos (Setoid.refl' p a)] at key
  by_contra hne
  rw [if_neg hne] at key
  exact hcd key

/-- Two partition diagrams with the same colourings, for a set of at least two colours, are
equal. -/
theorem ext_colours [Nontrivial X] {p q : PartitionDiagram n m}
    (h : ∀ (x : Fin n → X) (y : Fin m → X), p.Colours x y ↔ q.Colours x y) : p = q :=
  le_antisymm (le_of_colours fun x y => (h x y).2) (le_of_colours fun x y => (h x y).1)

/-- A colouring of the three rows of points of two stacked diagrams is constant on the classes
of the stack exactly when it colours both diagrams. -/
theorem stack_le_ker_iff {p : PartitionDiagram n m} {q : PartitionDiagram m l} {x : Fin n → X}
    {y : Fin m → X} {z : Fin l → X} :
    p.stack q ≤ Setoid.ker (Sum.elim x (Sum.elim y z)) ↔ p.Colours x y ∧ q.Colours y z := by
  constructor
  · intro h
    refine ⟨fun a b hab => ?_, fun a b hab => ?_⟩
    · have := h (Relation.EqvGen.rel _ _ (Or.inl ⟨a, b, rfl, rfl, hab⟩))
      rw [Setoid.ker_def] at this
      rcases a with a | a <;> rcases b with b | b <;> exact this
    · have := h (Relation.EqvGen.rel _ _ (Or.inr ⟨a, b, rfl, rfl, hab⟩))
      rw [Setoid.ker_def] at this
      rcases a with a | a <;> rcases b with b | b <;> exact this
  · rintro ⟨hp, hq⟩
    refine Setoid.eqvGen_le ?_
    rintro u v (⟨a, b, rfl, rfl, hab⟩ | ⟨a, b, rfl, rfl, hab⟩)
    · rw [Setoid.ker_def]
      have := hp a b hab
      rcases a with a | a <;> rcases b with b | b <;> exact this
    · rw [Setoid.ker_def]
      have := hq a b hab
      rcases a with a | a <;> rcases b with b | b <;> exact this

/-- The functions on the three rows of points of two stacked diagrams with given values `x` on
the inputs and `z` on the outputs, constant on the classes of the stack, are the colourings `y`
of the middle row for which `(x, y)` colours the first diagram and `(y, z)` the second. -/
def middleEquiv (p : PartitionDiagram n m) (q : PartitionDiagram m l) (x : Fin n → X)
    (z : Fin l → X) :
    {y : Fin m → X // p.Colours x y ∧ q.Colours y z} ≃
      {F : Fin n ⊕ Fin m ⊕ Fin l → X // p.stack q ≤ Setoid.ker F ∧
        F ∘ Sum.elim Sum.inl (Sum.inr ∘ Sum.inr) = Sum.elim x z} where
  toFun y := ⟨Sum.elim x (Sum.elim y.1 z), stack_le_ker_iff.2 y.2, by
    funext u
    rcases u with u | u <;> rfl⟩
  invFun F := ⟨fun b => F.1 (Sum.inr (Sum.inl b)), by
    have hF : F.1 = Sum.elim x (Sum.elim (fun b => F.1 (Sum.inr (Sum.inl b))) z) := by
      funext u
      rcases u with u | u | u
      · exact congrFun F.2.2 (Sum.inl u)
      · rfl
      · exact congrFun F.2.2 (Sum.inr u)
    have := F.2.1
    rw [hF] at this
    exact stack_le_ker_iff.1 this⟩
  left_inv y := rfl
  right_inv F := by
    apply Subtype.ext
    funext u
    rcases u with u | u | u
    · exact (congrFun F.2.2 (Sum.inl u)).symm
    · rfl
    · exact (congrFun F.2.2 (Sum.inr u)).symm

/-- A colouring `(x, z)` is constant on the blocks of the composite `p.comp q` exactly when some
colouring `y` of the middle points makes `(x, y)` constant on the blocks of `p` and `(y, z)`
constant on the blocks of `q`: the colourings of a composite are the composites of the
colourings, as relations. -/
theorem colours_comp [Nonempty X] {p : PartitionDiagram n m} {q : PartitionDiagram m l}
    {x : Fin n → X} {z : Fin l → X} :
    (p.comp q).Colours x z ↔ ∃ y, p.Colours x y ∧ q.Colours y z := by
  constructor
  · intro h
    have hf : (p.stack q).comap (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)) ≤
        Setoid.ker (Sum.elim x z) := colours_iff_le_ker.1 h
    obtain ⟨c⟩ := ‹Nonempty X›
    exact ⟨_, ((middleEquiv p q x z).symm
      ((Setoid.extensionEquiv (p.stack q) _ _ hf).symm fun _ => c)).2⟩
  · rintro ⟨y, hy⟩ a b hab
    have := stack_le_ker_iff.2 hy ((Setoid.comap_rel _ _ _ _).1 hab)
    rw [Setoid.ker_def] at this
    rcases a with a | a <;> rcases b with b | b <;> exact this

/-- A point of the three rows of two stacked diagrams is not an input or an output exactly when
it is a middle point. -/
theorem notMem_range_outer_iff (u : Fin n ⊕ Fin m ⊕ Fin l) :
    u ∉ Set.range (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr) : Fin n ⊕ Fin l → Fin n ⊕ Fin m ⊕ Fin l) ↔
      ∃ b, u = Sum.inr (Sum.inl b) := by
  rcases u with u | u | u
  · simp only [Set.mem_range, not_exists, reduceCtorEq, exists_false, iff_false, not_forall,
      not_not]
    exact ⟨Sum.inl u, rfl⟩
  · simp only [Set.mem_range, not_exists, Sum.inr.injEq, Sum.inl.injEq, exists_eq', iff_true]
    rintro (a | a) h <;> simp at h
  · simp only [Set.mem_range, not_exists, Sum.inr.injEq, reduceCtorEq, exists_false, iff_false,
      not_forall, not_not]
    exact ⟨Sum.inr u, rfl⟩

/-- The number of blocks lost in the middle of two stacked diagrams is the number of classes of
the stack that contain no input and no output. -/
theorem loops_eq_card_avoidingClass (p : PartitionDiagram n m) (q : PartitionDiagram m l) :
    p.loops q = Nat.card (Setoid.AvoidingClass (p.stack q)
      (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr) : Fin n ⊕ Fin l → Fin n ⊕ Fin m ⊕ Fin l)) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun _ =>
    forall_congr' fun u => imp_congr_right fun _ => (notMem_range_outer_iff u).symm)

/-- Let `(x, z)` be a colouring of the composite `p.comp q` with finitely many colours. The
number of colourings `y` of the middle points for which `(x, y)` colours `p` and `(y, z)`
colours `q` is the number of colours raised to the number `p.loops q` of blocks lost in the
middle. -/
theorem card_colours_comp [Finite X] {p : PartitionDiagram n m} {q : PartitionDiagram m l}
    {x : Fin n → X} {z : Fin l → X} (h : (p.comp q).Colours x z) :
    Nat.card {y : Fin m → X // p.Colours x y ∧ q.Colours y z} = Nat.card X ^ p.loops q := by
  rw [Nat.card_congr ((middleEquiv p q x z).trans
    (Setoid.extensionEquiv (p.stack q) _ _ (colours_iff_le_ker.1 h))), Nat.card_fun,
    loops_eq_card_avoidingClass]

/-- A colouring is constant on the blocks `{i, i'}` of the identity diagram exactly when the
inputs and the outputs carry the same colours. -/
theorem colours_identity {x y : Fin n → X} : (identity n).Colours x y ↔ x = y := by
  constructor
  · intro h
    funext i
    exact h (Sum.inl i) (Sum.inr i) rfl
  · rintro rfl a b hab
    have : ∀ u : Fin n ⊕ Fin n, Sum.elim x x u = x (Sum.elim id id u) := by
      rintro (u | u) <;> rfl
    rw [this, this]
    exact congrArg x hab

/-- A colouring is constant on the blocks of the juxtaposition `p.tensor q` exactly when its
restrictions to the points of `p` and to the points of `q` are constant on their blocks. -/
theorem colours_tensor {n₁ m₁ n₂ m₂ : ℕ} {p : PartitionDiagram n₁ m₁} {q : PartitionDiagram n₂ m₂}
    {x : Fin (n₁ + n₂) → X} {y : Fin (m₁ + m₂) → X} :
    (p.tensor q).Colours x y ↔
      p.Colours (fun i => x (Fin.castAdd n₂ i)) (fun j => y (Fin.castAdd m₂ j)) ∧
        q.Colours (fun i => x (Fin.natAdd n₁ i)) (fun j => y (Fin.natAdd m₁ j)) := by
  constructor
  · intro h
    refine ⟨fun a b hab => ?_, fun a b hab => ?_⟩
    · have := h (Sum.map (Fin.castAdd n₂) (Fin.castAdd m₂) a)
        (Sum.map (Fin.castAdd n₂) (Fin.castAdd m₂) b) (by
          change Sum.map _ _ _ = Sum.map _ _ _
          rcases a with a | a <;> rcases b with b | b <;>
            simp [Quotient.eq] <;> exact hab)
      rcases a with a | a <;> rcases b with b | b <;> exact this
    · have := h (Sum.map (Fin.natAdd n₁) (Fin.natAdd m₁) a)
        (Sum.map (Fin.natAdd n₁) (Fin.natAdd m₁) b) (by
          change Sum.map _ _ _ = Sum.map _ _ _
          rcases a with a | a <;> rcases b with b | b <;>
            simp [Quotient.eq] <;> exact hab)
      rcases a with a | a <;> rcases b with b | b <;> exact this
  · rintro ⟨hp, hq⟩ a b hab
    have key : ∀ u : Fin (n₁ + n₂) ⊕ Fin (m₁ + m₂), Sum.elim x y u =
        Sum.elim (Sum.elim (fun i => x (Fin.castAdd n₂ i)) (fun j => y (Fin.castAdd m₂ j)))
          (Sum.elim (fun i => x (Fin.natAdd n₁ i)) (fun j => y (Fin.natAdd m₁ j)))
          (Equiv.sumSumSumComm _ _ _ _
            (Sum.map finSumFinEquiv.symm finSumFinEquiv.symm u)) := by
      rintro (u | u)
      · induction u using Fin.addCases <;> simp
      · induction u using Fin.addCases <;> simp
    rw [key, key]
    have hab' : Sum.map (_root_.Quotient.mk p) (_root_.Quotient.mk q) (Equiv.sumSumSumComm _ _ _ _
          (Sum.map finSumFinEquiv.symm finSumFinEquiv.symm a)) =
        Sum.map (_root_.Quotient.mk p) (_root_.Quotient.mk q) (Equiv.sumSumSumComm _ _ _ _
          (Sum.map finSumFinEquiv.symm finSumFinEquiv.symm b)) := hab
    generalize (Equiv.sumSumSumComm _ _ _ _
      (Sum.map finSumFinEquiv.symm finSumFinEquiv.symm a)) = u at hab' ⊢
    generalize (Equiv.sumSumSumComm _ _ _ _
      (Sum.map finSumFinEquiv.symm finSumFinEquiv.symm b)) = v at hab' ⊢
    rcases u with u | u <;> rcases v with v | v
    · exact hp u v (Quotient.exact (Sum.inl.inj hab'))
    · simp at hab'
    · simp at hab'
    · exact hq u v (Quotient.exact (Sum.inr.inj hab'))

/-- A colouring is constant on the blocks of the symmetry diagram `braid n m` exactly when the
first `n` inputs carry the colours of the last `n` outputs and the last `m` inputs carry the
colours of the first `m` outputs. -/
theorem colours_braid {x : Fin (n + m) → X} {y : Fin (m + n) → X} :
    (braid n m).Colours x y ↔ (∀ i : Fin n, x (Fin.castAdd m i) = y (Fin.natAdd m i)) ∧
      ∀ j : Fin m, x (Fin.natAdd n j) = y (Fin.castAdd n j) := by
  constructor
  · intro h
    refine ⟨fun i => h (Sum.inl (Fin.castAdd m i)) (Sum.inr (Fin.natAdd m i)) ?_,
      fun j => h (Sum.inl (Fin.natAdd n j)) (Sum.inr (Fin.castAdd n j)) ?_⟩
    · change Sum.elim _ _ _ = Sum.elim _ _ _
      simp
    · change Sum.elim _ _ _ = Sum.elim _ _ _
      simp
  · rintro ⟨h₁, h₂⟩ a b hab
    have key : ∀ u : Fin (n + m) ⊕ Fin (m + n), Sum.elim x y u =
        Sum.elim (fun i => x (Fin.castAdd m i)) (fun j => x (Fin.natAdd n j))
          (Sum.elim finSumFinEquiv.symm (fun j => (finSumFinEquiv.symm j).swap) u) := by
      rintro (u | u)
      · induction u using Fin.addCases <;> simp
      · induction u using Fin.addCases with
        | left j => simp [h₂]
        | right i => simp [h₁]
    rw [key, key]
    exact congrArg _ hab

/-- A colouring is constant on the blocks of `p.whiskerLeft` (a new strand on the left of `p`)
exactly when the first input and the first output carry one colour and the colouring of the
other points is constant on the blocks of `p`. -/
theorem colours_whiskerLeft {p : PartitionDiagram n m} {x : Fin (n + 1) → X}
    {y : Fin (m + 1) → X} :
    p.whiskerLeft.Colours x y ↔
      x 0 = y 0 ∧ p.Colours (fun i => x i.succ) (fun j => y j.succ) := by
  constructor
  · intro h
    refine ⟨h (Sum.inl 0) (Sum.inr 0) (Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, rfl⟩)),
      fun a b hab => ?_⟩
    have := h _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨a, b, rfl, rfl, hab⟩))
    rcases a with a | a <;> rcases b with b | b <;> exact this
  · rintro ⟨h₀, hp⟩
    refine colours_iff_le_ker.2 (Setoid.eqvGen_le ?_)
    rintro u v (⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, hab⟩)
    · exact h₀
    · rw [Setoid.ker_def]
      have := hp a b hab
      rcases a with a | a <;> rcases b with b | b <;> exact this

/-- A colouring is constant on the blocks of `p.whiskerRight` (a new strand on the right of `p`)
exactly when the last input and the last output carry one colour and the colouring of the
other points is constant on the blocks of `p`. -/
theorem colours_whiskerRight {p : PartitionDiagram n m} {x : Fin (n + 1) → X}
    {y : Fin (m + 1) → X} :
    p.whiskerRight.Colours x y ↔ x (Fin.last n) = y (Fin.last m) ∧
      p.Colours (fun i => x i.castSucc) (fun j => y j.castSucc) := by
  constructor
  · intro h
    refine ⟨h (Sum.inl (Fin.last n)) (Sum.inr (Fin.last m))
      (Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, rfl⟩)), fun a b hab => ?_⟩
    have := h _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨a, b, rfl, rfl, hab⟩))
    rcases a with a | a <;> rcases b with b | b <;> exact this
  · rintro ⟨h₀, hp⟩
    refine colours_iff_le_ker.2 (Setoid.eqvGen_le ?_)
    rintro u v (⟨rfl, rfl⟩ | ⟨a, b, rfl, rfl, hab⟩)
    · exact h₀
    · rw [Setoid.ker_def]
      have := hp a b hab
      rcases a with a | a <;> rcases b with b | b <;> exact this

/-- A colouring is constant on the blocks of the transposition diagram `swap` exactly when each
input carries the colour of the opposite output. -/
theorem colours_swap {x y : Fin 2 → X} : swap.Colours x y ↔ x 0 = y 1 ∧ x 1 = y 0 := by
  constructor
  · intro h
    exact ⟨h (Sum.inl 0) (Sum.inr 1) rfl, h (Sum.inl 1) (Sum.inr 0) rfl⟩
  · rintro ⟨h₀, h₁⟩ a b hab
    have key : ∀ u : Fin 2 ⊕ Fin 2, Sum.elim x y u = x (Sum.elim id Fin.rev u) := by
      rintro (u | u)
      · rfl
      · fin_cases u
        · exact h₁.symm
        · exact h₀.symm
    rw [key, key]
    exact congrArg x hab

/-- No block is lost in the middle of two stacked diagrams if the only colouring of the middle
points with two colours that fits with one colour on all inputs and outputs is the colouring
with that one colour. -/
theorem loops_eq_zero_of_forall {p : PartitionDiagram n m} {q : PartitionDiagram m l}
    (h : ∀ y : Fin m → Bool, p.Colours (fun _ => true) y → q.Colours y (fun _ => true) →
      y = fun _ => true) : p.loops q = 0 := by
  have hc := card_colours_comp (X := Bool) (p := p) (q := q) (colours_const _ true)
  have : Subsingleton {y : Fin m → Bool // p.Colours (fun _ => true) y ∧
      q.Colours y (fun _ => true)} :=
    ⟨fun a b => Subtype.ext ((h a.1 a.2.1 a.2.2).trans (h b.1 b.2.1 b.2.2).symm)⟩
  have h1 : Nat.card {y : Fin m → Bool // p.Colours (fun _ => true) y ∧
      q.Colours y (fun _ => true)} = 1 := by
    apply le_antisymm (Finite.card_le_one_iff_subsingleton.2 this)
    exact Nat.card_pos_iff.2 ⟨⟨⟨fun _ => true, colours_const _ true, colours_const _ true⟩⟩,
      inferInstance⟩
  rw [h1, Nat.card_eq_fintype_card, Fintype.card_bool] at hc
  by_contra hne
  have := Nat.one_lt_two_pow hne
  omega

end CategoryTheory.PartitionDiagram
