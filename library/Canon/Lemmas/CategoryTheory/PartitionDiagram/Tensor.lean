import Canon.Lemmas.CategoryTheory.PartitionDiagram.Semantics

/-!
# Juxtaposition, symmetry and duality of partition diagrams

The identities between partition diagrams behind the symmetric monoidal structure of the
partition category, each proved by comparing colourings
(`Canon.Lemmas.CategoryTheory.PartitionDiagram.Semantics`): two diagrams with the same
colourings are equal, and no block is lost in the middle of two stacked diagrams when the
colouring of the middle points is forced.

* Juxtaposition: the interchange law `PartitionDiagram.tensor_comp_tensor` with the additivity
  of the lost blocks `PartitionDiagram.loops_tensor`, the identity
  `PartitionDiagram.identity_tensor_identity`, associativity and the units up to the renaming
  of the points (`PartitionDiagram.cast`).
* Symmetry: `PartitionDiagram.braid_comp_braid`, naturality
  `PartitionDiagram.tensor_comp_braid`, and the two hexagons.
* Duality of one strand: the two zigzag identities for the cup and the cap.
* The diagrams with one more strand on the left and on the right and the transposition are the
  juxtapositions with the identity strand and the symmetry of two strands.
* The diagrams of single points: `PartitionDiagram.bot_comp_bot` and
  `PartitionDiagram.bot_loops_bot` (every middle point is a lost block), and on one strand the
  identity is the diagram with one block, which differs from the diagram of two single points.
-/

namespace CategoryTheory.PartitionDiagram

variable {n m l n₁ m₁ l₁ n₂ m₂ l₂ n₃ m₃ : ℕ} {X : Type*}

/-- Transport of a diagram along equalities of the numbers of points. -/
@[instance_reducible]
def cast {n n' m m' : ℕ} (hn : n = n') (hm : m = m') (p : PartitionDiagram n m) :
    PartitionDiagram n' m' :=
  hn ▸ hm ▸ p

/-- The colourings of a transported diagram are the colourings of the diagram after renaming
the points along the equalities. -/
theorem colours_cast {n' m' : ℕ} (hn : n = n') (hm : m = m') {p : PartitionDiagram n m}
    {x : Fin n' → X} {y : Fin m' → X} :
    (p.cast hn hm).Colours x y ↔
      p.Colours (fun i => x (Fin.cast hn i)) (fun j => y (Fin.cast hm j)) := by
  subst hn hm
  rfl

/-- A statement about all points of `a + b` is a statement about the first `a` and about the
last `b` points. -/
theorem forall_fin_add {a b : ℕ} {P : Fin (a + b) → Prop} :
    (∀ i, P i) ↔ (∀ i, P (Fin.castAdd b i)) ∧ ∀ j, P (Fin.natAdd a j) :=
  ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun h => Fin.addCases h.1 h.2⟩

/-- Renaming along `(a + b) + c = a + (b + c)`: the first `a` points. -/
theorem cast_assoc_castAdd_castAdd {a b c : ℕ} (h : a + b + c = a + (b + c)) (i : Fin a) :
    Fin.cast h (Fin.castAdd c (Fin.castAdd b i)) = Fin.castAdd (b + c) i :=
  Fin.ext rfl

/-- Renaming along `(a + b) + c = a + (b + c)`: the middle `b` points. -/
theorem cast_assoc_castAdd_natAdd {a b c : ℕ} (h : a + b + c = a + (b + c)) (i : Fin b) :
    Fin.cast h (Fin.castAdd c (Fin.natAdd a i)) = Fin.natAdd a (Fin.castAdd c i) :=
  Fin.ext rfl

/-- Renaming along `(a + b) + c = a + (b + c)`: the last `c` points. -/
theorem cast_assoc_natAdd {a b c : ℕ} (h : a + b + c = a + (b + c)) (i : Fin c) :
    Fin.cast h (Fin.natAdd (a + b) i) = Fin.natAdd a (Fin.natAdd b i) :=
  Fin.ext (Nat.add_assoc a b i)

/-- Renaming along `a + (b + c) = (a + b) + c`: the first `a` points. -/
theorem cast_assoc_symm_castAdd {a b c : ℕ} (h : a + (b + c) = a + b + c) (i : Fin a) :
    Fin.cast h (Fin.castAdd (b + c) i) = Fin.castAdd c (Fin.castAdd b i) :=
  Fin.ext rfl

/-- Renaming along `a + (b + c) = (a + b) + c`: the middle `b` points. -/
theorem cast_assoc_symm_natAdd_castAdd {a b c : ℕ} (h : a + (b + c) = a + b + c) (i : Fin b) :
    Fin.cast h (Fin.natAdd a (Fin.castAdd c i)) = Fin.castAdd c (Fin.natAdd a i) :=
  Fin.ext rfl

/-- Renaming along `a + (b + c) = (a + b) + c`: the last `c` points. -/
theorem cast_assoc_symm_natAdd_natAdd {a b c : ℕ} (h : a + (b + c) = a + b + c) (i : Fin c) :
    Fin.cast h (Fin.natAdd a (Fin.natAdd b i)) = Fin.natAdd (a + b) i :=
  Fin.ext (Nat.add_assoc a b i).symm

/-- Renaming along `0 + a = a`. -/
theorem cast_zero_add_natAdd {a : ℕ} (h : 0 + a = a) (i : Fin a) :
    Fin.cast h (Fin.natAdd 0 i) = i :=
  Fin.ext (Nat.zero_add i)

/-- The number of colourings with two colours of the middle points of two stacked diagrams that
fit with one colour on all inputs and outputs is two to the number of blocks lost in the
middle. -/
theorem two_pow_loops (p : PartitionDiagram n m) (q : PartitionDiagram m l) :
    2 ^ p.loops q = Nat.card {y : Fin m → Bool // p.Colours (fun _ => true) y ∧
      q.Colours y (fun _ => true)} := by
  rw [card_colours_comp (colours_const _ true), Nat.card_eq_fintype_card, Fintype.card_bool]

/-! ### Tensor product -/

/-- The interchange law: stacking two juxtapositions is juxtaposing the two stacks. -/
theorem tensor_comp_tensor (p₁ : PartitionDiagram n₁ m₁) (p₂ : PartitionDiagram n₂ m₂)
    (q₁ : PartitionDiagram m₁ l₁) (q₂ : PartitionDiagram m₂ l₂) :
    (p₁.tensor p₂).comp (q₁.tensor q₂) = (p₁.comp q₁).tensor (p₂.comp q₂) := by
  refine ext_colours (X := Bool) fun x z => ?_
  simp only [colours_comp, colours_tensor]
  constructor
  · rintro ⟨y, ⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨⟨_, h₁, h₃⟩, ⟨_, h₂, h₄⟩⟩
  · rintro ⟨⟨y₁, h₁, h₃⟩, ⟨y₂, h₂, h₄⟩⟩
    refine ⟨Fin.append y₁ y₂, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simpa

/-- The blocks lost in the middle of two stacked juxtapositions are those lost in the two
stacks. -/
theorem loops_tensor (p₁ : PartitionDiagram n₁ m₁) (p₂ : PartitionDiagram n₂ m₂)
    (q₁ : PartitionDiagram m₁ l₁) (q₂ : PartitionDiagram m₂ l₂) :
    (p₁.tensor p₂).loops (q₁.tensor q₂) = p₁.loops q₁ + p₂.loops q₂ := by
  apply Nat.pow_right_injective (le_refl 2)
  simp only
  rw [pow_add, two_pow_loops, two_pow_loops, two_pow_loops, ← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun y => (⟨fun j => y.1 (Fin.castAdd m₂ j), ?_⟩, ⟨fun j => y.1 (Fin.natAdd m₁ j), ?_⟩)
      invFun := fun y => ⟨Fin.append y.1.1 y.2.1, ?_⟩
      left_inv := fun y => Subtype.ext (Fin.append_castAdd_natAdd (f := y.1))
      right_inv := fun y => by
        ext j <;> simp }
  · have := y.2
    simp only [colours_tensor] at this
    exact ⟨this.1.1, this.2.1⟩
  · have := y.2
    simp only [colours_tensor] at this
    exact ⟨this.1.2, this.2.2⟩
  · simp only [colours_tensor]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simpa using y.1.2.1
    · simpa using y.2.2.1
    · simpa using y.1.2.2
    · simpa using y.2.2.2

/-- The juxtaposition of two identity diagrams is the identity diagram. -/
theorem identity_tensor_identity (n m : ℕ) :
    (identity n).tensor (identity m) = identity (n + m) := by
  refine ext_colours (X := Bool) fun x y => ?_
  simp only [colours_tensor, colours_identity, funext_iff, forall_fin_add (a := n)]

/-- Juxtaposition is associative, up to the renaming of the points along
`(a + b) + c = a + (b + c)`. -/
theorem tensor_assoc (p : PartitionDiagram n₁ m₁) (q : PartitionDiagram n₂ m₂)
    (r : PartitionDiagram n₃ m₃) :
    ((p.tensor q).tensor r).cast (Nat.add_assoc n₁ n₂ n₃) (Nat.add_assoc m₁ m₂ m₃) =
      p.tensor (q.tensor r) := by
  refine ext_colours (X := Bool) fun x y => ?_
  simp only [colours_cast, colours_tensor, cast_assoc_castAdd_castAdd, cast_assoc_castAdd_natAdd,
    cast_assoc_natAdd, and_assoc]

/-- The empty diagram is a left unit of the juxtaposition, up to the renaming of the points
along `0 + a = a`. -/
theorem identity_zero_tensor (p : PartitionDiagram n m) :
    ((identity 0).tensor p).cast (Nat.zero_add n) (Nat.zero_add m) = p := by
  refine ext_colours (X := Bool) fun x y => ?_
  simp only [colours_cast, colours_tensor, cast_zero_add_natAdd, colours_identity]
  exact and_iff_right (funext fun i => i.elim0)

/-- The empty diagram is a right unit of the juxtaposition. -/
theorem tensor_identity_zero (p : PartitionDiagram n m) : p.tensor (identity 0) = p := by
  refine ext_colours (X := Bool) fun x y => ?_
  simp only [colours_tensor, colours_identity]
  exact and_iff_left (funext fun i => i.elim0)

/-! ### Symmetry -/

/-- The symmetry is an involution: crossing two groups of strands twice is the identity. -/
theorem braid_comp_braid (n m : ℕ) : (braid n m).comp (braid m n) = identity (n + m) := by
  refine ext_colours (X := Bool) fun x z => ?_
  simp only [colours_comp, colours_braid, colours_identity, funext_iff, forall_fin_add (a := n)]
  constructor
  · rintro ⟨y, ⟨h₁, h₂⟩, h₃, h₄⟩
    exact ⟨fun i => (h₁ i).trans (h₄ i), fun j => (h₂ j).trans (h₃ j)⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨Fin.append (fun j => x (Fin.natAdd n j)) (fun i => x (Fin.castAdd m i)), by simp,
      by simpa using ⟨h₂, h₁⟩⟩

/-- The colouring of the outputs of the symmetry with one colour on the inputs has that
colour. -/
theorem eq_of_colours_braid_const {y : Fin (m + n) → X} {c : X}
    (h : (braid n m).Colours (fun _ => c) y) : y = fun _ => c := by
  rw [colours_braid] at h
  funext j
  induction j using Fin.addCases with
  | left j => exact (h.2 j).symm
  | right i => exact (h.1 i).symm

/-- The colouring of the inputs of the symmetry with one colour on the outputs has that
colour. -/
theorem eq_of_colours_const_braid {x : Fin (n + m) → X} {c : X}
    (h : (braid n m).Colours x (fun _ => c)) : x = fun _ => c := by
  rw [colours_braid] at h
  funext j
  induction j using Fin.addCases with
  | left i => exact h.1 i
  | right j => exact h.2 j

/-- No block is lost between the symmetry and its inverse. -/
theorem braid_loops_braid (n m : ℕ) : (braid n m).loops (braid m n) = 0 :=
  loops_eq_zero_of_forall fun _ h _ => eq_of_colours_braid_const h

/-- The symmetry is natural: juxtaposing two diagrams and then crossing the outputs is crossing
the inputs and then juxtaposing the diagrams in the other order. -/
theorem tensor_comp_braid (p : PartitionDiagram n₁ m₁) (q : PartitionDiagram n₂ m₂) :
    (p.tensor q).comp (braid m₁ m₂) = (braid n₁ n₂).comp (q.tensor p) := by
  refine ext_colours (X := Bool) fun x z => ?_
  simp only [colours_comp, colours_braid, colours_tensor]
  constructor
  · rintro ⟨y, ⟨hp, hq⟩, h₁, h₂⟩
    refine ⟨Fin.append (fun j => x (Fin.natAdd n₁ j)) (fun i => x (Fin.castAdd n₂ i)), by simp,
      ?_, ?_⟩
    · have : (fun j => y (Fin.natAdd m₁ j)) = fun j => z (Fin.castAdd m₁ j) := funext h₂
      simpa [this] using hq
    · have : (fun j => y (Fin.castAdd m₂ j)) = fun j => z (Fin.natAdd m₂ j) := funext h₁
      simpa [this] using hp
  · rintro ⟨y, ⟨h₁, h₂⟩, hq, hp⟩
    refine ⟨Fin.append (fun j => z (Fin.natAdd m₂ j)) (fun i => z (Fin.castAdd m₁ i)), ⟨?_, ?_⟩,
      by simp⟩
    · have : (fun i => x (Fin.castAdd n₂ i)) = fun i => y (Fin.natAdd n₂ i) := funext h₁
      simpa [this] using hp
    · have : (fun i => x (Fin.natAdd n₁ i)) = fun i => y (Fin.castAdd n₁ i) := funext h₂
      simpa [this] using hq

/-- No block is lost between a juxtaposition and the symmetry. -/
theorem tensor_loops_braid (p : PartitionDiagram n₁ m₁) (q : PartitionDiagram n₂ m₂) :
    (p.tensor q).loops (braid m₁ m₂) = 0 :=
  loops_eq_zero_of_forall fun _ _ h => eq_of_colours_const_braid h

/-- No block is lost between the symmetry and a juxtaposition. -/
theorem braid_loops_tensor (p : PartitionDiagram n₁ m₁) (q : PartitionDiagram n₂ m₂) :
    (braid n₁ n₂).loops (q.tensor p) = 0 :=
  loops_eq_zero_of_forall fun _ h _ => eq_of_colours_braid_const h

/-- Forward hexagon: crossing `a` strands over `b + c` strands is crossing them over the `b`
strands and then over the `c` strands. -/
theorem braid_tensor_comp_tensor_braid (a b c : ℕ) :
    (((braid a b).tensor (identity c)).cast rfl (Nat.add_assoc b a c)).comp
        ((identity b).tensor (braid a c)) =
      (braid a (b + c)).cast (Nat.add_assoc a b c).symm (Nat.add_assoc b c a) := by
  refine ext_colours (X := Bool) fun x z => ?_
  simp only [colours_comp, colours_cast, colours_tensor, colours_braid, colours_identity,
    funext_iff, forall_fin_add (a := b) (b := c), Fin.cast_eq_self, cast_assoc_castAdd_castAdd,
    cast_assoc_castAdd_natAdd, cast_assoc_natAdd, cast_assoc_symm_castAdd,
    cast_assoc_symm_natAdd_castAdd, cast_assoc_symm_natAdd_natAdd]
  constructor
  · rintro ⟨y, ⟨⟨h₁, h₂⟩, h₃⟩, h₄, h₅, h₆⟩
    exact ⟨fun i => (h₁ i).trans (h₅ i), fun j => (h₂ j).trans (h₄ j),
      fun k => (h₃ k).trans (h₆ k)⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨Fin.append (fun j => x (Fin.castAdd c (Fin.natAdd a j)))
      (Fin.append (fun i => x (Fin.castAdd c (Fin.castAdd b i)))
        (fun k => x (Fin.natAdd (a + b) k))), by simp, by simpa using ⟨h₂, h₁, h₃⟩⟩

/-- The only colouring of the middle points between the two steps of the forward hexagon that
fits with one colour outside has that colour: no block is lost. -/
theorem braid_tensor_loops_tensor_braid (a b c : ℕ) :
    (((braid a b).tensor (identity c)).cast rfl (Nat.add_assoc b a c)).loops
        ((identity b).tensor (braid a c)) = 0 := by
  refine loops_eq_zero_of_forall fun y h _ => ?_
  simp only [colours_cast, colours_tensor, colours_braid, colours_identity, funext_iff,
    cast_assoc_castAdd_castAdd, cast_assoc_castAdd_natAdd, cast_assoc_natAdd] at h
  funext j
  induction j using Fin.addCases with
  | left j => exact (h.1.2 j).symm
  | right j =>
    induction j using Fin.addCases with
    | left i => exact (h.1.1 i).symm
    | right k => exact (h.2 k).symm

/-- Reverse hexagon: crossing `a + b` strands over `c` strands is crossing the `b` strands and
then the `a` strands over them. -/
theorem tensor_braid_comp_braid_tensor (a b c : ℕ) :
    (((identity a).tensor (braid b c)).cast rfl (Nat.add_assoc a c b).symm).comp
        ((braid a c).tensor (identity b)) =
      (braid (a + b) c).cast (Nat.add_assoc a b c) (Nat.add_assoc c a b).symm := by
  refine ext_colours (X := Bool) fun x z => ?_
  simp only [colours_comp, colours_cast, colours_tensor, colours_braid, colours_identity,
    funext_iff, forall_fin_add (a := a) (b := b), Fin.cast_eq_self, cast_assoc_castAdd_castAdd,
    cast_assoc_castAdd_natAdd, cast_assoc_natAdd, cast_assoc_symm_castAdd,
    cast_assoc_symm_natAdd_castAdd, cast_assoc_symm_natAdd_natAdd]
  constructor
  · rintro ⟨y, ⟨h₁, h₂, h₃⟩, ⟨h₄, h₅⟩, h₆⟩
    exact ⟨⟨fun i => (h₁ i).trans (h₄ i), fun j => (h₂ j).trans (h₆ j)⟩,
      fun k => (h₃ k).trans (h₅ k)⟩
  · rintro ⟨⟨h₁, h₂⟩, h₃⟩
    exact ⟨Fin.append (Fin.append (fun i => x (Fin.castAdd (b + c) i))
      (fun k => x (Fin.natAdd a (Fin.natAdd b k)))) (fun j => x (Fin.natAdd a (Fin.castAdd c j))),
      by simp, by simpa using ⟨⟨h₁, h₃⟩, h₂⟩⟩

/-- The only colouring of the middle points between the two steps of the reverse hexagon that
fits with one colour outside has that colour: no block is lost. -/
theorem tensor_braid_loops_braid_tensor (a b c : ℕ) :
    (((identity a).tensor (braid b c)).cast rfl (Nat.add_assoc a c b).symm).loops
        ((braid a c).tensor (identity b)) = 0 := by
  refine loops_eq_zero_of_forall fun y h _ => ?_
  simp only [colours_cast, colours_tensor, colours_braid, colours_identity, funext_iff,
    cast_assoc_symm_castAdd, cast_assoc_symm_natAdd_castAdd,
    cast_assoc_symm_natAdd_natAdd] at h
  funext j
  induction j using Fin.addCases with
  | left j =>
    induction j using Fin.addCases with
    | left i => exact (h.1 i).symm
    | right k => exact (h.2.2 k).symm
  | right j => exact (h.2.1 j).symm

/-! ### Duality of the generating object -/

/-- A colouring of a diagram without inputs whose outputs form one block has one colour. -/
theorem colours_top_zero_left {x : Fin 0 → X} {y : Fin m → X} :
    (⊤ : PartitionDiagram 0 m).Colours x y ↔ ∀ i j, y i = y j :=
  ⟨fun h i j => h (Sum.inr i) (Sum.inr j) trivial, fun h a b _ => by
    rcases a with a | a
    · exact a.elim0
    · rcases b with b | b
      · exact b.elim0
      · exact h a b⟩

/-- A colouring of a diagram without outputs whose inputs form one block has one colour. -/
theorem colours_top_zero_right {x : Fin n → X} {y : Fin 0 → X} :
    (⊤ : PartitionDiagram n 0).Colours x y ↔ ∀ i j, x i = x j :=
  ⟨fun h i j => h (Sum.inl i) (Sum.inl j) trivial, fun h a b _ => by
    rcases a with a | a
    · rcases b with b | b
      · exact h a b
      · exact b.elim0
    · exact a.elim0⟩

/-- First zigzag: a strand next to a cup, followed by a cap next to a strand, is a strand. -/
theorem tensor_top_comp_top_tensor :
    (((identity 1).tensor (⊤ : PartitionDiagram 0 (1 + 1))).cast rfl
        (Nat.add_assoc 1 1 1).symm).comp ((⊤ : PartitionDiagram (1 + 1) 0).tensor (identity 1)) =
      (identity 1).cast rfl (Nat.zero_add 1).symm := by
  refine ext_colours (X := Bool) fun x z => ?_
  simp only [colours_comp, colours_cast, colours_tensor, colours_identity, colours_top_zero_left,
    colours_top_zero_right, funext_iff, forall_fin_add (a := 1) (b := 1), Fin.forall_fin_one,
    Fin.cast_eq_self, true_and, and_true]
  constructor
  · rintro ⟨y, ⟨h₁, h₂, -⟩, ⟨h₃, -⟩, h₄⟩
    exact h₁.trans (h₃.trans (h₂.trans h₄))
  · intro h
    exact ⟨fun _ => x 0, ⟨rfl, rfl, rfl⟩, ⟨rfl, rfl⟩, h⟩

/-- No block is lost in the first zigzag. -/
theorem tensor_top_loops_top_tensor :
    (((identity 1).tensor (⊤ : PartitionDiagram 0 (1 + 1))).cast rfl
        (Nat.add_assoc 1 1 1).symm).loops ((⊤ : PartitionDiagram (1 + 1) 0).tensor (identity 1)) =
      0 := by
  refine loops_eq_zero_of_forall fun y h h' => ?_
  simp only [colours_cast, colours_tensor, colours_identity, colours_top_zero_left,
    colours_top_zero_right, funext_iff, forall_fin_add (a := 1) (b := 1), Fin.forall_fin_one,
    Fin.cast_eq_self, true_and, and_true] at h h'
  obtain ⟨h₁, h₂, -⟩ := h
  obtain ⟨⟨h₃, -⟩, h₄⟩ := h'
  have h0 : y 0 = true := h₁.symm
  have h1 : y 1 = true := h₃.symm.trans h0
  have h2 : y 2 = true := h₄
  funext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

/-- Second zigzag: a cup next to a strand, followed by a strand next to a cap, is a strand. -/
theorem top_tensor_comp_tensor_top :
    (((⊤ : PartitionDiagram 0 (1 + 1)).tensor (identity 1)).cast rfl (Nat.add_assoc 1 1 1)).comp
        ((identity 1).tensor (⊤ : PartitionDiagram (1 + 1) 0)) =
      (identity 1).cast (Nat.zero_add 1).symm rfl := by
  refine ext_colours (X := Bool) fun x z => ?_
  simp only [colours_comp, colours_cast, colours_tensor, colours_identity, colours_top_zero_left,
    colours_top_zero_right, funext_iff, forall_fin_add (a := 1) (b := 1), Fin.forall_fin_one,
    Fin.cast_eq_self, true_and, and_true]
  constructor
  · rintro ⟨y, ⟨⟨h₁, -⟩, h₂⟩, h₃, h₄, -⟩
    exact h₂.trans (h₄.symm.trans (h₁.symm.trans h₃))
  · intro h
    exact ⟨fun _ => x 0, ⟨⟨rfl, rfl⟩, rfl⟩, h, rfl, rfl⟩

/-- No block is lost in the second zigzag. -/
theorem top_tensor_loops_tensor_top :
    (((⊤ : PartitionDiagram 0 (1 + 1)).tensor (identity 1)).cast rfl (Nat.add_assoc 1 1 1)).loops
        ((identity 1).tensor (⊤ : PartitionDiagram (1 + 1) 0)) = 0 := by
  refine loops_eq_zero_of_forall fun y h h' => ?_
  simp only [colours_cast, colours_tensor, colours_identity, colours_top_zero_left,
    colours_top_zero_right, funext_iff, forall_fin_add (a := 1) (b := 1), Fin.forall_fin_one,
    Fin.cast_eq_self, true_and, and_true] at h h'
  obtain ⟨⟨h₁, -⟩, h₂⟩ := h
  obtain ⟨h₃, -, -⟩ := h'
  have h0 : y 0 = true := h₃
  have h1 : y 1 = true := h₁.symm.trans h0
  have h2 : y 2 = true := h₂.symm
  funext j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2

/-! ### The diagrams named by `DeligneCategory` -/

/-- Renaming along `1 + a = a + 1`: the first point. -/
theorem cast_add_comm_castAdd {a : ℕ} (h : 1 + a = a + 1) (i : Fin 1) :
    Fin.cast h (Fin.castAdd a i) = 0 :=
  Fin.ext (by simp)

/-- Renaming along `1 + a = a + 1`: the other points. -/
theorem cast_add_comm_natAdd {a : ℕ} (h : 1 + a = a + 1) (i : Fin a) :
    Fin.cast h (Fin.natAdd 1 i) = i.succ :=
  Fin.ext (Nat.add_comm 1 i)

/-- A strand on the left of a diagram: the juxtaposition with the identity strand, up to the
renaming of the points along `1 + a = a + 1`. -/
theorem identity_one_tensor (p : PartitionDiagram n m) :
    ((identity 1).tensor p).cast (Nat.add_comm 1 n) (Nat.add_comm 1 m) = p.whiskerLeft := by
  refine ext_colours (X := Bool) fun x y => ?_
  simp only [colours_cast, colours_tensor, colours_identity, colours_whiskerLeft, funext_iff,
    Fin.forall_fin_one, cast_add_comm_castAdd, cast_add_comm_natAdd]

/-- A strand on the right of a diagram: the juxtaposition with the identity strand. -/
theorem tensor_identity_one (p : PartitionDiagram n m) :
    p.tensor (identity 1) = p.whiskerRight := by
  refine ext_colours (X := Bool) fun x y => ?_
  simp only [colours_tensor, colours_identity, colours_whiskerRight, funext_iff,
    Fin.forall_fin_one]
  exact and_comm

/-- The symmetry of two strands is the transposition diagram. -/
theorem braid_one_one : braid 1 1 = swap := by
  refine ext_colours (X := Bool) fun x y => ?_
  simp only [colours_braid, colours_swap, Fin.forall_fin_one]
  exact Iff.rfl

/-! ### The diagrams without a block of two points -/

/-- Every colouring is constant on the blocks of the diagram `⊥`, all of whose blocks are single
points. -/
theorem colours_bot (x : Fin n → X) (y : Fin m → X) : (⊥ : PartitionDiagram n m).Colours x y := by
  intro a b hab
  rw [show a = b from hab]

/-- Stacking two diagrams of single points gives the diagram of single points. -/
theorem bot_comp_bot (n m l : ℕ) :
    (⊥ : PartitionDiagram n m).comp (⊥ : PartitionDiagram m l) = ⊥ := by
  refine ext_colours (X := Bool) fun x z => ?_
  simp only [colours_comp, colours_bot, and_self, exists_const]

/-- Every middle point of two stacked diagrams of single points is a lost block. -/
theorem bot_loops_bot (n m l : ℕ) :
    (⊥ : PartitionDiagram n m).loops (⊥ : PartitionDiagram m l) = m := by
  apply Nat.pow_right_injective (le_refl 2)
  simp only
  rw [two_pow_loops, Nat.card_congr (Equiv.subtypeUnivEquiv fun y =>
    ⟨colours_bot _ y, colours_bot y _⟩), Nat.card_fun, Nat.card_eq_fintype_card,
    Fintype.card_bool, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- On one strand the identity diagram is the diagram with one block. -/
theorem identity_one_eq_top : identity 1 = ⊤ :=
  Setoid.ext fun _ _ => ⟨fun _ => trivial, fun _ => Subsingleton.elim (α := Fin 1) _ _⟩

/-- On one strand the diagram of two single points is not the diagram with one block. -/
theorem bot_ne_top_one : (⊥ : PartitionDiagram 1 1) ≠ ⊤ := by
  intro h
  have : (⊥ : PartitionDiagram 1 1) (Sum.inl 0) (Sum.inr 0) := by
    rw [h]
    trivial
  exact Sum.inl_ne_inr this

end CategoryTheory.PartitionDiagram
