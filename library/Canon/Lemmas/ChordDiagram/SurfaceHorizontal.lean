import Canon.ChordDiagram.SurfaceHorizontal

/-!
# Basic lemmas on the algebra of horizontal chord diagrams over a surface

The defining relations of `ChordDiagram.SurfaceHorizontalAlgebra k p` between its generators
`loop k p g` and `chord k p i j h a`, an induction principle, the algebra maps out of it (`lift`),
and the fact that two algebra maps that agree on the generators are equal.
-/

namespace ChordDiagram.SurfaceHorizontalAlgebra

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {k : Type*} [CommRing k] {p : Fin n → X}

variable (k p) in
/-- The quotient map from the free algebra on the letters onto `A_n(Σ)`. -/
noncomputable def mk : FreeAlgebra k (SurfaceLetter p) →ₐ[k] SurfaceHorizontalAlgebra k p :=
  RingQuot.mkAlgHom k (Rel k p)

variable (k p) in
/-- The quotient map from the free algebra on the letters onto the algebra of horizontal chord
diagrams is surjective. -/
theorem mk_surjective : Function.Surjective (mk k p) :=
  RingQuot.mkAlgHom_surjective k (Rel k p)

/-- Two elements of the free algebra on the letters that are related by a defining relation have the
same image under the quotient map. -/
theorem mk_eq_of_rel {a b : FreeAlgebra k (SurfaceLetter p)} (h : Rel k p a b) :
    mk k p a = mk k p b :=
  RingQuot.mkAlgHom_rel k h

/-- The quotient map sends the free letter of a family `g` of loops to the generator `loop k p g`.
-/
theorem mk_freeLoop (g : ∀ i, Path.Homotopic.Quotient (p i) (p i)) :
    mk k p (freeLoop k p g) = loop k p g :=
  rfl

/-- The quotient map sends the free letter of a chord between two different strands `i` and `j` with
label `a` to the generator `chord k p i j hij a`. -/
theorem mk_freeChord (i j : Fin n) (hij : i ≠ j) (a : Path.Homotopic.Quotient (p i) (p j)) :
    mk k p (freeChord k p i j hij a) = chord k p i j hij a :=
  rfl

variable (k p) in
/-- The family of constant loops is the unit. -/
theorem loop_refl : loop k p (fun i => Path.Homotopic.Quotient.refl (p i)) = 1 := by
  rw [← mk_freeLoop, mk_eq_of_rel (Or.inl ⟨rfl, rfl⟩), map_one]

variable (k) in
/-- Families of loops multiply by concatenation, the first factor being run first. -/
theorem loop_mul_loop (g h : ∀ i, Path.Homotopic.Quotient (p i) (p i)) :
    loop k p g * loop k p h = loop k p fun i => (g i).trans (h i) := by
  rw [← mk_freeLoop, ← mk_freeLoop, ← map_mul,
    mk_eq_of_rel (Or.inr (Or.inl ⟨g, h, rfl, rfl⟩)), mk_freeLoop]

variable (k) in
/-- A chord symbol does not depend on the direction in which its path is run. -/
theorem chord_symm (i j : Fin n) (hij : i ≠ j) (a : Path.Homotopic.Quotient (p i) (p j)) :
    chord k p i j hij a = chord k p j i hij.symm a.symm := by
  rw [← mk_freeChord, mk_eq_of_rel (Or.inr (Or.inr (Or.inl ⟨i, j, hij, a, rfl, rfl⟩))),
    mk_freeChord]

variable (k) in
/-- Conjugation of a chord symbol by a family of loops. -/
theorem loop_mul_chord_mul_loop (g : ∀ i, Path.Homotopic.Quotient (p i) (p i)) (i j : Fin n)
    (hij : i ≠ j) (a : Path.Homotopic.Quotient (p i) (p j)) :
    loop k p g * chord k p i j hij a * loop k p (fun i => (g i).symm) =
      chord k p i j hij (((g i).trans a).trans (g j).symm) := by
  rw [← mk_freeLoop, ← mk_freeLoop, ← mk_freeChord, ← map_mul, ← map_mul,
    mk_eq_of_rel (Or.inr (Or.inr (Or.inr (Or.inl ⟨g, i, j, hij, a, rfl, rfl⟩)))), mk_freeChord]

variable (k) in
/-- Two chord symbols on four distinct strings commute. -/
theorem chord_mul_chord_of_disjoint (i j l m : Fin n) (hij : i ≠ j) (hlm : l ≠ m)
    (a : Path.Homotopic.Quotient (p i) (p j)) (b : Path.Homotopic.Quotient (p l) (p m))
    (hil : i ≠ l) (him : i ≠ m) (hjl : j ≠ l) (hjm : j ≠ m) :
    chord k p i j hij a * chord k p l m hlm b = chord k p l m hlm b * chord k p i j hij a := by
  rw [← mk_freeChord, ← mk_freeChord, ← map_mul,
    mk_eq_of_rel (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨i, j, l, m, hij, hlm, a, b, hil, him, hjl, hjm, rfl, rfl⟩))))), map_mul]

variable (k) in
/-- The four-term relation. -/
theorem chord_mul_add (i j l : Fin n) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (a : Path.Homotopic.Quotient (p i) (p j)) (b : Path.Homotopic.Quotient (p j) (p l)) :
    chord k p i j hij a * (chord k p i l hil (a.trans b) + chord k p j l hjl b) =
      (chord k p i l hil (a.trans b) + chord k p j l hjl b) * chord k p i j hij a := by
  rw [← mk_freeChord, ← mk_freeChord, ← mk_freeChord, ← map_add, ← map_mul,
    mk_eq_of_rel (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨i, j, l, hij, hil, hjl, a, b, rfl, rfl⟩))))), map_mul, map_add]

variable (k) in
/-- A family of loops followed by the family of the reversed loops is the unit. -/
theorem loop_mul_loop_symm (g : ∀ i, Path.Homotopic.Quotient (p i) (p i)) :
    loop k p g * loop k p (fun i => (g i).symm) = 1 := by
  rw [loop_mul_loop, ← loop_refl k p]
  congr 1
  funext i
  exact Path.Homotopic.Quotient.trans_symm _

variable (k) in
/-- The family of the reversed loops followed by the family itself is the unit. -/
theorem loop_symm_mul_loop (g : ∀ i, Path.Homotopic.Quotient (p i) (p i)) :
    loop k p (fun i => (g i).symm) * loop k p g = 1 := by
  rw [loop_mul_loop, ← loop_refl k p]
  congr 1
  funext i
  exact Path.Homotopic.Quotient.symm_trans _

variable (k) in
/-- A family of loops passes through a chord symbol, changing its label. -/
theorem loop_mul_chord (g : ∀ i, Path.Homotopic.Quotient (p i) (p i)) (i j : Fin n)
    (hij : i ≠ j) (a : Path.Homotopic.Quotient (p i) (p j)) :
    loop k p g * chord k p i j hij a =
      chord k p i j hij (((g i).trans a).trans (g j).symm) * loop k p g := by
  rw [← loop_mul_chord_mul_loop, mul_assoc, loop_symm_mul_loop, mul_one]

/-- Induction principle: a property that holds for the scalars, the families of loops and the
chord symbols and is preserved by sums and products holds for all of `A_n(Σ)`. -/
theorem induction_on {C : SurfaceHorizontalAlgebra k p → Prop} (x : SurfaceHorizontalAlgebra k p)
    (algebraMap : ∀ r : k, C (algebraMap k _ r)) (loop : ∀ g, C (loop k p g))
    (chord : ∀ i j hij a, C (chord k p i j hij a))
    (add : ∀ a b, C a → C b → C (a + b)) (mul : ∀ a b, C a → C b → C (a * b)) : C x := by
  obtain ⟨y, rfl⟩ := mk_surjective k p x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes]
    exact algebraMap r
  | grade1 s =>
    rcases s with g | ⟨i, j, a, hij⟩
    · exact loop g
    · exact chord i j hij a
  | add a b ha hb =>
    rw [map_add]
    exact add _ _ ha hb
  | mul a b ha hb =>
    rw [map_mul]
    exact mul _ _ ha hb

section lift

variable {B : Type*} [Semiring B] [Algebra k B]

/-- The algebra map out of `A_n(Σ)` that sends the family `g` of loops to `fL g` and the chord
symbol `t_ij^a` to `fT i j _ a`, for two families in a `k`-algebra that satisfy the defining
relations. -/
noncomputable def lift (fL : (∀ i, Path.Homotopic.Quotient (p i) (p i)) → B)
    (fT : ∀ i j : Fin n, i ≠ j → Path.Homotopic.Quotient (p i) (p j) → B)
    (h_one : fL (fun i => Path.Homotopic.Quotient.refl (p i)) = 1)
    (h_mul : ∀ g h, fL g * fL h = fL fun i => (g i).trans (h i))
    (h_symm : ∀ i j hij a, fT i j hij a = fT j i hij.symm a.symm)
    (h_conj : ∀ g i j hij a, fL g * fT i j hij a * fL (fun i => (g i).symm) =
      fT i j hij (((g i).trans a).trans (g j).symm))
    (h_comm : ∀ i j l m hij hlm a b, i ≠ l → i ≠ m → j ≠ l → j ≠ m →
      fT i j hij a * fT l m hlm b = fT l m hlm b * fT i j hij a)
    (h_4T : ∀ i j l hij hil hjl a b,
      fT i j hij a * (fT i l hil (a.trans b) + fT j l hjl b) =
        (fT i l hil (a.trans b) + fT j l hjl b) * fT i j hij a) :
    SurfaceHorizontalAlgebra k p →ₐ[k] B :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k
    (Sum.elim fL fun s => fT s.1 s.2.1 s.2.2.2 s.2.2.1), by
    rintro x y (⟨rfl, rfl⟩ | ⟨g, h, rfl, rfl⟩ | ⟨i, j, hij, a, rfl, rfl⟩ |
      ⟨g, i, j, hij, a, rfl, rfl⟩ | ⟨i, j, l, m, hij, hlm, a, b, h1, h2, h3, h4, rfl, rfl⟩ |
      ⟨i, j, l, hij, hil, hjl, a, b, rfl, rfl⟩)
    · simpa [freeLoop] using h_one
    · simpa [freeLoop] using h_mul g h
    · simpa [freeChord] using h_symm i j hij a
    · simpa [freeLoop, freeChord] using h_conj g i j hij a
    · simpa [freeChord] using h_comm i j l m hij hlm a b h1 h2 h3 h4
    · simpa [freeChord] using h_4T i j l hij hil hjl a b⟩

/-- The algebra map `lift` out of the algebra of horizontal chord diagrams takes the generator `loop
k p g` to the prescribed value `fL g`. -/
@[simp]
theorem lift_loop (fL : (∀ i, Path.Homotopic.Quotient (p i) (p i)) → B)
    (fT : ∀ i j : Fin n, i ≠ j → Path.Homotopic.Quotient (p i) (p j) → B)
    (h_one) (h_mul) (h_symm) (h_conj) (h_comm) (h_4T)
    (g : ∀ i, Path.Homotopic.Quotient (p i) (p i)) :
    lift (k := k) fL fT h_one h_mul h_symm h_conj h_comm h_4T (loop k p g) = fL g :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k (FreeAlgebra.lift k _) _ _).trans
    (FreeAlgebra.lift_ι_apply _ _)

/-- The algebra map `lift` out of the algebra of horizontal chord diagrams takes the generator
`chord k p i j hij a` to the prescribed value `fT i j hij a`. -/
@[simp]
theorem lift_chord (fL : (∀ i, Path.Homotopic.Quotient (p i) (p i)) → B)
    (fT : ∀ i j : Fin n, i ≠ j → Path.Homotopic.Quotient (p i) (p j) → B)
    (h_one) (h_mul) (h_symm) (h_conj) (h_comm) (h_4T)
    (i j : Fin n) (hij : i ≠ j) (a : Path.Homotopic.Quotient (p i) (p j)) :
    lift (k := k) fL fT h_one h_mul h_symm h_conj h_comm h_4T (chord k p i j hij a) =
      fT i j hij a :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k (FreeAlgebra.lift k _) _ _).trans
    (FreeAlgebra.lift_ι_apply _ _)

/-- Two algebra maps out of `A_n(Σ)` that agree on the families of loops and on the chord
symbols are equal. -/
theorem algHom_ext {f f' : SurfaceHorizontalAlgebra k p →ₐ[k] B}
    (hL : ∀ g, f (loop k p g) = f' (loop k p g))
    (hT : ∀ i j hij a, f (chord k p i j hij a) = f' (chord k p i j hij a)) : f = f' := by
  refine AlgHom.ext fun x => ?_
  obtain ⟨y, rfl⟩ := mk_surjective k p x
  have : f.comp (mk k p) = f'.comp (mk k p) := by
    refine FreeAlgebra.hom_ext (funext fun s => ?_)
    rcases s with g | ⟨i, j, a, hij⟩
    · exact hL g
    · exact hT i j hij a
  exact AlgHom.congr_fun this y

end lift

end ChordDiagram.SurfaceHorizontalAlgebra
