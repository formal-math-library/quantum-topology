import Canon.CategoryTheory.Bicategory.Monoidal.Defs

universe w v u

open CategoryTheory Bicategory

namespace CategoryTheory.Bicategory

variable {B : Type u} [Bicategory.{w, v} B]

/-- An adjunction `f ⊣ g` in the wide sub-bicategory on a class `P` of 1-cells
(module `Canon.CategoryTheory.Bicategory.Monoidal.Defs`) is one of `B` between `f.1` and `g.1`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 3.1.
Catalogue: qt-def-maximal-subbicategory-on-which-all-1-cells-have-adjoints. -/
theorem DefsFurtherChecks.wideSubbicategory_adjunction_val {P : OneCellPredicate B}
    {a b : PredicateSubbicategory P} {f : a ⟶ b} {g : b ⟶ a} (h : Nonempty (f ⊣ g)) :
    Nonempty (f.1 ⊣ g.1) :=
  h.elim fun adj => ⟨⟨adj.unit, adj.counit, adj.left_triangle, adj.right_triangle⟩⟩

/-- Maximality of `B^adj` (module `Canon.CategoryTheory.Bicategory.Monoidal.Defs`): if every
1-cell of the wide sub-bicategory on a class `P` of 1-cells has a left and a right adjoint in that
sub-bicategory, then every 1-cell of `P` has a two-sided chain of adjoints in `B`, i.e. lies in
`adjointChainClass B`.
See more: Pstrągowski, On dualizable objects in monoidal bicategories, Definition 3.1.
Catalogue: qt-def-maximal-subbicategory-on-which-all-1-cells-have-adjoints. -/
theorem le_adjointChainClass (P : OneCellPredicate B)
    (hP : ∀ {a b : PredicateSubbicategory P} (f : a ⟶ b),
      (∃ g : b ⟶ a, Nonempty (g ⊣ f)) ∧ ∃ g : b ⟶ a, Nonempty (f ⊣ g))
    {a b : B} (f : a ⟶ b) (hf : P.mem f) : (adjointChainClass B).mem f := by
  let L : ∀ x y : PredicateSubbicategory P, (x ⟶ y) → (y ⟶ x) := fun _ _ e => (hP e).1.choose
  have hL : ∀ (x y : PredicateSubbicategory P) (e : x ⟶ y), Nonempty (L x y e ⊣ e) :=
    fun _ _ e => (hP e).1.choose_spec
  let R : ∀ x y : PredicateSubbicategory P, (x ⟶ y) → (y ⟶ x) := fun _ _ e => (hP e).2.choose
  have hR : ∀ (x y : PredicateSubbicategory P) (e : x ⟶ y), Nonempty (e ⊣ R x y e) :=
    fun _ _ e => (hP e).2.choose_spec
  let A : PredicateSubbicategory P := ⟨a⟩
  let C : PredicateSubbicategory P := ⟨b⟩
  let f' : A ⟶ C := ⟨f, hf⟩
  let p : ℕ → (A ⟶ C) × (C ⟶ A) := fun n =>
    Nat.rec (f', R A C f') (fun _ x => (R C A x.2, R A C (R C A x.2))) n
  let q : ℕ → (A ⟶ C) × (C ⟶ A) := fun n =>
    Nat.rec (f', L A C f') (fun _ x => (L C A x.2, L A C (L C A x.2))) n
  let s : ℤ → (A ⟶ C) := fun m => match m with
    | Int.ofNat n => (p n).1
    | Int.negSucc n => (q (n + 1)).1
  let t : ℤ → (C ⟶ A) := fun m => match m with
    | Int.ofNat 0 => L A C f'
    | Int.ofNat (n + 1) => (p n).2
    | Int.negSucc n => (q (n + 1)).2
  have ht : ∀ n : ℕ, t (Int.negSucc n + 1) = (q n).2 := by
    intro n
    cases n with
    | zero => rfl
    | succ k =>
      have e : Int.negSucc (k + 1) + 1 = Int.negSucc k := by omega
      rw [e]
  refine ⟨fun m => (s m).1, fun m => (t m).1, rfl, fun m => ?_⟩
  refine ⟨DefsFurtherChecks.wideSubbicategory_adjunction_val ?_,
    DefsFurtherChecks.wideSubbicategory_adjunction_val ?_⟩
  · match m with
    | Int.ofNat 0 => exact hL A C f'
    | Int.ofNat (n + 1) => exact hR C A (p n).2
    | Int.negSucc n => exact hL A C (q (n + 1)).1
  · match m with
    | Int.ofNat n =>
      show Nonempty ((p n).1 ⊣ (p n).2)
      cases n with
      | zero => exact hR A C f'
      | succ k => exact hR A C (p (k + 1)).1
    | Int.negSucc n =>
      rw [ht]
      cases n with
      | zero => exact hL C A (q 0).2
      | succ k => exact hL C A (q (k + 1)).2

end CategoryTheory.Bicategory
