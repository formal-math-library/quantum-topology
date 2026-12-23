import Canon.Lemmas.ComplementaryLemmas.Spectral.SubsetGrid.FullyFaithful

/-!
# Commutative algebras of types with functions and subsets

In the category of types with functions and subsets, the product of a commutative algebra is the
diagonal, and all of its subsets are everything.

## Main results

* `ComplementaryLemmas.SubsetGrid.fn_eq_fn_rho`
* `ComplementaryLemmas.SubsetGrid.sub_eq_true`
-/

noncomputable section

open CategoryTheory Opposite MonoidalCategory Simplicial SSet Limits
open scoped CategoryTheory.Prod

namespace ComplementaryLemmas

namespace SubsetGrid

variable {n : FinBasedSet.Skel}

section

variable {k l m : FinBasedSet.Skel} {X : Fin k → Fin n → Type} {Y : Fin l → Fin n → Type}
  {Z : Fin m → Fin n → Type}

/-- A map of grids over the identity of the columns. -/
def ofFn (r : k ⟶ l) (fn : ∀ i i', val r i = some i' → ∀ j, Y i' j → X i j)
    (sub : ∀ i j, Y i j → Prop) : (⟨k, n, X⟩ : SubsetGrid) ⟶ ⟨l, n, Y⟩ :=
  ⟨r, 𝟙 n, fun i i' hi j z => fn i i' hi j (z j rfl), fun i j z => sub i j (z j rfl)⟩

/-- Every map of grids over the identity of the columns is given by functions and subsets. -/
theorem exists_eq_ofFn (f : (⟨k, n, X⟩ : SubsetGrid) ⟶ ⟨l, n, Y⟩) (r : k ⟶ l) (hr : f.row = r)
    (hc : f.col = 𝟙 n) : ∃ fn sub, f = ofFn r fn sub := by
  obtain ⟨r', c, fn, sub⟩ := f
  obtain rfl : r' = r := hr
  obtain rfl : c = 𝟙 n := hc
  have h {i : Fin l} {j : Fin n} (z : ∀ j' : Fin n, val (𝟙 n) j' = some j → Y i j') :
      z = fun j' hj' => (Option.some_injective _ hj').symm ▸ z j rfl := by
    funext j' hj'
    obtain rfl : j' = j := Option.some_injective _ hj'
    rfl
  refine ⟨fun i i' hi j y => fn i i' hi j fun j' hj' => (Option.some_injective _ hj').symm ▸ y,
    fun i j y => sub i j fun j' hj' => (Option.some_injective _ hj').symm ▸ y,
    Hom.ext' rfl rfl (fun i i' hi j z => congrArg (fn i i' hi j) (h z)) fun i j z =>
      iff_of_eq (congrArg (sub i j) (h z))⟩

/-- The functions of a composite. -/
theorem fn_eq_of_comp {r : k ⟶ l} {fn : ∀ i i', val r i = some i' → ∀ j, Y i' j → X i j}
    {sub : ∀ i j, Y i j → Prop} {r' : l ⟶ m}
    {fn' : ∀ i i', val r' i = some i' → ∀ j, Z i' j → Y i j} {sub' : ∀ i j, Z i j → Prop}
    {r'' : k ⟶ m} {fn'' : ∀ i i', val r'' i = some i' → ∀ j, Z i' j → X i j}
    {sub'' : ∀ i j, Z i j → Prop} (h : ofFn r'' fn'' sub'' = ofFn r fn sub ≫ ofFn r' fn' sub')
    {i : Fin k} {i' : Fin l} {i'' : Fin m} (hi : val r i = some i') (hi' : val r' i' = some i'')
    (hi'' : val r'' i = some i'') (j : Fin n) (z : Z i'' j) :
    fn'' i i'' hi'' j z = fn i i' hi j (fn' i' i'' hi' j z) :=
  (Hom.congr_fn h i i'' hi'' j fun _ hj' => (Option.some_injective _ hj').symm ▸ z).trans
    (Hom.comp_fn (ofFn r fn sub) (ofFn r' fn' sub') hi hi' j _)

/-- The subsets of a composite. -/
theorem sub_iff_of_comp {r : k ⟶ l} {fn : ∀ i i', val r i = some i' → ∀ j, Y i' j → X i j}
    {sub : ∀ i j, Y i j → Prop} {r' : l ⟶ m}
    {fn' : ∀ i i', val r' i = some i' → ∀ j, Z i' j → Y i j} {sub' : ∀ i j, Z i j → Prop}
    {r'' : k ⟶ m} {fn'' : ∀ i i', val r'' i = some i' → ∀ j, Z i' j → X i j}
    {sub'' : ∀ i j, Z i j → Prop} (h : ofFn r'' fn'' sub'' = ofFn r fn sub ≫ ofFn r' fn' sub')
    (i'' : Fin m) (j : Fin n) (z : Z i'' j) : sub'' i'' j z ↔
      sub' i'' j z ∧ ∀ i' (hi' : val r' i' = some i''), sub i' j (fn' i' i'' hi' j z) := by
  refine (Hom.congr_sub h i'' j fun _ hj' => (Option.some_injective _ hj').symm ▸ z).trans
    (and_congr_left' ⟨fun h => h j rfl, fun h j' hj' => ?_⟩)
  obtain rfl : j' = j := Option.some_injective _ hj'
  exact h

end

/-- The based map from one point to a point. -/
def incl {m : FinBasedSet.Skel} (i : Fin m) : (show FinBasedSet.Skel from (1 : ℕ)) ⟶ m :=
  InducedCategory.homMk (ObjectProperty.homMk ⟨fun x => x.map fun _ => i, rfl⟩)

theorem incl_comp {m : FinBasedSet.Skel} {i : Fin m} {f : m ⟶ (show FinBasedSet.Skel from (1 : ℕ))}
    (h : val f i = some (0 : Fin 1)) : incl i ≫ f = 𝟙 _ := by
  refine InducedCategory.hom_ext (ObjectProperty.hom_ext _ (Pointed.Hom.ext (funext fun x => ?_)))
  rcases x with _ | x
  · exact f.hom.hom.map_point
  · exact h.trans (congrArg some (Subsingleton.elim (α := Fin 1) _ _))

variable {ty : ∀ m : FinBasedSet.Skel, Fin m → Fin n → Type}
  {fn : ∀ {l m : FinBasedSet.Skel} (f : l ⟶ m) (i : Fin l) (i' : Fin m), val f i = some i' →
    ∀ j, ty m i' j → ty l i j}
  {sub : ∀ {l m : FinBasedSet.Skel} (_ : l ⟶ m) (i : Fin m) (j : Fin n), ty m i j → Prop}
  (hid : ∀ m, ofFn (𝟙 m) (fn (𝟙 m)) (sub (𝟙 m)) = 𝟙 (⟨m, n, ty m⟩ : SubsetGrid))
  (hcomp : ∀ {k l m : FinBasedSet.Skel} (f : k ⟶ l) (g : l ⟶ m),
    ofFn (f ≫ g) (fn (f ≫ g)) (sub (f ≫ g)) = ofFn f (fn f) (sub f) ≫ ofFn g (fn g) (sub g))
  (hsurj : ∀ {m : FinBasedSet.Skel} (i : Fin m) (j : Fin n),
    Function.Surjective (fn (FinBasedSet.rho m i) i (0 : Fin 1) (val_rho i) j))

include hid in
theorem fn_eq_self {m : FinBasedSet.Skel} {f : m ⟶ m} (hf : f = 𝟙 m) (i : Fin m)
    (hi : val f i = some i) (j : Fin n) (x : ty m i j) : fn f i i hi j x = x := by
  subst hf
  exact Hom.congr_fn (hid m) i i rfl j fun _ hj' => (Option.some_injective _ hj').symm ▸ x

include hid hcomp in
/-- The unit law: a factor followed by a product is the identity. -/
theorem fn_incl {m : FinBasedSet.Skel} (f : m ⟶ (show FinBasedSet.Skel from (1 : ℕ))) (i : Fin m)
    (hi : val f i = some (0 : Fin 1)) (j : Fin n) (x : ty (1 : ℕ) (0 : Fin 1) j) :
    fn (incl i) (0 : Fin 1) i rfl j (fn f i (0 : Fin 1) hi j x) = x :=
  (fn_eq_of_comp (hcomp (incl i) f) rfl hi (val_comp _ _ rfl hi) j x).symm.trans
    (fn_eq_self hid (incl_comp hi) _ _ j x)

include hid hcomp hsurj in
/-- The product of the algebra is the diagonal. -/
theorem fn_eq_fn_rho {m : FinBasedSet.Skel} (f : m ⟶ (show FinBasedSet.Skel from (1 : ℕ)))
    (i : Fin m) (hi : val f i = some (0 : Fin 1)) (j : Fin n) (x : ty (1 : ℕ) (0 : Fin 1) j) :
    fn f i (0 : Fin 1) hi j x = fn (FinBasedSet.rho m i) i (0 : Fin 1) (val_rho i) j x := by
  obtain ⟨y, hy⟩ := hsurj i j (fn f i (0 : Fin 1) hi j x)
  have h := congrArg (fn (incl i) (0 : Fin 1) i rfl j) hy
  rw [fn_incl hid hcomp, fn_incl hid hcomp] at h
  rw [← hy, h]

include hid hcomp hsurj in
/-- The functions of the algebra do not depend on the map of rows. -/
theorem fn_fn_rho {l m : FinBasedSet.Skel} (f : l ⟶ m) {i : Fin l} {i' : Fin m}
    (hi : val f i = some i') (j : Fin n) (x : ty (1 : ℕ) (0 : Fin 1) j) :
    fn f i i' hi j (fn (FinBasedSet.rho m i') i' (0 : Fin 1) (val_rho i') j x) =
      fn (FinBasedSet.rho l i) i (0 : Fin 1) (val_rho i) j x :=
  (fn_eq_of_comp (hcomp f _) hi (val_rho i') (val_comp _ _ hi (val_rho i')) j x).symm.trans
    (fn_eq_fn_rho hid hcomp hsurj _ i _ j x)

include hid in
theorem sub_of_eq {m : FinBasedSet.Skel} {f : m ⟶ m} (hf : f = 𝟙 m) (i : Fin m) (j : Fin n)
    (x : ty m i j) : sub f i j x := by
  subst hf
  exact (Hom.congr_sub (hid m) i j fun _ hj' => (Option.some_injective _ hj').symm ▸ x).2 trivial

include hid hcomp in
/-- The subset of a product of one or more factors is everything. -/
theorem sub_of_val {m : FinBasedSet.Skel} (f : m ⟶ (show FinBasedSet.Skel from (1 : ℕ)))
    (i : Fin m) (hi : val f i = some (0 : Fin 1)) (j : Fin n) (x : ty (1 : ℕ) (0 : Fin 1) j) :
    sub f (0 : Fin 1) j x :=
  ((sub_iff_of_comp (hcomp (incl i) f) (0 : Fin 1) j x).1 (sub_of_eq hid (incl_comp hi) _ j x)).1

/-- The constant based map. -/
def null (l m : FinBasedSet.Skel) : l ⟶ m :=
  InducedCategory.homMk (ObjectProperty.homMk ⟨fun _ => none, rfl⟩)

theorem eq_null {l m : FinBasedSet.Skel} {f : l ⟶ m} (h : ∀ i, val f i = none) : f = null l m := by
  refine InducedCategory.hom_ext (ObjectProperty.hom_ext _ (Pointed.Hom.ext (funext fun x => ?_)))
  rcases x with _ | x
  · exact f.hom.hom.map_point
  · exact h x

include hid hcomp hsurj in
/-- The subset of the unit is everything. -/
theorem sub_null (j : Fin n) (x : ty (1 : ℕ) (0 : Fin 1) j) :
    sub (null (1 : ℕ) (1 : ℕ)) (0 : Fin 1) j x := by
  have h0 : val (FinBasedSet.fold 2) (0 : Fin 2) = some (0 : Fin 1) := rfl
  have h1 : val (FinBasedSet.fold 2) (1 : Fin 2) = some (0 : Fin 1) := rfl
  have h2 := ((sub_iff_of_comp (hcomp (incl (m := (2 : ℕ)) (0 : Fin 2)) (FinBasedSet.fold 2))
    (0 : Fin 1) j x).1 (sub_of_eq hid (incl_comp h0) _ j x)).2 (1 : Fin 2) h1
  have h3 : incl (m := (2 : ℕ)) (0 : Fin 2) ≫ FinBasedSet.rho 2 1 = null (1 : ℕ) (1 : ℕ) :=
    eq_null fun i => rfl
  rw [← h3]
  refine (sub_iff_of_comp (hcomp _ _) (0 : Fin 1) j x).2
    ⟨sub_of_val hid hcomp _ (1 : Fin 2) rfl j x, fun i hi => ?_⟩
  obtain rfl : i = (1 : Fin 2) := by_contra fun h => Option.some_ne_none (0 : Fin 1)
    (hi.symm.trans ((TypeFamily.rho_apply (1 : Fin 2) i).trans (if_neg h)))
  rw [fn_eq_fn_rho hid hcomp hsurj] at h2
  exact h2

include hid hcomp hsurj in
/-- All subsets of the algebra are everything. -/
theorem sub_eq_true {l m : FinBasedSet.Skel} (f : l ⟶ m) (i : Fin m) (j : Fin n) (y : ty m i j) :
    sub f i j y := by
  have key (f : l ⟶ (show FinBasedSet.Skel from (1 : ℕ))) (x : ty (1 : ℕ) (0 : Fin 1) j) :
      sub f (0 : Fin 1) j x := by
    by_cases h : ∃ i, val f i = some (0 : Fin 1)
    · obtain ⟨i, hi⟩ := h
      exact sub_of_val hid hcomp f i hi j x
    · have hf : f = null l (1 : ℕ) := eq_null fun i => Option.eq_none_iff_forall_ne_some.2
        fun k hk => h ⟨i, hk.trans (congrArg some (Subsingleton.elim (α := Fin 1) k 0))⟩
      rw [← show f ≫ null (1 : ℕ) (1 : ℕ) = f from (eq_null fun _ => rfl).trans hf.symm]
      exact (sub_iff_of_comp (hcomp f _) (0 : Fin 1) j x).2 ⟨sub_null hid hcomp hsurj j x,
        fun _ h => absurd h (Option.some_ne_none _).symm⟩
  obtain ⟨x, rfl⟩ := hsurj i j y
  exact ((sub_iff_of_comp (hcomp f (FinBasedSet.rho m i)) (0 : Fin 1) j x).1 (key _ x)).2 i
    (val_rho i)

end SubsetGrid

end ComplementaryLemmas

end
