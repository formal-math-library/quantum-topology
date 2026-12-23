import Canon.Lemmas.ComplementaryLemmas.Spectral.SubsetGrid.Diagonal

/-!
# Every commutative algebra is a family of types

In the category of types with functions and subsets every commutative algebra is a type with its
diagonal. So the commutative algebras are the finite families of types.

## Main results

* `ComplementaryLemmas.SubsetGrid.exists_iso_constantAlgebra`
-/

noncomputable section

open CategoryTheory Opposite MonoidalCategory Simplicial SSet Limits
open scoped CategoryTheory.Prod

namespace ComplementaryLemmas

namespace SubsetGrid

variable {n : FinBasedSet.Skel}

theorem eq_of_val_rho {m : FinBasedSet.Skel} {i k : Fin m} {k' : Fin 1}
    (h : val (FinBasedSet.rho m i) k = some k') : k = i :=
  by_contra fun h' => Option.some_ne_none k'
    (h.symm.trans ((TypeFamily.rho_apply i k).trans (if_neg h')))

/-- The functions of a coCartesian map over `ρⁱ` are surjective. -/
theorem surjective_of_isCocartesianEdge {m : FinBasedSet.Skel} (i : Fin m)
    {X : Fin m → Fin n → Type} {Y : Fin 1 → Fin n → Type}
    {fn : ∀ k k', val (FinBasedSet.rho m i) k = some k' → ∀ j, Y k' j → X k j}
    {sub : ∀ i j, Y i j → Prop}
    (h : IsCocartesianEdge presentation (ComposableArrows.mk₁ (ofFn (FinBasedSet.rho m i) fn sub)))
    (j : Fin n) : Function.Surjective (fn i (0 : Fin 1) (val_rho i) j) := by
  intro x
  let g : (⟨m, n, X⟩ : SubsetGrid) ⟶ ⟨(1 : ℕ), n, fun _ => X i⟩ :=
    ofFn (FinBasedSet.rho m i) (fun _ _ hk _ y => (eq_of_val_rho hk).symm ▸ y) fun _ _ _ => True
  obtain ⟨k, ⟨h1, h2⟩, -⟩ := (isCocartesianEdge_overPairs_iff proj _).1 h g (𝟙 _)
    (Category.comp_id _)
  obtain ⟨k, l, rfl⟩ := exists_eq_ofFn k (𝟙 _) (congrArg Prod.fst h1)
    (congrArg (fun p => p.2.unop) h1)
  exact ⟨_, (fn_eq_of_comp h2.symm (val_rho i) rfl (val_rho i) j x).symm⟩

/-- A composite of maps whose subsets are everything. -/
theorem ofFn_eq_comp {k l m : FinBasedSet.Skel} {X : Fin k → Fin n → Type}
    {Y : Fin l → Fin n → Type} {Z : Fin m → Fin n → Type} {r : k ⟶ l}
    {fn : ∀ i i', val r i = some i' → ∀ j, Y i' j → X i j} {sub : ∀ i j, Y i j → Prop} {r' : l ⟶ m}
    {fn' : ∀ i i', val r' i = some i' → ∀ j, Z i' j → Y i j} {sub' : ∀ i j, Z i j → Prop}
    {r'' : k ⟶ m} {fn'' : ∀ i i', val r'' i = some i' → ∀ j, Z i' j → X i j}
    {sub'' : ∀ i j, Z i j → Prop} (hr : r'' = r ≫ r')
    (hfn : ∀ i i' i'' (hi : val r i = some i') (hi' : val r' i' = some i'') hi'' j z,
      fn'' i i'' hi'' j z = fn i i' hi j (fn' i' i'' hi' j z))
    (hsub'' : ∀ i j z, sub'' i j z) (hsub' : ∀ i j z, sub' i j z) (hsub : ∀ i j z, sub i j z) :
    ofFn r'' fn'' sub'' = ofFn r fn sub ≫ ofFn r' fn' sub' := by
  subst hr
  refine Hom.ext' rfl (Category.comp_id _).symm (fun i i'' hi j z => ?_) fun i j z =>
    ⟨fun _ => ⟨fun _ _ => hsub' _ _ _, fun _ _ => hsub _ _ _⟩, fun _ => hsub'' _ _ _⟩
  obtain ⟨i', h, h'⟩ := exists_of_val_comp hi
  exact (hfn i i' i'' h h' hi j _).trans
    (Hom.comp_fn (ofFn r fn sub) (ofFn r' fn' sub') h h' j z).symm

theorem constantMap_id {l m : FinBasedSet.Skel} (f : l ⟶ m) (A : TypeFamily) :
    constantMap f (𝟙 A) = ofFn (n := A.n) (X := fun _ => A.ty) (Y := fun _ => A.ty) f
      (fun _ _ _ _ x => x) fun _ _ _ => True :=
  rfl

/-- Every commutative algebra is a family of types with the diagonal as product. -/
theorem exists_iso_constantAlgebra (S : ColumnAlgebra proj) : ∃ (A : TypeFamily)
    (e : constantAlgebra.obj A ≅ S), (ColumnAlgebra.proj proj).IsHomLift (𝟙 (op S.n)) e.hom := by
  obtain ⟨n, ⟨obj, map, hid, hcomp⟩, lift, inert⟩ := S
  have hobj (m : FinBasedSet.Skel) : ∃ ty : Fin m → Fin n → Type, obj m = ⟨m, n, ty⟩ := by
    have h := @IsHomLift.domain_eq _ _ _ _ proj _ _ _ _ _ _ (lift (𝟙 m))
    change proj.obj (obj m) = (m, op n) at h
    generalize obj m = x at h
    obtain ⟨m', n', ty⟩ := x
    obtain rfl : m' = m := congrArg Prod.fst h
    obtain rfl : n' = n := congrArg (fun p => p.2.unop) h
    exact ⟨ty, rfl⟩
  choose ty hty using hobj
  obtain rfl : obj = fun m => ⟨m, n, ty m⟩ := funext hty
  have hmap {l m : FinBasedSet.Skel} (f : l ⟶ m) : ∃ fn sub, map f = ofFn f fn sub := by
    have h := (@IsHomLift.eq_of_isHomLift _ _ _ _ proj _ _ _ _ (lift f)).symm
    exact exists_eq_ofFn (map f) f (congrArg Prod.fst h) (congrArg (fun p => p.2.unop) h)
  choose fn sub h using @hmap
  have hid' (m : FinBasedSet.Skel) : ofFn (𝟙 m) (fn (𝟙 m)) (sub (𝟙 m)) =
      𝟙 (⟨m, n, ty m⟩ : SubsetGrid) := (h _).symm.trans (hid m)
  have hcomp' {k l m : FinBasedSet.Skel} (f : k ⟶ l) (g : l ⟶ m) :
      ofFn (f ≫ g) (fn (f ≫ g)) (sub (f ≫ g)) = ofFn f (fn f) (sub f) ≫ ofFn g (fn g) (sub g) := by
    rw [← h, ← h, ← h]
    exact hcomp f g
  have hsurj {m : FinBasedSet.Skel} (i : Fin m) (j : Fin n) :
      Function.Surjective (fn (FinBasedSet.rho m i) i (0 : Fin 1) (val_rho i) j) := by
    have h1 := inert (FinBasedSet.rho m i) (TypeFamily.isInert_rho i)
    change IsCocartesianEdge presentation (ComposableArrows.mk₁ (map _)) at h1
    rw [h] at h1
    exact surjective_of_isCocartesianEdge i h1 j
  let A : TypeFamily := ⟨n, fun j => ty (1 : ℕ) (0 : Fin 1) j⟩
  let p (m : FinBasedSet.Skel) : (⟨m, n, ty m⟩ : SubsetGrid) ⟶ rows m A :=
    ofFn (𝟙 m) (fun i _ _ j x => fn (FinBasedSet.rho m i) i (0 : Fin 1) (val_rho i) j x)
      fun _ _ _ => True
  let q (m : FinBasedSet.Skel) : rows m A ⟶ (⟨m, n, ty m⟩ : SubsetGrid) :=
    ofFn (𝟙 m) (fun _ i _ j x => fn (incl i) (0 : Fin 1) i rfl j x) fun _ _ _ => True
  have hpq (m : FinBasedSet.Skel) : p m ≫ q m = 𝟙 _ := by
    refine Eq.trans (ofFn_eq_comp (Category.comp_id _).symm (fun i i' i'' hi hi' hi'' j y => ?_)
      (fun i j y => sub_eq_true hid' hcomp' hsurj (𝟙 m) i j y) (fun _ _ _ => trivial)
      fun _ _ _ => trivial).symm (hid' m)
    obtain rfl : i = i' := Option.some_injective _ hi
    obtain rfl : i = i'' := Option.some_injective _ hi'
    obtain ⟨x, rfl⟩ := hsurj i j y
    rw [fn_incl hid' hcomp', fn_eq_self hid' rfl]
  have hqp (m : FinBasedSet.Skel) : q m ≫ p m = 𝟙 _ := by
    refine Eq.trans (ofFn_eq_comp (Category.comp_id _).symm (fun i i' i'' hi hi' hi'' j y => ?_)
      (fun _ _ _ => trivial) (fun _ _ _ => trivial) fun _ _ _ => trivial).symm
      ((constantMap_id (𝟙 m) A).symm.trans (constant.map_id (m, A)))
    exact (fn_incl hid' hcomp' _ i' (val_rho i') j y).symm
  have hp {l m : FinBasedSet.Skel} (f : l ⟶ m) : map f ≫ p m = p l ≫ constantMap f (𝟙 A) := by
    rw [h, constantMap_id]
    refine (ofFn_eq_comp (fn'' := fun i _ _ j x => fn (FinBasedSet.rho l i) i (0 : Fin 1)
      (val_rho i) j x) (sub'' := fun _ _ _ => True) (Category.comp_id _).symm
      (fun i i' i'' hi hi' hi'' j y => (fn_fn_rho hid' hcomp' hsurj f hi j y).symm)
      (fun _ _ _ => trivial) (fun _ _ _ => trivial)
      fun i j y => sub_eq_true hid' hcomp' hsurj f i j y).symm.trans (ofFn_eq_comp
        (Category.id_comp _).symm (fun i i' i'' hi hi' hi'' j y => ?_) (fun _ _ _ => trivial)
        (fun _ _ _ => trivial) fun _ _ _ => trivial)
    rfl
  let S : ColumnAlgebra proj := ⟨n, ⟨fun m => ⟨m, n, ty m⟩, map, hid, hcomp⟩, lift, inert⟩
  let e : S.toFunctor ≅ (constantAlgebra.obj A).toFunctor :=
    NatIso.ofComponents (fun m => ⟨p m, q m, hpq m, hqp m⟩) hp
  let φ : constantAlgebra.obj A ⟶ S := ⟨𝟙 n, e.inv, fun m => .map (q m)⟩
  exact ⟨A, ⟨φ, ⟨𝟙 n, e.hom, fun m => .map (p m)⟩, ColumnAlgebra.Hom.ext (Category.comp_id _)
    e.inv_hom_id, ColumnAlgebra.Hom.ext (Category.comp_id _) e.hom_inv_id⟩, .map φ⟩

end SubsetGrid

end ComplementaryLemmas

end
