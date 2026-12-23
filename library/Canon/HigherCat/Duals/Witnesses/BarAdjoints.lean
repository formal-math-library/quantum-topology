import Canon.HigherCat.Duals.Witnesses.PicardSpace
import Canon.Lemmas.HigherCat.BarSpace
import Canon.Lemmas.HigherCat.Discrete

/-!
# Adjoints for the morphisms of the highest dimension of the bar construction

The (k+1)-fold bar construction of a commutative monoid `A` is a (k+1)-uple simplicial space
with discrete levels. Its morphisms of the highest dimension `k + 1` are the elements of `A`,
composed by addition, and the morphisms between them are paths in a discrete space, so only
identities. An adjoint of such a morphism is therefore an inverse: the bar construction admits
adjoints for its (k+1)-morphisms exactly when every element of `A` has an inverse.

## Main definitions and results

* `HigherCat.cellIndexFunctor_succ_self`: the multi-index of the morphisms of the highest
  dimension is `(1, …, 1, a)`.
* `HigherCat.topCells X`, `HigherCat.cellsIsoTopCells X`: the bisimplicial space of the
  morphisms of the highest dimension of `X`, constant in its second direction.
* `HigherCat.barTop k A`: the simplicial set of the chains of morphisms of the highest
  dimension of the bar construction; `HigherCat.barChain c a`: the chain with given labels.
* `HigherCat.exists_add_eq_zero_of_admitsAdjoints_bar`: adjoints give inverses.
* `HigherCat.admitsAdjoints_bar_of_forall_exists_add_eq_zero`: inverses give adjoints.
* `HigherCat.admitsAdjoints_bar_iff`: the two together.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-! ### The morphisms of the highest dimension -/

/-- With `N + 1` indices, the multi-index `(1, …, 1, a, b, 0, …, 0)` of the morphisms of
dimension `N + 1` is `(1, …, 1, a)`: the simplex `a` at the last place of the multi-index with
all entries `1`, and no place for `b`. -/
theorem cellIndexFunctor_succ_self (N : ℕ) :
    cellIndexFunctor (N + 1) (N + 1) =
      CategoryTheory.Prod.fst _ _ ⋙ sliceFunctor (Fin.last N) fun _ => ⦋1⦌ := by
  apply Functor.pi_ext
  intro j
  show (if (j : ℕ) + 1 < N + 1 then (Functor.const _).obj ⦋1⦌
    else if (j : ℕ) + 1 = N + 1 then CategoryTheory.Prod.fst _ _
    else if (j : ℕ) = N + 1 then CategoryTheory.Prod.snd _ _
    else (Functor.const _).obj ⦋0⦌) =
    CategoryTheory.Prod.fst _ _ ⋙
      (if j = Fin.last N then 𝟭 SimplexCategory else (Functor.const SimplexCategory).obj ⦋1⦌)
  by_cases hj : j = Fin.last N
  · subst hj
    rw [if_neg (by simp), if_pos (by simp), if_pos rfl]
    rfl
  · have hlt : (j : ℕ) < N := by
      have h1 := j.isLt
      have h2 : (j : ℕ) ≠ N := fun h => hj (Fin.ext (by simpa using h))
      omega
    rw [if_pos (by omega), if_neg hj]
    rfl

/-- The bisimplicial space whose level `(a, b)` is the level `(1, …, 1, a)` of an
(N+1)-uple simplicial space `X`, for every `b`. -/
abbrev topCells {N : ℕ} (X : NUpleSimplicialSpace.{u} (N + 1)) :
    SimplicialObject (SimplicialObject SSet.{u}) :=
  Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙
    (CategoryTheory.Prod.fst _ _ ⋙ sliceFunctor (Fin.last N) fun _ => ⦋1⦌).op ⋙ X)

/-- The bisimplicial space of the morphisms of the highest dimension `N + 1` of an (N+1)-uple
simplicial space and of the morphisms between them has the level `(1, …, 1, a)` at `(a, b)`. -/
noncomputable def cellsIsoTopCells {N : ℕ} (X : NUpleSimplicialSpace.{u} (N + 1)) :
    X.cells (N + 1) ≅ topCells X :=
  eqToIso (congrArg
    (fun F : SimplexCategory × SimplexCategory ⥤ (Fin (N + 1) → SimplexCategory) =>
      Functor.curry.obj ((prodOpEquiv SimplexCategory).inverse ⋙ F.op ⋙ X))
    (cellIndexFunctor_succ_self N))

/-- The bisimplicial space of the morphisms of the highest dimension is constant in its second
direction: all the maps of that direction are isomorphisms. -/
theorem hasConstantRows_topCells {N : ℕ} (X : NUpleSimplicialSpace.{u} (N + 1)) :
    HasConstantRows (topCells X) := by
  intro a b b' g
  exact inferInstanceAs (IsIso (X.map ((sliceFunctor (Fin.last N) fun _ => ⦋1⦌).map
    (𝟙 a.unop)).op))

/-! ### Chains of morphisms of the highest dimension of the bar construction -/

section Chain

variable {k : ℕ} {A : Type u} [AddCommMonoid A]

/-- The simplicial set of the chains of morphisms of the highest dimension of the (k+1)-fold
bar construction of `A`: its slice in the last direction, with a single cell in every other
direction. Its `a`-simplices are the multi-simplices of shape `(1, …, 1, a)`. -/
abbrev barTop (k : ℕ) (A : Type u) [AddCommMonoid A] : SimplexCategoryᵒᵖ ⥤ Type u :=
  (sliceFunctor (Fin.last k) fun _ => ⦋1⦌).op ⋙ barSet (k + 1) A

/-- The grid of shape `(1, …, 1, a)` has a single cell in every direction but the last. -/
theorem barTop_len_of_ne (a : ℕ) {j : Fin (k + 1)} (hj : j ≠ Fin.last k) :
    (((sliceFunctor (Fin.last k) fun _ => ⦋1⦌).obj ⦋a⦌) j).len = 1 := by
  rw [sliceFunctor_len, if_neg hj]

/-- The grid of shape `(1, …, 1, a)` has `a` cells in the last direction. -/
theorem barTop_len_last (a : ℕ) :
    (((sliceFunctor (Fin.last k) fun _ => ⦋1⦌).obj ⦋a⦌) (Fin.last k)).len = a := by
  rw [sliceFunctor_len, if_pos rfl]

/-- The grid of shape `(1, …, 1, 1)` has a single cell. -/
theorem barTop_len_one (k : ℕ) (j : Fin (k + 1)) :
    (((sliceFunctor (Fin.last k) fun _ => ⦋1⦌).obj ⦋1⦌) j).len = 1 := by
  rw [sliceFunctor_len]
  split <;> rfl

/-- The chain of `a` morphisms of the highest dimension with the labels `c 0, …, c (a - 1)`:
the labelling of the grid of shape `(1, …, 1, a)` whose value on a box spanning the single
cell of every direction but the last is the sum of the labels `c t` over the steps `t` of the
box in the last direction, and whose value on every other pair of vertices is `0`. -/
def barChain (c : ℕ → A) (a : ℕ) : (barTop k A).obj (op ⦋a⦌) :=
  ⟨fun p q => if ∀ j, j ≠ Fin.last k → (p j : ℕ) < q j then
      ∑ t ∈ Finset.Ico (p (Fin.last k) : ℕ) (q (Fin.last k)), c t else 0, by
    refine ⟨fun p q ⟨i, hi⟩ => ?_, fun i p q y hp hq => ?_⟩
    · by_cases hi' : i = Fin.last k
      · subst hi'
        beta_reduce
        split
        · rw [Finset.Ico_eq_empty (by simpa using hi), Finset.sum_empty]
        · rfl
      · exact if_neg fun h => absurd (h i hi') (not_lt.2 hi)
    · beta_reduce
      by_cases hi' : i = Fin.last k
      · subst hi'
        have h1 : (∀ j, j ≠ Fin.last k → (p j : ℕ) < Function.update q (Fin.last k) y j) ↔
            ∀ j, j ≠ Fin.last k → (p j : ℕ) < q j :=
          forall₂_congr fun j hj => by rw [Function.update_of_ne hj]
        have h2 : (∀ j, j ≠ Fin.last k → (Function.update p (Fin.last k) y j : ℕ) < q j) ↔
            ∀ j, j ≠ Fin.last k → (p j : ℕ) < q j :=
          forall₂_congr fun j hj => by rw [Function.update_of_ne hj]
        simp only [h1, h2, Function.update_self]
        split
        · exact (Finset.sum_Ico_consecutive c hp hq).symm
        · exact (add_zero 0).symm
      · have hl := barTop_len_of_ne (k := k) a hi'
        have hy : y = p i ∨ y = q i := by
          have h1 : (p i : ℕ) ≤ y := hp
          have h2 : (y : ℕ) ≤ q i := hq
          have h3 : (q i : ℕ) < 1 + 1 := lt_of_lt_of_eq (q i).2 (congrArg (· + 1) hl)
          rcases Nat.lt_or_ge (p i : ℕ) y with h | h
          · right
            apply Fin.ext
            omega
          · left
            apply Fin.ext
            omega
        rcases hy with rfl | rfl
        · rw [Function.update_eq_self]
          have : ¬ ∀ j, j ≠ Fin.last k → (p j : ℕ) < Function.update q i (p i) j :=
            fun h => by
              have := h i hi'
              simp at this
          rw [if_neg this, zero_add]
        · rw [Function.update_eq_self]
          have : ¬ ∀ j, j ≠ Fin.last k → (Function.update p i (q i) j : ℕ) < q j :=
            fun h => by
              have := h i hi'
              simp at this
          rw [if_neg this, add_zero]⟩

/-- The value of a face of a chain: the sum of the labels between the images of the two
vertices in the last direction. -/
theorem barTop_map_barChain_apply (c : ℕ → A) {a b : ℕ} (θ : ⦋b⦌ ⟶ ⦋a⦌)
    (p q : GridVertex ((sliceFunctor (Fin.last k) fun _ => ⦋1⦌).obj ⦋b⦌))
    (u v : Fin (b + 1)) (hu : (p (Fin.last k) : ℕ) = u) (hv : (q (Fin.last k) : ℕ) = v) :
    ((barTop k A).map θ.op (barChain c a)).1 p q =
      if ∀ j, j ≠ Fin.last k → (p j : ℕ) < q j then
        ∑ t ∈ Finset.Ico (θ.toOrderHom u : ℕ) (θ.toOrderHom v), c t
      else 0 := by
  have h1 : ∀ (r : GridVertex ((sliceFunctor (Fin.last k) fun _ => ⦋1⦌).obj ⦋b⦌)) (j),
      j ≠ Fin.last k →
      (GridVertex.map ((sliceFunctor (Fin.last k) fun _ => ⦋1⦌).map θ) r j : ℕ) = r j :=
    fun r j hj => sliceFunctor_map_val_of_ne _ _ θ hj (r j)
  have h2 : ∀ (r : GridVertex ((sliceFunctor (Fin.last k) fun _ => ⦋1⦌).obj ⦋b⦌))
      (w : Fin (b + 1)), (r (Fin.last k) : ℕ) = w →
      (GridVertex.map ((sliceFunctor (Fin.last k) fun _ => ⦋1⦌).map θ) r (Fin.last k) : ℕ) =
        θ.toOrderHom w := fun r w hw => by
    have := sliceFunctor_map_val_self (Fin.last k) (fun _ => ⦋1⦌) θ (r (Fin.last k))
      (hw ▸ w.2)
    refine this.trans ?_
    congr 2
    exact Fin.ext hw
  show (if ∀ j, j ≠ Fin.last k →
      (GridVertex.map ((sliceFunctor (Fin.last k) fun _ => ⦋1⦌).map θ) p j : ℕ) <
        GridVertex.map ((sliceFunctor (Fin.last k) fun _ => ⦋1⦌).map θ) q j then
      ∑ t ∈ Finset.Ico
        (GridVertex.map ((sliceFunctor (Fin.last k) fun _ => ⦋1⦌).map θ) p (Fin.last k) : ℕ)
        (GridVertex.map ((sliceFunctor (Fin.last k) fun _ => ⦋1⦌).map θ) q (Fin.last k)), c t
      else 0) = _
  rw [h2 p u hu, h2 q v hv]
  have h3 : (∀ j, j ≠ Fin.last k →
      (GridVertex.map ((sliceFunctor (Fin.last k) fun _ => ⦋1⦌).map θ) p j : ℕ) <
        GridVertex.map ((sliceFunctor (Fin.last k) fun _ => ⦋1⦌).map θ) q j) ↔
      ∀ j, j ≠ Fin.last k → (p j : ℕ) < q j :=
    forall₂_congr fun j hj => by rw [h1 p j hj, h1 q j hj]
  simp only [h3]

/-- Two faces of a chain coincide when the sums of the labels between the images of any two
vertices coincide. -/
theorem barTop_map_barChain_eq (c : ℕ → A) {a b : ℕ} (θ θ' : ⦋b⦌ ⟶ ⦋a⦌)
    (h : ∀ u v : Fin (b + 1), u < v →
      ∑ t ∈ Finset.Ico (θ.toOrderHom u : ℕ) (θ.toOrderHom v), c t =
        ∑ t ∈ Finset.Ico (θ'.toOrderHom u : ℕ) (θ'.toOrderHom v), c t) :
    (barTop k A).map θ.op (barChain (k := k) c a) = (barTop k A).map θ'.op (barChain c a) := by
  apply Subtype.ext
  funext p q
  have hp : (p (Fin.last k) : ℕ) < b + 1 :=
    lt_of_lt_of_eq (p _).2 (congrArg (· + 1) (barTop_len_last b))
  have hq : (q (Fin.last k) : ℕ) < b + 1 :=
    lt_of_lt_of_eq (q _).2 (congrArg (· + 1) (barTop_len_last b))
  rw [barTop_map_barChain_apply c θ p q ⟨_, hp⟩ ⟨_, hq⟩ rfl rfl,
    barTop_map_barChain_apply c θ' p q ⟨_, hp⟩ ⟨_, hq⟩ rfl rfl]
  by_cases hpq : (p (Fin.last k) : ℕ) < q (Fin.last k)
  · rw [h ⟨_, hp⟩ ⟨_, hq⟩ hpq]
  · have hle : (⟨_, hq⟩ : Fin (b + 1)) ≤ ⟨_, hp⟩ := not_lt.1 hpq
    rw [Finset.Ico_eq_empty (not_lt.2 (Fin.le_def.1 (θ.toOrderHom.monotone hle))),
      Finset.Ico_eq_empty (not_lt.2 (Fin.le_def.1 (θ'.toOrderHom.monotone hle)))]

/-- The triangles of a simplex of the last direction of the bar construction. -/
theorem triangleOf_topCells_bar {n : ℕ} (ω : (barTop k A).obj (op ⦋n⦌))
    (a b c : Fin (n + 1)) :
    triangleOf (topCells (bar (k + 1) A)) ω a b c =
      (barTop k A).map (SimplexCategory.mkOfLeComp a (a ⊔ b) (a ⊔ b ⊔ c) le_sup_left
        le_sup_left).op ω :=
  rfl

/-- The edges of a simplex of the last direction of the bar construction. -/
theorem edgeOf_topCells_bar {n : ℕ} (ω : (barTop k A).obj (op ⦋n⦌)) (a b : Fin (n + 1)) :
    edgeOf (topCells (bar (k + 1) A)) ω a b =
      (barTop k A).map (SimplexCategory.mkOfLe a (a ⊔ b) le_sup_left).op ω :=
  rfl

end Chain

/-! ### Adjoints are inverses -/

section Inverse

variable {k : ℕ} {A : Type u} [AddCommMonoid A]

/-- Among the morphisms of the highest dimension of the bar construction, the morphism with
label `x` is left adjoint to the morphism with label `y` when `x + y = 0`, with identities as
unit and counit: the 4-simplex is the chain of the labels `y, x, y, x`. -/
theorem isAdjointPair_topCells_bar {x y : A} (h : x + y = 0) (f g : (barTop k A).obj (op ⦋1⦌))
    (hf : f.1 (GridVertex.low _) (GridVertex.high _) = x)
    (hg : g.1 (GridVertex.low _) (GridVertex.high _) = y) :
    AdmitsAdjoints.IsAdjointPair (topCells (bar (k + 1) A)) f g := by
  have h' : y + x = 0 := (add_comm y x).trans h
  let c : ℕ → A := fun t => if t % 2 = 0 then y else x
  have key := isAdjointPair_of_triangleOf_eq (Y := topCells (bar (k + 1) A))
    (show (barTop k A).obj (op ⦋4⦌) from barChain c 4)
    (by
      rw [triangleOf_topCells_bar, triangleOf_topCells_bar]
      refine barTop_map_barChain_eq c _ _ fun u v huv => ?_
      fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | skip
      all_goals simp [SimplexCategory.mkOfLeComp, Finset.sum_Ico_eq_sum_range,
        Finset.sum_range_succ, c])
    (by
      rw [triangleOf_topCells_bar, triangleOf_topCells_bar]
      refine barTop_map_barChain_eq c _ _ fun u v huv => ?_
      fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | skip
      all_goals simp [SimplexCategory.mkOfLeComp, Finset.sum_Ico_eq_sum_range,
        Finset.sum_range_succ, c, h])
    (by
      rw [triangleOf_topCells_bar, triangleOf_topCells_bar]
      refine barTop_map_barChain_eq c _ _ fun u v huv => ?_
      fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | skip
      all_goals simp [SimplexCategory.mkOfLeComp, Finset.sum_Ico_eq_sum_range,
        Finset.sum_range_succ, c, h, h'])
    (by
      rw [triangleOf_topCells_bar, triangleOf_topCells_bar]
      refine barTop_map_barChain_eq c _ _ fun u v huv => ?_
      fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | skip
      all_goals simp [SimplexCategory.mkOfLeComp, Finset.sum_Ico_eq_sum_range,
        Finset.sum_range_succ, c, h, h'])
    (by
      rw [triangleOf_topCells_bar, triangleOf_topCells_bar]
      refine barTop_map_barChain_eq c _ _ fun u v huv => ?_
      fin_cases u <;> fin_cases v <;> first | exact absurd huv (by decide) | skip
      all_goals simp [SimplexCategory.mkOfLeComp, Finset.sum_range_succ, c, h'])
  have e₁₂ : edgeOf (topCells (bar (k + 1) A))
      (show (barTop k A).obj (op ⦋4⦌) from barChain c 4) 1 2 = f := by
    rw [edgeOf_topCells_bar]
    refine barSet.ext_of_len_eq_one (barTop_len_one k) (Eq.trans ?_ hf.symm)
    refine (barTop_map_barChain_apply c _ _ _ 0 1 rfl (barTop_len_one k _)).trans
      ((if_pos fun j _ => ?_).trans ?_)
    · exact lt_of_lt_of_eq Nat.one_pos (barTop_len_one k j).symm
    · simp [SimplexCategory.mkOfLe, c]
  have e₂₃ : edgeOf (topCells (bar (k + 1) A))
      (show (barTop k A).obj (op ⦋4⦌) from barChain c 4) 2 3 = g := by
    rw [edgeOf_topCells_bar]
    refine barSet.ext_of_len_eq_one (barTop_len_one k) (Eq.trans ?_ hg.symm)
    refine (barTop_map_barChain_apply c _ _ _ 0 1 rfl (barTop_len_one k _)).trans
      ((if_pos fun j _ => ?_).trans ?_)
    · exact lt_of_lt_of_eq Nat.one_pos (barTop_len_one k j).symm
    · simp [SimplexCategory.mkOfLe, c]
  rwa [e₁₂, e₂₃] at key

variable (A)

/-- If the (k+1)-fold bar construction of a commutative monoid `A` admits adjoints for its
morphisms of the highest dimension `k + 1`, then every element of `A` has an inverse: the
2-simplex that composes an element with its adjoint has a degenerate long edge, whose label
is `0`. -/
theorem exists_add_eq_zero_of_admitsAdjoints_bar (h : AdmitsAdjoints (k + 1) (bar (k + 1) A))
    (x : A) : ∃ y : A, x + y = 0 := by
  have h' := (admitsAdjoints_iff_of_iso (cellsIsoTopCells (bar (k + 1) A))).1 h
  obtain ⟨f, hf⟩ := barSet.exists_apply_low_high_eq (A := A) (barTop_len_one k) x
  obtain ⟨g, hg⟩ := (h' f).2
  obtain ⟨s, t, v, w, hs2, hs0, hs1, -⟩ := hg.exists_triangles (hasConstantRows_topCells _)
  have inj : ∀ a b : (barTop k A).obj (op ⦋1⦌),
      SSet.π₀.mk (X := discrete.obj _) a = SSet.π₀.mk b → a = b := fun a b hab =>
    congrArg (π₀DiscreteEquiv _) hab
  have e2 : (barTop k A).map (SimplexCategory.δ (2 : Fin 3)).op s = f := inj _ _ hs2
  have e0 : (barTop k A).map (SimplexCategory.δ (0 : Fin 3)).op s = g := inj _ _ hs0
  have e1 : (barTop k A).map (SimplexCategory.δ (1 : Fin 3)).op s =
      (barTop k A).map (SimplexCategory.σ (0 : Fin 1)).op v := inj _ _ hs1
  have key := barSet_slice_apply_δ_one (Fin.last k) (fun _ => ⦋1⦌) (fun _ _ => rfl) s
  rw [subinterval_zero_one_eq_δ, subinterval_one_one_eq_δ, e2, e0, e1] at key
  have hσ := barSet_slice_σ_apply (Fin.last k) (fun _ => ⦋1⦌)
    (show (barTop k A).obj (op ⦋0⦌) from v) (GridVertex.low _) (GridVertex.high _)
  refine ⟨g.1 (GridVertex.low _) (GridVertex.high _), ?_⟩
  rw [← hf]
  exact key.symm.trans hσ

/-- If every element of a commutative monoid `A` has an inverse, the (k+1)-fold bar
construction of `A` admits adjoints for its morphisms of the highest dimension `k + 1`: the
adjoints of an element are its inverse. -/
theorem admitsAdjoints_bar_of_forall_exists_add_eq_zero (h : ∀ x : A, ∃ y : A, x + y = 0) :
    AdmitsAdjoints (k + 1) (bar (k + 1) A) := by
  refine (admitsAdjoints_iff_of_iso (cellsIsoTopCells (bar (k + 1) A))).2 fun f => ?_
  obtain ⟨y, hy⟩ := h ((show (barTop k A).obj (op ⦋1⦌) from f).1
    (GridVertex.low _) (GridVertex.high _))
  obtain ⟨g, hg⟩ := barSet.exists_apply_low_high_eq (A := A) (barTop_len_one k) y
  exact ⟨⟨g, isAdjointPair_topCells_bar ((add_comm _ _).trans hy) g f hg rfl⟩,
    ⟨g, isAdjointPair_topCells_bar hy f g rfl hg⟩⟩

/-- The (k+1)-fold bar construction of a commutative monoid `A` admits adjoints for its
morphisms of the highest dimension `k + 1` exactly when every element of `A` has an
inverse. -/
theorem admitsAdjoints_bar_iff :
    AdmitsAdjoints (k + 1) (bar (k + 1) A) ↔ ∀ x : A, ∃ y : A, x + y = 0 :=
  ⟨exists_add_eq_zero_of_admitsAdjoints_bar A,
    admitsAdjoints_bar_of_forall_exists_add_eq_zero A⟩

end Inverse

end HigherCat
