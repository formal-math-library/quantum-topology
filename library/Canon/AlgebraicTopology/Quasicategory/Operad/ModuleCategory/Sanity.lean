import Canon.AlgebraicTopology.Quasicategory.Operad.ModuleCategory

/-!
# Tests for the smash functor on the associative operad

`CategoryTheory.Ass.wedge` is the functor `Assoc^⊗ × Triv^⊗ → Assoc^⊗` that lifts the smash
product of finite pointed sets: `⟨m⟩ ∧ ⟨n⟩ = ⟨m n⟩`, the pair `(i, j)` standing at the place
`j + n i`, and the order on a fibre is that of the first factor.

* `Ass.wedge_obj`, `Ass.wedge_map_toFinPointed`: objects, and the underlying map of pointed sets.
* `Ass.wedge_map_fibre`: the order on the fibre over `(k₁, k₂)`.
* `Ass.wedge_map_ofOrdering_fibre`, `Ass.wedge_map_ofOrdering_two`: the product of `m` letters
  in a given order goes to the same product in each of the `n` blocks; for the opposite product
  of two letters and two blocks the fibres are `[2, 0]` and `[3, 1]`.
* `Ass.wedge_map_id_fibre`: an inert map of the second factor picks blocks.
-/

namespace CategoryTheory

/-- On objects, `⟨m⟩ ∧ ⟨n⟩ = ⟨m n⟩`. -/
theorem Ass.wedge_obj (m n : ℕ) :
    @Eq ℕ (Ass.wedge.obj ((m, n) : Assoc × FinPointed.Triv)) (m * n) :=
  rfl

/-- The functor lifts the smash product of finite pointed sets: the underlying pointed map of
`f ∧ g` is the smash product of the underlying pointed maps. -/
theorem Ass.wedge_map_toFinPointed {p q : Assoc × FinPointed.Triv} (f : p ⟶ q) :
    (Ass.wedge.map f).toFinPointed =
      FinPointed.smash.map (X := (FinPointed.of p.1, FinPointed.of p.2))
        (Y := (FinPointed.of q.1, FinPointed.of q.2)) (f.1.toFinPointed, f.2.1) :=
  rfl

/-- The fibre of `f ∧ g` over the pair `(k₁, k₂)` consists of the pairs `(i, j)` with `i` in the
fibre of `f` over `k₁` and `j` the element that `g` sends to `k₂`, in the order of the fibre of
`f`. -/
theorem Ass.wedge_map_fibre {p q : Assoc × FinPointed.Triv} (f : p ⟶ q) (k₁ : Fin (q.1 : ℕ))
    (k₂ : Fin (q.2 : ℕ)) :
    (Ass.wedge.map f).fibre (finProdFinEquiv (k₁, k₂)) =
      (f.1.fibre k₁).map fun i => finProdFinEquiv (i, FinPointed.Triv.pre f.2 k₂) := by
  change List.map _ _ = _
  simp only [Equiv.symm_apply_apply]

/-- The product of `m` letters in the order `l`, smashed with the identity of `⟨n⟩`, is the
product in the same order in each of the `n` blocks: over the `j`-th element its fibre lists
the places `j + n i`, for `i` running through `l`. -/
theorem Ass.wedge_map_ofOrdering_fibre {m : ℕ} (l : List (Fin m)) (hl : l.Nodup) (n : ℕ)
    (j : Fin n) :
    ((Ass.wedge.map (X := ((m, n) : Assoc × FinPointed.Triv))
        (Y := (((1 : ℕ), n) : Assoc × FinPointed.Triv))
        (Ass.ofOrdering l hl, CategoryStruct.id (obj := FinPointed.Triv) n)).fibre
      (finProdFinEquiv (0, j))).map Fin.val = l.map fun i : Fin m => (j : ℕ) + n * (i : ℕ) := by
  rw [Ass.wedge_map_fibre]
  refine (List.map_map (l := l)).trans (List.map_congr_left fun i _ => ?_)
  exact congrArg (fun t : Fin n => ((finProdFinEquiv (i, t) : Fin (m * n)) : ℕ))
    (FinPointed.Triv.pre_id n j)

/-- Two letters multiplied in the opposite order, smashed with `⟨2⟩`: over the two elements
the fibres are `[2, 0]` and `[3, 1]`, the opposite product in each block. -/
theorem Ass.wedge_map_ofOrdering_two :
    ((Ass.wedge.map (X := (((2 : ℕ), (2 : ℕ)) : Assoc × FinPointed.Triv))
        (Y := (((1 : ℕ), (2 : ℕ)) : Assoc × FinPointed.Triv))
        (Ass.ofOrdering [(1 : Fin 2), 0] (by decide),
          CategoryStruct.id (obj := FinPointed.Triv) (2 : ℕ))).fibre
      (finProdFinEquiv (0, 0))).map Fin.val = [2, 0] ∧
    ((Ass.wedge.map (X := (((2 : ℕ), (2 : ℕ)) : Assoc × FinPointed.Triv))
        (Y := (((1 : ℕ), (2 : ℕ)) : Assoc × FinPointed.Triv))
        (Ass.ofOrdering [(1 : Fin 2), 0] (by decide),
          CategoryStruct.id (obj := FinPointed.Triv) (2 : ℕ))).fibre
      (finProdFinEquiv (0, 1))).map Fin.val = [3, 1] :=
  ⟨Ass.wedge_map_ofOrdering_fibre _ _ 2 0, Ass.wedge_map_ofOrdering_fibre _ _ 2 1⟩

/-- The identity of `⟨m⟩` smashed with an inert map `g` picks blocks: the fibre over `(k, j)` is
the single pair `(k, i)`, where `i` is the element that `g` sends to `j`. -/
theorem Ass.wedge_map_id_fibre (m : Assoc) {a b : FinPointed.Triv} (g : a ⟶ b) (k : Fin (m : ℕ))
    {i : Fin (a : ℕ)} {j : Fin (b : ℕ)} (h : g.1.hom.toFun (some i) = some j) :
    (Ass.wedge.map (X := (m, a)) (Y := (m, b)) (𝟙 m, g)).fibre (finProdFinEquiv (k, j)) =
      [finProdFinEquiv (k, i)] := by
  rw [Ass.wedge_map_fibre, FinPointed.Triv.eq_pre g h]
  rfl

end CategoryTheory
