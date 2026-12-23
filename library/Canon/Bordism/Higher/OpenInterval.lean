import Canon.Bordism.Higher.Interval
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Intervals closed in an open interval

The space `Int` of Calaque and Scheimbauer has the same simplices and the same structure maps
as the space of ordered closed intervals `I_0 ≤ ⋯ ≤ I_k`, with `I_j = [a_j, b_j]`, but a tuple
is read differently: as the tuple of the subsets `Ĩ_j = I_j ∩ (a_0, b_k)` of the open interval
`(a_0, b_k)`, in which each of them is closed. A bordism is later cut along these subsets.

## Main definitions

* `HigherBord.IntSimplex.intervalInOpen I j s`: the subset `Ĩ_j` of the real line, for a family
  `I` of ordered closed intervals, at the parameter value `s`.
* `HigherBord.IntSimplex.intervalInOpenEquiv k l`: the bijection from the families of ordered
  closed intervals onto the families of tuples of subsets that they are read as.
* `HigherBord.IntOpen`: the simplicial space of the tuples of subsets `Ĩ_0 ≤ ⋯ ≤ Ĩ_k`.
-/

open CategoryTheory Opposite

namespace HigherBord

namespace IntSimplex

variable {k l : ℕ}

/-- The `j`-th interval of a family `I_0 ≤ ⋯ ≤ I_k` of ordered closed intervals over the
extended simplex `|Δ^l|_e`, as it is read in the space `Int`, at the parameter value `s`: the
set `Ĩ_j = I_j ∩ (a_0, b_k)` of the points of the closed interval `I_j = [a_j, b_j]` that lie
in the open interval `(a_0, b_k)` from the left end point of the first interval to the right
end point of the last one. -/
def intervalInOpen (I : IntSimplex k l) (j : Fin (k + 1)) (s : ExtSimplex l) : Set ℝ :=
  Set.Icc (I.a j s) (I.b j s) ∩ Set.Ioo (I.a 0 s) (I.b (Fin.last k) s)

/-- The closure of `Ĩ_j` in the real line is the closed interval `I_j`. -/
theorem closure_intervalInOpen (I : IntSimplex k l) (j : Fin (k + 1)) (s : ExtSimplex l) :
    closure (I.intervalInOpen j s) = Set.Icc (I.a j s) (I.b j s) := by
  refine subset_antisymm (closure_minimal Set.inter_subset_left isClosed_Icc) ?_
  rw [← closure_Ioo (I.lt j s).ne]
  exact closure_mono fun t ht =>
    ⟨⟨ht.1.le, ht.2.le⟩, lt_of_le_of_lt (I.a_mono 0 j (Fin.zero_le _) s) ht.1,
      lt_of_lt_of_le ht.2 (I.b_mono j (Fin.last k) (Fin.le_last _) s)⟩

/-- Reading a tuple of closed intervals in the open interval loses nothing: two families with
the same subsets `Ĩ_j` at every parameter value are equal. -/
theorem intervalInOpen_injective :
    Function.Injective (intervalInOpen : IntSimplex k l → Fin (k + 1) → ExtSimplex l → Set ℝ) :=
  fun I J h => by
  have hab : ∀ j s, I.a j s = J.a j s ∧ I.b j s = J.b j s := fun j s =>
    (Set.Icc_eq_Icc_iff (I.lt j s).le).1
      (by rw [← I.closure_intervalInOpen, ← J.closure_intervalInOpen, h])
  exact IntSimplex.ext (funext fun j => funext fun s => (hab j s).1)
    (funext fun j => funext fun s => (hab j s).2)

/-- The bijection `(I_0 ≤ ⋯ ≤ I_k) ↦ (Ĩ_0 ≤ ⋯ ≤ Ĩ_k)` from the smooth families of ordered closed
intervals over `|Δ^l|_e` onto the families of tuples of subsets of the real line that they are
read as. -/
noncomputable def intervalInOpenEquiv (k l : ℕ) :
    IntSimplex k l ≃
      Set.range (intervalInOpen : IntSimplex k l → Fin (k + 1) → ExtSimplex l → Set ℝ) :=
  Equiv.ofInjective _ intervalInOpen_injective

end IntSimplex

/-- The simplicial space `Int` of intervals closed in an open interval. An `l`-simplex of its
level `k` is a family, over the extended simplex `|Δ^l|_e`, of tuples `Ĩ_0 ≤ ⋯ ≤ Ĩ_k` of
subsets of the real line of the form `Ĩ_j = I_j ∩ (a_0, b_k)`, for a smooth family of ordered
closed intervals `I_0 ≤ ⋯ ≤ I_k` with `I_j = [a_j, b_j]`; each `Ĩ_j` is closed in the open
interval `(a_0, b_k)`. The closed intervals are determined by the subsets, and the structure is
that of the space of closed intervals: a map of `Δ` acts on the parameter by precomposition
with the induced map of extended simplices, and a map `g : [m] → [k]` of `Δ` sends the tuple
read from `I_0 ≤ ⋯ ≤ I_k` to the tuple read from `I_{g 0} ≤ ⋯ ≤ I_{g m}`.

Convention: a tuple is recorded by its subsets, as a family of subsets of the real line; the structure maps are those of `HigherBord.Int`, the source's Int^c, carried along the reading of a tuple, so that this reading, the identity on underlying tuples, is an isomorphism from `HigherBord.Int`.

See more: calaque-scheimbauer-infinity-n-cobordisms p.32
See more: calaque-scheimbauer-infinity-n-cobordisms p.32 -/
noncomputable def IntOpen : SimplexCategoryᵒᵖ ⥤ SSet.{0} where
  obj K :=
    { obj := fun L => Set.range (IntSimplex.intervalInOpen :
        IntSimplex K.unop.len L.unop.len → Fin (K.unop.len + 1) → ExtSimplex L.unop.len → Set ℝ)
      map := fun f => TypeCat.ofHom fun F => IntSimplex.intervalInOpenEquiv _ _
        (((IntSimplex.intervalInOpenEquiv _ _).symm F).spatial f.unop.toOrderHom)
      map_id := fun L => by
        ext F : 3
        exact (congrArg (IntSimplex.intervalInOpenEquiv _ _) (IntSimplex.spatial_id _)).trans
          (Equiv.apply_symm_apply _ F)
      map_comp := fun f g => by
        ext F : 3
        exact congrArg (IntSimplex.intervalInOpenEquiv _ _)
          ((IntSimplex.spatial_comp g.unop.toOrderHom f.unop.toOrderHom _).trans
            (congrArg (IntSimplex.spatial g.unop.toOrderHom)
              (Equiv.symm_apply_apply _ _).symm)) }
  map g :=
    { app := fun L => TypeCat.ofHom fun F => IntSimplex.intervalInOpenEquiv _ _
        (((IntSimplex.intervalInOpenEquiv _ _).symm F).reindex g.unop.toOrderHom)
      naturality := fun L L' f => by
        ext F : 3
        exact congrArg (IntSimplex.intervalInOpenEquiv _ _)
          ((congrArg (IntSimplex.reindex g.unop.toOrderHom) (Equiv.symm_apply_apply _ _)).trans
            (congrArg (IntSimplex.spatial f.unop.toOrderHom)
              (Equiv.symm_apply_apply _
                (((IntSimplex.intervalInOpenEquiv _ _).symm F).reindex g.unop.toOrderHom)).symm)) }
  map_id K := by
    ext L F : 4
    exact Equiv.apply_symm_apply _ F
  map_comp g h := by
    ext L F : 4
    exact congrArg (IntSimplex.intervalInOpenEquiv _ _)
      (congrArg (IntSimplex.reindex h.unop.toOrderHom)
        (Equiv.symm_apply_apply _
          (((IntSimplex.intervalInOpenEquiv _ _).symm F).reindex g.unop.toOrderHom)).symm)

end HigherBord
