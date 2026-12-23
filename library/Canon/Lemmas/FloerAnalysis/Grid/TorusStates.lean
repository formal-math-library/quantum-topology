/-
The common points of the two tori of the grid circles are the grid states.
-/
import Canon.Grid.State
import Canon.Lemmas.FloerAnalysis.Grid.TorusCircles
import Canon.Lemmas.SymmetricProduct.Topology

/-!
# The generators of a grid diagram on the torus

The unordered tuples that meet every horizontal and every vertical grid circle once are exactly
the tuples `{(i, x i)}` of the grid states `x`, so that `T_α ∩ T_β` is the set of grid states.

## Main results

* `FloerAnalysis.Grid.gridGenerators`: the bijection from the grid states onto `T_α ∩ T_β`.
-/

noncomputable section

namespace FloerAnalysis.Grid

open Set HeegaardFloer
open _root_.Grid (State)

variable {n : ℕ}

/-- The points of a grid state, indexed by their vertical circles. -/
def stateTuple (n : ℕ) (x : State n) (i : Fin n) : AngleTorus :=
  gridPoint n (((i : ℕ) : ℝ), ((x i : ℕ) : ℝ))

/-- Two grid points with integral coordinates are equal only with equal coordinates. -/
theorem gridPoint_natCast_inj {a b a' b' : Fin n}
    (h : gridPoint n (((a : ℕ) : ℝ), ((b : ℕ) : ℝ)) =
      gridPoint n (((a' : ℕ) : ℝ), ((b' : ℕ) : ℝ))) : a = a' ∧ b = b' :=
  ⟨gridAngle_natCast_injective (congrArg Prod.fst h),
    gridAngle_natCast_injective (congrArg Prod.snd h)⟩

/-- The points of a state are distinct. -/
theorem stateTuple_injective (x : State n) : Function.Injective (stateTuple n x) :=
  fun _ _ h => (gridPoint_natCast_inj h).1

/-- The unordered tuple of a state lies on both tori. -/
theorem mk_stateTuple_mem (x : State n) :
    SymmetricProductSpace.mk (stateTuple n x) ∈
      torus (range ∘ horizontal n) ∩ torus (range ∘ vertical n) := by
  refine ⟨⟨stateTuple n x ∘ x.symm, fun k => mem_range_horizontal.2 ?_, ?_⟩,
    ⟨stateTuple n x, fun k => mem_range_vertical.2 rfl, rfl⟩⟩
  · show gridAngle n ((x (x.symm k) : ℕ) : ℝ) = gridAngle n ((k : ℕ) : ℝ)
    rw [Equiv.apply_symm_apply]
  · exact ((SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨x.symm, rfl⟩).symm

/-- Distinct states have distinct tuples. -/
theorem mk_stateTuple_injective :
    Function.Injective fun x : State n => SymmetricProductSpace.mk (stateTuple n x) := by
  intro x y h
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 h
  refine Equiv.ext fun i => ?_
  obtain ⟨h1, h2⟩ := gridPoint_natCast_inj (congrFun hσ i)
  rw [h2, ← h1]

/-- Every common point of the two tori is the tuple of a state. -/
theorem exists_mk_stateTuple_eq {s : SymmetricProductSpace AngleTorus n}
    (hs : s ∈ torus (range ∘ horizontal n) ∩ torus (range ∘ vertical n)) :
    ∃ x : State n, SymmetricProductSpace.mk (stateTuple n x) = s := by
  obtain ⟨⟨p, hp, rfl⟩, q, hq, hqs⟩ := hs
  obtain ⟨σ, hσ⟩ := (SymmetricProductSpace.mk_eq_mk_iff q p).1 hqs
  refine ⟨σ.symm, ?_⟩
  have hx : stateTuple n σ.symm = q := funext fun i => by
    have h1 := mem_range_horizontal.1 (hp (σ.symm i))
    rw [congrFun hσ (σ.symm i), Function.comp_apply, Equiv.apply_symm_apply] at h1
    exact Prod.ext (mem_range_vertical.1 (hq i)).symm h1.symm
  rw [hx, hqs]

/-- The grid states are the common points of the two tori of the grid circles. -/
def gridGenerators (n : ℕ) :
    State n ≃ ↥(torus (range ∘ horizontal n) ∩ torus (range ∘ vertical n)) :=
  Equiv.ofBijective (fun x => ⟨SymmetricProductSpace.mk (stateTuple n x), mk_stateTuple_mem x⟩)
    ⟨fun _ _ h => mk_stateTuple_injective (congrArg Subtype.val h),
      fun s => (exists_mk_stateTuple_eq s.2).imp fun _ h => Subtype.ext h⟩

/-- The point of a state on the two tori is its tuple. -/
theorem coe_gridGenerators (x : State n) :
    (gridGenerators n x : SymmetricProductSpace AngleTorus n) =
      SymmetricProductSpace.mk (stateTuple n x) :=
  rfl

/-- The two tori meet in finitely many points. -/
theorem finite_torus_inter :
    (torus (range ∘ horizontal n) ∩ torus (range ∘ vertical n)).Finite :=
  Set.finite_coe_iff.1 (Finite.of_equiv _ (gridGenerators n))

end FloerAnalysis.Grid
