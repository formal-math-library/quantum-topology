import Canon.AlgebraicTopology.InstantonFloer.Cube.Pentagon

/-!
# Pages of the spectral sequence of a cube of chain groups

For an endomorphism of an abelian group with an increasing family of subgroups this file has the
cycles, boundaries and pages at each step `r`; for a cube of groups indexed by `{0, 1}^N` it has
the filtration by the sum of the coordinates, and the exponent of the sign which the first
differential of Kronheimer and Mrowka's cube carries on an edge.
-/


open DirectSum

namespace AddMonoidHom

variable {C : Type*} [AddCommGroup C] (d : C →+ C) (F : ℤ → AddSubgroup C)

/-- The elements of `F p` which `d` sends into `F (p - r)`. -/
def filtrationCycles (r : ℕ) (p : ℤ) : AddSubgroup C :=
  F p ⊓ (F (p - r)).comap d

/-- The sum of the cycles one step down and the images of the cycles `r - 1` steps up. -/
def filtrationBoundaries (r : ℕ) (p : ℤ) : AddSubgroup C :=
  d.filtrationCycles F (r - 1) (p - 1) ⊔ (d.filtrationCycles F (r - 1) (p + r - 1)).map d

/-- The page `r` at the step `p`: cycles modulo boundaries. -/
abbrev FiltrationPage (r : ℕ) (p : ℤ) : Type _ :=
  d.filtrationCycles F r p ⧸ (d.filtrationBoundaries F r p).addSubgroupOf (d.filtrationCycles F r p)

end AddMonoidHom

namespace InstantonFloer

variable {N : ℕ}

/-- The exponent `δ̃(v, u)` of the sign on the edge from `v` to `u` of the cube: when `i₀` is the
coordinate in which the two differ, the sum of `v i` over all `i ≥ i₀`, the last coordinate
included. The first differential of the cube of resolutions is the sum of the cobordism maps
times `(-1) ^ δ̃(v, u)`; with `δ(v, u) = ∑_{i < i₀} v i` it adds up to `∑ v i`.

See more: kronheimer-mrowka-unknot-detector p.92
Convention: off the edges, outside the domain of the formula of KM Corollary 6.10, `i₀` is read as the first differing coordinate, and `δ̃(v, v) = 0` -/
def cubeEdgeSignTilde (v u : Fin N → ℤ) : ℤ :=
  ∑ i ∈ Finset.univ.filter (fun i => ∃ j ≤ i, v j ≠ u j), v i

variable (Cc : (Fin N → ℤ) → Type) [∀ w, AddCommGroup (Cc w)]

/-- The elements which vanish at every vertex whose sum of coordinates exceeds `p`. -/
def cubeFiltration (p : ℤ) : AddSubgroup (FullCubeComplexGroup Cc) where
  carrier := {x | ∀ w, p < l1Norm w.1 → x w = 0}
  zero_mem' w _ := DirectSum.zero_apply w
  add_mem' {x y} hx hy w h := by rw [DirectSum.add_apply, hx w h, hy w h, add_zero]
  neg_mem' {x} hx w h := by
    rw [← zero_sub, DirectSum.sub_apply, DirectSum.zero_apply, hx w h, sub_zero]

/-- The page `r` at the step `p` of the filtered cube of the maps `m`. -/
abbrev CubeSpectralPage (m : ∀ v u, Cc v →+ Cc u) (r : ℕ) (p : ℤ) : Type :=
  (fullCubeDifferential Cc m).FiltrationPage (cubeFiltration Cc) r p

end InstantonFloer
