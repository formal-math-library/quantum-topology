import Canon.DefectTQFT.TrivialRT.SphericalPoint
import Canon.DefectTQFT.TrivialRT.StateSum
import Canon.Lemmas.DefectTQFT.TrivialRT.Coordinates
import Canon.Lemmas.DefectTQFT.TrivialRT.DatumPoint

/-!
# The tensors of the state sum for the labels of a spherical category

The surface label of a spherical category is an algebra of functions and its line label a space
of functions, so every tensor of the state sum is diagonal in the standard bases: a sum over one
colour of products of the coordinates of the standard basis vectors in the bases of the state sum.

Everything here is a helper for the comparison of the Turaev–Viro theory with an orbifold.

## Main definitions

* `DefectTQFT.Diagonal.flagVec`, `flagCoord`, `lineVec`, `lineCoord`: the two dual families.

## Main results

* `DefectTQFT.Diagonal.counit_eq_sum`, `coord_eulerPow_mul_copairingVec`,
  `coord_eulerPow_mul_vec`, `coord_actList_eq_sum`: the tensors as such sums.
-/

universe u v₁ u₁

open Finset CategoryTheory MonoidalCategory

noncomputable section

namespace DefectTQFT.Diagonal

open GraphChoices

variable {k : Type u} [Field k] {n : ℕ}

/-- The value at the colour `j` of the basis vector `i` of the algebra of functions. -/
def flagVec (n : ℕ) (i : ℕ) (j : Fin n) : k :=
  ((functionAlgebra k n).vec i : Fin n → k) j

/-- The coordinate `i` of the function that is one at the colour `j`. -/
def flagCoord (n : ℕ) (i : ℕ) (j : Fin n) : k :=
  (functionAlgebra k n).coord i (Pi.single j 1 : Fin n → k)

/-- The two families on flags are dual, summed over the indices. -/
theorem sum_flagVec_mul_flagCoord {r : ℕ} (hr : r = (functionAlgebra k n).rank) (j j' : Fin n) :
    ∑ i : Fin r, flagVec n i j * flagCoord n i j' = if j = j' then (1 : k) else 0 := by
  subst hr
  let b : Module.Basis (Fin (functionAlgebra k n).rank) k (Fin n → k) :=
    Module.finBasis k (functionAlgebra k n).carrier
  have hv : ∀ i : Fin (functionAlgebra k n).rank, flagVec n i j = b i j := fun i =>
    congrFun ((functionAlgebra k n).vec_of_lt i.2) j
  have hc : ∀ i : Fin (functionAlgebra k n).rank,
      flagCoord n i j' = b.repr (Pi.single j' 1) i := fun i =>
    LinearMap.congr_fun ((functionAlgebra k n).coord_of_lt i.2) (Pi.single j' 1 : Fin n → k)
  simp only [hv, hc]
  rw [← Pi.single_apply j' (1 : k) j]
  conv_rhs => rw [← b.sum_repr (Pi.single j' 1)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- A linear form on functions through the standard basis. -/
theorem sum_mul_apply_single {ι : Type*} [Fintype ι] [DecidableEq ι] (c : (ι → k) →ₗ[k] k)
    (v : ι → k) : ∑ s, v s * c (Pi.single s 1) = c v := by
  rw [LinearMap.pi_apply_eq_sum_univ c v]
  refine sum_congr rfl fun s _ => ?_
  rw [smul_eq_mul]
  congr 2
  funext l
  simp [Pi.single_apply, eq_comm]

/-- Coordinates of a function through the standard basis. -/
theorem coord_eq_sum (i : ℕ) (g : Fin n → k) :
    (functionAlgebra k n).coord i g = ∑ j, g j * flagCoord n i j := by
  let f : (Fin n → k) →ₗ[k] k := (functionAlgebra k n).coord i
  exact (sum_mul_apply_single f g).symm

variable {ψ : Fin n → kˣ} {φ : kˣ}

/-- The value of a power of the insertion. -/
theorem eulerPow_apply (m : ℤ) (j : Fin n) :
    (eulerPow (sphericalSurface ψ φ) m : Fin n → k) j = ((ψ j ^ m : kˣ) : k) := by
  let f : Subalgebra.center k (functionAlgebra k n).carrier →* k :=
    { toFun := fun c => (c.1 : Fin n → k) j
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have h : Units.map f (sphericalSurface ψ φ).euler = ψ j := Units.ext rfl
  have h' := congrArg Units.val (map_zpow (Units.map f) (sphericalSurface ψ φ).euler m)
  exact h'.trans (congrArg (fun u : kˣ => ((u ^ m : kˣ) : k)) h)

/-- The value of the element of a coordinate and the copairing. -/
theorem copairingVec_apply (i : ℕ) (j : Fin n) :
    ((functionAlgebra k n).copairingVec i : Fin n → k) j = flagCoord n i j := by
  have h : ∀ (g : (Fin n → k) →ₗ[k] k),
      TensorProduct.lid k (Fin n → k) (g.rTensor (Fin n → k)
        (∑ l, TensorProduct.tmul k (Pi.single l (1 : k)) (Pi.single l (1 : k)))) j =
        g (Pi.single j 1) := fun g => by
    simp [map_sum, Finset.sum_apply, Pi.single_apply]
  exact h ((functionAlgebra k n).coord i)

variable {σ : SurfaceLabel k} (hσ : σ = sphericalSurface ψ φ)
include hσ

/-- The indices of a flag are those of the functions. -/
theorem rank_eq : σ.rank = (functionAlgebra k n).rank := by subst hσ; rfl

/-- The tensor of a triangle. -/
theorem counit_eq_sum (m : ℤ) (i : Fin 3 → ℕ) (ε : Prop) [Decidable ε] :
    σ.frobenius.counit (eulerPow σ m * if ε then σ.vec (i 0) * σ.vec (i 1) * σ.vec (i 2)
        else σ.vec (i 0) * σ.vec (i 2) * σ.vec (i 1)) =
      ∑ j, ((ψ j ^ m : kˣ) : k) * ∏ l : Fin 3, flagVec n (i l) j := by
  subst hσ
  have hc : ∀ g : Fin n → k, (sphericalSurface ψ φ).frobenius.counit g = ∑ j, g j := fun g => by
    change (∑ j, LinearMap.proj j : (Fin n → k) →ₗ[k] k) g = _
    simp
  simp only [Fin.prod_univ_three, ← eulerPow_apply (φ := φ)]
  by_cases h : ε
  · rw [if_pos h]
    exact (hc _).trans (sum_congr rfl fun j _ => rfl)
  · rw [if_neg h]
    exact (hc _).trans (sum_congr rfl fun j _ =>
      congrArg (fun z : k => (eulerPow (sphericalSurface ψ φ) m : Fin n → k) j * z)
        (mul_right_comm _ _ _))

/-- The tensor of an edge inside a surface and of a flag at an outgoing end. -/
theorem coord_eulerPow_mul_copairingVec (m : ℤ) (i i' : ℕ) :
    σ.coord i' (eulerPow σ m * σ.copairingVec i) =
      ∑ j, ((ψ j ^ m : kˣ) : k) * (flagCoord n i j * flagCoord n i' j) := by
  subst hσ
  refine (coord_eq_sum i' _).trans (sum_congr rfl fun j _ => ?_)
  change (eulerPow (sphericalSurface ψ φ) m : Fin n → k) j *
    ((functionAlgebra k n).copairingVec i : Fin n → k) j * _ = _
  rw [eulerPow_apply, copairingVec_apply, mul_assoc]

/-- The tensor of a flag at an incoming end. -/
theorem coord_eulerPow_mul_vec (m : ℤ) (i i' : ℕ) :
    σ.coord i' (eulerPow σ m * σ.vec i) =
      ∑ j, ((ψ j ^ m : kˣ) : k) * flagVec n i j * flagCoord n i' j := by
  subst hσ
  refine (coord_eq_sum i' _).trans (sum_congr rfl fun j _ => ?_)
  change (eulerPow (sphericalSurface ψ φ) m : Fin n → k) j * _ * _ = _
  rw [eulerPow_apply]
  rfl

omit hσ

section Line

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  (S : Fin n → C) (ψ φ)

/-- The value at the colour `s` of the basis vector `i` of the line label. -/
def lineVec (i : ℕ) (s : TriangleColour k S) : k :=
  ((sphericalLine S ψ φ).vec i : TriangleColour k S → k) s

/-- The coordinate `i` of the function that is one at the colour `s`. -/
def lineCoord (i : ℕ) (s : TriangleColour k S) : k :=
  (sphericalLine S ψ φ).coord i (Pi.single s 1 : TriangleColour k S → k)

/-- Coordinates of the line label through the standard basis. -/
theorem coord_line_eq_sum (i : ℕ) (g : TriangleColour k S → k) :
    (sphericalLine S ψ φ).coord i g = ∑ s, g s * lineCoord ψ φ S i s := by
  let f : (TriangleColour k S → k) →ₗ[k] k := (sphericalLine S ψ φ).coord i
  exact (sum_mul_apply_single f g).symm

variable {ψ φ} {x : LineMultimodule k} (hx : x = sphericalLine S ψ φ)
include hx

/-- The two families at the ends of edges of lines are dual, summed over the indices. -/
theorem sum_lineVec_mul_lineCoord (s s' : TriangleColour k S) :
    ∑ i : Fin x.rank, lineVec ψ φ S i s * lineCoord ψ φ S i s' = if s = s' then (1 : k) else 0 := by
  subst hx
  let b : Module.Basis (Fin (sphericalLine S ψ φ).rank) k (TriangleColour k S → k) :=
    Module.finBasis k (sphericalLine S ψ φ).carrier
  have hv : ∀ i : Fin (sphericalLine S ψ φ).rank, lineVec ψ φ S i s = b i s := fun i => by
    rw [lineVec, LineMultimodule.vec, dif_pos i.2]
    rfl
  have hc : ∀ i : Fin (sphericalLine S ψ φ).rank,
      lineCoord ψ φ S i s' = b.repr (Pi.single s' 1) i := fun i => by
    rw [lineCoord, LineMultimodule.coord, dif_pos i.2]
    rfl
  simp only [hv, hc]
  rw [← Pi.single_apply s' (1 : k) s]
  conv_rhs => rw [← b.sum_repr (Pi.single s' 1)]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The contraction of two indices in range is the identity. -/
theorem sum_lineVec_mul_lineCoord_index (i i' : Fin x.rank) :
    ∑ s, lineVec ψ φ S i s * lineCoord ψ φ S i' s = if i = i' then (1 : k) else 0 := by
  subst hx
  let b : Module.Basis (Fin (sphericalLine S ψ φ).rank) k (TriangleColour k S → k) :=
    Module.finBasis k (sphericalLine S ψ φ).carrier
  have hv : lineVec ψ φ S i = b i := by
    funext s
    rw [lineVec, LineMultimodule.vec, dif_pos i.2]
    rfl
  have hc : ∀ s, lineCoord ψ φ S i' s = b.coord i' (Pi.single s 1) := fun s => by
    rw [lineCoord, LineMultimodule.coord, dif_pos i'.2]
    rfl
  simp only [hc]
  rw [sum_mul_apply_single, hv, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_apply]

/-- The tensor of an edge of a line: its sheets act through the colours of their edges. -/
theorem coord_actList_eq_sum (idx : Fin x.size → ℕ) (h t : ℕ) :
    x.coord h ((List.ofFn fun i => x.act i ((x.sheet i).surface.copairingVec (idx i))).prod
        (x.vec t)) =
      ∑ s : TriangleColour k S, lineCoord ψ φ S h s * lineVec ψ φ S t s *
        ∏ i : Fin x.size, flagCoord n (idx i)
          (s.edge S (Fin.cast (congrArg LineMultimodule.size hx) i)) := by
  subst hx
  let g : Fin 3 → Module.End k (TriangleColour k S → k) := fun i =>
    (sphericalLine S ψ φ).act i ((sphericalSurface ψ φ).copairingVec (idx i))
  have hg : ∀ (i : Fin 3) (y : TriangleColour k S → k) (s : TriangleColour k S),
      g i y s = flagCoord n (idx i) (s.edge S i) * y s := fun i y s => by
    rw [← copairingVec_apply]
    rfl
  have key : (sphericalLine S ψ φ).coord h ((List.ofFn g).prod (lineVec ψ φ S t)) =
      ∑ s, lineCoord ψ φ S h s * lineVec ψ φ S t s *
        ∏ i : Fin 3, flagCoord n (idx i) (s.edge S i) := by
    rw [coord_line_eq_sum]
    refine sum_congr rfl fun s _ => ?_
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      Module.End.mul_apply]
    rw [hg, hg, hg, Fin.prod_univ_three]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    ring
  exact key

end Line

end DefectTQFT.Diagonal
